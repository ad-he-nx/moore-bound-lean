module

public import FifoFeedback.MapProbability

public import FifoFeedback.ContinuousLeadingZeros
public import FifoFeedback.ContinuousPointShift

@[expose] public section


/-! # Geometric decomposition of the invariant continuous schedule -/

namespace FifoFeedback

open MeasureTheory Set Filter
open scoped NNReal ENNReal Function

def continuousPrependZeros (k : ℕ) (a : ContinuousSchedule) : ContinuousSchedule :=
  fun i => if i < k then 0 else a (i - k)

theorem measurable_continuousPrependZeros (k : ℕ) : Measurable (continuousPrependZeros k) := by
  apply measurable_pi_lambda
  intro i
  by_cases h : i < k
  · simpa only [continuousPrependZeros, if_pos h] using
      (measurable_const : Measurable (fun _ : ContinuousSchedule => (0 : ℝ≥0)))
  · simpa only [continuousPrependZeros, if_neg h] using
      (measurable_pi_apply (i - k) : Measurable (fun a : ContinuousSchedule => a (i - k)))

def continuousExactZeros (k : ℕ) : Set ContinuousSchedule :=
  continuousZeros k \ continuousZeros (k + 1)

theorem measurableSet_continuousExactZeros (k : ℕ) : MeasurableSet (continuousExactZeros k) :=
  (measurableSet_continuousZeros k).diff (measurableSet_continuousZeros (k + 1))

theorem mem_continuousExactZeros_iff (a : ContinuousSchedule) (k : ℕ) :
    a ∈ continuousExactZeros k ↔ (∀ i < k, a i = 0) ∧ 0 < a k := by
  change ((∀ i < k, a i = 0) ∧ ¬ ∀ i < k + 1, a i = 0) ↔ _
  refine ⟨fun ⟨hz, hn⟩ => ⟨hz, pos_iff_ne_zero.mpr fun h => hn fun i hi => ?_⟩, ?_⟩
  · by_cases hi' : i < k
    · exact hz i hi'
    · rwa [show i = k by omega]
  · rintro ⟨hz, hp⟩
    exact ⟨hz, fun h => hp.ne' (h k (Nat.lt_succ_self k))⟩

private theorem ae_mem_continuousExactZeros (P : Measure ContinuousSchedule)
    (hl : ∀ᵐ a ∂P, ContinuousLocallyFinite a) :
    ∀ᵐ a ∂P, a ∈ ⋃ k, continuousExactZeros k := hl.mono fun a ha => by
  obtain ⟨N, hN⟩ := ha 0
  have he : ∃ n, 0 < a n := ⟨N, hN N le_rfl⟩
  refine mem_iUnion.mpr ⟨Nat.find he, (mem_continuousExactZeros_iff _ _).mpr ?_⟩
  exact ⟨fun i hi => nonpos_iff_eq_zero.mp (not_lt.mp (Nat.find_min he hi)), Nat.find_spec he⟩

theorem continuousSchedule_zero_mass_lt_one (P : Measure ContinuousSchedule) [IsProbabilityMeasure P]
    (hzero : (P.restrict (continuousZeros 1)).map continuousTail = P (continuousZeros 1) • P)
    (hl : ∀ᵐ a ∂P, ContinuousLocallyFinite a) : P (continuousZeros 1) < 1 := by
  refine lt_of_le_of_ne (prob_le_one : P (continuousZeros 1) ≤ 1) ?_
  intro hp
  have hn (k : ℕ) : P (continuousExactZeros k) = 0 := by
    simpa only [continuousExactZeros, hp, tsub_self, mul_zero] using continuous_exact_zeros_mass P hzero k
  have hnull : P (⋃ k, continuousExactZeros k) = 0 := measure_iUnion_null hn
  have hconull : P (⋃ k, continuousExactZeros k) = 1 :=
    (measure_congr (eventuallyEq_univ.mpr (ae_mem_continuousExactZeros P hl))).trans measure_univ
  exact zero_ne_one (hnull.symm.trans hconull)

private theorem prepend_drop_eq {a : ContinuousSchedule} {k : ℕ} (ha : a ∈ continuousZeros k) :
    continuousPrependZeros k (continuousDrop k a) = a := by
  funext i
  by_cases hi : i < k
  · rw [continuousPrependZeros, if_pos hi]
    exact (ha i hi).symm
  · rw [continuousPrependZeros, if_neg hi, continuousDrop, Nat.add_sub_of_le (Nat.le_of_not_gt hi)]

theorem continuousPoints_measurableEmbedding :
    MeasurableEmbedding (fun a : ContinuousPoints => a.val) := by
  apply MeasurableEmbedding.subtype_coe
  have hmon : MeasurableSet {a : ContinuousSchedule | Monotone a} := by
    rw [show {a : ContinuousSchedule | Monotone a} =
      ⋂ i : ℕ, ⋂ j : ℕ, {a | i ≤ j → a i ≤ a j} from by
        ext a; simp only [mem_iInter, mem_ofPred_eq, Monotone]]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
    by_cases h : i ≤ j
    · simp only [h, true_implies]
      exact measurableSet_le (measurable_pi_apply i) (measurable_pi_apply j)
    · simp [h]
  exact hmon.inter ((measurableSet_lt measurable_const (measurable_pi_apply 0)).inter
    measurableSet_continuousLocallyFinite)

def continuousPrependPoints (k : ℕ) (a : ContinuousPoints) : ContinuousSchedule :=
  continuousPrependZeros k a.val

theorem continuousPrependPoints_measurableEmbedding (k : ℕ) :
    MeasurableEmbedding (continuousPrependPoints k) := by
  have hc : MeasurableEmbedding (continuousPrependZeros k) := by
    refine ⟨?_, measurable_continuousPrependZeros k, ?_⟩
    · intro a b h
      funext i
      have hi := congrFun h (k + i)
      simpa [continuousPrependZeros] using hi
    · intro A hA
      have he : continuousPrependZeros k '' A = continuousZeros k ∩ (continuousDrop k) ⁻¹' A := by
        ext a
        constructor
        · rintro ⟨b, hb, rfl⟩
          refine ⟨fun i hi => by simp [continuousPrependZeros, hi], ?_⟩
          change continuousDrop k (continuousPrependZeros k b) ∈ A
          convert hb using 1
          funext i
          simp [continuousDrop, continuousPrependZeros]
        · rintro ⟨hz, hd⟩
          exact ⟨continuousDrop k a, hd, prepend_drop_eq hz⟩
      rw [he]
      exact (measurableSet_continuousZeros k).inter ((measurable_continuousDrop k) hA)
  exact hc.comp continuousPoints_measurableEmbedding

@[simp] theorem continuousPrependPoints_mem_image (k j : ℕ) (a : ContinuousPoints)
    (B : Set ContinuousPoints) :
    continuousPrependPoints k a ∈ continuousPrependPoints j '' B ↔ k = j ∧ a ∈ B := by
  have hslice (k : ℕ) (a : ContinuousPoints) :
      continuousPrependPoints k a ∈ continuousExactZeros k := by
    rw [mem_continuousExactZeros_iff]
    exact ⟨fun i hi => by simp [continuousPrependPoints, continuousPrependZeros, hi],
      by simpa [continuousPrependPoints, continuousPrependZeros] using a.property.2.1⟩
  constructor
  · rintro ⟨b, hb, he⟩
    have hk := (mem_continuousExactZeros_iff _ k).mp (hslice k a)
    have hj := (mem_continuousExactZeros_iff _ j).mp (he ▸ hslice j b)
    have hkj : k = j := by
      rcases lt_trichotomy k j with h | h | h
      · exact (hk.2.ne' (hj.1 k h)).elim
      · exact h
      · exact (hj.2.ne' (hk.1 j h)).elim
    subst j
    exact ⟨rfl, (continuousPrependPoints_measurableEmbedding k).injective he ▸ hb⟩
  · rintro ⟨rfl, ha⟩
    exact ⟨a, ha, rfl⟩

/-- The invariant schedule is a geometric number of zeros followed by an
independent, positive and locally finite sequence. -/
theorem continuousSchedule_geometric_mixture (P : Measure ContinuousSchedule) [IsProbabilityMeasure P]
    (hzero : (P.restrict (continuousZeros 1)).map continuousTail = P (continuousZeros 1) • P)
    (ho : ∀ᵐ a ∂P, Monotone a) (hl : ∀ᵐ a ∂P, ContinuousLocallyFinite a)
    (hp : P (continuousZeros 1) < 1) :
    ∃ μ : Measure ContinuousPoints, IsProbabilityMeasure μ ∧
      P = Measure.sum (fun k => ((1 - P (continuousZeros 1)) * P (continuousZeros 1) ^ k) •
        μ.map (continuousPrependPoints k)) := by
  let p := P (continuousZeros 1)
  let R := P.restrict (continuousZeros 1)ᶜ
  let coeP : ContinuousPoints → ContinuousSchedule := fun a => a.val
  have hm : MeasurableEmbedding coeP := continuousPoints_measurableEmbedding
  have hrange : ∀ᵐ a ∂R, a ∈ range coeP := by
    have hz := ae_restrict_mem (μ := P) (measurableSet_continuousZeros 1).compl
    filter_upwards [ae_mono Measure.restrict_le_self ho, ae_mono Measure.restrict_le_self hl, hz] with a hao hal haz
    rw [continuousZeros_one] at haz
    exact ⟨⟨a, hao, pos_iff_ne_zero.mpr haz, hal⟩, rfl⟩
  have hR : R univ = 1 - p := by
    rw [Measure.restrict_apply_univ, measure_compl (measurableSet_continuousZeros 1) (measure_ne_top P _),
      measure_univ]
  have hp0 : 1 - p ≠ 0 := (tsub_pos_of_lt hp).ne'
  have hpT : 1 - p ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  let μ := (1 - p)⁻¹ • R.comap coeP
  have hmap : (R.comap coeP).map coeP = R := by
    have hset : range coeP =ᵐ[R] (univ : Set ContinuousSchedule) := eventuallyEq_univ.mpr hrange
    rw [hm.map_comap, Measure.restrict_congr_set hset, Measure.restrict_univ]
  have hμ : μ.map coeP = (1 - p)⁻¹ • R := by rw [Measure.map_smul _ hm.measurable.aemeasurable, hmap]
  have hμprob : IsProbabilityMeasure μ := by
    constructor
    rw [← show μ.map coeP univ = μ univ from Measure.map_apply_of_aemeasurable
      hm.measurable.aemeasurable MeasurableSet.univ, hμ, Measure.smul_apply, smul_eq_mul, hR,
      ENNReal.inv_mul_cancel hp0 hpT]
  have hrec : (1 - p) • μ.map coeP = R := by
    rw [hμ, smul_smul, ENNReal.mul_inv_cancel hp0 hpT, one_smul]
  have hd (k : ℕ) : P.restrict (continuousExactZeros k) =
      ((1 - p) * p ^ k) • μ.map (continuousPrependPoints k) := by
    have he := congrArg (Measure.map (continuousPrependZeros k))
      (continuous_exact_zeros_drop P hzero k)
    rw [Measure.map_map (measurable_continuousPrependZeros k) (measurable_continuousDrop k),
      Measure.map_smul _ (measurable_continuousPrependZeros k).aemeasurable] at he
    change (P.restrict (continuousExactZeros k)).map _ =
      p ^ k • R.map (continuousPrependZeros k) at he
    rw [← hrec, Measure.map_smul _ (measurable_continuousPrependZeros k).aemeasurable,
      Measure.map_map (measurable_continuousPrependZeros k) hm.measurable, smul_smul, mul_comm (p ^ k)] at he
    have hh : continuousPrependZeros k ∘ continuousDrop k =ᵐ[P.restrict (continuousExactZeros k)] id :=
      (ae_restrict_mem (measurableSet_continuousExactZeros k)).mono (fun _ ha => prepend_drop_eq ha.1)
    change (P.restrict (continuousExactZeros k)).map _ = _ at he
    rwa [Measure.map_congr hh, Measure.map_id] at he
  have hdisj : Pairwise (Disjoint on continuousExactZeros) := by
    intro k j hkj
    apply Set.disjoint_left.mpr
    intro a hak haj
    rw [mem_continuousExactZeros_iff] at hak haj
    rcases lt_or_gt_of_ne hkj with h | h
    · exact hak.2.ne' (haj.1 k h)
    · exact haj.2.ne' (hak.1 j h)
  have hcover := ae_mem_continuousExactZeros P hl
  refine ⟨μ, hμprob, ?_⟩
  have hset : (⋃ k, continuousExactZeros k) =ᵐ[P] (univ : Set ContinuousSchedule) :=
    eventuallyEq_univ.mpr hcover
  calc
    P = P.restrict (⋃ k, continuousExactZeros k) := by
      rw [Measure.restrict_congr_set hset, Measure.restrict_univ]
    _ = Measure.sum (fun k => P.restrict (continuousExactZeros k)) :=
      Measure.restrict_iUnion hdisj measurableSet_continuousExactZeros
    _ = _ := congrArg Measure.sum (funext hd)

/-- Realizable independent output blocks give a locally finite invariant
schedule with a geometric zero prefix and an unbounded first-arrival law. -/
theorem exists_geometric_regenerating_continuousSchedule (F Q : Measure ℝ≥0)
    [IsProbabilityMeasure F] [IsProbabilityMeasure Q]
    (hF : ∀ δ : ℝ≥0, 0 < δ → F (Iic δ) ≠ 0)
    (hpositive : ∃ b ∈ F.support, (0 : ℝ≥0) < b)
    (α : (n : ℕ) → ProbabilityMeasure (ContinuousBlock n))
    (hα : ∀ n, ∀ᵐ a ∂(α n : Measure (ContinuousBlock n)), continuousOrdered a)
    (hout : ∀ n, continuousOutput F (α n : Measure (ContinuousBlock n)) = continuousIidDepartures Q n)
    (hs : Integrable (fun t : ℝ≥0 => (t : ℝ)) F) (hq : Integrable (fun t : ℝ≥0 => (t : ℝ)) Q)
    (hm : (∫ t : ℝ≥0, (t : ℝ) ∂F) < (∫ t : ℝ≥0, (t : ℝ) ∂Q)) :
    ∃ (P : Measure ContinuousSchedule) (μ : Measure ContinuousPoints),
      IsProbabilityMeasure P ∧ IsProbabilityMeasure μ ∧
      (∀ n, P.map (fun a => continuousPrefix a n) = (α n : Measure (ContinuousBlock n))) ∧
      (P.prod F).map continuousFirstAndResidual = Q.prod P ∧
      0 < P (continuousZeros 1) ∧ P (continuousZeros 1) < 1 ∧
      ¬ BddAbove (P.map (fun a => a 0)).support ∧
      P = Measure.sum (fun k => ((1 - P (continuousZeros 1)) * P (continuousZeros 1) ^ k) •
        μ.map (continuousPrependPoints k)) := by
  obtain ⟨P, hP, ho, hpre, hinv⟩ := exists_regenerating_continuousSchedule F Q hF α hα hout
  have hl := continuousSchedule_locallyFinite F Q P ho (fun n => by rw [hpre]; exact hout n) hs hq hm
  have hz := continuousSchedule_regenerates_at_zero F Q P hinv hF
  rw [← continuousZeros_one] at hz
  have hp : 0 < P (continuousZeros 1) := by
    rw [continuousZeros_one]
    exact continuousSchedule_atom_zero_of_invariant F Q P hinv hF hpositive
  have hp1 := continuousSchedule_zero_mass_lt_one P hz hl
  obtain ⟨μ, hμ, hgeom⟩ := continuousSchedule_geometric_mixture P hz ho hl hp1
  let W := P.map (fun a : ContinuousSchedule => a 0)
  have hW : IsProbabilityMeasure W := FifoFeedback.probability_map (measurable_pi_apply 0).aemeasurable
  have hW0 : W {0} = P (continuousZeros 1) := by
    rw [show W = P.map (fun a : ContinuousSchedule => a 0) from rfl,
      Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton 0), continuousZeros_one]
    rfl
  have hWpos : 0 < W (Ioi 0) := by
    have he : Ioi (0 : ℝ≥0) = {0}ᶜ := by ext t; simp [pos_iff_ne_zero]
    rw [he, measure_compl (measurableSet_singleton 0) (measure_ne_top W _), measure_univ, hW0]
    exact tsub_pos_of_lt hp1
  obtain ⟨a, ha, has⟩ := ((frequently_ae_iff.mpr hWpos.ne').and_eventually
    (Measure.support_mem_ae (μ := W))).exists
  exact ⟨P, μ, hP, hμ, hpre, hinv, hp, hp1,
    continuousSchedule_first_unbounded F Q P hinv hF hpositive ⟨a, has, ha⟩, hgeom⟩

end FifoFeedback
