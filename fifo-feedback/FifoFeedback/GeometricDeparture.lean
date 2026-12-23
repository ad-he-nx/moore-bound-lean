module

public import FifoFeedback.CountsToArrivals

@[expose] public section

set_option backward.privateInPublic true


/-! # Geometric departures and the residual arrival schedule -/

namespace FifoFeedback

open MeasureTheory Set
open scoped ENNReal

private noncomputable def firstDeparture (g : SlotCounts) (k : ℕ) : ℕ :=
  countsToArrivals g 0 + k

private noncomputable def departureResidual (g : SlotCounts) (k : ℕ) : Schedule :=
  advanceSchedule (countsToArrivals g) (firstDeparture g k)

private theorem firstDeparture_measurable (k : ℕ) : Measurable (firstDeparture · k) :=
  ((measurable_pi_apply 0).comp countsToArrivals_measurable).add_const k

private theorem departureResidual_measurable (k : ℕ) : Measurable (departureResidual · k) :=
  measurable_snd.comp (measurable_firstGapAndResidual.comp
    (countsToArrivals_measurable.prodMk measurable_const))

private theorem zero_arrival_iff {g : SlotCounts} (hg : UnboundedCounts g) :
    countsToArrivals g 0 = 0 ↔ 0 < g 0 := by
  rw [← Nat.le_zero, countsToArrivals_spec hg, arrivalsBy_zero]

private theorem firstDeparture_carry {g : SlotCounts} (hg : UnboundedCounts g) (k : ℕ) :
    firstDeparture g k = 1 + firstDeparture (carryCount g) (if g 0 = 0 then k else k - 1) ∨
      (g 0 ≠ 0 ∧ k = 0) := by
  unfold firstDeparture
  rw [countsToArrivals_carry hg]
  by_cases h0 : g 0 = 0
  · have h := (zero_arrival_iff hg).not.mpr (by omega)
    simp only [if_pos h0]
    exact Or.inl (by omega)
  · by_cases hk : k = 0
    · exact Or.inr ⟨h0, hk⟩
    · have h := (zero_arrival_iff hg).mpr (Nat.pos_of_ne_zero h0)
      simp only [if_neg h0]
      exact Or.inl (by omega)

private theorem departureResidual_carry {g : SlotCounts} (hg : UnboundedCounts g) (k : ℕ)
    (h : g 0 = 0 ∨ k ≠ 0) :
    departureResidual g k = departureResidual (carryCount g) (if g 0 = 0 then k else k - 1) := by
  have he := (firstDeparture_carry hg k).resolve_right (fun hh => h.elim hh.1 (fun hk => hk hh.2))
  funext i
  unfold departureResidual advanceSchedule
  rw [countsToArrivals_carry hg, he]
  simp only
  omega

private theorem departureResidual_zero {g : SlotCounts} (hg : UnboundedCounts g) (h0 : 0 < g 0) :
    departureResidual g 0 = countsToArrivals (removeCount g) := by
  rw [departureResidual, firstDeparture, (zero_arrival_iff hg).mpr h0, Nat.zero_add,
    countsToArrivals_remove hg h0]
  funext i
  simp [advanceSchedule, tailSchedule]

private noncomputable def departureTest (F : PMF ℕ) (v : Schedule → ℝ≥0∞)
    (t : ℕ) (g : SlotCounts) : ℝ≥0∞ :=
  ∑' k, F k * if firstDeparture g k = t then v (departureResidual g k) else 0

private theorem departureTest_measurable (F : PMF ℕ) {v : Schedule → ℝ≥0∞}
    (hv : Measurable v) (t : ℕ) : Measurable (departureTest F v t) := by
  unfold departureTest
  refine Measurable.tsum (fun k => measurable_const.mul ?_)
  exact (hv.comp (departureResidual_measurable k)).ite
    (firstDeparture_measurable k (measurableSet_singleton t)) measurable_const

private theorem departureTest_zero {s : ℝ} (hs : 0 < s) (hs1 : s < 1) (v : Schedule → ℝ≥0∞)
    {g : SlotCounts} (hg : UnboundedCounts g) :
    departureTest (geometricLaw (1 - s) (sub_nonneg.mpr hs1.le) (by linarith)) v 0 g =
      successMass s g * v (countsToArrivals (removeCount g)) := by
  unfold departureTest successMass
  rw [tsum_eq_single 0]
  · by_cases h0 : g 0 = 0
    · have h := (zero_arrival_iff hg).not.mpr (by omega)
      simp [h0, firstDeparture, h]
    · have hg0 := Nat.pos_of_ne_zero h0
      rw [if_neg h0, if_pos (by simp [firstDeparture, (zero_arrival_iff hg).mpr hg0]),
        departureResidual_zero hg hg0, geometricLaw_zero, sub_sub_cancel]
  · intro k hk
    rw [if_neg (by unfold firstDeparture; omega), mul_zero]

private theorem departureTest_succ {s : ℝ} (hs : 0 < s) (hs1 : s < 1) (v : Schedule → ℝ≥0∞)
    {g : SlotCounts} (hg : UnboundedCounts g) (t : ℕ) :
    let F := geometricLaw (1 - s) (sub_nonneg.mpr hs1.le) (by linarith)
    departureTest F v (t + 1) g = failMass s g * departureTest F v t (carryCount g) := by
  dsimp only
  let F := geometricLaw (1 - s) (sub_nonneg.mpr hs1.le) (by linarith)
  change departureTest F v (t + 1) g = failMass s g * departureTest F v t (carryCount g)
  by_cases h0 : g 0 = 0
  · rw [failMass, if_pos h0, one_mul]
    unfold departureTest
    apply tsum_congr
    intro k
    have he := (firstDeparture_carry hg k).resolve_right (fun h => h.1 h0)
    have hf : firstDeparture g k = t + 1 ↔ firstDeparture (carryCount g) k = t := by
      rw [he, if_pos h0]
      omega
    have hr : departureResidual g k = departureResidual (carryCount g) k := by
      simpa only [if_pos h0] using departureResidual_carry hg k (Or.inl h0)
    simp only [hf, hr]
  · rw [failMass, if_neg h0]
    unfold departureTest
    rw [tsum_eq_zero_add' ENNReal.summable]
    have he : firstDeparture g 0 ≠ t + 1 := by
      simp [firstDeparture, (zero_arrival_iff hg).mpr (Nat.pos_of_ne_zero h0)]
    rw [if_neg he, mul_zero, zero_add, ← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro k
    have hn : k + 1 ≠ 0 := Nat.succ_ne_zero k
    have he := (firstDeparture_carry hg (k + 1)).resolve_right (fun h => hn h.2)
    have hf : firstDeparture g (k + 1) = t + 1 ↔ firstDeparture (carryCount g) k = t := by
      rw [he, if_neg h0, Nat.add_sub_cancel]
      omega
    have hr : departureResidual g (k + 1) = departureResidual (carryCount g) k := by
      simpa only [if_neg h0, Nat.add_sub_cancel] using departureResidual_carry hg (k + 1) (Or.inr hn)
    simp only [hf, hr]
    rw [show F (k + 1) = ENNReal.ofReal (1 - s) * F k from geometricLaw_succ _ _ _, mul_assoc]

theorem geometric_departure_test {p s : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hs : 0 < s) (hs1 : s < 1) {v : Schedule → ℝ≥0∞} (hv : Measurable v) (t : ℕ) :
    let F := geometricLaw (1 - s) (sub_nonneg.mpr hs1.le) (by linarith)
    let Q := geometricLaw (1 - p * s) (sub_nonneg.mpr ((mul_le_of_le_one_right hp.le hs1.le).trans hp1.le))
      (sub_lt_self _ (mul_pos hp hs))
    let P := geometricLaw p hp.le hp1
    let B := geometricLaw (p * s) (mul_nonneg hp.le hs.le) ((mul_le_of_le_one_right hp.le hs1.le).trans_lt hp1)
    (∫⁻ g, departureTest F v t g ∂countLaw P B) =
      Q t * ∫⁻ g, v (countsToArrivals g) ∂countLaw P B := by
  dsimp only
  let F := geometricLaw (1 - s) (sub_nonneg.mpr hs1.le) (by linarith)
  let Q := geometricLaw (1 - p * s) (sub_nonneg.mpr ((mul_le_of_le_one_right hp.le hs1.le).trans hp1.le))
      (sub_lt_self _ (mul_pos hp hs))
  let P := geometricLaw p hp.le hp1
  let B := geometricLaw (p * s) (mul_nonneg hp.le hs.le) ((mul_le_of_le_one_right hp.le hs1.le).trans_lt hp1)
  have hb1 : p * s < 1 := (mul_le_of_le_one_right hp.le hs1.le).trans_lt hp1
  have hbfin : mean B ≠ ⊤ := by rw [geometricLaw_mean]; exact ENNReal.ofReal_ne_top
  have hbpos : 0 < (mean B).toReal := by
    rw [geometricLaw_mean, ENNReal.toReal_ofReal (by positivity)]
    exact div_pos (mul_pos hp hs) (sub_pos.mpr hb1)
  have hunb := countLaw_unbounded P B hbfin hbpos
  change (∫⁻ g, departureTest F v t g ∂countLaw P B) = Q t * _
  have hv' : Measurable (fun g : SlotCounts => v (countsToArrivals g)) :=
    hv.comp countsToArrivals_measurable
  induction t with
  | zero =>
    rw [lintegral_congr_ae (hunb.mono (fun _ hg => departureTest_zero hs hs1 v hg)),
      lintegral_geometric_success hp.le hp1 hs.le hs1.le hv',
      geometricLaw_zero, sub_sub_cancel]
  | succ t ih =>
    rw [lintegral_congr_ae (hunb.mono (fun _ hg => departureTest_succ hs hs1 v hg t)),
      lintegral_geometric_failure hp.le hp1 hs.le hs1.le (departureTest_measurable F hv t), ih,
      geometricLaw_succ, mul_assoc]

/-- Geometric service and independent geometric arrival batches yield a
geometric departure gap and regenerate the entire arrival schedule. -/
theorem geometric_residual_invariant {p s : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hs : 0 < s) (hs1 : s < 1) :
    let F := geometricLaw (1 - s) (sub_nonneg.mpr hs1.le) (by linarith)
    let Q := geometricLaw (1 - p * s) (sub_nonneg.mpr ((mul_le_of_le_one_right hp.le hs1.le).trans hp1.le))
      (sub_lt_self _ (mul_pos hp hs))
    let P := geometricLaw p hp.le hp1
    let B := geometricLaw (p * s) (mul_nonneg hp.le hs.le) ((mul_le_of_le_one_right hp.le hs1.le).trans_lt hp1)
    let A := (countLaw P B).map countsToArrivals
    (A.prod F.toMeasure).map firstGapAndResidual = Q.toMeasure.prod A := by
  dsimp only
  let F := geometricLaw (1 - s) (sub_nonneg.mpr hs1.le) (by linarith)
  let Q := geometricLaw (1 - p * s) (sub_nonneg.mpr ((mul_le_of_le_one_right hp.le hs1.le).trans hp1.le))
      (sub_lt_self _ (mul_pos hp hs))
  let P := geometricLaw p hp.le hp1
  let B := geometricLaw (p * s) (mul_nonneg hp.le hs.le) ((mul_le_of_le_one_right hp.le hs1.le).trans_lt hp1)
  let A := (countLaw P B).map countsToArrivals
  let L := (A.prod F.toMeasure).map firstGapAndResidual
  let R := Q.toMeasure.prod A
  change L = R
  apply Measure.ext
  intro C hC
  have hC' (t : ℕ) : MeasurableSet (Prod.mk t ⁻¹' C) := measurable_prodMk_left hC
  have hrect (t : ℕ) :
      L (({t} : Set ℕ) ×ˢ (Prod.mk t ⁻¹' C)) = R (({t} : Set ℕ) ×ˢ (Prod.mk t ⁻¹' C)) := by
    let U := Prod.mk t ⁻¹' C
    let v := U.indicator (1 : Schedule → ℝ≥0∞)
    have hv : Measurable v := measurable_const.indicator (hC' t)
    have hT : MeasurableSet (({t} : Set ℕ) ×ˢ U) := (measurableSet_singleton _).prod (hC' t)
    have hpA : Measurable (Prod.map countsToArrivals (id : ℕ → ℕ)) :=
      countsToArrivals_measurable.prodMap measurable_id
    have hL : L (({t} : Set ℕ) ×ˢ U) = ∫⁻ g, departureTest F v t g ∂countLaw P B := by
      rw [show L = (A.prod F.toMeasure).map firstGapAndResidual from rfl,
        show A.prod F.toMeasure = ((countLaw P B).prod F.toMeasure).map (Prod.map countsToArrivals id) by
          rw [← Measure.map_prod_map _ _ countsToArrivals_measurable measurable_id, Measure.map_id],
        Measure.map_map measurable_firstGapAndResidual hpA,
        Measure.map_apply (measurable_firstGapAndResidual.comp hpA) hT,
        Measure.prod_apply ((measurable_firstGapAndResidual.comp hpA) hT)]
      apply lintegral_congr
      intro g
      rw [F.toMeasure_apply ((measurable_prodMk_left)
        ((measurable_firstGapAndResidual.comp hpA) hT)), departureTest]
      apply tsum_congr
      intro k
      have he : k ∈ Prod.mk g ⁻¹' ((firstGapAndResidual ∘ Prod.map countsToArrivals id) ⁻¹'
          (({t} : Set ℕ) ×ˢ U)) ↔ firstDeparture g k = t ∧ departureResidual g k ∈ U := by
        change (firstDeparture g k ∈ ({t} : Set ℕ) ∧ departureResidual g k ∈ U) ↔ _
        rw [Set.mem_singleton_iff]
      by_cases hk : firstDeparture g k = t
      · by_cases hu : departureResidual g k ∈ U <;> simp [Set.indicator, v, he, hk, hu]
      · simp [Set.indicator, v, he, hk]
    rw [hL, geometric_departure_test hp hp1 hs hs1 hv, show R = Q.toMeasure.prod A from rfl,
      Measure.prod_prod, Q.toMeasure_apply_singleton _ (measurableSet_singleton _)]
    rw [show A U = ∫⁻ g, v (countsToArrivals g) ∂countLaw P B by
      rw [← lintegral_map hv countsToArrivals_measurable, lintegral_indicator_one (hC' t)]]
  let T (t : ℕ) := ({t} : Set ℕ) ×ˢ (Prod.mk t ⁻¹' C)
  have hT (t : ℕ) : MeasurableSet (T t) := (measurableSet_singleton _).prod (hC' t)
  have hd : Pairwise (fun i j => Disjoint (T i) (T j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hx hy
    exact hij ((Set.mem_singleton_iff.mp hx.1).symm.trans (Set.mem_singleton_iff.mp hy.1))
  have he : C = ⋃ t, T t := by
    ext x
    constructor
    · intro hx
      exact mem_iUnion.mpr ⟨x.1, ⟨rfl, hx⟩⟩
    · intro hx
      obtain ⟨t, h1, h2⟩ := mem_iUnion.mp hx
      have h := Set.mem_singleton_iff.mp h1
      change (t, x.2) ∈ C at h2
      rw [← h] at h2
      exact h2
  rw [he, measure_iUnion hd hT, measure_iUnion hd hT]
  exact tsum_congr hrect

end FifoFeedback
