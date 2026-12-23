module

public import FifoFeedback.GeometricCountKernel
public import FifoFeedback.CountShift

@[expose] public section


/-! # Reading an ordered arrival schedule from slot counts -/

namespace FifoFeedback

open MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology

def arrivalsBy (g : SlotCounts) (t : ℕ) : ℕ := countThrough (t + 1) g

theorem arrivalsBy_measurable (t : ℕ) : Measurable (fun g => arrivalsBy g t) :=
  countThrough_measurable _

theorem arrivalsBy_mono (g : SlotCounts) : Monotone (arrivalsBy g) := by
  apply monotone_nat_of_le_succ
  intro t
  unfold arrivalsBy countThrough
  rw [Finset.sum_range_succ (n := t + 1)]
  exact Nat.le_add_right _ _

def UnboundedCounts (g : SlotCounts) : Prop := ∀ n, ∃ t, n < arrivalsBy g t

theorem unboundedCounts_measurable : MeasurableSet {g | UnboundedCounts g} := by
  have he : {g | UnboundedCounts g} =
      ⋂ n : ℕ, ⋃ t : ℕ, {g | n < arrivalsBy g t} := by
    ext g
    simp [UnboundedCounts]
  rw [he]
  exact MeasurableSet.iInter (fun n => MeasurableSet.iUnion (fun t =>
    arrivalsBy_measurable t ((Ioi n : Set ℕ).to_countable.measurableSet)))

noncomputable def countsToArrivals (g : SlotCounts) (i : ℕ) : ℕ := by
  classical
  exact if h : ∃ t, i < arrivalsBy g t then Nat.find h else 0

theorem countsToArrivals_spec {g : SlotCounts} (hg : UnboundedCounts g) (i t : ℕ) :
    countsToArrivals g i ≤ t ↔ i < arrivalsBy g t := by
  classical
  rw [countsToArrivals, dif_pos (hg i)]
  exact ⟨fun h => (Nat.find_spec (hg i)).trans_le (arrivalsBy_mono g h), Nat.find_min' (hg i)⟩

theorem countsToArrivals_ordered {g : SlotCounts} (hg : UnboundedCounts g) :
    Monotone (countsToArrivals g) := by
  intro i j hij
  apply (countsToArrivals_spec hg _ _).mpr
  exact hij.trans_lt ((countsToArrivals_spec hg j _).mp le_rfl)

private theorem firstArrival_event (i t : ℕ) :
    MeasurableSet {g : SlotCounts | i < arrivalsBy g t} :=
  arrivalsBy_measurable t ((Ioi i : Set ℕ).to_countable.measurableSet)

theorem countsToArrivals_measurable : Measurable countsToArrivals := by
  classical
  apply measurable_pi_lambda
  intro i
  apply measurable_to_countable'
  intro t
  let E (j : ℕ) := {g : SlotCounts | i < arrivalsBy g j}
  let N := (⋃ j, E j)ᶜ
  have hE (j : ℕ) : MeasurableSet (E j) := firstArrival_event i j
  have hN : MeasurableSet N := (MeasurableSet.iUnion hE).compl
  have hfin : MeasurableSet (E t ∩ ⋂ j : Fin t, (E j.val)ᶜ) :=
    (hE _).inter (MeasurableSet.iInter (fun j => (hE j.val).compl))
  have he : (fun g => countsToArrivals g i) ⁻¹' {t} =
      (E t ∩ ⋂ j : Fin t, (E j.val)ᶜ) ∪ (if t = 0 then N else ∅) := by
    ext g
    have hnot : g ∈ N ↔ ¬ ∃ j, i < arrivalsBy g j := by simp [N, E]
    by_cases h : ∃ j, i < arrivalsBy g j
    · have heq : Nat.find h = t ↔ i < arrivalsBy g t ∧ ∀ j : Fin t, ¬ i < arrivalsBy g j.val := by
        constructor
        · rintro rfl
          exact ⟨Nat.find_spec h, fun j => Nat.find_min h j.isLt⟩
        · rintro ⟨ht, hj⟩
          apply le_antisymm (Nat.find_min' h ht)
          by_contra! hlt
          exact hj ⟨_, hlt⟩ (Nat.find_spec h)
      rw [mem_preimage, mem_singleton_iff, countsToArrivals, dif_pos h, heq]
      by_cases ht : t = 0 <;> simp [E, ht, hnot, h, not_lt]
    · have hle (j : ℕ) : arrivalsBy g j ≤ i := le_of_not_gt (fun hj => h ⟨j, hj⟩)
      by_cases ht : t = 0 <;> simp [countsToArrivals, E, ht, hnot, h, hle, eq_comm]
  rw [he]
  exact hfin.union (by split <;> simp_all)

theorem arrivalsBy_zero (g : SlotCounts) : arrivalsBy g 0 = g 0 := by
  simp [arrivalsBy, countThrough]

theorem arrivalsBy_carry (g : SlotCounts) (t : ℕ) :
    arrivalsBy (carryCount g) t = arrivalsBy g (t + 1) := by
  have h0 : carryCount g 0 = g 0 + g 1 := pushCount_zero _ _
  have hs (j : ℕ) : carryCount g (j + 1) = g (j + 2) := by
    rw [carryCount, pushCount_succ, dropSchedule, Nat.add_comm 2 j]
  induction t with
  | zero => simp [arrivalsBy, countThrough, h0, Finset.sum_range_succ]
  | succ t ih =>
    change countThrough (t + 1 + 1) (carryCount g) = countThrough (t + 1 + 1 + 1) g
    unfold countThrough
    rw [Finset.sum_range_succ, Finset.sum_range_succ (n := t + 1 + 1)]
    change arrivalsBy (carryCount g) t + carryCount g (t + 1) =
      arrivalsBy g (t + 1) + g (t + 2)
    rw [ih, hs]

theorem arrivalsBy_remove {g : SlotCounts} (h0 : 0 < g 0) (t : ℕ) :
    arrivalsBy (removeCount g) t = arrivalsBy g t - 1 := by
  have hzero : removeCount g 0 = g 0 - 1 := pushCount_zero _ _
  have hs (j : ℕ) : removeCount g (j + 1) = g (j + 1) := pushCount_succ _ _ _
  induction t with
  | zero => rw [arrivalsBy_zero, arrivalsBy_zero, hzero]
  | succ t ih =>
    change countThrough (t + 1 + 1) (removeCount g) = countThrough (t + 1 + 1) g - 1
    unfold countThrough
    rw [Finset.sum_range_succ (n := t + 1), Finset.sum_range_succ (n := t + 1)]
    change arrivalsBy (removeCount g) t + removeCount g (t + 1) =
      arrivalsBy g t + g (t + 1) - 1
    have hle := (arrivalsBy_mono g (Nat.zero_le t))
    rw [arrivalsBy_zero] at hle
    rw [ih, hs]
    omega

theorem carryCount_unbounded {g : SlotCounts} (hg : UnboundedCounts g) :
    UnboundedCounts (carryCount g) := by
  intro n
  obtain ⟨t, ht⟩ := hg n
  exact ⟨t, by rw [arrivalsBy_carry]; exact ht.trans_le (arrivalsBy_mono g (Nat.le_succ t))⟩

theorem removeCount_unbounded {g : SlotCounts} (hg : UnboundedCounts g) (h0 : 0 < g 0) :
    UnboundedCounts (removeCount g) := by
  intro n
  obtain ⟨t, ht⟩ := hg (n + 1)
  exact ⟨t, by rw [arrivalsBy_remove h0]; omega⟩

theorem countsToArrivals_carry {g : SlotCounts} (hg : UnboundedCounts g) :
    countsToArrivals (carryCount g) = fun i => countsToArrivals g i - 1 := by
  funext i
  apply le_antisymm
  · apply (countsToArrivals_spec (carryCount_unbounded hg) _ _).mpr
    rw [arrivalsBy_carry]
    apply (countsToArrivals_spec hg _ _).mp
    omega
  · have h := (countsToArrivals_spec (carryCount_unbounded hg) i _).mp le_rfl
    rw [arrivalsBy_carry] at h
    have h' := (countsToArrivals_spec hg _ _).mpr h
    omega

theorem countsToArrivals_remove {g : SlotCounts} (hg : UnboundedCounts g) (h0 : 0 < g 0) :
    countsToArrivals (removeCount g) = tailSchedule (countsToArrivals g) := by
  funext i
  have h (t : ℕ) : countsToArrivals (removeCount g) i ≤ t ↔ countsToArrivals g (i + 1) ≤ t := by
    rw [countsToArrivals_spec (removeCount_unbounded hg h0), countsToArrivals_spec hg,
      arrivalsBy_remove h0]
    omega
  exact le_antisymm ((h _).mpr le_rfl) ((h _).mp le_rfl)

theorem countLaw_unbounded (P B : PMF ℕ) (hB : mean B ≠ ⊤) (hBpos : 0 < (mean B).toReal) :
    ∀ᵐ g ∂countLaw P B, UnboundedCounts g := by
  have hS := iidSchedule_slln B (mean_integral hB).1
  rw [(mean_integral hB).2] at hS
  have hP : ∀ᵐ x : ℕ × SlotCounts ∂P.toMeasure.prod (iidSchedule B),
      UnboundedCounts (pushCount x.1 x.2) := by
    have hsnd : (P.toMeasure.prod (iidSchedule B)).map Prod.snd = iidSchedule B := Measure.snd_prod
    rw [← hsnd] at hS
    have hh := ae_of_ae_map (μ := P.toMeasure.prod (iidSchedule B)) measurable_snd.aemeasurable hS
    filter_upwards [hh] with x hx
    intro n
    have hev : ∀ᶠ t : ℕ in atTop,
        (mean B).toReal / 2 < (∑ j ∈ Finset.range t, (x.2 j : ℝ)) / t :=
      hx (Ioi_mem_nhds (by linarith))
    obtain ⟨T, hT⟩ := exists_nat_gt ((n : ℝ) / ((mean B).toReal / 2))
    obtain ⟨t, ht, htT, ht0⟩ := (hev.and ((eventually_ge_atTop T).and (eventually_gt_atTop (0 : ℕ)))).exists
    refine ⟨t, ?_⟩
    have hm := (lt_div_iff₀ (show (0 : ℝ) < t by exact_mod_cast ht0)).mp ht
    have hn := (div_lt_iff₀ (show 0 < (mean B).toReal / 2 by positivity)).mp hT
    have htT' : (T : ℝ) ≤ t := by exact_mod_cast htT
    have hle := mul_le_mul_of_nonneg_left htT' (show 0 ≤ (mean B).toReal / 2 by positivity)
    have hsum : n < ∑ j ∈ Finset.range t, x.2 j := by
      exact_mod_cast (show (n : ℝ) < ((∑ j ∈ Finset.range t, x.2 j : ℕ) : ℝ) by
        rw [Nat.cast_sum]
        nlinarith)
    unfold arrivalsBy countThrough
    rw [Finset.sum_range_succ']
    simp only [pushCount_zero, pushCount_succ]
    omega
  rw [countLaw]
  exact (ae_map_iff pushCount_measurable.aemeasurable unboundedCounts_measurable).mpr hP

end FifoFeedback
