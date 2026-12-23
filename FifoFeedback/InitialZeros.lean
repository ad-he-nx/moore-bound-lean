module

public import FifoFeedback.InvariantSchedule
public import FifoFeedback.IdleSupport

@[expose] public section


/-! # Regeneration when the first departure is zero -/

namespace FifoFeedback

open MeasureTheory Set
open scoped ENNReal

def tailSchedule (a : Schedule) : Schedule := fun i => a (i + 1)

theorem tailSchedule_measurable : Measurable tailSchedule :=
  Measurable.of_eval (fun i => measurable_pi_apply (i + 1))

def initialZero (a : Schedule) : Prop := a 0 = 0

theorem initialZero_measurable : MeasurableSet {a : Schedule | initialZero a} :=
  (measurable_pi_apply 0) (measurableSet_singleton 0)

theorem ExactSchedule.firstArrival {F W : PMF ℕ} (E : ExactSchedule F (additiveOutput W F))
    (hf0 : F 0 ≠ 0)
    {α : PMF (Block 1)} (_hα : Ordered α)
    (hout : gapOutput F α = iidBlock (additiveOutput W F) 1)
    (hP : E.law.map (takePrefix 1) = α.toMeasure) :
    E.law.map (fun a : Schedule => a 0) = W.toMeasure := by
  have hW : α.map (fun a => a 0) = W := by
    apply additiveOutput_inj hf0
    rw [← one_gap, hout, iid_one_gap]
  have he := congrArg (Measure.map (fun a : Block 1 => a 0)) hP
  rw [Measure.map_map (measurable_of_countable _) (takePrefix_measurable 1), ← pmf_toMeasure_map _ (measurable_of_countable _), hW] at he
  exact he

theorem additiveOutput_zero (W F : PMF ℕ) : additiveOutput W F 0 = W 0 * F 0 := by
  rw [additiveOutput_apply, Finset.sum_range_one, Nat.sub_zero]

/-- Conditioning on a zero departure removes the leading zero arrival and
regenerates the whole schedule. -/
theorem ExactSchedule.regenerate_at_zero {F W : PMF ℕ}
    (E : ExactSchedule F (additiveOutput W F)) (hf0 : F 0 ≠ 0) :
    (E.law.restrict {a | initialZero a}).map tailSchedule = W 0 • E.law := by
  let _ : IsProbabilityMeasure E.law := E.prob
  ext B hB
  have hZ := initialZero_measurable
  have hpre := tailSchedule_measurable hB
  have hB0 : MeasurableSet (({0} : Set ℕ) ×ˢ B) :=
    (measurableSet_singleton 0).prod hB
  have he := congrArg (fun μ : Measure (ℕ × Schedule) => μ (({0} : Set ℕ) ×ˢ B)) E.invariant
  rw [Measure.map_apply measurable_firstGapAndResidual hB0, Measure.prod_prod,
    (additiveOutput W F).toMeasure_apply_singleton 0 (measurableSet_singleton 0),
    additiveOutput_zero] at he
  have hevent : firstGapAndResidual ⁻¹' (({0} : Set ℕ) ×ˢ B) =
      ((tailSchedule ⁻¹' B) ∩ {a | initialZero a}) ×ˢ ({0} : Set ℕ) := by
    ext ⟨a, s⟩
    simp only [mem_preimage, mem_prod, mem_singleton_iff, mem_inter_iff, mem_ofPred_eq,
      firstGapAndResidual, Nat.add_eq_zero_iff, initialZero]
    have ht : advanceSchedule a 0 = tailSchedule a := by
      funext i
      simp [advanceSchedule, tailSchedule]
    constructor
    · rintro ⟨⟨ha, hs⟩, hb⟩
      exact ⟨⟨by simpa [ha, hs, ht] using hb, ha⟩, hs⟩
    · rintro ⟨⟨hb, ha⟩, hs⟩
      exact ⟨⟨ha, hs⟩, by simpa [ha, hs, ht] using hb⟩
  rw [hevent, Measure.prod_prod, F.toMeasure_apply_singleton 0 (measurableSet_singleton 0)] at he
  rw [Measure.map_apply tailSchedule_measurable hB, Measure.restrict_apply hpre,
    Measure.smul_apply, smul_eq_mul]
  have hc : E.law ((tailSchedule ⁻¹' B) ∩ {a | initialZero a}) * F 0 =
      (W 0 * E.law B) * F 0 := he.trans (by ac_rfl)
  calc
    _ = (F 0)⁻¹ * (F 0 * E.law ((tailSchedule ⁻¹' B) ∩ {a | initialZero a})) :=
      (ENNReal.inv_mul_cancel_left hf0 (F.apply_ne_top _)).symm
    _ = _ := by
      rw [mul_comm (F 0), hc, mul_comm (W 0 * E.law B), ENNReal.inv_mul_cancel_left hf0 (F.apply_ne_top _)]

def leadingZeros (n : ℕ) : Set Schedule :=
  {a | ∀ i < n, a i = 0}

theorem leadingZeros_measurable (n : ℕ) : MeasurableSet (leadingZeros n) := by
  have he : leadingZeros n = ⋂ i : ℕ, {a : Schedule | i < n → a i = 0} := by
    ext a
    simp [leadingZeros]
  rw [he]
  exact MeasurableSet.iInter (fun i => (measurable_pi_apply i : Measurable (fun a : Schedule => a i))
    (({v : ℕ | i < n → v = 0}).to_countable.measurableSet))

def dropSchedule (n : ℕ) (a : Schedule) : Schedule := fun i => a (n + i)

theorem dropSchedule_measurable (n : ℕ) : Measurable (dropSchedule n) :=
  Measurable.of_eval (fun _ => measurable_pi_apply _)

private theorem leadingZeros_succ (n : ℕ) :
    leadingZeros (n + 1) = tailSchedule ⁻¹' leadingZeros n ∩ {a | initialZero a} := by
  ext a
  constructor
  · intro h
    exact ⟨fun i hi => h (i + 1) (by omega), h 0 (Nat.succ_pos n)⟩
  · rintro ⟨h, h0⟩ i hi
    cases i with
    | zero => exact h0
    | succ i => exact h i (by omega)

/-- The remaining schedule after any specified number of initial zeros
has its original law, with the expected geometric weight. -/
theorem leadingZeros_drop {P : Measure Schedule} {p : ℝ≥0∞}
    (h : (P.restrict {a | initialZero a}).map tailSchedule = p • P) (n : ℕ) :
    (P.restrict (leadingZeros n)).map (dropSchedule n) = p ^ n • P := by
  induction n with
  | zero =>
    have hs : leadingZeros 0 = univ := by ext a; simp [leadingZeros]
    have hd : dropSchedule 0 = id := by funext a i; simp [dropSchedule]
    simp [hs, hd]
  | succ n ih =>
    have hc : dropSchedule (n + 1) = dropSchedule n ∘ tailSchedule := by
      funext a i
      simp only [dropSchedule, tailSchedule, Function.comp_apply]
      congr 1
      omega
    rw [leadingZeros_succ, ← Measure.restrict_restrict (tailSchedule_measurable (leadingZeros_measurable n)),
      hc, ← Measure.map_map (dropSchedule_measurable n) tailSchedule_measurable,
      ← Measure.restrict_map tailSchedule_measurable (leadingZeros_measurable n), h,
      Measure.restrict_smul, Measure.map_smul _ (dropSchedule_measurable n).aemeasurable, ih, smul_smul, pow_succ, mul_comm p]

end FifoFeedback
