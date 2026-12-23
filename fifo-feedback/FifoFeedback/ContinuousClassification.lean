module

public import FifoFeedback.ContinuousFiniteClassification
public import FifoFeedback.ContinuousInfiniteCapacity

@[expose] public section


/-! # Continuous-time cases of the FIFO feedback classification -/

namespace FifoFeedback

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- An absolutely continuous law has differential entropy `-∞` when the
positive part of its log density has infinite integral. For finite mean,
the negative part is integrable by `continuousNegLogDensity_pos_integrable`. -/
def ContinuousNegativeInfiniteEntropy (F : Measure ℝ≥0) : Prop :=
  F ≪ continuousTimeMeasure ∧
    (∫⁻ s, ENNReal.ofReal (max (continuousLogDensity F s) 0) ∂F) = ⊤

theorem continuous_not_finiteEntropy_iff (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hm : continuousMean F ≠ ⊤) :
    ¬ ContinuousFiniteEntropy F ↔
      (¬ F ≪ continuousTimeMeasure) ∨ ContinuousNegativeInfiniteEntropy F := by
  by_cases hF : F ≪ continuousTimeMeasure
  · have hneg := continuousNegLogDensity_pos_integrable F hF hm
    let g := continuousLogDensity F
    let gPos (s : ℝ≥0) := max (g s) 0
    let gNeg (s : ℝ≥0) := max (-g s) 0
    have hg := measurable_continuousLogDensity F
    have hpos : Integrable gPos F ↔ Integrable g F := by
      constructor
      · intro h
        refine (h.sub hneg).congr (ae_of_all _ (fun s => ?_))
        change gPos s - gNeg s = g s
        dsimp [gPos, gNeg]
        by_cases hs : 0 ≤ g s
        · rw [max_eq_left hs, max_eq_right (neg_nonpos.mpr hs), sub_zero]
        · rw [max_eq_right (le_of_not_ge hs), max_eq_left (neg_nonneg.mpr (le_of_not_ge hs)),
            zero_sub, neg_neg]
      · intro h
        refine h.abs.mono' (hg.max measurable_const).aestronglyMeasurable (ae_of_all _ (fun s => ?_))
        change ‖max (g s) 0‖ ≤ |g s|
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
        exact max_le (le_abs_self _) (abs_nonneg _)
    have hi : Integrable gPos F ↔ (∫⁻ s, ENNReal.ofReal (gPos s) ∂F) < ⊤ := by
      exact ⟨fun h => (hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun s => le_max_right (g s) 0))).mp h.2,
        fun h => ⟨(hg.max measurable_const).aestronglyMeasurable,
          (hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun s => le_max_right (g s) 0))).mpr h⟩⟩
    simp only [ContinuousFiniteEntropy, hF, true_and, not_true_eq_false, false_or,
      ContinuousNegativeInfiniteEntropy]
    change (¬ Integrable g F) ↔ (∫⁻ s, ENNReal.ofReal (gPos s) ∂F) = ⊤
    rw [← hpos, hi, not_lt, top_le_iff]
  · simp [ContinuousFiniteEntropy, hF]

theorem continuous_singularPart_ne_zero_iff (F : Measure ℝ≥0) [IsProbabilityMeasure F] :
    F.singularPart continuousTimeMeasure ≠ 0 ↔ ¬ F ≪ continuousTimeMeasure :=
  not_congr (Measure.singularPart_eq_zero F continuousTimeMeasure)

/-- At an interior packet rate, finite differential entropy gives the
shifted-exponential equality case. The two capacities are infinite for a
nonzero singular component or differential entropy `-∞`. -/
theorem continuousFixedRateClassification (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hm : continuousMean F ≠ ⊤) {rate : ℝ} (hI : continuousInterior F rate) :
    (ContinuousFiniteEntropy F →
      (continuousCapacityAt F .none rate = continuousCapacityAt F .full rate ↔
        ShiftedExponentialService F) ∧
      (¬ ShiftedExponentialService F →
        continuousCapacityAt F .none rate < continuousCapacityAt F .full rate)) ∧
    (F.singularPart continuousTimeMeasure ≠ 0 ∨ ContinuousNegativeInfiniteEntropy F →
      continuousCapacityAt F .none rate = ⊤ ∧ continuousCapacityAt F .full rate = ⊤) := by
  constructor
  · intro hF
    have h := continuousCapacityAt_eq_iff_shiftedExponential F hF hm hI
    exact ⟨h, fun hn => lt_of_le_of_ne (continuousCapacityAt_le_full F .none rate)
      (fun he => hn (h.mp he))⟩
  · intro hF
    have hn := (continuous_not_finiteEntropy_iff F hm).mpr
      (hF.imp (continuous_singularPart_ne_zero_iff F).mp id)
    exact ⟨continuousCapacityAt_eq_top_of_not_finiteEntropy F hm hn hI .none,
      continuousCapacityAt_eq_top_of_not_finiteEntropy F hm hn hI .full⟩

/-- The same classification for codes with arbitrary expected time budgets. -/
theorem continuousOptimizedClassification (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hm : continuousMean F ≠ ⊤) (hs : 0 < (continuousMean F).toReal) :
    (ContinuousFiniteEntropy F →
      (continuousCapacity F .none = continuousCapacity F .full ↔
        ShiftedExponentialService F) ∧
      (¬ ShiftedExponentialService F →
        continuousCapacity F .none < continuousCapacity F .full)) ∧
    (F.singularPart continuousTimeMeasure ≠ 0 ∨ ContinuousNegativeInfiniteEntropy F →
      continuousCapacity F .none = ⊤ ∧ continuousCapacity F .full = ⊤) := by
  constructor
  · intro hF
    have h := continuousCapacity_eq_iff_shiftedExponential F hF hm hs
    exact ⟨h, fun hn => lt_of_le_of_ne (continuousCapacity_le_full F .none)
      (fun he => hn (h.mp he))⟩
  · intro hF
    have hn := (continuous_not_finiteEntropy_iff F hm).mpr
      (hF.imp (continuous_singularPart_ne_zero_iff F).mp id)
    exact ⟨continuousCapacity_eq_top_of_not_finiteEntropy F hm hn .none,
      continuousCapacity_eq_top_of_not_finiteEntropy F hm hn .full⟩

end FifoFeedback
