module

public import FifoFeedback.ContinuousExtraction

@[expose] public section


/-! # Regeneration of continuous exact blocks -/

namespace FifoFeedback

open MeasureTheory Set
open scoped NNReal ENNReal

/-- An exact iid departure block regenerates an exact arrival block after
the cut, independently of all prefix departures. -/
theorem continuousCutArrivalLaw_eq_prod (F Q : Measure ℝ≥0)
    [IsProbabilityMeasure F] [IsProbabilityMeasure Q]
    (hF : ∀ δ : ℝ≥0, 0 < δ → F (Iic δ) ≠ 0)
    (k n : ℕ) (μ : Measure (ContinuousBlock (k + n))) [IsProbabilityMeasure μ]
    (α : Measure (ContinuousBlock n)) [IsProbabilityMeasure α]
    (hμ : ∀ᵐ a ∂μ, continuousOrdered a) (hα : ∀ᵐ a ∂α, continuousOrdered a)
    (hμout : continuousOutput F μ = continuousIidDepartures Q (k + n))
    (hαout : continuousOutput F α = continuousIidDepartures Q n) :
    continuousCutArrivalLaw F k n μ = (continuousIidDepartures Q k).prod α := by
  have hJ := continuousCutArrivalLaw_isProbabilityMeasure F k n μ
  have hQ := continuousIidDepartures_isProbabilityMeasure Q k
  apply continuousMarkedOutput_injective F hF _ _ (continuousCutArrivalLaw_ordered F k n hμ)
  · apply (Measure.ae_prod_iff_ae_ae (measurable_snd (measurableSet_continuousOrdered n))).mpr
    exact ae_of_all _ (fun _ => hα)
  · rw [← continuousOutput_cut_marked, hμout, continuousIidDepartures_cut,
      continuousMarkedOutput_prod, hαout]

end FifoFeedback
