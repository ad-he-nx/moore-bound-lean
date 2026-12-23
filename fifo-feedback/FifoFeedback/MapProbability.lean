module

public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

public section

open MeasureTheory

namespace FifoFeedback

/-- Pushforward preserves total mass one. -/
theorem probability_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → β} (hf : AEMeasurable f μ) :
    IsProbabilityMeasure (μ.map f) :=
  (Measure.isProbabilityMeasure_map_iff hf).mpr inferInstance

end FifoFeedback
