module

public import Mathlib.InformationTheory.KullbackLeibler.ChainRule
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel

@[expose] public section


/-!
# Relative entropy identities for the operational reduction

These identities hold for any joint law. The queue enters separately
through the conditional law of each departure gap.
-/

namespace FifoFeedback

open MeasureTheory ProbabilityTheory InformationTheory

private theorem klDiv_map_equiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (e : X ≃ᵐ Y) (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  apply le_antisymm (klDiv_map_le μ ν e.measurable)
  have h := klDiv_map_le (μ := μ.map e) (ν := ν.map e) e.symm.measurable
  simpa only [MeasurableEquiv.map_symm_map] using h

private theorem klDiv_map_swap {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure (X × Y)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    klDiv (μ.map Prod.swap) (ν.map Prod.swap) = klDiv μ ν :=
  klDiv_map_equiv (MeasurableEquiv.prodComm : X × Y ≃ᵐ Y × X) μ ν

theorem klDiv_product_split {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace Y] [Nonempty Y] (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ]
    (P : Measure X) [IsProbabilityMeasure P] (Q : Measure Y) [IsProbabilityMeasure Q] :
    klDiv ρ (P.prod Q) = klDiv ρ.fst P + klDiv ρ (ρ.fst.prod Q) := by
  simpa only [ρ.disintegrate ρ.condKernel, Measure.compProd_const] using
    klDiv_compProd_eq_add ρ.fst P ρ.condKernel (Kernel.const X Q)

/-- Disjoint marginals contribute at most the relative entropy to the product
reference. Iterating this inequality treats a partition into blocks. -/
theorem klDiv_marginals_le_product {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace Y] [Nonempty Y] (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ]
    (P : Measure X) [IsProbabilityMeasure P] (Q : Measure Y) [IsProbabilityMeasure Q] :
    klDiv ρ.fst P + klDiv ρ.snd Q ≤ klDiv ρ (P.prod Q) := by
  rw [klDiv_product_split]
  apply add_le_add_right
  have h := klDiv_map_le ρ (ρ.fst.prod Q) measurable_snd
  change klDiv ρ.snd (ρ.fst.prod Q).snd ≤ klDiv ρ (ρ.fst.prod Q) at h
  rwa [Measure.snd_prod] at h

/-- The reference-output divergence is the sum of mutual information and the
divergence of the actual output law from its reference. -/
theorem klDiv_information_deficit {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace X] [Nonempty X] (ρ : Measure (X × Y)) [IsProbabilityMeasure ρ]
    (Q : Measure Y) [IsProbabilityMeasure Q] :
    klDiv ρ (ρ.fst.prod Q) = klDiv ρ (ρ.fst.prod ρ.snd) + klDiv ρ.snd Q := by
  let _ : IsProbabilityMeasure (ρ.map Prod.swap) := ⟨by
    rw [Measure.map_apply measurable_swap MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  calc
    _ = klDiv (ρ.map Prod.swap) (Q.prod ρ.fst) := by
      symm
      simpa only [Measure.prod_swap] using klDiv_map_swap ρ (ρ.fst.prod Q)
    _ = klDiv ρ.snd Q + klDiv (ρ.map Prod.swap) (ρ.snd.prod ρ.fst) := by
      rw [klDiv_product_split, Measure.fst_map_swap]
    _ = _ := by rw [← Measure.prod_swap (μ := ρ.fst) (ν := ρ.snd), klDiv_map_swap, add_comm]

end FifoFeedback
