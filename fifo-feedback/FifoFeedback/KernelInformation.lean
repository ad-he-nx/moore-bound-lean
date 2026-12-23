module

public import Mathlib.Probability.Kernel.Composition.WithDensity
public import FifoFeedback.Information
public import Mathlib.Probability.Kernel.CompProdEqIff

@[expose] public section


/-! # Integrated conditional relative entropy on countably generated alphabets -/

namespace FifoFeedback

open ProbabilityTheory MeasureTheory InformationTheory
open scoped ENNReal

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace.CountableOrCountablyGenerated X Y]

theorem measurable_kernel_klDiv (K L : Kernel X Y)
    [IsMarkovKernel K] [IsMarkovKernel L] :
    Measurable (fun x => klDiv (K x) (L x)) := by
  classical
  let I := fun x => ∫⁻ y, ENNReal.ofReal (klFun (K.rnDeriv L x y).toReal) ∂L x
  have hI : Measurable I := by
    apply Measurable.lintegral_kernel_prod_right
    exact ENNReal.measurable_ofReal.comp (continuous_klFun.measurable.comp
      (ENNReal.measurable_toReal.comp (Kernel.measurable_rnDeriv K L)))
  have he : (fun x => klDiv (K x) (L x)) =
      {x | K x ≪ L x}.piecewise I (fun _ => ⊤) := by
    funext x
    by_cases hx : K x ≪ L x
    · rw [Set.piecewise_eq_of_mem _ _ _ hx, klDiv_eq_lintegral_klFun_of_ac hx]
      apply lintegral_congr_ae
      filter_upwards [Kernel.rnDeriv_eq_rnDeriv_measure (κ := K) (η := L) (a := x)]
        with y hy using congrArg (fun r : ℝ≥0∞ => ENNReal.ofReal (klFun r.toReal)) hy.symm
    · rw [Set.piecewise_eq_of_notMem _ _ _ hx, klDiv_of_not_ac hx]
  rw [he]
  exact hI.piecewise (Kernel.measurableSet_absolutelyContinuous K L) measurable_const

theorem klDiv_compProd_same_measure (P : Measure X) [IsFiniteMeasure P]
    (K L : Kernel X Y) [IsMarkovKernel K] [IsMarkovKernel L] :
    klDiv (P ⊗ₘ K) (P ⊗ₘ L) = ∫⁻ x, klDiv (K x) (L x) ∂P := by
  by_cases h : ∀ᵐ x ∂P, K x ≪ L x
  · have hprod := Measure.absolutelyContinuous_compProd_right_iff.mpr h
    have hD : P ⊗ₘ K = (P ⊗ₘ L).withDensity (fun z => K.rnDeriv L z.1 z.2) := by
      rw [← Measure.compProd_withDensity (Kernel.measurable_rnDeriv K L)]
      apply Measure.compProd_congr
      filter_upwards [h] with x hx using (Kernel.withDensity_rnDeriv_eq hx).symm
    have he : (P ⊗ₘ K).rnDeriv (P ⊗ₘ L) =ᵐ[P ⊗ₘ L]
        fun z => K.rnDeriv L z.1 z.2 := by
      conv_lhs => rw [hD]
      exact Measure.rnDeriv_withDensity _ (Kernel.measurable_rnDeriv K L)
    rw [klDiv_eq_lintegral_klFun_of_ac hprod]
    calc
      _ = ∫⁻ z, ENNReal.ofReal (klFun (K.rnDeriv L z.1 z.2).toReal) ∂P ⊗ₘ L :=
        lintegral_congr_ae (he.mono fun _ hz => by rw [hz])
      _ = _ := by
        have hm : Measurable (fun z : X × Y =>
            ENNReal.ofReal (klFun (K.rnDeriv L z.1 z.2).toReal)) := ENNReal.measurable_ofReal.comp
          (continuous_klFun.measurable.comp (ENNReal.measurable_toReal.comp
            (Kernel.measurable_rnDeriv K L)))
        rw [Measure.lintegral_compProd hm]
        apply lintegral_congr_ae
        filter_upwards [h] with x hx
        rw [klDiv_eq_lintegral_klFun_of_ac hx]
        apply lintegral_congr_ae
        filter_upwards [Kernel.rnDeriv_eq_rnDeriv_measure (κ := K) (η := L) (a := x)]
          with y hy using congrArg (fun r : ℝ≥0∞ => ENNReal.ofReal (klFun r.toReal)) hy
  · rw [klDiv_of_not_ac (mt Measure.absolutelyContinuous_compProd_right_iff.mp h)]
    symm
    apply lintegral_eq_top_of_measure_eq_top_ne_zero (measurable_kernel_klDiv K L).aemeasurable
    intro hz
    apply h
    apply ae_iff.mpr
    refine le_antisymm ((measure_mono ?_).trans (le_of_eq hz)) bot_le
    intro x hx
    exact klDiv_of_not_ac hx

theorem klDiv_compProd_integral (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (K L : Kernel X Y) [IsMarkovKernel K] [IsMarkovKernel L] :
    klDiv (P ⊗ₘ K) (Q ⊗ₘ L) = klDiv P Q + ∫⁻ x, klDiv (K x) (L x) ∂P := by
  rw [klDiv_compProd_eq_add, klDiv_compProd_same_measure]

end FifoFeedback
