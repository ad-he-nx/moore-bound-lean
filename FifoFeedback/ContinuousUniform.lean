module

public import FifoFeedback.ContinuousEntropy

@[expose] public section


/-! # Uniform idle offsets on an interval -/

namespace FifoFeedback

open MeasureTheory Set Filter
open scoped ENNReal NNReal

noncomputable def continuousUniform (L : ℝ≥0) : Measure ℝ≥0 :=
  (L : ℝ≥0∞)⁻¹ • continuousTimeMeasure.restrict (Iio L)

theorem continuousUniform_isProbabilityMeasure (L : ℝ≥0) (hL : 0 < L) :
    IsProbabilityMeasure (continuousUniform L) := by
  refine ⟨?_⟩
  rw [continuousUniform, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ,
    univ_inter, continuousTimeMeasure_Iio, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast hL.ne') ENNReal.coe_ne_top

theorem continuousUniform_lt_ae (L : ℝ≥0) :
    ∀ᵐ t ∂continuousUniform L, t ∈ Iio L :=
  Measure.ae_smul_measure (ae_restrict_mem measurableSet_Iio) ((L : ℝ≥0∞)⁻¹)

theorem continuousUniform_mean_le (L : ℝ≥0) (hL : 0 < L) :
    continuousMean (continuousUniform L) ≤ L := by
  letI : IsProbabilityMeasure (continuousUniform L) := continuousUniform_isProbabilityMeasure L hL
  calc
    _ ≤ ∫⁻ _ : ℝ≥0, (L : ℝ≥0∞) ∂continuousUniform L :=
      lintegral_mono_ae ((continuousUniform_lt_ae L).mono fun _ ht =>
        ENNReal.coe_le_coe.mpr (mem_Iio.mp ht).le)
    _ = L := by simp

theorem continuousUniform_finiteEntropy (L : ℝ≥0) (hL : 0 < L) :
    ContinuousFiniteEntropy (continuousUniform L) ∧
      continuousEntropy (continuousUniform L) = Real.log (L : ℝ) := by
  let U := continuousUniform L
  letI : IsProbabilityMeasure U := continuousUniform_isProbabilityMeasure L hL
  let f := (Iio L).indicator (fun (_ : ℝ≥0) => (L : ℝ≥0∞)⁻¹)
  have hf : Measurable f := measurable_const.indicator measurableSet_Iio
  have hU : U = continuousTimeMeasure.withDensity f := by
    dsimp only [U, f]
    ext B hB
    rw [continuousUniform, Measure.smul_apply, Measure.restrict_apply hB, withDensity_apply _ hB,
      lintegral_indicator measurableSet_Iio, lintegral_const, Measure.restrict_apply MeasurableSet.univ,
      univ_inter, Measure.restrict_apply measurableSet_Iio, smul_eq_mul, inter_comm]
  have hac : U ≪ continuousTimeMeasure := hU ▸ withDensity_absolutelyContinuous _ _
  have hD : U.rnDeriv continuousTimeMeasure =ᵐ[continuousTimeMeasure] f := by
    rw [hU]
    exact Measure.rnDeriv_withDensity _ hf
  have he : continuousLogDensity U =ᵐ[U] fun _ => -Real.log (L : ℝ) := by
    filter_upwards [hac.ae_eq hD, continuousUniform_lt_ae L] with t ht hlt
    unfold continuousLogDensity
    rw [ht]
    simp [f, hlt, ENNReal.toReal_inv, Real.log_inv]
  refine ⟨⟨hac, (integrable_const _).congr he.symm⟩, ?_⟩
  change continuousEntropy U = _
  rw [continuousEntropy, integral_congr_ae he, integral_const, probReal_univ, one_smul, neg_neg]

end FifoFeedback
