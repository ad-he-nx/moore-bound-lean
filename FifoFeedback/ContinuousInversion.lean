module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Group.IntegralConvolution
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

set_option backward.privateInPublic true


/-!
# Continuous local inversion pilot

A finite signed input is represented by a difference of finite positive
measures. This file derives the exponential moment estimate in §5.
-/

namespace FifoFeedback

open MeasureTheory Set
open scoped NNReal

private noncomputable def laplaceIntegrand (t x : ℝ≥0) : ℝ :=
  Real.exp (-(t : ℝ) * (x : ℝ))

noncomputable def laplace (μ : Measure ℝ≥0) (t : ℝ≥0) : ℝ :=
  ∫ x, laplaceIntegrand t x ∂μ

private theorem laplaceIntegrand_pos (t x : ℝ≥0) :
    0 < laplaceIntegrand t x := Real.exp_pos _

private theorem laplaceIntegrand_antitone (t : ℝ≥0) : Antitone (laplaceIntegrand t) := by
  intro x y hxy
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonpos_left hxy (neg_nonpos.mpr t.2)

private theorem integrable_laplaceIntegrand (μ : Measure ℝ≥0) [IsFiniteMeasure μ]
    (t : ℝ≥0) : Integrable (laplaceIntegrand t) μ := by
  apply Integrable.of_bound (C := 1)
  · unfold laplaceIntegrand
    fun_prop
  · filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_pos (laplaceIntegrand_pos t x)]
    simpa [laplaceIntegrand] using laplaceIntegrand_antitone t (show 0 ≤ x from zero_le)

theorem laplace_convolution (μ F : Measure ℝ≥0) [IsFiniteMeasure μ] [IsFiniteMeasure F]
    (t : ℝ≥0) : laplace (μ ∗ F) t = laplace μ t * laplace F t := by
  unfold laplace
  rw [integral_conv (integrable_laplaceIntegrand _ t)]
  simp_rw [show ∀ x y : ℝ≥0, laplaceIntegrand t (x + y) =
      laplaceIntegrand t x * laplaceIntegrand t y from fun x y => by
        simp [laplaceIntegrand, mul_add, Real.exp_add],
    integral_const_mul, integral_mul_const]

private theorem laplace_nonneg (μ : Measure ℝ≥0) (t : ℝ≥0) :
    0 ≤ laplace μ t :=
  integral_nonneg (fun x => (laplaceIntegrand_pos t x).le)

private theorem laplace_split (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (t H : ℝ≥0) :
    laplace μ t = laplace (μ.restrict (Iio H)) t + laplace (μ.restrict (Ici H)) t := by
  unfold laplace
  simpa only [compl_Iio] using
    (integral_add_compl (μ := μ) measurableSet_Iio (integrable_laplaceIntegrand μ t)).symm

private theorem laplace_tail_le (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (t H : ℝ≥0) :
    laplace (μ.restrict (Ici H)) t ≤ (μ univ).toReal * laplaceIntegrand t H := by
  calc
    _ ≤ ∫ _, laplaceIntegrand t H ∂(μ.restrict (Ici H)) := by
      apply integral_mono_ae (integrable_laplaceIntegrand _ t) (integrable_const _)
      exact (ae_restrict_mem measurableSet_Ici).mono (fun _ hx => laplaceIntegrand_antitone t hx)
    _ = (μ (Ici H)).toReal * laplaceIntegrand t H := by
      simp [measureReal_def]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (laplaceIntegrand_pos t H).le
      exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (subset_univ _))

private theorem laplace_lower (F : Measure ℝ≥0) [IsFiniteMeasure F] (t δ : ℝ≥0) :
    (F (Iic δ)).toReal * laplaceIntegrand t δ ≤ laplace F t := by
  calc
    _ = ∫ _, laplaceIntegrand t δ ∂(F.restrict (Iic δ)) := by
      simp [measureReal_def]
    _ ≤ laplace (F.restrict (Iic δ)) t := by
      apply integral_mono_ae (integrable_const _) (integrable_laplaceIntegrand _ t)
      exact (ae_restrict_mem measurableSet_Iic).mono (fun _ hx => laplaceIntegrand_antitone t hx)
    _ ≤ _ := by
      apply integral_mono_measure Measure.restrict_le_self
      · exact ae_of_all _ (fun x => (laplaceIntegrand_pos t x).le)
      · exact integrable_laplaceIntegrand _ t

/-- The Laplace moments of a signed input whose convolved restriction vanishes
decay at the rate forced by the cutoff and the service mass near zero. -/
theorem laplace_sub_le_of_conv_restrict_eq
    (μ ν F : Measure ℝ≥0) [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsProbabilityMeasure F]
    {H δ : ℝ≥0} (hF : F (Iic δ) ≠ 0)
    (hout : (μ ∗ F).restrict (Iio H) = (ν ∗ F).restrict (Iio H)) (t : ℝ≥0) :
    |laplace μ t - laplace ν t| ≤
      ((μ univ).toReal + (ν univ).toReal) / (F (Iic δ)).toReal *
        Real.exp (-(t : ℝ) * ((H : ℝ) - δ)) := by
  have hFpos : 0 < (F (Iic δ)).toReal :=
    ENNReal.toReal_pos hF (measure_ne_top _ _)
  have hmul :
      (laplace μ t - laplace ν t) * laplace F t =
        laplace ((μ ∗ F).restrict (Ici H)) t -
          laplace ((ν ∗ F).restrict (Ici H)) t := by
    rw [sub_mul, ← laplace_convolution, ← laplace_convolution, laplace_split (μ ∗ F) t H,
      laplace_split (ν ∗ F) t H, hout]
    ring
  have htail (ω : Measure ℝ≥0) [IsFiniteMeasure ω] :
      laplace ((ω ∗ F).restrict (Ici H)) t ≤ (ω univ).toReal * laplaceIntegrand t H := by
    have hprod : (ω ∗ F) univ = ω univ := by
      rw [Measure.conv, Measure.map_apply (by fun_prop) MeasurableSet.univ,
        preimage_univ, ← univ_prod_univ, Measure.prod_prod, measure_univ (μ := F), mul_one]
    simpa only [hprod] using laplace_tail_le (ω ∗ F) t H
  have hmain :
      |laplace μ t - laplace ν t| * ((F (Iic δ)).toReal * laplaceIntegrand t δ) ≤
        ((μ univ).toReal + (ν univ).toReal) * laplaceIntegrand t H := by
    calc
      _ ≤ |laplace μ t - laplace ν t| * laplace F t :=
        mul_le_mul_of_nonneg_left (laplace_lower F t δ) (abs_nonneg _)
      _ = |laplace ((μ ∗ F).restrict (Ici H)) t -
          laplace ((ν ∗ F).restrict (Ici H)) t| := by
        rw [← abs_of_nonneg (laplace_nonneg F t), ← abs_mul, hmul]
      _ ≤ laplace ((μ ∗ F).restrict (Ici H)) t +
          laplace ((ν ∗ F).restrict (Ici H)) t := by
        apply abs_le.mpr
        have h₁ := laplace_nonneg ((μ ∗ F).restrict (Ici H)) t
        have h₂ := laplace_nonneg ((ν ∗ F).restrict (Ici H)) t
        constructor <;> linarith
      _ ≤ _ := by rw [add_mul]; exact add_le_add (htail μ) (htail ν)
  have hp : 0 < (F (Iic δ)).toReal * laplaceIntegrand t δ :=
    mul_pos hFpos (laplaceIntegrand_pos t δ)
  have hexp : laplaceIntegrand t H / laplaceIntegrand t δ =
      Real.exp (-(t : ℝ) * ((H : ℝ) - δ)) := by
    simp only [laplaceIntegrand, ← Real.exp_sub]
    congr 1
    ring
  have hbound := (le_div_iff₀ hp).mpr hmain
  rwa [mul_div_mul_comm, hexp] at hbound

/-- The full local inversion assertion tested by the pilot. -/
def ContinuousLocalInversion : Prop :=
  ∀ (μ ν F : Measure ℝ≥0) [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsProbabilityMeasure F],
    (∀ δ : ℝ≥0, 0 < δ → F (Iic δ) ≠ 0) → ∀ H : ℝ≥0,
    (μ ∗ F).restrict (Iio H) = (ν ∗ F).restrict (Iio H) →
    μ.restrict (Iio H) = ν.restrict (Iio H)

end FifoFeedback
