module

public import FifoFeedback.BlockDivergence
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

@[expose] public section


/-! # Vanishing relative entropy implies weak convergence -/

namespace FifoFeedback

open MeasureTheory InformationTheory Filter Set
open scoped ENNReal Topology BoundedContinuousFunction

private theorem density_abs_le {x ε : ℝ} (hx : 0 ≤ x) (hε : 0 < ε) :
    |x - 1| ≤ klFun x / ε + ε * (x + 1) := by
  have hH : (Real.sqrt x - 1) ^ 2 ≤ klFun x := by
    simpa [klFun] using hellinger_le_massDivergence hx (by norm_num : (0 : ℝ) < 1)
  have hS : (Real.sqrt x + 1) ^ 2 ≤ 2 * (x + 1) := by
    nlinarith [Real.sq_sqrt hx, sq_nonneg (Real.sqrt x - 1)]
  have heq : x - 1 = (Real.sqrt x - 1) * (Real.sqrt x + 1) := by
    nlinarith [Real.sq_sqrt hx]
  rw [heq, abs_mul, abs_of_pos (by positivity : 0 < Real.sqrt x + 1)]
  apply le_of_mul_le_mul_right _ hε
  rw [show (klFun x / ε + ε * (x + 1)) * ε =
    klFun x + ε ^ 2 * (x + 1) by field_simp [hε.ne']]
  have hy := sq_nonneg (|Real.sqrt x - 1| - ε * (Real.sqrt x + 1) / 2)
  rw [sub_sq, sq_abs] at hy
  have hz := mul_le_mul_of_nonneg_left hS (sq_nonneg ε)
  have hn := mul_nonneg (sq_nonneg ε) (show 0 ≤ x + 1 by linarith)
  nlinarith only [hy, hz, hH, hn]

private theorem integral_density_abs_le {Ω : Type*} [MeasurableSpace Ω]
    (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hfin : klDiv μ ν ≠ ⊤) {ε : ℝ} (hε : 0 < ε) :
    (∫ x, |(μ.rnDeriv ν x).toReal - 1| ∂ν) ≤ (klDiv μ ν).toReal / ε + 2 * ε := by
  obtain ⟨hac, hllr⟩ := klDiv_ne_top_iff.mp hfin
  have hf : Integrable (fun x => (μ.rnDeriv ν x).toReal) ν := by
    simpa only [IntegrableOn, Measure.restrict_univ] using
      (Measure.integrableOn_toReal_rnDeriv (μ := μ) (ν := ν) (s := univ) (measure_ne_top _ _))
  have hk := (integrable_klFun_rnDeriv_iff hac).mpr hllr
  have hr : (∫ x, (μ.rnDeriv ν x).toReal ∂ν) = 1 := by
    rw [Measure.integral_toReal_rnDeriv hac, measureReal_def, measure_univ, ENNReal.toReal_one]
  calc
    _ ≤ ∫ x, klFun (μ.rnDeriv ν x).toReal / ε + ε * ((μ.rnDeriv ν x).toReal + 1) ∂ν := by
      apply integral_mono (hf.sub (integrable_const 1)).abs
        ((hk.div_const _).add ((hf.add (integrable_const 1)).const_mul _))
      intro x
      exact density_abs_le ENNReal.toReal_nonneg hε
    _ = _ := by
      have hfirst : Integrable (fun x => klFun (μ.rnDeriv ν x).toReal / ε) ν :=
        hk.div_const ε
      have hsecond : Integrable (fun x => ε * ((μ.rnDeriv ν x).toReal + 1)) ν :=
        (hf.add (integrable_const 1)).const_mul ε
      rw [integral_add hfirst hsecond,
        integral_div, integral_const_mul, integral_add hf (integrable_const 1),
        hr, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
        ← toReal_klDiv_eq_integral_klFun hac]
      ring

private theorem integrals_near_of_klDiv {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω]
    [OpensMeasurableSpace Ω] (μ ν : ProbabilityMeasure Ω)
    (hfin : klDiv (μ : Measure Ω) (ν : Measure Ω) ≠ ⊤)
    (f : Ω →ᵇ ℝ) {ε : ℝ} (hε : 0 < ε) :
    |(∫ x, f x ∂(μ : Measure Ω)) - ∫ x, f x ∂(ν : Measure Ω)| ≤
      ‖f‖ * ((klDiv (μ : Measure Ω) (ν : Measure Ω)).toReal / ε + 2 * ε) := by
  let P : Measure Ω := μ
  let Q : Measure Ω := ν
  have hac : P ≪ Q := (klDiv_ne_top_iff.mp hfin).1
  let d := fun x => (P.rnDeriv Q x).toReal
  have hd : Integrable d Q := by
    simpa only [d, IntegrableOn, Measure.restrict_univ] using
      (Measure.integrableOn_toReal_rnDeriv (μ := P) (ν := Q) (s := univ) (measure_ne_top _ _))
  have hf (ξ : Measure Ω) [IsFiniteMeasure ξ] : Integrable (fun x => f x) ξ := by
    exact Integrable.of_bound f.continuous.aestronglyMeasurable ‖f‖
      (ae_of_all _ f.norm_coe_le_norm)
  have hdf : Integrable (fun x => d x * f x) Q :=
    (integrable_toReal_rnDeriv_mul_iff hac).mpr (hf P)
  change |(∫ x, f x ∂P) - ∫ x, f x ∂Q| ≤ _
  rw [← integral_toReal_rnDeriv_mul hac (f := fun x => f x), ← integral_sub hdf (hf Q)]
  have he : (fun x => d x * f x - f x) = fun x => (d x - 1) * f x := by
    funext x
    ring
  rw [he]
  calc
    _ ≤ ∫ x, |(d x - 1) * f x| ∂Q := abs_integral_le_integral_abs
    _ ≤ ∫ x, ‖f‖ * |d x - 1| ∂Q := by
      apply integral_mono ((hdf.sub (hf Q)).abs.congr (Eventually.of_forall
        (fun x => congrArg abs (congrFun he x))))
        ((hd.sub (integrable_const 1)).abs.const_mul _)
      intro x
      change |(d x - 1) * f x| ≤ ‖f‖ * |d x - 1|
      rw [abs_mul, mul_comm ‖f‖]
      exact mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm x)
        (abs_nonneg _)
    _ = ‖f‖ * (∫ x, |d x - 1| ∂Q) := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (integral_density_abs_le P Q hfin hε) (norm_nonneg _)

/-- Relative entropy convergence to zero implies convergence against every
bounded continuous real test function. -/
theorem probabilityMeasure_tendsto_of_klDiv_tendsto {Ω : Type*} [MeasurableSpace Ω]
    [TopologicalSpace Ω] [OpensMeasurableSpace Ω] {ι : Type*} {l : Filter ι}
    {P : ι → ProbabilityMeasure Ω} {Q : ProbabilityMeasure Ω}
    (h : Tendsto (fun i => klDiv (P i : Measure Ω) (Q : Measure Ω)) l (𝓝 0)) :
    Tendsto P l (𝓝 Q) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  rw [Metric.tendsto_nhds]
  intro δ hδ
  let ε := δ / (8 * (‖f‖ + 1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hEv := h.eventually_lt_const (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hε))
  filter_upwards [hEv] with i hi
  have hfin : klDiv (P i : Measure Ω) (Q : Measure Ω) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hi.le
  have hd := ENNReal.toReal_mono ENNReal.ofReal_ne_top hi.le
  rw [ENNReal.toReal_ofReal (sq_nonneg ε)] at hd
  have hdiv : (klDiv (P i : Measure Ω) (Q : Measure Ω)).toReal / ε ≤ ε :=
    (div_le_iff₀ hε).mpr (by simpa only [pow_two] using hd)
  rw [Real.dist_eq]
  apply (integrals_near_of_klDiv (P i) Q hfin f hε).trans_lt
  have hh : 8 * (‖f‖ + 1) * ε = δ := by
    dsimp [ε]
    field_simp [show ‖f‖ + 1 ≠ 0 by positivity]
  have hw := mul_le_mul_of_nonneg_left hdiv (norm_nonneg f)
  nlinarith [mul_nonneg (norm_nonneg f) hε.le]

end FifoFeedback
