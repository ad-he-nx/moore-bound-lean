module

public import GraybillDeal.GammaDensity
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.MeasureTheory.Function.JacobianOneDim

@[expose] public section

set_option backward.isDefEq.respectTransparency false


/-! # Gamma scaling, moments and sums -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal BigOperators

namespace GraybillDeal
noncomputable section

def gammaDensity (a r x : ℝ) : ℝ :=
  r ^ a / Real.Gamma a * x ^ (a - 1) * Real.exp (-r * x)

theorem gammaDensity_pos {a r x : ℝ} (ha : 0 < a) (hr : 0 < r) (hx : 0 < x) :
    0 < gammaDensity a r x := by
  unfold gammaDensity
  positivity

@[fun_prop] theorem measurable_gammaDensity (a r : ℝ) : Measurable (gammaDensity a r) := by
  unfold gammaDensity
  fun_prop

theorem gamma_measure_density (a r : ℝ) :
    gammaMeasure a r = positiveLine.withDensity (fun x => ENNReal.ofReal (gammaDensity a r x)) :=
  gammaMeasure_eq_orthant a r

instance gammaSigmaFinite (a r : ℝ) : SigmaFinite (gammaMeasure a r) := by
  rw [gamma_measure_density]
  exact SigmaFinite.withDensity_of_ne_top (Eventually.of_forall fun _ => ENNReal.ofReal_ne_top)

theorem gamma_ae_pos (a r : ℝ) : ∀ᵐ x ∂gammaMeasure a r, 0 < x := by
  rw [gamma_measure_density]
  apply (withDensity_absolutelyContinuous _ _).ae_le
  exact ae_restrict_mem measurableSet_Ioi

theorem gamma_expectation {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (f : ℝ → ℝ) :
    (∫ x, f x ∂gammaMeasure a r) = ∫ x, gammaDensity a r x * f x ∂positiveLine := by
  rw [gamma_measure_density, integral_withDensity_eq_integral_toReal_smul
    (by fun_prop) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))]
    with x hx
  rw [ENNReal.toReal_ofReal (gammaDensity_pos ha hr hx).le, smul_eq_mul]

private theorem gamma_density_mul_rpow {a r x s : ℝ} (hx : 0 < x) :
    gammaDensity a r x * x ^ s =
      (r ^ a / Real.Gamma a) * (x ^ (a + s - 1) * Real.exp (-r * x)) := by
  unfold gammaDensity
  rw [show a + s - 1 = a - 1 + s by ring, Real.rpow_add hx]
  ring

theorem gamma_integrable_rpow {a r s : ℝ} (ha : 0 < a) (hr : 0 < r) (hs : 0 < a + s) :
    Integrable (fun x : ℝ => x ^ s) (gammaMeasure a r) := by
  rw [gamma_measure_density, integrable_withDensity_iff_integrable_smul'
    (by fun_prop) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine ((integrable_rpow_exp (a := a + s - 1) (by linarith) hr).const_mul
    (r ^ a / Real.Gamma a)).congr ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))]
    with x hx
  rw [ENNReal.toReal_ofReal (gammaDensity_pos ha hr hx).le, smul_eq_mul, gamma_density_mul_rpow hx]

theorem gamma_rpow_moment {a r s : ℝ} (ha : 0 < a) (hr : 0 < r) (hs : 0 < a + s) :
    (∫ x, x ^ s ∂gammaMeasure a r) = (1 / r) ^ s * (Real.Gamma (a + s) / Real.Gamma a) := by
  rw [gamma_expectation ha hr]
  calc
    _ = ∫ x, (r ^ a / Real.Gamma a) * (x ^ (a + s - 1) * Real.exp (-r * x)) ∂positiveLine := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))]
        with x hx
      exact gamma_density_mul_rpow hx
    _ = _ := by
      rw [integral_const_mul, show (fun x : ℝ => x ^ (a + s - 1) * Real.exp (-r * x)) =
        (fun x : ℝ => x ^ (a + s - 1) * Real.exp (-(r * x))) from by
          funext x; rw [neg_mul]]
      change r ^ a / Real.Gamma a *
        (∫ x in Ioi (0 : ℝ), x ^ (a + s - 1) * Real.exp (-(r * x))) = _
      rw [Real.integral_rpow_mul_exp_neg_mul_Ioi hs hr, Real.rpow_add (by positivity : 0 < 1 / r),
        one_div, Real.inv_rpow hr.le, Real.inv_rpow hr.le]
      field_simp [(Real.rpow_pos_of_pos hr a).ne', (Real.rpow_pos_of_pos hr s).ne',
        (Real.Gamma_pos_of_pos ha).ne']

theorem gamma_mean {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    (∫ x, x ∂gammaMeasure a r) = a / r := by
  have h := gamma_rpow_moment (s := 1) ha hr (by linarith)
  simp only [Real.rpow_one, Real.Gamma_add_one ha.ne'] at h
  rw [h]
  field_simp [hr.ne', (Real.Gamma_pos_of_pos ha).ne']

theorem gamma_second {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    (∫ x, x ^ 2 ∂gammaMeasure a r) = a * (a + 1) / r ^ 2 := by
  have h := gamma_rpow_moment (s := 2) ha hr (by linarith)
  rw [Real.rpow_two, show a + 2 = a + 1 + 1 by ring,
    Real.Gamma_add_one (by linarith : a + 1 ≠ 0), Real.Gamma_add_one ha.ne'] at h
  simpa [div_pow, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm,
    (Real.Gamma_pos_of_pos ha).ne'] using h

theorem gamma_inverse {a r : ℝ} (ha : 1 < a) (hr : 0 < r) :
    (∫ x, x⁻¹ ∂gammaMeasure a r) = r / (a - 1) := by
  have ha0 : 0 < a := by linarith
  have h := gamma_rpow_moment (s := -1) ha0 hr (by linarith)
  rw [show a + -1 = a - 1 by ring, ← show a - 1 + 1 = a by ring,
    Real.Gamma_add_one (by linarith : a - 1 ≠ 0)] at h
  rw [show a - 1 + 1 - 1 = a - 1 by ring] at h
  simp only [Real.rpow_neg_one, inv_div, div_one] at h
  rw [show a - 1 + 1 = a by ring] at h
  rw [h]
  field_simp [(Real.Gamma_pos_of_pos (sub_pos.mpr ha)).ne', (sub_pos.mpr ha).ne']

theorem gamma_integrable_id {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    Integrable (fun x : ℝ => x) (gammaMeasure a r) := by
  simpa only [Real.rpow_one] using gamma_integrable_rpow (s := 1) ha hr (by linarith)

theorem gamma_integrable_sq {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    Integrable (fun x : ℝ => x ^ 2) (gammaMeasure a r) := by
  simpa only [Real.rpow_two] using gamma_integrable_rpow (s := 2) ha hr (by linarith)

theorem gamma_integrable_inv {a r : ℝ} (ha : 1 < a) (hr : 0 < r) :
    Integrable (fun x : ℝ => x⁻¹) (gammaMeasure a r) := by
  simpa only [Real.rpow_neg_one] using gamma_integrable_rpow (s := -1) (by linarith) hr (by linarith)

/-- Density change under positive multiplication. -/
theorem gamma_map_mul {a r c : ℝ} (ha : 0 < a) (hr : 0 < r) (hc : 0 < c) :
    (gammaMeasure a r).map (fun x => c * x) = gammaMeasure a (r / c) := by
  have hm : Measurable (fun x : ℝ => c * x) := by fun_prop
  rw [gamma_measure_density, gamma_measure_density]
  ext s hs
  rw [Measure.map_apply hm hs, withDensity_apply _ (hm hs), withDensity_apply _ hs]
  have hi : (fun x : ℝ => c * x) '' Ioi 0 = Ioi (0 : ℝ) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact mul_pos hc hy
    · intro hx
      exact ⟨x / c, div_pos hx hc, mul_div_cancel₀ _ hc.ne'⟩
  have hj : InjOn (fun x : ℝ => c * x) (Ioi 0) := fun _ _ _ _ h =>
    mul_left_cancel₀ hc.ne' h
  have hcv := lintegral_image_eq_lintegral_abs_deriv_mul (s := Ioi (0 : ℝ))
    (f := fun x : ℝ => c * x) (f' := fun _ => c)
    measurableSet_Ioi (fun x _ => (by simpa using ((hasDerivAt_id x).const_mul c).hasDerivWithinAt)) hj
    (s.indicator (fun x => ENNReal.ofReal (gammaDensity a (r / c) x)))
  rw [hi, lintegral_indicator hs] at hcv
  change (∫⁻ x, ENNReal.ofReal (gammaDensity a r x) ∂positiveLine.restrict
    ((fun x : ℝ => c * x) ⁻¹' s)) =
    ∫⁻ x, ENNReal.ofReal (gammaDensity a (r / c) x) ∂positiveLine.restrict s
  unfold positiveLine
  rw [← lintegral_indicator (hm hs), hcv]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))]
    with x hx
  by_cases hsx : c * x ∈ s
  · rw [indicator_of_mem hsx, indicator_of_mem (show x ∈ (fun x : ℝ => c * x) ⁻¹' s from hsx),
      abs_of_pos hc, ← ENNReal.ofReal_mul hc.le]
    congr 1
    have hx' : 0 < x := hx
    unfold gammaDensity
    rw [Real.div_rpow hr.le hc.le, Real.mul_rpow hc.le hx'.le,
      Real.rpow_sub hc, Real.rpow_one]
    rw [show -(r / c) * (c * x) = -r * x by field_simp]
    field_simp [(Real.rpow_pos_of_pos hc a).ne', hc.ne']
  · rw [indicator_of_notMem hsx,
      indicator_of_notMem (show x ∉ (fun x : ℝ => c * x) ⁻¹' s from hsx), mul_zero]

theorem gamma_box_pos {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    0 < gammaMeasure a r (Icc 1 2) := by
  rw [gamma_measure_density, withDensity_apply _ measurableSet_Icc, positiveLine,
    Measure.restrict_restrict measurableSet_Icc, inter_eq_left.2]
  · apply pos_iff_ne_zero.2
    intro h
    have hz := (lintegral_eq_zero_iff (by fun_prop)).1 h
    have hfalse : ∀ᵐ x : ℝ ∂(volume.restrict (Icc (1 : ℝ) 2)), False := by
      filter_upwards [hz, ae_restrict_mem (μ := volume) measurableSet_Icc] with x hx hx'
      exact (gammaDensity_pos ha hr (zero_lt_one.trans_le hx'.1)).ne'
        (le_antisymm (ENNReal.ofReal_eq_zero.mp hx) (gammaDensity_pos ha hr
          (zero_lt_one.trans_le hx'.1)).le)
    have hzero : volume (Icc (1 : ℝ) 2) = 0 := by
      have hZ := (ae_iff.1 hfalse : (volume.restrict (Icc (1 : ℝ) 2)) {x | ¬ False} = 0)
      simp [Measure.restrict_apply MeasurableSet.univ] at hZ
    norm_num [Real.volume_Icc] at hzero
  · intro x hx
    exact zero_lt_one.trans_le hx.1

end
end GraybillDeal
