module

public import CookBorromean.TripleCurrents
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section

set_option backward.isDefEq.respectTransparency false


/-! The mass of a small translated kernel on the planar ellipse is one. -/

open Set MeasureTheory
open scoped ContDiff

namespace CookBorromean.Borromean

noncomputable section

private theorem integral_translate_scale (g : ℝ → ℝ) (hm : ∫ u, g u = 1) (x a : ℝ) :
    (∫ u, g (x - a * u)) = |a⁻¹| := by
  have he : (fun u => g (x - a * u)) = fun u => (fun v => g (x + v)) ((-a) * u) := by
    funext u
    simp [sub_eq_add_neg]
  rw [he, Measure.integral_comp_mul_left (fun v => g (x + v)) (-a), integral_add_left_eq_self, hm, inv_neg, abs_neg,
    smul_eq_mul, mul_one]

/-- With both center coordinates within `ε`, all of the translated product
kernel lies in the ellipse of semiaxes two and one. -/
theorem ellipse_mass_one (g : ℝ → ℝ) (hg : Continuous g) (hm : ∫ u, g u = 1)
    {ε x y : ℝ} (hsmall : ε ≤ 1 / 4) (hz : ∀ u, ε < |u| → g u = 0)
    (hx : |x| ≤ ε) (hy : |y| ≤ ε) :
    (∫ r in (0 : ℝ)..1, ∫ s in (0 : ℝ)..period,
      g (x - 2 * (r * Real.cos s)) * g (y - r * Real.sin s) * (2 * r)) = 1 := by
  let f (p : ℝ × ℝ) := 2 * (g (x - 2 * p.1) * g (y - p.2))
  let F (p : ℝ × ℝ) := p.1 * f (polarCoord.symm p)
  have hf : Continuous f := continuous_const.mul
    ((hg.comp (continuous_const.sub (continuous_const.mul continuous_fst))).mul
      (hg.comp (continuous_const.sub continuous_snd)))
  have hF : Continuous F := continuous_fst.mul (hf.comp continuous_polarCoord_symm)
  have hi : (∫ p, f p) = 1 := by
    change (∫ p : ℝ × ℝ, 2 * (g (x - 2 * p.1) * g (y - p.2)) ∂
      (volume : Measure ℝ).prod (volume : Measure ℝ)) = 1
    have h : (∫ u, g (y - u)) = 1 := by
      simpa only [one_mul, inv_one, abs_one] using integral_translate_scale g hm y 1
    rw [integral_const_mul, integral_prod_mul (fun u : ℝ => g (x - 2 * u)) (fun u : ℝ => g (y - u)),
      integral_translate_scale g hm x 2, h]
    norm_num
  let S : Set (ℝ × ℝ) := Ioc 0 1 ×ˢ Ioo (-Real.pi) Real.pi
  have hsubset : S ⊆ polarCoord.target := fun _ hp => ⟨hp.1.1, hp.2⟩
  have hkill (p : ℝ × ℝ) (hp : p ∈ polarCoord.target \ S) : F p = 0 := by
    have hr : 1 < p.1 := by
      by_contra! hn
      exact hp.2 ⟨⟨hp.1.1, hn⟩, hp.1.2⟩
    let a := p.1 * Real.cos p.2
    let b := p.1 * Real.sin p.2
    change p.1 * (2 * (g (x - 2 * a) * g (y - b))) = 0
    by_cases ha : ε < |x - 2 * a|
    · simp [hz _ ha]
    by_cases hb : ε < |y - b|
    · simp [hz _ hb]
    have ha' : |a| ≤ ε := by
      have h := abs_le.mp (le_of_not_gt ha)
      exact abs_le.mpr ⟨by linarith [h.2, (abs_le.mp hx).1], by linarith [h.1, (abs_le.mp hx).2]⟩
    have hb' : |b| ≤ 2 * ε := by
      have h := abs_le.mp (le_of_not_gt hb)
      exact abs_le.mpr ⟨by linarith [h.2, (abs_le.mp hy).1], by linarith [h.1, (abs_le.mp hy).2]⟩
    have ha'' : a ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg a) (ha'.trans hsmall) 2
    have hb'' : b ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg b) (hb'.trans (by linarith)) 2
    have he : a ^ 2 + b ^ 2 = p.1 ^ 2 := by
      dsimp only [a, b]
      linear_combination (p.1 ^ 2) * Real.sin_sq_add_cos_sq p.2
    have hr' : (1 : ℝ) ^ 2 < p.1 ^ 2 := pow_lt_pow_left₀ hr zero_le_one (by decide)
    linarith only [he, ha'', hb'', hr']
  have hS : IntegrableOn F S ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
    (hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioo_subset_Icc_self)
  have hperiod (r : ℝ) : Function.Periodic (fun s => F (r, s)) period := by
    intro s
    change r * (2 * (g (x - 2 * (r * Real.cos (s + period))) * g (y - r * Real.sin (s + period)))) =
      r * (2 * (g (x - 2 * (r * Real.cos s)) * g (y - r * Real.sin s)))
    simp [period, Real.cos_add, Real.sin_add]
  have hangle (r : ℝ) : (∫ s in (0 : ℝ)..period, F (r, s)) = ∫ s in -Real.pi..Real.pi, F (r, s) := by
    have he : -Real.pi + period = Real.pi := by unfold period; ring
    simpa only [zero_add, he] using (hperiod r).intervalIntegral_add_eq 0 (-Real.pi)
  calc
    _ = ∫ r in (0 : ℝ)..1, ∫ s in (0 : ℝ)..period, F (r, s) := by
      apply intervalIntegral.integral_congr
      intro r _
      apply intervalIntegral.integral_congr
      intro s _
      change g (x - 2 * (r * Real.cos s)) * g (y - r * Real.sin s) * (2 * r) =
        r * (2 * (g (x - 2 * (r * Real.cos s)) * g (y - r * Real.sin s)))
      ring
    _ = ∫ r in (0 : ℝ)..1, ∫ s in -Real.pi..Real.pi, F (r, s) :=
      intervalIntegral.integral_congr fun r _ => hangle r
    _ = ∫ p in S, F p := by
      change _ = ∫ p in Ioc (0 : ℝ) 1 ×ˢ Ioo (-Real.pi) Real.pi, F p ∂
        (volume : Measure ℝ).prod (volume : Measure ℝ)
      rw [setIntegral_prod F hS, intervalIntegral.integral_of_le zero_le_one]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r _
      dsimp only
      rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi),
        setIntegral_congr_set (Ioo_ae_eq_Ioc (μ := volume)).symm]
    _ = ∫ p in polarCoord.target, F p :=
      (setIntegral_eq_of_subset_of_forall_diff_eq_zero polarCoord.open_target.measurableSet hsubset hkill).symm
    _ = 1 := (integral_comp_polarCoord_symm f).trans hi

end
end CookBorromean.Borromean
