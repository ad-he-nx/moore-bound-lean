module

public import GraybillDeal.GammaSums
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

@[expose] public section

set_option backward.isDefEq.respectTransparency false


/-! # Squared normal variables and sums of squares -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal BigOperators

namespace GraybillDeal
noncomputable section

private theorem standard_square_pdf (x : ℝ) (hx : 0 < x) :
    2 * gaussianPDFReal 0 1 x = (2 * x) * gammaDensity (1 / 2) (1 / 2) (x ^ 2) := by
  rw [gaussianPDFReal, gammaDensity, Real.Gamma_one_half_eq,
    show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num,
    Real.rpow_neg (sq_nonneg x), ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    Real.sqrt_sq hx.le]
  have hpi := Real.pi_pos
  have h2 : 0 < Real.sqrt (2 : ℝ) := by positivity
  norm_num
  rw [show -x ^ 2 / 2 = -(1 / 2 * x ^ 2) by ring]
  field_simp [hx.ne', h2.ne', (Real.sqrt_pos.2 hpi).ne']

/-- The square of a standard real Gaussian has shape and rate both equal to one half. -/
theorem standardGaussian_square :
    (gaussianReal 0 1).map (fun x => x ^ 2) = gammaMeasure (1 / 2) (1 / 2) := by
  let μ : Measure ℝ := volume
  let f : ℝ → ℝ := fun x => x ^ 2
  have hm : Measurable f := by fun_prop
  have hpos_image : f '' Ioi 0 = Ioi (0 : ℝ) := by
    ext v
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact pow_pos (show 0 < x from hx) _
    · intro hv
      exact ⟨Real.sqrt v, Real.sqrt_pos.2 hv, Real.sq_sqrt hv.le⟩
  have hinj : InjOn f (Ioi 0) := by
    intro x hx y hy h
    exact (pow_left_inj₀ (show 0 ≤ x from hx.le) (show 0 ≤ y from hy.le)
      (by decide : (2 : ℕ) ≠ 0)).1 h
  ext s hs
  let J := s.indicator (1 : ℝ → ℝ≥0∞)
  have hJ : Measurable J := measurable_const.indicator hs
  have hcv := lintegral_image_eq_lintegral_abs_deriv_mul (s := Ioi (0 : ℝ)) (f := f)
    (f' := fun x => 2 * x) measurableSet_Ioi (fun x _ => by
      simpa [f] using! ((hasDerivAt_id x).pow 2).hasDerivWithinAt) hinj
    (fun x => ENNReal.ofReal (gammaDensity (1/2) (1/2) x) * J x)
  rw [hpos_image] at hcv
  have hsplit (F : ℝ → ℝ≥0∞) (he : ∀ x, F (-x) = F x) :
      (∫⁻ x, F x ∂μ) = 2 * ∫⁻ x in Ioi (0 : ℝ), F x ∂μ := by
    have hneg : (∫⁻ x in Iio (0 : ℝ), F x ∂μ) = ∫⁻ x in Ioi (0 : ℝ), F x ∂μ := by
      have h := lintegral_image_eq_lintegral_abs_deriv_mul (s := Ioi (0 : ℝ))
        (f := fun x : ℝ => -x) (f' := fun _ => -1) measurableSet_Ioi
        (fun x _ => ((hasDerivAt_id x).neg).hasDerivWithinAt)
        (fun _ _ _ _ H => neg_injective H) F
      rw [show (fun x : ℝ => -x) '' Ioi 0 = Iio (0 : ℝ) by
        ext x; constructor
        · rintro ⟨y, hy, rfl⟩
          exact (show -y < 0 from neg_lt_zero.mpr (show 0 < y from hy))
        · intro hx
          exact ⟨-x, (show 0 < -x from neg_pos.mpr (show x < 0 from hx)), neg_neg x⟩] at h
      simpa only [abs_neg, abs_one, ENNReal.ofReal_one, one_mul, he] using h
    have hhalf : (∫⁻ x in Ici (0 : ℝ), F x ∂μ) = ∫⁻ x in Ioi (0 : ℝ), F x ∂μ := by
      apply setLIntegral_congr
      have : Ioi (0 : ℝ) =ᵐ[μ] Ici (0 : ℝ) := Ioi_ae_eq_Ici
      exact this.symm
    rw [← lintegral_add_compl F (measurableSet_Ici : MeasurableSet (Ici (0 : ℝ))),
      compl_Ici, hneg, hhalf, two_mul]
  calc
    _ = ∫⁻ x, J (f x) ∂gaussianReal 0 1 := by
      rw [← lintegral_indicator_one hs, lintegral_map hJ hm]
    _ = ∫⁻ x, ENNReal.ofReal (gaussianPDFReal 0 1 x) * J (f x) ∂μ := by
      rw [gaussianReal_of_var_ne_zero _ (by norm_num : (1 : ℝ≥0) ≠ 0)]
      have hJf : Measurable (fun x => J (f x)) := hJ.comp hm
      exact lintegral_withDensity_eq_lintegral_mul μ (by fun_prop) hJf
    _ = 2 * ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (gaussianPDFReal 0 1 x) * J (f x) ∂μ := by
      apply hsplit
      intro x
      simp [gaussianPDFReal, f]
    _ = ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal |2 * x| *
        (ENNReal.ofReal (gammaDensity (1/2) (1/2) (f x)) * J (f x)) ∂μ := by
      rw [← lintegral_const_mul _ (by fun_prop)]
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro x hx
      have hx0 : 0 < x := hx
      dsimp only
      rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_ofNat,
        ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ)),
        abs_of_pos (mul_pos (by norm_num) hx0), ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2*x),
        standard_square_pdf x hx0]
    _ = gammaMeasure (1 / 2) (1 / 2) s := by
      rw [← hcv, gamma_measure_density, ← lintegral_indicator_one hs]
      exact (lintegral_withDensity_eq_lintegral_mul positiveLine (by fun_prop) hJ).symm

theorem centeredGaussian_square {v : ℝ≥0} (hv : 0 < v) :
    (gaussianReal 0 v).map (fun x => x ^ 2) = gammaMeasure (1 / 2) (1 / (2 * (v : ℝ))) := by
  have hv' : 0 < (v : ℝ) := by exact_mod_cast hv
  let c := Real.sqrt (v : ℝ)
  have hC : c ^ 2 = (v : ℝ) := Real.sq_sqrt hv'.le
  have hscale := gaussianReal_map_const_mul (μ := 0) (v := 1) c
  have he : (NNReal.mk (c ^ 2) (sq_nonneg _) : ℝ≥0) = v := NNReal.eq hC
  rw [he, mul_one, mul_zero] at hscale
  have hgamma := gamma_map_mul (a := 1/2) (r := 1/2) (c := (v : ℝ))
    (by norm_num) (by norm_num) hv'
  rw [show (1 / 2 : ℝ) / (v : ℝ) = 1 / (2 * (v : ℝ)) by ring] at hgamma
  rw [← hscale, ← hgamma, ← standardGaussian_square,
    Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext x
  simp only [Function.comp_apply, mul_pow, hC]

/-- A positive number of independent squared centered Gaussian observations. -/
theorem centeredGaussian_sum_sq (n : ℕ) (v : ℝ≥0) (hv : 0 < v) :
    (Measure.pi fun _ : Fin (n + 1) => gaussianReal 0 v).map
      (fun s => ∑ i, s i ^ 2) = gammaMeasure ((n + 1 : ℕ) / (2 : ℝ)) (1 / (2 * (v : ℝ))) := by
  induction n with
  | zero =>
    have hm := measurePreserving_eval (fun _ : Fin 1 => gaussianReal 0 v) 0
    change (Measure.pi fun _ : Fin 1 => gaussianReal 0 v).map
      (fun s => ∑ i, s i ^ 2) = _
    simp_rw [Fin.sum_univ_one]
    rw [show (fun s : Fin 1 → ℝ => s 0 ^ 2) = (fun x : ℝ => x ^ 2) ∘ Function.eval 0 from rfl,
      ← Measure.map_map (by fun_prop) hm.measurable, hm.map_eq]
    simpa using centeredGaussian_square hv
  | succ n ih =>
    let f : ℝ → ℝ := fun x => x ^ 2
    let g : (Fin (n + 1) → ℝ) → ℝ := fun s => ∑ i, s i ^ 2
    let A : ℝ × ℝ → ℝ := fun x => x.1 + x.2
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1 + 1) => ℝ) 0
    have he := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1 + 1) => gaussianReal 0 v) 0).map_eq
    have hmF : Measurable f := by fun_prop
    have hmG : Measurable g := by unfold g; fun_prop
    have hmA : Measurable A := by unfold A; fun_prop
    have hF : (fun s : Fin (n + 1 + 1) → ℝ => ∑ i, s i ^ 2) =
        A ∘ Prod.map f g ∘ e := by
      funext s
      rw [Fin.sum_univ_succ]
      rfl
    rw [hF, ← Measure.map_map hmA (hmF.prodMap hmG |>.comp e.measurable),
      ← Measure.map_map (hmF.prodMap hmG) e.measurable]
    change (((Measure.pi fun _ : Fin (n + 1 + 1) => gaussianReal 0 v).map e).map
      (Prod.map f g)).map A = _
    rw [he, ← Measure.map_prod_map _ _ hmF hmG]
    change (((gaussianReal 0 v).map f).prod
      ((Measure.pi fun _ : Fin (n + 1) => gaussianReal 0 v).map g)).map A = _
    unfold f g
    rw [centeredGaussian_square hv, ih]
    have H := gamma_sum (a := 1/2) (b := (↑(n + 1) : ℝ) / 2) (r := 1 / (2 * (v : ℝ)))
      (by norm_num) (by positivity) (by positivity)
    convert H using 2
    push_cast
    ring

end
end GraybillDeal
