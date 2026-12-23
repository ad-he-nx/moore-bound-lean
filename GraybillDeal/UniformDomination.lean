module

public import GraybillDeal.NormalizedMoments

@[expose] public section

set_option backward.isDefEq.respectTransparency false


/-! # Uniform improvement when both residual degrees exceed one -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal BigOperators

namespace GraybillDeal
noncomputable section

theorem z_a0_sq_le_y_sq_div {t : Coordinates} (ht : positive t) :
    t 2 * a0 t ^ 2 ≤ t 1 ^ 2 / (t 0 + t 2) := by
  have hW := W_pos ht
  have hR : 0 < t 0 + t 2 := add_pos (ht 0) (ht 2)
  have hrw : t 0 + t 2 ≤ W t := by rw [W_eq]; linarith [ht 1]
  have hxw := coordinate_le_W ht 0
  have hzw := coordinate_le_W ht 2
  have hprod : t 2 * t 0 ^ 2 * (t 0 + t 2) ≤ W t ^ 4 := by
    calc
      _ ≤ W t * W t ^ 2 * W t := by gcongr; exact (ht 0).le
      _ = _ := by ring
  unfold a0
  apply (le_div_iff₀ hR).2
  rw [div_pow, ← pow_mul, show (2 : ℕ) * 2 = 4 by decide]
  rw [← mul_div_assoc, div_mul_eq_mul_div]
  apply (div_le_iff₀ (pow_pos hW _)).2
  have h := mul_le_mul_of_nonneg_right hprod (sq_nonneg (t 1))
  nlinarith only [h]

theorem z_a0_sq_le_y_sq_div_W {t : Coordinates} (ht : positive t) :
    t 2 * a0 t ^ 2 ≤ t 1 ^ 2 / W t := by
  have hW := W_pos ht
  have hprod : t 2 * t 0 ^ 2 ≤ W t ^ 3 := by
    calc
      _ ≤ W t * W t ^ 2 :=
        mul_le_mul (coordinate_le_W ht 2)
          (pow_le_pow_left₀ (ht 0).le (coordinate_le_W ht 0) 2) (sq_nonneg _) hW.le
      _ = _ := by ring
  unfold a0
  apply (le_div_iff₀ hW).2
  rw [div_pow, ← pow_mul, show (2 : ℕ) * 2 = 4 by decide]
  rw [← mul_div_assoc, div_mul_eq_mul_div]
  apply (div_le_iff₀ (pow_pos hW _)).2
  nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hprod hW.le)
    (sq_nonneg (t 1))]

theorem a0_nonneg {t : Coordinates} (ht : positive t) : 0 ≤ a0 t :=
  div_nonneg (mul_nonneg (ht 0).le (ht 1).le) (sq_nonneg _)

theorem z_a0_le_y_quarter {t : Coordinates} (ht : positive t) :
    t 2 * a0 t ≤ t 1 / 4 := by
  have hW := W_pos ht
  have hR : 0 < t 0 + t 2 := add_pos (ht 0) (ht 2)
  have hrw : t 0 + t 2 ≤ W t := by rw [W_eq]; linarith [ht 1]
  have hprod : 4 * (t 2 * t 0) ≤ W t ^ 2 := by
    nlinarith only [sq_nonneg (t 0 - t 2), pow_le_pow_left₀ hR.le hrw 2]
  unfold a0
  rw [← mul_div_assoc]
  apply (div_le_iff₀ (pow_pos hW _)).2
  nlinarith only [mul_le_mul_of_nonneg_right hprod (ht 1).le]

theorem y_over_S_z_a0 {t : Coordinates} (ht : positive t) :
    (t 1 / S t) * (t 2 * a0 t) ≤ t 1 ^ 2 / (t 0 + t 2) := by
  have hW := W_pos ht
  have hS := S_pos ht
  have hR : 0 < t 0 + t 2 := add_pos (ht 0) (ht 2)
  have hrw : t 0 + t 2 ≤ W t := by rw [W_eq]; linarith [ht 1]
  have hxS : t 0 ≤ S t := by unfold S; linarith [ht 1]
  have hprod : t 2 * t 0 * (t 0 + t 2) ≤ S t * W t ^ 2 := by
    calc
      _ ≤ W t * S t * W t :=
        mul_le_mul (mul_le_mul (coordinate_le_W ht 2) hxS (ht 0).le hW.le)
          hrw hR.le (mul_nonneg hW.le hS.le)
      _ = _ := by ring
  have hn := mul_le_mul_of_nonneg_right hprod (sq_nonneg (t 1))
  unfold a0
  apply (le_div_iff₀ hR).2
  apply (le_of_mul_le_mul_left _ (show 0 < S t * W t ^ 2 by positivity))
  calc
    _ = t 2 * t 0 * (t 0 + t 2) * t 1 ^ 2 := by
      field_simp [hS.ne', hW.ne']
    _ ≤ _ := by nlinarith only [hn]

/-- Bound a reciprocal moment by coupling each coordinate to a larger rate. -/
theorem gamma_pair_inverse_bound {a b r s k : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hr : 0 < r) (hs : 0 < s) (hab : 1 < a + b) (hrk : r ≤ k) (hsk : s ≤ k) :
    (∫⁻ t : ℝ × ℝ, ENNReal.ofReal ((t.1 + t.2)⁻¹)
      ∂(gammaMeasure a r).prod (gammaMeasure b s)) ≤ ENNReal.ofReal (k / (a + b - 1)) := by
  have hk : 0 < k := hr.trans_le hrk
  have ha' := gamma_map_mul ha hk (div_pos hk hr)
  have hb' := gamma_map_mul hb hk (div_pos hk hs)
  rw [show k / (k / r) = r by field_simp [hk.ne', hr.ne']] at ha'
  rw [show k / (k / s) = s by field_simp [hk.ne', hs.ne']] at hb'
  have hm : Measurable (fun t : ℝ × ℝ => ENNReal.ofReal ((t.1 + t.2)⁻¹)) := by fun_prop
  letI : IsProbabilityMeasure (gammaMeasure a k) := isProbabilityMeasure_gammaMeasure ha hk
  letI : IsProbabilityMeasure (gammaMeasure b k) := isProbabilityMeasure_gammaMeasure hb hk
  calc
    _ = ∫⁻ t : ℝ × ℝ, ENNReal.ofReal ((k / r * t.1 + k / s * t.2)⁻¹)
        ∂(gammaMeasure a k).prod (gammaMeasure b k) := by
      rw [← ha', ← hb', Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
        lintegral_map hm (by fun_prop)]
      rfl
    _ ≤ ∫⁻ t : ℝ × ℝ, ENNReal.ofReal ((t.1 + t.2)⁻¹)
        ∂(gammaMeasure a k).prod (gammaMeasure b k) := by
      apply lintegral_mono_ae
      filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := gammaMeasure a k)
        (ν := gammaMeasure b k)).tendsto_ae.eventually (gamma_ae_pos a k),
        (Measure.quasiMeasurePreserving_snd (μ := gammaMeasure a k)
          (ν := gammaMeasure b k)).tendsto_ae.eventually (gamma_ae_pos b k)] with t hx hy
      have hx : 0 < t.1 := hx
      have hy : 0 < t.2 := hy
      apply ENNReal.ofReal_le_ofReal
      apply inv_anti₀ (add_pos hx hy)
      have hr₁ : 1 ≤ k / r := (le_div_iff₀ hr).2 (by simpa)
      have hs₁ : 1 ≤ k / s := (le_div_iff₀ hs).2 (by simpa)
      simpa using add_le_add (mul_le_mul_of_nonneg_right hr₁ hx.le)
        (mul_le_mul_of_nonneg_right hs₁ hy.le)
    _ = ∫⁻ t, ENNReal.ofReal t⁻¹ ∂gammaMeasure (a + b) k := by
      rw [← gamma_sum ha hb hk, lintegral_map (by fun_prop) (by fun_prop)]
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal (gamma_integrable_inv hab hk)
        ((gamma_ae_pos (a + b) k).mono fun _ h => inv_nonneg.mpr h.le), gamma_inverse hab hk]

theorem normalized_y_second {q w : ℝ} (hq : 1 ≤ q) (hw' : w < 1) :
    (∫ y, y ^ 2 ∂gammaMeasure (q / 2) (q / (2 * (1 - w)))) =
      designMoment q * (1 - w) ^ 2 := by
  rw [gamma_second (by linarith) (div_pos (by linarith) (by linarith))]
  unfold designMoment
  field_simp [show q ≠ 0 by linarith, (sub_pos.mpr hw').ne']

/-- The expectation of the inverse-sum comparison used at a regular endpoint. -/
theorem normalized_y_inverse_sum_lintegral {p q w : ℝ} (hp : 1 < p) (hq : 1 ≤ q)
    (hw : 0 < w) (hw' : w < 1) (hhalf : 1 / 2 ≤ w) :
    (∫⁻ t, ENNReal.ofReal (t 1 ^ 2 / (t 0 + t 2)) ∂normalizedLaw p q w) ≤
      ENNReal.ofReal (designMoment q * (1 - w) ^ 2 * (2 * p / (p - 1))) := by
  let P := gammaMeasure (p / 2) (p / (2*w))
  let Q := gammaMeasure (q / 2) (q / (2*(1-w)))
  let K := ENNReal.ofReal (2 * p / (p - 1))
  have hq0 : 0 < q / 2 := by linarith
  have hqr : 0 < q / (2*(1-w)) := div_pos (by linarith) (by linarith)
  have hInv : (∫⁻ t : ℝ × ℝ, ENNReal.ofReal ((t.1 + t.2)⁻¹) ∂P.prod chiOne) ≤ K := by
    have H := gamma_pair_inverse_bound (a := p / 2) (b := 1/2) (r := p / (2*w))
      (s := 1/2) (k := p) (by linarith) (by norm_num)
      (div_pos (by linarith) (by positivity)) (by norm_num) (by linarith)
      (by
        apply (div_le_iff₀ (show 0 < 2*w by positivity)).2
        nlinarith only [mul_nonneg (show 0 ≤ p by linarith) (show 0 ≤ 2*w - 1 by linarith)])
      (by linarith)
    have heq : p / (p / 2 + 1 / 2 - 1) = 2 * p / (p - 1) := by
      rw [show p / 2 + 1 / 2 - 1 = (p - 1) / 2 by ring, div_div_eq_mul_div, mul_comm p 2]
    simpa only [heq] using! H
  rw [normalized_yxz_lintegral p q w _ (by fun_prop)]
  change (∫⁻ y, ∫⁻ t : ℝ × ℝ, ENNReal.ofReal (y ^ 2 / (t.1 + t.2)) ∂P.prod chiOne ∂Q) ≤ _
  calc
    _ ≤ ∫⁻ y, ENNReal.ofReal (y ^ 2) * K ∂Q := by
      apply lintegral_mono
      intro y
      simp_rw [div_eq_mul_inv, ENNReal.ofReal_mul (sq_nonneg y)]
      rw [lintegral_const_mul _ (by fun_prop)]
      exact mul_le_mul_right hInv _
    _ = _ := by
      rw [lintegral_mul_const _ (by fun_prop),
        ← ofReal_integral_eq_lintegral_ofReal (gamma_integrable_sq hq0 hqr)
          (Eventually.of_forall fun _ => sq_nonneg _), normalized_y_second hq hw']
      unfold K
      rw [← ENNReal.ofReal_mul]
      unfold designMoment
      have hq' : 0 < q := by linarith
      positivity

theorem normalized_integrable_of_lintegral_bound {p q w : ℝ} {f : Coordinates → ℝ} {K : ℝ}
    (hm : Measurable f) (h0 : 0 ≤ᵐ[normalizedLaw p q w] f) (hK₀ : 0 ≤ K)
    (hK : (∫⁻ t, ENNReal.ofReal (f t) ∂normalizedLaw p q w) ≤ ENNReal.ofReal K) :
    Integrable f (normalizedLaw p q w) ∧ (∫ t, f t ∂normalizedLaw p q w) ≤ K := by
  have hI : Integrable f (normalizedLaw p q w) :=
    ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal h0).2 (hK.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hI, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hI h0] at hK
  exact (ENNReal.ofReal_le_ofReal_iff hK₀).1 hK

theorem normalized_y_inverse_sum {p q w : ℝ} (hp : 1 < p) (hq : 1 ≤ q)
    (hw : 0 < w) (hw' : w < 1) (hhalf : 1 / 2 ≤ w) :
    Integrable (fun t => t 1 ^ 2 / (t 0 + t 2)) (normalizedLaw p q w) ∧
    (∫ t, t 1 ^ 2 / (t 0 + t 2) ∂normalizedLaw p q w) ≤
      designMoment q * (1 - w) ^ 2 * (2 * p / (p - 1)) := by
  apply normalized_integrable_of_lintegral_bound (by fun_prop)
  · filter_upwards [normalized_ae_pos p q w] with t ht
    exact div_nonneg (sq_nonneg _) (add_pos (ht 0) (ht 2)).le
  · unfold designMoment
    have hq0 : 0 < q := by linarith
    have hp0 : 0 < p := by linarith
    have hp' : 0 < p - 1 := by linarith
    positivity
  · exact normalized_y_inverse_sum_lintegral hp hq hw hw' hhalf

theorem regular_quadratic_right {p q w : ℝ} (hp : 1 < p) (hq : 1 ≤ q)
    (hw : 0 < w) (hw' : w < 1) (hhalf : 1 / 2 ≤ w) :
    quadratic p q w a0 ≤ designMoment q * (1 - w) ^ 2 * (2 * p / (p - 1)) := by
  have hbound := normalized_y_inverse_sum_lintegral hp hq hw hw' hhalf
  apply (normalized_integrable_of_lintegral_bound (f := fun t => t 2 * a0 t ^ 2)
    (by unfold a0; fun_prop) _ _ _).2
  · filter_upwards [normalized_ae_pos p q w] with t ht
    exact mul_nonneg (ht 2).le (sq_nonneg _)
  · unfold designMoment
    have hq0 : 0 < q := by linarith
    have hp0 : 0 < p := by linarith
    have hp' : 0 < p - 1 := by linarith
    positivity
  · apply le_trans _ hbound
    apply lintegral_mono_ae
    filter_upwards [normalized_ae_pos p q w] with t ht
    exact ENNReal.ofReal_le_ofReal (z_a0_sq_le_y_sq_div ht)

theorem a0_le_quarter {t : Coordinates} (ht : positive t) : a0 t ≤ 1 / 4 := by
  have hS := S_pos ht
  have hW := W_pos ht
  have hs : S t ≤ W t := by rw [W_eq]; unfold S; linarith [ht 2]
  unfold a0
  apply (div_le_iff₀ (pow_pos hW 2)).2
  nlinarith [pow_le_pow_left₀ hS.le hs 2, sq_nonneg (t 0 - t 1), show S t = t 0 + t 1 from rfl]

theorem quadratic_a0_integrable {p q w : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hw : 0 < w) (hw' : w < 1) :
    Integrable (fun t => t 2 * a0 t ^ 2) (normalizedLaw p q w) := by
  refine ((normalized_z_integrable hp hq hw hw').const_mul (1/16)).mono'
    (by unfold a0; fun_prop) ?_
  filter_upwards [normalized_ae_pos p q w] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (ht 2).le (sq_nonneg _))]
  have h := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (a0_nonneg ht) (a0_le_quarter ht) 2) (ht 2).le
  nlinarith only [h]

theorem quadratic_a0_swap {p q w : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hw : 0 < w) (hw' : w < 1) :
    quadratic p q w a0 = quadratic q p (1 - w) a0 := by
  unfold quadratic
  have hnon (p q w : ℝ) : 0 ≤ᵐ[normalizedLaw p q w] fun t => t 2 * a0 t ^ 2 := by
    filter_upwards [normalized_ae_pos p q w] with t ht
    exact mul_nonneg (ht 2).le (sq_nonneg _)
  apply (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae (hnon p q w))
    (integral_nonneg_of_ae (hnon q p (1-w)))).1
  rw [ofReal_integral_eq_lintegral_ofReal (quadratic_a0_integrable hp hq hw hw') (hnon p q w),
    ofReal_integral_eq_lintegral_ofReal (quadratic_a0_integrable hq hp (by linarith) (by linarith))
      (hnon q p (1-w))]
  have hswap := normalized_lintegral_swap p q w
    (fun t => ENNReal.ofReal (t 2 * a0 t ^ 2)) (by unfold a0; fun_prop)
  rw [← hswap]
  apply lintegral_congr
  intro t
  have hW : W (![t 1, t 0, t 2] : Coordinates) = W t := by
    rw [W_eq, W_eq]
    change t 1 + t 0 + t 2 = t 0 + t 1 + t 2
    ring

  unfold a0
  rw [hW]
  congr 1
  change t 2 * (t 0 * t 1 / W t ^ 2) ^ 2 = t 2 * (t 1 * t 0 / W t ^ 2) ^ 2
  rw [mul_comm (t 0) (t 1)]

theorem regular_quadratic_left {p q w : ℝ} (hp : 1 ≤ p) (hq : 1 < q)
    (hw : 0 < w) (hw' : w < 1) (hhalf : w ≤ 1 / 2) :
    quadratic p q w a0 ≤ designMoment p * w ^ 2 * (2 * q / (q - 1)) := by
  rw [quadratic_a0_swap hp hq.le hw hw']
  have H := regular_quadratic_right hq hp (w := 1-w) (by linarith) (by linarith) (by linarith)
  rwa [show 1 - (1 - w) = w by ring] at H

theorem quadratic_correctionA_le {p q w : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hw : 0 < w) (hw' : w < 1) :
    quadratic p q w (correctionA p q) ≤ C p q ^ 2 * quadratic p q w a0 := by
  let P := normalizedLaw p q w
  have hbound : ∀ᵐ t ∂P, t 2 * correctionA p q t ^ 2 ≤ C p q ^ 2 * (t 2 * a0 t ^ 2) := by
    filter_upwards [normalized_ae_pos p q w] with t ht
    have h := (correctionA_bounds hp hq ht).2.1
    have H := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h 2) (ht 2).le
    rwa [sq_abs, mul_pow, mul_left_comm (t 2)] at H
  have hR := (quadratic_a0_integrable hp hq hw hw').const_mul (C p q ^ 2)
  have hL : Integrable (fun t => t 2 * correctionA p q t ^ 2) P := by
    refine hR.mono' (by fun_prop) ?_
    filter_upwards [normalized_ae_pos p q w, hbound] with t ht hb
    rwa [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (ht 2).le (sq_nonneg _))]
  have H := integral_mono_ae hL hR hbound
  rwa [integral_const_mul] at H

def regularCoefficient (p q : ℝ) : ℝ :=
  max (designMoment p * (2 * q / (q - 1))) (designMoment q * (2 * p / (p - 1)))

def uniformRiskRatio (p q : ℝ) : ℝ :=
  4 * C p q ^ 2 / boxConstant p q * regularCoefficient p q

def uniformStep (p q : ℝ) : ℝ := 1 / (1 + C p q + uniformRiskRatio p q)

private theorem regularCoefficient_pos {p q : ℝ} (hp : 1 < p) (hq : 1 < q) :
    0 < regularCoefficient p q := by
  unfold regularCoefficient designMoment
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hq' : 0 < q - 1 := by linarith
  exact lt_of_lt_of_le (by positivity) (le_max_left _ _)

theorem uniformRiskRatio_pos {p q : ℝ} (hp : 1 < p) (hq : 1 < q) :
    0 < uniformRiskRatio p q := by
  unfold uniformRiskRatio
  have hC := C_pos hp.le hq.le
  have hb := boxConstant_pos (by linarith : 0 < p) (by linarith : 0 < q)
  have hr := regularCoefficient_pos hp hq
  positivity

theorem uniformRiskRatio_bound {p q w : ℝ} (hp : 1 < p) (hq : 1 < q)
    (hw : 0 < w) (hw' : w < 1) :
    quadratic p q w (correctionA p q) ≤
      uniformRiskRatio p q * (-linear p q w (correctionA p q)) := by
  let c := boxConstant p q
  let R := regularCoefficient p q
  have hc : 0 < c := boxConstant_pos (by linarith : 0 < p) (by linarith : 0 < q)
  have hR : 0 < R := regularCoefficient_pos hp hq
  have H (s t : ℝ) (ht : 1 / 2 ≤ t)
      (hQ : quadratic p q w a0 ≤ R * s ^ 2)
      (hL : c * s ^ 2 * t ^ 2 ≤ -linear p q w (correctionA p q)) :
      quadratic p q w (correctionA p q) ≤
        uniformRiskRatio p q * (-linear p q w (correctionA p q)) := by
    have h₂ : 1 ≤ 4 * t ^ 2 := by nlinarith [sq_nonneg (t - 1 / 2)]
    have h₃ : c * s ^ 2 ≤ 4 * (-linear p q w (correctionA p q)) := by
      nlinarith only [hL, mul_le_mul_of_nonneg_right h₂ (mul_nonneg hc.le (sq_nonneg s))]
    calc
      _ ≤ C p q ^ 2 * quadratic p q w a0 := quadratic_correctionA_le hp.le hq.le hw hw'
      _ ≤ C p q ^ 2 * (R * s ^ 2) := mul_le_mul_of_nonneg_left hQ (sq_nonneg _)
      _ ≤ _ := by
        change C p q ^ 2 * (R * s ^ 2) ≤
          (4 * C p q ^ 2 / c * R) * (-linear p q w (correctionA p q))
        rw [show 4 * C p q ^ 2 / c * R * (-linear p q w (correctionA p q)) =
          (C p q ^ 2 * R * (4 * (-linear p q w (correctionA p q)))) / c by ring]
        apply (le_div_iff₀ hc).2
        nlinarith only [mul_le_mul_of_nonneg_left h₃ (mul_nonneg (sq_nonneg (C p q)) hR.le)]
  by_cases hhalf : w ≤ 1 / 2
  · apply H w (1-w) (by linarith) _ (linear_lower_bound hp.le hq.le hw hw')
    exact (regular_quadratic_left hp.le hq hw hw' hhalf).trans (by
      unfold R regularCoefficient
      nlinarith only [mul_le_mul_of_nonneg_right (le_max_left
        (designMoment p * (2 * q / (q - 1))) (designMoment q * (2 * p / (p - 1)))) (sq_nonneg w)])
  · apply H (1-w) w (by linarith) _
      (by linarith only [show c * (1-w)^2 * w^2 = c * w^2 * (1-w)^2 by ring,
        linear_lower_bound hp.le hq.le hw hw'])
    exact (regular_quadratic_right hp hq.le hw hw' (by linarith)).trans (by
      unfold R regularCoefficient
      nlinarith only [mul_le_mul_of_nonneg_right (le_max_right
        (designMoment p * (2 * q / (q - 1))) (designMoment q * (2 * p / (p - 1)))) (sq_nonneg (1-w))])

theorem uniformStep_pos {p q : ℝ} (hp : 1 < p) (hq : 1 < q) :
    0 < uniformStep p q := by
  unfold uniformStep
  have := uniformRiskRatio_pos hp hq
  have := C_pos hp.le hq.le
  positivity

theorem uniformStep_weight {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (t : Coordinates) :
    h t + uniformStep p q * correctionA p q t ∈ Icc (0 : ℝ) 1 := by
  apply correctionA_weight_mem hp.le hq.le
  rw [abs_of_pos (uniformStep_pos hp hq), uniformStep, div_mul_eq_mul_div]
  have hc := C_pos hp.le hq.le
  have hH := uniformRiskRatio_pos hp hq
  exact (div_le_one (by positivity)).2 (by linarith)

theorem uniform_normalized_improvement {p q : ℝ} (hp : 1 < p) (hq : 1 < q)
    {w : ℝ} (hw : 0 < w) (hw' : w < 1) :
    2 * uniformStep p q * linear p q w (correctionA p q) +
      uniformStep p q ^ 2 * quadratic p q w (correctionA p q) < 0 := by
  let ε := uniformStep p q
  let H := uniformRiskRatio p q
  let L := linear p q w (correctionA p q)
  let Q := quadratic p q w (correctionA p q)
  have hε : 0 < ε := uniformStep_pos hp hq
  have hH : 0 < H := uniformRiskRatio_pos hp hq
  have hC := C_pos hp.le hq.le
  have hLH : Q ≤ H * (-L) := uniformRiskRatio_bound hp hq hw hw'
  have hεH : ε * H ≤ 1 := by
    change (1 / (1 + C p q + H)) * H ≤ 1
    rw [div_mul_eq_mul_div]
    exact (div_le_one (by positivity)).2 (by linarith)
  have hL : L < 0 := first_variation_negative hp.le hq.le hw hw'
  have hQ : ε * Q ≤ -L := by
    calc
      _ ≤ ε * (H * (-L)) := mul_le_mul_of_nonneg_left hLH hε.le
      _ = (ε * H) * (-L) := by ring
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right hεH (neg_nonneg.mpr hL.le)
  change 2 * ε * L + ε ^ 2 * Q < 0
  nlinarith only [mul_le_mul_of_nonneg_left hQ hε.le, mul_neg_of_pos_of_neg hε hL]

end
end GraybillDeal
