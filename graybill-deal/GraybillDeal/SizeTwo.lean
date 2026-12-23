module

public import GraybillDeal.EndpointGain

@[expose] public section

set_option backward.isDefEq.respectTransparency false


/-! # The logarithmic first-variation bound (B.4) -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal BigOperators Classical

namespace GraybillDeal
noncomputable section

def oppositeError (t : Coordinates) : ℝ := supportLeft.indicator (fun t => t 2 * a0 t) t

@[fun_prop] theorem measurable_oppositeError : Measurable oppositeError := by
  unfold oppositeError
  exact Measurable.indicator (by fun_prop) measurableSet_supportLeft

theorem oppositeError_nonneg {t : Coordinates} (ht : positive t) : 0 ≤ oppositeError t := by
  unfold oppositeError
  by_cases hs : t ∈ supportLeft
  · rw [indicator_of_mem hs]
    exact mul_nonneg (ht 2).le (a0_nonneg ht)
  · rw [indicator_of_notMem hs]

theorem oppositeError_integrable {p q w : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hw : 0 < w) (hw' : w < 1) :
    Integrable oppositeError (normalizedLaw p q w) :=
  (z_a0_integrable hp hq hw hw').indicator measurableSet_supportLeft

theorem critical_opposite_error {q w : ℝ} (hq : 1 ≤ q) (hw : 1/2 ≤ w) (hw' : w < 1) :
    (∫ t, oppositeError t ∂normalizedLaw 1 q w) ≤ designMoment q * (1-w)^2 := by
  let u := 1-w
  let R := gammaMeasure (1/2) (1/(2*w))
  let Q := gammaMeasure (q/2) (q/(2*u))
  have hw0 : 0 < w := by linarith
  have hq0 : 0 < q/2 := by linarith
  have hqr : 0 < q/(2*u) := div_pos (by linarith) (by unfold u; linarith)
  have hR := critical_rate_mem hw hw'
  have hi := oppositeError_integrable le_rfl hq hw0 hw'
  have hN : ∀ᵐ t ∂normalizedLaw 1 q w, 0 ≤ oppositeError t :=
    (normalized_ae_pos 1 q w).mono fun _ ht => oppositeError_nonneg ht
  have hB : 0 ≤ designMoment q * u^2 := by
    unfold designMoment
    have : 0 < q := by linarith
    positivity
  apply (ENNReal.ofReal_le_ofReal_iff hB).1
  rw [ofReal_integral_eq_lintegral_ofReal hi hN,
    normalized_yxz_lintegral 1 q w _ measurable_oppositeError.ennreal_ofReal]
  change (∫⁻ y, ∫⁻ t : ℝ × ℝ, ENNReal.ofReal (oppositeError ![t.1,y,t.2]) ∂R.prod chiOne ∂Q) ≤ _
  calc
    _ ≤ ∫⁻ y, ENNReal.ofReal (y^2) ∂Q := by
      apply lintegral_mono_ae
      filter_upwards [gamma_ae_pos (q/2) (q/(2*u))] with y hy
      have hE (t : ℝ × ℝ) :
          ENNReal.ofReal (oppositeError ![t.1,y,t.2]) =
          if 3*t.1 ≤ y then ENNReal.ofReal (t.2*a0 ![t.1,y,t.2]) else 0 := by
        by_cases h : 3*t.1 ≤ y
        · rw [if_pos h, oppositeError, indicator_of_mem
            (show (![t.1,y,t.2] : Coordinates) ∈ supportLeft from h)]
          rfl
        · rw [if_neg h, oppositeError, indicator_of_notMem
            (show (![t.1,y,t.2] : Coordinates) ∉ supportLeft from h), ENNReal.ofReal_zero]
      simp_rw [hE]
      exact half_left_support_lintegral (r := 1/(2*w)) (by positivity) hR.2 hy
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal (gamma_integrable_sq hq0 hqr)
        (Eventually.of_forall fun _ => sq_nonneg _)]
      congr 1
      exact normalized_y_second hq hw'

private theorem linear_integrand_bound {t : Coordinates} (ht : positive t)
    {w : ℝ} (hw : 0 < w) (hw' : w < 1) :
    t 2 * (h t-w) * correctionB t ≤ (1-w)/4*t 1 + oppositeError t - w*mainGain t := by
  have hS := S_pos ht
  have hW := W_pos ht
  have he : h t - w = ((1-w)*t 0 - w*t 1)/S t := by
    rw [h_eq ht]
    field_simp [hS.ne']
    unfold S
    ring
  have hpos : 0 ≤ (1-w)/4*t 1 := by
    exact mul_nonneg (div_nonneg (sub_nonneg.mpr hw'.le) (by norm_num)) (ht 1).le
  have hRight : t 2 * (h t-w) * a0 t ≤ (1-w)/4*t 1 -
      w * (t 1 ^ 2 * (t 2*t 0/(S t*W t^2))) := by
    have hX : t 0/S t ≤ 1 := (div_le_one hS).2 (by unfold S; linarith [ht 1])
    have hA := mul_le_mul_of_nonneg_right hX (mul_nonneg (ht 2).le (a0_nonneg ht))
    have hB := z_a0_le_y_quarter ht
    have hE : t 2 * (h t-w) * a0 t =
        (1-w) * (t 0/S t * (t 2*a0 t)) -
          w*(t 1^2*(t 2*t 0/(S t*W t^2))) := by
      rw [he]
      unfold a0
      field_simp [hS.ne', hW.ne']
    rw [hE]
    nlinarith only [mul_le_mul_of_nonneg_left (hA.trans (by simpa using hB))
      (sub_nonneg.mpr hw'.le)]
  have hLeft : t 2 * (h t-w) * (-a0 t) ≤ t 2*a0 t := by
    have H := mul_le_mul_of_nonneg_right ((abs_le.1 (h_sub_abs_le hw hw' t)).1)
      (mul_nonneg (ht 2).le (a0_nonneg ht))
    nlinarith only [H]
  by_cases hr : t ∈ supportRight <;> by_cases hl : t ∈ supportLeft
  · have hr' : 3*t 1 ≤ t 0 := hr
    have hl' : 3*t 0 ≤ t 1 := hl
    linarith [ht 0]
  · rw [correctionB, if_pos (show t ∈ positiveOrthant from ht), if_pos hr, if_neg hl,
      sub_zero, oppositeError, indicator_of_notMem hl, add_zero, mainGain, indicator_of_mem hr]
    exact hRight
  · rw [correctionB, if_pos (show t ∈ positiveOrthant from ht), if_neg hr, if_pos hl,
      zero_sub, oppositeError, indicator_of_mem hl, mainGain, indicator_of_notMem hr,
      mul_zero, sub_zero]
    linarith only [hLeft, hpos]
  · rw [correctionB, if_pos (show t ∈ positiveOrthant from ht), if_neg hr, if_neg hl,
      sub_zero, mul_zero, oppositeError, indicator_of_notMem hl, add_zero, mainGain,
      indicator_of_notMem hr, mul_zero, sub_zero]
    exact hpos

theorem critical_linear_log_right {q w : ℝ} (hq : 1 ≤ q) (hw : 1/2 ≤ w) (hw' : w < 1)
    (hu' : 1-w < 1/24) :
    linear 1 q w correctionB ≤
      (1-w)^2 * (designMoment q + 1/4 - endpointB q * Real.log (1/(24*(1-w)))) := by
  let P := normalizedLaw 1 q w
  let u := 1-w
  have hw0 : 0 < w := by linarith
  have hY := (normalized_y_integrable le_rfl hq hw0 hw').const_mul (u/4)
  have hO := oppositeError_integrable le_rfl hq hw0 hw'
  have hG := (mainGain_integrable le_rfl hq hw0 hw').const_mul w
  have hi := linear_correctionB_integrable le_rfl hq hw0 hw'
  have hm : ∀ᵐ t ∂P,
      t 2 * (h t-w) * correctionB t ≤ (u/4*t 1 + oppositeError t) - w*mainGain t :=
    (normalized_ae_pos 1 q w).mono fun _ ht => linear_integrand_bound ht hw0 hw'
  calc
    _ ≤ ∫ t, (u/4*t 1 + oppositeError t) - w*mainGain t ∂P :=
      integral_mono_ae hi ((hY.add hO).sub hG) hm
    _ = (u/4)*u + (∫ t, oppositeError t ∂P) - w*(∫ t, mainGain t ∂P) := by
      change (∫ t, ((fun t : Coordinates => u/4*t 1) + oppositeError) t - w*mainGain t ∂P) = _
      rw [integral_sub (hY.add hO) hG]
      change (∫ t, u/4*t 1 + oppositeError t ∂P) - (∫ t, w*mainGain t ∂P) = _
      rw [integral_add hY hO, integral_const_mul, integral_const_mul,
        normalized_y_mean le_rfl hq hw0 hw']
    _ ≤ _ := by
      have hE := critical_opposite_error hq hw hw'
      have hL := critical_gain_lower hq hw hw' hu'
      change _ ≤ u^2 * (designMoment q + 1/4 - endpointB q * Real.log (1/(24*u)))
      change (∫ t, oppositeError t ∂P) ≤ designMoment q * u^2 at hE
      change endpointB q * u^2 * Real.log (1/(24*u)) ≤ w*(∫ t, mainGain t ∂P) at hL
      nlinarith only [hE, hL]

def endpointTau (q : ℝ) : ℝ :=
  Real.exp (-2*(1+Real.log 24+(designMoment q+1/4)/endpointB q))

theorem endpointTau_pos (q : ℝ) : 0 < endpointTau q := Real.exp_pos _

private theorem endpointTau_log {q u : ℝ} (hu : 0 < u) (ht : u ≤ endpointTau q) :
    2*(1+Real.log 24+(designMoment q+1/4)/endpointB q) ≤ Real.log (1/u) := by
  have h := Real.log_le_log hu ht
  unfold endpointTau at h
  rw [Real.log_exp] at h
  rw [one_div u, Real.log_inv]
  linarith

theorem endpointTau_lt {q : ℝ} (hq : 1 ≤ q) : endpointTau q < 1/24 := by
  have hb := endpointB_pos (show 0 < q by linarith)
  have hd : 0 < designMoment q + 1/4 := by
    unfold designMoment
    have h : 0 < q := by linarith
    positivity
  have hlog : 0 ≤ Real.log (24:ℝ) := Real.log_nonneg (by norm_num)
  have h := div_pos hd hb
  unfold endpointTau
  rw [show (1/24:ℝ) = Real.exp (-Real.log 24) by rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]]
  apply Real.exp_lt_exp.2
  linarith

/-- The critical right-tail inequality (B.4) with the preprint's cutoff. -/
theorem critical_linear_right {q w : ℝ} (hq : 1 ≤ q) (hw : 1/2 ≤ w) (hw' : w < 1)
    (ht : 1-w ≤ endpointTau q) :
    linear 1 q w correctionB ≤ -(endpointB q / 2) * (1-w)^2 * Real.log (1/(1-w)) := by
  let u := 1-w
  let b := endpointB q
  let d := designMoment q
  let l := Real.log (1/u)
  have hu : 0 < u := sub_pos.mpr hw'
  have hb : 0 < b := endpointB_pos (by linarith : 0 < q)
  have hlog := endpointTau_log hu ht
  have hco : 2*(1+Real.log 24+(d+1/4)/b) ≤ l := hlog
  have hB : d + 1/4 - b*(l-Real.log 24) ≤ -(b/2)*l := by
    have hC := mul_le_mul_of_nonneg_left hco hb.le
    have hh : b * ((d+1/4)/b) = d+1/4 := by field_simp [hb.ne']
    nlinarith only [hC, hh, hb.le]
  have hSplit : Real.log (1/(24*u)) = l - Real.log 24 := by
    unfold l
    rw [show 1/(24*u) = (1/u)/24 by rw [div_div, mul_comm 24 u],
      Real.log_div (by positivity) (by norm_num)]
  apply (critical_linear_log_right hq hw hw' (ht.trans_lt (endpointTau_lt hq))).trans
  change u^2 * (d + 1/4 - b * Real.log (1/(24*u))) ≤ -(b/2) * u^2 * l
  rw [hSplit]
  nlinarith only [mul_le_mul_of_nonneg_left hB (sq_nonneg u)]

theorem critical_linear_left {p w : ℝ} (hp : 1 ≤ p) (hw : 0 < w) (hw' : w ≤ 1/2)
    (ht : w ≤ endpointTau p) :
    linear p 1 w correctionB ≤ -(endpointB p / 2) * w^2 * Real.log (1/w) := by
  rw [linear_correctionB_swap p 1 w]
  have H := critical_linear_right hp (w := 1-w) (by linarith) (by linarith)
  rw [show 1 - (1-w) = w by ring] at H
  exact H ht

end
end GraybillDeal
