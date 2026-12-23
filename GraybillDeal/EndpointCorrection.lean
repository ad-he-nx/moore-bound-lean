module

public import GraybillDeal.EndpointQuadratic

@[expose] public section

set_option backward.isDefEq.respectTransparency false


/-! # The size-two correction and its regular-endpoint bound (B.5) -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal BigOperators Classical

namespace GraybillDeal
noncomputable section

def supportRight : Set Coordinates := {t | 3*t 1 ≤ t 0}

def supportLeft : Set Coordinates := {t | 3*t 0 ≤ t 1}

def correctionB (t : Coordinates) : ℝ :=
  if t ∈ positiveOrthant then
    (if t ∈ supportRight then a0 t else 0) - (if t ∈ supportLeft then a0 t else 0)
  else 0

@[fun_prop] theorem measurable_a0 : Measurable a0 := by unfold a0; fun_prop

theorem measurableSet_supportRight : MeasurableSet supportRight :=
  measurableSet_le (measurable_const.mul (measurable_pi_apply 1)) (measurable_pi_apply 0)

theorem measurableSet_supportLeft : MeasurableSet supportLeft :=
  measurableSet_le (measurable_const.mul (measurable_pi_apply 0)) (measurable_pi_apply 1)

@[fun_prop] theorem measurable_correctionB : Measurable correctionB := by
  unfold correctionB
  exact Measurable.ite measurableSet_positiveOrthant
    ((Measurable.ite measurableSet_supportRight measurable_a0 measurable_const).sub
      (Measurable.ite measurableSet_supportLeft measurable_a0 measurable_const)) measurable_const

theorem abs_correctionB_le {t : Coordinates} (ht : positive t) : |correctionB t| ≤ a0 t := by
  rw [correctionB, if_pos (show t ∈ positiveOrthant from ht)]
  split_ifs <;> simp [abs_of_nonneg (a0_nonneg ht), a0_nonneg ht]

theorem correctionB_degreeZero : DegreeZero correctionB := by
  intro c hc t
  have hpos : (c • t) ∈ positiveOrthant ↔ t ∈ positiveOrthant := by
    change (∀ i, 0 < c * t i) ↔ ∀ i, 0 < t i
    simp [mul_pos_iff_of_pos_left hc]
  have hW : W (c • t) = c * W t := by simp [W, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  have hR : (c • t) ∈ supportRight ↔ t ∈ supportRight := by
    change 3 * (c*t 1) ≤ c*t 0 ↔ 3*t 1 ≤ t 0
    rw [show 3*(c*t 1) = c*(3*t 1) by ring]
    exact mul_le_mul_iff_right₀ hc
  have hL : (c • t) ∈ supportLeft ↔ t ∈ supportLeft := by
    change 3 * (c*t 0) ≤ c*t 1 ↔ 3*t 0 ≤ t 1
    rw [show 3*(c*t 0) = c*(3*t 0) by ring]
    exact mul_le_mul_iff_right₀ hc
  simp only [correctionB, hpos, hR, hL]
  split_ifs with ht
  all_goals try rfl
  all_goals
    have hw := W_pos (show positive t from ht)
    have he : a0 (c • t) = a0 t := by
      simp only [a0, hW, Pi.smul_apply, smul_eq_mul]
      field_simp [hc.ne', hw.ne']
    rw [he]

theorem h_sub_abs_le {w : ℝ} (hw : 0 < w) (hw' : w < 1) (t : Coordinates) :
    |h t - w| ≤ 1 := by
  obtain ⟨hl, hu⟩ := h_mem t
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem h_sub_abs_right {w : ℝ} (hw' : w < 1) {t : Coordinates} (ht : positive t) :
    |h t - w| ≤ (1-w) + t 1 / S t := by
  have hS := S_pos ht
  have he : h t - w = (1-w) - t 1 / S t := by
    rw [h_eq ht]
    field_simp [hS.ne']
    unfold S
    ring
  rw [he]
  simpa [abs_of_nonneg (sub_nonneg.mpr hw'.le), abs_of_nonneg (div_nonneg (ht 1).le hS.le)]
    using abs_sub_le (1-w) 0 (t 1 / S t)

theorem z_a0_integrable {p q w : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hw : 0 < w) (hw' : w < 1) :
    Integrable (fun t => t 2 * a0 t) (normalizedLaw p q w) := by
  refine ((normalized_z_integrable hp hq hw hw').const_mul (1/4)).mono' (by fun_prop) ?_
  filter_upwards [normalized_ae_pos p q w] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (ht 2).le (a0_nonneg ht))]
  simpa [mul_comm] using mul_le_mul_of_nonneg_left (a0_le_quarter ht) (ht 2).le

theorem linear_correctionB_integrable {p q w : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hw : 0 < w) (hw' : w < 1) :
    Integrable (fun t => t 2 * (h t-w) * correctionB t) (normalizedLaw p q w) := by
  refine (z_a0_integrable hp hq hw hw').mono' (by fun_prop) ?_
  filter_upwards [normalized_ae_pos p q w] with t ht
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (ht 2)]
  have H := mul_le_mul (h_sub_abs_le hw hw' t) (abs_correctionB_le ht)
    (abs_nonneg _) zero_le_one
  simpa [mul_assoc] using mul_le_mul_of_nonneg_left H (ht 2).le

theorem normalized_y_integrable {p q w : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hw : 0 < w) (hw' : w < 1) :
    Integrable (fun t : Coordinates => t 1) (normalizedLaw p q w) := by
  let Q := gammaMeasure (q / 2) (q / (2*(1-w)))
  have hm : MeasurePreserving (Function.eval (1 : Fin 3)) (normalizedLaw p q w) Q :=
    normalized_eval_preserving hp hq hw hw' 1
  have hi : Integrable (fun x : ℝ => x) ((normalizedLaw p q w).map (Function.eval 1)) := by
    rw [hm.map_eq]
    exact gamma_integrable_id (by linarith) (div_pos (by linarith) (by linarith))
  exact hi.comp_measurable hm.measurable

theorem normalized_y_mean {p q w : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hw : 0 < w) (hw' : w < 1) :
    (∫ t : Coordinates, t 1 ∂normalizedLaw p q w) = 1 - w := by
  let Q := gammaMeasure (q / 2) (q / (2*(1-w)))
  have hm : MeasurePreserving (Function.eval (1 : Fin 3)) (normalizedLaw p q w) Q :=
    normalized_eval_preserving hp hq hw hw' 1
  calc
    _ = ∫ x, x ∂Q := by
      rw [← hm.map_eq]
      exact (integral_map (f := fun x : ℝ => x) hm.measurable.aemeasurable
        aestronglyMeasurable_id).symm
    _ = _ := by
      unfold Q
      rw [gamma_mean (by linarith) (div_pos (by linarith) (by linarith))]
      field_simp [show q ≠ 0 by linarith, (sub_pos.mpr hw').ne']

theorem correctionB_swap {t : Coordinates} (ht : positive t) : correctionB (swapXY t) = -correctionB t := by
  have hs : positive (swapXY t) := by
    intro i
    fin_cases i <;> first | exact ht 0 | exact ht 1 | exact ht 2
  have hW : W (swapXY t) = W t := by
    rw [W_eq, W_eq]
    change t 1 + t 0 + t 2 = t 0 + t 1 + t 2
    ring
  have hA : a0 (swapXY t) = a0 t := by
    unfold a0
    rw [hW]
    change t 1 * t 0 / W t ^ 2 = t 0 * t 1 / W t ^ 2
    rw [mul_comm (t 1) (t 0)]
  have hr : swapXY t ∈ supportRight ↔ t ∈ supportLeft := Iff.rfl
  have hl : swapXY t ∈ supportLeft ↔ t ∈ supportRight := Iff.rfl
  rw [correctionB, correctionB, if_pos (show swapXY t ∈ positiveOrthant from hs),
    if_pos (show t ∈ positiveOrthant from ht), hA]
  simp only [hr, hl]
  ring

theorem linear_correctionB_swap (p q w : ℝ) :
    linear p q w correctionB = linear q p (1 - w) correctionB := by
  have hmp := normalized_swap_preserving p q w
  unfold linear
  calc
    _ = ∫ t, (swapXY t) 2 * (h (swapXY t) - (1-w)) * correctionB (swapXY t)
        ∂normalizedLaw p q w := by
      apply integral_congr_ae
      filter_upwards [normalized_ae_pos p q w] with t ht
      have hs : positive (swapXY t) := by
        intro i
        fin_cases i <;> first | exact ht 0 | exact ht 1 | exact ht 2
      rw [correctionB_swap ht, h_eq hs, h_eq ht]
      change t 2 * (t 0 / S t - w) * correctionB t =
        t 2 * (t 1 / S (swapXY t) - (1-w)) * -correctionB t
      have hS : S (swapXY t) = S t := by change t 1 + t 0 = t 0 + t 1; ring
      rw [hS]
      field_simp [(S_pos ht).ne']
      unfold S
      ring
    _ = _ := by
      rw [← hmp.map_eq]
      exact (integral_map hmp.measurable.aemeasurable
        (by fun_prop : Measurable fun t => t 2 * (h t - (1-w)) * correctionB t).aestronglyMeasurable).symm

theorem regular_linear_right {p q w : ℝ} (hp : 1 < p) (hq : 1 ≤ q)
    (hw : 1 / 2 ≤ w) (hw' : w < 1) :
    |linear p q w correctionB| ≤ (1/4 + designMoment q * (2*p/(p-1))) * (1-w)^2 := by
  let P := normalizedLaw p q w
  let u := 1-w
  have hw0 : 0 < w := by linarith
  have hu : 0 < u := by unfold u; linarith
  have hI := linear_correctionB_integrable hp.le hq hw0 hw'
  obtain ⟨hJ, hB⟩ := normalized_y_inverse_sum hp hq hw0 hw' hw
  let f : Coordinates → ℝ := fun t => t 2 * (h t-w) * correctionB t
  have hi := ((normalized_y_integrable hp.le hq hw0 hw').const_mul (u/4)).add hJ
  have hbound : ∀ᵐ t ∂P, |f t| ≤ u/4*t 1 + t 1 ^ 2 / (t 0 + t 2) := by
    filter_upwards [normalized_ae_pos p q w] with t ht
    unfold f
    rw [abs_mul, abs_mul, abs_of_pos (ht 2)]
    have htS : 0 ≤ t 1 / S t := div_nonneg (ht 1).le (S_pos ht).le
    have H := mul_le_mul (h_sub_abs_right hw' ht) (abs_correctionB_le ht)
      (abs_nonneg _) (add_nonneg hu.le htS)
    calc
      _ ≤ t 2 * ((u+t 1/S t)*a0 t) := by
        simpa [mul_assoc] using mul_le_mul_of_nonneg_left H (ht 2).le
      _ = u*(t 2*a0 t) + (t 1/S t)*(t 2*a0 t) := by ring
      _ ≤ _ := by
        have hq := mul_le_mul_of_nonneg_left (z_a0_le_y_quarter ht) hu.le
        nlinarith only [hq, y_over_S_z_a0 ht]
  calc
    |linear p q w correctionB| ≤ ∫ t, |f t| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ t, u/4*t 1 + t 1 ^ 2 / (t 0 + t 2) ∂P := integral_mono_ae hI.abs hi hbound
    _ = (u/4)*u + ∫ t, t 1 ^ 2 / (t 0 + t 2) ∂P := by
      rw [integral_add ((normalized_y_integrable hp.le hq hw0 hw').const_mul (u/4)) hJ,
        integral_const_mul]
      rw [normalized_y_mean hp.le hq hw0 hw']
    _ ≤ _ := by nlinarith only [hB]

theorem regular_linear_left {p q w : ℝ} (hp : 1 ≤ p) (hq : 1 < q)
    (hw : 0 < w) (hw' : w ≤ 1 / 2) :
    |linear p q w correctionB| ≤ (1/4 + designMoment p * (2*q/(q-1))) * w^2 := by
  rw [linear_correctionB_swap p q w]
  have H := regular_linear_right hq hp (w := 1-w) (by linarith) (by linarith)
  rwa [show 1 - (1-w) = w by ring] at H


/-- The bounds available on any compact variance-ratio interval. -/
theorem central_endpoint_bounds {p q w : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hw : 0 < w) (hw' : w < 1) :
    |linear p q w correctionB| ≤ 1/4 ∧ quadratic p q w a0 ≤ 1/16 := by
  let P := normalizedLaw p q w
  have hZ := normalized_z_integrable hp hq hw hw'
  have hz4 : ∀ᵐ t ∂P, t 2 * a0 t ≤ (1/4)*t 2 := by
    filter_upwards [normalized_ae_pos p q w] with t ht
    simpa [mul_comm] using mul_le_mul_of_nonneg_left (a0_le_quarter ht) (ht 2).le
  have hz16 : ∀ᵐ t ∂P, t 2 * a0 t ^ 2 ≤ (1/16)*t 2 := by
    filter_upwards [normalized_ae_pos p q w] with t ht
    have H := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (a0_nonneg ht) (a0_le_quarter ht) 2) (ht 2).le
    nlinarith only [H]
  constructor
  · let f : Coordinates → ℝ := fun t => t 2*(h t-w)*correctionB t
    have hM : ∀ᵐ t ∂P, |f t| ≤ t 2*a0 t := by
      filter_upwards [normalized_ae_pos p q w] with t ht
      change |t 2 * (h t-w) * correctionB t| ≤ _
      rw [abs_mul, abs_mul, abs_of_pos (ht 2)]
      have H := mul_le_mul (h_sub_abs_le hw hw' t) (abs_correctionB_le ht)
        (abs_nonneg _) zero_le_one
      simpa [mul_assoc] using mul_le_mul_of_nonneg_left H (ht 2).le
    calc
      _ ≤ ∫ t, |f t| ∂P := abs_integral_le_integral_abs
      _ ≤ ∫ t, (1/4)*t 2 ∂P :=
        integral_mono_ae (linear_correctionB_integrable hp hq hw hw').abs
          (hZ.const_mul _) (hM.mp (hz4.mono fun _ h₁ h₂ => h₂.trans h₁))
      _ = _ := by rw [integral_const_mul, normalized_z_mean hp hq hw hw', mul_one]
  · calc
      _ ≤ ∫ t, (1/16)*t 2 ∂P :=
        integral_mono_ae (quadratic_a0_integrable hp hq hw hw') (hZ.const_mul _) hz16
      _ = _ := by rw [integral_const_mul, normalized_z_mean hp hq hw hw', mul_one]

end
end GraybillDeal
