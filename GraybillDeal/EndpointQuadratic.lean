module

public import GraybillDeal.EndpointDensity

@[expose] public section

set_option backward.isDefEq.respectTransparency false


/-! # The critical quadratic bound (B.3) -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal BigOperators

namespace GraybillDeal
noncomputable section

theorem yGamma_map {q u : ℝ} (hq : 0 < q) (hu : 0 < u) :
    (avgGamma q).map (fun Y => u*Y) = gammaMeasure (q/2) (q/(2*u)) := by
  unfold avgGamma
  rw [gamma_map_mul (by linarith) (by linarith) hu]
  congr 1
  ring

theorem critical_rate_mem {w : ℝ} (hw : 1/2 ≤ w) (hw' : w < 1) :
    1 / (2*w) ∈ Icc (1/2 : ℝ) 1 := by
  have hw0 : 0 < w := by linarith
  refine ⟨(le_div_iff₀ (by positivity)).2 (by linarith), (div_le_one (by positivity)).2 (by linarith)⟩

theorem critical_quadratic_right {q w : ℝ} (hq : 1 ≤ q) (hw : 1/2 ≤ w) (hw' : w < 1) :
    quadratic 1 q w a0 ≤ (4 * designMoment q + 1) * (1-w)^2 * (1 + Real.log (1/(1-w))) := by
  have hw0 : 0 < w := by linarith
  let u := 1-w
  let R := gammaMeasure (1/2) (1/(2*w))
  let Y := avgGamma q
  letI : SigmaFinite R := by unfold R; infer_instance
  letI : SigmaFinite chiOne := by unfold chiOne; infer_instance
  let d := designMoment q
  let l := Real.log (1/u)
  have hu : 0 < u := sub_pos.mpr hw'
  have hu' : u ≤ 1/2 := by unfold u; linarith
  have hl : 0 ≤ l := Real.log_nonneg ((le_div_iff₀ hu).2 (by linarith))
  have hq0 : 0 < q := by linarith
  letI : IsProbabilityMeasure Y := isProbabilityMeasure_gammaMeasure (by linarith) (by linarith)
  have hR := critical_rate_mem hw hw'
  have hd : 0 < d := by unfold d designMoment; positivity
  have hN : ∀ᵐ t ∂normalizedLaw 1 q w, 0 ≤ t 2 * a0 t ^ 2 := by
    filter_upwards [normalized_ae_pos 1 q w] with t ht
    exact mul_nonneg (ht 2).le (sq_nonneg _)
  change (∫ t, t 2 * a0 t ^ 2 ∂normalizedLaw 1 q w) ≤ (4*d+1)*u^2*(1+l)
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ (4*d+1)*u^2*(1+l))).1
  rw [ofReal_integral_eq_lintegral_ofReal (quadratic_a0_integrable le_rfl hq hw0 hw') hN]
  calc
    _ ≤ ∫⁻ t, ENNReal.ofReal (t 1 ^ 2 / W t) ∂normalizedLaw 1 q w := by
      apply lintegral_mono_ae
      filter_upwards [normalized_ae_pos 1 q w] with t ht
      exact ENNReal.ofReal_le_ofReal (z_a0_sq_le_y_sq_div_W ht)
    _ = ∫⁻ y, ∫⁻ t : ℝ × ℝ, ENNReal.ofReal (y ^ 2 / (t.1+t.2+y)) ∂R.prod chiOne
          ∂gammaMeasure (q/2) (q/(2*u)) := by
      rw [normalized_yxz_lintegral 1 q w _ (by fun_prop)]
      apply lintegral_congr
      intro y
      apply lintegral_congr
      intro t
      have hW : W (![t.1,y,t.2] : Coordinates) = t.1+t.2+y := by
        rw [W_eq]
        change t.1+y+t.2 = _
        ring
      rw [hW]
      rfl
    _ = ∫⁻ y, ∫⁻ t : ℝ × ℝ, ENNReal.ofReal ((u*y) ^ 2 / (t.1+t.2+u*y)) ∂R.prod chiOne ∂Y := by
      let f : ℝ → ℝ≥0∞ := fun y =>
        ∫⁻ t : ℝ × ℝ, ENNReal.ofReal (y ^ 2 / (t.1+t.2+y)) ∂R.prod chiOne
      have hf : Measurable f := by
        unfold f
        apply Measurable.lintegral_prod_right
        fun_prop
      rw [← yGamma_map hq0 hu]
      exact lintegral_map hf (by fun_prop)
    _ ≤ ∫⁻ y, ENNReal.ofReal (u^2 * ((3+l)*y^2+1)) ∂Y := by
      apply lintegral_mono_ae
      filter_upwards [gamma_ae_pos (q/2) (q/2)] with y hy
      have hY : 0 < y := hy
      have hY' : 0 < u*y := mul_pos hu hY
      simp_rw [div_eq_mul_inv, ENNReal.ofReal_mul (sq_nonneg (u*y))]
      rw [lintegral_const_mul _ (by fun_prop)]
      calc
        _ ≤ ENNReal.ofReal ((u*y)^2) *
            ENNReal.ofReal (Real.log (1+1/(u*y)) + 2) :=
          mul_le_mul_right (half_pair_resolvent (r := 1/(2*w)) (s := 1/2) hR.1 hR.2 (by norm_num) (by norm_num) hY') _
        _ ≤ _ := by
          rw [← ENNReal.ofReal_mul (sq_nonneg _)]
          apply ENNReal.ofReal_le_ofReal
          have hlog := log_inv_approx hu hu' hY
          have hsq := sq_log_inv_bound hY
          nlinarith only [mul_le_mul_of_nonneg_left hlog (sq_nonneg (u*y)),
            mul_le_mul_of_nonneg_left hsq (sq_nonneg u)]
    _ = ENNReal.ofReal (u^2 * ((3+l)*d+1)) := by
      have hi : Integrable (fun y : ℝ => y^2) Y :=
        gamma_integrable_sq (by linarith) (by linarith)
      have hI : Integrable (fun y : ℝ => u^2 * ((3+l)*y^2+1)) Y :=
        ((hi.const_mul (3+l)).add (integrable_const 1)).const_mul (u^2)
      rw [← ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun _ => by positivity)]
      congr 1
      rw [integral_const_mul, integral_add (hi.const_mul (3+l)) (integrable_const 1),
        integral_const_mul, avgGamma_second hq0, integral_const]
      simp [d]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      have H : (3+l)*d+1 ≤ (4*d+1)*(1+l) := by
        nlinarith only [hd.le, hl, mul_nonneg hd.le hl]
      nlinarith only [mul_le_mul_of_nonneg_left H (sq_nonneg u)]

theorem critical_quadratic_left {p w : ℝ} (hp : 1 ≤ p) (hw : 0 < w) (hw' : w ≤ 1/2) :
    quadratic p 1 w a0 ≤ (4 * designMoment p + 1) * w^2 * (1 + Real.log (1/w)) := by
  rw [quadratic_a0_swap hp le_rfl hw (by linarith)]
  have H := critical_quadratic_right hp (w := 1-w) (by linarith) (by linarith)
  rwa [show 1 - (1-w) = w by ring] at H

end
end GraybillDeal
