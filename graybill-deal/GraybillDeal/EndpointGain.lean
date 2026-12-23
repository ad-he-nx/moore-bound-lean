module

public import GraybillDeal.EndpointError

@[expose] public section

set_option backward.isDefEq.respectTransparency false


/-! # The logarithmic gain on the main support at a size-two endpoint -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal BigOperators Topology Classical

namespace GraybillDeal
noncomputable section

def mainGain (t : Coordinates) : ℝ :=
  supportRight.indicator (fun t => t 1 ^ 2 * (t 2 * t 0 / (S t * W t ^ 2))) t

@[fun_prop] theorem measurable_mainGain : Measurable mainGain := by
  unfold mainGain
  exact Measurable.indicator (by fun_prop) measurableSet_supportRight

theorem mainGain_nonneg {t : Coordinates} (ht : positive t) : 0 ≤ mainGain t := by
  unfold mainGain
  by_cases H : t ∈ supportRight
  · rw [indicator_of_mem H]
    have hS := S_pos ht
    exact mul_nonneg (sq_nonneg _) (div_nonneg (mul_nonneg (ht 2).le (ht 0).le)
      (mul_nonneg hS.le (sq_nonneg _)))
  · rw [indicator_of_notMem H]

theorem mainGain_le_z_a0 {t : Coordinates} (ht : positive t) : mainGain t ≤ t 2 * a0 t := by
  unfold mainGain
  by_cases H : t ∈ supportRight
  · rw [indicator_of_mem H]
    have hS := S_pos ht
    have hW := W_pos ht
    have hys : t 1 / S t ≤ 1 := (div_le_one hS).2 (by unfold S; linarith [ht 0])
    calc
      _ = t 1 / S t * (t 2*a0 t) := by unfold a0; field_simp [hS.ne', hW.ne']
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right hys (mul_nonneg (ht 2).le (a0_nonneg ht))
  · rw [indicator_of_notMem H]
    exact mul_nonneg (ht 2).le (a0_nonneg ht)

theorem mainGain_integrable {p q w : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hw : 0 < w) (hw' : w < 1) :
    Integrable mainGain (normalizedLaw p q w) := by
  refine (z_a0_integrable hp hq hw hw').mono' measurable_mainGain.aestronglyMeasurable ?_
  filter_upwards [normalized_ae_pos p q w] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (mainGain_nonneg ht)]
  exact mainGain_le_z_a0 ht

private theorem gain_on_box {u v x y : ℝ}
    (hu : 0 < u) (hy : u ≤ y) (hy' : y ≤ 2*u)
    (hv : 24*u < v) (hx : x ∈ Icc (v/3) (2*v/3)) :
    u^2/(16*v) ≤ mainGain ![x,y,v-x] := by
  have hv0 : 0 < v := by linarith
  have hx0 : 0 < x := by linarith [hx.1]
  have hy0 : 0 < y := hu.trans_le hy
  have hz0 : 0 < v-x := by linarith [hx.2]
  have ht : positive (![x,y,v-x] : Coordinates) := by
    intro i
    fin_cases i <;> first | exact hx0 | exact hy0 | exact hz0
  have hS : S (![x,y,v-x] : Coordinates) = x+y := rfl
  have hW : W (![x,y,v-x] : Coordinates) = v+y := by
    rw [W_eq]
    change x+y+(v-x) = _
    ring
  have hxy : 3*y ≤ x := by linarith [hx.1]
  rw [mainGain, indicator_of_mem (show (![x,y,v-x] : Coordinates) ∈ supportRight from hxy),
    hS, hW]
  change u^2/(16*v) ≤ y^2 * ((v-x)*x / ((x+y)*(v+y)^2))
  have h1 : 3/4 ≤ x/(x+y) := (le_div_iff₀ (add_pos hx0 hy0)).2 (by linarith)
  have h2 : v/3 ≤ v-x := by linarith [hx.2]
  have h3 : (v+y)^2 ≤ 4*v^2 := by
    have h : v+y ≤ 2*v := by linarith
    nlinarith only [pow_le_pow_left₀ (add_pos hv0 hy0).le h 2]
  have H : 1/(16*v) ≤ ((v-x)*x / ((x+y)*(v+y)^2)) := by
    calc
      _ = ((v/3)*(3/4))/(4*v^2) := by field_simp [hv0.ne']; ring
      _ ≤ ((v-x)*(x/(x+y)))/(4*v^2) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact mul_le_mul h2 h1 (by norm_num) hz0.le
      _ ≤ ((v-x)*(x/(x+y)))/((v+y)^2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) h3
      _ = _ := by rw [← mul_div_assoc, div_div]
  calc
    _ = u^2 * (1/(16*v)) := by rw [← mul_div_assoc, mul_one]
    _ ≤ _ := mul_le_mul (pow_le_pow_left₀ hu.le hy 2) H (by positivity) (sq_nonneg _)

private theorem critical_gain_section {r u y : ℝ} (hr : 1/2 ≤ r) (hr' : r ≤ 1)
    (hu : 0 < u) (hu' : u < 1/24) (hy : u ≤ y) (hy' : y ≤ 2*u) :
    ENNReal.ofReal (u^2/(48*Real.pi*Real.exp 1) * Real.log (1/(24*u))) ≤
      ∫⁻ t : ℝ × ℝ, ENNReal.ofReal (mainGain ![t.1,y,t.2])
        ∂(gammaMeasure (1/2) r).prod chiOne := by
  have hm : Measurable (fun t : ℝ × ℝ =>
      ENNReal.ofReal (mainGain ![t.2,y,t.1-t.2])) := by
    apply Measurable.ennreal_ofReal
    apply measurable_mainGain.comp
    apply measurable_pi_lambda
    intro i
    fin_cases i <;> simp <;> fun_prop
  have hShear := gamma_pair_shear (a := 1/2) (b := 1/2) (r := r) (s := 1/2)
    (by norm_num) (by norm_num) (by linarith) (by norm_num)
    (fun v x => ENNReal.ofReal (mainGain ![x,y,v-x])) hm
  have hOrig : (∫⁻ t : ℝ × ℝ, ENNReal.ofReal (mainGain ![t.1,y,t.2])
      ∂(gammaMeasure (1/2) r).prod chiOne) =
      ∫⁻ v in Ioi (0:ℝ), ∫⁻ x in Ioo 0 v, ENNReal.ofReal (pairDensity (1/2) (1/2) r (1/2) v x) *
        ENNReal.ofReal (mainGain ![x,y,v-x]) := by
    rw [← hShear]
    apply lintegral_congr
    intro t
    change ENNReal.ofReal (mainGain ![t.1,y,t.2]) =
      ENNReal.ofReal (mainGain ![t.1,y,t.1+t.2-t.1])
    rw [add_sub_cancel_left]
  rw [hOrig]
  have hA : 0 < 24*u := by positivity
  have hA' : 24*u < 1 := by linarith
  let c := u^2/(48*Real.pi*Real.exp 1)
  have hc : 0 ≤ c := by unfold c; positivity
  have hInt : (∫⁻ v in Ioo (24*u) 1, ENNReal.ofReal (c * v⁻¹)) =
      ENNReal.ofReal (c * Real.log (1/(24*u))) := by
    have hi : IntegrableOn (fun v : ℝ => c * v⁻¹) (Ioo (24*u) 1) := by
      refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioo_subset_Icc_self
      apply continuousOn_const.mul
      exact continuousOn_id.inv₀ (fun v hv => (hA.trans_le hv.1).ne')
    have hnon : ∀ᵐ v : ℝ ∂volume.restrict (Ioo (24*u) 1), 0 ≤ c*v⁻¹ := by
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo :
        MeasurableSet (Ioo (24*u) (1:ℝ)))] with v hv
      exact mul_nonneg hc (inv_nonneg.mpr (hA.trans hv.1).le)
    rw [← ofReal_integral_eq_lintegral_ofReal hi hnon, integral_const_mul,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hA'.le,
      integral_inv_of_pos hA (by norm_num)]
  rw [← hInt]
  have hInterval : Ioo (24*u) 1 ⊆ Ioi (0:ℝ) :=
    Ioo_subset_Ioi_self.trans (Ioi_subset_Ioi hA.le)
  refine le_trans ?_ (lintegral_mono_set hInterval)
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo :
    MeasurableSet (Ioo (24*u) (1:ℝ)))] with v hv
  have hv0 : 0 < v := hA.trans hv.1
  have hsub : Icc (v/3) (2*v/3) ⊆ Ioo (0:ℝ) v := by
    intro x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  let K := (1/(Real.pi*Real.exp 1*v)) * (u^2/(16*v))
  have hK : 0 ≤ K := by unfold K; positivity
  have H : (∫⁻ x in Icc (v/3) (2*v/3), ENNReal.ofReal K) = ENNReal.ofReal (c * v⁻¹) := by
    rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul hK]
    congr 1
    unfold K c
    field_simp [hv0.ne', Real.pi_pos.ne', (Real.exp_pos 1).ne']
    ring
  rw [← H]
  refine le_trans ?_ (lintegral_mono_set hsub)
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc :
    MeasurableSet (Icc (v/3) (2*v/3)))] with x hx
  unfold K
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 1/(Real.pi*Real.exp 1*v))]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal
      (half_pair_density_lower (s := 1/2) hr hr' (by norm_num) (by norm_num) hv0 hv.2.le (hsub hx)))
    (ENNReal.ofReal_le_ofReal (gain_on_box hu hy hy' hv.1 hx))

def endpointB (q : ℝ) : ℝ := boxProbability q / (96 * Real.pi * Real.exp 1)

theorem endpointB_pos {q : ℝ} (hq : 0 < q) : 0 < endpointB q := by
  unfold endpointB
  exact div_pos (boxProbability_pos hq) (by positivity)

theorem critical_gain_lower {q w : ℝ} (hq : 1 ≤ q) (hw : 1/2 ≤ w) (hw' : w < 1)
    (hu' : 1-w < 1/24) :
    endpointB q * (1-w)^2 * Real.log (1/(24*(1-w))) ≤
      w * ∫ t, mainGain t ∂normalizedLaw 1 q w := by
  let u := 1-w
  let P := normalizedLaw 1 q w
  let R := gammaMeasure (1/2) (1/(2*w))
  let Y := avgGamma q
  let c := u^2/(48*Real.pi*Real.exp 1) * Real.log (1/(24*u))
  have hu : 0 < u := sub_pos.mpr hw'
  have hw0 : 0 < w := by linarith
  have hq0 : 0 < q := by linarith
  have hA : 0 < 24*u := by positivity
  have hA' : 24*u < 1 := by change u < 1/24 at hu'; linarith
  have hc : 0 ≤ c := by
    unfold c
    have hL : 0 ≤ Real.log (1/(24*u)) := Real.log_nonneg ((le_div_iff₀ hA).2 (by linarith))
    positivity
  letI : IsProbabilityMeasure Y := isProbabilityMeasure_gammaMeasure (by linarith) (by linarith)
  letI : SigmaFinite R := by unfold R; infer_instance
  letI : SigmaFinite chiOne := by unfold chiOne; infer_instance
  have hR := critical_rate_mem hw hw'
  have hNon : ∀ᵐ t ∂P, 0 ≤ mainGain t :=
    (normalized_ae_pos 1 q w).mono fun _ ht => mainGain_nonneg ht
  have hi := mainGain_integrable le_rfl hq hw0 hw'
  have hI : c * boxProbability q ≤ (∫ t, mainGain t ∂P) := by
    apply (ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae hNon)).1
    rw [ofReal_integral_eq_lintegral_ofReal hi hNon,
      normalized_yxz_lintegral 1 q w _ measurable_mainGain.ennreal_ofReal]
    let f : ℝ → ℝ≥0∞ := fun y =>
      ∫⁻ t : ℝ × ℝ, ENNReal.ofReal (mainGain ![t.1,y,t.2]) ∂R.prod chiOne
    have hf : Measurable f := by
      apply Measurable.lintegral_prod_right
      apply Measurable.ennreal_ofReal
      apply measurable_mainGain.comp
      apply measurable_pi_lambda
      intro i
      fin_cases i <;> simp <;> fun_prop
    change ENNReal.ofReal (c * boxProbability q) ≤
      ∫⁻ y, f y ∂gammaMeasure (q/2) (q/(2*u))
    rw [← yGamma_map hq0 hu, lintegral_map hf (by fun_prop)]
    have hBox : ∫⁻ y, (Icc (1:ℝ) 2).indicator (fun _ => ENNReal.ofReal c) y ∂Y =
        ENNReal.ofReal (c * boxProbability q) := by
      rw [lintegral_indicator_const measurableSet_Icc, ENNReal.ofReal_mul hc]
      unfold boxProbability
      rw [ENNReal.ofReal_toReal (measure_ne_top Y _), mul_comm]
    rw [← hBox]
    apply lintegral_mono
    intro y
    by_cases hy : y ∈ Icc (1:ℝ) 2
    · rw [indicator_of_mem hy]
      apply critical_gain_section hR.1 hR.2 hu hu'
      · have h := mul_le_mul_of_nonneg_left hy.1 hu.le
        simpa using h
      · have h := mul_le_mul_of_nonneg_left hy.2 hu.le
        simpa [mul_comm] using h
    · rw [indicator_of_notMem hy]
      exact zero_le
  calc
    _ = (1/2 : ℝ) * (c * boxProbability q) := by unfold c endpointB u; ring
    _ ≤ w * (c * boxProbability q) := mul_le_mul_of_nonneg_right hw
      (mul_nonneg hc ENNReal.toReal_nonneg)
    _ ≤ _ := mul_le_mul_of_nonneg_left hI hw0.le

end
end GraybillDeal
