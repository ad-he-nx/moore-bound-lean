module

public import GraybillDeal.UniformDomination
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

set_option backward.isDefEq.respectTransparency false


/-! # Density and one-dimensional integral bounds at a size-two endpoint -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal BigOperators Topology

namespace GraybillDeal
noncomputable section

theorem half_density {r x : ℝ} (hx : 0 < x) :
    gammaDensity (1/2) r x =
      (Real.sqrt r / Real.sqrt Real.pi) * (Real.sqrt x)⁻¹ * Real.exp (-r*x) := by
  unfold gammaDensity
  rw [Real.Gamma_one_half_eq, show (1/2 : ℝ) - 1 = -(1/2) by norm_num,
    Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]

theorem half_density_upper {r x : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (hx : 0 < x) :
    gammaDensity (1/2) r x ≤ (Real.sqrt x)⁻¹ := by
  rw [half_density hx]
  have hπ : 1 < Real.pi := by linarith [Real.pi_gt_three]
  have h0 : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 (by linarith)
  have h1 : Real.sqrt r / Real.sqrt Real.pi ≤ 1 :=
    (div_le_one h0).2 (Real.sqrt_le_sqrt (by linarith))
  have h2 : Real.exp (-r*x) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith only [mul_nonneg hr.le hx.le])
  have hX : 0 ≤ (Real.sqrt x)⁻¹ := by positivity
  calc
    _ ≤ 1 * (Real.sqrt x)⁻¹ * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_right h1 hX) h2 (Real.exp_pos _).le (by positivity)
    _ = _ := by ring

private theorem half_pair_density {r s v x : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hx : x ∈ Ioo 0 v) :
    pairDensity (1/2) (1/2) r s v x =
      Real.sqrt (r*s) / (Real.pi * Real.sqrt (x*(v-x))) *
        Real.exp (-(r*x+s*(v-x))) := by
  have hx0 := hx.1
  have hx1 := sub_pos.mpr hx.2
  unfold pairDensity
  rw [half_density hx0, half_density hx1, Real.sqrt_mul hr.le, Real.sqrt_mul hx0.le,
    show -(r*x+s*(v-x)) = -r*x + -s*(v-x) by ring, Real.exp_add]
  have hπ := Real.pi_pos
  have hπ' := Real.sqrt_pos.2 hπ
  have h0 := Real.sqrt_pos.2 hx0
  have h1 := Real.sqrt_pos.2 hx1
  have hPiSq := Real.sq_sqrt hπ.le
  field_simp [hπ.ne', hπ'.ne', h0.ne', h1.ne']
  rw [hPiSq]

/-- The joint density after the shear is at least 1/(π e v) on the central part of the slice. -/
theorem half_pair_density_lower {r s v x : ℝ}
    (hr : 1/2 ≤ r) (hr' : r ≤ 1) (hs : 1/2 ≤ s) (hs' : s ≤ 1)
    (hv : 0 < v) (hv' : v ≤ 1) (hx : x ∈ Ioo 0 v) :
    1 / (Real.pi * Real.exp 1 * v) ≤ pairDensity (1/2) (1/2) r s v x := by
  have hr0 : 0 < r := by linarith
  have hs0 : 0 < s := by linarith
  rw [half_pair_density hr0 hs0 hx]
  have hπ := Real.pi_pos
  have hx0 := hx.1
  have hx1 := sub_pos.mpr hx.2
  have hA : 1/2 ≤ Real.sqrt (r*s) := by
    calc
      _ = Real.sqrt (1/2 * (1/2 : ℝ)) := by
        rw [show (1/2 : ℝ) * (1/2) = (1/2)^2 by ring, Real.sqrt_sq (by norm_num)]
      _ ≤ _ := Real.sqrt_le_sqrt (mul_le_mul hr hs (by norm_num) hr0.le)
  have hB : Real.sqrt (x*(v-x)) ≤ v/2 := by
    calc
      _ ≤ Real.sqrt ((v/2)^2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (x-v/2)])
      _ = _ := Real.sqrt_sq (by positivity)
  have hE : Real.exp (-1) ≤ Real.exp (-(r*x+s*(v-x))) := by
    apply Real.exp_le_exp.2
    linarith only [mul_le_mul_of_nonneg_right hr' hx0.le, mul_le_mul_of_nonneg_right hs' hx1.le, hv']
  have hden : 0 < Real.pi * Real.sqrt (x*(v-x)) := mul_pos hπ (Real.sqrt_pos.2 (mul_pos hx0 hx1))
  have hD : 1 / (Real.pi * v) ≤ Real.sqrt (r*s) / (Real.pi * Real.sqrt (x*(v-x))) := by
    calc
      _ = (1/2) / (Real.pi * (v/2)) := by field_simp [hπ.ne', hv.ne']
      _ ≤ (1/2) / (Real.pi * Real.sqrt (x*(v-x))) :=
        div_le_div_of_nonneg_left (by norm_num) hden (mul_le_mul_of_nonneg_left hB hπ.le)
      _ ≤ _ := div_le_div_of_nonneg_right hA hden.le
  calc
    _ = (1 / (Real.pi * v)) * Real.exp (-1) := by rw [Real.exp_neg]; ring
    _ ≤ _ := mul_le_mul hD hE (Real.exp_pos _).le (by positivity)

theorem half_pair_density_integral_upper {r s v : ℝ}
    (hr : 1/2 ≤ r) (hr' : r ≤ 1) (hs : 1/2 ≤ s) (hs' : s ≤ 1) (hv : 0 < v) :
    (∫⁻ x in Ioo 0 v, ENNReal.ofReal (pairDensity (1/2) (1/2) r s v x)) ≤
      ENNReal.ofReal (Real.exp (-(1/2)*v)) := by
  have hr0 : 0 < r := by linarith
  have hs0 : 0 < s := by linarith
  have H : (∫⁻ x in Ioo 0 v, ENNReal.ofReal (pairDensity (1/2) (1/2) (1/2) (1/2) v x)) =
      ENNReal.ofReal ((1/2) * Real.exp (-(1/2)*v)) := by
    rw [pairDensity_common_integral (by norm_num) (by norm_num) (by norm_num) hv]
    congr 1
    norm_num [gammaDensity, Real.Gamma_one]
  calc
    _ ≤ ∫⁻ x in Ioo 0 v, 2 * ENNReal.ofReal (pairDensity (1/2) (1/2) (1/2) (1/2) v x) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo : MeasurableSet (Ioo (0 : ℝ) v))]
        with x hx
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ))]
      apply ENNReal.ofReal_le_ofReal
      rw [half_pair_density hr0 hs0 hx, half_pair_density (by norm_num) (by norm_num) hx]
      have hx0 := hx.1
      have hx1 := sub_pos.mpr hx.2
      have hden : 0 < Real.pi * Real.sqrt (x*(v-x)) :=
        mul_pos Real.pi_pos (Real.sqrt_pos.2 (mul_pos hx0 hx1))
      have hR : Real.sqrt (r*s) ≤ 1 := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by simpa using mul_le_mul hr' hs' hs0.le zero_le_one)
      have hE : Real.exp (-(r*x+s*(v-x))) ≤ Real.exp (-((1/2)*x+(1/2)*(v-x))) := by
        apply Real.exp_le_exp.2
        linarith only [mul_le_mul_of_nonneg_right hr hx0.le, mul_le_mul_of_nonneg_right hs hx1.le]
      rw [show Real.sqrt ((1/2 : ℝ)*(1/2)) = 1/2 by
        rw [show (1/2 : ℝ)*(1/2) = (1/2)^2 by ring, Real.sqrt_sq (by norm_num)]]
      calc
        _ ≤ (1 / (Real.pi * Real.sqrt (x*(v-x)))) * Real.exp (-((1/2)*x+(1/2)*(v-x))) :=
          mul_le_mul (div_le_div_of_nonneg_right hR hden.le) hE (Real.exp_pos _).le (by positivity)
        _ = _ := by ring
    _ = _ := by
      rw [lintegral_const_mul _ (by unfold pairDensity; fun_prop), H,
        ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ))]
      congr 1
      ring

theorem half_pair_sum_lintegral_upper {r s : ℝ}
    (hr : 1/2 ≤ r) (hr' : r ≤ 1) (hs : 1/2 ≤ s) (hs' : s ≤ 1)
    (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ t : ℝ × ℝ, f (t.1+t.2) ∂(gammaMeasure (1/2) r).prod (gammaMeasure (1/2) s)) ≤
      ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(1/2)*v)) * f v := by
  rw [gamma_pair_shear (by norm_num) (by norm_num) (by linarith) (by linarith)
    (fun v _ => f v) (hf.comp measurable_fst)]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))]
    with v hv
  rw [lintegral_mul_const _ (by unfold pairDensity; fun_prop)]
  exact mul_le_mul_left (half_pair_density_integral_upper hr hr' hs hs' hv) _

theorem log_inv_approx {u Y : ℝ} (hu : 0 < u) (hu' : u ≤ 1/2) (hY : 0 < Y) :
    Real.log (1 + 1 / (u*Y)) ≤ 1 + Real.log (1/u) + max 0 (Real.log (1/Y)) := by
  have h1u : 1 ≤ 1/u := (le_div_iff₀ hu).2 (by linarith)
  have hbase : Real.log (1 + 1/u) ≤ 1 + Real.log (1/u) := by
    have H := Real.log_le_sub_one_of_pos (show 0 < 1 + u by positivity)
    have he : 1 + 1/u = (1+u) * (1/u) := by field_simp [hu.ne']; ring
    rw [he, Real.log_mul (by positivity) (by positivity)]
    linarith
  by_cases hY' : 1 ≤ Y
  · have hB : 1/(u*Y) ≤ 1/u := div_le_div_of_nonneg_left zero_le_one hu
      (by simpa using mul_le_mul_of_nonneg_left hY' hu.le)
    have h := Real.log_le_log (by positivity : 0 < 1+1/(u*Y)) (add_le_add le_rfl hB)
    linarith [le_max_left 0 (Real.log (1/Y))]
  · have hB : 1+1/(u*Y) ≤ (1+1/u)*(1/Y) := by
      apply (le_of_mul_le_mul_right _ (show 0 < u*Y by positivity))
      calc
        _ = u*Y+1 := by field_simp [hu.ne', hY.ne']
        _ ≤ u+1 := by nlinarith only [mul_le_mul_of_nonneg_left (le_of_not_ge hY') hu.le]
        _ = _ := by field_simp [hu.ne', hY.ne']
    have h := Real.log_le_log (by positivity : 0 < 1+1/(u*Y)) hB
    rw [Real.log_mul (by positivity) (by positivity)] at h
    linarith [le_max_right 0 (Real.log (1/Y))]

theorem sq_log_inv_bound {Y : ℝ} (hY : 0 < Y) :
    Y^2 * max 0 (Real.log (1/Y)) ≤ 1 := by
  by_cases H : 0 ≤ Real.log (1/Y)
  · rw [max_eq_right H]
    have h1 : Y ≤ 1 := by
      have h := (Real.log_nonneg_iff (show 0 < 1/Y by positivity)).1 H
      simpa using (le_div_iff₀ hY).1 h
    have h := Real.log_le_sub_one_of_pos (show 0 < 1/Y by positivity)
    calc
      _ ≤ Y^2*(1/Y - 1) := mul_le_mul_of_nonneg_left h (sq_nonneg _)
      _ = Y - Y^2 := by field_simp [hY.ne']
      _ ≤ 1 := by linarith [sq_nonneg Y]
  · rw [max_eq_left (le_of_not_ge H), mul_zero]
    norm_num

private theorem inverse_shift_integral {y : ℝ} (hy : 0 < y) :
    (∫ r in Ioo (0 : ℝ) 1, (r + y)⁻¹) = Real.log (1 + 1/y) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
    intervalIntegral.integral_comp_add_right, integral_inv_of_pos (by simpa) (by positivity)]
  congr 1
  field_simp [hy.ne']
  ring

theorem half_pair_resolvent {r s y : ℝ}
    (hr : 1/2 ≤ r) (hr' : r ≤ 1) (hs : 1/2 ≤ s) (hs' : s ≤ 1) (hy : 0 < y) :
    (∫⁻ t : ℝ × ℝ, ENNReal.ofReal ((t.1+t.2+y)⁻¹)
      ∂(gammaMeasure (1/2) r).prod (gammaMeasure (1/2) s)) ≤
      ENNReal.ofReal (Real.log (1 + 1/y) + 2) := by
  apply (half_pair_sum_lintegral_upper hr hr' hs hs' (fun v => ENNReal.ofReal ((v+y)⁻¹))
    (by fun_prop)).trans
  let F : ℝ → ℝ≥0∞ := fun v => ENNReal.ofReal (Real.exp (-(1/2)*v)) * ENNReal.ofReal ((v+y)⁻¹)
  have hsplit : Ioi (0 : ℝ) = Ioo 0 1 ∪ Ici 1 := by
    ext v
    change (0 < v) ↔ (0 < v ∧ v < 1) ∨ 1 ≤ v
    constructor
    · intro hv
      exact (lt_or_ge v 1).elim (fun h => Or.inl ⟨hv, h⟩) Or.inr
    · rintro (h | h)
      · exact h.1
      · linarith
  have hd : Disjoint (Ioo (0 : ℝ) 1) (Ici 1) :=
    Set.disjoint_left.2 fun _ h₁ h₂ => (not_le_of_gt h₁.2) h₂
  change (∫⁻ v in Ioi (0 : ℝ), F v) ≤ _
  rw [hsplit, lintegral_union measurableSet_Ici hd]
  have hsmall : (∫⁻ v in Ioo (0 : ℝ) 1, F v) ≤ ENNReal.ofReal (Real.log (1+1/y)) := by
    have hI : IntegrableOn (fun v : ℝ => (v+y)⁻¹) (Ioo 0 1) := by
      apply (ContinuousOn.integrableOn_Icc ?_).mono_set Ioo_subset_Icc_self
      apply (continuous_id.add continuous_const).continuousOn.inv₀
      intro v hv
      exact (add_pos_of_nonneg_of_pos hv.1 hy).ne'
    have hnon : ∀ᵐ v : ℝ ∂(volume.restrict (Ioo (0 : ℝ) 1)), 0 ≤ (v+y)⁻¹ :=
      (ae_restrict_mem measurableSet_Ioo).mono fun v hv =>
        inv_nonneg.mpr (add_pos (show (0 : ℝ) < v from hv.1) hy).le
    rw [← inverse_shift_integral hy, ofReal_integral_eq_lintegral_ofReal hI hnon]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo : MeasurableSet (Ioo (0 : ℝ) 1))]
      with v hv
    have hF : ENNReal.ofReal (Real.exp (-(1/2)*v)) ≤ 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (by linarith [hv.1]))
    exact (mul_le_mul_left hF (ENNReal.ofReal ((v+y)⁻¹))).trans_eq (one_mul _)
  have htail : (∫⁻ v in Ici (1 : ℝ), F v) ≤ ENNReal.ofReal 2 := by
    calc
      _ ≤ ∫⁻ v in Ici (1 : ℝ), ENNReal.ofReal (Real.exp (-(1/2)*v)) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ici : MeasurableSet (Ici (1 : ℝ)))]
          with v hv
        have hv' : 1 ≤ v := hv
        have h : ENNReal.ofReal ((v+y)⁻¹) ≤ 1 := by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (inv_le_one_of_one_le₀ (by linarith))
        exact (mul_le_mul_right h (ENNReal.ofReal (Real.exp (-(1/2)*v)))).trans_eq (mul_one _)
      _ ≤ ∫⁻ v in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(1/2)*v)) :=
        lintegral_mono_set (fun v hv => show (0:ℝ) < v from zero_lt_one.trans_le hv)
      _ = _ := by
        have hI : IntegrableOn (fun v : ℝ => Real.exp (-(1/2)*v)) (Ioi 0) := by
          simpa only [Real.rpow_zero, one_mul] using!
            integrable_rpow_exp (a := 0) (r := 1/2) (by norm_num) (by norm_num)
        rw [← ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
        congr 1
        have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1) (r := 1/2)
          (by norm_num) (by norm_num)
        simpa [Real.Gamma_one, neg_mul] using h
  calc
    _ ≤ ENNReal.ofReal (Real.log (1 + 1/y)) + ENNReal.ofReal 2 := add_le_add hsmall htail
    _ = _ := by
      have hy' : 0 ≤ 1/y := by positivity
      exact (ENNReal.ofReal_add (Real.log_nonneg (by linarith)) (by norm_num)).symm

end
end GraybillDeal
