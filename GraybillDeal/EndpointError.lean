module

public import GraybillDeal.EndpointCorrection

@[expose] public section

set_option backward.isDefEq.respectTransparency false


/-! # The error contribution from the opposite support at a critical endpoint -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal BigOperators Topology

namespace GraybillDeal
noncomputable section

private theorem beta_half_moment {A : ℝ} (hA : 0 < A) :
    IntegrableOn (fun x : ℝ => x ^ (1/2 : ℝ) * (A-x) ^ (-1/2 : ℝ)) (Ioo 0 A) ∧
    (∫ x in Ioo 0 A, x ^ (1/2 : ℝ) * (A-x) ^ (-1/2 : ℝ)) = A * (Real.pi / 2) := by
  have h := beta_kernel_integrable (a := 3/2) (b := 1/2) (by norm_num) (by norm_num) hA
  have he := beta_kernel_integral (a := 3/2) (b := 1/2) (by norm_num) (by norm_num) hA
  have hΓ : Real.Gamma (3/2) = (1/2)*Real.sqrt Real.pi := by
    rw [show (3/2 : ℝ) = 1/2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
  have hΓ2 : Real.Gamma 2 = 1 := by
    rw [show (2:ℝ) = 1+1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
  norm_num at h he
  refine ⟨?_, ?_⟩
  · simpa [div_eq_mul_inv] using h
  · calc
      _ = A * (Real.Gamma (3/2) * Real.Gamma (1/2) / Real.Gamma 2) := by
        simpa [div_eq_mul_inv] using he
      _ = _ := by
        rw [hΓ, hΓ2, Real.Gamma_one_half_eq, div_one, mul_assoc, ← pow_two,
          Real.sq_sqrt Real.pi_pos.le]
        ring

theorem chiOne_z_over_sq_lintegral {A : ℝ} (hA : 0 < A) :
    (∫⁻ z, ENNReal.ofReal (z / (A+z)^2) ∂chiOne) ≤ ENNReal.ofReal ((Real.sqrt A)⁻¹) := by
  let f : ℝ → ℝ := fun z => z ^ (1/2 : ℝ) / (A+z)^2
  let K : ℝ := Real.sqrt (1/2) / Real.sqrt Real.pi
  have hK : 0 < K := by unfold K; positivity
  have hS := Real.sqrt_pos.2 hA
  let F : ℝ → ℝ := fun x => A*x/(A-x)
  let D : ℝ → ℝ := fun x => A^2/(A-x)^2
  have hImage : F '' Ioo 0 A = Ioi (0 : ℝ) := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (show 0 < F x from div_pos (mul_pos hA hx.1) (sub_pos.mpr hx.2))
    · intro hz
      have hz' : 0 < z := hz
      let x := A*z/(A+z)
      have hden := add_pos hA hz'
      have hx : x ∈ Ioo 0 A := ⟨div_pos (mul_pos hA hz') hden,
        (div_lt_iff₀ hden).2 (by nlinarith [sq_pos_of_pos hA])⟩
      refine ⟨x, hx, ?_⟩
      have hx' := sub_pos.mpr hx.2
      have hd : A - x = A^2/(A+z) := by
        dsimp [x]
        field_simp [hden.ne']
        ring
      unfold F
      rw [hd]
      dsimp [x]
      field_simp [hden.ne', hA.ne']
  have hInj : InjOn F (Ioo 0 A) := by
    intro x hx y hy he
    have hx' := sub_pos.mpr hx.2
    have hy' := sub_pos.mpr hy.2
    have H := (div_eq_div_iff hx'.ne' hy'.ne').1 he
    have HH : A^2*x = A^2*y := by nlinarith only [H]
    exact mul_left_cancel₀ (pow_ne_zero _ hA.ne') HH
  have hDeriv (x : ℝ) (hx : x ∈ Ioo 0 A) : HasDerivWithinAt F (D x) (Ioo 0 A) x := by
    have hx' := sub_pos.mpr hx.2
    have hd := ((hasDerivAt_id x).const_mul A).div ((hasDerivAt_id x).const_sub A) hx'.ne'
    apply HasDerivAt.hasDerivWithinAt
    convert hd using 1 <;> try rfl
    unfold D
    simp only [id_eq, mul_one]
    ring
  have hCV := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hDeriv hInj
    (fun z => ENNReal.ofReal (f z))
  rw [hImage] at hCV
  have hPoint (x : ℝ) (hx : x ∈ Ioo 0 A) :
      |D x| * f (F x) =
        ((Real.sqrt A)⁻¹ / A) * (x ^ (1/2 : ℝ) * (A-x) ^ (-1/2 : ℝ)) := by
    have hx' := sub_pos.mpr hx.2
    have hx0 := hx.1
    have hF : 0 < F x := div_pos (mul_pos hA hx0) hx'
    have he : A+F x = A^2/(A-x) := by
      unfold F
      field_simp [hx'.ne']
      ring
    unfold f
    rw [he]
    unfold D F
    rw [abs_of_nonneg (by positivity), Real.div_rpow (by positivity) hx'.le,
      Real.mul_rpow hA.le hx0.le,
      show (-1/2:ℝ) = -(1/2) by norm_num, Real.rpow_neg hx'.le,
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    have hD := Real.sqrt_pos.2 hx'
    field_simp [hA.ne', hx'.ne', hS.ne', hD.ne']
    nlinarith only [Real.sq_sqrt hA.le]
  have hInt : (∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal (f z)) =
      ENNReal.ofReal ((Real.sqrt A)⁻¹ * (Real.pi / 2)) := by
    rw [hCV]
    have hEq : (∫⁻ x in Ioo (0 : ℝ) A, ENNReal.ofReal |D x| * ENNReal.ofReal (f (F x))) =
        ∫⁻ x in Ioo (0 : ℝ) A,
          ENNReal.ofReal (((Real.sqrt A)⁻¹ / A) * (x ^ (1/2 : ℝ) * (A-x) ^ (-1/2 : ℝ))) := by
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro x hx
      dsimp only
      rw [← ENNReal.ofReal_mul (abs_nonneg _), hPoint x hx]
    rw [hEq]
    obtain ⟨hi, he⟩ := beta_half_moment hA
    have hnon : ∀ᵐ x : ℝ ∂volume.restrict (Ioo (0:ℝ) A),
        0 ≤ ((Real.sqrt A)⁻¹ / A) * (x ^ (1/2 : ℝ) * (A-x) ^ (-1/2 : ℝ)) := by
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo : MeasurableSet (Ioo (0:ℝ) A))]
        with x hx
      have hx0 := hx.1
      have hx1 := sub_pos.mpr hx.2
      positivity
    rw [← ofReal_integral_eq_lintegral_ofReal (hi.const_mul _) hnon, integral_const_mul, he]
    congr 1
    field_simp [hS.ne']
  unfold chiOne
  rw [gamma_measure_density, lintegral_withDensity_eq_lintegral_mul positiveLine (by fun_prop)
    (by fun_prop)]
  calc
    _ ≤ ∫⁻ z in Ioi (0 : ℝ), ENNReal.ofReal (K * f z) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ)))]
        with z hz
      have hz' : 0 < z := hz
      change ENNReal.ofReal (gammaDensity (1/2) (1/2) z) *
        ENNReal.ofReal (z/(A+z)^2) ≤ _
      rw [← ENNReal.ofReal_mul (gammaDensity_pos (by norm_num) (by norm_num) hz').le]
      apply ENNReal.ofReal_le_ofReal
      rw [half_density hz']
      unfold f
      rw [← Real.sqrt_eq_rpow]
      have hs := Real.sqrt_pos.2 hz'
      have hExp := Real.exp_le_one_iff.mpr (show -(1/2:ℝ)*z ≤ 0 by linarith)
      have hEq : K * (Real.sqrt z)⁻¹ * Real.exp (-(1/2)*z) * (z/(A+z)^2) =
          Real.exp (-(1/2)*z) * (K * (Real.sqrt z/(A+z)^2)) := by
        field_simp [hs.ne']
        nlinarith only [Real.sq_sqrt hz'.le]
      change K * (Real.sqrt z)⁻¹ * Real.exp (-(1/2)*z) * (z/(A+z)^2) ≤ _
      rw [hEq]
      exact (mul_le_mul_of_nonneg_right hExp (by positivity)).trans_eq (one_mul _)
    _ ≤ _ := by
      have hPi := Real.pi_pos
      simp_rw [ENNReal.ofReal_mul hK.le]
      rw [lintegral_const_mul _ (by unfold f; fun_prop), hInt, ← ENNReal.ofReal_mul hK.le]
      apply ENNReal.ofReal_le_ofReal
      have hconst : K * (Real.pi/2) ≤ 1 := by
        have hπ4 := Real.pi_lt_four
        have hsq : (Real.sqrt (1/2) * Real.sqrt Real.pi)^2 ≤ 4 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hPi.le]
          linarith
        have hsq' : Real.sqrt (1/2) * Real.sqrt Real.pi ≤ 2 := by
          nlinarith [sq_nonneg (Real.sqrt (1/2) * Real.sqrt Real.pi - 2)]
        have hp := Real.sqrt_pos.2 hPi
        have he : K * (Real.pi/2) = Real.sqrt (1/2) * Real.sqrt Real.pi / 2 := by
          unfold K
          field_simp [hp.ne']
          rw [Real.sq_sqrt hPi.le]
        rw [he]
        linarith
      have he : K * ((Real.sqrt A)⁻¹ * (Real.pi/2)) =
          (K*(Real.pi/2)) * (Real.sqrt A)⁻¹ := by ring
      rw [he]
      simpa using mul_le_mul_of_nonneg_right hconst (inv_nonneg.mpr hS.le)

theorem half_left_support_lintegral {r y : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (hy : 0 < y) :
    (∫⁻ t : ℝ × ℝ,
      (if 3*t.1 ≤ y then ENNReal.ofReal (t.2 * a0 ![t.1,y,t.2]) else 0)
      ∂(gammaMeasure (1/2) r).prod chiOne) ≤ ENNReal.ofReal (y^2) := by
  haveI : SigmaFinite chiOne := by unfold chiOne; infer_instance
  have hm : Measurable (fun t : ℝ × ℝ =>
      if 3*t.1 ≤ y then ENNReal.ofReal (t.2 * a0 ![t.1,y,t.2]) else 0) := by
    apply Measurable.ite (measurableSet_le (measurable_const.mul measurable_fst) measurable_const)
    · have hC : Measurable (fun t : ℝ × ℝ => (![t.1,y,t.2] : Coordinates)) := by
        apply measurable_pi_lambda
        intro i
        fin_cases i <;> simp <;> fun_prop
      exact (measurable_snd.mul (measurable_a0.comp hC)).ennreal_ofReal
    · exact measurable_const
  rw [lintegral_prod _ hm.aemeasurable]
  calc
    _ ≤ ∫⁻ x, (if 3*x ≤ y then ENNReal.ofReal (x*Real.sqrt y) else 0)
        ∂gammaMeasure (1/2) r := by
      apply lintegral_mono_ae
      filter_upwards [gamma_ae_pos (1/2) r] with x hx
      have hx0 : 0 < x := hx
      by_cases hxy : 3*x ≤ y
      · simp only [if_pos hxy]
        have hW (z : ℝ) : W (![x,y,z] : Coordinates) = x+y+z := by rw [W_eq]; rfl
        simp_rw [a0, hW]
        change (∫⁻ z, ENNReal.ofReal (z * (x*y/(x+y+z)^2)) ∂chiOne) ≤ _
        have hE : ∀ z : ℝ, z * (x*y/(x+y+z)^2) = x*y * (z/(x+y+z)^2) := by
          intro z
          ring
        simp_rw [hE, ENNReal.ofReal_mul (mul_nonneg hx0.le hy.le)]
        rw [lintegral_const_mul _ (by fun_prop)]
        calc
          _ ≤ ENNReal.ofReal (x*y) * ENNReal.ofReal (Real.sqrt (x+y))⁻¹ :=
            mul_le_mul_right (chiOne_z_over_sq_lintegral (add_pos hx0 hy)) _
          _ ≤ _ := by
            rw [← ENNReal.ofReal_mul (mul_nonneg hx0.le hy.le)]
            apply ENNReal.ofReal_le_ofReal
            have hs := Real.sqrt_pos.2 hy
            have H := inv_anti₀ hs (Real.sqrt_le_sqrt (by linarith : y ≤ x+y))
            calc
              _ ≤ x*y*(Real.sqrt y)⁻¹ := mul_le_mul_of_nonneg_left H (mul_nonneg hx0.le hy.le)
              _ = _ := by
                field_simp [hs.ne']
                rw [Real.sq_sqrt hy.le]
      · simp [hxy]
    _ ≤ ENNReal.ofReal (y^2) := by
      have hMeas : Measurable (fun x : ℝ =>
          if 3*x ≤ y then ENNReal.ofReal (x*Real.sqrt y) else 0) := by
        exact Measurable.ite (measurableSet_le (measurable_const.mul measurable_id) measurable_const)
          (by fun_prop : Measurable fun x : ℝ => ENNReal.ofReal (x*Real.sqrt y)) measurable_const
      rw [gamma_measure_density, lintegral_withDensity_eq_lintegral_mul positiveLine (by fun_prop) hMeas]
      let b := y/3
      have hb : 0 < b := by unfold b; positivity
      let f : ℝ → ℝ := fun x => Real.sqrt y * x ^ (1/2 : ℝ)
      have hstrip : ∫⁻ x, (Ioc 0 b).indicator (fun x => ENNReal.ofReal (f x)) x ∂positiveLine =
          ∫⁻ x in Ioc 0 b, ENNReal.ofReal (f x) := by
        rw [lintegral_indicator measurableSet_Ioc]
        unfold positiveLine
        rw [Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.2]
        exact fun _ h => h.1
      calc
        _ ≤ ∫⁻ x, (Ioc 0 b).indicator (fun x => ENNReal.ofReal (f x)) x ∂positiveLine := by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ)))]
            with x hx
          have hx0 : 0 < x := hx
          change ENNReal.ofReal (gammaDensity (1/2) r x) *
            (if 3*x ≤ y then ENNReal.ofReal (x*Real.sqrt y) else 0) ≤ _
          by_cases h : 3*x ≤ y
          · have hx' : x ∈ Ioc 0 b := ⟨hx0, by unfold b; linarith⟩
            rw [if_pos h, indicator_of_mem hx',
              ← ENNReal.ofReal_mul (gammaDensity_pos (by norm_num) hr hx0).le]
            apply ENNReal.ofReal_le_ofReal
            calc
              _ ≤ (Real.sqrt x)⁻¹ * (x*Real.sqrt y) :=
                mul_le_mul_of_nonneg_right (half_density_upper hr hr' hx0) (by positivity)
              _ = f x := by
                unfold f
                rw [← Real.sqrt_eq_rpow]
                have hS := Real.sqrt_pos.2 hx0
                field_simp [hS.ne']
                have hsq := Real.sq_sqrt hx0.le
                rw [hsq]
          · simp [h]
        _ ≤ _ := by
          rw [hstrip, setLIntegral_congr Ioo_ae_eq_Ioc.symm]
          have hi := ((intervalIntegral.integrableOn_Ioo_rpow_iff hb).2 (show (-1 : ℝ) < 1/2 by norm_num)).const_mul
            (Real.sqrt y)
          have hpos : ∀ᵐ x : ℝ ∂volume.restrict (Ioo (0:ℝ) b), 0 ≤ f x := by
            filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo : MeasurableSet (Ioo (0:ℝ) b))]
              with x hx
            have hx0 := hx.1
            unfold f
            positivity
          rw [← ofReal_integral_eq_lintegral_ofReal hi hpos]
          apply ENNReal.ofReal_le_ofReal
          rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hb.le,
            integral_rpow (Or.inl (by norm_num : (-1:ℝ) < 1/2))]
          have hbY : b ≤ y := by unfold b; linarith
          have hB := Real.rpow_le_rpow hb.le hbY (by norm_num : (0:ℝ) ≤ 1/2+1)
          rw [Real.zero_rpow (by norm_num), sub_zero]
          have hyP : y ^ ((1/2:ℝ)+1) = Real.sqrt y * y := by
            rw [Real.rpow_add hy, Real.rpow_one, ← Real.sqrt_eq_rpow]
          rw [hyP] at hB
          have H := mul_le_mul_of_nonneg_left hB (Real.sqrt_nonneg y)
          have hYsq : Real.sqrt y * (Real.sqrt y * y) = y^2 := by
            rw [← mul_assoc, ← pow_two, Real.sq_sqrt hy.le, pow_two]
          rw [hYsq] at H
          calc
            _ = (Real.sqrt y * b ^ ((1/2:ℝ)+1)) / (3/2) := by
              ring
            _ ≤ y^2 / (3/2) := div_le_div_of_nonneg_right H (by norm_num)
            _ ≤ _ := by nlinarith only [sq_nonneg y]

end
end GraybillDeal
