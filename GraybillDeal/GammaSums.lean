module

public import GraybillDeal.GammaFacts
public import Mathlib.MeasureTheory.Group.Prod

@[expose] public section

set_option backward.isDefEq.respectTransparency false


/-! # Addition of independent gamma variables -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal BigOperators

namespace GraybillDeal
noncomputable section

def pairDensity (a b r s v x : ℝ) : ℝ :=
  gammaDensity a r x * gammaDensity b s (v - x)

theorem pairDensity_pos {a b r s v x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hr : 0 < r) (hs : 0 < s) (hx : x ∈ Ioo 0 v) :
    0 < pairDensity a b r s v x :=
  mul_pos (gammaDensity_pos ha hr hx.1) (gammaDensity_pos hb hs (sub_pos.mpr hx.2))

/-- A shear and Tonelli's theorem give the joint integral of x+y and x. -/
theorem gamma_pair_shear {a b r s : ℝ} (ha : 0 < a) (_hb : 0 < b)
    (hr : 0 < r) (_hs : 0 < s) (f : ℝ → ℝ → ℝ≥0∞)
    (hf : Measurable (fun t : ℝ × ℝ => f t.1 t.2)) :
    (∫⁻ t, f (t.1 + t.2) t.1 ∂(gammaMeasure a r).prod (gammaMeasure b s)) =
      ∫⁻ v in Ioi (0 : ℝ), ∫⁻ x in Ioo 0 v,
        ENNReal.ofReal (pairDensity a b r s v x) * f v x := by
  let μ : Measure ℝ := volume
  let P : Measure (ℝ × ℝ) := μ.prod μ
  let D : Set (ℝ × ℝ) := Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)
  let H : ℝ × ℝ → ℝ≥0∞ := fun t =>
    ENNReal.ofReal (gammaDensity a r t.1) * ENNReal.ofReal (gammaDensity b s t.2) *
      f (t.1 + t.2) t.1
  let G : ℝ × ℝ → ℝ≥0∞ := fun t =>
    if 0 < t.1 ∧ t.1 < t.2 then
      ENNReal.ofReal (pairDensity a b r s t.2 t.1) * f t.2 t.1 else 0
  have hD : MeasurableSet D := measurableSet_Ioi.prod measurableSet_Ioi
  have hG : Measurable G := by
    unfold G pairDensity gammaDensity
    apply Measurable.ite ((measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_fst measurable_snd))
    · have hflip : Measurable (fun t : ℝ × ℝ => f t.2 t.1) :=
        hf.comp (measurable_snd.prodMk measurable_fst)
      have hPDF : Measurable (fun t : ℝ × ℝ =>
          ENNReal.ofReal ((r ^ a / Real.Gamma a * t.1 ^ (a - 1) * Real.exp (-r * t.1)) *
            (s ^ b / Real.Gamma b * (t.2 - t.1) ^ (b - 1) * Real.exp (-s * (t.2 - t.1))))) := by
        fun_prop
      exact hPDF.mul hflip
    · exact measurable_const
  have hprod : positiveLine.prod positiveLine = P.restrict D := by
    exact Measure.prod_restrict _ _
  calc
    _ = ∫⁻ t, H t ∂P.restrict D := by
      rw [gamma_measure_density, gamma_measure_density,
        prod_withDensity (by fun_prop) (by fun_prop), lintegral_withDensity_eq_lintegral_mul]
      · rw [hprod]; rfl
      · exact (measurable_gammaDensity a r |>.ennreal_ofReal.comp measurable_fst).mul
          (measurable_gammaDensity b s |>.ennreal_ofReal.comp measurable_snd)
      · exact hf.comp ((measurable_fst.add measurable_snd).prodMk measurable_fst)
    _ = ∫⁻ t, D.indicator H t ∂P := (lintegral_indicator hD H).symm
    _ = ∫⁻ t : ℝ × ℝ, G (t.1, t.1 + t.2) ∂P := by
      apply lintegral_congr
      intro t
      have he : t ∈ D ↔ 0 < t.1 ∧ t.1 < t.1 + t.2 := by
        change (0 < t.1 ∧ 0 < t.2) ↔ _
        constructor <;> rintro ⟨h₁, h₂⟩ <;> exact ⟨h₁, by linarith⟩
      by_cases ht : t ∈ D
      · rw [indicator_of_mem ht]
        have h := he.1 ht
        simp only [G, if_pos h, pairDensity, add_sub_cancel_left, H,
          ENNReal.ofReal_mul (gammaDensity_pos ha hr h.1).le]
      · rw [indicator_of_notMem ht]
        simp only [G, if_neg (fun h => ht (he.2 h))]
    _ = ∫⁻ t, G t ∂P := (measurePreserving_prod_add μ μ).lintegral_comp hG
    _ = ∫⁻ v in Ioi (0 : ℝ), ∫⁻ x in Ioo 0 v,
        ENNReal.ofReal (pairDensity a b r s v x) * f v x := by
      rw [lintegral_prod_symm' G hG, ← lintegral_indicator measurableSet_Ioi]
      apply lintegral_congr
      intro v
      by_cases hv : v ∈ Ioi (0 : ℝ)
      · rw [indicator_of_mem hv, ← lintegral_indicator measurableSet_Ioo]
        apply lintegral_congr
        intro x
        by_cases hx : x ∈ Ioo 0 v
        · rw [indicator_of_mem hx]; exact if_pos hx
        · rw [indicator_of_notMem hx]; exact if_neg hx
      · rw [indicator_of_notMem hv]
        have hz : ∀ x : ℝ, G (x, v) = 0 := by
          intro x
          exact if_neg (fun h : 0 < x ∧ x < v => hv (h.1.trans h.2))
        simp [hz]

theorem beta_kernel_integrable {a b v : ℝ} (ha : 0 < a) (hb : 0 < b) (hv : 0 < v) :
    IntegrableOn (fun x : ℝ => x ^ (a - 1) * (v - x) ^ (b - 1)) (Ioo 0 v) := by
  have h₀ := Complex.betaIntegral_convergent
    (show 0 < ((a : ℝ) : ℂ).re by simpa) (show 0 < ((b : ℝ) : ℂ).re by simpa)
  have h₁ : IntegrableOn (fun x : ℝ => (x : ℂ) ^ ((a : ℂ) - 1) *
      (1 - (x : ℂ)) ^ ((b : ℂ) - 1)) (Ioo 0 1) := by
    exact h₀.1.mono_set Ioo_subset_Ioc_self
  have h₂ : IntegrableOn (fun x : ℝ => x ^ (a - 1) * (1 - x) ^ (b - 1)) (Ioo 0 1) := by
    refine h₁.re.congr ?_
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo : MeasurableSet (Ioo (0 : ℝ) 1))]
      with x hx
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_sub, ← Complex.ofReal_sub,
      ← Complex.ofReal_cpow hx.1.le, ← Complex.ofReal_cpow (sub_nonneg.mpr hx.2.le),
      ← Complex.ofReal_mul]
    rfl
  let F : ℝ → ℝ := fun x => x ^ (a - 1) * (v - x) ^ (b - 1)
  have h_image : (fun x : ℝ => v * x) '' Ioo 0 1 = Ioo 0 v := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨mul_pos hv hy.1, by simpa using mul_lt_mul_of_pos_left hy.2 hv⟩
    · intro hx
      exact ⟨x / v, ⟨div_pos hx.1 hv, (div_lt_one hv).2 hx.2⟩, mul_div_cancel₀ _ hv.ne'⟩
  rw [← h_image]
  apply (integrableOn_image_iff_integrableOn_abs_deriv_smul
    (f' := fun _ => v) measurableSet_Ioo
    (fun x _ => (by simpa using ((hasDerivAt_id x).const_mul v).hasDerivWithinAt))
    (fun _ _ _ _ h => mul_left_cancel₀ hv.ne' h) F).2
  refine (h₂.const_mul (v * v ^ (a - 1) * v ^ (b - 1))).congr ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo : MeasurableSet (Ioo (0 : ℝ) 1))]
    with x hx
  change _ = |v| • ((v * x) ^ (a - 1) * (v - v * x) ^ (b - 1))
  rw [abs_of_pos hv, smul_eq_mul, show v - v * x = v * (1 - x) by ring,
    Real.mul_rpow hv.le hx.1.le, Real.mul_rpow hv.le (sub_nonneg.mpr hx.2.le)]
  ring

theorem beta_kernel_integral {a b v : ℝ} (ha : 0 < a) (hb : 0 < b) (hv : 0 < v) :
    (∫ x in Ioo 0 v, x ^ (a - 1) * (v - x) ^ (b - 1)) =
      v ^ (a + b - 1) * (Real.Gamma a * Real.Gamma b / Real.Gamma (a + b)) := by
  have hβ := Complex.Gamma_mul_Gamma_eq_betaIntegral
    (show 0 < ((a : ℝ) : ℂ).re by simpa) (show 0 < ((b : ℝ) : ℂ).re by simpa)
  have hβ' : Complex.betaIntegral (a : ℂ) (b : ℂ) =
      ((Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) : ℝ) : ℂ) := by
    rw [Complex.ofReal_div, Complex.ofReal_mul, ← Complex.Gamma_ofReal,
      ← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal, Complex.ofReal_add, hβ]
    have hn : Complex.Gamma ((a : ℂ) + (b : ℂ)) ≠ 0 := by
      rw [← Complex.ofReal_add, Complex.Gamma_ofReal]
      exact Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (add_pos ha hb)).ne'
    field_simp [hn]
  have h := Complex.betaIntegral_scaled (a : ℂ) (b : ℂ) hv
  rw [intervalIntegral.integral_of_le hv.le, integral_Ioc_eq_integral_Ioo, hβ'] at h
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, Complex.ofReal_cpow hv.le, Complex.ofReal_sub, Complex.ofReal_add,
    Complex.ofReal_one, ← h]
  have hl : ((∫ x in Ioo 0 v, x ^ (a - 1) * (v - x) ^ (b - 1) : ℝ) : ℂ) =
      ∫ x in Ioo 0 v, ((x ^ (a - 1) * (v - x) ^ (b - 1) : ℝ) : ℂ) :=
    (integral_ofReal (𝕜 := ℂ)).symm
  rw [hl]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x hx
  dsimp only
  rw [Complex.ofReal_mul, Complex.ofReal_cpow hx.1.le,
    Complex.ofReal_cpow (sub_nonneg.mpr hx.2.le)]
  norm_cast

private theorem pairDensity_common (a b r v x : ℝ) :
    pairDensity a b r r v x =
      (r ^ a / Real.Gamma a * (r ^ b / Real.Gamma b) * Real.exp (-r * v)) *
        (x ^ (a - 1) * (v - x) ^ (b - 1)) := by
  unfold pairDensity gammaDensity
  rw [show -r * v = -r * x + -r * (v - x) by ring, Real.exp_add]
  ring

theorem pairDensity_common_integral {a b r v : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) (hv : 0 < v) :
    (∫⁻ x in Ioo 0 v, ENNReal.ofReal (pairDensity a b r r v x)) =
      ENNReal.ofReal (gammaDensity (a + b) r v) := by
  have hi : IntegrableOn (pairDensity a b r r v) (Ioo 0 v) := by
    refine ((beta_kernel_integrable ha hb hv).const_mul
      (r ^ a / Real.Gamma a * (r ^ b / Real.Gamma b) * Real.exp (-r * v))).congr ?_
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo : MeasurableSet (Ioo 0 v))]
      with x hx
    exact (pairDensity_common a b r v x).symm
  rw [← ofReal_integral_eq_lintegral_ofReal hi]
  · congr 1
    calc
      _ = ∫ x in Ioo 0 v,
          (r ^ a / Real.Gamma a * (r ^ b / Real.Gamma b) * Real.exp (-r * v)) *
            (x ^ (a - 1) * (v - x) ^ (b - 1)) :=
        setIntegral_congr_fun measurableSet_Ioo fun x _ => pairDensity_common a b r v x
      _ = _ := by
        rw [integral_const_mul, beta_kernel_integral ha hb hv, gammaDensity,
          Real.rpow_add hr]
        field_simp [(Real.Gamma_pos_of_pos ha).ne', (Real.Gamma_pos_of_pos hb).ne',
          (Real.Gamma_pos_of_pos (add_pos ha hb)).ne']
  · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo : MeasurableSet (Ioo 0 v))]
      with x hx
    exact (pairDensity_pos ha hb hr hr hx).le

theorem gamma_sum {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r) :
    ((gammaMeasure a r).prod (gammaMeasure b r)).map (fun t : ℝ × ℝ => t.1 + t.2) =
      gammaMeasure (a + b) r := by
  ext s hs
  have hInd : Measurable (s.indicator (1 : ℝ → ℝ≥0∞)) := measurable_const.indicator hs
  calc
    _ = ∫⁻ v, s.indicator (1 : ℝ → ℝ≥0∞) v
        ∂((gammaMeasure a r).prod (gammaMeasure b r)).map (fun t : ℝ × ℝ => t.1 + t.2) :=
      (lintegral_indicator_one hs).symm
    _ = _ := by
      rw [lintegral_map hInd (by fun_prop), gamma_measure_density (a + b) r, ← lintegral_indicator_one hs,
        lintegral_withDensity_eq_lintegral_mul positiveLine (by fun_prop) hInd]
      rw [gamma_pair_shear ha hb hr hr (fun v _ => s.indicator 1 v)
        ((measurable_const.indicator hs).comp measurable_fst)]
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))]
        with v hv
      rw [lintegral_mul_const _ (by unfold pairDensity; fun_prop), pairDensity_common_integral ha hb hr hv]
      rfl

end
end GraybillDeal
