module

public import GraybillDeal.WeightedIBP
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

set_option backward.isDefEq.respectTransparency false


/-! # Product gamma measures and the orthant density -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal

namespace GraybillDeal

noncomputable section

def gammaNormalizer (a r : Coordinates) : ℝ :=
  ∏ i, (r i) ^ (a i) / Real.Gamma (a i)

theorem gammaNormalizer_pos {a r : Coordinates} (ha : positive a) (hr : positive r) :
    0 < gammaNormalizer a r :=
  Finset.prod_pos fun i _ => div_pos (Real.rpow_pos_of_pos (hr i) _) (Real.Gamma_pos_of_pos (ha i))

theorem gammaMeasure_eq_orthant (a r : ℝ) :
    gammaMeasure a r = positiveLine.withDensity
      (fun x => ENNReal.ofReal (r ^ a / Real.Gamma a * x ^ (a - 1) * Real.exp (-r * x))) := by
  let f : ℝ → ℝ≥0∞ := fun x =>
    ENNReal.ofReal (r ^ a / Real.Gamma a * x ^ (a - 1) * Real.exp (-r * x))
  have hGamma : gammaPDF a r =ᵐ[volume] (Ioi (0 : ℝ)).indicator f := by
    filter_upwards [Measure.ae_ne (volume : Measure ℝ) 0] with x hx
    rcases lt_or_gt_of_ne hx with hn | hp
    · rw [gammaPDF_of_neg hn, indicator_of_notMem (show x ∉ Ioi 0 from not_lt_of_ge hn.le) _]
    · rw [gammaPDF_of_nonneg hp.le, indicator_of_mem (show x ∈ Ioi (0 : ℝ) from hp)]
      simp [f, neg_mul]
  unfold gammaMeasure
  rw [withDensity_congr_ae hGamma]
  ext s hs
  rw [withDensity_apply _ hs, withDensity_apply _ hs]
  rw [lintegral_indicator measurableSet_Ioi, positiveLine, Measure.restrict_restrict,
    Measure.restrict_restrict]
  · rw [inter_comm]
  · exact hs
  · exact measurableSet_Ioi

private theorem lintegral_fin_prod {n : ℕ} (μ : Fin n → Measure ℝ)
    [∀ i, SigmaFinite (μ i)] (f : Fin n → ℝ → ℝ≥0∞)
    (hf : ∀ i, Measurable (f i)) :
    (∫⁻ t : Fin n → ℝ, ∏ i, f i (t i) ∂Measure.pi μ) = ∏ i, ∫⁻ x, f i x ∂μ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    have hp := (measurePreserving_piFinSuccAbove μ 0).symm
    rw [hp.lintegral_map_equiv _ e.symm]
    simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Fin.prod_univ_succ, Fin.insertNth_zero, Equiv.coe_fn_mk, Fin.cons_succ,
      Fin.zero_succAbove, cast_eq, Fin.cons_zero]
    let F : (Fin n → ℝ) → ℝ≥0∞ := fun t => ∏ i, f i.succ (t i)
    have hF : Measurable F :=
      Finset.measurable_fun_prod _ fun i _ => (hf i.succ).comp (measurable_pi_apply i)
    calc
      _ = (∫⁻ x, f 0 x ∂μ 0) * ∫⁻ t, F t ∂Measure.pi (fun i => μ i.succ) :=
        lintegral_prod_mul (hf 0).aemeasurable hF.aemeasurable
      _ = _ := by unfold F; rw [ih (fun i => μ i.succ) (fun i => f i.succ) (fun i => hf i.succ)]

theorem normalizedLaw_eq_density {p q w : ℝ} (ha : positive (shape p q))
    (hr : positive (rate p q w)) :
    normalizedLaw p q w = (orthantVolume 3).withDensity
      (fun t => ENNReal.ofReal (gammaNormalizer (shape p q) (rate p q w) *
        gammaKernel (shape p q) (rate p q w) t)) := by
  let a := shape p q
  let r := rate p q w
  let f (i : Fin 3) (x : ℝ) := ENNReal.ofReal
    (r i ^ (a i) / Real.Gamma (a i) * x ^ (a i - 1) * Real.exp (-r i * x))
  have hf : ∀ i, Measurable (f i) := by
    intro i
    unfold f
    fun_prop
  letI (i : Fin 3) : IsProbabilityMeasure (gammaMeasure (a i) (r i)) :=
    isProbabilityMeasure_gammaMeasure (ha i) (hr i)
  unfold normalizedLaw
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  have hR : (orthantVolume 3).restrict (univ.pi s) =
      Measure.pi (fun i => positiveLine.restrict (s i)) := Measure.restrict_pi_pi _ _
  rw [hR]
  have hF : (fun t : Coordinates =>
      ENNReal.ofReal (gammaNormalizer a r * gammaKernel a r t)) =ᵐ[
        Measure.pi (fun i => positiveLine.restrict (s i))] fun t => ∏ i, f i (t i) := by
    have hpos : ∀ᵐ t ∂Measure.pi (fun i => positiveLine.restrict (s i)), positive t := by
      rw [← hR]
      exact ae_restrict_of_ae (ae_positive_orthant 3)
    filter_upwards [hpos] with t ht
    have hconst (i : Fin 3) : 0 ≤ r i ^ (a i) / Real.Gamma (a i) :=
      (div_pos (Real.rpow_pos_of_pos (hr i) _) (Real.Gamma_pos_of_pos (ha i))).le
    unfold f
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => mul_nonneg
      (mul_nonneg (hconst i) (Real.rpow_nonneg (ht i).le _)) (Real.exp_pos _).le)]
    congr 1
    unfold gammaKernel gammaNormalizer
    rw [exponential_eq_prod, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    ring
  rw [lintegral_congr_ae hF, lintegral_fin_prod _ _ hf]
  apply Finset.prod_congr rfl
  intro i _
  rw [gammaMeasure_eq_orthant, withDensity_apply _ (hs i)]

theorem expectation_eq_orthant {p q w : ℝ} (ha : positive (shape p q))
    (hr : positive (rate p q w)) (f : Coordinates → ℝ) :
    (∫ t, f t ∂normalizedLaw p q w) =
      gammaNormalizer (shape p q) (rate p q w) *
        ∫ t, gammaKernel (shape p q) (rate p q w) t * f t ∂orthantVolume 3 := by
  rw [normalizedLaw_eq_density ha hr,
    integral_withDensity_eq_integral_toReal_smul (by unfold gammaKernel; fun_prop)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_positive_orthant 3] with t ht
  have hp : 0 ≤ gammaNormalizer (shape p q) (rate p q w) *
      gammaKernel (shape p q) (rate p q w) t :=
    mul_nonneg (gammaNormalizer_pos ha hr).le (gammaKernel_pos _ _ ht).le
  rw [ENNReal.toReal_ofReal hp, smul_eq_mul, mul_assoc]

end
end GraybillDeal
