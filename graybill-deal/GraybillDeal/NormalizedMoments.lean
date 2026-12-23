module

public import GraybillDeal.FirstVariation
public import GraybillDeal.GammaSums

@[expose] public section

set_option backward.isDefEq.respectTransparency false


/-! # Product-gamma moment bounds for the normalized experiment -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal BigOperators

namespace GraybillDeal
noncomputable section

def avgGamma (k : ℝ) : Measure ℝ := gammaMeasure (k / 2) (k / 2)

def chiOne : Measure ℝ := gammaMeasure (1 / 2) (1 / 2)

def designMoment (k : ℝ) : ℝ := 1 + 2 / k

def boxProbability (k : ℝ) : ℝ := (avgGamma k (Icc 1 2)).toReal

def boxConstant (p q : ℝ) : ℝ := boxProbability p * boxProbability q * boxProbability 1 / 512

theorem boxProbability_pos {k : ℝ} (hk : 0 < k) : 0 < boxProbability k := by
  letI : IsProbabilityMeasure (avgGamma k) := isProbabilityMeasure_gammaMeasure (by linarith)
    (by linarith)
  exact ENNReal.toReal_pos
    (gamma_box_pos (a := k / 2) (r := k / 2) (by linarith) (by linarith)).ne'
    (measure_ne_top _ _)

theorem boxConstant_pos {p q : ℝ} (hp : 0 < p) (hq : 0 < q) : 0 < boxConstant p q := by
  unfold boxConstant
  exact div_pos (mul_pos (mul_pos (boxProbability_pos hp) (boxProbability_pos hq))
    (boxProbability_pos zero_lt_one)) (by norm_num)

theorem avgGamma_mean {k : ℝ} (hk : 0 < k) : (∫ x, x ∂avgGamma k) = 1 := by
  unfold avgGamma
  rw [gamma_mean (by linarith) (by linarith), div_self (by linarith : k / 2 ≠ 0)]

theorem avgGamma_second {k : ℝ} (hk : 0 < k) :
    (∫ x, x ^ 2 ∂avgGamma k) = designMoment k := by
  unfold avgGamma designMoment
  rw [gamma_second (by linarith) (by linarith)]
  field_simp [hk.ne']

theorem normalizedLaw_isProbabilityMeasure {p q w : ℝ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hw : 0 < w) (hw' : w < 1) :
    IsProbabilityMeasure (normalizedLaw p q w) := by
  letI (i : Fin 3) : IsProbabilityMeasure (gammaMeasure (shape p q i) (rate p q w i)) :=
    isProbabilityMeasure_gammaMeasure (shape_positive hp hq i) (rate_positive hp hq hw hw' i)
  unfold normalizedLaw
  infer_instance

theorem normalized_ae_pos (p q w : ℝ) : ∀ᵐ t ∂normalizedLaw p q w, positive t := by
  unfold normalizedLaw
  letI (i : Fin 3) : SigmaFinite (gammaMeasure (shape p q i) (rate p q w i)) := by
    rw [gamma_measure_density]
    exact SigmaFinite.withDensity_of_ne_top (Eventually.of_forall fun _ => ENNReal.ofReal_ne_top)
  apply eventually_all.2
  intro i
  exact Measure.tendsto_eval_ae_ae.eventually (gamma_ae_pos _ _)

theorem normalized_eval_preserving {p q w : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hw : 0 < w) (hw' : w < 1) (i : Fin 3) :
    MeasurePreserving (Function.eval i) (normalizedLaw p q w)
      (gammaMeasure (shape p q i) (rate p q w i)) := by
  letI (j : Fin 3) : IsProbabilityMeasure (gammaMeasure (shape p q j) (rate p q w j)) :=
    isProbabilityMeasure_gammaMeasure (shape_positive hp hq j) (rate_positive hp hq hw hw' j)
  exact measurePreserving_eval _ i

theorem normalized_z_integrable {p q w : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hw : 0 < w) (hw' : w < 1) :
    Integrable (fun t : Coordinates => t 2) (normalizedLaw p q w) := by
  have hm : MeasurePreserving (Function.eval (2 : Fin 3)) (normalizedLaw p q w) chiOne :=
    normalized_eval_preserving hp hq hw hw' 2
  have hi : Integrable (fun x : ℝ => x) ((normalizedLaw p q w).map (Function.eval 2)) := by
    rw [hm.map_eq]
    exact gamma_integrable_id (a := 1 / 2) (r := 1 / 2) (by norm_num) (by norm_num)
  exact hi.comp_measurable hm.measurable

theorem normalized_z_mean {p q w : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hw : 0 < w) (hw' : w < 1) :
    (∫ t : Coordinates, t 2 ∂normalizedLaw p q w) = 1 := by
  have hmp : MeasurePreserving (Function.eval (2 : Fin 3)) (normalizedLaw p q w) chiOne :=
    normalized_eval_preserving hp hq hw hw' 2
  calc
    _ = ∫ x, x ∂chiOne := by
      rw [← hmp.map_eq]
      exact (integral_map (f := fun x : ℝ => x) hmp.measurable.aemeasurable
        aestronglyMeasurable_id).symm
    _ = 1 := avgGamma_mean (k := 1) zero_lt_one

/-- Read a function of x,y,z by first isolating y and pairing x,z. -/
def yXZ (t : Coordinates) : ℝ × (ℝ × ℝ) := (t 1, t 0, t 2)

theorem yXZ_preserving (μ : Fin 3 → Measure ℝ) [∀ i, SigmaFinite (μ i)] :
    MeasurePreserving yXZ (Measure.pi μ) ((μ 1).prod ((μ 0).prod (μ 2))) := by
  have h₁ := measurePreserving_piFinSuccAbove μ 1
  have h₂ := (MeasurePreserving.id (μ 1)).prod
    (measurePreserving_piFinTwo (μ := fun j : Fin 2 => μ ((1 : Fin 3).succAbove j)))
  have h := h₂.comp h₁
  convert h using 1 <;> rfl

/-- Change the order of integration without imposing conditions on the integrand off support. -/
theorem normalized_yxz_lintegral (p q w : ℝ) (f : Coordinates → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ t, f t ∂normalizedLaw p q w) =
      ∫⁻ y, ∫⁻ t : ℝ × ℝ, f ![t.1, y, t.2] ∂(gammaMeasure (p / 2) (p / (2 * w))).prod chiOne
        ∂gammaMeasure (q / 2) (q / (2 * (1 - w))) := by
  let μ := fun i : Fin 3 => gammaMeasure (shape p q i) (rate p q w i)
  letI (i : Fin 3) : SigmaFinite (μ i) := by unfold μ; infer_instance
  let G : ℝ × (ℝ × ℝ) → ℝ≥0∞ := fun t => f ![t.2.1, t.1, t.2.2]
  have hG : Measurable G := by
    apply hf.comp
    apply measurable_pi_lambda
    intro i
    fin_cases i <;> simp <;> fun_prop
  have h := (yXZ_preserving μ).lintegral_comp hG
  calc
    _ = ∫⁻ t, G (yXZ t) ∂Measure.pi μ := by
      apply lintegral_congr
      intro t
      congr 1
      ext i
      fin_cases i <;> rfl
    _ = ∫⁻ t, G t ∂(μ 1).prod ((μ 0).prod (μ 2)) := h
    _ = _ := lintegral_prod G hG.aemeasurable

def swapXY (t : Coordinates) : Coordinates := ![t 1, t 0, t 2]

theorem normalized_swap_preserving (p q w : ℝ) :
    MeasurePreserving swapXY (normalizedLaw p q w) (normalizedLaw q p (1 - w)) := by
  let e : Fin 3 ≃ Fin 3 := Equiv.swap 0 1
  let μ := fun i : Fin 3 => gammaMeasure (shape p q i) (rate p q w i)
  letI (i : Fin 3) : SigmaFinite (μ i) := by unfold μ; infer_instance
  have hmp := (measurePreserving_piCongrLeft μ e).symm
  have htarget : Measure.pi (fun i => μ (e i)) = normalizedLaw q p (1 - w) := by
    unfold normalizedLaw
    congr 1
    funext i
    fin_cases i
    · rfl
    · change gammaMeasure (p / 2) (p / (2 * w)) =
        gammaMeasure (p / 2) (p / (2 * (1 - (1 - w))))
      rw [show 1 - (1 - w) = w by ring]
    · rfl
  rw [← htarget]
  convert hmp using 1 <;> try rfl
  funext t i
  fin_cases i <;> rfl

theorem normalized_lintegral_swap (p q w : ℝ) (f : Coordinates → ℝ≥0∞)
    (hf : Measurable f) :
    (∫⁻ t, f ![t 1, t 0, t 2] ∂normalizedLaw p q w) =
      ∫⁻ t, f t ∂normalizedLaw q p (1 - w) :=
  (normalized_swap_preserving p q w).lintegral_comp hf

private theorem scale_box {k c : ℝ} (hk : 0 < k) (hc : 0 < c) :
    gammaMeasure (k / 2) (k / (2 * c)) (Icc c (2 * c)) = avgGamma k (Icc 1 2) := by
  have h := gamma_map_mul (a := k / 2) (r := k / 2) (by linarith) (by linarith) hc
  rw [show k / 2 / c = k / (2 * c) by ring] at h
  rw [← h, Measure.map_apply (by fun_prop) measurableSet_Icc]
  congr 1
  ext x
  change (c ≤ c * x ∧ c * x ≤ 2 * c) ↔ 1 ≤ x ∧ x ≤ 2
  constructor <;> rintro ⟨h₁, h₂⟩
  · exact ⟨(le_of_mul_le_mul_left (by simpa using h₁) hc),
      (le_of_mul_le_mul_left (by simpa [mul_comm] using h₂) hc)⟩
  · exact ⟨by simpa using mul_le_mul_of_nonneg_left h₁ hc.le,
      by simpa [mul_comm] using mul_le_mul_of_nonneg_left h₂ hc.le⟩

theorem normalized_box_probability {p q w : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hw : 0 < w) (hw' : w < 1) :
    let B : Fin 3 → Set ℝ := ![Icc w (2 * w), Icc (1 - w) (2 * (1 - w)), Icc 1 2]
    ((normalizedLaw p q w) (univ.pi B)).toReal =
      boxProbability p * boxProbability q * boxProbability 1 := by
  let μ := fun i : Fin 3 => gammaMeasure (shape p q i) (rate p q w i)
  letI (i : Fin 3) : IsProbabilityMeasure (μ i) :=
    isProbabilityMeasure_gammaMeasure (shape_positive hp hq i) (rate_positive hp hq hw hw' i)
  change ((Measure.pi μ) (univ.pi ![Icc w (2*w), Icc (1-w) (2*(1-w)), Icc 1 2])).toReal = _
  rw [Measure.pi_pi, Fin.prod_univ_three, ENNReal.toReal_mul, ENNReal.toReal_mul]
  change (gammaMeasure (p / 2) (p / (2*w)) (Icc w (2*w))).toReal *
    (gammaMeasure (q / 2) (q / (2*(1-w))) (Icc (1-w) (2*(1-w)))).toReal *
    (avgGamma 1 (Icc 1 2)).toReal = _
  rw [scale_box (by linarith : 0 < p) hw, scale_box (by linarith : 0 < q) (sub_pos.mpr hw')]
  rfl

theorem baseRatio_integrable {p q w : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hw : 0 < w) (hw' : w < 1) :
    Integrable baseRatio (normalizedLaw p q w) := by
  by_contra H
  have ht := baseRatio_expectation_pos hp hq hw hw'
  rw [integral_undef H] at ht
  exact (lt_irrefl 0) ht

theorem linear_lower_bound {p q w : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hw : 0 < w) (hw' : w < 1) :
    boxConstant p q * w ^ 2 * (1 - w) ^ 2 ≤ -linear p q w (correctionA p q) := by
  let P := normalizedLaw p q w
  letI : IsProbabilityMeasure P := normalizedLaw_isProbabilityMeasure hp hq hw hw'
  let B : Fin 3 → Set ℝ := ![Icc w (2*w), Icc (1-w) (2*(1-w)), Icc 1 2]
  let box : Set Coordinates := univ.pi B
  have hmB : MeasurableSet box := by
    apply MeasurableSet.univ_pi
    intro i
    fin_cases i <;> exact measurableSet_Icc
  let k := w ^ 2 * (1 - w) ^ 2 / 256
  have hi : Integrable (box.indicator (fun _ => k)) P := (integrable_const k).indicator hmB
  have hbound : ∀ᵐ t ∂P, box.indicator (fun _ => k) t ≤ baseRatio t := by
    filter_upwards [normalized_ae_pos p q w] with t ht
    by_cases H : t ∈ box
    · rw [indicator_of_mem H]
      have hB := mem_univ_pi.1 H
      have hx : t 0 ∈ Icc w (2*w) := hB 0
      have hy : t 1 ∈ Icc (1-w) (2*(1-w)) := hB 1
      have hz : t 2 ∈ Icc 1 2 := hB 2
      have hW : W t ≤ 4 := by rw [W_eq]; linarith [hx.2, hy.2, hz.2]
      have hN : w ^ 2 * (1-w) ^ 2 ≤ t 0 ^ 2 * t 1 ^ 2 * t 2 ^ 2 := by
        have hx₂ := pow_le_pow_left₀ hw.le hx.1 2
        have hy₂ := pow_le_pow_left₀ (sub_nonneg.mpr hw'.le) hy.1 2
        have hz₂ := pow_le_pow_left₀ zero_le_one hz.1 2
        calc
          _ = w ^ 2 * (1-w) ^ 2 * (1 : ℝ) ^ 2 := by ring
          _ ≤ _ := mul_le_mul (mul_le_mul hx₂ hy₂ (sq_nonneg _) (sq_nonneg _))
            hz₂ (by positivity) (by positivity)
      unfold k baseRatio
      calc
        _ ≤ (t 0 ^ 2 * t 1 ^ 2 * t 2 ^ 2) / 256 :=
          div_le_div_of_nonneg_right hN (by norm_num)
        _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (pow_pos (W_pos ht) _)
          (by convert pow_le_pow_left₀ (W_pos ht).le hW 4 using 1; norm_num)
    · rw [indicator_of_notMem H]
      exact (baseRatio_pos ht).le
  have H := integral_mono_ae hi (baseRatio_integrable hp hq hw hw') hbound
  rw [integral_indicator hmB, setIntegral_const, smul_eq_mul, measureReal_def] at H
  have hb : (P box).toReal = boxProbability p * boxProbability q * boxProbability 1 :=
    normalized_box_probability hp hq hw hw'
  rw [hb] at H
  rw [first_variation_identity hp hq hw hw']
  unfold boxConstant k at *
  nlinarith only [H]

end
end GraybillDeal
