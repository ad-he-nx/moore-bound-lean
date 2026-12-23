module

public import FifoFeedback.ContinuousCapacityRigidity
public import FifoFeedback.ContinuousUniform

@[expose] public section


/-! # Unbounded additive information for singular or infinite negative entropy service -/

namespace FifoFeedback

open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped NNReal ENNReal

theorem continuousTranslate_ac_iff (P : Measure ℝ≥0) (w : ℝ≥0) :
    continuousServiceTranslate P w ≪ continuousTimeMeasure ↔ P ≪ continuousTimeMeasure := by
  refine ⟨fun h => ?_, fun h => continuousTranslate_ac P h w⟩
  let K := continuousServiceTranslate P w
  have hw : Measurable (fun t : ℝ≥0 => w + t) := measurable_const.add measurable_id
  have hm : Measurable (fun t : ℝ≥0 => t - w) := measurable_id.sub measurable_const
  have hK : ∀ᵐ t ∂K, t ∈ Ici w := by
    change ∀ᵐ t ∂K, w ≤ t
    rw [show K = P.map (fun t => w + t) from rfl, ae_map_iff hw.aemeasurable measurableSet_Ici]
    exact ae_of_all _ fun t => le_self_add
  have hK' : K ≪ continuousTimeMeasure.restrict (Ici w) := by
    have h' := h.restrict (Ici w)
    rw [Measure.restrict_eq_self_of_ae_mem hK] at h'
    exact h'
  have he : (fun t : ℝ≥0 => t - w) ∘ (fun t : ℝ≥0 => w + t) = id :=
    funext (fun t => add_tsub_cancel_left w t)
  have h' := hK'.map hm
  rw [show K = P.map (fun t => w + t) from rfl, ← continuousTimeMeasure_map_add w,
    Measure.map_map hm hw, Measure.map_map hm hw, he, Measure.map_id, Measure.map_id] at h'
  exact h'

theorem continuousNegLogDensity_pos_integrable (P : Measure ℝ≥0) [IsProbabilityMeasure P]
    (hP : P ≪ continuousTimeMeasure) (hPm : continuousMean P ≠ ⊤) :
    Integrable (fun t => max (-continuousLogDensity P t) 0) P := by
  let E := continuousExponential 1
  letI : IsProbabilityMeasure E := continuousExponential_isProbabilityMeasure 1 zero_lt_one
  have hPE : P ≪ E := hP.trans (continuousTimeMeasure_ac_exponential 1 zero_lt_one)
  have hep := exp_neg_llr hPE
  have hI : Integrable (fun t => (E.rnDeriv P t).toReal) P := by
    simpa only [IntegrableOn, Measure.restrict_univ] using
      (Measure.integrableOn_toReal_rnDeriv (μ := E) (ν := P) (s := univ) (measure_ne_top _ _))
  have hi : Integrable (fun t => Real.exp (-llr P E t)) P := hI.congr hep.symm
  refine (hi.add (integrable_of_continuousMean_ne_top P hPm)).mono'
    (((measurable_continuousLogDensity P).neg.max measurable_const).aestronglyMeasurable) ?_
  filter_upwards [llr_eq_sub_continuousLogDensity P E hPE (continuousExponential_ac 1),
    hP.ae_eq (continuousExponential_logDensity 1 zero_lt_one)] with t h ht
  change llr P E t = continuousLogDensity P t - continuousLogDensity E t at h
  change continuousLogDensity E t = Real.log 1 - 1 * (t : ℝ) at ht
  have ha : -continuousLogDensity P t ≤ Real.exp (-llr P E t) + (t : ℝ) := by
    have he := Real.add_one_le_exp (-llr P E t)
    rw [ht, Real.log_one, one_mul] at h
    linarith only [he, h]
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  exact max_le ha (add_nonneg (Real.exp_nonneg _) t.coe_nonneg)

theorem continuousUniform_one_output_le_volume (F : Measure ℝ≥0) [IsProbabilityMeasure F] :
    continuousAdditiveOutput (continuousUniform 1) F ≤ continuousTimeMeasure := by
  let U := continuousUniform 1
  letI : IsProbabilityMeasure U := continuousUniform_isProbabilityMeasure 1 zero_lt_one
  have hU : U ≤ continuousTimeMeasure := by
    simp only [U, continuousUniform, ENNReal.coe_one, inv_one, one_smul]
    exact Measure.restrict_le_self
  rw [continuousAdditiveOutput_comm U F]
  apply Measure.le_iff.mpr
  intro B hB
  have hm : Measurable (fun z : ℝ≥0 × ℝ≥0 => z.1 + z.2) := measurable_fst.add measurable_snd
  rw [continuousAdditiveOutput, Measure.map_apply hm hB, Measure.prod_apply (hm hB)]
  calc
    _ ≤ ∫⁻ _ : ℝ≥0, continuousTimeMeasure B ∂F := by
      apply lintegral_mono
      intro s
      have hs := Measure.map_mono (f := fun t => s + t) hU (measurable_const.add measurable_id)
      rw [continuousTimeMeasure_map_add s] at hs
      have hl := hs B |>.trans (Measure.restrict_le_self B)
      have hs' : Measurable (fun t : ℝ≥0 => s + t) := measurable_const.add measurable_id
      rwa [Measure.map_apply hs' hB] at hl
    _ = _ := by simp

private theorem continuousFiniteEntropy_of_bounded_reference (P Q : Measure ℝ≥0)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hQ : Q ≤ continuousTimeMeasure) (hPm : continuousMean P ≠ ⊤)
    (h : klDiv P Q ≠ ⊤) : ContinuousFiniteEntropy P := by
  obtain ⟨hPQ, hi⟩ := klDiv_ne_top_iff.mp h
  have hQc := hQ.absolutelyContinuous
  have hc := hPQ.trans hQc
  have hneg := continuousNegLogDensity_pos_integrable P hc hPm
  have hpos : Integrable (fun t => max (continuousLogDensity P t) 0) P := by
    refine (hi.norm).mono' ((measurable_continuousLogDensity P).max measurable_const).aestronglyMeasurable ?_
    filter_upwards [llr_eq_sub_continuousLogDensity P Q hPQ hQc,
      hc.ae_le (Measure.rnDeriv_le_one_of_le hQ)] with t ht hq
    have hlog : continuousLogDensity Q t ≤ 0 := by
      unfold continuousLogDensity
      exact Real.log_nonpos ENNReal.toReal_nonneg (by
        simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top hq)
    change llr P Q t = continuousLogDensity P t - continuousLogDensity Q t at ht
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le ((show continuousLogDensity P t ≤ llr P Q t by linarith).trans
      (by rw [Real.norm_eq_abs]; exact le_abs_self _))
      (norm_nonneg _)
  refine ⟨hc, (hpos.sub hneg).congr (ae_of_all _ fun t => ?_)⟩
  by_cases ht : 0 ≤ continuousLogDensity P t
  · simp [max_eq_left ht, max_eq_right (neg_nonpos.mpr ht)]
  · have ht' : continuousLogDensity P t ≤ 0 := le_of_not_ge ht
    simp [max_eq_right ht', max_eq_left (neg_nonneg.mpr ht')]

theorem continuousUniform_additiveInformation_eq_top (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hFm : continuousMean F ≠ ⊤) (hF : ¬ ContinuousFiniteEntropy F) :
    continuousAdditiveInformation (continuousUniform 1) F = ⊤ := by
  let U := continuousUniform 1
  letI : IsProbabilityMeasure U := continuousUniform_isProbabilityMeasure 1 zero_lt_one
  let Q := continuousAdditiveOutput U F
  have hQ : Q ≤ continuousTimeMeasure := continuousUniform_one_output_le_volume F
  have hK (w : ℝ≥0) : klDiv (continuousServiceTranslate F w) Q = ⊤ := by
    by_contra hn
    have hmean : continuousMean (continuousServiceTranslate F w) ≠ ⊤ := by
      rw [continuousMean_translate]
      exact ENNReal.add_ne_top.mpr ⟨ENNReal.coe_ne_top, hFm⟩
    have h := continuousFiniteEntropy_of_bounded_reference _ Q hQ hmean hn
    exact hF ((continuousTranslate_finiteEntropy F ((continuousTranslate_ac_iff F w).mp h.1) w).mp h)
  rw [continuousAdditiveInformation_eq_integrated_klDiv]
  change (∫⁻ w, klDiv (continuousServiceTranslate F w) Q ∂U) = ⊤
  simp_rw [hK]
  simp

end FifoFeedback
