module

public import FifoFeedback.ContinuousCausal
public import FifoFeedback.ContinuousDensityBoundary
public import Mathlib.Probability.Distributions.Exponential

@[expose] public section


/-! # Differential entropy and exponential reference measures -/

namespace FifoFeedback

open MeasureTheory InformationTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal

noncomputable def continuousLogDensity (P : Measure ℝ≥0) (t : ℝ≥0) : ℝ :=
  Real.log (P.rnDeriv continuousTimeMeasure t).toReal

noncomputable def continuousEntropy (P : Measure ℝ≥0) : ℝ :=
  -∫ t, continuousLogDensity P t ∂P

def ContinuousFiniteEntropy (P : Measure ℝ≥0) : Prop :=
  P ≪ continuousTimeMeasure ∧ Integrable (continuousLogDensity P) P

theorem measurable_continuousLogDensity (P : Measure ℝ≥0) : Measurable (continuousLogDensity P) :=
  (Measure.measurable_rnDeriv _ _).ennreal_toReal.log

theorem continuousMean_toReal (P : Measure ℝ≥0) :
    (continuousMean P).toReal = ∫ t : ℝ≥0, (t : ℝ) ∂P := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ NNReal.coe_nonneg)
    NNReal.continuous_coe.measurable.aestronglyMeasurable]
  simp only [continuousMean, ENNReal.ofReal_coe_nnreal]

theorem integrable_of_continuousMean_ne_top (P : Measure ℝ≥0) (h : continuousMean P ≠ ⊤) :
    Integrable (fun t : ℝ≥0 => (t : ℝ)) P := by
  simpa only [ENNReal.coe_toReal] using
    (integrable_toReal_of_lintegral_ne_top measurable_coe_nnreal_ennreal.aemeasurable h)

theorem continuousMean_translate (P : Measure ℝ≥0) [IsProbabilityMeasure P] (w : ℝ≥0) :
    continuousMean (continuousServiceTranslate P w) = (w : ℝ≥0∞) + continuousMean P := by
  have ht : Measurable (fun t : ℝ≥0 => w + t) := measurable_const.add measurable_id
  rw [continuousMean, continuousServiceTranslate, lintegral_map measurable_coe_nnreal_ennreal ht]
  simp only [ENNReal.coe_add, lintegral_add_left measurable_const, lintegral_const, measure_univ,
    mul_one, continuousMean]

noncomputable def continuousExponential (r : ℝ) : Measure ℝ≥0 :=
  continuousTimeMeasure.withDensity (fun t => ENNReal.ofReal (r * Real.exp (-(r * t))))

theorem continuousExponential_isProbabilityMeasure (r : ℝ) (hr : 0 < r) :
    IsProbabilityMeasure (continuousExponential r) := by
  refine ⟨?_⟩
  rw [continuousExponential, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  calc
    _ = ∫⁻ t : ℝ≥0, exponentialPDF r t ∂continuousTimeMeasure := by
      apply lintegral_congr
      intro t
      rw [exponentialPDF_of_nonneg t.coe_nonneg]
    _ = ∫⁻ t : ℝ, exponentialPDF r t :=
      lintegral_nonneg_time _ (fun _ ht => exponentialPDF_of_neg ht)
    _ = 1 := lintegral_exponentialPDF_eq_one hr

theorem continuousExponential_density_measurable (r : ℝ) :
    Measurable (fun t : ℝ≥0 => ENNReal.ofReal (r * Real.exp (-(r * t)))) := by fun_prop

theorem continuousTimeMeasure_ac_exponential (r : ℝ) (hr : 0 < r) :
    continuousTimeMeasure ≪ continuousExponential r := by
  refine Measure.AbsolutelyContinuous.mk fun B hB h => ?_
  rw [continuousExponential, withDensity_apply _ hB, lintegral_eq_zero_iff
    (continuousExponential_density_measurable r)] at h
  have he : ∀ᵐ _ ∂continuousTimeMeasure.restrict B, False := by
    filter_upwards [h] with t ht
    exact (ENNReal.ofReal_pos.mpr (mul_pos hr (Real.exp_pos _))).ne' ht
  have hz := ae_iff.mp he
  simpa only [not_false_eq_true, Set.ofPred_true, Measure.restrict_apply MeasurableSet.univ,
    univ_inter] using hz

theorem continuousExponential_ac (r : ℝ) :
    continuousExponential r ≪ continuousTimeMeasure :=
  withDensity_absolutelyContinuous _ _

theorem continuousExponential_logDensity (r : ℝ) (hr : 0 < r) :
    continuousLogDensity (continuousExponential r) =ᵐ[continuousTimeMeasure]
      fun t => Real.log r - r * (t : ℝ) := by
  have he := Measure.rnDeriv_withDensity continuousTimeMeasure
    (continuousExponential_density_measurable r)
  filter_upwards [he] with t ht
  unfold continuousLogDensity continuousExponential
  rw [ht, ENNReal.toReal_ofReal (mul_nonneg hr.le (Real.exp_nonneg _)),
    Real.log_mul hr.ne' (Real.exp_pos _).ne', Real.log_exp]
  ring

theorem continuousTranslate_ac (P : Measure ℝ≥0) (hP : P ≪ continuousTimeMeasure) (w : ℝ≥0) :
    continuousServiceTranslate P w ≪ continuousTimeMeasure := by
  have hw : Measurable (fun t : ℝ≥0 => w + t) := measurable_const.add measurable_id
  have hp := hP.map hw
  rw [continuousTimeMeasure_map_add w] at hp
  exact hp.trans Measure.restrict_le_self.absolutelyContinuous

theorem continuousTranslate_logDensity (P : Measure ℝ≥0) [IsFiniteMeasure P]
    (hP : P ≪ continuousTimeMeasure) (w : ℝ≥0) :
    (fun t => continuousLogDensity (continuousServiceTranslate P w) (w + t))
      =ᵐ[P] continuousLogDensity P := by
  let d := P.rnDeriv continuousTimeMeasure
  let f (t : ℝ) := if 0 ≤ t then d t.toNNReal else 0
  have hd : Measurable d := Measure.measurable_rnDeriv _ _
  have hf : Measurable f :=
    (hd.comp continuous_real_toNNReal.measurable).piecewise
      (measurableSet_le measurable_const measurable_id) measurable_const
  have h0 : ∀ t < 0, f t = 0 := fun t ht => if_neg (not_le_of_gt ht)
  have hF : P = continuousTimeMeasure.withDensity (fun t : ℝ≥0 => f t) := by
    have h (t : ℝ≥0) : f t = d t := by simp [f, t.coe_nonneg]
    simp_rw [h]
    exact (Measure.withDensity_rnDeriv_eq _ _ hP).symm
  let K := continuousServiceTranslate P w
  have hK := continuousServiceTranslate_withDensity P f hf h0 hF w
  have hKa := continuousTranslate_ac P hP w
  have hrn : K.rnDeriv continuousTimeMeasure =ᵐ[continuousTimeMeasure]
      fun t => f ((t : ℝ) - w) := by
    rw [show K = _ from hK]
    exact Measure.rnDeriv_withDensity _ (hf.comp (NNReal.continuous_coe.measurable.sub measurable_const))
  have he : ∀ᵐ y ∂K, K.rnDeriv continuousTimeMeasure y = f ((y : ℝ) - w) := hKa.ae_eq hrn
  have hw : Measurable (fun t : ℝ≥0 => w + t) := measurable_const.add measurable_id
  have hp : ∀ᵐ t ∂P, K.rnDeriv continuousTimeMeasure (w + t) = f (((w + t : ℝ≥0) : ℝ) - w) :=
    ae_of_ae_map hw.aemeasurable he
  filter_upwards [hp] with t ht
  simp [continuousLogDensity, show (continuousServiceTranslate P w).rnDeriv continuousTimeMeasure
    (w + t) = f (((w + t : ℝ≥0) : ℝ) - w) from ht, f, t.coe_nonneg, d]

theorem continuousTranslate_finiteEntropy (P : Measure ℝ≥0) [IsFiniteMeasure P]
    (hP : P ≪ continuousTimeMeasure) (w : ℝ≥0) :
    ContinuousFiniteEntropy (continuousServiceTranslate P w) ↔ ContinuousFiniteEntropy P := by
  have hw : Measurable (fun t : ℝ≥0 => w + t) := measurable_const.add measurable_id
  have hm : AEStronglyMeasurable (continuousLogDensity (continuousServiceTranslate P w))
      (continuousServiceTranslate P w) :=
    (measurable_continuousLogDensity _).aestronglyMeasurable
  have hi : Integrable (continuousLogDensity (continuousServiceTranslate P w))
        (continuousServiceTranslate P w) ↔
      Integrable (fun t => continuousLogDensity (continuousServiceTranslate P w) (w + t)) P :=
    integrable_map_measure hm hw.aemeasurable
  rw [ContinuousFiniteEntropy, ContinuousFiniteEntropy, hi,
    integrable_congr (continuousTranslate_logDensity P hP w)]
  simp [continuousTranslate_ac P hP w, hP]

theorem continuousTranslate_entropy (P : Measure ℝ≥0) [IsFiniteMeasure P]
    (hP : P ≪ continuousTimeMeasure) (w : ℝ≥0) :
    continuousEntropy (continuousServiceTranslate P w) = continuousEntropy P := by
  have hw : Measurable (fun t : ℝ≥0 => w + t) := measurable_const.add measurable_id
  unfold continuousEntropy
  conv_lhs => rw [continuousServiceTranslate, integral_map hw.aemeasurable
    (measurable_continuousLogDensity _).aestronglyMeasurable]
  change -(∫ t, continuousLogDensity (continuousServiceTranslate P w) (w + t) ∂P) = _
  rw [integral_congr_ae (continuousTranslate_logDensity P hP w)]

theorem klDiv_translate_same (P Q : Measure ℝ≥0) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (w : ℝ≥0) :
    klDiv (continuousServiceTranslate P w) (continuousServiceTranslate Q w) = klDiv P Q := by
  have h : Measurable (fun t : ℝ≥0 => w + t) := measurable_const.add measurable_id
  have hg : Measurable (fun t : ℝ≥0 => t - w) := measurable_id.sub measurable_const
  letI : IsFiniteMeasure (continuousServiceTranslate P w) := Measure.isFiniteMeasure_map _ _
  letI : IsFiniteMeasure (continuousServiceTranslate Q w) := Measure.isFiniteMeasure_map _ _
  apply le_antisymm (klDiv_map_le _ _ h)
  have ha := klDiv_map_le (continuousServiceTranslate P w) (continuousServiceTranslate Q w) hg
  have hleft : (fun t : ℝ≥0 => t - w) ∘ (fun t : ℝ≥0 => w + t) = id :=
    funext (fun t => add_tsub_cancel_left w t)
  simpa only [continuousServiceTranslate, Measure.map_map hg h, hleft, Measure.map_id] using ha

theorem llr_eq_sub_continuousLogDensity (P Q : Measure ℝ≥0)
    [IsFiniteMeasure P] [IsFiniteMeasure Q] (hP : P ≪ Q) (hQ : Q ≪ continuousTimeMeasure) :
    llr P Q =ᵐ[P] fun t => continuousLogDensity P t - continuousLogDensity Q t := by
  have hPc := hP.trans hQ
  have hmul := hPc.ae_eq (Measure.rnDeriv_mul_rnDeriv (κ := continuousTimeMeasure) hP)
  have hpos := Measure.rnDeriv_pos hP
  have hposQ := hP.ae_le (Measure.rnDeriv_pos hQ)
  have hfin := hP.ae_le (Measure.rnDeriv_ne_top P Q)
  have hfinQ := hPc.ae_le (Measure.rnDeriv_ne_top Q continuousTimeMeasure)
  filter_upwards [hmul, hpos, hposQ, hfin, hfinQ] with t hm ht htQ hf hfQ
  change P.rnDeriv Q t * Q.rnDeriv continuousTimeMeasure t = P.rnDeriv continuousTimeMeasure t at hm
  unfold llr continuousLogDensity
  rw [← hm, ENNReal.toReal_mul, Real.log_mul (ENNReal.toReal_pos ht.ne' hf).ne'
    (ENNReal.toReal_pos htQ.ne' hfQ).ne', add_sub_cancel_right]

theorem klDiv_exponential_finite (P : Measure ℝ≥0) [IsProbabilityMeasure P]
    (hP : ContinuousFiniteEntropy P) (hmean : continuousMean P ≠ ⊤) (r : ℝ) (hr : 0 < r) :
    klDiv P (continuousExponential r) ≠ ⊤ ∧
      (klDiv P (continuousExponential r)).toReal =
        -(continuousEntropy P) - Real.log r + r * (continuousMean P).toReal := by
  let E := continuousExponential r
  letI : IsProbabilityMeasure E := continuousExponential_isProbabilityMeasure r hr
  have hac : P ≪ E := hP.1.trans (continuousTimeMeasure_ac_exponential r hr)
  have hE : E ≪ continuousTimeMeasure := continuousExponential_ac r
  have hlog : llr P E =ᵐ[P] fun t => continuousLogDensity P t - (Real.log r - r * (t : ℝ)) := by
    filter_upwards [llr_eq_sub_continuousLogDensity P E hac hE,
      hP.1.ae_eq (continuousExponential_logDensity r hr)] with t hl ht
    change llr P E t = continuousLogDensity P t - continuousLogDensity E t at hl
    rw [hl, show continuousLogDensity E t = Real.log r - r * (t : ℝ) from ht]
  have hI := integrable_of_continuousMean_ne_top P hmean
  have hC : Integrable (fun t : ℝ≥0 => Real.log r - r * (t : ℝ)) P :=
    (integrable_const _).sub (hI.const_mul _)
  have hllr : Integrable (llr P E) P := (hP.2.sub hC).congr hlog.symm
  refine ⟨klDiv_ne_top hac hllr, ?_⟩
  rw [toReal_klDiv_of_measure_eq hac (by simp), integral_congr_ae hlog,
    integral_sub hP.2 hC, integral_sub (integrable_const _) (hI.const_mul _), integral_const,
    integral_const_mul, probReal_univ, one_smul, continuousMean_toReal, continuousEntropy]
  ring

theorem continuousFiniteEntropy_of_klDiv_exponential (P : Measure ℝ≥0) [IsProbabilityMeasure P]
    (hmean : continuousMean P ≠ ⊤) (r : ℝ) (hr : 0 < r)
    (h : klDiv P (continuousExponential r) ≠ ⊤) : ContinuousFiniteEntropy P := by
  let E := continuousExponential r
  letI : IsProbabilityMeasure E := continuousExponential_isProbabilityMeasure r hr
  obtain ⟨hac, hI⟩ := klDiv_ne_top_iff.mp (show klDiv P E ≠ ⊤ from h)
  have hE : E ≪ continuousTimeMeasure := continuousExponential_ac r
  have hl : Integrable (fun t : ℝ≥0 => Real.log r - r * (t : ℝ)) P :=
    (integrable_const _).sub ((integrable_of_continuousMean_ne_top P hmean).const_mul _)
  refine ⟨hac.trans hE, (hI.add hl).congr ?_⟩
  filter_upwards [llr_eq_sub_continuousLogDensity P E hac hE,
    (hac.trans hE).ae_eq (continuousExponential_logDensity r hr)] with t ht he
  change llr P E t = continuousLogDensity P t - continuousLogDensity E t at ht
  change continuousLogDensity E t = Real.log r - r * (t : ℝ) at he
  change llr P E t + (Real.log r - r * (t : ℝ)) = continuousLogDensity P t
  rw [ht, he, sub_add_cancel]

theorem continuousEntropy_le_exponential_bound (P : Measure ℝ≥0) [IsProbabilityMeasure P]
    (hP : ContinuousFiniteEntropy P) (hmean : continuousMean P ≠ ⊤) (r : ℝ) (hr : 0 < r) :
    continuousEntropy P ≤ r * (continuousMean P).toReal - Real.log r := by
  have he := (klDiv_exponential_finite P hP hmean r hr).2
  have h : 0 ≤ (klDiv P (continuousExponential r)).toReal := ENNReal.toReal_nonneg
  linarith

end FifoFeedback
