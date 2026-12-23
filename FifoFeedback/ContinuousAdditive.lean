module

public import FifoFeedback.MapProbability

public import FifoFeedback.ContinuousEntropy
public import Mathlib.Probability.Kernel.Composition.MeasureComp

@[expose] public section


/-! # The additive idle-plus-service channel -/

namespace FifoFeedback

open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped NNReal ENNReal ProbabilityTheory

noncomputable def continuousAdditiveOutput (W F : Measure ℝ≥0) : Measure ℝ≥0 :=
  (W.prod F).map (fun z => z.1 + z.2)

instance (W F : Measure ℝ≥0) [IsProbabilityMeasure W] [IsProbabilityMeasure F] :
    IsProbabilityMeasure (continuousAdditiveOutput W F) :=
  FifoFeedback.probability_map (measurable_fst.add measurable_snd).aemeasurable

theorem continuousAdditiveOutput_comm (W F : Measure ℝ≥0) [IsFiniteMeasure W] [IsFiniteMeasure F] :
    continuousAdditiveOutput W F = continuousAdditiveOutput F W := by
  have hm : Measurable (fun z : ℝ≥0 × ℝ≥0 => z.1 + z.2) := measurable_fst.add measurable_snd
  unfold continuousAdditiveOutput
  conv_rhs => rw [← Measure.prod_swap (μ := W) (ν := F),
    Measure.map_map hm measurable_swap]
  exact congrArg (fun f => (W.prod F).map f) (funext fun z => add_comm z.1 z.2)

noncomputable def continuousAdditiveJoint (W F : Measure ℝ≥0)
    [IsProbabilityMeasure F] : Measure (ℝ≥0 × ℝ≥0) :=
  W ⊗ₘ continuousTranslateKernel F measurable_id

instance (W F : Measure ℝ≥0) [IsProbabilityMeasure W] [IsProbabilityMeasure F] :
    IsProbabilityMeasure (continuousAdditiveJoint W F) :=
  inferInstanceAs (IsProbabilityMeasure (W ⊗ₘ continuousTranslateKernel F measurable_id))

@[simp]
theorem continuousAdditiveJoint_fst (W F : Measure ℝ≥0) [IsProbabilityMeasure W]
    [IsProbabilityMeasure F] : (continuousAdditiveJoint W F).fst = W := by
  simp [continuousAdditiveJoint]

@[simp]
theorem continuousAdditiveJoint_snd (W F : Measure ℝ≥0) [IsProbabilityMeasure W]
    [IsProbabilityMeasure F] : (continuousAdditiveJoint W F).snd = continuousAdditiveOutput W F := by
  have hm : Measurable (fun z : ℝ≥0 × ℝ≥0 => (z.1, z.1 + z.2)) :=
    measurable_fst.prodMk (measurable_fst.add measurable_snd)
  rw [continuousAdditiveJoint, continuousTranslate_compProd, Measure.snd]
  change ((W.prod F).map (fun z => (z.1, z.1 + z.2))).map Prod.snd = _
  rw [Measure.map_map measurable_snd hm]
  rfl

noncomputable def continuousAdditiveInformation (W F : Measure ℝ≥0)
    [IsProbabilityMeasure F] : ℝ≥0∞ :=
  klDiv (continuousAdditiveJoint W F) (W.prod (continuousAdditiveOutput W F))

theorem continuousMean_additiveOutput (W F : Measure ℝ≥0)
    [IsProbabilityMeasure W] [IsProbabilityMeasure F] :
    continuousMean (continuousAdditiveOutput W F) = continuousMean W + continuousMean F := by
  have hm : Measurable (fun z : ℝ≥0 × ℝ≥0 => z.1 + z.2) := measurable_fst.add measurable_snd
  rw [continuousMean, continuousAdditiveOutput, lintegral_map measurable_coe_nnreal_ennreal hm]
  change (∫⁻ z : ℝ≥0 × ℝ≥0, ((z.1 + z.2 : ℝ≥0) : ℝ≥0∞) ∂W.prod F) = _
  simp only [ENNReal.coe_add]
  have hfst : Measurable (fun z : ℝ≥0 × ℝ≥0 => (z.1 : ℝ≥0∞)) :=
    measurable_coe_nnreal_ennreal.comp measurable_fst
  rw [lintegral_add_left hfst,
    lintegral_prod (fun z : ℝ≥0 × ℝ≥0 => (z.1 : ℝ≥0∞))
      hfst.aemeasurable,
    lintegral_prod (fun z : ℝ≥0 × ℝ≥0 => (z.2 : ℝ≥0∞))
      (measurable_coe_nnreal_ennreal.comp measurable_snd).aemeasurable]
  simp [continuousMean]

theorem continuousAdditiveJoint_klDiv_product (W F Q : Measure ℝ≥0)
    [IsProbabilityMeasure W] [IsProbabilityMeasure F] [IsProbabilityMeasure Q] :
    klDiv (continuousAdditiveJoint W F) (W.prod Q) =
      ∫⁻ w, klDiv (continuousServiceTranslate F w) Q ∂W := by
  rw [continuousAdditiveJoint, ← Measure.compProd_const,
    klDiv_compProd_same_measure]
  rfl

theorem continuousAdditiveInformation_split (W F Q : Measure ℝ≥0)
    [IsProbabilityMeasure W] [IsProbabilityMeasure F] [IsProbabilityMeasure Q] :
    (∫⁻ w, klDiv (continuousServiceTranslate F w) Q ∂W) =
      continuousAdditiveInformation W F + klDiv (continuousAdditiveOutput W F) Q := by
  rw [← continuousAdditiveJoint_klDiv_product]
  simpa only [continuousAdditiveJoint_fst, continuousAdditiveJoint_snd, continuousAdditiveInformation]
    using klDiv_information_deficit (continuousAdditiveJoint W F) Q

theorem continuousAdditiveOutput_finiteEntropy (W F : Measure ℝ≥0)
    [IsProbabilityMeasure W] [IsProbabilityMeasure F] (hF : ContinuousFiniteEntropy F)
    (hWm : continuousMean W ≠ ⊤) (hFm : continuousMean F ≠ ⊤) :
    ContinuousFiniteEntropy (continuousAdditiveOutput W F) ∧
    continuousAdditiveInformation W F ≠ ⊤ ∧
    (continuousAdditiveInformation W F).toReal =
      continuousEntropy (continuousAdditiveOutput W F) - continuousEntropy F := by
  let Q := continuousAdditiveOutput W F
  let R := continuousExponential 1
  letI : IsProbabilityMeasure R := continuousExponential_isProbabilityMeasure 1 zero_lt_one
  have hQm : continuousMean Q ≠ ⊤ := by
    rw [continuousMean_additiveOutput]
    exact ENNReal.add_ne_top.mpr ⟨hWm, hFm⟩
  have hsplit := continuousAdditiveInformation_split W F R
  let d (w : ℝ≥0) : ℝ := -(continuousEntropy F) + (continuousMean F).toReal + (w : ℝ)
  have hd (w : ℝ≥0) : klDiv (continuousServiceTranslate F w) R = ENNReal.ofReal (d w) := by
    letI : IsProbabilityMeasure (continuousServiceTranslate F w) :=
      FifoFeedback.probability_map
        (measurable_const.add measurable_id : Measurable (fun t : ℝ≥0 => w + t)).aemeasurable
    have hmean : continuousMean (continuousServiceTranslate F w) ≠ ⊤ := by
      rw [continuousMean_translate]
      exact ENNReal.add_ne_top.mpr ⟨ENNReal.coe_ne_top, hFm⟩
    obtain ⟨hf, h⟩ := klDiv_exponential_finite (continuousServiceTranslate F w)
      ((continuousTranslate_finiteEntropy F hF.1 w).mpr hF) hmean 1 zero_lt_one
    rw [continuousTranslate_entropy F hF.1 w, continuousMean_translate,
      ENNReal.toReal_add ENNReal.coe_ne_top hFm, ENNReal.coe_toReal, Real.log_one, sub_zero,
      one_mul] at h
    change klDiv (continuousServiceTranslate F w) (continuousExponential 1) = _
    rw [← ENNReal.ofReal_toReal hf, h]
    congr 1
    dsimp [d]
    ring
  have hdi : Integrable d W :=
    (integrable_const _).add (integrable_of_continuousMean_ne_top W hWm)
  have hd0 (w : ℝ≥0) : 0 ≤ d w := by
    letI : IsProbabilityMeasure (continuousServiceTranslate F w) :=
      FifoFeedback.probability_map
        (measurable_const.add measurable_id : Measurable (fun t : ℝ≥0 => w + t)).aemeasurable
    have hm : continuousMean (continuousServiceTranslate F w) ≠ ⊤ := by
      rw [continuousMean_translate]
      exact ENNReal.add_ne_top.mpr ⟨ENNReal.coe_ne_top, hFm⟩
    have h := continuousEntropy_le_exponential_bound (continuousServiceTranslate F w)
      ((continuousTranslate_finiteEntropy F hF.1 w).mpr hF) hm 1 zero_lt_one
    rw [continuousTranslate_entropy F hF.1 w, continuousMean_translate, one_mul, Real.log_one,
      sub_zero, ENNReal.toReal_add ENNReal.coe_ne_top hFm, ENNReal.coe_toReal] at h
    dsimp [d]
    linarith
  simp_rw [hd] at hsplit
  rw [← ofReal_integral_eq_lintegral_ofReal hdi (ae_of_all _ hd0)] at hsplit
  have hoffin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (le_add_self.trans (le_of_eq hsplit.symm))
  have hi := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (le_self_add.trans (le_of_eq hsplit.symm))
  have hQ := continuousFiniteEntropy_of_klDiv_exponential Q hQm 1 zero_lt_one hoffin
  refine ⟨hQ, hi, ?_⟩
  have hn : 0 ≤ ∫ w, d w ∂W := integral_nonneg hd0
  have hg := congrArg ENNReal.toReal hsplit
  rw [ENNReal.toReal_ofReal hn, ENNReal.toReal_add hi hoffin,
    (klDiv_exponential_finite Q hQ hQm 1 zero_lt_one).2, Real.log_one, sub_zero, one_mul] at hg
  have hiE : (∫ w, d w ∂W) = -(continuousEntropy F) + (continuousMean F).toReal +
      (continuousMean W).toReal := by
    rw [show d = (fun w : ℝ≥0 => -(continuousEntropy F) + (continuousMean F).toReal + (w : ℝ))
      from rfl, integral_add (integrable_const _) (integrable_of_continuousMean_ne_top W hWm),
      integral_const, probReal_univ, one_smul, continuousMean_toReal W]
  have hmean : (continuousMean Q).toReal = (continuousMean W).toReal + (continuousMean F).toReal := by
    rw [continuousMean_additiveOutput, ENNReal.toReal_add hWm hFm]
  linarith only [hg, hiE, hmean]

theorem continuousAdditiveInformation_eq_integrated_klDiv (W F : Measure ℝ≥0)
    [IsProbabilityMeasure W] [IsProbabilityMeasure F] :
    continuousAdditiveInformation W F =
      ∫⁻ w, klDiv (continuousServiceTranslate F w) (continuousAdditiveOutput W F) ∂W :=
  continuousAdditiveJoint_klDiv_product W F _

end FifoFeedback
