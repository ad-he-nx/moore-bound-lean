module

public import FifoFeedback.ContinuousAdditive

@[expose] public section

set_option backward.privateInPublic true


/-! # Mixtures for the additive optimizer and its supporting line -/

namespace FifoFeedback

open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open scoped ENNReal NNReal Topology BoundedContinuousFunction

noncomputable def probabilityMixture {X : Type*} [MeasurableSpace X]
    (t : unitInterval) (P Q : Measure X) : Measure X :=
  ENNReal.ofReal (1 - (t : ℝ)) • P + ENNReal.ofReal (t : ℝ) • Q

instance {X : Type*} [MeasurableSpace X] (t : unitInterval) (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    IsProbabilityMeasure (probabilityMixture t P Q) := by
  refine ⟨?_⟩
  rw [probabilityMixture, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    measure_univ, measure_univ, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    ← ENNReal.ofReal_add (sub_nonneg.mpr t.property.2) t.property.1, sub_add_cancel,
    ENNReal.ofReal_one]

theorem lintegral_probabilityMixture {X : Type*} [MeasurableSpace X] (t : unitInterval)
    (P Q : Measure X) {g : X → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ x, g x ∂probabilityMixture t P Q) =
      ENNReal.ofReal (1 - (t : ℝ)) * (∫⁻ x, g x ∂P) + ENNReal.ofReal (t : ℝ) * (∫⁻ x, g x ∂Q) := by
  rw [probabilityMixture, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    smul_eq_mul, smul_eq_mul]

theorem integral_probabilityMixture {X : Type*} [MeasurableSpace X] (t : unitInterval)
    (P Q : Measure X) {g : X → ℝ} (hP : Integrable g P) (hQ : Integrable g Q) :
    (∫ x, g x ∂probabilityMixture t P Q) =
      (1 - (t : ℝ)) * (∫ x, g x ∂P) + (t : ℝ) * (∫ x, g x ∂Q) := by
  rw [probabilityMixture, integral_add_measure (hP.smul_measure ENNReal.ofReal_ne_top)
    (hQ.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal (sub_nonneg.mpr t.property.2), ENNReal.toReal_ofReal t.property.1,
    smul_eq_mul, smul_eq_mul]

theorem continuousMean_mixture (t : unitInterval) (P Q : Measure ℝ≥0) :
    continuousMean (probabilityMixture t P Q) =
      ENNReal.ofReal (1 - (t : ℝ)) * continuousMean P +
        ENNReal.ofReal (t : ℝ) * continuousMean Q :=
  lintegral_probabilityMixture t P Q measurable_coe_nnreal_ennreal

theorem continuousMean_mixture_real (t : unitInterval) (P Q : Measure ℝ≥0)
    (hP : continuousMean P ≠ ⊤) (hQ : continuousMean Q ≠ ⊤) :
    continuousMean (probabilityMixture t P Q) ≠ ⊤ ∧
      (continuousMean (probabilityMixture t P Q)).toReal =
        (1 - (t : ℝ)) * (continuousMean P).toReal + (t : ℝ) * (continuousMean Q).toReal := by
  have h₁ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hP
    (a := ENNReal.ofReal (1 - (t : ℝ)))
  have h₂ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hQ
    (a := ENNReal.ofReal (t : ℝ))
  rw [continuousMean_mixture]
  exact ⟨ENNReal.add_ne_top.mpr ⟨h₁, h₂⟩, by
    rw [ENNReal.toReal_add h₁ h₂, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (sub_nonneg.mpr t.property.2), ENNReal.toReal_ofReal t.property.1]⟩

theorem continuousAdditiveOutput_mixture (t : unitInterval) (W V F : Measure ℝ≥0)
    [IsProbabilityMeasure W] [IsProbabilityMeasure V] [IsProbabilityMeasure F] :
    continuousAdditiveOutput (probabilityMixture t W V) F =
      probabilityMixture t (continuousAdditiveOutput W F) (continuousAdditiveOutput V F) := by
  have hm : Measurable (fun z : ℝ≥0 × ℝ≥0 => z.1 + z.2) := measurable_fst.add measurable_snd
  ext B hB
  simp only [continuousAdditiveOutput, Measure.map_apply hm hB, Measure.prod_apply (hm hB)]
  rw [lintegral_probabilityMixture t W V (measurable_measure_prodMk_left (hm hB)),
    probabilityMixture, Measure.add_apply, Measure.smul_apply, Measure.smul_apply]
  simp only [Measure.map_apply hm hB, Measure.prod_apply (hm hB), smul_eq_mul]

private noncomputable def tagLaw (t : unitInterval) : Measure Bool :=
  probabilityMixture t (Measure.dirac false) (Measure.dirac true)

private instance (t : unitInterval) : IsProbabilityMeasure (tagLaw t) :=
  inferInstanceAs (IsProbabilityMeasure (probabilityMixture t _ _))

private theorem lintegral_tagLaw (t : unitInterval) (f : Bool → ℝ≥0∞) :
    (∫⁻ b, f b ∂tagLaw t) = ENNReal.ofReal (1 - (t : ℝ)) * f false +
      ENNReal.ofReal (t : ℝ) * f true := by
  rw [tagLaw, lintegral_probabilityMixture t _ _ (measurable_of_countable f)]
  simp

theorem klDiv_mixture_decomposition {X : Type*} [MeasurableSpace X]
    (t : unitInterval) (P Q R : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure R] :
    ENNReal.ofReal (1 - (t : ℝ)) * klDiv P R + ENNReal.ofReal (t : ℝ) * klDiv Q R =
      (ENNReal.ofReal (1 - (t : ℝ)) * klDiv P (probabilityMixture t P Q) +
        ENNReal.ofReal (t : ℝ) * klDiv Q (probabilityMixture t P Q)) +
      klDiv (probabilityMixture t P Q) R := by
  let ρ := tagLaw t ⊗ₘ Kernel.boolKernel P Q
  have hfst : ρ.fst = tagLaw t := by simp [ρ]
  have hsnd : ρ.snd = probabilityMixture t P Q := by
    ext B hB
    dsimp only [ρ]
    rw [Measure.snd_compProd, Measure.bind_apply hB (Kernel.boolKernel P Q).aemeasurable,
      lintegral_tagLaw t (fun b => Kernel.boolKernel P Q b B)]
    simp [probabilityMixture, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  have hK (S : Measure X) [IsProbabilityMeasure S] :
      klDiv ρ ((tagLaw t).prod S) =
        ENNReal.ofReal (1 - (t : ℝ)) * klDiv P S + ENNReal.ofReal (t : ℝ) * klDiv Q S := by
    dsimp only [ρ]
    rw [← Measure.compProd_const, klDiv_compProd_same_measure,
      lintegral_tagLaw t (fun b => klDiv (Kernel.boolKernel P Q b) (Kernel.const Bool S b))]
    simp
  have h := klDiv_information_deficit ρ R
  rw [hfst, hsnd, hK R, hK (probabilityMixture t P Q)] at h
  exact h

theorem continuousEntropy_mixture_decomposition (t : unitInterval) (P Q : Measure ℝ≥0)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : ContinuousFiniteEntropy P) (hQ : ContinuousFiniteEntropy Q)
    (hPm : continuousMean P ≠ ⊤) (hQm : continuousMean Q ≠ ⊤) :
    ContinuousFiniteEntropy (probabilityMixture t P Q) ∧
    (ENNReal.ofReal (1 - (t : ℝ)) * klDiv P (probabilityMixture t P Q) +
      ENNReal.ofReal (t : ℝ) * klDiv Q (probabilityMixture t P Q)) ≠ ⊤ ∧
    continuousEntropy (probabilityMixture t P Q) =
      (1 - (t : ℝ)) * continuousEntropy P + (t : ℝ) * continuousEntropy Q +
      (ENNReal.ofReal (1 - (t : ℝ)) * klDiv P (probabilityMixture t P Q) +
        ENNReal.ofReal (t : ℝ) * klDiv Q (probabilityMixture t P Q)).toReal := by
  let E := continuousExponential 1
  letI : IsProbabilityMeasure E := continuousExponential_isProbabilityMeasure 1 zero_lt_one
  let R := probabilityMixture t P Q
  let D := ENNReal.ofReal (1 - (t : ℝ)) * klDiv P R + ENNReal.ofReal (t : ℝ) * klDiv Q R
  have hd := klDiv_mixture_decomposition t P Q E
  obtain ⟨hP1, hP2⟩ := klDiv_exponential_finite P hP hPm 1 zero_lt_one
  obtain ⟨hQ1, hQ2⟩ := klDiv_exponential_finite Q hQ hQm 1 zero_lt_one
  have hsum : ENNReal.ofReal (1 - (t : ℝ)) * klDiv P E + ENNReal.ofReal (t : ℝ) * klDiv Q E ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hP1,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hQ1⟩
  have hfin : D ≠ ⊤ ∧ klDiv R E ≠ ⊤ := ENNReal.add_ne_top.mp (hd ▸ hsum)
  have hRm := continuousMean_mixture_real t P Q hPm hQm
  have hR := continuousFiniteEntropy_of_klDiv_exponential R hRm.1 1 zero_lt_one hfin.2
  have hR2 := (klDiv_exponential_finite R hR hRm.1 1 zero_lt_one).2
  refine ⟨hR, hfin.1, ?_⟩
  have he := congrArg ENNReal.toReal hd
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hP1)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hQ1), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr t.property.2), ENNReal.toReal_ofReal t.property.1,
    hP2, hQ2, ENNReal.toReal_add hfin.1 hfin.2, hR2, hRm.2, Real.log_one] at he
  change continuousEntropy R = _ + D.toReal
  linarith

theorem continuousEntropy_mixture_concave (t : unitInterval) (P Q : Measure ℝ≥0)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : ContinuousFiniteEntropy P) (hQ : ContinuousFiniteEntropy Q)
    (hPm : continuousMean P ≠ ⊤) (hQm : continuousMean Q ≠ ⊤) :
    (1 - (t : ℝ)) * continuousEntropy P + (t : ℝ) * continuousEntropy Q ≤
      continuousEntropy (probabilityMixture t P Q) := by
  rw [(continuousEntropy_mixture_decomposition t P Q hP hQ hPm hQm).2.2]
  linarith [ENNReal.toReal_nonneg (a := ENNReal.ofReal (1 - (t : ℝ)) *
    klDiv P (probabilityMixture t P Q) + ENNReal.ofReal (t : ℝ) *
      klDiv Q (probabilityMixture t P Q))]

noncomputable def probabilityMixtureLaw {X : Type*} [MeasurableSpace X]
    (t : unitInterval) (P Q : ProbabilityMeasure X) : ProbabilityMeasure X :=
  ⟨probabilityMixture t (P : Measure X) (Q : Measure X), inferInstance⟩

theorem probabilityMixture_tendsto_zero {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [OpensMeasurableSpace X] (P Q : ProbabilityMeasure X) :
    Tendsto (fun t : unitInterval => probabilityMixtureLaw t P Q) (𝓝 0) (𝓝 P) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  have hP : Integrable f (P : Measure X) := f.integrable _
  have hQ : Integrable f (Q : Measure X) := f.integrable _
  change Tendsto (fun t : unitInterval => ∫ x, f x ∂probabilityMixture t (P : Measure X) (Q : Measure X))
    (𝓝 0) (𝓝 (∫ x, f x ∂(P : Measure X)))
  simp_rw [integral_probabilityMixture _ _ _ hP hQ]
  have h : Tendsto (fun t : unitInterval => (t : ℝ)) (𝓝 0) (𝓝 0) :=
    continuous_subtype_val.tendsto (0 : unitInterval)
  simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub h).mul_const
    (∫ x, f x ∂(P : Measure X))).add (h.mul_const (∫ x, f x ∂(Q : Measure X)))

end FifoFeedback
