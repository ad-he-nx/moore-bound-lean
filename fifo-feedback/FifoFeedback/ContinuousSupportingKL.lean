module

public import FifoFeedback.MapProbability

public import FifoFeedback.ContinuousOptimizer

@[expose] public section


/-! # The supporting relative-entropy inequality of the optimal idle law -/

namespace FifoFeedback

open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open scoped ENNReal NNReal Topology

theorem continuousOptimum_saturates_budget (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hF : ContinuousFiniteEntropy F) (hFm : continuousMean F ≠ ⊤)
    {m β : ℝ} (hm : 0 ≤ m) (hβ : 0 < β)
    (hline : ∀ x, 0 ≤ x → continuousOptimum F x ≤ continuousOptimum F m + β * (x - m))
    (W : ProbabilityMeasure ℝ≥0) (hW : W ∈ continuousIdleBudget m)
    (hopt : continuousOptimum F m =
      continuousEntropy (continuousAdditiveOutput (W : Measure ℝ≥0) F) - continuousEntropy F) :
    continuousMean (W : Measure ℝ≥0) = ENNReal.ofReal m := by
  let x := (continuousMean (W : Measure ℝ≥0)).toReal
  have hWm := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hW
  have hx : x ≤ m := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hW
    rwa [ENNReal.toReal_ofReal hm] at h
  obtain ⟨_, _, _, hmax⟩ := continuousOptimum_attained F hF hFm x
  have hw : W ∈ continuousIdleBudget x := by
    change continuousMean (W : Measure ℝ≥0) ≤ ENNReal.ofReal x
    rw [ENNReal.ofReal_toReal hWm]
  have hle : continuousOptimum F m ≤ continuousOptimum F x := hopt ▸ hmax W hw
  have hh := hline x ENNReal.toReal_nonneg
  have heq : x = m := by
    apply le_antisymm hx
    by_contra! hlt
    linarith [mul_neg_of_pos_of_neg hβ (sub_neg.mpr hlt)]
  rw [← heq, ENNReal.ofReal_toReal hWm]

theorem continuousOptimum_positive (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hF : ContinuousFiniteEntropy F) (hFm : continuousMean F ≠ ⊤) {m : ℝ} (hm : 0 < m) :
    0 < continuousOptimum F m := by
  obtain ⟨β, hβ, hline⟩ := continuousOptimum_supporting_slope F hF hFm hm
  have h := hline 0 le_rfl
  rw [continuousOptimum_zero F hF hFm] at h
  linarith only [h, mul_pos hβ hm]

private theorem continuousKL_support_limit (P K : ProbabilityMeasure ℝ≥0) {B : ℝ≥0∞}
    (h : ∀ t : unitInterval, 0 < (t : ℝ) →
      klDiv (K : Measure ℝ≥0) (probabilityMixture t (P : Measure ℝ≥0) (K : Measure ℝ≥0)) ≤ B) :
    klDiv (K : Measure ℝ≥0) (P : Measure ℝ≥0) ≤ B := by
  let t (n : ℕ) : unitInterval := ⟨1 / ((n : ℝ) + 2), by positivity,
    (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
  have ht : Tendsto t atTop (𝓝 0) := by
    rw [tendsto_subtype_rng]
    change Tendsto (fun n : ℕ => (t n : ℝ)) atTop (𝓝 (0 : ℝ))
    simpa only [t, Function.comp_def, Nat.cast_add, Nat.cast_ofNat] using
      (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 2)
  have hr : ((K : Measure ℝ≥0) + (P : Measure ℝ≥0)).WeaklyRegular :=
    Measure.WeaklyRegular.of_pseudoMetrizableSpace_of_isFiniteMeasure _
  exact klDiv_le_of_weak_tendsto (tendsto_const_nhds (x := K))
    ((probabilityMixture_tendsto_zero P K).comp ht)
    (Eventually.of_forall fun n => h (t n) (by dsimp [t]; positivity))

theorem continuousOptimum_supporting_KL (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hF : ContinuousFiniteEntropy F) (hFm : continuousMean F ≠ ⊤)
    {m β : ℝ} (hm : 0 ≤ m) (hβ : 0 < β)
    (hline : ∀ x, 0 ≤ x → continuousOptimum F x ≤ continuousOptimum F m + β * (x - m))
    (W : ProbabilityMeasure ℝ≥0) (hW : W ∈ continuousIdleBudget m)
    (hopt : continuousOptimum F m =
      continuousEntropy (continuousAdditiveOutput (W : Measure ℝ≥0) F) - continuousEntropy F) :
    let Q := continuousAdditiveOutput (W : Measure ℝ≥0) F
    let A := continuousOptimum F m - β * m
    continuousMean (W : Measure ℝ≥0) = ENNReal.ofReal m ∧ 0 ≤ A ∧
      (∀ w : ℝ≥0, klDiv (continuousServiceTranslate F w) Q ≤ ENNReal.ofReal (A + β * w)) ∧
      (∀ᵐ w ∂(W : Measure ℝ≥0),
        (klDiv (continuousServiceTranslate F w) Q).toReal = A + β * w) := by
  let Q := continuousAdditiveOutput (W : Measure ℝ≥0) F
  let A := continuousOptimum F m - β * m
  have hA : 0 ≤ A := by
    have h := hline 0 le_rfl
    rw [continuousOptimum_zero F hF hFm] at h
    dsimp [A]
    linarith
  have hWmean := continuousOptimum_saturates_budget F hF hFm hm hβ hline W hW hopt
  have hWm := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hW
  have hWreal : (continuousMean (W : Measure ℝ≥0)).toReal = m := by
    rw [hWmean, ENNReal.toReal_ofReal hm]
  have hQm : continuousMean Q ≠ ⊤ := by
    rw [continuousMean_additiveOutput]
    exact ENNReal.add_ne_top.mpr ⟨hWm, hFm⟩
  have hQent := (continuousAdditiveOutput_finiteEntropy (W : Measure ℝ≥0) F hF hWm hFm).1
  have hKL (w : ℝ≥0) : klDiv (continuousServiceTranslate F w) Q ≤ ENNReal.ofReal (A + β * (w : ℝ)) := by
    let K := continuousServiceTranslate F w
    have hwm : Measurable (fun u : ℝ≥0 => w + u) := measurable_const.add measurable_id
    letI : IsProbabilityMeasure K := FifoFeedback.probability_map hwm.aemeasurable
    let P : ProbabilityMeasure ℝ≥0 := ⟨Q, inferInstance⟩
    let V : ProbabilityMeasure ℝ≥0 := ⟨K, inferInstance⟩
    apply continuousKL_support_limit P V
    intro t ht
    let x := (1 - (t : ℝ)) * m + (t : ℝ) * (w : ℝ)
    have hx : 0 ≤ x := add_nonneg (mul_nonneg (sub_nonneg.mpr t.property.2) hm)
      (mul_nonneg t.property.1 w.coe_nonneg)
    let U := probabilityMixtureLaw t W ⟨Measure.dirac w, inferInstance⟩
    have hU : U ∈ continuousIdleBudget x := by
      change continuousMean (probabilityMixture t (W : Measure ℝ≥0) (Measure.dirac w)) ≤ _
      rw [continuousMean_mixture, hWmean, continuousMean_dirac]
      dsimp [x]
      rw [ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr t.property.2) hm)
        (mul_nonneg t.property.1 w.coe_nonneg), ENNReal.ofReal_mul (sub_nonneg.mpr t.property.2),
        ENNReal.ofReal_mul t.property.1, ENNReal.ofReal_coe_nnreal]
    obtain ⟨_, _, _, hmax⟩ := continuousOptimum_attained F hF hFm x
    have hu := (hmax U hU).trans (hline x hx)
    change continuousEntropy (continuousAdditiveOutput
      (probabilityMixture t (W : Measure ℝ≥0) (Measure.dirac w)) F) - continuousEntropy F ≤ _ at hu
    rw [continuousAdditiveOutput_mixture, continuousAdditiveOutput_dirac] at hu
    change continuousEntropy (probabilityMixture t Q K) - continuousEntropy F ≤ _ at hu
    have hKm : continuousMean K ≠ ⊤ := by
      rw [continuousMean_translate]
      exact ENNReal.add_ne_top.mpr ⟨ENNReal.coe_ne_top, hFm⟩
    have h := continuousEntropy_mixture_decomposition t Q K hQent
      ((continuousTranslate_finiteEntropy F hF.1 w).mpr hF) hQm hKm
    let D := ENNReal.ofReal (1 - (t : ℝ)) * klDiv Q (probabilityMixture t Q K) +
      ENNReal.ofReal (t : ℝ) * klDiv K (probabilityMixture t Q K)
    have hDfin : D ≠ ⊤ := h.2.1
    have hEq : continuousEntropy (probabilityMixture t Q K) =
      (1 - (t : ℝ)) * continuousEntropy Q + (t : ℝ) * continuousEntropy F + D.toReal := by
      simpa only [K, continuousTranslate_entropy F hF.1 w, D] using h.2.2
    have hD : D.toReal ≤ (t : ℝ) * (A + β * (w : ℝ)) := by
      change continuousOptimum F m = continuousEntropy Q - continuousEntropy F at hopt
      rw [hEq] at hu
      dsimp [x, A] at *
      nlinarith only [hu, congrArg (fun z : ℝ => (1 - (t : ℝ)) * z) hopt]
    have hscaled : ENNReal.ofReal (t : ℝ) * klDiv K (probabilityMixture t Q K) ≤
      ENNReal.ofReal (t : ℝ) * ENNReal.ofReal (A + β * (w : ℝ)) := by
      rw [← ENNReal.ofReal_mul t.property.1]
      exact le_add_self.trans (by
        change D ≤ _
        rw [← ENNReal.ofReal_toReal hDfin]
        exact ENNReal.ofReal_le_ofReal hD)
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr ht).ne'
      ENNReal.ofReal_ne_top).mp hscaled
  refine ⟨hWmean, hA, hKL, ?_⟩
  let g := fun w : ℝ≥0 => (klDiv (continuousServiceTranslate F w) Q).toReal
  let L := fun w : ℝ≥0 => A + β * (w : ℝ)
  have hgN : 0 ≤ g := fun _ => ENNReal.toReal_nonneg
  have hL0 : 0 ≤ L := fun t => add_nonneg hA (mul_nonneg hβ.le t.coe_nonneg)
  have hgle : g ≤ L := by
    intro w
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hKL w)
    rwa [ENNReal.toReal_ofReal (hL0 w)] at h
  have hg : Measurable g := (measurable_kernel_klDiv (continuousTranslateKernel F measurable_id)
    (Kernel.const ℝ≥0 Q)).ennreal_toReal
  have hWI := integrable_of_continuousMean_ne_top (W : Measure ℝ≥0) hWm
  have hLi : Integrable L (W : Measure ℝ≥0) := (integrable_const _).add (hWI.const_mul _)
  have hgi : Integrable g (W : Measure ℝ≥0) := hLi.mono' hg.aestronglyMeasurable
    (ae_of_all _ fun w => by simpa only [Real.norm_eq_abs, abs_of_nonneg (hgN w)] using hgle w)
  have hLI : (∫ w, L w ∂(W : Measure ℝ≥0)) = continuousOptimum F m := by
    change (∫ w : ℝ≥0, A + β * (w : ℝ) ∂(W : Measure ℝ≥0)) = _
    rw [integral_add (integrable_const _) (hWI.const_mul _), integral_const, integral_const_mul,
      probReal_univ, one_smul, ← continuousMean_toReal, hWreal]
    dsimp [A]
    ring
  have hgI : (∫ w, g w ∂(W : Measure ℝ≥0)) = continuousOptimum F m := by
    have hi := continuousAdditiveInformation_eq_integrated_klDiv (W : Measure ℝ≥0) F
    have hD (w : ℝ≥0) : ENNReal.ofReal (g w) = klDiv (continuousServiceTranslate F w) Q :=
      ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hKL w))
    change continuousAdditiveInformation (W : Measure ℝ≥0) F =
      ∫⁻ w, klDiv (continuousServiceTranslate F w) Q ∂(W : Measure ℝ≥0) at hi
    simp_rw [← hD] at hi
    rw [← ofReal_integral_eq_lintegral_ofReal hgi (ae_of_all _ hgN)] at hi
    have h := congrArg ENNReal.toReal hi
    rw [ENNReal.toReal_ofReal (integral_nonneg hgN),
      (continuousAdditiveOutput_finiteEntropy (W : Measure ℝ≥0) F hF hWm hFm).2.2] at h
    exact h.symm.trans hopt.symm
  have hz : (∫ w, (L w - g w) ∂(W : Measure ℝ≥0)) = 0 := by
    rw [integral_sub hLi hgi, hLI, hgI, sub_self]
  have hzero := (integral_eq_zero_iff_of_nonneg_ae
    (ae_of_all (W : Measure ℝ≥0) fun w => sub_nonneg.mpr (hgle w)) (hLi.sub hgi)).mp hz
  filter_upwards [hzero] with w hw
  exact (sub_eq_zero.mp hw).symm

end FifoFeedback
