module

public import FifoFeedback.ContinuousOperationalRigidity
public import FifoFeedback.ContinuousSupportingKL

@[expose] public section


/-! # Shifted-exponential rigidity at the exact fixed-rate capacity bound -/

namespace FifoFeedback

open MeasureTheory Filter Set InformationTheory
open scoped NNReal ENNReal Topology

def ShiftedExponentialService (F : Measure ℝ≥0) : Prop :=
  ∃ (b : ℝ≥0) (r : ℝ), 0 < r ∧ F = continuousServiceTranslate (continuousExponential r) b

theorem continuousNormalizeService_ac (F : Measure ℝ≥0)
    (hF : F ≪ continuousTimeMeasure) :
    continuousNormalizeService F ≪ continuousTimeMeasure := by
  let b := continuousServiceFloor F
  have hm : Measurable (fun t : ℝ≥0 => t - b) := measurable_id.sub measurable_const
  have ht : Measurable (fun t : ℝ≥0 => b + t) := measurable_const.add measurable_id
  have hr : F.restrict (Ici b) = F := Measure.restrict_eq_self_of_ae_mem (continuousServiceFloor_le_ae F)
  have hbase : (continuousTimeMeasure.restrict (Ici b)).map (fun t => t - b) =
      continuousTimeMeasure := by
    rw [← continuousTimeMeasure_map_add b, Measure.map_map hm ht]
    rw [show ((fun t : ℝ≥0 => t - b) ∘ (fun t : ℝ≥0 => b + t)) = id from
      funext (fun t => add_tsub_cancel_left b t)]
    exact Measure.map_id
  have h := (hF.restrict (Ici b)).map hm
  rw [hr, hbase] at h
  exact h

theorem continuousNormalizeService_finiteEntropy (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (h : ContinuousFiniteEntropy F) : ContinuousFiniteEntropy (continuousNormalizeService F) := by
  apply (continuousTranslate_finiteEntropy _ (continuousNormalizeService_ac F h.1)
    (continuousServiceFloor F)).mp
  rwa [continuousNormalizeService_translate]

theorem continuousTranslate_comm (F : Measure ℝ≥0) (b w : ℝ≥0) :
    continuousServiceTranslate (continuousServiceTranslate F b) w =
      continuousServiceTranslate (continuousServiceTranslate F w) b := by
  have hb : Measurable (fun t : ℝ≥0 => b + t) := measurable_const.add measurable_id
  have hw : Measurable (fun t : ℝ≥0 => w + t) := measurable_const.add measurable_id
  rw [continuousServiceTranslate, continuousServiceTranslate, Measure.map_map hw hb]
  conv_rhs => rw [continuousServiceTranslate, continuousServiceTranslate, Measure.map_map hb hw]
  exact congrArg (fun f => F.map f) (funext fun t => add_left_comm w b t)

theorem continuousAdditiveOutput_translate (W F : Measure ℝ≥0)
    [IsProbabilityMeasure W] [IsProbabilityMeasure F] (b : ℝ≥0) :
    continuousAdditiveOutput W (continuousServiceTranslate F b) =
      continuousServiceTranslate (continuousAdditiveOutput W F) b := by
  have hb : Measurable (fun t : ℝ≥0 => b + t) := measurable_const.add measurable_id
  have ha : Measurable (fun z : ℝ≥0 × ℝ≥0 => z.1 + z.2) := measurable_fst.add measurable_snd
  have hp := Measure.map_prod_map W F (measurable_id (α := ℝ≥0)) hb
  rw [Measure.map_id] at hp
  unfold continuousServiceTranslate continuousAdditiveOutput
  rw [hp, Measure.map_map ha (measurable_id.prodMap hb), Measure.map_map hb ha]
  exact congrArg (fun f => (W.prod F).map f) (funext fun z => add_left_comm z.1 b z.2)

theorem continuousMean_normalize_finite (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hF : continuousMean F ≠ ⊤) : continuousMean (continuousNormalizeService F) ≠ ⊤ := by
  have h := continuousMean_translate (continuousNormalizeService F) (continuousServiceFloor F)
  rw [continuousNormalizeService_translate] at h
  exact ne_top_of_le_ne_top hF (by rw [h]; exact le_add_self)

theorem shiftedExponentialService_of_normalized_divergence
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hF : ContinuousFiniteEntropy F)
    (hFm : continuousMean F ≠ ⊤) (W : ProbabilityMeasure ℝ≥0) {m A β : ℝ}
    (hm : 0 < m) (hWmean : continuousMean (W : Measure ℝ≥0) = ENNReal.ofReal m)
    (hKL : ∀ w : ℝ≥0, klDiv (continuousServiceTranslate F w)
      (continuousAdditiveOutput (W : Measure ℝ≥0) F) ≤ ENNReal.ofReal (A + β * w))
    (hEq : ∀ᵐ w : ℝ≥0 ∂(W : Measure ℝ≥0),
      (klDiv (continuousServiceTranslate F w)
        (continuousAdditiveOutput (W : Measure ℝ≥0) F)).toReal = A + β * w)
    (N : ℕ → ℕ) (P : (j : ℕ) → ProbabilityMeasure (ContinuousBlock (N j)))
    (hN : Tendsto N atTop atTop)
    (hP : ∀ j, ∀ᵐ a ∂(P j : Measure (ContinuousBlock (N j))), continuousOrdered a)
    (hD : Tendsto (fun j => klDiv
        (continuousOutput (continuousNormalizeService F) (P j : Measure (ContinuousBlock (N j))))
        (continuousIidDepartures
          (continuousAdditiveOutput (W : Measure ℝ≥0) (continuousNormalizeService F)) (N j)) /
        ((N j : ℕ) : ℝ≥0∞)) atTop (𝓝 0)) :
    ShiftedExponentialService F := by
  let b := continuousServiceFloor F
  let F₀ := continuousNormalizeService F
  let Q := continuousAdditiveOutput (W : Measure ℝ≥0) F
  let Q₀ := continuousAdditiveOutput (W : Measure ℝ≥0) F₀
  have hF' : continuousServiceTranslate F₀ b = F := continuousNormalizeService_translate F
  have hQ' : continuousServiceTranslate Q₀ b = Q := by
    rw [← continuousAdditiveOutput_translate, hF']
  have hF₀e := continuousNormalizeService_finiteEntropy F hF
  have hF₀m := continuousMean_normalize_finite F hFm
  have hWfin : continuousMean (W : Measure ℝ≥0) ≠ ⊤ := hWmean.trans_ne ENNReal.ofReal_ne_top
  have hQm : continuousMean Q₀ ≠ ⊤ := by
    rw [continuousMean_additiveOutput]
    exact ENNReal.add_ne_top.mpr ⟨hWfin, hF₀m⟩
  have hmean : (∫ t : ℝ≥0, (t : ℝ) ∂F₀) < ∫ t : ℝ≥0, (t : ℝ) ∂Q₀ := by
    rw [← continuousMean_toReal, ← continuousMean_toReal, continuousMean_additiveOutput,
      ENNReal.toReal_add hWfin hF₀m, hWmean, ENNReal.toReal_ofReal hm.le]
    linarith
  have htrans (w : ℝ≥0) : klDiv (continuousServiceTranslate F₀ w) Q₀ =
      klDiv (continuousServiceTranslate F w) Q := by
    rw [← klDiv_translate_same _ _ b, hQ', continuousTranslate_comm F₀ w b, hF']
  have hKL' (w : ℝ≥0) : klDiv (continuousServiceTranslate F₀ w) Q₀ ≤ ENNReal.ofReal (A + β * w) := by
    rw [htrans]
    exact hKL w
  have hEq' : ∀ᵐ w : ℝ≥0 ∂(W : Measure ℝ≥0),
      (klDiv (continuousServiceTranslate F₀ w) Q₀).toReal = A + β * w := by
    simpa only [htrans] using hEq
  obtain ⟨γ, _, hγ, hform⟩ := continuousService_exponential_of_per_packet_divergence
    F₀ Q₀ (W : Measure ℝ≥0) hF₀e.1
    (fun δ hδ => continuousNormalizeService_ne_zero_Iic F hδ)
    (integrable_of_continuousMean_ne_top F₀ hF₀m)
    (integrable_of_continuousMean_ne_top Q₀ hQm) hmean hF₀e.2 rfl A β hKL' hEq' N hN P hP hD
  refine ⟨b, β + γ, hγ, ?_⟩
  rw [← hF', hform, continuousExponential]
  simp only [neg_mul]

theorem continuousCapacityAt_rigidity_at_optimum
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hF : ContinuousFiniteEntropy F)
    (hFm : continuousMean F ≠ ⊤) {rate : ℝ} (hI : continuousInterior F rate)
    (hcap : continuousCapacityAt F .none rate =
      ENNReal.ofReal (rate * continuousOptimum F (1 / rate - (continuousMean F).toReal))) :
    ShiftedExponentialService F := by
  let m := 1 / rate - (continuousMean F).toReal
  have hm : 0 < m := sub_pos.mpr ((lt_div_iff₀ hI.1).mpr (by simpa only [mul_comm] using hI.2))
  obtain ⟨β, hβ, hline⟩ := continuousOptimum_supporting_slope F hF hFm hm
  obtain ⟨W, hW, hopt, _⟩ := continuousOptimum_attained F hF hFm m
  let b := continuousServiceFloor F
  let F₀ := continuousNormalizeService F
  let Q := continuousAdditiveOutput (W : Measure ℝ≥0) F
  let Q₀ := continuousAdditiveOutput (W : Measure ℝ≥0) F₀
  have hF' : continuousServiceTranslate F₀ b = F := continuousNormalizeService_translate F
  have hQ' : continuousServiceTranslate Q₀ b = Q := by
    rw [← continuousAdditiveOutput_translate, hF']
  let A := continuousOptimum F m - β * m
  obtain ⟨hWmean, hA, hKL, hEq⟩ := continuousOptimum_supporting_KL F hF hFm hm.le hβ hline W hW hopt
  have hC : A + β * (1 / rate - (continuousMean F).toReal) = continuousOptimum F m := by
    dsimp [A, m]
    ring
  have hc := continuousOptimum_positive F hF hFm hm
  have hnear := continuous_per_packet_divergence_of_capacityAt_eq F₀ Q₀ b hI.1 hA hβ.le
    (hF' ▸ hFm) (fun w => by simpa only [hF', hQ'] using hKL w)
    (by rwa [hF', hC]) (by rwa [hF', hC])
  obtain ⟨N, P, hN, hP, hD⟩ := hnear
  exact shiftedExponentialService_of_normalized_divergence F hF hFm W hm hWmean hKL hEq
    N P hN hP hD

end FifoFeedback
