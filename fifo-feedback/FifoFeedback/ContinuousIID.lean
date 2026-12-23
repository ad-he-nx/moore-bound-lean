module

public import FifoFeedback.ContinuousEntropy
public import FifoFeedback.ContinuousScheduleLimits
public import FifoFeedback.ContinuousDeficit
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

@[expose] public section


/-! # Laws of large numbers for real-valued observations of continuous blocks -/

namespace FifoFeedback

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators

theorem iidObservations_slln {X : Type*} [MeasurableSpace X] (P : Measure X)
    [IsProbabilityMeasure P] {f : X → ℝ} (hf : Measurable f) (hi : Integrable f P) :
    ∀ᵐ x ∂(Measure.infinitePi (fun _ : ℕ => P)),
      Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, f (x i)) / (n : ℝ)) atTop
        (𝓝 (∫ s, f s ∂P)) := by
  let law : Measure (ℕ → X) := Measure.infinitePi (fun _ : ℕ => P)
  let g (i : ℕ) (x : ℕ → X) := f (x i)
  have hm (i : ℕ) : Measurable (g i) := hf.comp (measurable_pi_apply i)
  have hmap (i : ℕ) : law.map (g i) = P.map f := by
    change law.map (f ∘ fun x : ℕ → X => x i) = _
    rw [← Measure.map_map hf (measurable_pi_apply i)]
    rw [show law.map (fun x : ℕ → X => x i) = P from Measure.infinitePi_map_eval _ i]
  have hp (i : ℕ) : MeasurePreserving (fun x : ℕ → X => x i) law P :=
    ⟨measurable_pi_apply i, Measure.infinitePi_map_eval _ i⟩
  have hind : iIndepFun g law :=
    iIndepFun_infinitePi (P := fun _ : ℕ => P) (X := fun _ => f) (fun _ => hf)
  have hid (i : ℕ) : IdentDistrib (g i) (g 0) law law :=
    ⟨(hm i).aemeasurable, (hm 0).aemeasurable, (hmap i).trans (hmap 0).symm⟩
  have he : (∫ x, g 0 x ∂law) = ∫ s, f s ∂P := by
    change (∫ x, f (x 0) ∂law) = _
    rw [← integral_map (hp 0).measurable.aemeasurable hf.aestronglyMeasurable, (hp 0).map_eq]
  have h := strong_law_ae_real g ((hp 0).integrable_comp_of_integrable hi)
    (fun i j hij => hind.indepFun hij) hid
  rwa [he] at h

def continuousBlockSumOf (g : ℝ≥0 → ℝ) : {n : ℕ} → ContinuousBlock n → ℝ
  | 0, _ => 0
  | _ + 1, a => continuousBlockSumOf g a.1 + g a.2

theorem measurable_continuousBlockSumOf {g : ℝ≥0 → ℝ} (hg : Measurable g) (n : ℕ) :
    Measurable (@continuousBlockSumOf g n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact (ih.comp measurable_fst).add (hg.comp measurable_snd)

theorem continuousBlockSumOf_prefix (g : ℝ≥0 → ℝ) (a : ContinuousSchedule) (n : ℕ) :
    continuousBlockSumOf g (continuousPrefix a n) = ∑ i ∈ Finset.range n, g (a i) := by
  induction n with
  | zero => simp [continuousBlockSumOf]
  | succ n ih => simp only [continuousPrefix, continuousBlockSumOf, Finset.sum_range_succ, ih]

theorem continuousBlockSumOf_time {n : ℕ} (a : ContinuousBlock n) :
    continuousBlockSumOf (fun t : ℝ≥0 => (t : ℝ)) a = (continuousServiceSum a : ℝ) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [continuousBlockSumOf, continuousServiceSum, NNReal.coe_add, ih]

theorem continuousServices_obs_bad_tendsto (P : Measure ℝ≥0) [IsProbabilityMeasure P]
    {g : ℝ≥0 → ℝ} (hg : Measurable g) (hi : Integrable g P)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => continuousServices P n {a |
      ε ≤ |continuousBlockSumOf g a / (n : ℝ) - ∫ t, g t ∂P|}) atTop (𝓝 0) := by
  let S := Measure.infinitePi (fun _ : ℕ => P)
  have hm (n : ℕ) : AEStronglyMeasurable (fun a : ContinuousSchedule =>
      (∑ i ∈ Finset.range n, g (a i)) / (n : ℝ)) S :=
    ((Finset.measurable_sum _ (fun i _ => hg.comp (measurable_pi_apply i))).div_const _).aestronglyMeasurable
  have hconv := tendstoInMeasure_of_tendsto_ae hm (iidObservations_slln P hg hi)
  have h := tendstoInMeasure_iff_dist.mp hconv ε hε
  apply h.congr
  intro n
  have hB : MeasurableSet {a : ContinuousBlock n |
      ε ≤ |continuousBlockSumOf g a / (n : ℝ) - ∫ t, g t ∂P|} :=
    measurableSet_le measurable_const
      (continuous_abs.measurable.comp (((measurable_continuousBlockSumOf hg n).div_const _).sub
        measurable_const))
  rw [← continuousServices_prefix_infinitePi P n,
    Measure.map_apply (measurable_continuousPrefix n) hB]
  congr 1
  ext a
  change ε ≤ dist _ _ ↔ ε ≤ |continuousBlockSumOf g (continuousPrefix a n) / (n : ℝ) - _|
  rw [Real.dist_eq, continuousBlockSumOf_prefix]

theorem continuousServices_good_idle_mass (W : Measure ℝ≥0) [IsProbabilityMeasure W]
    (hW : continuousMean W ≠ ⊤) {m : ℝ}
    (hm : (continuousMean W).toReal < m) :
    ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ≥0∞) ≤
      continuousServices W n {w | (continuousServiceSum w : ℝ) ≤ (n : ℝ) * m} := by
  let δ := m - (continuousMean W).toReal
  have hδ : 0 < δ := sub_pos.mpr hm
  have ht := continuousServices_obs_bad_tendsto W NNReal.continuous_coe.measurable
    (integrable_of_continuousMean_ne_top W hW) hδ
  filter_upwards [ht.eventually_lt_const (show 0 < (1 / 2 : ℝ≥0∞) by norm_num),
    eventually_gt_atTop (0 : ℕ)] with n hn hn0
  let A : Set (ContinuousBlock n) := {w | (continuousServiceSum w : ℝ) ≤ (n : ℝ) * m}
  have hA : MeasurableSet A := measurableSet_le
    (NNReal.continuous_coe.measurable.comp (ContinuousCode.measurable_continuousServiceSum n))
    measurable_const
  have ha : continuousServices W n Aᶜ ≤ 1 / 2 := by
    refine (measure_mono ?_).trans hn.le
    intro a ha
    have hh : (n : ℝ) * m < (continuousServiceSum a : ℝ) := lt_of_not_ge ha
    have hdiv := (lt_div_iff₀ (show 0 < (n : ℝ) by exact_mod_cast hn0)).mpr (by simpa [mul_comm] using hh)
    change δ ≤ |continuousBlockSumOf (fun t => (t : ℝ)) a / (n : ℝ) - ∫ t : ℝ≥0, (t : ℝ) ∂W|
    rw [continuousBlockSumOf_time, ← continuousMean_toReal W]
    dsimp [δ]
    linarith only [hdiv, le_abs_self ((continuousServiceSum a : ℝ) / (n : ℝ) - (continuousMean W).toReal)]
  have he := prob_add_prob_compl (μ := continuousServices W n) hA
  by_contra! hna
  have h := ENNReal.add_lt_add_of_lt_of_le (measure_ne_top (continuousServices W n) Aᶜ) hna ha
  rw [he, ENNReal.add_halves] at h
  exact (lt_irrefl _) h

theorem continuousServices_mean_sum (F : Measure ℝ≥0) [IsProbabilityMeasure F] (n : ℕ) :
    (∫⁻ s : ContinuousBlock n, (continuousServiceSum s : ℝ≥0∞) ∂continuousServices F n) =
      n * continuousMean F := by
  induction n with
  | zero => simp [continuousServiceSum]
  | succ n ih =>
    change (∫⁻ s : ContinuousBlock n × ℝ≥0, ((continuousServiceSum s.1 + s.2 : ℝ≥0) : ℝ≥0∞)
      ∂(continuousServices F n).prod F) = _
    simp only [ENNReal.coe_add]
    have hm : Measurable (fun s : ContinuousBlock n × ℝ≥0 =>
        (continuousServiceSum s.1 : ℝ≥0∞) + (s.2 : ℝ≥0∞)) :=
      (measurable_coe_nnreal_ennreal.comp
        ((ContinuousCode.measurable_continuousServiceSum n).comp measurable_fst)).add
        (measurable_coe_nnreal_ennreal.comp measurable_snd)
    rw [lintegral_prod _ hm.aemeasurable]
    simp only [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one, ih]
    simp [Nat.cast_succ, add_mul, continuousMean]

end FifoFeedback
