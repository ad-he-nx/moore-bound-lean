module

public import FifoFeedback.ContinuousHarmonic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Support

@[expose] public section


/-! # The bounded correction to an affine continuous entropy contact -/

namespace FifoFeedback

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

/-- A monotone log-density with an affine average under the service law
differs from the corresponding linear function by a bounded correction. -/
theorem continuousAffineContact_bounded (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (g : ℝ≥0 → ℝ) (hg : Monotone g) (H κ : ℝ) (hκ : 0 ≤ κ)
    (hS : Integrable (fun s : ℝ≥0 => (s : ℝ)) F) (hsmall : F (Iic 1) ≠ 0)
    (hi : ∀ w : ℝ≥0, Integrable (fun s => g (w + s)) F)
    (hcontact : ∀ w : ℝ≥0, (∫ s, g (w + s) ∂F) = H + κ * w) :
    ∃ C : ℝ, ∀ w : ℝ≥0, |g w - κ * w| ≤ C := by
  let h (w : ℝ≥0) := g w - κ * w
  let m := ∫ s : ℝ≥0, (s : ℝ) ∂F
  let α := (F (Iic 1)).toReal
  let low := (H - κ * m - (1 - α) * H) / α - κ
  have hα : 0 < α := ENNReal.toReal_pos hsmall (measure_ne_top _ _)
  have hupper (w : ℝ≥0) : h w ≤ H := by
    have hw := integral_mono (integrable_const (g w)) (hi w) (fun s => hg (le_self_add (a := w) (b := s)))
    rw [integral_const, probReal_univ, one_smul, hcontact] at hw
    exact sub_le_iff_le_add.mpr hw
  have hh (w : ℝ≥0) : Integrable (fun s => h (w + s)) F := by
    have hh' : Integrable (fun s : ℝ≥0 => (w : ℝ) + s) F := (integrable_const (w : ℝ)).add hS
    change Integrable (fun s => g (w + s) - κ * ((w : ℝ) + s)) F
    exact (hi w).sub (hh'.const_mul κ)
  have hmean (w : ℝ≥0) : (∫ s, h (w + s) ∂F) = H - κ * m := by
    have hh' : Integrable (fun s : ℝ≥0 => (w : ℝ) + s) F := (integrable_const (w : ℝ)).add hS
    simp only [h, NNReal.coe_add]
    rw [integral_sub (hi w) (hh'.const_mul κ), hcontact, integral_const_mul,
      integral_add (integrable_const (w : ℝ)) hS, integral_const, probReal_univ, one_smul]
    change H + κ * (w : ℝ) - κ * ((w : ℝ) + m) = H - κ * m
    ring
  have hlower (w : ℝ≥0) (hw : 1 ≤ w) : low ≤ h w := by
    let y := w - 1
    let A : Set ℝ≥0 := Iic 1
    have hA : MeasurableSet A := measurableSet_Iic
    have hy : y + 1 = w := tsub_add_cancel_of_le hw
    have hys (s : ℝ≥0) (hs : s ∈ A) : h (y + s) ≤ h w + κ := by
      have hle : y + s ≤ w := hy ▸ add_le_add_right hs y
      have hp := hg hle
      have hκs : 0 ≤ κ * (s : ℝ) := mul_nonneg hκ s.property
      have hy' : (y : ℝ) + 1 = (w : ℝ) := by exact_mod_cast hy
      simp only [h, NNReal.coe_add]
      linarith [congrArg (fun x : ℝ => κ * x) hy']
    let test (s : ℝ≥0) := A.indicator (fun _ => h w + κ) s + Aᶜ.indicator (fun _ => H) s
    have ht : Integrable test F := ((integrable_const _).indicator hA).add
      ((integrable_const _).indicator hA.compl)
    have hb := integral_mono (hh y) ht (fun s => by
      by_cases hs : s ∈ A
      · simp only [test, Set.indicator_of_mem hs, Set.indicator_of_notMem (show s ∉ Aᶜ from by simpa using hs),
          add_zero]
        exact hys s hs
      · simp only [test, Set.indicator_of_notMem hs, Set.indicator_of_mem (show s ∈ Aᶜ from hs), zero_add]
        exact hupper (y + s))
    have ha : F.real A = α := rfl
    have hac : F.real Aᶜ = 1 - α := by
      rw [measureReal_def, measure_compl hA (measure_ne_top _ _), measure_univ,
        ENNReal.toReal_sub_of_le (prob_le_one) ENNReal.one_ne_top, ENNReal.toReal_one]
    have htest : (∫ s, test s ∂F) = α * (h w + κ) + (1 - α) * H := by
      unfold test
      rw [integral_add ((integrable_const _).indicator hA) ((integrable_const _).indicator hA.compl),
        integral_indicator hA, integral_indicator hA.compl, setIntegral_const, setIntegral_const, ha, hac]
      rfl
    rw [hmean, htest] at hb
    have hb' : H - κ * m - (1 - α) * H ≤ (h w + κ) * α := by linarith
    exact sub_le_iff_le_add.mpr ((div_le_iff₀ hα).mpr hb')
  refine ⟨max |H| (max |low| |g 0 - κ|), fun w => abs_le.mpr ⟨?_, ?_⟩⟩
  · by_cases hw : 1 ≤ w
    · have hs : |low| ≤ max |H| (max |low| |g 0 - κ|) := (le_max_left _ _).trans (le_max_right _ _)
      exact (neg_le_neg hs).trans ((neg_abs_le low).trans (hlower w hw))
    · have hw' : (w : ℝ) ≤ 1 := by exact_mod_cast (le_of_lt (lt_of_not_ge hw))
      have hs : |g 0 - κ| ≤ max |H| (max |low| |g 0 - κ|) := (le_max_right _ _).trans (le_max_right _ _)
      refine (neg_le_neg hs).trans ((neg_abs_le _).trans ?_)
      exact sub_le_sub (hg (show 0 ≤ w from zero_le)) (mul_le_of_le_one_right hκ hw')
  · exact (hupper w).trans ((le_abs_self H).trans (le_max_left _ _))

/-- Affine entropy contact almost everywhere under an idle law with full
positive support extends to every nonnegative idle time. -/
theorem continuousAffineContact_of_ae_fullSupport (F W : Measure ℝ≥0)
    [IsProbabilityMeasure F] [IsProbabilityMeasure W]
    (hpF : ∀ᵐ s ∂F, 0 < s) (hW : ∀ t : ℝ≥0, 0 < t → t ∈ W.support)
    (g : ℝ≥0 → ℝ) (hg : MonotoneOn g (Ioi 0))
    (hright : ∀ w : ℝ≥0, 0 < w → ContinuousWithinAt g (Ici w) w)
    (hi : ∀ w : ℝ≥0, Integrable (fun s => g (w + s)) F)
    (H κ : ℝ) (hcontact : ∀ᵐ w : ℝ≥0 ∂W, (∫ s, g (w + s) ∂F) = H + κ * w) :
    (∀ w : ℝ≥0, (∫ s, g (w + s) ∂F) = H + κ * w) ∧ 0 ≤ κ := by
  let J (w : ℝ≥0) := ∫ s, g (w + s) ∂F
  have hJ (w : ℝ≥0) : ContinuousWithinAt J (Ici w) w := by
    have hself : Tendsto (fun v : ℝ≥0 => v) (𝓝[Ici w] w) (𝓝 w) := nhdsWithin_le_nhds
    have hlarge : w < w + 1 := lt_add_of_pos_right _ zero_lt_one
    have hdom : ∀ᶠ v in 𝓝[Ici w] w, ∀ᵐ s ∂F, ‖g (v + s)‖ ≤
        |g (w + s)| + |g (w + 1 + s)| := by
      filter_upwards [self_mem_nhdsWithin, hself.eventually_lt_const hlarge] with v hv hv'
      filter_upwards [hpF] with s hs
      have h₀ : (0 : ℝ≥0) < w + s := hs.trans_le le_add_self
      have h₁ : (0 : ℝ≥0) < v + s := hs.trans_le le_add_self
      have h₂ : (0 : ℝ≥0) < w + 1 + s := hs.trans_le le_add_self
      have hlow := hg h₀ h₁ (add_le_add_left (show w ≤ v from hv) s)
      have hup := hg h₁ h₂ (add_le_add_left hv'.le s)
      rw [Real.norm_eq_abs, abs_le]
      constructor
      · linarith [neg_abs_le (g (w + s)), abs_nonneg (g (w + 1 + s))]
      · linarith [le_abs_self (g (w + 1 + s)), abs_nonneg (g (w + s))]
    have hlim : ∀ᵐ s ∂F, Tendsto (fun v : ℝ≥0 => g (v + s)) (𝓝[Ici w] w) (𝓝 (g (w + s))) := by
      filter_upwards [hpF] with s hs
      apply (hright (w + s) (hs.trans_le le_add_self)).tendsto.comp
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨hself.add tendsto_const_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with v hv
      exact add_le_add_left (show w ≤ v from hv) s
    exact tendsto_integral_filter_of_dominated_convergence (μ := F) (fun s => |g (w + s)| + |g (w + 1 + s)|)
      (Eventually.of_forall fun v => (hi v).aestronglyMeasurable) hdom
      ((hi w).abs.add (hi (w + 1)).abs) hlim
  let L (w : ℝ≥0) := H + κ * (w : ℝ)
  let B : Set ℝ≥0 := {w | J w - L w = 0}
  have hB : ∀ᵐ w ∂W, w ∈ B := hcontact.mono fun _ h => sub_eq_zero.mpr h
  have ha (w : ℝ≥0) : J w = L w := by
    have hclosure : w ∈ closure (B ∩ Ici w) := by
      apply Metric.mem_closure_iff.mpr
      intro ε hε
      let d : ℝ≥0 := ⟨ε / 2, (half_pos hε).le⟩
      have hd : 0 < d := half_pos hε
      let mid : ℝ≥0 := w + d / 2
      have hm : mid ∈ Ioo w (w + d) := ⟨lt_add_of_pos_right _ (half_pos hd),
        add_lt_add_right (half_lt_self hd) w⟩
      have hk := (Measure.mem_support_iff_forall mid).mp (hW mid (lt_of_le_of_lt zero_le hm.1)) _
        (isOpen_Ioo.mem_nhds hm)
      obtain ⟨v, hv, hvB⟩ := ((frequently_ae_iff.mpr hk.ne').and_eventually hB).exists
      refine ⟨v, ⟨hvB, hv.1.le⟩, ?_⟩
      rw [dist_comm]
      change |(v : ℝ) - (w : ℝ)| < ε
      have h₀ : (w : ℝ) ≤ v := hv.1.le
      have h₁ : (v : ℝ) < (w : ℝ) + ε / 2 := by exact_mod_cast hv.2
      rw [abs_of_nonneg (sub_nonneg.mpr h₀)]
      linarith
    have hLc : Continuous L := continuous_const.add (continuous_const.mul NNReal.continuous_coe)
    have hJc : ContinuousWithinAt (fun v => J v - L v) (B ∩ Ici w) w :=
      ((hJ w).sub hLc.continuousWithinAt).mono inter_subset_right
    have hm : J w - L w ∈ closure ((fun v => J v - L v) '' (B ∩ Ici w)) :=
      hJc.mem_closure_image hclosure
    apply sub_eq_zero.mp
    apply mem_singleton_iff.mp
    exact closure_minimal (by rintro _ ⟨v, hv, rfl⟩; exact mem_singleton_iff.mpr hv.1)
      isClosed_singleton hm
  refine ⟨ha, ?_⟩
  have hle : J 0 ≤ J 1 := by
    apply integral_mono_ae (hi 0) (hi 1)
    filter_upwards [hpF] with s hs
    exact hg (by simpa using hs) (hs.trans_le le_add_self) (add_le_add_left zero_le s)
  rw [ha 0, ha 1] at hle
  simpa [L] using hle

end FifoFeedback
