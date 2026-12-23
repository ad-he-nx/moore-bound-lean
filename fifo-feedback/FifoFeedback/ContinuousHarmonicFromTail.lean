module

public import FifoFeedback.ContinuousHarmonic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Slope

@[expose] public section


/-! # Harmonicity from a constant average of interval integrals -/

namespace FifoFeedback

open MeasureTheory Set Filter
open scoped NNReal Topology

private theorem tendsto_rightAverage (H : ℝ → ℝ) (hm : Measurable H) (x : ℝ)
    (hc : ContinuousWithinAt H (Ici x) x) :
    Tendsto (fun d : ℝ => (∫ y in x..x + d, H y) / d) (𝓝[>] (0 : ℝ)) (𝓝 (H x)) := by
  have hdiff : HasDerivWithinAt (fun z => ∫ y in x..z, H y) (H x) (Ici x) x :=
    intervalIntegral.integral_hasDerivWithinAt_right (t := Ioi x) (by simp [IntervalIntegrable])
      hm.stronglyMeasurable.stronglyMeasurableAtFilter (hc.mono Ioi_subset_Ici_self)
  have hslope := (hasDerivWithinAt_iff_tendsto_slope.mp hdiff)
  rw [show Ici x \ {x} = Ioi x by ext z; simp [lt_iff_le_and_ne]] at hslope
  have hplus : Tendsto (fun d : ℝ => x + d) (𝓝[>] (0 : ℝ)) (𝓝[>] x) := by
    apply tendsto_nhdsWithin_iff.mpr
    have h0 : Tendsto (fun d : ℝ => d) (𝓝[>] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
    refine ⟨by simpa only [add_zero] using (tendsto_const_nhds (x := x)).add h0, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with d hd
    exact lt_add_of_pos_right x hd
  simpa [Function.comp_def, slope_def_field] using hslope.comp hplus

/-- Right differentiation of the layer average gives harmonicity. The
integrability of the increment length makes the layer average well-defined. -/
theorem continuousHarmonic_of_constant_layerAverage (ν : Measure ℝ≥0) [IsProbabilityMeasure ν]
    (hν : Integrable (fun j : ℝ≥0 => (j : ℝ)) ν)
    (h : ℝ≥0 → ℝ) (hm : Measurable h) {C : ℝ} (hC : ∀ w, |h w| ≤ C)
    (hright : ∀ w, ContinuousWithinAt h (Ici w) w) (A : ℝ)
    (hconst : ∀ w : ℝ≥0,
      (∫ j : ℝ≥0, (∫ x in (w : ℝ)..(w : ℝ) + j, h x.toNNReal) ∂ν) = A) :
    ∀ w : ℝ≥0, (∫ j, h (w + j) ∂ν) = h w := by
  let H (t : ℝ) := h t.toNNReal
  have hHm : Measurable H := hm.comp continuous_real_toNNReal.measurable
  have hHC (t : ℝ) : ‖H t‖ ≤ C := hC _
  have hright' (x : ℝ) (hx : 0 ≤ x) : ContinuousWithinAt H (Ici x) x := by
    have hc : ContinuousWithinAt Real.toNNReal (Ici x) x := continuous_real_toNNReal.continuousWithinAt
    exact (hright x.toNNReal).comp hc (fun _ h => Real.toNNReal_le_toNNReal h)
  have hi (a b : ℝ) : IntervalIntegrable H volume a b := by
    apply intervalIntegrable_iff.mpr
    have hfin : IsFiniteMeasure ((volume : Measure ℝ).restrict (uIoc a b)) := by
      constructor
      rw [Measure.restrict_apply_univ]
      exact (measure_mono uIoc_subset_uIcc).trans_lt isCompact_uIcc.measure_lt_top
    exact Integrable.of_bound hHm.aestronglyMeasurable C (ae_of_all _ hHC)
  let G (t : ℝ) := ∫ y in 0..t, H y
  have hG : Continuous G := intervalIntegral.continuous_primitive hi 0
  have hsub (a b : ℝ) : (∫ y in a..b, H y) = G b - G a :=
    (intervalIntegral.integral_interval_sub_left (hi 0 b) (hi 0 a)).symm
  have hnorm (a b : ℝ) : ‖G b - G a‖ ≤ C * |b - a| := by
    rw [← hsub]
    exact intervalIntegral.norm_integral_le_of_norm_le_const (fun t _ => hHC t)
  let L (w : ℝ) (j : ℝ≥0) := G (w + j) - G w
  have hL (w : ℝ) : Integrable (L w) ν := by
    have hc : Continuous (L w) := (hG.comp (continuous_const.add NNReal.continuous_coe)).sub continuous_const
    apply (hν.const_mul C).mono' hc.aestronglyMeasurable
    apply ae_of_all
    intro j
    simpa only [L, add_sub_cancel_left, abs_of_nonneg (NNReal.coe_nonneg j)] using hnorm w (w + j)
  have hLconst (w : ℝ≥0) : (∫ j, L (w : ℝ) j ∂ν) = A := by
    simp only [L, ← hsub]
    exact hconst w
  intro w
  let B (d : ℝ) (j : ℝ≥0) := (L ((w : ℝ) + d) j - L (w : ℝ) j) / d
  have hB (d : ℝ) : Integrable (B d) ν :=
    ((hL ((w : ℝ) + d)).sub (hL (w : ℝ))).div_const d
  have heq (d : ℝ) (j : ℝ≥0) : B d j =
      (∫ t in (w : ℝ) + j..(w : ℝ) + j + d, H t) / d -
        (∫ t in (w : ℝ)..(w : ℝ) + d, H t) / d := by
    simp only [B, L, hsub, ← sub_div]
    congr 1
    rw [add_right_comm (w : ℝ) d (j : ℝ)]
    ring
  have hlim : ∀ᵐ j ∂ν, Tendsto (fun d => B d j) (𝓝[>] (0 : ℝ)) (𝓝 (h (w + j) - h w)) := by
    refine ae_of_all _ fun j => ?_
    rw [show (fun d => B d j) = _ from funext (fun d => heq d j)]
    have hw := tendsto_rightAverage H hHm (w : ℝ) (hright' _ w.property)
    have hwj := tendsto_rightAverage H hHm ((w : ℝ) + j) (hright' _ (by positivity))
    simpa only [H, ← NNReal.coe_add, Real.toNNReal_coe] using hwj.sub hw
  have hbnd : ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ᵐ j ∂ν, ‖B d j‖ ≤ 2 * C := by
    filter_upwards [self_mem_nhdsWithin] with d hd
    refine ae_of_all _ fun j => ?_
    have hd' : 0 < d := hd
    have hh (x : ℝ) : ‖(∫ t in x..x + d, H t) / d‖ ≤ C := by
      rw [norm_div, Real.norm_eq_abs d, abs_of_pos hd', div_le_iff₀ hd', hsub]
      have hj := hnorm x (x + d)
      rwa [add_sub_cancel_left, abs_of_pos hd'] at hj
    rw [heq]
    exact (norm_sub_le _ _).trans (by linarith [hh ((w : ℝ) + j), hh (w : ℝ)])
  have hcon := tendsto_integral_filter_of_dominated_convergence (μ := ν) (fun _ => 2 * C)
    (Eventually.of_forall fun d => (hB d).aestronglyMeasurable) hbnd (integrable_const _) hlim
  have hzero : ∀ᶠ d in 𝓝[>] (0 : ℝ), (∫ j, B d j ∂ν) = 0 := by
    filter_upwards [self_mem_nhdsWithin] with d hd
    let d' : ℝ≥0 := ⟨d, (show 0 < d from hd).le⟩
    have heq : (fun j => B d j) = (fun j => (L ((w + d' : ℝ≥0) : ℝ) j - L (w : ℝ) j) / d) := rfl
    rw [heq, integral_div, integral_sub (hL _) (hL _), hLconst (w + d'), hLconst w, sub_self, zero_div]
  have hzero' : (∫ j, h (w + j) - h w ∂ν) = 0 :=
    tendsto_nhds_unique hcon (tendsto_const_nhds.congr' (hzero.mono (fun _ h => h.symm)))
  have hh : Integrable (fun j => h (w + j)) ν :=
    Integrable.of_bound (hm.comp (measurable_const.add measurable_id)).aestronglyMeasurable C
      (ae_of_all _ fun _ => hC _)
  rw [integral_sub hh (integrable_const _), integral_const, probReal_univ, one_smul, sub_eq_zero] at hzero'
  exact hzero'

end FifoFeedback
