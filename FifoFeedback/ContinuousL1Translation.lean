module

public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic.Linarith

@[expose] public section


/-! # An `L¹` modulus for translated service densities -/

namespace FifoFeedback

open MeasureTheory Set Filter
open scoped Topology ENNReal

noncomputable def continuousL1Translation (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ t, |f (t - s) - f t|

theorem continuousL1Translation_continuous (f : ℝ → ℝ) (hf : Integrable f) :
    Continuous (continuousL1Translation f) := by
  let g (s : ℝ) : C(ℝ, ℝ) := ⟨fun t => t - s, continuous_id.sub continuous_const⟩
  have hgm (s : ℝ) : MeasurePreserving (g s) volume volume := by
    simpa only [g, ContinuousMap.coe_mk, sub_eq_add_neg] using
      measurePreserving_add_right (volume : Measure ℝ) (-s)
  have hg : Continuous g := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_snd.sub continuous_fst
  let a (s : ℝ) : Lp ℝ 1 (volume : Measure ℝ) := Lp.compMeasurePreserving (g s) (hgm s) (hf.toL1 f)
  have ha : Continuous a :=
    continuous_const.compMeasurePreservingLp hg hgm ENNReal.one_ne_top
  have hi (s : ℝ) : Integrable (fun t => f (t - s)) :=
    (hgm s).integrable_comp_of_integrable hf
  have ha' (s : ℝ) : a s = (hi s).toL1 (fun t => f (t - s)) := rfl
  have hca : Continuous (fun s => ‖a s - hf.toL1 f‖) := (ha.sub continuous_const).norm
  convert hca using 1
  funext s
  have hm : AEStronglyMeasurable (fun t => |f (t - s) - f t|) (volume : Measure ℝ) :=
    ((hi s).sub hf).abs.aestronglyMeasurable
  rw [ha', ← Integrable.toL1_sub, Integrable.norm_toL1_eq_lintegral_norm, continuousL1Translation,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => abs_nonneg _) hm]
  rfl

@[simp] theorem continuousL1Translation_zero (f : ℝ → ℝ) : continuousL1Translation f 0 = 0 := by
  simp [continuousL1Translation]

noncomputable def continuousL1Modulus (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  sSup (continuousL1Translation f '' Icc 0 s)

theorem continuousL1Translation_le_modulus (f : ℝ → ℝ) (hf : Integrable f)
    {x s : ℝ} (hx : 0 ≤ x) (hxs : x ≤ s) :
    continuousL1Translation f x ≤ continuousL1Modulus f s :=
  le_csSup (isCompact_Icc.image (continuousL1Translation_continuous f hf)).bddAbove ⟨x, ⟨hx, hxs⟩, rfl⟩

theorem continuousL1Modulus_zero_limit (f : ℝ → ℝ) (hf : Integrable f) :
    Tendsto (continuousL1Modulus f) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hc := (continuousL1Translation_continuous f hf).tendsto 0
  rw [continuousL1Translation_zero] at hc
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (Metric.tendsto_nhds.mp hc (ε / 2) (half_pos hε))
  have hlim : Tendsto (fun x : ℝ => x) (𝓝[>] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  filter_upwards [hlim.eventually_lt_const hδ, self_mem_nhdsWithin] with s hs hs0
  have hs' : 0 ≤ s := (show 0 < s from hs0).le
  have hnonneg := continuousL1Translation_le_modulus f hf (show (0 : ℝ) ≤ 0 from le_rfl) hs'
  rw [continuousL1Translation_zero] at hnonneg
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  have hne : (continuousL1Translation f '' Icc 0 s).Nonempty :=
    ⟨0, ⟨0, ⟨le_rfl, hs'⟩, continuousL1Translation_zero f⟩⟩
  apply csSup_le hne
  rintro _ ⟨x, hx, rfl⟩
  have hmem : x ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
    exact hx.2.trans_lt hs
  have h : dist (continuousL1Translation f x) 0 < ε / 2 := hball hmem
  rw [Real.dist_eq, sub_zero] at h
  exact (le_abs_self _).trans h.le

end FifoFeedback
