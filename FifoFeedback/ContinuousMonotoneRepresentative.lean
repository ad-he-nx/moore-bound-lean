module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section


/-! # From integrated forward differences to a monotone density -/

namespace FifoFeedback

open MeasureTheory Set Filter Function
open scoped Topology

theorem right_differenceQuotient {G : ℝ → ℝ} {x c : ℝ} (h : HasDerivAt G c x) :
    Tendsto (fun s => (G (x + s) - G x) / s) (𝓝[>] (0 : ℝ)) (𝓝 c) := by
  have hs : Tendsto (fun s : ℝ => x + s) (𝓝[>] (0 : ℝ)) (𝓝[≠] x) := by
    apply tendsto_inf.mpr
    refine ⟨?_, tendsto_principal.mpr ?_⟩
    · have h0 : Tendsto (fun s : ℝ => s) (𝓝[>] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
      simpa only [add_zero] using (tendsto_const_nhds (x := x)).add h0
    · filter_upwards [self_mem_nhdsWithin] with s hs
      intro he
      change x + s = x at he
      exact (show 0 < s from hs).ne' (by linarith)
  have hh := (hasDerivAt_iff_tendsto_slope.mp h).comp hs
  simpa [Function.comp_def, slope_def_field] using hh

private theorem exists_mem_Ioo_of_ae {S : Set ℝ} (hS : ∀ᵐ t, t ∈ S) {a b : ℝ} (hab : a < b) :
    ∃ x ∈ S, x ∈ Ioo a b := by
  have hp : 0 < volume (Ioo a b) := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
  have hfreq : ∃ᶠ t in ae (volume : Measure ℝ), t ∈ Ioo a b := frequently_ae_iff.mpr hp.ne'
  obtain ⟨x, hx, ha⟩ := (hfreq.and_eventually hS).exists
  exact ⟨x, ha, hx⟩

/-- A vanishing upper bound on averaged forward differences gives a
right-continuous nonincreasing representative on the positive half line. -/
theorem continuousDensity_monotone_of_integrated_forward_bound (f : ℝ → ℝ)
    (hf : Integrable f) (err : ℝ → ℝ → ℝ → ℝ)
    (herr : ∀ a b : ℝ, 0 < a → a ≤ b → Tendsto (err a b) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hbound : ∀ a b : ℝ, 0 < a → a ≤ b → ∀ᶠ s in 𝓝[>] (0 : ℝ),
      ((∫ t in a..b, f (t + s) - f t) / s) ≤ err a b s) :
    ∃ u : ℝ → ℝ, AntitoneOn u (Ioi 0) ∧
      (∀ x : ℝ, 0 < x → ContinuousWithinAt u (Ici x) x) ∧
      u =ᵐ[volume.restrict (Ioi 0)] f := by
  let G (x : ℝ) := ∫ t in 0..x, f t
  let S : Set ℝ := {x | HasDerivAt G (f x) x}
  have hS : ∀ᵐ t, t ∈ S :=
    (LocallyIntegrable.ae_hasDerivAt_integral hf.locallyIntegrable).mono (fun _ h => h 0)
  have hsub (a b : ℝ) : (∫ t in a..b, f t) = G b - G a :=
    (intervalIntegral.integral_interval_sub_left (hf.intervalIntegrable (a := 0) (b := b))
      (hf.intervalIntegrable (a := 0) (b := a))).symm
  have hshift (s : ℝ) : Integrable (fun t => f (t + s)) :=
    (measurePreserving_add_right (volume : Measure ℝ) s).integrable_comp_of_integrable hf
  have hderiv (a : ℝ) (ha : a ∈ S) :
      Tendsto (fun s => (G (a + s) - G a) / s) (𝓝[>] (0 : ℝ)) (𝓝 (f a)) :=
    right_differenceQuotient ha
  have hmono (a b : ℝ) (ha : 0 < a) (hSa : a ∈ S) (hSb : b ∈ S) (hab : a ≤ b) : f b ≤ f a := by
    have hh := (hderiv b hSb).sub (hderiv a hSa)
    have he (s : ℝ) : ((∫ t in a..b, f (t + s) - f t) / s) =
        (G (b + s) - G b) / s - (G (a + s) - G a) / s := by
      rw [intervalIntegral.integral_sub ((hshift s).intervalIntegrable) hf.intervalIntegrable,
        intervalIntegral.integral_comp_add_right f s, hsub, hsub, ← sub_div]
      congr 1
      ring
    have hl := le_of_tendsto_of_tendsto hh (herr a b ha hab)
      ((hbound a b ha hab).mono fun s hs => by simpa only [he] using hs)
    exact sub_nonpos.mp hl
  let V (x : ℝ) := f '' (S ∩ Ioi x)
  let u (x : ℝ) := sSup (V x)
  have hne (x : ℝ) : (V x).Nonempty := by
    obtain ⟨z, hSz, hz⟩ := exists_mem_Ioo_of_ae hS (lt_add_of_pos_right x zero_lt_one)
    exact ⟨f z, ⟨z, ⟨hSz, hz.1⟩, rfl⟩⟩
  have hbdd (x : ℝ) (hx : 0 < x) : BddAbove (V x) := by
    obtain ⟨a, hSa, ha⟩ := exists_mem_Ioo_of_ae hS hx
    refine ⟨f a, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact hmono a z ha.1 hSa hz.1 (ha.2.trans hz.2).le
  have hU : AntitoneOn u (Ioi 0) := by
    intro x hx y hy hxy
    exact csSup_le (hne y) (fun _ hz => le_csSup (hbdd x hx)
      (by obtain ⟨z, hz, rfl⟩ := hz; exact ⟨z, ⟨hz.1, hxy.trans_lt hz.2⟩, rfl⟩))
  refine ⟨u, hU, ?_, ?_⟩
  · intro x hx
    apply Metric.continuousWithinAt_iff.mpr
    intro ε hε
    have hlt : u x - ε < sSup (V x) := by change u x - ε < u x; linarith
    obtain ⟨v, hv, hvlt⟩ := exists_lt_of_lt_csSup (hne x) hlt
    obtain ⟨z, hz, rfl⟩ := hv
    refine ⟨z - x, sub_pos.mpr hz.2, ?_⟩
    intro y hy hdist
    have hy' : 0 < y := hx.trans_le hy
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hy)] at hdist
    have hyz : y < z := by linarith
    have hu' : f z ≤ u y := le_csSup (hbdd y hy') ⟨z, ⟨hz.1, hyz⟩, rfl⟩
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hU hx hy' hy))]
    linarith
  · apply (ae_restrict_iff' measurableSet_Ioi).mpr
    filter_upwards [hS] with x hx hxp
    have hle : u x ≤ f x := by
      apply csSup_le (hne x)
      rintro _ ⟨z, hz, rfl⟩
      exact hmono x z hxp hx hz.1 hz.2.le
    apply le_antisymm hle
    apply le_of_tendsto (hderiv x hx)
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hspos : 0 < s := hs
    have hcomp : ∀ᵐ z ∂(volume.restrict (Ioc x (x + s))), f z ≤ u x := by
      filter_upwards [ae_mono Measure.restrict_le_self hS, ae_restrict_mem measurableSet_Ioc] with z hz hz'
      exact le_csSup (hbdd x hxp) ⟨z, ⟨hz, hz'.1⟩, rfl⟩
    rw [restrict_Ioc_eq_restrict_Icc] at hcomp
    have hle' : (∫ t in x..x + s, f t) ≤ (∫ t in x..x + s, u x) :=
      intervalIntegral.integral_mono_ae_restrict (le_add_of_nonneg_right hspos.le)
        hf.intervalIntegrable (intervalIntegrable_const) hcomp
    rw [hsub, intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul] at hle'
    exact (div_le_iff₀ hspos).mpr (hle'.trans_eq (mul_comm _ _))

end FifoFeedback
