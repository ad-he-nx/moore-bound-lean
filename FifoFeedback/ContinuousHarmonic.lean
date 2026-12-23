module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

set_option backward.privateInPublic true


/-! # Periods of bounded harmonic functions on the nonnegative real line -/

namespace FifoFeedback

open MeasureTheory Set Filter
open scoped NNReal Topology

private noncomputable def averageContinuous (ν : Measure ℝ≥0) (h : ℝ≥0 → ℝ) (w : ℝ≥0) : ℝ :=
  ∫ j, h (w + j) ∂ν

private theorem integrable_shift (ν : Measure ℝ≥0) [IsFiniteMeasure ν]
    {h : ℝ≥0 → ℝ} (hm : Measurable h) {C : ℝ} (hC : ∀ w, |h w| ≤ C) (w : ℝ≥0) :
    Integrable (fun j => h (w + j)) ν :=
  Integrable.of_bound (hm.comp (measurable_const.add measurable_id)).aestronglyMeasurable C
    (ae_of_all _ fun j => by simpa only [Real.norm_eq_abs] using hC (w + j))

private theorem measurable_averageContinuous (ν : Measure ℝ≥0) [IsFiniteMeasure ν]
    {h : ℝ≥0 → ℝ} (hm : Measurable h) : Measurable (averageContinuous ν h) := by
  have hf : StronglyMeasurable (fun z : ℝ≥0 × ℝ≥0 => h (z.1 + z.2)) :=
    (hm.comp (measurable_fst.add measurable_snd)).stronglyMeasurable
  exact hf.integral_prod_right'.measurable

private theorem averageContinuous_bounded (ν : Measure ℝ≥0) [IsProbabilityMeasure ν]
    {h : ℝ≥0 → ℝ} (hm : Measurable h) {C : ℝ} (hC : ∀ w, |h w| ≤ C) (w : ℝ≥0) :
    |averageContinuous ν h w| ≤ C := by
  apply abs_le.mpr
  have hi := integrable_shift ν hm hC w
  refine ⟨?_, ?_⟩
  · simpa [averageContinuous] using integral_mono (integrable_const (-C)) hi
      (fun j => (abs_le.mp (hC (w + j))).1)
  · simpa [averageContinuous] using integral_mono hi (integrable_const C)
      (fun j => (abs_le.mp (hC (w + j))).2)

private theorem averageContinuous_sq_le (ν : Measure ℝ≥0) [IsProbabilityMeasure ν]
    {h : ℝ≥0 → ℝ} (hm : Measurable h) {C : ℝ} (hC : ∀ w, |h w| ≤ C) (w : ℝ≥0) :
    (averageContinuous ν h w) ^ 2 ≤ averageContinuous ν (fun x => h x ^ 2) w := by
  let a := averageContinuous ν h w
  have hi := integrable_shift ν hm hC w
  have hs := integrable_shift ν (hm.pow_const 2)
    (fun x => show |h x ^ 2| ≤ C ^ 2 by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hC x) _) w
  have he : (∫ j, (h (w + j) - a) ^ 2 ∂ν) =
      averageContinuous ν (fun x => h x ^ 2) w - a ^ 2 := by
    have hterm : (fun j => (h (w + j) - a) ^ 2) =
        fun j => (h (w + j) ^ 2 - (2 * a) * h (w + j)) + a ^ 2 :=
      funext fun _ => by ring
    rw [hterm]
    have hadd := integral_add (hs.sub (hi.const_mul (2 * a))) (integrable_const (a ^ 2))
    simp only [Pi.sub_apply] at hadd
    rw [hadd, integral_sub hs (hi.const_mul (2 * a)), integral_const_mul, integral_const]
    simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
    change averageContinuous ν (fun x => h x ^ 2) w - 2 * a * a + a ^ 2 = _
    ring
  exact sub_nonneg.mp (he ▸ integral_nonneg (fun j => sq_nonneg (h (w + j) - a)))

/-- For each starting point, almost every increment of a bounded measurable
harmonic function is a period at that point. -/
theorem continuous_harmonic_period_ae (ν : Measure ℝ≥0) [IsProbabilityMeasure ν]
    {h : ℝ≥0 → ℝ} (hm : Measurable h) {C : ℝ} (hC : ∀ w, |h w| ≤ C)
    (hh : ∀ w, (∫ j, h (w + j) ∂ν) = h w) (w : ℝ≥0) :
    ∀ᵐ j ∂ν, h (w + j) = h w := by
  let g (w j : ℝ≥0) := (h (w + j) - h w) ^ 2
  let G (w : ℝ≥0) := ∫ j, g w j ∂ν
  let H (w : ℝ≥0) := h w ^ 2
  have hGm : Measurable G := by
    have hf : StronglyMeasurable (fun z : ℝ≥0 × ℝ≥0 => g z.1 z.2) :=
      (((hm.comp (measurable_fst.add measurable_snd)).sub (hm.comp measurable_fst)).pow_const 2).stronglyMeasurable
    exact hf.integral_prod_right'.measurable
  have hG0 (x : ℝ≥0) : 0 ≤ G x := integral_nonneg fun _ => sq_nonneg _
  have hgB (x j : ℝ≥0) : |g x j| ≤ (2 * C) ^ 2 := by
    change |(h (x + j) - h x) ^ 2| ≤ _
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    have hh' : |h (x + j) - h x| ≤ 2 * C := (abs_sub _ _).trans (by linarith [hC (x + j), hC x])
    exact pow_le_pow_left₀ (abs_nonneg _) hh' _
  have hgint (x : ℝ≥0) : Integrable (g x) ν := by
    have hm' : Measurable (g x) := by unfold g; fun_prop
    exact Integrable.of_bound hm'.aestronglyMeasurable ((2 * C) ^ 2)
      (ae_of_all _ fun j => by simpa only [Real.norm_eq_abs] using hgB x j)
  have hGB (x : ℝ≥0) : |G x| ≤ (2 * C) ^ 2 := by
    rw [abs_of_nonneg (hG0 x)]
    simpa [G] using integral_mono (hgint x)
      (integrable_const ((2 * C) ^ 2)) (fun j => (le_abs_self _).trans (hgB x j))
  have hHm : Measurable H := hm.pow_const 2
  have hHB (x : ℝ≥0) : |H x| ≤ C ^ 2 := by
    change |h x ^ 2| ≤ C ^ 2
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hC x) _
  have henergy (x : ℝ≥0) : H x + G x = averageContinuous ν H x := by
    have hi := integrable_shift ν hm hC x
    have hq := integrable_shift ν hHm hHB x
    have he : (fun j => g x j) = fun j => (H (x + j) - (2 * h x) * h (x + j)) + H x := by
      funext j
      dsimp [g, H]
      ring
    have heval : (∫ j, g x j ∂ν) = averageContinuous ν H x - (2 * h x) * h x + H x := by
      rw [he]
      have hadd := integral_add (hq.sub (hi.const_mul (2 * h x))) (integrable_const (H x))
      simp only [Pi.sub_apply] at hadd
      rw [hadd, integral_sub hq (hi.const_mul (2 * h x)), integral_const_mul, hh x, integral_const]
      simp [averageContinuous]
    rw [show G x = ∫ j, g x j ∂ν from rfl, heval]
    dsimp [H]; ring
  have hsub (x : ℝ≥0) : G x ≤ averageContinuous ν G x := by
    have hi (j : ℝ≥0) : (h (x + j) - h x) ^ 2 ≤ ∫ k, g (x + k) j ∂ν := by
      let u (t : ℝ≥0) := h (t + j) - h t
      have hu : Measurable u := (hm.comp (measurable_id.add measurable_const)).sub hm
      have huC (t : ℝ≥0) : |u t| ≤ 2 * C := (abs_sub _ _).trans (by linarith [hC (t + j), hC t])
      have hmean : averageContinuous ν u x = u x := by
        unfold averageContinuous u
        simp_rw [add_right_comm x _ j]
        rw [integral_sub (integrable_shift ν hm hC (x + j)) (integrable_shift ν hm hC x), hh, hh]
      have hsq := averageContinuous_sq_le ν hu huC x
      rw [hmean] at hsq
      exact hsq
    have hf : Integrable (fun z : ℝ≥0 × ℝ≥0 => g (x + z.1) z.2) (ν.prod ν) := by
      have hm' : Measurable (fun z : ℝ≥0 × ℝ≥0 => g (x + z.1) z.2) := by
        unfold g
        fun_prop
      exact Integrable.of_bound hm'.aestronglyMeasurable ((2 * C) ^ 2)
        (ae_of_all _ fun z => by simpa only [Real.norm_eq_abs] using hgB (x + z.1) z.2)
    calc
      G x ≤ ∫ j, ∫ k, g (x + k) j ∂ν ∂ν := integral_mono (hgint x) hf.integral_prod_right hi
      _ = averageContinuous ν G x := (integral_integral_swap hf).symm
  let V (n : ℕ) := (averageContinuous ν)^[n] H
  have hVstep (n : ℕ) : V (n + 1) = averageContinuous ν (V n) := Function.iterate_succ_apply' _ _ _
  have hV (n : ℕ) : Measurable (V n) ∧ ∀ x, |V n x| ≤ C ^ 2 := by
    induction n with
    | zero => exact ⟨hHm, hHB⟩
    | succ n ih =>
      rw [hVstep]
      exact ⟨measurable_averageContinuous ν ih.1, averageContinuous_bounded ν ih.1 ih.2⟩
  have hlower (n : ℕ) (x : ℝ≥0) : H x + (n : ℝ) * G x ≤ V n x := by
    induction n generalizing x with
    | zero => simp [V]
    | succ n ih =>
      have hmono := integral_mono
        ((integrable_shift ν hHm hHB x).add ((integrable_shift ν hGm hGB x).const_mul (n : ℝ)))
        (integrable_shift ν (hV n).1 (hV n).2 x) (fun j => ih (x + j))
      simp only [Pi.add_apply] at hmono
      rw [integral_add (integrable_shift ν hHm hHB x)
        ((integrable_shift ν hGm hGB x).const_mul (n : ℝ)), integral_const_mul] at hmono
      change averageContinuous ν H x + (n : ℝ) * averageContinuous ν G x ≤ averageContinuous ν (V n) x at hmono
      rw [← hVstep, ← henergy] at hmono
      have hdiff := mul_le_mul_of_nonneg_left (hsub x) (Nat.cast_nonneg (α := ℝ) n)
      push_cast
      linarith
  have hzero : G w = 0 := by
    by_contra hz
    have hpos := lt_of_le_of_ne (hG0 w) (Ne.symm hz)
    obtain ⟨n, hn⟩ := exists_nat_gt (C ^ 2 / G w)
    have hlarge := (div_lt_iff₀ hpos).mp hn
    have hu := (le_abs_self (V n w)).trans ((hV n).2 w)
    have hl := hlower n w
    have hH0 : 0 ≤ H w := sq_nonneg _
    linarith
  have hz := (integral_eq_zero_iff_of_nonneg (fun j => sq_nonneg (h (w + j) - h w)) (hgint w)).mp hzero
  filter_upwards [hz] with j hj
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hj)

/-- Right continuity promotes almost-everywhere periods at each point to
one full-measure set of increments that are periods everywhere. -/
theorem continuous_harmonic_periods_ae (ν : Measure ℝ≥0) [IsProbabilityMeasure ν]
    {h : ℝ≥0 → ℝ} (hm : Measurable h) {C : ℝ} (hC : ∀ w, |h w| ≤ C)
    (hh : ∀ w, (∫ j, h (w + j) ∂ν) = h w)
    (hright : ∀ w, ContinuousWithinAt h (Ici w) w) :
    ∀ᵐ j ∂ν, ∀ w, h (w + j) = h w := by
  let q (r : ℚ) := Real.toNNReal (r : ℝ)
  have ha : ∀ᵐ j ∂ν, ∀ r : ℚ, h (q r + j) = h (q r) :=
    ae_all_iff.mpr (fun r => continuous_harmonic_period_ae ν hm hC hh (q r))
  filter_upwards [ha] with j hj
  intro w
  obtain ⟨u, _, hu, hlim⟩ := Real.exists_seq_rat_strictAnti_tendsto (w : ℝ)
  have hge (n : ℕ) : w ≤ q (u n) := by
    have hle : (w : ℝ) ≤ (u n : ℝ) := (hu n).le
    change (w : ℝ) ≤ (q (u n) : ℝ)
    rw [Real.coe_toNNReal _ ((NNReal.coe_nonneg w).trans hle)]
    exact hle
  have hq : Tendsto (fun n => q (u n)) atTop (𝓝 w) := by
    simpa only [q, Function.comp_def, Real.toNNReal_coe] using
      (continuous_real_toNNReal.tendsto (w : ℝ)).comp hlim
  have hqj : Tendsto (fun n => q (u n) + j) atTop (𝓝 (w + j)) := hq.add tendsto_const_nhds
  have hlim₁ := (hright w).tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨hq, Eventually.of_forall hge⟩)
  have hlim₂ := (hright (w + j)).tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨hqj, Eventually.of_forall fun n => add_le_add_left (hge n) j⟩)
  exact tendsto_nhds_unique hlim₂ (hlim₁.congr (fun n => (hj (u n)).symm))

theorem continuous_harmonic_const_of_small_periods {h : ℝ≥0 → ℝ}
    (hright : ∀ w, ContinuousWithinAt h (Ici w) w)
    (hperiod : ∀ ε : ℝ≥0, 0 < ε → ∃ t : ℝ≥0, 0 < t ∧ t < ε ∧ ∀ w, h (w + t) = h w) :
    ∀ w, h w = h 0 := by
  intro w
  have hnear : ∀ ε : ℝ, 0 < ε → ∃ t : ℝ≥0, w ≤ t ∧ dist t w < ε ∧ h t = h 0 := by
    intro ε hε
    obtain ⟨p, hp, hpε, hper⟩ := hperiod ⟨ε, hε.le⟩ hε
    let n := ⌊w / p⌋₊ + 1
    let t := (n : ℝ≥0) * p
    have hw : w ≤ t := (div_le_iff₀ hp).mp (by
      change w / p ≤ ((⌊w / p⌋₊ + 1 : ℕ) : ℝ≥0)
      rw [Nat.cast_succ]
      exact (Nat.lt_floor_add_one (w / p)).le)
    have ht : t ≤ w + p := by
      have hf := Nat.floor_le (show (0 : ℝ≥0) ≤ w / p from zero_le)
      have hh := (le_div_iff₀ hp).mp hf
      dsimp [t, n]
      push_cast
      rw [add_mul, one_mul]
      exact add_le_add_left hh p
    refine ⟨t, hw, ?_, ?_⟩
    · change |(t : ℝ) - (w : ℝ)| < ε
      have hw' : (w : ℝ) ≤ t := hw
      have ht' : (t : ℝ) ≤ (w : ℝ) + (p : ℝ) := by exact_mod_cast ht
      rw [abs_of_nonneg (sub_nonneg.mpr hw')]
      exact (sub_le_iff_le_add.mpr (by linarith : (t : ℝ) ≤ (p : ℝ) + (w : ℝ))).trans_lt hpε
    · change h ((n : ℝ≥0) * p) = _
      induction n with
      | zero => simp
      | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, hper, ih]
  have hmem : w ∈ closure ({x | h x = h 0} ∩ Ici w) := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨t, ht, hd, he⟩ := hnear ε hε
    exact ⟨t, ⟨he, ht⟩, by simpa [dist_comm] using hd⟩
  have hh : ContinuousWithinAt h ({x | h x = h 0} ∩ Ici w) w := (hright w).mono inter_subset_right
  have : h w ∈ closure (h '' ({x | h x = h 0} ∩ Ici w)) := hh.mem_closure_image hmem
  apply mem_singleton_iff.mp
  exact closure_minimal (by rintro _ ⟨x, hx, rfl⟩; exact mem_singleton_iff.mpr hx.1)
    isClosed_singleton this

end FifoFeedback
