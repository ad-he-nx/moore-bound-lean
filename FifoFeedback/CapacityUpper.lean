module

public import FifoFeedback.Converse

@[expose] public section


/-! # The slotted full-feedback variational upper bound -/

namespace FifoFeedback

open Filter
open scoped ENNReal Topology

/-- Finite-rate form of the full-feedback converse. -/
theorem code_rate_bound {n M : ℕ} (c : Code n M) (p w : PMF ℕ)
    (hn : 0 < n) (hp : mean p ≠ ⊤) {m β rate : ℝ}
    (hm : 0 ≤ m) (hβ : 0 ≤ β) (hrate : 0 < rate)
    (hbudget : m + (mean p).toReal = 1 / rate)
    (hw : mean w ≤ ENNReal.ofReal m)
    (hopt : entropy (additiveOutput w p) = optimalOutputEntropy p m)
    (hline : ∀ x, 0 ≤ x → optimalOutputEntropy p x ≤ optimalOutputEntropy p m + β * (x - m))
    (hT : c.expectedTime p ≤ ENNReal.ofReal ((n : ℝ) / rate)) :
    (1 - (c.error p).toReal) * (rate * Real.log (M + 1) / n) ≤
      rate * (optimalOutputEntropy p m - entropy p) + 2 * rate / n := by
  have hD := c.information_deficit_bound p w hp hm hβ (by positivity) hw hopt hline hT
  rw [hbudget] at hD
  have hzero : (n : ℝ) / rate - (n : ℝ) * (1 / rate) = 0 := by ring
  rw [hzero, mul_zero, add_zero] at hD
  have h := (c.weak_fano p).trans ((le_self_add : c.messageInformation p ≤
    c.messageInformation p + blockDivergence (c.outputLaw p) (Code.referenceDepartures (additiveOutput w p) n)).trans hD)
  have hnonneg : 0 ≤ optimalOutputEntropy p m - entropy p := by
    have hh := (shift_divergence_le_of_support p w hp hm hw hopt hline 0).1
    simp only [Nat.cast_zero, zero_sub] at hh
    have hmul := mul_nonneg hβ hm
    nlinarith
  have hreal := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Nat.cast_nonneg n) hnonneg)).mp h
  have hscaled := mul_le_mul_of_nonneg_left hreal (show 0 ≤ rate / (n : ℝ) by positivity)
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  push_cast at hscaled
  field_simp [hn'] at hscaled ⊢
  linarith

theorem capacityAt_full_le_variational (p : PMF ℕ) (hp : mean p ≠ ⊤)
    {m rate : ℝ} (hm : 0 < m) (hrate : 0 < rate)
    (hbudget : m + (mean p).toReal = 1 / rate) :
    capacityAt p .full rate ≤ ENNReal.ofReal (rate * (optimalOutputEntropy p m - entropy p)) := by
  obtain ⟨w, hw, hopt⟩ := optimalOutputEntropy_attained p hp hm.le
  obtain ⟨β, hβ, hline⟩ := optimalOutputEntropy_supporting_slope p hp hm
  let U := rate * (optimalOutputEntropy p m - entropy p)
  have hU : 0 ≤ U := by
    apply mul_nonneg hrate.le
    have hh := (shift_divergence_le_of_support p w hp hm.le hw hopt hline 0).1
    simp only [Nat.cast_zero, zero_sub] at hh
    have hmβ := mul_nonneg hβ.le hm.le
    nlinarith
  refine iSup_le fun R => ENNReal.ofReal_le_ofReal ?_
  by_contra! hR
  let r : ℝ := (U + (R : ℝ)) / 2
  have hrU : U < r := by dsimp [r]; linarith
  have hr : 0 < r := hU.trans_lt hrU
  have hγ : 0 < (R : ℝ) - r := by dsimp [r]; linarith
  obtain ⟨ε, hε, hcodes⟩ := R.property ((R : ℝ) - r) hγ
  let δ : ℝ := (r - U) / (2 * r)
  have hδ : 0 < δ := div_pos (sub_pos.mpr hrU) (by positivity)
  have hδ1 : δ < 1 := by
    dsimp [δ]
    exact (div_lt_one (by positivity)).mpr (by linarith)
  have hεsmall := ENNReal.tendsto_nhds_zero.mp hε (ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr hδ)
  have htail := (tendsto_const_div_atTop_nhds_zero_nat (2 * rate)).eventually_lt_const
    (show (0 : ℝ) < (r - U) / 2 by linarith)
  obtain ⟨n, hεn, htailn, hn, M, c, hc, hcRate⟩ :=
    (hεsmall.and (htail.and ((eventually_gt_atTop (0 : ℕ)).and hcodes))).exists
  have herror : (c.error p).toReal ≤ δ := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hc.error.trans hεn)
    simpa only [ENNReal.toReal_ofReal hδ.le] using h
  have hrlt : r < rate * Real.log (M + 1) / (n : ℝ) := by linarith
  have hraw := code_rate_bound c p w hn hp hm.le hβ.le hrate hbudget hw hopt hline hc.time
  have hmul := mul_lt_mul_of_pos_left hrlt (sub_pos.mpr hδ1)
  have hcpos : 0 ≤ rate * Real.log (M + 1) / (n : ℝ) := hr.le.trans hrlt.le
  have hle := mul_le_mul_of_nonneg_right (show 1 - δ ≤ 1 - (c.error p).toReal by linarith) hcpos
  have hh := hmul.trans_le (hle.trans hraw)
  have heq : (1 - δ) * r = U + (r - U) / 2 := by
    dsimp [δ]
    field_simp [hr.ne']
    ring
  rw [heq] at hh
  change (2 * rate / (n : ℝ)) < (r - U) / 2 at htailn
  change U + (r - U) / 2 < U + 2 * rate / (n : ℝ) at hh
  linarith

/-- A uniform per-unit-time supporting bound gives an unrestricted
operational converse without fixing the packet rate of the codes. -/
theorem capacity_full_le_of_time_support (p q : PMF ℕ) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ w : ℕ, blockDivergence (shiftLaw p w) q ≤ ENNReal.ofReal b *
      ((w : ℝ≥0∞) + mean p)) :
    capacity p .full ≤ ENNReal.ofReal b := by
  refine iSup_le fun R => ENNReal.ofReal_le_ofReal ?_
  by_contra! hR
  let r : ℝ := (b + (R : ℝ)) / 2
  have hrb : b < r := by dsimp [r]; linarith
  have hr : 0 < r := hb.trans_lt hrb
  obtain ⟨T, ε, hT, hε, hcodes⟩ := R.property ((R : ℝ) - r) (by dsimp [r]; linarith)
  let δ : ℝ := (r - b) / (2 * r)
  have hδ : 0 < δ := div_pos (sub_pos.mpr hrb) (by positivity)
  have hδ1 : δ < 1 := by
    dsimp [δ]
    exact (div_lt_one (by positivity)).mpr (by linarith)
  have hεsmall := ENNReal.tendsto_nhds_zero.mp hε (ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr hδ)
  have hlarge : ∀ᶠ j in atTop, 4 / (r - b) < T j :=
    hT.eventually_gt_atTop _
  obtain ⟨j, hεj, hlargej, n, M, c, -, hT0, hc, hrCode⟩ :=
    (hεsmall.and (hlarge.and hcodes)).exists
  have herror : (c.error p).toReal ≤ δ := by
    have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hc.error.trans hεj)
    simpa only [ENNReal.toReal_ofReal hδ.le] using he
  have hD := c.departureDivergence_le_time p q h n
  rw [c.expectedLast_eq_time, ← c.information_add_output_deficit p q] at hD
  have hle : c.messageInformation p ≤ ENNReal.ofReal (b * T j) := by
    have hu := (le_self_add.trans hD).trans (mul_le_mul' (le_refl _) hc.time)
    rwa [← ENNReal.ofReal_mul hb] at hu
  have hreal := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hb hT0.le)).mp
    ((c.weak_fano p).trans hle)
  have hrCode' : r * T j < Real.log ((M + 1 : ℕ) : ℝ) := by
    apply (lt_div_iff₀ hT0).mp
    push_cast
    linarith
  have hlogpos : 0 ≤ Real.log ((M + 1 : ℕ) : ℝ) := (mul_nonneg hr.le hT0.le).trans hrCode'.le
  have hmul := mul_lt_mul_of_pos_left hrCode' (sub_pos.mpr hδ1)
  have hscale := mul_le_mul_of_nonneg_right (show 1 - δ ≤ 1 - (c.error p).toReal by linarith) hlogpos
  have hineq := hmul.trans_le hscale
  have heq : (1 - δ) * r = b + (r - b) / 2 := by
    dsimp [δ]
    field_simp [hr.ne']
    ring
  rw [← mul_assoc, heq] at hineq
  have hlarge' := (div_lt_iff₀ (sub_pos.mpr hrb)).mp hlargej
  nlinarith

theorem capacity_full_le_of_variational_support (p w : PMF ℕ) (hp : mean p ≠ ⊤)
    {m β : ℝ} (hm : 0 ≤ m) (hβ : 0 ≤ β)
    (hw : mean w ≤ ENNReal.ofReal m)
    (hopt : entropy (additiveOutput w p) = optimalOutputEntropy p m)
    (hline : ∀ x, 0 ≤ x → optimalOutputEntropy p x ≤ optimalOutputEntropy p m + β * (x - m))
    (hvalue : optimalOutputEntropy p m - entropy p = β * (m + (mean p).toReal)) :
    capacity p .full ≤ ENNReal.ofReal β := by
  apply capacity_full_le_of_time_support p (additiveOutput w p) hβ
  intro k
  have h := (shift_divergence_le_of_support p w hp hm hw hopt hline k).2
  have he : optimalOutputEntropy p m - entropy p + β * ((k : ℝ) - m) =
      β * ((k : ℝ) + (mean p).toReal) := by rw [hvalue]; ring
  rw [he, ENNReal.ofReal_mul hβ, ENNReal.ofReal_add (Nat.cast_nonneg _) ENNReal.toReal_nonneg,
    ENNReal.ofReal_natCast, ENNReal.ofReal_toReal hp] at h
  exact h

end FifoFeedback
