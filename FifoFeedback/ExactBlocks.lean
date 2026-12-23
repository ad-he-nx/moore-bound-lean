module

public import FifoFeedback.BlockLimit

@[expose] public section


/-! # Capacity equality forces exact realizations at every block length -/

namespace FifoFeedback

open Filter
open scoped ENNReal Topology

private theorem rate_below_capacity_achievable {p : PMF ℕ} {rate r : ℝ}
    (_hr : 0 ≤ r) (h : ENNReal.ofReal r < capacityAt p .none rate) :
    AchievableAt p .none rate r := by
  obtain ⟨R, hR⟩ := lt_iSup_iff.mp h
  have hrr : r < (R : ℝ) := by
    by_contra! hn
    exact (not_le_of_gt hR) (ENNReal.ofReal_le_ofReal hn)
  intro γ hγ
  obtain ⟨ε, hε, hcodes⟩ := R.property γ hγ
  refine ⟨ε, hε, hcodes.mono ?_⟩
  rintro n ⟨M, c, hc, hcr⟩
  exact ⟨M, c, hc, by linarith⟩

/-- If no-feedback capacity reaches the single-letter full-feedback upper
bound, every normalized optimal output block has an exact realization. -/
theorem exact_blocks_of_capacityAt_eq_upper (p w : PMF ℕ) (hp : mean p ≠ ⊤)
    {m rate β : ℝ} (hm : 0 < m) (hrate : 0 < rate) (hβ : 0 ≤ β)
    (hbudget : m + (mean p).toReal = 1 / rate)
    (hw : mean w ≤ ENNReal.ofReal m)
    (hopt : entropy (additiveOutput w p) = optimalOutputEntropy p m)
    (hline : ∀ x, 0 ≤ x → optimalOutputEntropy p x ≤ optimalOutputEntropy p m + β * (x - m))
    (hU : 0 < optimalOutputEntropy p m - entropy p)
    (hcap : capacityAt p .none rate =
      ENNReal.ofReal (rate * (optimalOutputEntropy p m - entropy p))) :
    ∀ k : ℕ, ∃ α : PMF (Block k), Ordered α ∧
      gapOutput (normalizeService p) α =
        iidBlock ((additiveOutput w p).map (fun y => y - serviceFloor p)) k := by
  let U := optimalOutputEntropy p m - entropy p
  let q := additiveOutput w p
  intro k
  by_cases hk : k = 0
  · subst k
    let a : Block 0 := Fin.elim0
    refine ⟨PMF.pure a, fun x _ i => Fin.elim0 i, ?_⟩
    ext x
    have h (P : PMF (Block 0)) : P x = 1 := (P.apply_eq_one_iff x).mpr (by
      ext y
      simp only [Set.mem_singleton_iff]
      exact ⟨fun _ => Subsingleton.elim _ _, fun h => h ▸ by
        obtain ⟨z, hz⟩ := P.support_nonempty
        simpa only [Subsingleton.elim z x] using hz⟩)
    rw [h, h]
  have hk0 : 0 < k := Nat.pos_of_ne_zero hk
  have hsmall (δ : ℝ) (hδ : 0 < δ) :
      ∃ α : PMF (Block k), Ordered α ∧
        blockDivergence (gapOutput (normalizeService p) α)
          (iidBlock (q.map (fun y => y - serviceFloor p)) k) < ENNReal.ofReal δ := by
    let ε := min (1 / 2 : ℝ) (δ / (8 * (k : ℝ) * (U + 1)))
    have hε : 0 < ε := by dsimp [ε]; positivity
    have hε1 : ε ≤ 1 / 2 := min_le_left _ _
    have hεscale : ε * (U + 1) ≤ δ / (8 * (k : ℝ)) := by
      have hpos : 0 < 8 * (k : ℝ) * (U + 1) := by positivity
      have h := (le_div_iff₀ hpos).mp (min_le_right (1 / 2 : ℝ) (δ / (8 * (k : ℝ) * (U + 1))))
      apply (le_div_iff₀ (show 0 < 8 * (k : ℝ) by positivity)).mpr
      dsimp [ε]
      nlinarith
    let r := (1 - ε) * U
    have hr0 : 0 < r := mul_pos (by linarith) hU
    have hrU : r < U := by
      dsimp [r]
      nlinarith [mul_pos hε hU]
    let R := (rate * r + rate * U) / 2
    have hR : 0 < R := by dsimp [R]; positivity
    have hR₁ : rate * r < R := by
      dsimp [R]
      linarith [mul_lt_mul_of_pos_left hrU hrate]
    have hR₂ : R < rate * U := by
      dsimp [R]
      linarith [mul_lt_mul_of_pos_left hrU hrate]
    have hAch := rate_below_capacity_achievable hR.le (by
      rw [hcap]
      exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos hrate hU)).mpr hR₂)
    obtain ⟨e, he, hcodes⟩ := hAch (R - rate * r) (sub_pos.mpr hR₁)
    have hevent := ENNReal.tendsto_nhds_zero.mp he (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)
    let K : ℝ := max (2 * (k : ℝ)) (8 * (k : ℝ) / δ)
    obtain ⟨N, hN⟩ := exists_nat_gt K
    obtain ⟨n, hen, hn, M, c, hc, hcr⟩ :=
      (hevent.and ((eventually_ge_atTop N).and hcodes)).exists
    have hnK : K < (n : ℝ) := hN.trans_le (by exact_mod_cast hn)
    have hn2k : 2 * (k : ℝ) < n := (le_max_left _ _).trans_lt hnK
    have hn0 : 0 < (n : ℝ) := (show 0 ≤ 2 * (k : ℝ) by positivity).trans_lt hn2k
    have hnr : (n : ℝ) * r ≤ Real.log (M + 1 : ℝ) := by
      have h : rate * r < rate * Real.log (M + 1 : ℝ) / n := by linarith
      have hh := (lt_div_iff₀ hn0).mp h
      apply le_of_lt
      exact lt_of_mul_lt_mul_left (by nlinarith : rate * ((n : ℝ) * r) < rate * Real.log (M + 1 : ℝ)) hrate.le
    have herr : (c.error p).toReal ≤ ε := by
      have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hc.error.trans hen)
      simpa only [ENNReal.toReal_ofReal hε.le] using hh
    have hD := c.gapDivergence_bound p w hp hm.le hβ hrate hr0.le hε.le (by linarith)
      herr hbudget hw hopt hline hc.time hnr
    have hquot : (n : ℝ) / (2 * (k : ℝ)) ≤ (n / k : ℕ) := by
      have hn' : 2 * k ≤ n := by exact_mod_cast hn2k.le
      have hmod : n % k < k := Nat.mod_lt n hk0
      have hd := Nat.div_add_mod' n k
      have hd' : ((n / k : ℕ) : ℝ) * (k : ℝ) + (n % k : ℕ) = (n : ℝ) := by exact_mod_cast hd
      have hmod' : ((n % k : ℕ) : ℝ) < (k : ℝ) := by exact_mod_cast hmod
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith
    have hdef : U - (1 - ε) * r ≤ δ / (4 * (k : ℝ)) := by
      have ha : ε * U ≤ ε * (U + 1) := by nlinarith
      have hb : 0 ≤ ε ^ 2 * U := by positivity
      dsimp [r]
      have heq : δ / (4 * (k : ℝ)) = 2 * (δ / (8 * (k : ℝ))) := by ring
      rw [heq]
      nlinarith
    have h2 : 2 < (n : ℝ) * (δ / (4 * (k : ℝ))) := by
      have h := (le_max_right _ _).trans_lt hnK
      have hh := (div_lt_iff₀ hδ).mp h
      rw [← mul_div_assoc]
      apply (lt_div_iff₀ (show 0 < 4 * (k : ℝ) by positivity)).mpr
      nlinarith
    have hstrict : (n : ℝ) * (U - (1 - ε) * r) + 2 < ((n / k : ℕ) : ℝ) * δ := by
      have h := mul_le_mul_of_nonneg_left hdef hn0.le
      have h' := mul_le_mul_of_nonneg_right hquot hδ.le
      have heq : (n : ℝ) / (2 * (k : ℝ)) * δ = 2 * ((n : ℝ) * (δ / (4 * (k : ℝ)))) := by ring
      rw [heq] at h'
      linarith
    have hprod : ENNReal.ofReal (((n / k : ℕ) : ℝ) * δ) =
        ((n / k : ℕ) : ℝ≥0∞) * ENNReal.ofReal δ := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    have hpos : 0 < ((n / k : ℕ) : ℝ) * δ :=
      mul_pos ((div_pos hn0 (by positivity)).trans_le hquot) hδ
    have hD' := hD.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hpos).mpr hstrict)
    rw [hprod] at hD'
    exact exists_normalized_short_block c p q hc.permitted hc.strictArrivals hD'
  have hseq (j : ℕ) := hsmall (1 / ((j : ℝ) + 1)) (by positivity)
  choose α hα hαout using hseq
  have hδ : Tendsto (fun j : ℕ => ENNReal.ofReal (1 / ((j : ℝ) + 1))) atTop (𝓝 0) := by
    have h := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 1)
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp h
  have hconv := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hδ
    (fun _ => zero_le) (fun j => (hαout j).le)
  exact exists_gapOutput_of_vanishing_divergence (normalizeService_zero_ne_zero p) hα hconv

end FifoFeedback
