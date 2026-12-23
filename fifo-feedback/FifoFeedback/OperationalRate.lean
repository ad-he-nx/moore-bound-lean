module

public import FifoFeedback.AdditiveCoding
public import FifoFeedback.OptimizeRate
public import FifoFeedback.ExactBlocks

@[expose] public section


/-! # Relating fixed-rate and unrestricted capacity -/

namespace FifoFeedback

open Filter
open scoped ENNReal Topology

theorem achievable_of_achievableAt (p : PMF ℕ) (fb : Feedback) {rate R : ℝ}
    (hrate : 0 < rate) (h : AchievableAt p fb rate R) : Achievable p fb R := by
  intro γ hγ
  obtain ⟨ε, hε, hcode⟩ := h γ hγ
  let T (n : ℕ) : ℝ := n / rate
  have hT : Tendsto T atTop atTop := by
    apply tendsto_atTop.2
    intro x
    obtain ⟨N, hN⟩ := exists_nat_gt (x * rate)
    filter_upwards [eventually_ge_atTop N] with n hn
    exact (le_div_iff₀ hrate).mpr (hN.le.trans (by exact_mod_cast hn))
  refine ⟨T, ε, hT, hε, ?_⟩
  filter_upwards [hcode, eventually_gt_atTop (0 : ℕ)] with n hcn hn
  obtain ⟨M, c, hc, hcr⟩ := hcn
  refine ⟨n, M, c, hn, div_pos (by exact_mod_cast hn) hrate, hc, ?_⟩
  simpa only [T, div_div_eq_mul_div, mul_comm] using hcr

theorem capacityAt_le_capacity (p : PMF ℕ) (fb : Feedback) {rate : ℝ}
    (hrate : 0 < rate) : capacityAt p fb rate ≤ capacity p fb := by
  refine iSup_le fun R => ?_
  exact le_iSup (fun S : {S : ℝ // Achievable p fb S} =>
    ENNReal.ofReal (S : ℝ)) ⟨R, achievable_of_achievableAt p fb hrate R.property⟩

theorem mean_toReal_pos_of_zero_mass (p : PMF ℕ) (hp0 : p 0 = 0) (hp : mean p ≠ ⊤) :
    0 < (mean p).toReal := by
  apply ENNReal.toReal_pos _ hp
  intro h
  rw [(mean_eq_zero_iff_pure p).mp h, PMF.pure_apply_self] at hp0
  exact one_ne_zero hp0

theorem capacity_full_eq_at_maximizing_budget (p : PMF ℕ) (hp0 : p 0 = 0) (hp : mean p ≠ ⊤) :
    ∃ m β : ℝ, 0 < m ∧ 0 < β ∧
      capacity p .full = ENNReal.ofReal β ∧
      optimalOutputEntropy p m - entropy p = β * (m + (mean p).toReal) ∧
      (∀ x, 0 ≤ x → optimalOutputEntropy p x ≤ optimalOutputEntropy p m + β * (x - m)) := by
  have hs := mean_toReal_pos_of_zero_mass p hp0 hp
  obtain ⟨m, β, hm, hβ, hv, hline⟩ := optimalOutputEntropy_rate_attains p hp hs
  obtain ⟨w, hw, hopt⟩ := optimalOutputEntropy_attained p hp hm.le
  let b := m + (mean p).toReal
  have hb : 0 < b := add_pos hm hs
  let rate := 1 / b
  have hr : 0 < rate := one_div_pos.mpr hb
  have hbudget : m + (mean p).toReal = 1 / rate := by
    change b = 1 / (1 / b)
    simp
  have hc := capacityAt_full_eq_variational p hp hp0 hm hr hbudget
  rw [hv, show rate * (β * (m + (mean p).toReal)) = β by
    change (1 / b) * (β * b) = β
    rw [mul_comm β b, ← mul_assoc, one_div, inv_mul_cancel₀ hb.ne', one_mul]] at hc
  exact ⟨m, β, hm, hβ, le_antisymm
    (capacity_full_le_of_variational_support p w hp hm.le hβ.le hw hopt hline hv)
    (hc ▸ capacityAt_le_capacity p .full hr), hv, hline⟩

/-- At positive operational rates an expected time budget cannot grow
arbitrarily fast relative to the number of packets. -/
private theorem packet_rate_lower_bound (p : PMF ℕ) (hp : mean p ≠ ⊤)
    {β : ℝ} (hβ : 0 < β) :
    ∃ A > 0, ∀ {n M : ℕ} (c : Code n M) {T : ℝ}, 0 < T →
      c.expectedTime p ≤ ENNReal.ofReal T →
      (c.error p).toReal ≤ 1 / 4 →
      (3 * β / 4) * T ≤ Real.log (M + 1 : ℝ) →
      16 / β ≤ T → (β / (8 * A)) * T ≤ (n : ℝ) := by
  obtain ⟨m, b, hm, hb, hbβ, hline⟩ :=
    exists_small_optimalOutputEntropy_slope p hp (show 0 < β / 4 by positivity)
  obtain ⟨w, hw, hopt⟩ := optimalOutputEntropy_attained p hp hm.le
  let U := optimalOutputEntropy p m - entropy p
  let A := U + 1
  have hU := optimalOutputEntropy_gain_pos p hp hm
  have hA : 0 < A := by dsimp [A, U]; linarith
  refine ⟨A, hA, ?_⟩
  intro n M c T hT htime herr hlog hlarge
  let B := (n : ℝ) * A + b * T
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hbound := c.information_deficit_bound p w hp hm.le hb.le hT.le hw hopt hline htime
  have hinfo : c.messageInformation p ≤ ENNReal.ofReal B := by
    refine le_self_add.trans (hbound.trans (ENNReal.ofReal_le_ofReal ?_))
    have hm' : 0 ≤ b * ((n : ℝ) * (m + (mean p).toReal)) := by positivity
    dsimp [B, A, U]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hFano := (c.weak_fano p).trans hinfo
  have hreal := (ENNReal.ofReal_le_ofReal_iff hB).mp hFano
  push_cast at hreal
  have hL0 : 0 ≤ Real.log (M + 1 : ℝ) := (by positivity : 0 ≤ (3 * β / 4) * T).trans hlog
  have hscale₁ := mul_le_mul_of_nonneg_left hlog (by norm_num : (0 : ℝ) ≤ 3 / 4)
  have hscale₂ := mul_le_mul_of_nonneg_right
    (show 3 / 4 ≤ 1 - (c.error p).toReal by linarith) hL0
  have hbT := mul_le_mul_of_nonneg_right hbβ hT.le
  have hlarge' := (div_le_iff₀ hβ).mp hlarge
  have hres : (β / 8) * T ≤ (n : ℝ) * A := by
    dsimp [B] at hreal
    linarith [hscale₁.trans hscale₂]
  rw [show (β / (8 * A)) * T = ((β / 8) * T) / A by ring]
  exact (div_le_iff₀ hA).mpr hres

/-- Equality at the optimized rate forces the same exact blocks as fixed-rate
equality, using the maximizing supporting line and a lower packet-rate bound. -/
theorem exact_blocks_of_capacity_eq_upper (p w : PMF ℕ) (hp : mean p ≠ ⊤)
    {m β : ℝ} (hm : 0 < m) (hβ : 0 < β)
    (hw : mean w ≤ ENNReal.ofReal m)
    (hopt : entropy (additiveOutput w p) = optimalOutputEntropy p m)
    (hline : ∀ x, 0 ≤ x → optimalOutputEntropy p x ≤ optimalOutputEntropy p m + β * (x - m))
    (hvalue : optimalOutputEntropy p m - entropy p = β * (m + (mean p).toReal))
    (hcap : capacity p .none = ENNReal.ofReal β) :
    ∀ k : ℕ, ∃ α : PMF (Block k), Ordered α ∧
      gapOutput (normalizeService p) α =
        iidBlock ((additiveOutput w p).map (fun y => y - serviceFloor p)) k := by
  let q := additiveOutput w p
  intro k
  by_cases hk : k = 0
  · subst k
    let a : Block 0 := Fin.elim0
    refine ⟨PMF.pure a, fun _ _ i => Fin.elim0 i, ?_⟩
    ext x
    have only (P : PMF (Block 0)) : P x = 1 := (P.apply_eq_one_iff x).mpr (by
      ext y
      simp only [Set.mem_singleton_iff]
      exact ⟨fun _ => Subsingleton.elim _ _, fun h => h ▸ by
        obtain ⟨z, hz⟩ := P.support_nonempty
        simpa only [Subsingleton.elim z x] using hz⟩)
    rw [only, only]
  have hk0 : 0 < k := Nat.pos_of_ne_zero hk
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk0
  obtain ⟨A, hA, hpacket⟩ := packet_rate_lower_bound p hp hβ
  let η := β / (8 * A)
  have hη : 0 < η := by dsimp [η]; positivity
  have hsmall (δ : ℝ) (hδ : 0 < δ) :
      ∃ α : PMF (Block k), Ordered α ∧
        blockDivergence (gapOutput (normalizeService p) α)
          (iidBlock (q.map (fun y => y - serviceFloor p)) k) < ENNReal.ofReal δ := by
    let e := min (1 / 8 : ℝ) (δ * η / (16 * (k : ℝ) * β))
    have he : 0 < e := by dsimp [e]; positivity
    have hemax : e ≤ 1 / 8 := min_le_left _ _
    have hscale : 2 * e * β ≤ δ * η / (8 * (k : ℝ)) := by
      have hpos : 0 < 16 * (k : ℝ) * β := by positivity
      have hs := (le_div_iff₀ hpos).mp
        (min_le_right (1 / 8 : ℝ) (δ * η / (16 * (k : ℝ) * β)))
      apply (le_div_iff₀ (show 0 < 8 * (k : ℝ) by positivity)).mpr
      dsimp [e]
      nlinarith
    let r := (1 - e) * β
    have hr : 0 < r := mul_pos (by linarith) hβ
    have hrβ : r < β := by dsimp [r]; nlinarith [mul_pos he hβ]
    have hrmin : 3 * β / 4 ≤ r := by dsimp [r]; nlinarith
    obtain ⟨R, hR⟩ := lt_iSup_iff.mp (show ENNReal.ofReal r < capacity p .none by
      rw [hcap]
      exact (ENNReal.ofReal_lt_ofReal_iff hβ).mpr hrβ)
    have hrr : r < (R : ℝ) := by
      by_contra! hn
      exact (not_le_of_gt hR) (ENNReal.ofReal_le_ofReal hn)
    obtain ⟨T, ε, hT, hε, hcodes⟩ := R.property ((R : ℝ) - r) (sub_pos.mpr hrr)
    have hne := ENNReal.tendsto_nhds_zero.mp hε _ (ENNReal.ofReal_pos.mpr he)
    let L := max (16 / β) (max (2 * (k : ℝ) / η) (8 * (k : ℝ) / (δ * η)))
    obtain ⟨j, hεj, hLj, n, M, c, hn, hT0, hc, hlog⟩ :=
      (hne.and ((hT.eventually_gt_atTop L).and hcodes)).exists
    have herr := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hc.error.trans hεj)
    rw [ENNReal.toReal_ofReal he.le] at herr
    have hlog' : r * T j ≤ Real.log (M + 1 : ℝ) := by
      apply (le_div_iff₀ hT0).mp
      linarith
    have hnr : η * T j ≤ (n : ℝ) := hpacket c hT0 hc.time
      (herr.trans (hemax.trans (by norm_num))) ((mul_le_mul_of_nonneg_right hrmin hT0.le).trans hlog')
      ((le_max_left _ _).trans hLj.le)
    have hD := c.information_deficit_bound p w hp hm.le hβ.le hT0.le hw hopt hline hc.time
    rw [hvalue, show (n : ℝ) * (β * (m + (mean p).toReal)) +
      β * (T j - (n : ℝ) * (m + (mean p).toReal)) = β * T j by ring] at hD
    have hd := c.gapDivergence_le_of_information_bound p q
      (mul_nonneg hβ.le hT0.le) (mul_nonneg hr.le hT0.le)
      (hemax.trans (by norm_num)) herr hlog' hD
    have h2k : 2 * (k : ℝ) ≤ n :=
      ((div_le_iff₀ hη).mp ((le_max_left _ _).trans ((le_max_right _ _).trans hLj.le))).trans
        (by simpa only [mul_comm] using hnr)
    have hquot : (n : ℝ) / (2 * (k : ℝ)) ≤ (n / k : ℕ) := by
      have hrem : (n % k : ℕ) < k := Nat.mod_lt n hk0
      have hadd : ((n / k : ℕ) : ℝ) * (k : ℝ) + (n % k : ℕ) = (n : ℝ) := by
        exact_mod_cast Nat.div_add_mod' n k
      have hrem' : ((n % k : ℕ) : ℝ) < (k : ℝ) := by exact_mod_cast hrem
      exact (div_le_iff₀ (by positivity)).mpr (by nlinarith)
    have htail : 2 < δ * ((n : ℝ) / (4 * (k : ℝ))) := by
      rw [← mul_div_assoc]
      have ht : 8 * (k : ℝ) < δ * (η * T j) := by
        have hc0 : 0 < δ * η := mul_pos hδ hη
        have heq := (div_lt_iff₀ hc0).mp
          ((le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt hLj))
        nlinarith only [heq]
      apply (lt_div_iff₀ (show 0 < 4 * (k : ℝ) by positivity)).mpr
      have hh := mul_le_mul_of_nonneg_left hnr hδ.le
      linarith only [ht.trans_le hh]
    have hdef : β * T j - (1 - e) * (r * T j) ≤ δ * ((n : ℝ) / (4 * (k : ℝ))) := by
      have hcoef : β - (1 - e) * r ≤ 2 * e * β := by
        dsimp [r]
        nlinarith [mul_nonneg (sq_nonneg e) hβ.le]
      have hbound₁ := mul_le_mul_of_nonneg_right (hcoef.trans hscale) hT0.le
      have hbound₂ := mul_le_mul_of_nonneg_left hnr
        (show 0 ≤ δ / (8 * (k : ℝ)) by positivity)
      calc
        _ = (β - (1 - e) * r) * T j := by ring
        _ ≤ δ * η / (8 * (k : ℝ)) * T j := hbound₁
        _ = (δ / (8 * (k : ℝ))) * (η * T j) := by ring
        _ ≤ (δ / (8 * (k : ℝ))) * n := hbound₂
        _ ≤ δ * ((n : ℝ) / (4 * (k : ℝ))) := by
          have hx : 0 ≤ (δ / (8 * (k : ℝ))) * n := by positivity
          calc
            _ ≤ 2 * ((δ / (8 * (k : ℝ))) * n) := by linarith
            _ = _ := by ring
    have hstrict : β * T j - (1 - e) * (r * T j) + 2 < ((n / k : ℕ) : ℝ) * δ := by
      have hh := mul_le_mul_of_nonneg_right hquot hδ.le
      have heq : (n : ℝ) / (2 * (k : ℝ)) * δ = 2 * (δ * ((n : ℝ) / (4 * (k : ℝ)))) := by ring
      rw [heq] at hh
      linarith
    have hpos : 0 < ((n / k : ℕ) : ℝ) * δ :=
      mul_pos ((div_pos (by exact_mod_cast hn) (by positivity)).trans_le hquot) hδ
    have hd' := hd.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hpos).mpr hstrict)
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast] at hd'
    exact exists_normalized_short_block c p q hc.permitted hc.strictArrivals hd'
  choose α hα hαout using fun j : ℕ => hsmall (1 / ((j : ℝ) + 1)) (by positivity)
  have hδ : Tendsto (fun j : ℕ => ENNReal.ofReal (1 / ((j : ℝ) + 1))) atTop (𝓝 0) := by
    have h := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 1)
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp h
  exact exists_gapOutput_of_vanishing_divergence (normalizeService_zero_ne_zero p) hα
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hδ
      (fun _ => zero_le) (fun j => (hαout j).le))

end FifoFeedback
