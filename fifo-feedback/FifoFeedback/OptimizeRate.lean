module

public import FifoFeedback.CapacityUpper
public import Mathlib.Analysis.Convex.Continuous

@[expose] public section


/-! # Attainment of the optimal unrestricted packet rate -/

namespace FifoFeedback

open Filter Set
open scoped ENNReal Topology BigOperators

theorem mean_eq_zero_iff_pure (p : PMF ℕ) : mean p = 0 ↔ p = PMF.pure 0 := by
  constructor
  · intro h
    have hs (k : ℕ) (hk : k ≠ 0) : p k = 0 := by
      have hi := ENNReal.le_tsum (f := fun i : ℕ => p i * (i : ℝ≥0∞)) k
      rw [← mean, h, nonpos_iff_eq_zero, mul_eq_zero] at hi
      exact hi.resolve_right (by exact_mod_cast hk)
    have hp : p 0 = 1 := by
      rw [← p.tsum_coe, tsum_eq_single 0]
      exact hs
    ext k
    by_cases hk : k = 0
    · subst k
      simp [hp]
    · simp [hs k hk, PMF.pure_apply, hk]
  · rintro rfl
    simp [mean_pure]

private theorem additiveOutput_pure_zero (p : PMF ℕ) : additiveOutput (PMF.pure 0) p = p := by
  rw [additiveOutput, PMF.pure_bind, shiftLaw]
  simp only [Nat.zero_add]
  exact PMF.map_id p

theorem optimalOutputEntropy_zero (p : PMF ℕ) (hp : mean p ≠ ⊤) :
    optimalOutputEntropy p 0 = entropy p := by
  obtain ⟨w, hw, hopt⟩ := optimalOutputEntropy_attained p hp (M := 0) le_rfl
  rw [ENNReal.ofReal_zero, nonpos_iff_eq_zero, mean_eq_zero_iff_pure] at hw
  rw [hw, additiveOutput_pure_zero] at hopt
  exact hopt.symm

theorem optimalOutputEntropy_gain_pos (p : PMF ℕ) (hp : mean p ≠ ⊤)
    {m : ℝ} (hm : 0 < m) : 0 < optimalOutputEntropy p m - entropy p := by
  obtain ⟨β, hβ, hline⟩ := optimalOutputEntropy_supporting_slope p hp hm
  have h := hline 0 le_rfl
  rw [optimalOutputEntropy_zero p hp, zero_sub] at h
  linarith [mul_pos hβ hm]

private theorem small_budget_output (p : PMF ℕ) {u : ℕ → PMF ℕ} {x : ℕ → ℝ}
    (hcost : ∀ j, mean (u j) ≤ ENNReal.ofReal (x j))
    (hx : Tendsto x atTop (𝓝 0)) (k : ℕ) :
    Tendsto (fun j => additiveOutput (u j) p k) atTop (𝓝 (p k)) := by
  have htop : Tendsto (fun j => ENNReal.ofReal (x j)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp hx
  have hpos (i : ℕ) (hi : i ≠ 0) :
      Tendsto (fun j => u j i) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htop (fun _ => zero_le)
    intro j
    have he : (1 : ℝ≥0∞) ≤ (i : ℝ≥0∞) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hi
    calc
      u j i = u j i * 1 := (mul_one _).symm
      _ ≤ u j i * i := mul_le_mul' le_rfl he
      _ ≤ mean (u j) := ENNReal.le_tsum (f := fun t => u j t * t) i
      _ ≤ _ := hcost j
  have hzero : Tendsto (fun j => u j 0) atTop (𝓝 1) := by
    have hl : Tendsto (fun j => 1 - ENNReal.ofReal (x j)) atTop (𝓝 1) := by
      simpa only [Function.comp_def, tsub_zero] using
        ((ENNReal.continuous_sub_left ENNReal.one_ne_top).tendsto (0 : ℝ≥0∞)).comp htop
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds _ (fun j => (u j).coe_le_one 0)
    intro j
    rw [tsub_le_iff_right]
    have h := (u j).tsum_coe
    rw [tsum_eq_zero_add' ENNReal.summable] at h
    rw [← h]
    apply add_le_add_right
    refine (ENNReal.tsum_le_tsum (g := fun i : ℕ => u j (i + 1) * ((i + 1 : ℕ) : ℝ≥0∞))
      (fun i => ?_)).trans ?_
    · exact le_mul_of_one_le_right' (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le i))
    · have hh := hcost j
      rw [mean, tsum_eq_zero_add' ENNReal.summable, Nat.cast_zero, mul_zero, zero_add] at hh
      exact hh
  rw [← additiveOutput_pure_zero p]
  simp only [additiveOutput_apply]
  apply tendsto_finsetSum _ (fun i hi => ?_)
  by_cases h : i = 0
  · subst i
    simpa using ENNReal.Tendsto.mul_const (b := p (k - 0)) hzero (Or.inl one_ne_zero)
  · simpa [PMF.pure_apply, h, Ne.symm h] using
      ENNReal.Tendsto.mul_const (b := p (k - i)) (hpos i h) (Or.inr (p.apply_ne_top _))

private theorem optimum_continuous_zero (p : PMF ℕ) (hp : mean p ≠ ⊤) :
    ContinuousWithinAt (optimalOutputEntropy p) (Ici 0) 0 := by
  change Tendsto _ (𝓝[Ici 0] (0 : ℝ)) _
  apply tendsto_of_seq_tendsto
  intro x hxt
  have hx0 := hxt.mono_right nhdsWithin_le_nhds
  have hxev := hxt.eventually (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ici 0))
  let x' := fun j => max 0 (x j)
  have hx' : x =ᶠ[atTop] x' := hxev.mono fun j hj => (max_eq_right hj).symm
  suffices Tendsto (fun j => optimalOutputEntropy p (x' j)) atTop (𝓝 (optimalOutputEntropy p 0)) by
    exact this.congr' (hx'.symm.fun_comp (optimalOutputEntropy p))
  clear hxt hxev
  have hxx : Tendsto x' atTop (𝓝 0) := hx0.congr' hx'
  have hx (j : ℕ) : 0 ≤ x' j := le_max_left _ _
  clear hx' hx0

  choose u hu huopt using fun j => optimalOutputEntropy_attained p hp (hx j)
  let y (j : ℕ) := if x' j ≤ 1 then u j else PMF.pure 0
  have hy (j : ℕ) : mean (y j) ≤ ENNReal.ofReal 1 := by
    unfold y
    split
    · exact (hu j).trans (ENNReal.ofReal_le_ofReal (by assumption))
    · simp [mean_pure]
  have hxy : ∀ᶠ j in atTop, y j = u j := by
    filter_upwards [hxx.eventually_lt_const (show (0 : ℝ) < 1 by norm_num)] with j hj
    simp [y, hj.le]
  have hq (k : ℕ) : Tendsto (fun j => additiveOutput (y j) p k) atTop (𝓝 (p k)) :=
    (small_budget_output p hu hxx k).congr' (hxy.mono fun j h => by simp only [h])
  have hyfin (j : ℕ) : mean (y j) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hy j)
  have hqfin (j : ℕ) : mean (additiveOutput (y j) p) ≠ ⊤ := by
    rw [mean_additiveOutput]
    exact ENNReal.add_ne_top.mpr ⟨hyfin j, hp⟩
  have hqp (j : ℕ) : (mean (additiveOutput (y j) p)).toReal ≤ 1 + (mean p).toReal := by
    rw [mean_additiveOutput, ENNReal.toReal_add (hyfin j) hp]
    exact add_le_add (by simpa using ENNReal.toReal_mono ENNReal.ofReal_ne_top (hy j)) le_rfl
  rw [optimalOutputEntropy_zero p hp]
  exact (entropy_tendsto hqfin hp hqp (by linarith)
    (fun k => (ENNReal.tendsto_toReal (p.apply_ne_top k)).comp (hq k))).congr'
    (hxy.mono (fun j hj => by rw [hj, huopt]))

theorem entropy_affine_bound (p : PMF ℕ) (hp : mean p ≠ ⊤)
    {η : ℝ} (hη : 0 < η) :
    entropy p ≤ η * (mean p).toReal + ∑' k : ℕ, Real.exp (-(η * k) - 1) := by
  have hs : Summable (fun k : ℕ => Real.exp (-(η * k) - 1)) := by
    have hr : Real.exp (-η) < 1 := by rw [← Real.exp_zero, Real.exp_lt_exp]; linarith
    have h := (summable_geometric_of_lt_one (Real.exp_nonneg (-η)) hr).mul_right (Real.exp (-1))
    refine h.congr fun k => ?_
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  let G (k : ℕ) := η * ((p k).toReal * (k : ℝ)) + Real.exp (-(η * k) - 1)
  have hG := ((mean_hasSum hp).mul_left η).add hs.hasSum
  change HasSum G _ at hG
  rw [← hG.tsum_eq]
  apply (entropy_summable hp).tsum_le_tsum _ hG.summable
  intro k
  have h := entropyTerm_le (η * k) (ENNReal.toReal_nonneg (a := p k))
  dsimp [G]
  linarith only [h, show η * k * (p k).toReal = η * ((p k).toReal * (k : ℝ)) by ring]

theorem optimalOutputEntropy_rate_attains (p : PMF ℕ) (hp : mean p ≠ ⊤)
    (hs : 0 < (mean p).toReal) :
    ∃ m β : ℝ, 0 < m ∧ 0 < β ∧
      optimalOutputEntropy p m - entropy p = β * (m + (mean p).toReal) ∧
      (∀ x, 0 ≤ x → optimalOutputEntropy p x ≤ optimalOutputEntropy p m + β * (x - m)) := by
  let s := (mean p).toReal
  let U (x : ℝ) := optimalOutputEntropy p x - entropy p
  let g (x : ℝ) := U x / (x + s)
  have hg1 : 0 < g 1 := div_pos (optimalOutputEntropy_gain_pos p hp zero_lt_one) (by dsimp [s]; positivity)
  have hg0 : g 0 = 0 := by simp [g, U, optimalOutputEntropy_zero p hp]
  have hcont : ContinuousOn g (Ici 0) := by
    have hopt : ContinuousOn (optimalOutputEntropy p) (Ici 0) := by
      intro x hx
      rcases eq_or_lt_of_le (show 0 ≤ x from hx) with h | h
      · subst x
        exact optimum_continuous_zero p hp
      · have hh := ((optimalOutputEntropy_concave p hp).continuousOn_interior) x
          (by rw [interior_Ici]; exact h)
        rw [interior_Ici] at hh
        exact (hh.continuousAt (Ioi_mem_nhds h)).continuousWithinAt
    apply (hopt.sub continuousOn_const).div (continuous_id.add continuous_const).continuousOn
    intro x hx
    exact (add_pos_of_nonneg_of_pos hx hs).ne'
  let η := g 1 / 2
  have hη : 0 < η := by dsimp [η]; positivity
  let C := (∑' k : ℕ, Real.exp (-(η * k) - 1)) - entropy p
  let B := max 1 (max 0 C / η)
  have hB : 1 ≤ B := le_max_left _ _
  have htail (x : ℝ) (hx : B < x) : g x ≤ g 1 := by
    have hx0 : 0 ≤ x := zero_le_one.trans (hB.trans hx.le)
    obtain ⟨w, hw, hopt⟩ := optimalOutputEntropy_attained p hp hx0
    have hq : mean (additiveOutput w p) ≠ ⊤ := by
      rw [mean_additiveOutput]
      exact ENNReal.add_ne_top.mpr ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top hw, hp⟩
    have hmean : (mean (additiveOutput w p)).toReal ≤ x + s := by
      rw [mean_additiveOutput, ENNReal.toReal_add (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hw) hp]
      have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hw
      rw [ENNReal.toReal_ofReal hx0] at h
      exact add_le_add h le_rfl
    have hE := entropy_affine_bound _ hq hη
    rw [hopt] at hE
    have hCx := (div_lt_iff₀ hη).mp ((le_max_right 1 _).trans_lt hx)
    have hC : C ≤ η * (x + s) := by
      have h := (le_max_right 0 C).trans hCx.le
      dsimp [s] at *
      nlinarith [mul_nonneg hη.le hs.le]
    change U x / (x + s) ≤ _
    apply (div_le_iff₀ (add_pos_of_nonneg_of_pos hx0 hs)).mpr
    have hscale := mul_le_mul_of_nonneg_left hmean hη.le
    dsimp [U, C, η] at *
    nlinarith
  have hnon : (Icc (0 : ℝ) B).Nonempty := ⟨1, zero_le_one, hB⟩
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn hnon
    (hcont.mono (fun _ h => h.1))
  have hm1 := hmax (show 1 ∈ Icc (0 : ℝ) B from ⟨zero_le_one, hB⟩)
  have hgpos := hg1.trans_le hm1
  have hmp : 0 < m := by
    by_contra! h
    have he : m = 0 := le_antisymm h hm.1
    rw [he, hg0] at hgpos
    exact (lt_irrefl _ hgpos)
  have hv : U m = g m * (m + s) := ((div_eq_iff (add_pos_of_nonneg_of_pos hm.1 hs).ne').mp rfl)
  refine ⟨m, g m, hmp, hgpos, hv, ?_⟩
  intro x hx
  have hxg : g x ≤ g m := by
    by_cases h : x ≤ B
    · exact hmax ⟨hx, h⟩
    · exact (htail x (lt_of_not_ge h)).trans hm1
  have hh := (div_le_iff₀ (add_pos_of_nonneg_of_pos hx hs)).mp hxg
  dsimp [U] at hv hh
  linarith

/-- Supporting slopes can be made arbitrarily small by moving to large
idle budgets. -/
theorem exists_small_optimalOutputEntropy_slope (p : PMF ℕ) (hp : mean p ≠ ⊤)
    {b : ℝ} (hb : 0 < b) :
    ∃ m β : ℝ, 0 < m ∧ 0 < β ∧ β ≤ b ∧
      (∀ x, 0 ≤ x → optimalOutputEntropy p x ≤ optimalOutputEntropy p m + β * (x - m)) := by
  let c := b / 2
  let A := c * (mean p).toReal + (∑' k : ℕ, Real.exp (-(c * k) - 1)) - entropy p
  let m := 1 + max 0 A / c
  have hc : 0 < c := by dsimp [c]; linarith
  have hm : 0 < m := by dsimp [m]; positivity
  obtain ⟨w, hw, hv⟩ := optimalOutputEntropy_attained p hp hm.le
  have hwfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hw
  have hq : mean (additiveOutput w p) ≠ ⊤ := by
    rw [mean_additiveOutput]
    exact ENNReal.add_ne_top.mpr ⟨hwfin, hp⟩
  have hmean : (mean (additiveOutput w p)).toReal ≤ m + (mean p).toReal := by
    rw [mean_additiveOutput, ENNReal.toReal_add hwfin hp]
    exact add_le_add (by simpa [ENNReal.toReal_ofReal hm.le] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hw) le_rfl
  have hA : A ≤ c * m := by
    dsimp [m]
    have he : c * (1 + max 0 A / c) = c + max 0 A := by
      field_simp [hc.ne']
    rw [he]
    linarith [le_max_right (0 : ℝ) A]
  have hU : optimalOutputEntropy p m - entropy p ≤ b * m := by
    have hh := entropy_affine_bound _ hq hc
    rw [hv] at hh
    dsimp [A, c] at hA ⊢
    dsimp [c] at hh hc
    have hs := mul_le_mul_of_nonneg_left hmean hc.le
    linarith
  obtain ⟨β, hβ, hline⟩ := optimalOutputEntropy_supporting_slope p hp hm
  have h := hline 0 le_rfl
  rw [optimalOutputEntropy_zero p hp, zero_sub, mul_neg] at h
  exact ⟨m, β, hm, hβ, le_of_mul_le_mul_right (by linarith) hm, hline⟩

end FifoFeedback
