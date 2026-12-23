module

public import FifoFeedback.UniformMessages

public import FifoFeedback.AdditiveOutput
public import FifoFeedback.Entropy
public import FifoFeedback.Mixture
public import Mathlib.Analysis.Convex.Slope
public import Mathlib.Topology.Sequences

@[expose] public section

set_option backward.privateInPublic true


/-!
# Attainment of the slotted additive optimum

Uniform first-moment bounds prevent mass from escaping to infinity.
Together with the entropy tail estimate, this gives a maximizing idle law.
-/

namespace FifoFeedback

open Filter Set
open scoped ENNReal BigOperators Topology

private theorem prefix_mass_lower {p : PMF ℕ} (hp : mean p ≠ ⊤)
    {M : ℝ} (hM : (mean p).toReal ≤ M) {N : ℕ} (hN : 0 < N) :
    1 - M / (N : ℝ) ≤ ∑ k ∈ Finset.range N, (p k).toReal := by
  let v (k : ℕ) := (p k).toReal
  let u (k : ℕ) := v k * (k : ℝ)
  have hv : HasSum v 1 := pmf_real_hasSum p
  have hu : HasSum u (mean p).toReal := mean_hasSum hp
  have ht := (summable_nat_add_iff N).mpr hv.summable
  have hu' := (summable_nat_add_iff N).mpr hu.summable
  have hle : (∑' k : ℕ, v (k + N) * (N : ℝ)) ≤ ∑' k : ℕ, u (k + N) := by
    apply (ht.mul_right (N : ℝ)).tsum_le_tsum _ hu'
    intro k
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_add_left N k) ENNReal.toReal_nonneg
  have htot := hu.summable.sum_add_tsum_nat_add N
  rw [hu.tsum_eq] at htot
  have hfin : 0 ≤ ∑ k ∈ Finset.range N, u k := by
    exact Finset.sum_nonneg (fun k _ => mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg k))
  have htail : (∑' k : ℕ, v (k + N)) ≤ M / (N : ℝ) := by
    apply (le_div_iff₀ (by exact_mod_cast hN : (0 : ℝ) < N)).mpr
    rw [ht.tsum_mul_right] at hle
    linarith
  have hmass := hv.summable.sum_add_tsum_nat_add N
  rw [hv.tsum_eq] at hmass
  change 1 - M / (N : ℝ) ≤ ∑ k ∈ Finset.range N, v k
  linarith

private theorem pmf_of_budget_subseq (p : ℕ → PMF ℕ) {M : ℝ}
    (hp : ∀ j, mean (p j) ≠ ⊤) (hM : ∀ j, (mean (p j)).toReal ≤ M) :
    ∃ (q : PMF ℕ) (φ : ℕ → ℕ), StrictMono φ ∧ mean q ≠ ⊤ ∧ (mean q).toReal ≤ M ∧
      ∀ k, Tendsto (fun j => (p (φ j) k).toReal) atTop (𝓝 (q k).toReal) := by
  let seq : ℕ → ℕ → ℝ := fun j k => (p j k).toReal
  let K : Set (ℕ → ℝ) := Set.pi univ (fun _ => Icc 0 1)
  have hK : IsCompact K := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hin (j : ℕ) : seq j ∈ K := by
    intro k _
    exact ⟨ENNReal.toReal_nonneg, by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top ((p j).coe_le_one k)⟩
  obtain ⟨w, hw, φ, hφ, hconv⟩ :=
    hK.isSeqCompact.subseq_of_frequently_in (x := seq) (Eventually.of_forall hin).frequently
  have hw0 (k : ℕ) : 0 ≤ w k := (hw k (mem_univ _)).1
  have hpoint (k : ℕ) : Tendsto (fun j => (p (φ j) k).toReal) atTop (𝓝 (w k)) :=
    tendsto_pi_nhds.mp hconv k
  have hprefix (N : ℕ) : ∑ k ∈ Finset.range N, w k ≤ 1 := by
    apply le_of_tendsto_of_tendsto'
      (tendsto_finsetSum _ (fun k _ => hpoint k)) tendsto_const_nhds
    intro j
    have hs := pmf_real_hasSum (p (φ j))
    rw [← hs.tsum_eq]
    exact hs.summable.sum_le_tsum _ (fun _ _ => ENNReal.toReal_nonneg)
  have hmoment (N : ℕ) : ∑ k ∈ Finset.range N, w k * (k : ℝ) ≤ M := by
    apply le_of_tendsto_of_tendsto'
      (tendsto_finsetSum _ (fun k _ => (hpoint k).mul_const (k : ℝ))) tendsto_const_nhds
    intro j
    have hs := mean_hasSum (hp (φ j))
    refine le_trans ?_ (hM (φ j))
    rw [← hs.tsum_eq]
    exact hs.summable.sum_le_tsum _ (fun k _ =>
      mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg k))
  have hws : Summable w := summable_of_sum_range_le hw0 hprefix
  let u (k : ℕ) := w k * (k : ℝ)
  have hu0 (k : ℕ) : 0 ≤ u k := mul_nonneg (hw0 k) (Nat.cast_nonneg k)
  have hus : Summable u := summable_of_sum_range_le hu0 hmoment
  have hmt : (∑' k, u k) ≤ M :=
    le_of_tendsto_of_tendsto' hus.hasSum.tendsto_sum_nat tendsto_const_nhds hmoment
  have hmass : ∑' k, w k = 1 := by
    apply le_antisymm
      (le_of_tendsto_of_tendsto' hws.hasSum.tendsto_sum_nat tendsto_const_nhds hprefix)
    by_contra! hn
    have hM0 : 0 ≤ M := ENNReal.toReal_nonneg.trans (hM 0)
    have hspos : 0 < 1 - ∑' k, w k := sub_pos.mpr hn
    obtain ⟨N, hN⟩ := exists_nat_gt (M / (1 - ∑' k, w k))
    have hNpos : 0 < (N : ℝ) := (div_nonneg hM0 hspos.le).trans_lt hN
    have hbound : 1 - M / (N : ℝ) ≤ ∑ k ∈ Finset.range N, w k := by
      apply le_of_tendsto_of_tendsto' tendsto_const_nhds
        (tendsto_finsetSum _ (fun k _ => hpoint k))
      intro j
      exact prefix_mass_lower (hp (φ j)) (hM (φ j)) (by exact_mod_cast hNpos)
    have hsum := hbound.trans (hws.sum_le_tsum (Finset.range N) (fun k _ => hw0 k))
    have hn' := (div_lt_iff₀ hspos).mp hN
    have hs' : M / (N : ℝ) < 1 - ∑' k, w k := by
      apply (div_lt_iff₀ hNpos).mpr
      linarith only [hn', mul_comm (N : ℝ) (1 - ∑' k, w k)]
    linarith
  let q : PMF ℕ := ⟨fun k => ENNReal.ofReal (w k), ENNReal.summable.hasSum_iff.mpr (by
    rw [← ENNReal.ofReal_tsum_of_nonneg hw0 hws, hmass, ENNReal.ofReal_one])⟩
  have hqmean : mean q = ENNReal.ofReal (∑' k, u k) := by
    rw [ENNReal.ofReal_tsum_of_nonneg hu0 hus]
    unfold mean
    apply tsum_congr
    intro k
    change ENNReal.ofReal (w k) * (k : ℝ≥0∞) = ENNReal.ofReal (w k * (k : ℝ))
    rw [ENNReal.ofReal_mul (hw0 k), ENNReal.ofReal_natCast]
  refine ⟨q, φ, hφ, ?_, ?_, ?_⟩
  · rw [hqmean]
    exact ENNReal.ofReal_ne_top
  · rw [hqmean, ENNReal.toReal_ofReal (tsum_nonneg hu0)]
    exact hmt
  · intro k
    change Tendsto _ atTop (𝓝 (ENNReal.ofReal (w k)).toReal)
    rw [ENNReal.toReal_ofReal (hw0 k)]
    exact hpoint k

private def attainableEntropies (service : PMF ℕ) (M : ℝ) : Set ℝ :=
  {v | ∃ w : PMF ℕ, mean w ≤ ENNReal.ofReal M ∧ entropy (additiveOutput w service) = v}

/-- With a finite mean and a nonnegative idle-time budget, the additive
output entropy has a maximizing input probability law. -/
theorem additive_entropy_attains (service : PMF ℕ) (hservice : mean service ≠ ⊤)
    {M : ℝ} (hM : 0 ≤ M) :
    ∃ w : PMF ℕ, mean w ≤ ENNReal.ofReal M ∧
      ∀ x : PMF ℕ, mean x ≤ ENNReal.ofReal M →
        entropy (additiveOutput x service) ≤ entropy (additiveOutput w service) := by
  let V := attainableEntropies service M
  have hV : IsSeqCompact V := by
    intro seq hseq
    choose p hp hval using hseq
    have hfinite (j : ℕ) : mean (p j) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hp j)
    have hb (j : ℕ) : (mean (p j)).toReal ≤ M := by
      have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hp j)
      simpa only [ENNReal.toReal_ofReal hM] using h
    obtain ⟨q, φ, hφ, hq, hqb, hqconv⟩ := pmf_of_budget_subseq p hfinite hb
    have hq' : mean q ≤ ENNReal.ofReal M := by
      rw [← ENNReal.ofReal_toReal hq]
      exact ENNReal.ofReal_le_ofReal hqb
    refine ⟨entropy (additiveOutput q service), ⟨q, hq', rfl⟩, φ, hφ, ?_⟩
    have houtFin (w : PMF ℕ) (hw : mean w ≠ ⊤) : mean (additiveOutput w service) ≠ ⊤ := by
      rw [mean_additiveOutput]
      exact ENNReal.add_ne_top.mpr ⟨hw, hservice⟩
    have houtBd (w : PMF ℕ) (hw : mean w ≠ ⊤) (hm : (mean w).toReal ≤ M) :
        (mean (additiveOutput w service)).toReal ≤ M + (mean service).toReal := by
      rw [mean_additiveOutput, ENNReal.toReal_add hw hservice]
      exact add_le_add hm le_rfl
    have hlim := entropy_tendsto (fun j => houtFin _ (hfinite (φ j))) (houtFin _ hq)
      (fun j => houtBd _ (hfinite (φ j)) (hb (φ j))) (houtBd _ hq hqb)
      (tendsto_additiveOutput hqconv)
    exact hlim.congr (fun j => hval (φ j))
  have hnonempty : V.Nonempty := by
    refine ⟨entropy (additiveOutput (PMF.pure 0) service), PMF.pure 0, ?_, rfl⟩
    have hz : mean (PMF.pure 0) = 0 := by
      classical
      unfold mean
      rw [tsum_eq_single 0]
      · simp
      · intro k hk
        rw [PMF.pure_apply_of_ne _ _ hk, zero_mul]
    rw [hz]
    exact zero_le
  obtain ⟨v, ⟨w, hw, hv⟩, hmax⟩ :=
    hV.isCompact.exists_isMaxOn hnonempty continuous_id.continuousOn
  refine ⟨w, hw, fun x hx => ?_⟩
  rw [hv]
  exact hmax ⟨x, hx, rfl⟩

noncomputable def optimalOutputEntropy (service : PMF ℕ) (M : ℝ) : ℝ :=
  sSup (attainableEntropies service M)

theorem optimalOutputEntropy_attained (service : PMF ℕ) (hs : mean service ≠ ⊤)
    {M : ℝ} (hM : 0 ≤ M) :
    ∃ w : PMF ℕ, mean w ≤ ENNReal.ofReal M ∧
      entropy (additiveOutput w service) = optimalOutputEntropy service M := by
  obtain ⟨w, hw, hmax⟩ := additive_entropy_attains service hs hM
  refine ⟨w, hw, ?_⟩
  have hg : IsGreatest (attainableEntropies service M) (entropy (additiveOutput w service)) := by
    refine ⟨⟨w, hw, rfl⟩, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact hmax u hu
  exact hg.csSup_eq.symm

theorem entropy_le_optimalOutputEntropy (service : PMF ℕ) (hs : mean service ≠ ⊤)
    {M : ℝ} (hM : 0 ≤ M) {w : PMF ℕ} (hw : mean w ≤ ENNReal.ofReal M) :
    entropy (additiveOutput w service) ≤ optimalOutputEntropy service M := by
  obtain ⟨v, hv, hmax⟩ := additive_entropy_attains service hs hM
  have hg : IsGreatest (attainableEntropies service M) (entropy (additiveOutput v service)) := by
    refine ⟨⟨v, hv, rfl⟩, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact hmax u hu
  rw [optimalOutputEntropy, hg.csSup_eq]
  exact hmax w hw

private theorem mean_additive_finite {p q : PMF ℕ} (hp : mean p ≠ ⊤) (hq : mean q ≠ ⊤) :
    mean (additiveOutput p q) ≠ ⊤ := by
  rw [mean_additiveOutput]
  exact ENNReal.add_ne_top.mpr ⟨hp, hq⟩

theorem optimalOutputEntropy_concave (service : PMF ℕ) (hs : mean service ≠ ⊤) :
    ConcaveOn ℝ (Ici (0 : ℝ)) (optimalOutputEntropy service) := by
  refine ⟨convex_Ici _, ?_⟩
  intro x hx y hy a b ha hb hab
  obtain ⟨u, hu, huval⟩ := optimalOutputEntropy_attained service hs hx
  obtain ⟨v, hv, hvval⟩ := optimalOutputEntropy_attained service hs hy
  have hcost : mean (mixLaw u v ha hb hab) ≤ ENNReal.ofReal (a * x + b * y) := by
    rw [mean_mixLaw, ENNReal.ofReal_add (mul_nonneg ha hx) (mul_nonneg hb hy),
      ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hb]
    exact add_le_add (mul_le_mul' le_rfl hu) (mul_le_mul' le_rfl hv)
  have hfinU := mean_additive_finite (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hu) hs
  have hfinV := mean_additive_finite (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hv) hs
  simp only [smul_eq_mul, ← huval, ← hvval]
  refine (entropy_mixLaw_ge hfinU hfinV ha hb hab).trans ?_
  rw [← additiveOutput_mixLaw]
  exact entropy_le_optimalOutputEntropy service hs (add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)) hcost

private noncomputable def uniformIdle (n : ℕ) : PMF ℕ :=
  (FifoFeedback.uniformMessages (Fin (n + 1))).map Fin.val

private theorem uniformIdle_le (n k : ℕ) : uniformIdle n k ≤ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  classical
  rw [uniformIdle, PMF.map_apply]
  by_cases hk : k < n + 1
  · rw [tsum_eq_single ⟨k, hk⟩]
    · simp
    · intro j hj
      rw [if_neg]
      exact fun he => hj (Fin.ext he.symm)
  · apply le_of_eq_of_le _ zero_le
    apply ENNReal.tsum_eq_zero.mpr
    intro i
    have hi : k ≠ i.val := by
      intro he
      apply hk
      rw [he]
      exact i.isLt
    rw [if_neg hi]

private theorem mean_uniformIdle_le (n : ℕ) : mean (uniformIdle n) ≤ (n : ℝ≥0∞) := by
  rw [mean, uniformIdle, expect_map]
  calc
    _ ≤ ∑' x : Fin (n + 1), (FifoFeedback.uniformMessages (Fin (n + 1))) x * (n : ℝ≥0∞) := by
      apply ENNReal.tsum_le_tsum
      intro x
      apply mul_le_mul' le_rfl
      exact_mod_cast Nat.le_of_lt_succ x.isLt
    _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

private theorem additiveOutput_atom_le (idle service : PMF ℕ) {B : ℝ≥0∞}
    (h : ∀ k, idle k ≤ B) (k : ℕ) : additiveOutput idle service k ≤ B := by
  rw [additiveOutput_comm, additiveOutput, PMF.bind_apply]
  calc
    _ ≤ ∑' w, service w * B := by
      apply ENNReal.tsum_le_tsum
      intro w
      apply mul_le_mul' le_rfl
      rw [shiftLaw_apply]
      split
      · exact h _
      · exact zero_le
    _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

private theorem entropy_lower_of_atom_bound {p : PMF ℕ} (hp : mean p ≠ ⊤)
    {a : ℝ} (_ha : 0 < a) (h : ∀ k, (p k).toReal ≤ a) :
    -Real.log a ≤ entropy p := by
  have hs := (pmf_real_hasSum p).mul_right (-Real.log a)
  have hsum := hs.summable.tsum_le_tsum (fun k => ?_) (entropy_summable hp)
  · rw [hs.tsum_eq, one_mul] at hsum
    exact hsum
  · by_cases hz : (p k).toReal = 0
    · simp [hz, entropyTerm]
    · unfold entropyTerm
      calc
        _ ≤ (p k).toReal * -Real.log (p k).toReal := mul_le_mul_of_nonneg_left
          (neg_le_neg (Real.log_le_log (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hz)) (h k)))
          ENNReal.toReal_nonneg
        _ = _ := by ring

theorem optimalOutputEntropy_unbounded (service : PMF ℕ) (hs : mean service ≠ ⊤) :
    ∀ L : ℝ, ∃ M : ℝ, 0 ≤ M ∧ L < optimalOutputEntropy service M := by
  intro L
  obtain ⟨n, hn⟩ := exists_nat_gt (Real.exp L)
  have h0 : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
  have hlog : L < Real.log ((n + 1 : ℕ) : ℝ) := by
    rw [← Real.log_exp L]
    apply Real.log_lt_log (Real.exp_pos L)
    push_cast
    linarith
  have hcost := mean_uniformIdle_le n
  have hfinite := mean_additive_finite (ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) hcost) hs
  have hl : Real.log ((n + 1 : ℕ) : ℝ) ≤ entropy (additiveOutput (uniformIdle n) service) := by
    rw [← neg_neg (Real.log ((n + 1 : ℕ) : ℝ)), ← Real.log_inv]
    apply entropy_lower_of_atom_bound hfinite (inv_pos.mpr h0)
    intro k
    have he := additiveOutput_atom_le (uniformIdle n) service (uniformIdle_le n) k
    have htop : (((n + 1 : ℕ) : ℝ≥0∞)⁻¹) ≠ ⊤ := by simp
    simpa only [ENNReal.toReal_inv, ENNReal.toReal_natCast] using ENNReal.toReal_mono htop he
  refine ⟨n, Nat.cast_nonneg _, hlog.trans_le (hl.trans ?_)⟩
  exact entropy_le_optimalOutputEntropy service hs (Nat.cast_nonneg n)
    (by simpa only [ENNReal.ofReal_natCast] using hcost)

theorem positive_supporting_slope {g : ℝ → ℝ}
    (hc : ConcaveOn ℝ (Ici (0 : ℝ)) g)
    (hu : ∀ L : ℝ, ∃ z, 0 ≤ z ∧ L < g z)
    {m : ℝ} (hm : 0 < m) :
    ∃ β : ℝ, 0 < β ∧ ∀ x, 0 ≤ x → g x ≤ g m + β * (x - m) := by
  let slopes : Set ℝ := (fun z : ℝ => (g z - g m) / (z - m)) '' Ioi m
  have hb : BddAbove slopes := by
    refine ⟨(g m - g 0) / m, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    simpa only [sub_zero] using hc.slope_anti_adjacent (x := 0) (y := m) (z := z)
      (mem_Ici.mpr le_rfl) (mem_Ici.mpr (hm.trans hz).le) hm hz
  have hne : slopes.Nonempty := by
    exact ⟨_, m + 1, show m < m + 1 by linarith, rfl⟩
  let β := sSup slopes
  have hsupport (x : ℝ) (hx : 0 ≤ x) : g x ≤ g m + β * (x - m) := by
    rcases lt_trichotomy x m with hxm | rfl | hmx
    · have h := csSup_le hne (show (g m - g x) / (m - x) ∈ upperBounds slopes from by
        rintro _ ⟨z, hz, rfl⟩
        exact hc.slope_anti_adjacent hx (hm.trans hz).le hxm hz)
      have hh := (le_div_iff₀ (sub_pos.mpr hxm)).mp h
      dsimp [β]
      nlinarith
    · simp
    · have h := le_csSup hb (show (g x - g m) / (x - m) ∈ slopes from ⟨x, hmx, rfl⟩)
      have hh := (div_le_iff₀ (sub_pos.mpr hmx)).mp h
      dsimp [β]
      linarith
  have hpos : 0 < β := by
    by_contra! hn
    obtain ⟨z, hz, hgz⟩ := hu (max (g m) (g m + β * (-m)))
    have hh := hsupport z hz
    have hmul := mul_le_mul_of_nonpos_left (show -m ≤ z - m by linarith) hn
    have hupper : g z ≤ g m + β * (-m) := hh.trans (add_le_add le_rfl hmul)
    exact (not_le_of_gt hgz) (hupper.trans (le_max_right _ _))
  exact ⟨β, hpos, hsupport⟩

/-- Each positive mean budget has a supporting line of positive slope. -/
theorem optimalOutputEntropy_supporting_slope (service : PMF ℕ) (hs : mean service ≠ ⊤)
    {m : ℝ} (hm : 0 < m) :
    ∃ β : ℝ, 0 < β ∧ ∀ x, 0 ≤ x →
      optimalOutputEntropy service x ≤ optimalOutputEntropy service m + β * (x - m) :=
  positive_supporting_slope (optimalOutputEntropy_concave service hs)
    (optimalOutputEntropy_unbounded service hs) hm

end FifoFeedback
