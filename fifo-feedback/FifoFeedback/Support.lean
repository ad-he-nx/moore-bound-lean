module

public import FifoFeedback.BlockDivergence
public import FifoFeedback.Optimizer

@[expose] public section

set_option backward.privateInPublic true


/-!
# Pointwise divergence bounds for the slotted additive optimizer

Mixing the optimal idle law with a point mass gives the supporting
inequality for every shifted service law.
-/

namespace FifoFeedback

open Filter
open scoped ENNReal BigOperators Topology

theorem entropy_shiftLaw (p : PMF ℕ) (hp : mean p ≠ ⊤) (w : ℕ) :
    entropy (shiftLaw p w) = entropy p := by
  have hfin : mean (shiftLaw p w) ≠ ⊤ := by
    rw [mean_shiftLaw]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top w, hp⟩
  have h := (entropy_summable hfin).sum_add_tsum_nat_add w
  have hpre : ∑ k ∈ Finset.range w, entropyTerm (shiftLaw p w k).toReal = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    rw [shiftLaw_apply, if_neg (not_le_of_gt (Finset.mem_range.mp hk))]
    simp [entropyTerm]
  have htail : (∑' i, entropyTerm (shiftLaw p w (i + w)).toReal) = entropy p := by
    apply tsum_congr
    intro i
    rw [shiftLaw_apply, if_pos (Nat.le_add_left _ _), Nat.add_sub_cancel]
  rw [hpre, zero_add, htail] at h
  exact h.symm

theorem real_log_term {x y : ℝ} (_hx : 0 ≤ x) (hy : 0 < y) :
    x * Real.log (x / y) = x * Real.log x - x * Real.log y := by
  by_cases h0 : x = 0
  · simp [h0]
  · rw [Real.log_div h0 hy.ne', mul_sub]

private theorem convexity_gap_ge_divergence {P K : PMF ℕ}
    (hP : mean P ≠ ⊤) (hK : mean K ≠ ⊤)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    ENNReal.ofReal b * blockDivergence K (mixLaw P K ha.le hb.le hab) ≤
      ENNReal.ofReal (entropy (mixLaw P K ha.le hb.le hab) - a * entropy P - b * entropy K) := by
  let Q := mixLaw P K ha.le hb.le hab
  let δ (i : ℕ) := entropyTerm (Q i).toReal - a * entropyTerm (P i).toReal -
    b * entropyTerm (K i).toReal
  have hQ : mean Q ≠ ⊤ := by
    rw [mean_mixLaw]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hP,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK⟩
  have hsum : HasSum δ (entropy Q - a * entropy P - b * entropy K) :=
    ((entropy_summable hQ).hasSum.sub ((entropy_summable hP).hasSum.mul_left a)).sub
      ((entropy_summable hK).hasSum.mul_left b)
  have hδ (i : ℕ) : 0 ≤ δ i := by
    have h := Real.concaveOn_negMulLog.2 (x := (P i).toReal) (y := (K i).toReal)
      ENNReal.toReal_nonneg ENNReal.toReal_nonneg ha.le hb.le hab
    simp only [smul_eq_mul, Real.negMulLog_eq_neg] at h
    unfold δ entropyTerm
    rw [mixLaw_toReal]
    linarith
  calc
    _ = ∑' i, ENNReal.ofReal b * massDivergence (K i) (Q i) := by
      rw [blockDivergence, ENNReal.tsum_mul_left]
    _ ≤ ∑' i, ENNReal.ofReal (δ i) := by
      apply ENNReal.tsum_le_tsum
      intro i
      by_cases hz : Q i = 0
      · have hm : a * (P i).toReal + b * (K i).toReal = 0 := by
          rw [← mixLaw_toReal P K ha.le hb.le hab i, hz, ENNReal.toReal_zero]
        have hK0 : K i = 0 := by
          have hp' : 0 ≤ a * (P i).toReal := mul_nonneg ha.le ENNReal.toReal_nonneg
          have hk' : (K i).toReal = 0 := by
            have hk'' : 0 ≤ (K i).toReal := ENNReal.toReal_nonneg
            nlinarith
          exact (ENNReal.toReal_eq_toReal_iff' (K.apply_ne_top i) ENNReal.zero_ne_top).mp
            (hk'.trans ENNReal.toReal_zero.symm)
        simp [massDivergence, hz, hK0]
      · let x := (P i).toReal
        let y := (K i).toReal
        let z := (Q i).toReal
        have hxp : 0 ≤ x := ENNReal.toReal_nonneg
        have hyp : 0 ≤ y := ENNReal.toReal_nonneg
        have hzp : 0 < z := ENNReal.toReal_pos hz (Q.apply_ne_top i)
        have hm : z = a * x + b * y := mixLaw_toReal P K ha.le hb.le hab i
        have hsplit : δ i =
            a * (x * Real.log (x / z) + z - x) + b * (y * Real.log (y / z) + z - y) := by
          unfold δ entropyTerm
          change -z * Real.log z - a * (-x * Real.log x) - b * (-y * Real.log y) = _
          rw [real_log_term hxp hzp, real_log_term hyp hzp]
          linear_combination -(Real.log z + 1) * hm - z * hab
        rw [massDivergence, if_neg hz, ← ENNReal.ofReal_mul hb.le, hsplit]
        apply ENNReal.ofReal_le_ofReal
        have hnonneg := (sq_nonneg (Real.sqrt x - Real.sqrt z)).trans
          (hellinger_le_massDivergence hxp hzp)
        exact le_add_of_nonneg_left (mul_nonneg ha.le hnonneg)
    _ = _ := by rw [← ENNReal.ofReal_tsum_of_nonneg hδ hsum.summable, hsum.tsum_eq]

private noncomputable def blend (P K : PMF ℕ) (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) : PMF ℕ :=
  mixLaw P K (sub_nonneg.mpr hε1.le) hε.le (sub_add_cancel 1 ε)

private theorem blend_limit_bound (P K : PMF ℕ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ ε : ℝ, ∀ hε : 0 < ε, ∀ hε1 : ε < 1,
      blockDivergence K (blend P K ε hε hε1) ≤ ENNReal.ofReal C) :
    blockDivergence K P ≤ ENNReal.ofReal C := by
  have hsub (i : ℕ) (hP : P i = 0) : K i = 0 := by
    by_contra hK
    let x := (K i).toReal
    have hx : 0 < x := ENNReal.toReal_pos hK (K.apply_ne_top i)
    let ε := Real.exp (-((C + 1) / x + 1))
    have hε : 0 < ε := Real.exp_pos _
    have hε1 : ε < 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.mpr (neg_neg_of_pos (by positivity))
    let Q := blend P K ε hε hε1
    have hQ : (Q i).toReal = ε * x := by
      simp only [Q, blend, mixLaw_toReal, hP, ENNReal.toReal_zero, mul_zero, zero_add, x]
    have hQ0 : Q i ≠ 0 := fun hz => (mul_pos hε hx).ne' (by simpa [hz] using hQ.symm)
    have ht := (ENNReal.le_tsum (f := fun j => massDivergence (K j) (Q j)) i).trans (h ε hε hε1)
    rw [massDivergence, if_neg hQ0, hQ] at ht
    have ht' := (ENNReal.ofReal_le_ofReal_iff hC).mp ht
    change x * Real.log (x / (ε * x)) + ε * x - x ≤ C at ht'
    rw [show x / (ε * x) = ε⁻¹ by field_simp [hx.ne', hε.ne'], Real.log_inv,
      show Real.log ε = -((C + 1) / x + 1) from Real.log_exp _] at ht'
    have hmul : x * ((C + 1) / x) = C + 1 := by field_simp
    have := mul_pos hε hx
    nlinarith
  let e (n : ℕ) : ℝ := 1 / ((n : ℝ) + 2)
  have he (n : ℕ) : 0 < e n := by unfold e; positivity
  have he1 (n : ℕ) : e n < 1 := by
    unfold e
    exact (div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have het : Tendsto e atTop (𝓝 0) := by
    simpa only [e, Function.comp_def, Nat.cast_add, Nat.cast_ofNat] using
      (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 2)
  let Q (n : ℕ) := blend P K (e n) (he n) (he1 n)
  have hqt (i : ℕ) : Tendsto (fun n => (Q n i).toReal) atTop (𝓝 (P i).toReal) := by
    have hc : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have ht := ((hc.sub het).mul_const (P i).toReal).add (het.mul_const (K i).toReal)
    simpa only [Q, blend, mixLaw_toReal, sub_zero, one_mul, zero_mul, add_zero] using ht
  have hterm (i : ℕ) :
      Tendsto (fun n => massDivergence (K i) (Q n i)) atTop (𝓝 (massDivergence (K i) (P i))) := by
    by_cases hP0 : P i = 0
    · have hK0 := hsub i hP0
      simp [Q, blend, massDivergence, mixLaw_apply, hP0, hK0]
    · have hp : 0 < (P i).toReal := ENNReal.toReal_pos hP0 (P.apply_ne_top i)
      have hQi (n : ℕ) : Q n i ≠ 0 := by
        have hpos : 0 < (Q n i).toReal := by
          simp only [Q, blend, mixLaw_toReal]
          exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr (he1 n)) hp)
            (mul_nonneg (he n).le ENNReal.toReal_nonneg)
        exact fun hz => hpos.ne' (by simp [hz])
      simp only [massDivergence, if_neg hP0, if_neg (hQi _)]
      let x := (K i).toReal
      apply ENNReal.continuous_ofReal.tendsto _
        |>.comp
      by_cases hx : x = 0
      · simpa [x, hx] using hqt i
      · have hxconst : Tendsto (fun _ : ℕ => x) atTop (𝓝 x) := tendsto_const_nhds
        have hdiv := hxconst.div (hqt i) hp.ne'
        have hl := (Real.continuousAt_log (div_ne_zero hx hp.ne')).tendsto.comp hdiv
        exact ((hl.const_mul x).add (hqt i)).sub_const x
  unfold blockDivergence
  rw [ENNReal.tsum_eq_iSup_nat]
  apply iSup_le
  intro N
  apply le_of_tendsto_of_tendsto'
    (tendsto_finsetSum (Finset.range N) (fun i _ => hterm i)) tendsto_const_nhds
  intro n
  exact (ENNReal.sum_le_tsum _).trans (h (e n) (he n) (he1 n))

/-- The pointwise supporting bound for every nonnegative integer idle time. -/
theorem shift_divergence_le_of_support (service idle : PMF ℕ) (hs : mean service ≠ ⊤)
    {m β : ℝ} (hm : 0 ≤ m) (hw : mean idle ≤ ENNReal.ofReal m)
    (hopt : entropy (additiveOutput idle service) = optimalOutputEntropy service m)
    (hsupport : ∀ x, 0 ≤ x →
      optimalOutputEntropy service x ≤ optimalOutputEntropy service m + β * (x - m))
    (w : ℕ) :
    let C := optimalOutputEntropy service m - entropy service + β * ((w : ℝ) - m)
    0 ≤ C ∧ blockDivergence (shiftLaw service w) (additiveOutput idle service) ≤ ENNReal.ofReal C := by
  let P := additiveOutput idle service
  let K := shiftLaw service w
  let C := optimalOutputEntropy service m - entropy service + β * ((w : ℝ) - m)
  have hP : mean P ≠ ⊤ := by
    rw [mean_additiveOutput]
    exact ENNReal.add_ne_top.mpr ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top hw, hs⟩
  have hK : mean K ≠ ⊤ := by
    rw [mean_shiftLaw]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top w, hs⟩
  have hgap (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) :
      entropy (blend P K ε hε hε1) - (1 - ε) * entropy P - ε * entropy K ≤ ε * C := by
    let a := 1 - ε
    let b := ε
    let budget := a * m + b * (w : ℝ)
    have ha : 0 ≤ a := sub_nonneg.mpr hε1.le
    have hb : 0 ≤ b := hε.le
    have hab : a + b = 1 := sub_add_cancel 1 ε
    let mix := mixLaw idle (PMF.pure w) ha hb hab
    have hm0 : 0 ≤ budget := add_nonneg (mul_nonneg ha hm) (mul_nonneg hb (Nat.cast_nonneg w))
    have hcost : mean mix ≤ ENNReal.ofReal budget := by
      rw [mean_mixLaw, mean_pure, ENNReal.ofReal_add (mul_nonneg ha hm) (mul_nonneg hb (Nat.cast_nonneg w)),
        ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hb, ENNReal.ofReal_natCast]
      exact add_le_add (mul_le_mul' le_rfl hw) le_rfl
    have hx := (entropy_le_optimalOutputEntropy service hs hm0 hcost).trans (hsupport budget hm0)
    rw [additiveOutput_mixLaw, show additiveOutput (PMF.pure w) service = shiftLaw service w
      from PMF.pure_bind _ _] at hx
    change entropy (blend P K ε hε hε1) ≤ optimalOutputEntropy service m + β * (budget - m) at hx
    change entropy (blend P K ε hε hε1) - (1 - ε) * entropy (additiveOutput idle service) -
      ε * entropy (shiftLaw service w) ≤ ε * C
    rw [hopt, entropy_shiftLaw service hs]
    dsimp [budget, a, b, C] at hx ⊢
    nlinarith
  have hC : 0 ≤ C := by
    let ε : ℝ := 1 / 2
    have he : 0 < ε := by norm_num [ε]
    have he1 : ε < 1 := by norm_num [ε]
    have hc := entropy_mixLaw_ge hP hK (sub_nonneg.mpr he1.le) he.le (sub_add_cancel 1 ε)
    have hb := hgap ε he he1
    change (1 - ε) * entropy P + ε * entropy K ≤ entropy (blend P K ε he he1) at hc
    by_contra! hn
    have := mul_neg_of_pos_of_neg he hn
    linarith
  refine ⟨hC, blend_limit_bound P K hC ?_⟩
  intro ε he he1
  have h := convexity_gap_ge_divergence hP hK (sub_pos.mpr he1) he (sub_add_cancel 1 ε)
  have h' := h.trans (ENNReal.ofReal_le_ofReal (hgap ε he he1))
  rw [ENNReal.ofReal_mul he.le] at h'
  have hc := mul_le_mul' (le_refl (ENNReal.ofReal ε)⁻¹) h'
  have h0 := (ENNReal.ofReal_pos.mpr he).ne'
  change blockDivergence K (mixLaw P K (sub_nonneg.mpr he1.le) he.le (sub_add_cancel 1 ε)) ≤
    ENNReal.ofReal C
  simpa only [ENNReal.inv_mul_cancel_left h0 ENNReal.ofReal_ne_top] using hc

end FifoFeedback
