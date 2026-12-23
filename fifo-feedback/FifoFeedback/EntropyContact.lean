module

public import FifoFeedback.Support

@[expose] public section

set_option backward.privateInPublic true


/-! # Equality in the supporting bound on the idle support -/

namespace FifoFeedback

open scoped ENNReal BigOperators

private noncomputable def crossTerm (P Q : PMF ℕ) (y : ℕ) : ℝ :=
  (P y).toReal * -Real.log (Q y).toReal

private theorem crossTerm_nonneg (P Q : PMF ℕ) (y : ℕ) : 0 ≤ crossTerm P Q y :=
  mul_nonneg ENNReal.toReal_nonneg (neg_nonneg.mpr (Real.log_nonpos ENNReal.toReal_nonneg
    (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top (Q.coe_le_one y))))

private theorem entropy_eq_cross (P : PMF ℕ) :
    (fun y => entropyTerm (P y).toReal) = crossTerm P P := by
  funext y
  simp [entropyTerm, crossTerm, neg_mul]

private theorem entropy_nonneg (P : PMF ℕ) : 0 ≤ entropy P := by
  unfold entropy
  rw [entropy_eq_cross]
  exact tsum_nonneg (crossTerm_nonneg P P)

private theorem cross_hasSum {P Q : PMF ℕ} (hp : mean P ≠ ⊤)
    (hQ : ∀ y, Q y ≠ 0) (hD : blockDivergence P Q ≠ ⊤) :
    HasSum (crossTerm P Q) (entropy P + (blockDivergence P Q).toReal) := by
  let φ (y : ℕ) := (massDivergence (P y) (Q y)).toReal
  have hf (y : ℕ) : massDivergence (P y) (Q y) ≠ ⊤ :=
    ne_top_of_le_ne_top hD (ENNReal.le_tsum (f := fun u => massDivergence (P u) (Q u)) y)
  have hsum : HasSum φ (blockDivergence P Q).toReal :=
    (ENNReal.summable_toReal hD).hasSum_iff.mpr (ENNReal.tsum_toReal_eq hf).symm
  have he : crossTerm P Q =
      fun y => ((φ y + entropyTerm (P y).toReal) - (Q y).toReal) + (P y).toReal := by
    funext y
    have hpos := ENNReal.toReal_pos (hQ y) (Q.apply_ne_top y)
    have hn := (sq_nonneg (Real.sqrt (P y).toReal - Real.sqrt (Q y).toReal)).trans
      (hellinger_le_massDivergence ENNReal.toReal_nonneg hpos)
    unfold crossTerm φ entropyTerm
    rw [massDivergence, if_neg (hQ y), ENNReal.toReal_ofReal hn,
      real_log_term ENNReal.toReal_nonneg hpos]
    ring
  rw [he, show entropy P + (blockDivergence P Q).toReal =
      (((blockDivergence P Q).toReal + entropy P) - 1) + 1 by ring]
  exact ((hsum.add (entropy_summable hp).hasSum).sub (pmf_real_hasSum Q)).add (pmf_real_hasSum P)

theorem shifted_cross_hasSum {F Q : PMF ℕ} (hF : mean F ≠ ⊤)
    (hQ : ∀ y, Q y ≠ 0) (w : ℕ) (hD : blockDivergence (shiftLaw F w) Q ≠ ⊤) :
    HasSum (fun j : ℕ => (F j).toReal * -Real.log (Q (w + j)).toReal)
      (entropy F + (blockDivergence (shiftLaw F w) Q).toReal) := by
  have hfin : mean (shiftLaw F w) ≠ ⊤ := by
    rw [mean_shiftLaw]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top w, hF⟩
  have hs := (hasSum_nat_add_iff' w).mpr (cross_hasSum hfin hQ hD)
  rw [entropy_shiftLaw F hF] at hs
  have hpre : ∑ k ∈ Finset.range w, crossTerm (shiftLaw F w) Q k = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    simp [crossTerm, shiftLaw_apply, not_le_of_gt (Finset.mem_range.mp hk)]
  rw [hpre, sub_zero] at hs
  have hterm : (fun n : ℕ => crossTerm (shiftLaw F w) Q (n + w)) =
      fun j => (F j).toReal * -Real.log (Q (w + j)).toReal := by
    funext j
    rw [crossTerm, shiftLaw_apply, if_pos (Nat.le_add_left _ _), Nat.add_sub_cancel,
      Nat.add_comm j w]
  rwa [hterm] at hs

private theorem ofReal_cross_hasSum {P Q : PMF ℕ} {v : ℝ} (hv : HasSum (crossTerm P Q) v) :
    ENNReal.ofReal v = ∑' y, P y * ENNReal.ofReal (-Real.log (Q y).toReal) := by
  rw [← hv.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (crossTerm_nonneg _ _) hv.summable]
  apply tsum_congr
  intro y
  rw [crossTerm, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (P.apply_ne_top y)]

private theorem average_cross {F W : PMF ℕ} (hF : mean F ≠ ⊤)
    (hW : mean W ≠ ⊤) {Q : PMF ℕ} (heq : additiveOutput W F = Q)
    (hQ : ∀ y, Q y ≠ 0) (hD : ∀ w, blockDivergence (shiftLaw F w) Q ≠ ⊤) :
    (∑' w, W w * ENNReal.ofReal (entropy F + (blockDivergence (shiftLaw F w) Q).toReal)) =
      ENNReal.ofReal (entropy Q) := by
  have hQfin : mean Q ≠ ⊤ := by
    rw [← heq, mean_additiveOutput]
    exact ENNReal.add_ne_top.mpr ⟨hW, hF⟩
  have hs (w : ℕ) : HasSum (crossTerm (shiftLaw F w) Q)
      (entropy F + (blockDivergence (shiftLaw F w) Q).toReal) := by
    have hfin : mean (shiftLaw F w) ≠ ⊤ := by
      rw [mean_shiftLaw]
      exact ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top w, hF⟩
    simpa only [entropy_shiftLaw F hF] using cross_hasSum hfin hQ (hD w)
  have hqq : HasSum (crossTerm Q Q) (entropy Q) := by
    rw [← entropy_eq_cross]
    exact (entropy_summable hQfin).hasSum
  simp_rw [ofReal_cross_hasSum (hs _), ofReal_cross_hasSum hqq]
  simp_rw [← ENNReal.tsum_mul_left, ← mul_assoc]
  rw [ENNReal.tsum_comm]
  simp_rw [ENNReal.tsum_mul_right, ← PMF.bind_apply]
  change (∑' y, additiveOutput W F y * ENNReal.ofReal (-Real.log (Q y).toReal)) = _
  rw [heq]

/-- The optimizer spends its entire budget, and the entropy supporting
inequality is an equality at every idle time of positive mass. -/
theorem optimizer_contact (F W : PMF ℕ) (hF : mean F ≠ ⊤) (hf0 : F 0 ≠ 0)
    {m β : ℝ} (hm : 0 ≤ m) (hβ : 0 < β)
    (hW : mean W ≤ ENNReal.ofReal m)
    (hopt : entropy (additiveOutput W F) = optimalOutputEntropy F m)
    (hline : ∀ x, 0 ≤ x → optimalOutputEntropy F x ≤ optimalOutputEntropy F m + β * (x - m)) :
    (mean W).toReal = m ∧
      (∀ y, additiveOutput W F y ≠ 0) ∧
      (∀ w ∈ W.support, (blockDivergence (shiftLaw F w) (additiveOutput W F)).toReal =
        optimalOutputEntropy F m - entropy F + β * ((w : ℝ) - m)) := by
  let Q := additiveOutput W F
  let D (w : ℕ) := blockDivergence (shiftLaw F w) Q
  let a := optimalOutputEntropy F m - entropy F - β * m
  have hWfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hW
  have hWreal : (mean W).toReal ≤ m := by
    simpa [ENNReal.toReal_ofReal hm] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hW
  have hmean : (mean W).toReal = m := by
    apply le_antisymm hWreal
    have hh := entropy_le_optimalOutputEntropy F hF ENNReal.toReal_nonneg
      (w := W) (by rw [ENNReal.ofReal_toReal hWfin])
    have hs := hh.trans (hline (mean W).toReal ENNReal.toReal_nonneg)
    rw [hopt] at hs
    by_contra! hn
    have := mul_neg_of_pos_of_neg hβ (sub_neg.mpr hn)
    linarith
  have hbound (w : ℕ) : 0 ≤ a + β * w ∧ D w ≤ ENNReal.ofReal (a + β * w) := by
    have h := shift_divergence_le_of_support F W hF hm hW hopt hline w
    have he : optimalOutputEntropy F m - entropy F + β * ((w : ℝ) - m) = a + β * w := by
      unfold a
      ring
    simpa only [D, Q, he] using h
  have hDf (w : ℕ) : D w ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hbound w).2
  have hQ (y : ℕ) : Q y ≠ 0 := by
    apply support_of_finite_divergence (hDf y)
    simpa [shiftLaw_apply] using hf0
  refine ⟨hmean, hQ, ?_⟩
  let C (w : ℕ) := entropy F + a + β * w
  let J (w : ℕ) := entropy F + (D w).toReal
  have hJC (w : ℕ) : J w ≤ C w := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hbound w).2
    rw [ENNReal.toReal_ofReal (hbound w).1] at h
    dsimp [J, C]
    linarith
  have hJ0 (w : ℕ) : 0 ≤ J w := add_nonneg (entropy_nonneg _) ENNReal.toReal_nonneg
  have hCsum : HasSum (fun w => (W w).toReal * C w) (entropy Q) := by
    have hs := ((pmf_real_hasSum W).mul_right (entropy F + a)).add
      ((mean_hasSum hWfin).mul_right β)
    rw [hmean, one_mul] at hs
    have he : (fun w => (W w).toReal * C w) =
        fun w : ℕ => (W w).toReal * (entropy F + a) + ((W w).toReal * (w : ℝ)) * β := by
      funext w
      dsimp [C]
      ring
    rw [he, show entropy Q = (entropy F + a) + m * β by
      change entropy (additiveOutput W F) = _
      rw [hopt]
      dsimp [a]
      ring]
    exact hs
  have hJs : Summable (fun w => (W w).toReal * J w) :=
    hCsum.summable.of_nonneg_of_le (fun w => mul_nonneg ENNReal.toReal_nonneg (hJ0 w))
      (fun w => mul_le_mul_of_nonneg_left (hJC w) ENNReal.toReal_nonneg)
  have hJsum : HasSum (fun w => (W w).toReal * J w) (entropy Q) := by
    apply hJs.hasSum_iff.mpr
    have h : ENNReal.ofReal (∑' w, (W w).toReal * J w) = ENNReal.ofReal (entropy Q) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun w => mul_nonneg ENNReal.toReal_nonneg (hJ0 w)) hJs]
      simp_rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (W.apply_ne_top _)]
      exact average_cross hF hWfin rfl hQ hDf
    have hh := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_ofReal (tsum_nonneg (fun w => mul_nonneg ENNReal.toReal_nonneg (hJ0 w))),
      ENNReal.toReal_ofReal (entropy_nonneg _)] at hh
    exact hh
  have hzero := hCsum.sub hJsum
  rw [sub_self] at hzero
  intro w hw
  have hn (i : ℕ) : 0 ≤ (W i).toReal * C i - (W i).toReal * J i :=
    sub_nonneg.mpr (mul_le_mul_of_nonneg_left (hJC i) ENNReal.toReal_nonneg)
  have hle := hzero.summable.le_tsum w (fun i _ => hn i)
  rw [hzero.tsum_eq] at hle
  have heq := le_antisymm hle (hn w)
  have hwp := ENNReal.toReal_pos hw (W.apply_ne_top w)
  have hh : C w = J w := mul_left_cancel₀ hwp.ne' (sub_eq_zero.mp heq)
  dsimp [C, J, a] at hh
  change (D w).toReal = _
  linarith

end FifoFeedback
