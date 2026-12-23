module

public import FifoFeedback.GeometricBlocks
public import FifoFeedback.IdleSupport

@[expose] public section


/-! # Optimal independent departures for normalized geometric service -/

namespace FifoFeedback

open scoped ENNReal

private theorem geometric_cross_sum (P : PMF ℕ) (hP : mean P ≠ ⊤) {r : ℝ}
    (hr : 0 < r) (hr1 : r < 1) :
    HasSum (fun k : ℕ => (P k).toReal * -Real.log (geometricLaw r hr.le hr1 k).toReal)
      (-Real.log (1 - r) - (mean P).toReal * Real.log r) := by
  have h := ((pmf_real_hasSum P).mul_right (-Real.log (1 - r))).add
    ((mean_hasSum hP).mul_right (-Real.log r))
  rw [one_mul] at h
  have he : -Real.log (1 - r) + (mean P).toReal * -Real.log r =
      -Real.log (1 - r) - (mean P).toReal * Real.log r := by ring
  rw [he] at h
  have heq : (fun k : ℕ => (P k).toReal * -Real.log (1 - r) +
      (P k).toReal * (k : ℝ) * -Real.log r) =
      fun k => (P k).toReal * -Real.log (geometricLaw r hr.le hr1 k).toReal := by
    funext k
    rw [geometricLaw_toReal, Real.log_mul (sub_pos.mpr hr1).ne' (pow_ne_zero _ hr.ne'),
      Real.log_pow]
    ring
  rwa [heq] at h

/-- The normalized geometric law maximizes entropy among natural-valued
laws with the same mean or a smaller mean. -/
theorem entropy_le_geometric_of_mean_le (P : PMF ℕ) (hP : mean P ≠ ⊤) {r : ℝ}
    (hr : 0 < r) (hr1 : r < 1) (hm : mean P ≤ mean (geometricLaw r hr.le hr1)) :
    entropy P ≤ entropy (geometricLaw r hr.le hr1) := by
  let Q := geometricLaw r hr.le hr1
  have hQ : mean Q ≠ ⊤ := by rw [geometricLaw_mean]; exact ENNReal.ofReal_ne_top
  have he (k : ℕ) : entropyTerm (P k).toReal ≤
      (P k).toReal * -Real.log (Q k).toReal + (Q k).toReal - (P k).toReal := by
    have hQk : 0 < (Q k).toReal := by rw [geometricLaw_toReal]; positivity
    by_cases hPk : (P k).toReal = 0
    · simp [entropyTerm, hPk, hQk.le]
    · have hPpos : 0 < (P k).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hPk)
      have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hQk hPpos)) hPpos.le
      rw [Real.log_div hQk.ne' hPk] at h
      have hmul : (P k).toReal * ((Q k).toReal / (P k).toReal - 1) =
          (Q k).toReal - (P k).toReal := by field_simp
      rw [hmul] at h
      unfold entropyTerm
      linarith
  have hbound := ((geometric_cross_sum P hP hr hr1).add (pmf_real_hasSum Q)).sub (pmf_real_hasSum P)
  have hsum := (entropy_summable hP).tsum_le_tsum he hbound.summable
  rw [hbound.tsum_eq, add_sub_cancel_right] at hsum
  have hQent : entropy Q = -Real.log (1 - r) - (mean Q).toReal * Real.log r := by
    simpa only [entropy, entropyTerm, neg_mul, mul_neg] using (geometric_cross_sum Q hQ hr hr1).tsum_eq
  rw [hQent]
  have hh := mul_le_mul_of_nonpos_right (ENNReal.toReal_mono hQ hm) (Real.log_nonpos hr.le hr1.le)
  exact hsum.trans (by linarith)

/-- For any positive idle budget, normalized geometric service admits an
entropy-maximizing independent output process, realized by ordered schedules. -/
theorem geometric_optimal_exact_blocks {s : ℝ} (hs : 0 < s) (hs1 : s < 1)
    {m : ℝ} (hm : 0 < m) :
    let F := geometricLaw (1 - s) (sub_nonneg.mpr hs1.le) (by linarith)
    ∃ W : PMF ℕ, mean W = ENNReal.ofReal m ∧
      entropy (additiveOutput W F) = optimalOutputEntropy F m ∧
      ∀ n, ∃ α : PMF (Block n), Ordered α ∧
        gapOutput F α = iidBlock (additiveOutput W F) n := by
  dsimp only
  let F := geometricLaw (1 - s) (sub_nonneg.mpr hs1.le) (by linarith)
  let a := 1 / (m + 1 / s)
  have ha : 0 < a := one_div_pos.mpr (by positivity)
  have has : a < s := by
    apply (div_lt_iff₀ (by positivity : 0 < m + 1 / s)).mpr
    have h := mul_div_cancel₀ 1 hs.ne'
    nlinarith [mul_pos hm hs]
  have ha1 : a < 1 := has.trans hs1
  let Q := geometricLaw (1 - a) (by linarith) (by linarith)
  have hF : mean F ≠ ⊤ := by rw [geometricLaw_mean]; exact ENNReal.ofReal_ne_top
  have hQ : mean Q ≠ ⊤ := by rw [geometricLaw_mean]; exact ENNReal.ofReal_ne_top
  have hFM : (mean F).toReal = (1 - s) / s := by
    rw [geometricLaw_mean, sub_sub_cancel, ENNReal.toReal_ofReal (by positivity)]
  have hQM : (mean Q).toReal = (1 - a) / a := by
    rw [geometricLaw_mean, sub_sub_cancel, ENNReal.toReal_ofReal (by positivity)]
  have hM : (mean Q).toReal = m + (mean F).toReal := by
    rw [hQM, hFM]
    have hma : 0 < m + 1 / s := by positivity
    dsimp [a]
    field_simp [hs.ne', hma.ne']
    ring
  have hblocks : ∀ n, ∃ α : PMF (Block n), Ordered α ∧ gapOutput F α = iidBlock Q n :=
    geometric_exact_blocks ha has hs1
  obtain ⟨α, -, hα⟩ := hblocks 1
  let W := α.map (fun a => a 0)
  have hWF : additiveOutput W F = Q := by
    rw [← one_gap, hα, iid_one_gap]
  have hW : mean W ≠ ⊤ := by
    have hh := hQ
    rw [← hWF, mean_additiveOutput] at hh
    exact (ENNReal.add_ne_top.mp hh).1
  have hWm : mean W = ENNReal.ofReal m := by
    have he := hM
    rw [← hWF, mean_additiveOutput, ENNReal.toReal_add hW hF] at he
    rw [← ENNReal.ofReal_toReal hW, show (mean W).toReal = m by linarith]
  have hblocks' : ∀ n, ∃ α : PMF (Block n), Ordered α ∧
      gapOutput F α = iidBlock (additiveOutput W F) n := by
    rw [hWF]
    exact hblocks
  refine ⟨W, hWm, ?_, hblocks'⟩
  rw [hWF]
  apply le_antisymm
  · rw [← hWF]
    exact entropy_le_optimalOutputEntropy F hF hm.le hWm.le
  · obtain ⟨V, hV, hopt⟩ := optimalOutputEntropy_attained F hF hm.le
    rw [← hopt]
    have hVf := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hV
    have hmean : mean (additiveOutput V F) ≤ mean Q := by
      rw [mean_additiveOutput, ← hWF, mean_additiveOutput, hWm]
      exact add_le_add hV le_rfl
    apply entropy_le_geometric_of_mean_le _ _ (sub_pos.mpr ha1) (by linarith) hmean
    rw [mean_additiveOutput]
    exact ENNReal.add_ne_top.mpr ⟨hVf, hF⟩

end FifoFeedback
