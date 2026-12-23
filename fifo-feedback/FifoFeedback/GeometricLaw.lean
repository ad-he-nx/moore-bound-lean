module

public import FifoFeedback.AdditiveOutput
public import FifoFeedback.GeometricBatches
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section


/-! # Geometric masses for the slotted construction -/

namespace FifoFeedback

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

/-- The normalized geometric law with mass `(1 - r) * r ^ k` at `k`. -/
noncomputable def geometricLaw (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) : PMF ℕ := by
  have hsum : HasSum (fun k : ℕ => (1 - r) * r ^ k) 1 := by
    have h := (hasSum_geometric_of_lt_one hr hr1).mul_left (1 - r)
    rw [mul_inv_cancel₀ (sub_ne_zero.mpr hr1.ne')] at h
    exact h
  refine ⟨fun k => ENNReal.ofReal ((1 - r) * r ^ k), ENNReal.summable.hasSum_iff.mpr ?_⟩
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsum.summable,
    hsum.tsum_eq, ENNReal.ofReal_one]

theorem geometricLaw_apply {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (k : ℕ) :
    geometricLaw r hr hr1 k = ENNReal.ofReal ((1 - r) * r ^ k) := rfl

theorem geometricLaw_toReal {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (k : ℕ) :
    (geometricLaw r hr hr1 k).toReal = (1 - r) * r ^ k := by
  rw [geometricLaw_apply, ENNReal.toReal_ofReal (mul_nonneg (sub_nonneg.mpr hr1.le) (pow_nonneg hr _))]

theorem geometricLaw_zero {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) :
    geometricLaw r hr hr1 0 = ENNReal.ofReal (1 - r) := by
  rw [geometricLaw_apply, pow_zero, mul_one]

theorem geometricLaw_succ {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (k : ℕ) :
    geometricLaw r hr hr1 (k + 1) = ENNReal.ofReal r * geometricLaw r hr hr1 k := by
  rw [geometricLaw_apply, geometricLaw_apply, pow_succ, ← ENNReal.ofReal_mul hr]
  congr 1
  ring

theorem geometricLaw_mean {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) :
    mean (geometricLaw r hr hr1) = ENNReal.ofReal (r / (1 - r)) := by
  have hs := (hasSum_coe_mul_geometric_of_norm_lt_one
    (show ‖r‖ < 1 by simpa [Real.norm_eq_abs, abs_of_nonneg hr] using hr1)).mul_left (1 - r)
  have he : HasSum (fun k : ℕ => (1 - r) * r ^ k * k) (r / (1 - r)) := by
    have heq : (1 - r) * (r / (1 - r) ^ 2) = r / (1 - r) := by
      field_simp [ne_of_gt (sub_pos.mpr hr1)]
    rw [heq] at hs
    have h : (fun k : ℕ => (1 - r) * ((k : ℝ) * r ^ k)) = fun k : ℕ => (1 - r) * r ^ k * (k : ℝ) := by
      funext k
      ring
    rwa [h] at hs
  unfold mean
  simp_rw [geometricLaw_apply, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul
    (mul_nonneg (sub_nonneg.mpr hr1.le) (pow_nonneg hr _))]
  exact (ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) he.summable).symm.trans
    (congrArg ENNReal.ofReal he.tsum_eq)

/-- Probability of a stationary queue size after an unsuccessful slot
and an independent arrival batch at the next slot. -/
theorem geometric_failed_slot_mass {p s : ℝ} (hp : 0 ≤ p) (hp1 : p < 1)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (k : ℕ) :
    let hps : p * s < 1 := (mul_le_of_le_one_right hp hs1).trans_lt hp1
    let P := geometricLaw p hp hp1
    let B := geometricLaw (p * s) (mul_nonneg hp hs) hps
    (∑ j ∈ Finset.range (k + 1),
      (if j = 0 then 1 else ENNReal.ofReal (1 - s)) * P j * B (k - j)) =
      ENNReal.ofReal (1 - p * s) * P k := by
  dsimp only
  have hps0 := mul_nonneg hp hs
  have hps : p * s < 1 := (mul_le_of_le_one_right hp hs1).trans_lt hp1
  let P := geometricLaw p hp hp1
  let B := geometricLaw (p * s) hps0 hps
  change (∑ j ∈ Finset.range (k + 1),
      (if j = 0 then 1 else ENNReal.ofReal (1 - s)) * P j * B (k - j)) =
      ENNReal.ofReal (1 - p * s) * P k
  apply (ENNReal.toReal_eq_toReal_iff' (ENNReal.sum_ne_top.mpr (fun j _ =>
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (by split <;> simp) (P.apply_ne_top j))
      (B.apply_ne_top _))) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (P.apply_ne_top _))).mp
  rw [ENNReal.toReal_sum (fun j _ =>
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (by split <;> simp) (P.apply_ne_top j))
      (B.apply_ne_top _)), ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hps.le)]
  rw [Finset.sum_range_succ']
  have hP (j : ℕ) : (P j).toReal = (1 - p) * p ^ j := geometricLaw_toReal hp hp1 j
  have hB (j : ℕ) : (B j).toReal = (1 - p * s) * (p * s) ^ j := geometricLaw_toReal hps0 hps j
  simp only [if_true, one_mul, Nat.sub_zero, Nat.succ_ne_zero, if_false]
  simp_rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hs1), hP, hB]
  simpa only [pow_zero, mul_one, ENNReal.toReal_one, mul_comm (1 - s), mul_assoc, Nat.succ_eq_add_one] using
    (add_comm _ _).trans (geometric_batch_stationary_mass p s k)

end FifoFeedback
