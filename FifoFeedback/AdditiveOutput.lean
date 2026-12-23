module

public import FifoFeedback.Operational

@[expose] public section


/-! # Laws and means for the additive idle-time channel -/

namespace FifoFeedback

open Filter
open scoped BigOperators ENNReal Topology

noncomputable def shiftLaw (p : PMF ℕ) (w : ℕ) : PMF ℕ :=
  p.map (fun s => w + s)

theorem shiftLaw_apply (p : PMF ℕ) (w k : ℕ) :
    shiftLaw p w k = if w ≤ k then p (k - w) else 0 := by
  classical
  rw [shiftLaw, PMF.map_apply]
  by_cases h : w ≤ k
  · rw [if_pos h, tsum_eq_single (k - w)]
    · rw [if_pos (Nat.add_sub_of_le h).symm]
    · intro x hx
      rw [if_neg]
      omega
  · rw [if_neg h]
    apply ENNReal.tsum_eq_zero.mpr
    intro x
    rw [if_neg]
    omega

noncomputable def additiveOutput (idle service : PMF ℕ) : PMF ℕ :=
  idle.bind (shiftLaw service)

theorem additiveOutput_comm (idle service : PMF ℕ) :
    additiveOutput idle service = additiveOutput service idle := by
  rw [additiveOutput, additiveOutput]
  calc
    _ = service.bind (fun s => idle.bind (fun w => PMF.pure (w + s))) :=
      PMF.bind_comm idle service (fun w s => PMF.pure (w + s))
    _ = _ := by
      change service.bind (fun s => idle.bind (fun w => PMF.pure (w + s))) =
        service.bind (fun s => idle.bind (fun w => PMF.pure (s + w)))
      congr 1
      funext s
      congr 1
      funext w
      rw [Nat.add_comm w s]

theorem additiveOutput_apply (idle service : PMF ℕ) (k : ℕ) :
    additiveOutput idle service k = ∑ w ∈ Finset.range (k + 1), idle w * service (k - w) := by
  classical
  rw [additiveOutput, PMF.bind_apply]
  simp_rw [shiftLaw_apply]
  rw [tsum_eq_sum (s := Finset.range (k + 1))]
  · apply Finset.sum_congr rfl
    intro w hw
    rw [if_pos (by have := Finset.mem_range.mp hw; omega)]
  · intro w hw
    rw [if_neg (fun h => hw (Finset.mem_range.mpr (Nat.lt_succ_of_le h))), mul_zero]

theorem additiveOutput_toReal (idle service : PMF ℕ) (k : ℕ) :
    (additiveOutput idle service k).toReal =
      ∑ w ∈ Finset.range (k + 1), (idle w).toReal * (service (k - w)).toReal := by
  rw [additiveOutput_apply, ENNReal.toReal_sum]
  · simp_rw [ENNReal.toReal_mul]
  · exact fun w _ => ENNReal.mul_ne_top (idle.apply_ne_top w) (service.apply_ne_top _)

theorem tendsto_additiveOutput {idle : ℕ → PMF ℕ} {w service : PMF ℕ}
    (h : ∀ k, Tendsto (fun j => (idle j k).toReal) atTop (𝓝 (w k).toReal))
    (k : ℕ) :
    Tendsto (fun j => (additiveOutput (idle j) service k).toReal) atTop
      (𝓝 (additiveOutput w service k).toReal) := by
  simpa only [additiveOutput_toReal] using
    (tendsto_finsetSum (Finset.range (k + 1)) (fun j _ => (h j).mul_const (service (k - j)).toReal))

theorem expect_bind {X Y : Type*} (p : PMF X) (κ : X → PMF Y) (f : Y → ℝ≥0∞) :
    ∑' y, (p.bind κ) y * f y = ∑' x, p x * ∑' y, κ x y * f y := by
  simp_rw [PMF.bind_apply, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left, mul_assoc]
  exact ENNReal.tsum_comm

theorem expect_map {X Y : Type*} (p : PMF X) (g : X → Y) (f : Y → ℝ≥0∞) :
    ∑' y, (p.map g) y * f y = ∑' x, p x * f (g x) := by
  classical
  simp_rw [PMF.map_apply, ← ENNReal.tsum_mul_right, ite_mul, zero_mul]
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro x
  rw [tsum_eq_single (g x)]
  · simp
  · intro y hy
    rw [if_neg hy]

theorem mean_additiveOutput (idle service : PMF ℕ) :
    mean (additiveOutput idle service) = mean idle + mean service := by
  unfold mean additiveOutput shiftLaw
  rw [expect_bind]
  simp_rw [expect_map, Nat.cast_add, mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right,
    PMF.tsum_coe, one_mul]
  simp_rw [mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

theorem mean_pure (k : ℕ) : mean (PMF.pure k) = (k : ℝ≥0∞) := by
  classical
  unfold mean
  rw [tsum_eq_single k]
  · simp
  · intro j hj
    rw [PMF.pure_apply_of_ne _ _ hj, zero_mul]

theorem mean_shiftLaw (p : PMF ℕ) (w : ℕ) : mean (shiftLaw p w) = w + mean p := by
  have h := mean_additiveOutput (PMF.pure w) p
  simpa only [additiveOutput, PMF.pure_bind, mean_pure] using h

end FifoFeedback
