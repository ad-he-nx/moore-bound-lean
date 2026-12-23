module

public import Mathlib.Data.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Ring

@[expose] public section


/-! # The one-slot identity for geometric arrivals and service -/

namespace FifoFeedback

open scoped BigOperators

/-- The first summand corresponds to an empty queue. Every positive queue
length contributes with the probability that the service continues. -/
theorem geometric_batch_polynomial (p s : ℝ) (k : ℕ) :
    (p * s) ^ k + (1 - s) * ∑ j ∈ Finset.range k,
      p ^ (j + 1) * (p * s) ^ (k - (j + 1)) = p ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have h (j : ℕ) (hj : j ∈ Finset.range k) :
        p ^ (j + 1) * (p * s) ^ (k + 1 - (j + 1)) =
          (p ^ (j + 1) * (p * s) ^ (k - (j + 1))) * (p * s) := by
      rw [show k + 1 - (j + 1) = (k - (j + 1)) + 1 by
        have := Finset.mem_range.mp hj
        omega, pow_succ (p * s)]
      ring
    rw [Finset.sum_congr rfl h, ← Finset.sum_mul]
    simp only [Nat.sub_self, pow_zero, mul_one]
    calc
      _ = ((p * s) ^ k + (1 - s) * ∑ j ∈ Finset.range k,
          p ^ (j + 1) * (p * s) ^ (k - (j + 1))) * (p * s) +
            (1 - s) * p ^ (k + 1) := by ring
      _ = _ := by rw [ih, pow_succ]; ring

/-- After a slot without a departure, adding an independent geometric batch
restores the original queue-length mass, scaled by the slot survival mass. -/
theorem geometric_batch_stationary_mass (p s : ℝ) (k : ℕ) :
    (1 - p) * (1 - p * s) * (p * s) ^ k +
      ∑ j ∈ Finset.range k, ((1 - p) * p ^ (j + 1) * (1 - s)) *
        ((1 - p * s) * (p * s) ^ (k - (j + 1))) =
      (1 - p * s) * ((1 - p) * p ^ k) := by
  calc
    _ = ((1 - p) * (1 - p * s)) * ((p * s) ^ k + (1 - s) * ∑ j ∈ Finset.range k,
      p ^ (j + 1) * (p * s) ^ (k - (j + 1))) := by
        simp only [mul_add, Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        ring
    _ = _ := by rw [geometric_batch_polynomial]; ring

end FifoFeedback
