module

public import Mathlib.Data.Nat.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Monotone.Basic

@[expose] public section


/-!
# FIFO recursions in slots

Packet indices start at zero. Departure index zero is the initial time.
The departure of packet `i` is therefore `departure a s (i + 1)`.
-/

namespace FifoFeedback

open scoped BigOperators

def departure (a s : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => max (a i) (departure a s i) + s i

@[simp] theorem departure_zero (a s : ℕ → ℕ) : departure a s 0 = 0 := rfl

@[simp] theorem departure_succ (a s : ℕ → ℕ) (i : ℕ) :
    departure a s (i + 1) = max (a i) (departure a s i) + s i := rfl

theorem arrival_le_departure (a s : ℕ → ℕ) (i : ℕ) :
    a i ≤ departure a s (i + 1) := by
  rw [departure_succ]
  exact (le_max_left _ _).trans (Nat.le_add_right _ _)

theorem departure_mono (a s : ℕ → ℕ) : Monotone (departure a s) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [departure_succ]
  exact (le_max_right _ _).trans (Nat.le_add_right _ _)

theorem departure_strictMono (a s : ℕ → ℕ) (hs : ∀ i, 0 < s i) :
    StrictMono (departure a s) := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [departure_succ]
  have hi := hs i
  have hmax := le_max_right (a i) (departure a s i)
  omega

theorem departure_congr_prefix {a a' s s' : ℕ → ℕ} {n : ℕ}
    (ha : ∀ i < n, a i = a' i) (hs : ∀ i < n, s i = s' i) :
    departure a s n = departure a' s' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [departure_succ, departure_succ, ha n (Nat.lt_succ_self _),
      hs n (Nat.lt_succ_self _),
      ih (fun i hi => ha i (by omega)) (fun i hi => hs i (by omega))]

def spaced (floor : ℕ) (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => a 0
  | i + 1 => max (a (i + 1)) (spaced floor a i + floor)

theorem spaced_add_le_succ (floor : ℕ) (a : ℕ → ℕ) (i : ℕ) :
    spaced floor a i + floor ≤ spaced floor a (i + 1) :=
  le_max_right _ _

theorem floor_mul_le_spaced (floor : ℕ) (a : ℕ → ℕ) (i : ℕ) :
    i * floor ≤ spaced floor a i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.succ_mul]
    exact (Nat.add_le_add_right ih _).trans (spaced_add_le_succ floor a i)

theorem departure_spaced (floor : ℕ) (a s : ℕ → ℕ) (hs : ∀ i, floor ≤ s i) (i : ℕ) :
    departure (spaced floor a) s i = departure a s i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have h₂ : spaced floor a i + floor ≤ departure (spaced floor a) s (i + 1) := by
        rw [departure_succ]
        exact Nat.add_le_add (le_max_left _ _) (hs i)
      rw [departure_succ (spaced floor a) s (i + 1), departure_succ a s (i + 1), ← ih]
      change max (max (a (i + 1)) (spaced floor a i + floor))
          (departure (spaced floor a) s (i + 1)) + s (i + 1) =
        max (a (i + 1)) (departure (spaced floor a) s (i + 1)) + s (i + 1)
      rw [max_assoc, max_eq_right h₂]

def normalizeArrivals (floor : ℕ) (a : ℕ → ℕ) (i : ℕ) : ℕ :=
  spaced floor a i - i * floor

theorem normalizeArrivals_mono (floor : ℕ) (a : ℕ → ℕ) :
    Monotone (normalizeArrivals floor a) := by
  apply monotone_nat_of_le_succ
  intro i
  have h := spaced_add_le_succ floor a i
  unfold normalizeArrivals
  rw [Nat.succ_mul]
  omega

def inflateArrivals (floor : ℕ) (a : ℕ → ℕ) (i : ℕ) : ℕ :=
  a i + i * floor

theorem inflateArrivals_strictMono {floor : ℕ} {a : ℕ → ℕ}
    (hf : 0 < floor) (ha : Monotone a) : StrictMono (inflateArrivals floor a) := by
  apply strictMono_nat_of_lt_succ
  intro i
  have h := ha (Nat.le_succ i)
  change a i ≤ a (i + 1) at h
  unfold inflateArrivals
  rw [Nat.succ_mul]
  omega

theorem inflate_normalize (floor : ℕ) (a : ℕ → ℕ) (i : ℕ) :
    inflateArrivals floor (normalizeArrivals floor a) i = spaced floor a i := by
  exact Nat.sub_add_cancel (floor_mul_le_spaced floor a i)

theorem departure_inflate (floor : ℕ) (a s : ℕ → ℕ) (i : ℕ) :
    departure (inflateArrivals floor a) (fun j => s j + floor) i =
      departure a s i + i * floor := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [departure_succ, ih, departure_succ, Nat.succ_mul]
    unfold inflateArrivals
    rw [← Nat.add_max_add_right]
    omega

theorem departure_normalize (floor : ℕ) (a s : ℕ → ℕ) (hs : ∀ i, floor ≤ s i) (i : ℕ) :
    departure (normalizeArrivals floor a) (fun j => s j - floor) i + i * floor =
      departure a s i := by
  rw [← departure_inflate]
  rw [show inflateArrivals floor (normalizeArrivals floor a) = spaced floor a
    from funext (inflate_normalize floor a)]
  rw [show (fun j => s j - floor + floor) = s
    from funext (fun j => Nat.sub_add_cancel (hs j))]
  exact departure_spaced floor a s hs i

def residualArrivals (a s : ℕ → ℕ) (cut j : ℕ) : ℕ :=
  a (cut + j) - departure a s cut

theorem residualArrivals_mono {a s : ℕ → ℕ} (ha : Monotone a) (cut : ℕ) :
    Monotone (residualArrivals a s cut) := by
  intro i j hij
  exact Nat.sub_le_sub_right (ha (Nat.add_le_add_left hij _)) _

theorem departure_residual (a s : ℕ → ℕ) (cut j : ℕ) :
    departure (residualArrivals a s cut) (fun k => s (cut + k)) j =
      departure a s (cut + j) - departure a s cut := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [departure_succ, ih, Nat.add_succ, departure_succ]
    unfold residualArrivals
    have h := departure_mono a s (Nat.le_add_right cut j)
    by_cases hj : a (cut + j) ≤ departure a s (cut + j)
    · rw [max_eq_right hj, max_eq_right (Nat.sub_le_sub_right hj _)]
      omega
    · have hj' := le_of_not_ge hj
      rw [max_eq_left hj', max_eq_left (Nat.sub_le_sub_right hj' _)]
      omega

/-- Maximal waiting in a finite run can be expressed using service suffixes. -/
theorem departure_le_arrival_add_services {a s : ℕ → ℕ} (ha : Monotone a) (n : ℕ) :
    departure a s (n + 1) ≤ a n + (List.range (n + 1)).foldl (fun t i => t + s i) 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [departure_succ, List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    have ha' := ha (Nat.le_succ n)
    rw [← Nat.add_assoc]
    apply Nat.add_le_add_right
    exact max_le (Nat.le_add_right _ _) (ih.trans (Nat.add_le_add_right ha' _))

/-- Cumulative service bounds the departure when all arrivals so far
are bounded by the last arrival time. -/
theorem departure_le_arrival_add_sum {a s : ℕ → ℕ} (ha : Monotone a) (n : ℕ) :
    departure a s (n + 1) ≤ a n + ∑ i ∈ Finset.range (n + 1), s i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [departure_succ, Finset.sum_range_succ, ← Nat.add_assoc]
    apply Nat.add_le_add_right
    exact max_le (Nat.le_add_right _ _) (ih.trans
      (Nat.add_le_add_right (show a n ≤ a (n + 1) from ha (Nat.le_succ n)) _))

end FifoFeedback
