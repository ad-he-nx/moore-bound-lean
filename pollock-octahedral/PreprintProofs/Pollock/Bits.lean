module

public import PreprintProofs.Pollock.Basic
public import Mathlib.Data.Nat.Bitwise

@[expose] public section


/-!
One-sided bit certificates for §2. The shift-and-OR invariant adapts
Chen Yanxi, pollock-octahedral-conjecture, lean/FourBands.lean (Apache-2.0).
This variant allows zero in every layer and supports arbitrary lower cutoffs.
-/
namespace Pollock
namespace Bits

def Sound (k m : ℕ) : Prop := ∀ n, m.testBit n = true → Rep k n

theorem seed : Sound 0 1 := by
  intro n h
  rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at h
  exact ⟨fun _ => 0, by simp [h]⟩

theorem empty (k : ℕ) : Sound k 0 := by
  intro n h
  simp at h

/-- Add one index from the half-open interval [start,start+count). -/
def shifts (m base start : ℕ) : ℕ → ℕ
  | 0 => base
  | i+1 => shifts m base start i ||| (m <<< oct (start+i))

theorem shifts_sound {k m base : ℕ} (hm : Sound k m) (hb : Sound (k+1) base)
    (start count : ℕ) : Sound (k+1) (shifts m base start count) := by
  induction count with
  | zero => exact hb
  | succ i ih =>
    intro n h
    rw [shifts,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with prev | next
    · exact ih _ prev
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at next
    have := add (hm _ next.2) (start+i)
    rwa [Nat.add_sub_of_le next.1] at this

def mask (w : ℕ) : ℕ := (1 <<< w)-1

def batch (m base start count cap : ℕ) : ℕ :=
  shifts m base start count &&& mask cap

theorem batch_sound {k m base : ℕ} (hm : Sound k m) (hb : Sound (k+1) base)
    (start count cap : ℕ) : Sound (k+1) (batch m base start count cap) := by
  intro n h
  rw [batch,Nat.testBit_and,Bool.and_eq_true] at h
  exact shifts_sound hm hb start count n h.1

theorem band {k m : ℕ} (hm : Sound k m) (a b : ℕ)
    (check : (m >>> a) &&& mask (b+1-a) = mask (b+1-a)) : Band k a b := by
  intro n lo hi
  apply hm
  have hn := congrArg (fun t : ℕ => t.testBit (n-a)) check
  have hw : n-a < b+1-a := by omega
  simp only [mask, Nat.testBit_and, Nat.testBit_shiftRight, Nat.one_shiftLeft,
    Nat.testBit_two_pow_sub_one, Nat.add_sub_of_le lo,
    decide_eq_true hw, Bool.and_true] at hn
  exact hn

def layers (cap count : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => batch (layers cap count k) 0 0 count cap

theorem layers_sound (cap count k : ℕ) : Sound k (layers cap count k) := by
  induction k with
  | zero => exact seed
  | succ k ih => exact batch_sound ih (empty _) 0 count cap

set_option maxHeartbeats 4000000 in
theorem five : Band 5 11580 200000 :=
  band (layers_sound 200001 67 5) 11580 200000 (by decide +kernel)

theorem six : Band 6 310 11579 :=
  band (layers_sound 11580 26 6) 310 11579 (by decide +kernel)

theorem seven : Band 7 0 309 :=
  band (layers_sound 310 8 7) 0 309 (by decide +kernel)

/-- A modest unconditional base interval, with no external calculation. -/
theorem first : Band 7 0 20286517812 := by
  have a : Band 6 310 19489731 := join six (extend five 307 (by decide)) (by decide)
  have b : Band 7 11580 20286517812 :=
    extend (extend five 307 (by decide)) 3121 (by decide)
  exact join (join seven (extend a 0 (by decide)) (by decide)) b (by decide)

/-- A single dense four-sum interval suffices for the high part. -/
theorem finish {d t u v : ℕ} (h : Band 4 65285684 d)
    (ht : 2*t^2 + 65285684 ≤ d + 2*t)
    (hu : 2*u^2 + 65285684 ≤ d + oct t + 2*u)
    (hv : 2*v^2 + 65285684 ≤ d + oct t + oct u + 2*v) :
    Band 7 0 (d + oct t + oct u + oct v) :=
  join first (extend (extend (extend h t ht) u hu) v hv) (by decide)

end Bits
end Pollock
