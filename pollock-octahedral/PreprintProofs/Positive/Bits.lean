module

public import PreprintProofs.Positive.Finite
public import PreprintProofs.Pollock.Bits

@[expose] public section


/-! A one-sided certificate for the *positive* sumset. The starting
index of every block has a successor, ruling out zero by construction. -/
namespace Pollock.PositiveDraft
open Octahedral
open Pollock.Bits

def Marks (k m : ℕ) := ∀ n : ℕ, m.testBit n = true → Positive k n

theorem unit_marks : Marks 0 1 := by
  intro n h
  rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at h
  exact ⟨fun _ => 0,fun j => Fin.elim0 j,by simp [h]⟩

theorem none_marked (k : ℕ) : Marks k 0 := by
  intro n h
  simp at h

theorem combine_shifts {k m base : ℕ} (hm : Marks k m) (hb : Marks (k+1) base)
    (start count : ℕ) : Marks (k+1) (shifts m base (start+1) count) := by
  induction count with
  | zero => exact hb
  | succ i ih =>
    intro n h
    rw [shifts,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with prev | next
    · exact ih _ prev
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at next
    have := pos_cons (hm _ next.2) (start+1+i) (by omega)
    rw [oct_eq,Nat.add_sub_of_le next.1] at this
    exact this

theorem positive_batch {k m base : ℕ} (hm : Marks k m) (hb : Marks (k+1) base)
    (start count cap : ℕ) : Marks (k+1) (batch m base (start+1) count cap) := by
  intro n h
  rw [batch,Nat.testBit_and,Bool.and_eq_true] at h
  exact combine_shifts hm hb start count n h.1

theorem positive_band {k m : ℕ} (hm : Marks k m) (a b : ℕ)
    (check : (m >>> a) &&& mask (b+1-a) = mask (b+1-a)) : PosBand k a b := by
  intro n lo hi
  apply hm
  have hn := congrArg (fun t : ℕ => t.testBit (n-a)) check
  have hw : n-a < b+1-a := by omega
  simp only [mask, Nat.testBit_and, Nat.testBit_shiftRight, Nat.one_shiftLeft,
    Nat.testBit_two_pow_sub_one, Nat.add_sub_of_le lo,
    decide_eq_true hw, Bool.and_true] at hn
  exact hn

theorem positive_extend {d t u v : ℕ} (h : PosBand 4 70000000 d)
    (ht : 2*t*(t+1)+70000000 ≤ d)
    (hu : 2*u*(u+1)+70000001 ≤ d+octahedral (t+1))
    (hv : 2*v*(v+1)+70000002 ≤ d+octahedral (t+1)+octahedral (u+1)) :
    PosBand 7 251 (d+octahedral (t+1)+octahedral (u+1)+octahedral (v+1)) := by
  have h7 := extend_positive (extend_positive (extend_positive h t ht) u hu) v hv
  intro n lo hi
  by_cases e : n ≤ 236595731
  · exact seven_start n lo e
  · exact h7 n (by omega) hi

theorem positive_zero {d : ℕ} (h : PosBand 7 251 d) : Band 7 0 d := by
  intro n _ hi
  by_cases lo : n ≤ 250
  · obtain ⟨f,eq⟩ := small_zero lo
    exact ⟨f,by simpa only [oct_eq] using eq⟩
  obtain ⟨f,_,eq⟩ := h n (by omega) hi
  exact ⟨f,by simpa only [oct_eq] using eq⟩

end Pollock.PositiveDraft

