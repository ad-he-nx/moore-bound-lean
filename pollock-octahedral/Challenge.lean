module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.Card

/-! # Finite verification for seven octahedral numbers -/

@[expose] public section

namespace Pollock

def oct (n : ℕ) : ℕ := (2*n^3+n)/3

def Rep (k N : ℕ) : Prop := ∃ x : Fin k → ℕ, N = ∑ i, oct (x i)

def Band (k A D : ℕ) : Prop := ∀ n : ℕ, A ≤ n → n ≤ D → Rep k n

end Pollock

namespace Octahedral

def octahedral (n : ℕ) := n * (2*n^2+1) / 3

def Positive (k n : ℕ) : Prop :=
  ∃ t : Fin k → ℕ, (∀ i, 0 < t i) ∧ n = ∑ i, octahedral (t i)

end Octahedral

namespace Pollock.PositiveDraft

open Octahedral

def exceptions85 : List ℕ := [
  1,2,3,4,5,6,8,9,10,11,13,14,15,16,18,19,20,21,23,24,26,28,29,31,33,34,
  36,38,39,41,44,46,47,49,51,52,54,56,57,59,62,64,67,69,72,74,77,82,85,87,
  90,92,95,99,100,105,110,112,117,123,125,128,130,135,138,143,148,153,161,
  166,171,174,176,178,191,196,201,204,209,212,214,217,219,244,250]

def PosBand (k a b : ℕ) := ∀ n : ℕ, a ≤ n → n ≤ b → Positive k n

theorem exceptions_card : exceptions85.toFinset.card = 85 := by sorry

namespace Tiles.Checked

theorem four : PosBand 4 70000000 2999999999 := by sorry

theorem positive : PosBand 7 251 93209219297258917314350907124 := by sorry

theorem nonnegative : Band 7 0 93209219297258917314350907124 := by sorry

theorem classified {n : ℕ} (lo : 1 ≤ n) (hi : n ≤ 93209219297258917314350907124) :
    ¬ Positive 7 n ↔ n ∈ exceptions85 := by sorry

end Tiles.Checked
end Pollock.PositiveDraft
