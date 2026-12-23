module

public import Mathlib.Data.List.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! Assemble already checked numerical sublists without unfolding the
summand on the other sublists. -/

@[expose] public section

namespace NilpotentLoops

inductive SumCertificate {X : Type} (f : X → Nat) : List (List X) → Nat → Prop
  | nil : SumCertificate f [] 0
  | cons {l : List X} {ls : List (List X)} {a b : Nat} :
    (l.map f).sum = a → SumCertificate f ls b → SumCertificate f (l :: ls) (a+b)

theorem SumCertificate.sound {X : Type} {f : X → Nat} {ls : List (List X)} {n : Nat}
    (h : SumCertificate f ls n) : (ls.flatten.map f).sum = n := by
  induction h with
  | nil => rfl
  | cons h _ ih => rw [List.flatten_cons, List.map_append,List.sum_append,h,ih]

end NilpotentLoops
