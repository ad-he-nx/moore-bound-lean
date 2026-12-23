module

public import NilpotentLoops.RoundFourEval

/-! A normalized cochain on a one-element base has no entries to choose. -/

@[expose] public section

namespace NilpotentLoops.Cochain

open FixedSystem

theorem markedClasses_card_of_subsingleton {X A : Type} [Subsingleton X]
    [AddCommGroup A] (Q : Loop X) (B : Allowed A) :
    Nat.card (MarkedClasses (Q := Q) B) = 1 := by
  let zero : Cochain Q A := ⟨fun _ _ => 0, fun _ => rfl, fun _ => rfl⟩
  have hzero (h : Cochain Q A) : h = zero :=
    Cochain.ext _ _ (fun x y => (congrArg (fun z => h.eval z y) (Subsingleton.elim x Q.one)).trans
      (h.eval_one_left y))
  let eqv : MarkedClasses (Q := Q) B ≃ Unit :=
    ⟨fun _ => (), fun _ => Quotient.mk _ zero, fun q => Quotient.inductionOn q (fun h =>
      congrArg (Quotient.mk (MulAction.orbitRel _ _)) (hzero h).symm), fun _ => rfl⟩
  exact (Nat.card_congr eqv).trans (by simp)

end NilpotentLoops.Cochain

namespace NilpotentLoops.RoundFour

open Loop FixedSystem

theorem oneMixed_eq_one (r : Nat) (ranks : List Nat) : oneMixed r ranks = 1 := by
  rw [oneMixed, mixedCount_eq_card]
  exact Cochain.markedClasses_card_of_subsingleton triv _

end NilpotentLoops.RoundFour
