module

public import NilpotentLoops.RoundFourEval
public import NilpotentLoops.TowerElimination

/-! Packed binary elimination specialized to the flag equations. -/

@[expose] public section

namespace NilpotentLoops.FixedSystem

open Affine

variable {X : Type} {Q : Loop X} [DecidableEq X] {n k : Nat}

def binaryNumberPacked (l : PointLabels Q.one n) (a : Iso Q Q)
    (b : AddAut (Kernel 2 k)) : Nat :=
  PackedBinary.count (Variables n k) (rows sparseBinary l a b)

theorem binaryNumberPacked_eq (l : PointLabels Q.one n) (a : Iso Q Q)
    (b : AddAut (Kernel 2 k)) : binaryNumberPacked l a b = number sparseBinary l a b :=
  PackedBinary.count_eq_count (Variables n k) _

def binaryCountPacked (l : PointLabels Q.one n) (a : AutEnumeration Q) (r : Nat)
    (ranks : List Nat) : Nat :=
  average (flagGroup r ranks) (.ofAut a) (flagEnumeration r ranks) n
    (fun p b => binaryNumberPacked l p (Multiplicative.toAdd b.1))

theorem binaryCountPacked_eq [Fintype X] (l : PointLabels Q.one n)
    (a : AutEnumeration Q) (r : Nat) (ranks : List Nat) :
    binaryCountPacked l a r ranks = binaryCount l a r ranks := by
  simp only [binaryCountPacked, binaryCount, binaryNumberPacked_eq]

end NilpotentLoops.FixedSystem

namespace NilpotentLoops.RoundFour

open Loop FixedSystem

def sixBinaryPacked (r : Nat) (ranks : List Nat) : Nat :=
  let l := PointLabels.zmod 5
  binaryCountPacked l (AutEnumeration.literal (cyc 6) l) r ranks +
    binaryCountPacked l (AutEnumeration.literal k2 l) r ranks +
    binaryCountPacked l (AutEnumeration.literal k3 l) r ranks

def threeBinaryPacked (r : Nat) (ranks : List Nat) : Nat :=
  let l := PointLabels.zmod 2
  binaryCountPacked l (AutEnumeration.literal (cyc 3) l) r ranks

theorem sixBinaryPacked_eq (r : Nat) (ranks : List Nat) :
    sixBinaryPacked r ranks = sixBinary r ranks := by
  let l := PointLabels.zmod 5
  exact congrArg₂ (fun a b : Nat => a+b) (congrArg₂ (fun a b : Nat => a+b)
    (binaryCountPacked_eq (Q := cyc 6) l (AutEnumeration.literal (cyc 6) l) r ranks)
    (binaryCountPacked_eq (Q := k2) l (AutEnumeration.literal k2 l) r ranks))
    (binaryCountPacked_eq (Q := k3) l (AutEnumeration.literal k3 l) r ranks)

theorem threeBinaryPacked_eq (r : Nat) (ranks : List Nat) :
    threeBinaryPacked r ranks = threeBinary r ranks := by
  let l := PointLabels.zmod 2
  exact binaryCountPacked_eq (Q := cyc 3) l (AutEnumeration.literal (cyc 3) l) r ranks

end NilpotentLoops.RoundFour
