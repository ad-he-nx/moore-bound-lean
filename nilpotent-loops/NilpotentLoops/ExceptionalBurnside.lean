module

public import NilpotentLoops.RoundFourEval

/-! Each exceptional term counts all central C2-marked extension classes over
the indicated representative and records the actual center size of its quotient. -/

@[expose] public section

namespace NilpotentLoops.RoundFour

open Loop FixedSystem

abbrev ExceptionalMarked (i : ExceptionalIndex) :=
  Cochain.MarkedClasses (Q := (exceptionalRep i).law) (flagGroup 1 [])

theorem exceptionalTerm_spec (i : ExceptionalIndex) :
    exceptionalTerm i = (Nat.card (exceptionalRep i).law.Center, Nat.card (ExceptionalMarked i)) := by
  let spec := exceptionalSpec i
  let _ := spec.decEq
  let _ := spec.fintype
  exact Prod.ext (Loop.centerSize_eq_card _) (binaryCount_eq_card spec.labels
    (exceptionalAutEnumeration i) 1 [])

end NilpotentLoops.RoundFour

namespace NilpotentLoops.RoundFour

open FixedSystem

theorem exceptionalFamilies_distinct (i j : ExceptionalIndex)
    (h : Nonempty (Iso (exceptionalRep i).law (exceptionalRep j).law)) : i = j :=
  exceptional_distinct i j h

theorem exceptionalBases_cover {X : Type} [Finite X] (L : Loop X)
    (hcard : Nat.card X = 12) (hnil : L.CentrallyNilpotent)
    (hc : 2 < Nat.card L.Center) : ∃ i : ExceptionalIndex, Nonempty (Iso L (exceptionalRep i).law) := by
  let _ := Fintype.ofFinite X
  obtain ⟨T,⟨e⟩⟩ := L.nilpotentTable_of_card
    (Nat.card_eq_fintype_card.symm.trans hcard) hnil
  have hz : 2 < Nat.card T.1.1.Center := (finiteCard_of_centerIso e) ▸ hc
  obtain ⟨i,⟨f⟩⟩ := exceptional_complete T hz
  exact ⟨i,⟨e.trans f.symm⟩⟩

end NilpotentLoops.RoundFour
