module

public import NilpotentLoops.ThreeAbelianSmall
public import NilpotentLoops.ThreeAbelianVector
public import NilpotentLoops.ThreeNonabelianCyclic
public import NilpotentLoops.ThreeNonabelianKlein

/-! The central-three contribution, checked through its five quotient rows. -/

@[expose] public section

namespace NilpotentLoops.RoundFour

open FixedSystem Loop ThreeNumeric CatalogData

attribute [local irreducible] eightTerm ternaryCount order8C4Exact order8V4Exact order8C4 order8V4

private theorem ordinaryC8 : eightTerm (.inr 0) = 13677373682021341124 := by
  have h := ternaryCount_eq_card (Q := cyc 8) (PointLabels.zmod 7) cyclicEightFast
  exact (eightTerm_eq_card (.inr 0)).trans (h.symm.trans C8_value)

private theorem ordinaryC4C2 : eightTerm (.inr 1) = 6838686909099954364 := by
  have h := ternaryCount_eq_card (Q := c4c2) ⟨finProdFinEquiv,rfl⟩ fourTwoEightFast
  exact (eightTerm_eq_card (.inr 1)).trans (h.symm.trans C4C2_value)

private theorem ordinaryV8 : eightTerm (.inr 2) = 325651771044586244 := by
  have h := ternaryCount_eq_card (Q := v8) v8Labels (vectorEightAut (flagEnumeration 3 []))
  exact (eightTerm_eq_card (.inr 2)).trans (h.symm.trans V8_value)

private theorem repr : orderEightEnumeration.values =
    (((order8C4Exact.attach.map (Sum.inl : Member order8C4Exact → Member order8C4Exact ⊕ Member order8V4Exact)
      ++ order8V4Exact.attach.map Sum.inr).map Sum.inl) ++
      (List.finRange 3).map Sum.inr) := rfl

private theorem sum_three_lists {A B : Type} (xs : List A) (ys : List B)
    (f : (A ⊕ B) ⊕ Fin 3 → Nat) :
    ((((xs.map Sum.inl ++ ys.map Sum.inr).map Sum.inl) ++ (List.finRange 3).map Sum.inr).map f).sum =
    (xs.map fun a => f (.inl (.inl a))).sum + (ys.map fun b => f (.inl (.inr b))).sum +
    (f (.inr 0) + (f (.inr 1) + f (.inr 2))) := by
  rw [show List.finRange 3 = [0,1,2] by decide]
  simp only [List.map_append,List.map_map,List.sum_append,Function.comp_def,List.map_cons,
    List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]

private theorem add_five {a b c d e A B C D E N : Nat}
    (ha : a = A) (hb : b = B) (hc : c = C) (hd : d = D) (he : e = E)
    (h : A + B + (C + (D + E)) = N) :
    a + b + (c + (d + e)) = N := by
  subst a b c d e
  exact h

attribute [local irreducible] orderEightEnumeration centralThree in
private theorem join_split
    (h : centralThree = (orderEightEnumeration.values.map eightTerm).sum) :
    centralThree =
    (order8C4Exact.attach.map (fun h => eightTerm (.inl (.inl h)))).sum +
    (order8V4Exact.attach.map (fun h => eightTerm (.inl (.inr h)))).sum +
    (eightTerm (.inr 0) + (eightTerm (.inr 1) + eightTerm (.inr 2))) :=
  h.trans ((congrArg (fun xs : List OrderEightIndex => (xs.map eightTerm).sum) repr).trans
    (@sum_three_lists (Member order8C4Exact) (Member order8V4Exact) order8C4Exact.attach order8V4Exact.attach eightTerm))

theorem centralThree_split : centralThree =
    (order8C4Exact.attach.map (fun h => eightTerm (.inl (.inl h)))).sum +
    (order8V4Exact.attach.map (fun h => eightTerm (.inl (.inr h)))).sum +
    (eightTerm (.inr 0) + (eightTerm (.inr 1) + eightTerm (.inr 2))) :=
  join_split rfl

attribute [local irreducible] centralThree in
theorem three_value_kernel : centralThree = 2318640494101035419767 :=
  centralThree_split.trans <| add_five ThreeNumeric.cyclic_value ThreeNumeric.klein_value
    ordinaryC8 ordinaryC4C2 ordinaryV8 (by decide +kernel)

end NilpotentLoops.RoundFour
