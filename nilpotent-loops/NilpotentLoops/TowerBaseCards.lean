module

public import NilpotentLoops.TowerMassReduction

/-! Cardinalities used in the identity slice. -/

@[expose] public section

namespace NilpotentLoops.Tower

open FixedSystem
open scoped BigOperators

variable {X : Type} {Q : Loop X} [Fintype X] [DecidableEq X] {n m : Nat}

theorem cardLower_eq_count (l : PointLabels Q.one n) :
    Nat.card (Lower Q) = countAvoiding (n*n) [] (pruneEvents (n*n) (centerEvents l)) := by
  rw [countAvoiding_prune_eq]
  have hf (h : Cochain Q Bit) :
      ExactCenter h ↔ Satisfies (ArrayCoords.cells l h) [] ∧
        Avoids (ArrayCoords.cells l h) (centerEvents l) := by
    constructor
    · intro he
      exact ⟨(fun _ hr => nomatch hr), (exactCenter_rows_iff l h).mp he⟩
    · exact fun he => (exactCenter_rows_iff l h).mpr he.2
  exact (Nat.card_congr ((ArrayCoords.cells l).subtypeEquiv hf)).trans
    (countAvoiding_eq_card [] (centerEvents l)).symm

theorem cardData_eq_cardLower (p : PointLabels (Q.one,(0 : Bit)) m) :
    Nat.card (Data Q) = Nat.card (Lower Q) * 2 ^ (m*m) := by
  have : Finite (Cochain Q Bit) := cochain_finite
  let _ := Fintype.ofFinite (Lower Q)
  have (h : Lower Q) : Finite (Cochain h.1.extension Bit) := cochain_finite
  have hc (h : Lower Q) : Nat.card (Cochain h.1.extension Bit) = 2 ^ (m*m) := by
    let l : PointLabels h.1.extension.one m := p
    rw [Nat.card_congr (ArrayCoords.cells l), Nat.card_fun, Nat.card_fin, Nat.card_zmod]
  change Nat.card (Σ h : Lower Q, Cochain h.1.extension Bit) = _
  rw [Nat.card_sigma]
  simp_rw [hc]
  rw [Finset.sum_const_nat (fun _ _ => rfl), Finset.card_univ, ← Nat.card_eq_fintype_card]

def bitHomDecidable (s : X → Bit) : Decidable (AdditiveBit Q s) :=
  inferInstanceAs (Decidable (∀ x y, s (Q.mul x y) = s x + s y))

omit [DecidableEq X] in
theorem bitHom_card_filter (ss : List (X → Bit)) (h : ss.Nodup) (hc : ∀ s, s ∈ ss) :
    Nat.card (BitHom Q) = (ss.filter (fun s => @decide _ (bitHomDecidable (Q := Q) s))).length := by
  let _ : DecidablePred (AdditiveBit Q) := bitHomDecidable
  let f := ss.filter (fun s => @decide _ (bitHomDecidable (Q := Q) s))
  let e : Enumeration (BitHom Q) := ⟨ss.filterMap (fun s => if hs : AdditiveBit Q s then some ⟨s,hs⟩ else none),?_,?_⟩
  · rw [e.card]
    change (ss.filterMap _).length = f.length
    have hl (xs : List (X → Bit)) :
        (xs.filterMap (fun s => if hs : AdditiveBit Q s then some (⟨s,hs⟩ : BitHom Q) else none)).length =
          (xs.filter (fun s => @decide _ (bitHomDecidable (Q := Q) s))).length := by
      induction xs with
      | nil => rfl
      | cons s tail ih =>
        by_cases hs : AdditiveBit Q s <;> simp [hs,ih]
    exact hl ss
  · intro s
    apply List.mem_filterMap.mpr
    exact ⟨s.1,hc s.1,dite_eq_left s.2⟩
  · apply List.Nodup.filterMap _ h
    intro s t u hs ht
    split at hs <;> split at ht
    all_goals simp_all
    exact congrArg Subtype.val (hs.trans ht.symm)

end NilpotentLoops.Tower
