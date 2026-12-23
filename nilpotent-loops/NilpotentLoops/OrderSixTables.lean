module

public import NilpotentLoops.OrderEight

/-! Matching the verified order-six census with the literal bases in the paper. -/

@[expose] public section

namespace NilpotentLoops

open Loop CatalogData

set_option maxRecDepth 12000

def loopFromTable {n : Nat} [NeZero n] (m : Fin n → Fin n → Fin n)
    (ho : ∀ x, m 0 x = x ∧ m x 0 = x)
    (hl : ∀ x a b, m x a = m x b → a = b)
    (hr : ∀ x a b, m a x = m b x → a = b) : Loop (Fin n) :=
  ⟨0, m, fun x => (ho x).1, fun x => (ho x).2,
    fun x => Finite.injective_iff_bijective.mp (fun {_ _} he => hl x _ _ he),
    fun x => Finite.injective_iff_bijective.mp (fun {_ _} he => hr x _ _ he)⟩

def k2Array : Fin 6 → Fin 6 → Fin 6 :=
  ![![0,1,2,3,4,5], ![1,0,3,2,5,4], ![2,3,4,5,0,1],
    ![3,2,5,4,1,0], ![4,5,1,0,2,3], ![5,4,0,1,3,2]]

def k3Array : Fin 6 → Fin 6 → Fin 6 :=
  ![![0,1,2,3,4,5], ![1,0,3,2,5,4], ![2,3,4,5,0,1],
    ![3,2,5,4,1,0], ![4,5,0,1,3,2], ![5,4,1,0,2,3]]

def k2 : Loop (Fin 6) := loopFromTable k2Array (by decide) (by decide) (by decide)
def k3 : Loop (Fin 6) := loopFromTable k3Array (by decide) (by decide) (by decide)

def orderSixIndex (i : Fin 3) : Fin order6.length :=
  Fin.cast orderSix_length.symm i

def orderSixK2 : Iso (orderSixRep (orderSixIndex 0)).law k2 := by
  let e : ZMod 3 × ZMod 2 ≃ Fin 6 := finProdFinEquiv
  have h : ∀ x y : ZMod 3 × ZMod 2, e ((orderSixRep (orderSixIndex 0)).law.mul x y) = k2.mul (e x) (e y) := by
    decide
  exact ⟨e, rfl, h⟩

def orderSixK3 : Iso (orderSixRep (orderSixIndex 1)).law k3 := by
  let e : ZMod 3 × ZMod 2 ≃ Fin 6 := finProdFinEquiv
  have h : ∀ x y : ZMod 3 × ZMod 2, e ((orderSixRep (orderSixIndex 1)).law.mul x y) = k3.mul (e x) (e y) := by
    decide
  exact ⟨e, rfl, h⟩

def orderSixCyclic : Iso (orderSixRep (orderSixIndex 2)).law (cyc 6) := by
  let e : ZMod 3 × ZMod 2 ≃ ZMod 6 := finProdFinEquiv.trans
    (permTable ![0,3,2,5,4,1] ![0,5,2,1,4,3] (by decide) (by decide))
  have h : ∀ x y : ZMod 3 × ZMod 2, e ((orderSixRep (orderSixIndex 2)).law.mul x y) = (cyc 6).mul (e x) (e y) := by
    decide
  exact ⟨e, rfl, h⟩

theorem orderSix_bases {X : Type*} [Finite X] (L : Loop X) (hcard : Nat.card X = 6)
    (hn : L.CentrallyNilpotent) :
    Nonempty (Iso L (cyc 6)) ∨ Nonempty (Iso L k2) ∨ Nonempty (Iso L k3) := by
  let _ := Fintype.ofFinite X
  obtain ⟨T, ⟨e⟩⟩ := L.nilpotentTable_of_card (Nat.card_eq_fintype_card.symm.trans hcard) hn
  obtain ⟨i, ⟨f⟩⟩ := orderSix_complete T
  let j := Fin.cast orderSix_length i
  have hji : orderSixIndex j = i := Fin.ext rfl
  have g : Iso L (orderSixRep (orderSixIndex j)).law := e.trans (hji.symm ▸ f.symm)
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := (by decide : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2) j
  rcases hj with he | he | he
  · rw [he] at g
    exact Or.inr (Or.inl ⟨g.trans orderSixK2⟩)
  · rw [he] at g
    exact Or.inr (Or.inr ⟨g.trans orderSixK3⟩)
  · rw [he] at g
    exact Or.inl ⟨g.trans orderSixCyclic⟩

theorem orderSix_three_distinct :
    (¬ Nonempty (Iso k2 k3)) ∧ (¬ Nonempty (Iso k2 (cyc 6))) ∧
      (¬ Nonempty (Iso k3 (cyc 6))) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨e⟩
    have h := orderSix_distinct _ _ ⟨orderSixK2.trans (e.trans orderSixK3.symm)⟩
    exact (by decide : (0 : Nat) ≠ 1) (congrArg Fin.val h)
  · rintro ⟨e⟩
    have h := orderSix_distinct _ _ ⟨orderSixK2.trans (e.trans orderSixCyclic.symm)⟩
    exact (by decide : (0 : Nat) ≠ 2) (congrArg Fin.val h)
  · rintro ⟨e⟩
    have h := orderSix_distinct _ _ ⟨orderSixK3.trans (e.trans orderSixCyclic.symm)⟩
    exact (by decide : (1 : Nat) ≠ 2) (congrArg Fin.val h)

/-- The center-two family uses one of the three specific order-six bases. -/
theorem order12_tower_bases {X : Type*} [Finite X] (F : Loop X) (hcard : Nat.card X = 12)
    (hnil : F.CentrallyNilpotent) (hz : Nat.card F.Center = 2) :
    let Q := (Congruence.centralOrbit (⊤ : AddSubgroup F.Center)).quotient
    Nonempty (Iso Q (cyc 6)) ∨ Nonempty (Iso Q k2) ∨ Nonempty (Iso Q k3) := by
  let H : AddSubgroup F.Center := ⊤
  have hm : Nat.card X = Nat.card (Congruence.centralOrbit H).Carrier * Nat.card F.Center :=
    F.card_center_quotient
  rw [hcard, hz] at hm
  exact orderSix_bases (Congruence.centralOrbit H).quotient (by omega)
    ((F.nilpotent_central_quotient_iff H).mpr hnil)

end NilpotentLoops
