module

public import NilpotentLoops.TowerMassReduction

/-! For the bottom automorphisms of order at most two, inconsistency of
lower equations can be detected on pairs of array positions. -/

@[expose] public section

namespace NilpotentLoops.Tower

variable {X : Type} {Q : Loop X}

def lowerRhs (r : Relabel.All Q Bit) (x y : X) : Bit :=
  r.shift (Q.mul x y) - r.shift x - r.shift y

def LowerSymmetric (r : Relabel.All Q Bit) : Prop :=
  ∀ x y, lowerRhs r (r.p x) (r.p y) = lowerRhs r x y

theorem necessary_lowerSymmetric (r : Relabel.All Q Bit) (hr : ∀ x, r.p (r.p x) = x)
    (h : Cochain Q Bit) (hf : LowerEquation r h) : LowerSymmetric r := by
  intro x y
  have h₁ := hf (r.p x) (r.p y)
  have h₂ := hf x y
  change h.eval (r.p (r.p x)) (r.p (r.p y)) - h.eval (r.p x) (r.p y) = _ at h₁
  rw [hr,hr,bit_sub] at h₁
  rw [LowerEquation] at hf
  change h.eval (r.p x) (r.p y) - h.eval x y = _ at h₂
  rw [bit_sub] at h₂
  change _ = _ at h₁ h₂
  rw [lowerRhs,lowerRhs,← h₁,← h₂,add_comm]

theorem necessary_identity_shift (r : Relabel.All Q Bit) (hr : ∀ x, r.p x = x)
    (h : Cochain Q Bit) (hf : LowerEquation r h) : AdditiveBit Q r.shift := by
  intro x y
  have he := hf x y
  change h.eval (r.p x) (r.p y) - h.eval x y = _ at he
  rw [hr,hr,sub_self] at he
  linear_combination -he

variable [Fintype X] [DecidableEq X] {n m : Nat}

theorem upperMass_zero_of_impossible (l : PointLabels Q.one n) (p : PointLabels (Q.one,(0 : Bit)) m)
    (r : Relabel.All Q Bit) (h : ∀ θ : Cochain Q Bit, ¬ LowerEquation r θ) : upperMass l p r = 0 := by
  apply upperMass_eq_zero l p r
  rw [lowerFixedCount_eq_card]
  have : IsEmpty (MulAction.fixedBy (Lower Q) r) :=
    ⟨fun x => h x.1.1 ((lower_push_eq_iff r x.1.1).mp (congrArg Subtype.val x.2))⟩
  exact Nat.card_eq_zero.mpr (Or.inl inferInstance)

theorem upperMass_zero_of_asymmetric (l : PointLabels Q.one n) (p : PointLabels (Q.one,(0 : Bit)) m)
    (r : Relabel.All Q Bit) (hr : ∀ x, r.p (r.p x) = x) (hbad : ¬ LowerSymmetric r) : upperMass l p r = 0 :=
  upperMass_zero_of_impossible l p r (fun θ h => hbad (necessary_lowerSymmetric r hr θ h))

theorem upperMass_zero_of_nonhom (l : PointLabels Q.one n) (p : PointLabels (Q.one,(0 : Bit)) m)
    (r : Relabel.All Q Bit) (hr : ∀ x, r.p x = x) (hbad : ¬ AdditiveBit Q r.shift) : upperMass l p r = 0 :=
  upperMass_zero_of_impossible l p r (fun θ h => hbad (necessary_identity_shift r hr θ h))

end NilpotentLoops.Tower

namespace NilpotentLoops.RoundFive

open Tower Loop

/-- The nonidentity involutions in the two bottom automorphism groups. -/
def cycSixInversion : Iso (cyc 6) (cyc 6) where
  toEquiv := permTable ![0,5,4,3,2,1] ![0,5,4,3,2,1] (by decide) (by decide)
  map_one := rfl
  map_mul := by decide

def k3Inversion : Iso k3 k3 where
  toEquiv := permTable ![0,1,5,4,3,2] ![0,1,5,4,3,2] (by decide) (by decide)
  map_one := rfl
  map_mul := by decide

def sixRelabel {Q : Loop (Fin 6)} (p : Iso Q Q) (l : PointLabels Q.one 5)
    (s : Fin 32) : Relabel.All Q Bit :=
  Relabel.fromShift l (Equiv.refl _) p (AddEquiv.refl _) s

end NilpotentLoops.RoundFive
