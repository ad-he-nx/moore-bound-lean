module

public import NilpotentLoops.ExceptionalCatalogueTransfer

/-! Center membership for a central extension depends only on the quotient coordinate.
The finite check can therefore work entirely on the quotient points. -/

@[expose] public section

namespace NilpotentLoops.Cochain

variable {X A : Type} {Q : Loop X} [AddCommGroup A]

def assocCondition (h : Cochain Q A) (a b c : X) : Prop :=
  h.eval a b + h.eval (Q.mul a b) c = h.eval b c + h.eval a (Q.mul b c)

private theorem ext_comm (h : Cochain Q A) (x y : X × A) :
    h.extension.mul x y = h.extension.mul y x ↔
    Q.mul x.1 y.1 = Q.mul y.1 x.1 ∧ h.eval x.1 y.1 = h.eval y.1 x.1 := by
  simp only [extension_mul, Prod.mk.injEq]
  apply and_congr_right
  intro _
  rw [add_comm y.2 x.2, add_right_inj]

private theorem ext_assoc (h : Cochain Q A) (x y z : X × A) :
    h.extension.mul (h.extension.mul x y) z = h.extension.mul x (h.extension.mul y z) ↔
    Q.mul (Q.mul x.1 y.1) z.1 = Q.mul x.1 (Q.mul y.1 z.1) ∧ assocCondition h x.1 y.1 z.1 := by
  simp only [extension_mul, Prod.mk.injEq, assocCondition]
  apply and_congr_right
  intro _
  have hleft : x.2 + y.2 + h.eval x.1 y.1 + z.2 + h.eval (Q.mul x.1 y.1) z.1 =
      (x.2 + y.2 + z.2) + (h.eval x.1 y.1 + h.eval (Q.mul x.1 y.1) z.1) := by abel
  have hright : x.2 + (y.2 + z.2 + h.eval y.1 z.1) + h.eval x.1 (Q.mul y.1 z.1) =
      (x.2 + y.2 + z.2) + (h.eval y.1 z.1 + h.eval x.1 (Q.mul y.1 z.1)) := by abel
  rw [hleft,hright,add_right_inj]

def centralCoordinate (h : Cochain Q A) (z : X) : Prop :=
  Q.Central z ∧ (∀ x, h.eval z x = h.eval x z) ∧
    (∀ x y, assocCondition h z x y ∧ assocCondition h x z y ∧ assocCondition h x y z)

theorem centralCoordinate_iff (h : Cochain Q A) (z : X × A) :
    h.extension.Central z ↔ centralCoordinate h z.1 := by
  constructor
  · intro hc
    have hc₁ (x : X) := (ext_comm h z (x,0)).mp (hc.commute (x,0))
    have hc₂ (x y : X) := (ext_assoc h z (x,0) (y,0)).mp (hc.left_assoc (x,0) (y,0))
    have hc₃ (x y : X) := (ext_assoc h (x,0) z (y,0)).mp (hc.mid_assoc (x,0) (y,0))
    have hc₄ (x y : X) := (ext_assoc h (x,0) (y,0) z).mp (hc.right_assoc (x,0) (y,0))
    exact ⟨⟨fun x => (hc₁ x).1, fun x y => (hc₂ x y).1,
      fun x y => (hc₃ x y).1, fun x y => (hc₄ x y).1⟩,
      fun x => (hc₁ x).2, fun x y => ⟨(hc₂ x y).2,(hc₃ x y).2,(hc₄ x y).2⟩⟩
  · rintro ⟨hc,hm,ha⟩
    exact ⟨fun x => (ext_comm h z x).mpr ⟨hc.commute x.1,hm x.1⟩,
      fun x y => (ext_assoc h z x y).mpr ⟨hc.left_assoc x.1 y.1,(ha x.1 y.1).1⟩,
      fun x y => (ext_assoc h x z y).mpr ⟨hc.mid_assoc x.1 y.1,(ha x.1 y.1).2.1⟩,
      fun x y => (ext_assoc h x y z).mpr ⟨hc.right_assoc x.1 y.1,(ha x.1 y.1).2.2⟩⟩

variable [DecidableEq X] [Fintype X] [DecidableEq A] [Fintype A]

instance centralCoordinateDec (h : Cochain Q A) (z : X) : Decidable (centralCoordinate h z) := by
  unfold centralCoordinate assocCondition
  infer_instance

def centralSizeFast (h : Cochain Q A) : Nat :=
  (Finset.univ.filter (centralCoordinate h)).card * Fintype.card A

theorem centralSizeFast_eq (h : Cochain Q A) : centralSizeFast h = h.extension.centerSize := by
  let e : h.extension.Center ≃ {z // centralCoordinate h z} × A :=
    ⟨fun z => (⟨z.1.1,(centralCoordinate_iff h z.1).mp z.2⟩,z.1.2),
      fun z => ⟨(z.1.1,z.2),(centralCoordinate_iff h (z.1.1,z.2)).mpr z.1.2⟩,
      fun _ => rfl,fun _ => rfl⟩
  rw [Loop.centerSize_eq_card, Nat.card_congr e, Nat.card_prod,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

end NilpotentLoops.Cochain
