module

public import NilpotentLoops.Partition
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Tactic.FinCases

/-! The loop catalogues at orders 1, 2, 3 and 4, with executable tables. -/

@[expose] public section

namespace NilpotentLoops

open Function

universe u v w t

namespace Loop

def ofAddGroup (A : Type u) [AddGroup A] : Loop A where
  one := 0
  mul := (· + ·)
  one_mul := zero_add
  mul_one := add_zero
  left_bijective a := (Equiv.addLeft a).bijective
  right_bijective a := (Equiv.addRight a).bijective

theorem ofAddCommGroup_abelian (A : Type u) [AddCommGroup A] : (ofAddGroup A).Abelian :=
  ⟨add_comm, add_assoc⟩

theorem nilpotent_of_abelian {X : Type u} {L : Loop X} (h : L.Abelian) : L.CentrallyNilpotent := by
  refine ⟨1, fun x y => ((Congruence.diagonal L).next_rel_iff x y).mpr ?_⟩
  obtain ⟨z, hz⟩ := (L.right_bijective x).2 y
  exact ⟨z, ⟨h.1 z, h.2 z, fun a b => h.2 a z b, fun a b => h.2 a b z⟩, hz⟩

def triv : Loop (Fin 1) where
  one := 0
  mul _ _ := 0
  one_mul x := Subsingleton.elim _ x
  mul_one x := Subsingleton.elim _ x
  left_bijective _ := ⟨fun _ _ _ => Subsingleton.elim _ _, fun x => ⟨0, Subsingleton.elim _ x⟩⟩
  right_bijective _ := ⟨fun _ _ _ => Subsingleton.elim _ _, fun x => ⟨0, Subsingleton.elim _ x⟩⟩

def cyc (n : Nat) := ofAddGroup (ZMod n)
def klein := ofAddGroup (ZMod 2 × ZMod 2)

theorem cyc_nilpotent (n : Nat) : (cyc n).CentrallyNilpotent :=
  nilpotent_of_abelian (ofAddCommGroup_abelian _)

theorem klein_nilpotent : klein.CentrallyNilpotent :=
  nilpotent_of_abelian (ofAddCommGroup_abelian _)

theorem card_one_iso {X : Type u} (L : Loop X) (h : Nat.card X = 1) :
    Nonempty (Iso L triv) := by
  have : Subsingleton X := (Nat.card_eq_one_iff_unique.mp h).1
  let e : X ≃ Fin 1 := ⟨fun _ => 0, fun _ => L.one, fun _ => Subsingleton.elim _ _,
    fun _ => Subsingleton.elim _ _⟩
  exact ⟨⟨e, rfl, fun _ _ => rfl⟩⟩

theorem card_two_iso {X : Type u} (L : Loop X) (hcard : Nat.card X = 2) :
    Nonempty (Iso L (cyc 2)) := by
  classical
  obtain ⟨a, hne, all, haa⟩ := L.exists_two_elements hcard
  let e : X ≃ ZMod 2 := {
    toFun := fun x => if x = L.one then 0 else 1
    invFun := fun i => if i = 0 then L.one else a
    left_inv := by
      intro x
      rcases all x with he | he <;> simp [he, hne]
    right_inv := by
      intro i
      have hi : i = 0 ∨ i = 1 := by decide +revert
      rcases hi with he | he <;> simp [he, hne] }
  refine ⟨⟨e, by simp [e, cyc, ofAddGroup], ?_⟩⟩
  intro x y
  change e (L.mul x y) = e x + e y
  rcases all x with rfl | rfl <;> rcases all y with rfl | rfl <;>
    simp [e, haa, hne]
  decide

/-- Both nonidentity labels in a three-element loop are forced by cancellation. -/
theorem card_three_iso {X : Type u} [Finite X] (L : Loop X) (hcard : Nat.card X = 3) :
    Nonempty (Iso L (cyc 3)) := by
  classical
  let _ := Fintype.ofFinite X
  obtain ⟨T, ⟨e⟩⟩ := L.normalized_of_card (Nat.card_eq_fintype_card.symm.trans hcard)
  have n0 : T.1.one = (0 : Fin 3) := T.2
  have all (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by decide +revert
  have h00 (i : Fin 3) : T.1.mul 0 i = i :=
    (congrArg (fun a => T.1.mul a i) n0.symm).trans (T.1.one_mul i)
  have h0 (i : Fin 3) : T.1.mul i 0 = i :=
    (congrArg (T.1.mul i) n0.symm).trans (T.1.mul_one i)
  have h11 : T.1.mul 1 1 = 2 := by
    rcases all (T.1.mul 1 1) with h | h | h
    · rcases all (T.1.mul 1 2) with hh | hh | hh
      · exact (by decide : (1 : Fin 3) ≠ 2) (T.1.left_cancel (h.trans hh.symm)) |>.elim
      · exact (by decide : (0 : Fin 3) ≠ 2) (T.1.left_cancel ((h0 1).trans hh.symm)) |>.elim
      · exact (by decide : (1 : Fin 3) ≠ 0) (T.1.right_cancel (hh.trans (h00 2).symm)) |>.elim
    · exact (by decide : (1 : Fin 3) ≠ 0) (T.1.left_cancel (h.trans (h0 1).symm)) |>.elim
    · exact h
  have h12 : T.1.mul 1 2 = 0 := by
    rcases all (T.1.mul 1 2) with h | h | h
    · exact h
    · exact (by decide : (2 : Fin 3) ≠ 0) (T.1.left_cancel (h.trans (h0 1).symm)) |>.elim
    · exact (by decide : (2 : Fin 3) ≠ 1) (T.1.left_cancel (h.trans h11.symm)) |>.elim
  have h21 : T.1.mul 2 1 = 0 := by
    rcases all (T.1.mul 2 1) with h | h | h
    · exact h
    · exact (by decide : (2 : Fin 3) ≠ 0) (T.1.right_cancel (h.trans (h00 1).symm)) |>.elim
    · exact (by decide : (2 : Fin 3) ≠ 1) (T.1.right_cancel (h.trans h11.symm)) |>.elim
  have h22 : T.1.mul 2 2 = 1 := by
    rcases all (T.1.mul 2 2) with h | h | h
    · exact (by decide : (2 : Fin 3) ≠ 1) (T.1.left_cancel (h.trans h21.symm)) |>.elim
    · exact h
    · exact (by decide : (2 : Fin 3) ≠ 0) (T.1.left_cancel (h.trans (h0 2).symm)) |>.elim
  have f : Iso T.1 (cyc 3) := {
    toEquiv := Equiv.refl (Fin 3)
    map_one := n0
    map_mul := by
      intro x y
      rcases all x with rfl | rfl | rfl <;> rcases all y with rfl | rfl | rfl <;>
        first | exact h00 _ | exact h0 _ | exact h11 | exact h12 | exact h21 | exact h22 }
  exact ⟨e.trans f⟩

end Loop

namespace Iso

/-- An isomorphism between additive group loop laws is additive. -/
def toAddEquiv {A : Type u} {B : Type v} [AddGroup A] [AddGroup B]
    (e : Iso (Loop.ofAddGroup A) (Loop.ofAddGroup B)) : A ≃+ B :=
  ⟨e.toEquiv, e.map_mul⟩

end Iso

namespace Cochain

variable {X : Type u} {Q : Loop X} {A : Type v} [AddCommGroup A]
variable {Y : Type w} {R : Loop Y} {B : Type t} [AddCommGroup B]

/-- Transport an extension to chosen representatives of the base and kernel. -/
def rebase (h : Cochain Q A) (q : Iso Q R) (b : A ≃+ B) : Cochain R B where
  eval x y := b (h.eval (q.toEquiv.symm x) (q.toEquiv.symm y))
  left_zero y := by
    have he : q.toEquiv.symm R.one = Q.one := q.symm.map_one
    simp [he]
  right_zero x := by
    have he : q.toEquiv.symm R.one = Q.one := q.symm.map_one
    simp [he]

def rebaseIso (h : Cochain Q A) (q : Iso Q R) (b : A ≃+ B) :
    Iso h.extension (h.rebase q b).extension where
  toEquiv := q.toEquiv.prodCongr b.toEquiv
  map_one := Prod.ext q.map_one (map_zero b)
  map_mul x y := by
    apply Prod.ext
    · exact q.map_mul x.1 y.1
    · change b (x.2 + y.2 + h.eval x.1 y.1) =
        b x.2 + b y.2 + b (h.eval (q.toEquiv.symm (q.toEquiv x.1)) (q.toEquiv.symm (q.toEquiv y.1)))
      simp only [Equiv.symm_apply_apply, map_add]

end Cochain

namespace Loop

def twoByTwo (a : ZMod 2) : Cochain (cyc 2) (ZMod 2) where
  eval x y := if x = 1 ∧ y = 1 then a else 0
  left_zero _ := by simp [cyc, ofAddGroup]
  right_zero _ := by simp [cyc, ofAddGroup]

def twoByTwoSplit : Iso (twoByTwo 0).extension klein := by
  refine ⟨Equiv.refl _, rfl, ?_⟩
  rintro ⟨x, a⟩ ⟨y, b⟩
  change (x + y, a + b + (if x = 1 ∧ y = 1 then 0 else 0)) = (x + y, a + b)
  simp

def twoByTwoCyclic : Iso (twoByTwo 1).extension (cyc 4) := by
  let forward (p : ZMod 2 × ZMod 2) : ZMod 4 := (p.1.val + 2 * p.2.val : Nat)
  let backward (x : ZMod 4) : ZMod 2 × ZMod 2 := (↑(x.val % 2), ↑(x.val / 2))
  have hl : ∀ x, backward (forward x) = x := by decide
  have hr : ∀ x, forward (backward x) = x := by decide
  have hm : ∀ x y, forward ((twoByTwo 1).extension.mul x y) = forward x + forward y := by decide
  exact ⟨⟨forward, backward, hl, hr⟩, rfl, hm⟩

theorem order_four_iso {X : Type u} [Finite X] (L : Loop X) (hcard : Nat.card X = 4)
    (hnil : L.CentrallyNilpotent) :
    Nonempty (Iso L (cyc 4)) ∨ Nonempty (Iso L klein) := by
  obtain ⟨H, hH⟩ := L.central_two_of_prime_power (k := 2) hcard (by omega) hnil
  let C := Congruence.centralOrbit H
  have hc : Nat.card C.Carrier = 2 := by
    have hm : Nat.card X = Nat.card C.Carrier * Nat.card H := L.card_central_quotient H
    rw [hcard, hH] at hm
    omega
  obtain ⟨q⟩ := C.quotient.card_two_iso hc
  obtain ⟨a⟩ := (ofAddGroup H).card_two_iso hH
  let h := (Congruence.sectionArray H).rebase q a.toAddEquiv
  have hi : Iso L h.extension :=
    (Congruence.sectionIso H).symm.trans ((Congruence.sectionArray H).rebaseIso q a.toAddEquiv)
  have hcanon : h = twoByTwo (h.eval 1 1) := by
    apply Cochain.ext
    intro x y
    have hx : x = 0 ∨ x = 1 := by decide +revert
    have hy : y = 0 ∨ y = 1 := by decide +revert
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact h.left_zero 0
    · exact h.left_zero 1
    · exact h.right_zero 1
    · rfl
  rw [hcanon] at hi
  have hv : h.eval 1 1 = 0 ∨ h.eval 1 1 = 1 :=
    (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) _
  rcases hv with hv | hv
  · rw [hv] at hi
    exact Or.inr ⟨hi.trans twoByTwoSplit⟩
  · rw [hv] at hi
    exact Or.inl ⟨hi.trans twoByTwoCyclic⟩

end Loop
end NilpotentLoops
