module

public import Mathlib.Algebra.Group.Equiv.Basic
public import Mathlib.Data.Fintype.Card

/-! Loop laws with no associativity assumption, and their centers. -/

@[expose] public section

namespace NilpotentLoops

open Function

universe u v

structure Loop (X : Type u) where
  one : X
  mul : X → X → X
  one_mul : ∀ x, mul one x = x
  mul_one : ∀ x, mul x one = x
  left_bijective : ∀ x, Bijective (mul x)
  right_bijective : ∀ y, Bijective (fun x => mul x y)

namespace Loop

variable {X : Type u} (L : Loop X)

@[simp] theorem one_mul_eq (x : X) : L.mul L.one x = x := L.one_mul x
@[simp] theorem mul_one_eq (x : X) : L.mul x L.one = x := L.mul_one x

theorem left_cancel {a x y : X} (h : L.mul a x = L.mul a y) : x = y :=
  (L.left_bijective a).1 h

theorem right_cancel {a x y : X} (h : L.mul x a = L.mul y a) : x = y :=
  (L.right_bijective a).1 h

structure Central (z : X) : Prop where
  commute : ∀ x, L.mul z x = L.mul x z
  left_assoc : ∀ x y, L.mul (L.mul z x) y = L.mul z (L.mul x y)
  mid_assoc : ∀ x y, L.mul (L.mul x z) y = L.mul x (L.mul z y)
  right_assoc : ∀ x y, L.mul (L.mul x y) z = L.mul x (L.mul y z)

theorem central_one : L.Central L.one := ⟨by simp, by simp, by simp, by simp⟩

namespace Central

variable {L} {z w : X} (hz : L.Central z) (hw : L.Central w)

include hz hw in
theorem mul : L.Central (L.mul z w) := by
  constructor
  · intro x
    rw [hz.left_assoc, hw.commute x, ← hz.left_assoc, hz.commute x, hz.mid_assoc]
  · intro x y
    rw [hz.left_assoc w x, hz.left_assoc, hw.left_assoc, hz.left_assoc]
  · intro x y
    rw [← hz.mid_assoc x w, hw.mid_assoc, hz.mid_assoc, hz.left_assoc]
  · intro x y
    rw [← hw.right_assoc (L.mul x y) z, hz.right_assoc, hw.right_assoc x (L.mul y z),
      hw.right_assoc]

include hz in
theorem inverse (h : L.mul z w = L.one) : L.Central w := by
  have zw (x : X) : L.mul z (L.mul w x) = x := by
    rw [← hz.left_assoc, h, L.one_mul]
  have wz (x : X) : L.mul z (L.mul x w) = x := by
    rw [← hz.left_assoc, hz.commute x, hz.mid_assoc, h, L.mul_one]
  have move (x y : X) : L.mul z (L.mul x y) = L.mul x (L.mul z y) := by
    rw [← hz.left_assoc, hz.commute x, hz.mid_assoc]
  constructor
  · intro x
    apply L.left_cancel (a := z)
    rw [zw, wz]
  · intro x y
    apply L.left_cancel (a := z)
    rw [← hz.left_assoc, zw, zw]
  · intro x y
    apply L.left_cancel (a := z)
    rw [← hz.left_assoc, wz, move, zw]
  · intro x y
    apply L.left_cancel (a := z)
    rw [wz, move, wz]

include hz in
/-- A central factor in either argument can be taken outside the product. -/
theorem shift (x y : X) : L.mul x (L.mul z y) = L.mul z (L.mul x y) := by
  rw [← hz.mid_assoc, ← hz.commute x, hz.left_assoc]

include hz hw in
theorem mul_shift (x y : X) :
    L.mul (L.mul z x) (L.mul w y) = L.mul (L.mul z w) (L.mul x y) := by
  rw [hz.left_assoc, hw.shift, hz.left_assoc]

end Central

/-- The carrier of the center, as an abelian group written additively. -/
abbrev Center := { z : X // L.Central z }

noncomputable def centerNeg (z : L.Center) : L.Center :=
  ⟨Classical.choose ((L.left_bijective z).2 L.one),
    z.2.inverse (Classical.choose_spec ((L.left_bijective z).2 L.one))⟩

def centerZero : L.Center := ⟨L.one, L.central_one⟩

def centerSum (x y : L.Center) : L.Center := ⟨L.mul x y, x.2.mul y.2⟩

noncomputable instance : AddCommGroup L.Center where
  zero := L.centerZero
  add := L.centerSum
  neg := L.centerNeg
  zero_add _ := Subtype.ext (L.one_mul _)
  add_zero _ := Subtype.ext (L.mul_one _)
  add_assoc x y z := Subtype.ext (x.2.left_assoc y z)
  add_comm x y := Subtype.ext (x.2.commute y)
  neg_add_cancel x := Subtype.ext
    ((x.2.commute _).symm.trans (Classical.choose_spec ((L.left_bijective x).2 L.one)))
  nsmul := @nsmulRec _ ⟨L.centerZero⟩ ⟨L.centerSum⟩
  nsmul_zero := by intros; rfl
  nsmul_succ := by intros; rfl
  zsmul := @zsmulRec _ ⟨L.centerZero⟩ ⟨L.centerSum⟩ ⟨L.centerNeg⟩
    (@nsmulRec _ ⟨L.centerZero⟩ ⟨L.centerSum⟩)
  zsmul_zero' := by intros; rfl
  zsmul_succ' := by intros; rfl
  zsmul_neg' := by intros; rfl

@[simp] theorem center_zero : ((0 : L.Center) : X) = L.one := rfl
@[simp] theorem center_add (x y : L.Center) : ((x + y : L.Center) : X) = L.mul x y := rfl

end Loop

/-- A multiplication- and identity-preserving map between two loop laws. -/
structure Hom {X : Type u} {Y : Type v} (L : Loop X) (K : Loop Y) where
  toFun : X → Y
  map_one : toFun L.one = K.one
  map_mul : ∀ x y, toFun (L.mul x y) = K.mul (toFun x) (toFun y)

namespace Hom

variable {X : Type u} {Y : Type v} {L : Loop X} {K : Loop Y}

instance : CoeFun (Hom L K) (fun _ => X → Y) := ⟨Hom.toFun⟩

theorem map_central (f : Hom L K) (hf : Surjective f) {z : X} (hz : L.Central z) :
    K.Central (f z) := by
  constructor
  · intro x
    obtain ⟨x, rfl⟩ := hf x
    simpa only [f.map_mul] using congrArg f (hz.commute x)
  · intro x y
    obtain ⟨x, rfl⟩ := hf x
    obtain ⟨y, rfl⟩ := hf y
    simpa only [f.map_mul] using congrArg f (hz.left_assoc x y)
  · intro x y
    obtain ⟨x, rfl⟩ := hf x
    obtain ⟨y, rfl⟩ := hf y
    simpa only [f.map_mul] using congrArg f (hz.mid_assoc x y)
  · intro x y
    obtain ⟨x, rfl⟩ := hf x
    obtain ⟨y, rfl⟩ := hf y
    simpa only [f.map_mul] using congrArg f (hz.right_assoc x y)

end Hom

/-- Isomorphisms preserve the loop operation and identity and are bijective. -/
structure Iso {X : Type u} {Y : Type v} (L : Loop X) (K : Loop Y) extends X ≃ Y where
  map_one : toEquiv L.one = K.one
  map_mul : ∀ x y, toEquiv (L.mul x y) = K.mul (toEquiv x) (toEquiv y)

namespace Iso

variable {X : Type u} {Y : Type v} {Z : Type*} {L : Loop X} {K : Loop Y} {M : Loop Z}

instance : CoeFun (Iso L K) (fun _ => X → Y) := ⟨fun f => f.toEquiv⟩

@[simp] theorem coe_apply (f : Iso L K) (x : X) : f x = f.toEquiv x := rfl

def toHom (f : Iso L K) : Hom L K where
  toFun := f.toEquiv
  map_one := f.map_one
  map_mul := f.map_mul

def refl (L : Loop X) : Iso L L := ⟨Equiv.refl X, rfl, fun _ _ => rfl⟩

def symm (f : Iso L K) : Iso K L where
  toEquiv := f.toEquiv.symm
  map_one := by rw [← f.map_one, Equiv.symm_apply_apply]
  map_mul x y := f.toEquiv.injective (by rw [Equiv.apply_symm_apply, f.map_mul,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply])

def trans (f : Iso L K) (g : Iso K M) : Iso L M where
  toEquiv := f.toEquiv.trans g.toEquiv
  map_one := by simp only [Equiv.trans_apply, f.map_one, g.map_one]
  map_mul x y := by simp only [Equiv.trans_apply, f.map_mul, g.map_mul]

theorem central_iff (f : Iso L K) (z : X) : K.Central (f z) ↔ L.Central z := by
  constructor
  · intro h
    have hh := f.symm.toHom.map_central f.toEquiv.symm.surjective h
    exact (f.toEquiv.symm_apply_apply z) ▸ hh
  · exact f.toHom.map_central f.toEquiv.surjective

end Iso

end NilpotentLoops
