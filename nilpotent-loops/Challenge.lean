module

public import Mathlib.Algebra.Group.Equiv.Basic
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi

/-! # Enumeration of nilpotent loops of order 24 -/

@[expose] public section

section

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

end

section

namespace NilpotentLoops

open Function

universe u v

structure Congruence {X : Type u} (L : Loop X) extends Setoid X where
  mul_rel : ∀ {x x' y y'}, r x x' → r y y' → r (L.mul x y) (L.mul x' y')
  cancel_left : ∀ {a x y}, r (L.mul a x) (L.mul a y) → r x y
  cancel_right : ∀ {a x y}, r (L.mul x a) (L.mul y a) → r x y

namespace Congruence

variable {X : Type u} {Y : Type v} {L : Loop X} {K : Loop Y}

theorem refl (C : Congruence L) (x : X) : C.r x x := C.iseqv.refl x
theorem symm (C : Congruence L) {x y : X} : C.r x y → C.r y x := C.iseqv.symm
theorem trans (C : Congruence L) {x y z : X} : C.r x y → C.r y z → C.r x z :=
  C.iseqv.trans

instance : LE (Congruence L) := ⟨fun C D => ∀ ⦃x y⦄, C.r x y → D.r x y⟩

def diagonal (L : Loop X) : Congruence L where
  toSetoid := ⟨Eq, ⟨Eq.refl, Eq.symm, Eq.trans⟩⟩
  mul_rel := congrArg₂ L.mul
  cancel_left := L.left_cancel
  cancel_right := L.right_cancel

theorem diagonal_le (D : Congruence L) : diagonal L ≤ D :=
  fun {_ _} h => h ▸ D.refl _

def comap (D : Congruence K) (f : Hom L K) : Congruence L where
  toSetoid := ⟨fun x y => D.r (f x) (f y), ⟨fun x => D.refl (f x), D.symm, D.trans⟩⟩
  mul_rel := by
    intro x x' y y' hx hy
    rw [f.map_mul, f.map_mul]
    exact D.mul_rel hx hy
  cancel_left := by
    intro a x y h
    change D.r (f (L.mul a x)) (f (L.mul a y)) at h
    rw [f.map_mul, f.map_mul] at h
    exact D.cancel_left h
  cancel_right := by
    intro a x y h
    change D.r (f (L.mul x a)) (f (L.mul y a)) at h
    rw [f.map_mul, f.map_mul] at h
    exact D.cancel_right h

@[simp] theorem comap_rel (D : Congruence K) (f : Hom L K) (x y : X) :
    (D.comap f).r x y ↔ D.r (f x) (f y) := Iff.rfl

abbrev Carrier (C : Congruence L) := Quotient C.toSetoid

def classOf (C : Congruence L) (x : X) : C.Carrier := Quotient.mk _ x

theorem mk_surjective (C : Congruence L) : Surjective C.classOf :=
  fun q => Quotient.inductionOn q fun x => ⟨x, rfl⟩

@[simp] theorem mk_eq_mk (C : Congruence L) {x y : X} : C.classOf x = C.classOf y ↔ C.r x y :=
  ⟨Quotient.exact, Quotient.sound⟩

def quotient (C : Congruence L) : Loop C.Carrier where
  one := C.classOf L.one
  mul := Quotient.map₂ L.mul (fun {_ _} hx {_ _} hy => C.mul_rel hx hy)
  one_mul x := Quotient.inductionOn x fun a => congrArg C.classOf (L.one_mul a)
  mul_one x := Quotient.inductionOn x fun a => congrArg C.classOf (L.mul_one a)
  left_bijective := by
    intro q
    obtain ⟨a, rfl⟩ := C.mk_surjective q
    constructor
    · intro p q h
      obtain ⟨x, rfl⟩ := C.mk_surjective p
      obtain ⟨y, rfl⟩ := C.mk_surjective q
      exact C.mk_eq_mk.mpr (C.cancel_left (C.mk_eq_mk.mp h))
    · intro q
      obtain ⟨y, rfl⟩ := C.mk_surjective q
      obtain ⟨x, hx⟩ := (L.left_bijective a).2 y
      exact ⟨C.classOf x, congrArg C.classOf hx⟩
  right_bijective := by
    intro q
    obtain ⟨a, rfl⟩ := C.mk_surjective q
    constructor
    · intro p q h
      obtain ⟨x, rfl⟩ := C.mk_surjective p
      obtain ⟨y, rfl⟩ := C.mk_surjective q
      exact C.mk_eq_mk.mpr (C.cancel_right (C.mk_eq_mk.mp h))
    · intro q
      obtain ⟨y, rfl⟩ := C.mk_surjective q
      obtain ⟨x, hx⟩ := (L.right_bijective a).2 y
      exact ⟨C.classOf x, congrArg C.classOf hx⟩

def proj (C : Congruence L) : Hom L C.quotient :=
  ⟨C.classOf, rfl, fun _ _ => rfl⟩

theorem proj_surjective (C : Congruence L) : Surjective C.proj :=
  C.mk_surjective

noncomputable def centralOrbit (H : AddSubgroup L.Center) : Congruence L where
  toSetoid := {
    r := fun x y => ∃ z : L.Center, z ∈ H ∧ L.mul z x = y
    iseqv := {
      refl := fun x => ⟨0, H.zero_mem, L.one_mul x⟩
      symm := by
        rintro x y ⟨z, hz, rfl⟩
        refine ⟨-z, H.neg_mem hz, ?_⟩
        rw [← (-(z)).2.left_assoc, ← L.center_add, neg_add_cancel, L.center_zero, L.one_mul]
      trans := by
        rintro x y w ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        exact ⟨b + a, H.add_mem hb ha, b.2.left_assoc a x⟩ } }
  mul_rel := by
    rintro x x' y y' ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, H.add_mem ha hb, (a.2.mul_shift b.2 x y).symm⟩
  cancel_left := by
    rintro a x y ⟨z, hz, h⟩
    exact ⟨z, hz, L.left_cancel (by rwa [z.2.shift a x])⟩
  cancel_right := by
    rintro a x y ⟨z, hz, h⟩
    exact ⟨z, hz, L.right_cancel (by rwa [z.2.left_assoc x a])⟩

theorem centralOrbit_rel {H : AddSubgroup L.Center} {x y : X} :
    (centralOrbit H).r x y ↔ ∃ z : L.Center, z ∈ H ∧ L.mul z x = y := Iff.rfl

/-- Centrality of a class, stated on representatives. -/
structure CentralModulo (C : Congruence L) (z : X) : Prop where
  commute : ∀ x, C.r (L.mul z x) (L.mul x z)
  left_assoc : ∀ x y, C.r (L.mul (L.mul z x) y) (L.mul z (L.mul x y))
  mid_assoc : ∀ x y, C.r (L.mul (L.mul x z) y) (L.mul x (L.mul z y))
  right_assoc : ∀ x y, C.r (L.mul (L.mul x y) z) (L.mul x (L.mul y z))

theorem centralModulo_iff (C : Congruence L) (z : X) :
    C.CentralModulo z ↔ C.quotient.Central (C.classOf z) := by
  constructor
  · intro h
    constructor
    · intro x
      obtain ⟨x, rfl⟩ := C.mk_surjective x
      exact C.mk_eq_mk.mpr (h.commute x)
    · intro x y
      obtain ⟨x, rfl⟩ := C.mk_surjective x
      obtain ⟨y, rfl⟩ := C.mk_surjective y
      exact C.mk_eq_mk.mpr (h.left_assoc x y)
    · intro x y
      obtain ⟨x, rfl⟩ := C.mk_surjective x
      obtain ⟨y, rfl⟩ := C.mk_surjective y
      exact C.mk_eq_mk.mpr (h.mid_assoc x y)
    · intro x y
      obtain ⟨x, rfl⟩ := C.mk_surjective x
      obtain ⟨y, rfl⟩ := C.mk_surjective y
      exact C.mk_eq_mk.mpr (h.right_assoc x y)
  · intro h
    exact ⟨fun x => C.mk_eq_mk.mp (h.commute (C.classOf x)),
      fun x y => C.mk_eq_mk.mp (h.left_assoc (C.classOf x) (C.classOf y)),
      fun x y => C.mk_eq_mk.mp (h.mid_assoc (C.classOf x) (C.classOf y)),
      fun x y => C.mk_eq_mk.mp (h.right_assoc (C.classOf x) (C.classOf y))⟩

/-- The pullback of the center congruence of the current quotient. -/
noncomputable def next (C : Congruence L) : Congruence L :=
  (centralOrbit (⊤ : AddSubgroup C.quotient.Center)).comap C.proj

theorem next_rel_iff (C : Congruence L) (x y : X) :
    C.next.r x y ↔ ∃ z, C.CentralModulo z ∧ C.r (L.mul z x) y := by
  change (centralOrbit (⊤ : AddSubgroup C.quotient.Center)).r (C.classOf x) (C.classOf y) ↔ _
  rw [centralOrbit_rel]
  constructor
  · rintro ⟨⟨q, hq⟩, _, hxy⟩
    obtain ⟨z, rfl⟩ := C.mk_surjective q
    exact ⟨z, (C.centralModulo_iff z).mpr hq, C.mk_eq_mk.mp hxy⟩
  · rintro ⟨z, hz, hxy⟩
    exact ⟨⟨C.classOf z, (C.centralModulo_iff z).mp hz⟩, AddSubgroup.mem_top _,
      C.mk_eq_mk.mpr hxy⟩

theorem le_next (C : Congruence L) : C ≤ C.next := by
  intro x y h
  exact (C.next_rel_iff x y).mpr ⟨L.one, (C.centralModulo_iff L.one).mpr
    C.quotient.central_one, by simpa only [L.one_mul] using h⟩

theorem next_mono {C D : Congruence L} (hle : C ≤ D) : C.next ≤ D.next := by
  intro x y h
  obtain ⟨z, hz, hxy⟩ := (C.next_rel_iff x y).mp h
  refine (D.next_rel_iff x y).mpr ⟨z, ?_, hle hxy⟩
  exact ⟨fun x => hle (hz.commute x), fun x y => hle (hz.left_assoc x y),
    fun x y => hle (hz.mid_assoc x y), fun x y => hle (hz.right_assoc x y)⟩

theorem centralModulo_comap_iff (D : Congruence K) (f : Hom L K) (hf : Surjective f)
    (z : X) : (D.comap f).CentralModulo z ↔ D.CentralModulo (f z) := by
  constructor
  · intro h
    constructor
    · intro a
      obtain ⟨x, rfl⟩ := hf a
      simpa only [comap_rel, f.map_mul] using h.commute x
    · intro a b
      obtain ⟨x, rfl⟩ := hf a
      obtain ⟨y, rfl⟩ := hf b
      simpa only [comap_rel, f.map_mul] using h.left_assoc x y
    · intro a b
      obtain ⟨x, rfl⟩ := hf a
      obtain ⟨y, rfl⟩ := hf b
      simpa only [comap_rel, f.map_mul] using h.mid_assoc x y
    · intro a b
      obtain ⟨x, rfl⟩ := hf a
      obtain ⟨y, rfl⟩ := hf b
      simpa only [comap_rel, f.map_mul] using h.right_assoc x y
  · intro h
    constructor
    · intro x
      simpa only [comap_rel, f.map_mul] using h.commute (f x)
    · intro x y
      simpa only [comap_rel, f.map_mul] using h.left_assoc (f x) (f y)
    · intro x y
      simpa only [comap_rel, f.map_mul] using h.mid_assoc (f x) (f y)
    · intro x y
      simpa only [comap_rel, f.map_mul] using h.right_assoc (f x) (f y)

theorem next_comap_rel (D : Congruence K) (f : Hom L K) (hf : Surjective f)
    (x y : X) : (D.comap f).next.r x y ↔ (D.next.comap f).r x y := by
  rw [next_rel_iff]
  change _ ↔ D.next.r (f x) (f y)
  rw [next_rel_iff]
  constructor
  · rintro ⟨z, hz, hxy⟩
    refine ⟨f z, (D.centralModulo_comap_iff f hf z).mp hz, ?_⟩
    simpa only [comap_rel, f.map_mul] using hxy
  · rintro ⟨a, ha, hxy⟩
    obtain ⟨z, rfl⟩ := hf a
    refine ⟨z, (D.centralModulo_comap_iff f hf z).mpr ha, ?_⟩
    simpa only [comap_rel, f.map_mul] using hxy

theorem centralOrbit_le_first (H : AddSubgroup L.Center) :
    centralOrbit H ≤ (diagonal L).next := by
  intro x y h
  obtain ⟨z, _, hxy⟩ := centralOrbit_rel.mp h
  exact ((diagonal L).next_rel_iff x y).mpr
    ⟨z, ⟨z.2.commute, z.2.left_assoc, z.2.mid_assoc, z.2.right_assoc⟩, hxy⟩

end Congruence
end NilpotentLoops

end

section

namespace NilpotentLoops

open Function

universe u v

namespace Loop

variable {X : Type u} {Y : Type v} (L : Loop X) {K : Loop Y}

/-- Congruence of the (n)-th term of the upper central series. Its identity
class is the preimage of the center of the previous quotient. -/
noncomputable def upper : Nat → Congruence L
  | 0 => Congruence.diagonal L
  | n + 1 => (upper n).next

/-- The upper central series reaches the whole loop in finitely many steps. -/
def CentrallyNilpotent : Prop := ∃ n : Nat, ∀ x y : X, (L.upper n).r x y

theorem upper_le_comap (f : Hom L K) (hf : Surjective f) (n : Nat) :
    L.upper n ≤ (K.upper n).comap f := by
  induction n with
  | zero => exact Congruence.diagonal_le _
  | succ n ih =>
    intro x y h
    exact ((K.upper n).next_comap_rel f hf x y).mp (Congruence.next_mono ih h)

theorem nilpotent_image (f : Hom L K) (hf : Surjective f) :
    L.CentrallyNilpotent → K.CentrallyNilpotent := by
  rintro ⟨n, hn⟩
  refine ⟨n, fun a b => ?_⟩
  obtain ⟨x, rfl⟩ := hf a
  obtain ⟨y, rfl⟩ := hf b
  exact L.upper_le_comap f hf n (hn x y)

theorem comap_upper_le (f : Hom L K) (hf : Surjective f) (m : Nat)
    (hker : (Congruence.diagonal K).comap f ≤ L.upper m) (n : Nat) :
    (K.upper n).comap f ≤ L.upper (m + n) := by
  induction n with
  | zero => exact hker
  | succ n ih =>
    intro x y h
    exact Congruence.next_mono ih (((K.upper n).next_comap_rel f hf x y).mpr h)

theorem nilpotent_of_image (f : Hom L K) (hf : Surjective f) (m : Nat)
    (hker : (Congruence.diagonal K).comap f ≤ L.upper m) :
    K.CentrallyNilpotent → L.CentrallyNilpotent := by
  rintro ⟨n, hn⟩
  exact ⟨m + n, fun x y => L.comap_upper_le f hf m hker n (hn (f x) (f y))⟩

theorem nilpotent_central_quotient_iff (H : AddSubgroup L.Center) :
    (Congruence.centralOrbit H).quotient.CentrallyNilpotent ↔ L.CentrallyNilpotent := by
  let C := Congruence.centralOrbit H
  exact ⟨L.nilpotent_of_image C.proj C.proj_surjective 1
    (fun {_ _} h => Congruence.centralOrbit_le_first H (C.mk_eq_mk.mp h)),
    L.nilpotent_image C.proj C.proj_surjective⟩

theorem central_nontrivial (hnil : L.CentrallyNilpotent) (hn : ∃ x : X, x ≠ L.one) :
    ∃ z : X, L.Central z ∧ z ≠ L.one := by
  classical
  by_contra h
  have only (z : X) (hz : L.Central z) : z = L.one := by
    by_contra hne
    exact h ⟨z, hz, hne⟩
  have upper_eq (n : Nat) : ∀ x y, (L.upper n).r x y → x = y := by
    induction n with
    | zero => exact fun _ _ hxy => hxy
    | succ n ih =>
      intro x y hxy
      obtain ⟨z, hz, hr⟩ := ((L.upper n).next_rel_iff x y).mp hxy
      have hc : L.Central z := ⟨fun a => ih _ _ (hz.commute a),
        fun a b => ih _ _ (hz.left_assoc a b), fun a b => ih _ _ (hz.mid_assoc a b),
        fun a b => ih _ _ (hz.right_assoc a b)⟩
      have he := ih _ _ hr
      simpa only [only z hc, L.one_mul] using he
  obtain ⟨x, hx⟩ := hn
  obtain ⟨n, hn⟩ := hnil
  exact hx (upper_eq n x L.one (hn x L.one))

end Loop

namespace Iso

variable {X : Type u} {Y : Type v} {L : Loop X} {K : Loop Y}

theorem nilpotent_iff (f : Iso L K) : L.CentrallyNilpotent ↔ K.CentrallyNilpotent :=
  ⟨L.nilpotent_image f.toHom f.toEquiv.surjective, K.nilpotent_image f.symm.toHom
    f.toEquiv.symm.surjective⟩

end Iso

/-- The thin type of all identity-normalized (n)-element loop laws. -/
abbrev NormalizedLoop (n : Nat) [NeZero n] := { L : Loop (Fin n) // L.one = 0 }

def nilpotentTables (n : Nat) [NeZero n] :=
  {L : NormalizedLoop n // L.1.CentrallyNilpotent}

def isoSetoid (n : Nat) [NeZero n] : Setoid (nilpotentTables n) where
  r A B := Nonempty (Iso A.1.1 B.1.1)
  iseqv := ⟨fun A => ⟨Iso.refl A.1.1⟩,
    fun ⟨f⟩ => ⟨f.symm⟩, fun ⟨f⟩ ⟨g⟩ => ⟨f.trans g⟩⟩

theorem normalized_mul_injective (n : Nat) [NeZero n] :
    Injective (fun L : NormalizedLoop n => L.1.mul) := by
  rintro ⟨⟨one, mul, hol, hor, hl, hr⟩, ho⟩
    ⟨⟨one', mul', hol', hor', hl', hr'⟩, ho'⟩ h
  cases h
  change one = 0 at ho
  change one' = 0 at ho'
  subst one
  subst one'
  rfl

noncomputable instance (n : Nat) [NeZero n] : Fintype (NormalizedLoop n) :=
  Fintype.ofInjective _ (normalized_mul_injective n)

noncomputable instance (n : Nat) [NeZero n] : Fintype (nilpotentTables n) := by
  classical
  exact Subtype.fintype _

noncomputable def nilpotentClassCount (n : Nat) [NeZero n] : Nat := by
  classical
  exact Fintype.card (Quotient (isoSetoid n))

/-- The order-24 statement of the preprint. This is the goal of the project. -/
def Order24Claim : Prop :=
  nilpotentClassCount 24 = 3403607706035071755872769704415660764414

end NilpotentLoops

end

namespace NilpotentLoops

theorem order24 : Order24Claim := by sorry

end NilpotentLoops
