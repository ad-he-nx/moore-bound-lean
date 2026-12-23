module

public import NilpotentLoops.Basic
public import Mathlib.Algebra.Group.Subgroup.Lattice

/-! Quotients as cancellative multiplication congruences. -/

@[expose] public section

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
