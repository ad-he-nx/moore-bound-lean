module

public import NilpotentLoops.Coordinates
public import Mathlib.Algebra.Group.End
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Tactic.Abel

/-! Central extensions and the relabelings in Lemma 1 of the preprint. -/

@[expose] public section

namespace NilpotentLoops

open Function

universe u v

variable {X : Type u} (Q : Loop X) (A : Type v) [AddCommGroup A]

/-- Normalized arrays. All such arrays are allowed for loops. -/
structure Cochain where
  eval : X → X → A
  left_zero : ∀ x, eval Q.one x = 0
  right_zero : ∀ x, eval x Q.one = 0

namespace Cochain

variable {Q A}

@[simp] theorem eval_one_left (h : Cochain Q A) (x : X) : h.eval Q.one x = 0 :=
  h.left_zero x
@[simp] theorem eval_one_right (h : Cochain Q A) (x : X) : h.eval x Q.one = 0 :=
  h.right_zero x

@[ext] theorem ext (h k : Cochain Q A) (he : ∀ x y, h.eval x y = k.eval x y) : h = k := by
  cases h; cases k
  congr
  exact funext fun x => funext (he x)

/-- The loop law on the product given by a normalized array. -/
def extension (h : Cochain Q A) : Loop (X × A) where
  one := (Q.one, 0)
  mul x y := (Q.mul x.1 y.1, x.2 + y.2 + h.eval x.1 y.1)
  one_mul x := by simp
  mul_one x := by simp
  left_bijective := by
    rintro ⟨x, a⟩
    constructor
    · rintro ⟨y, b⟩ ⟨z, c⟩ he
      have hyz : y = z := Q.left_cancel (congrArg Prod.fst he)
      subst z
      exact Prod.ext rfl (add_left_cancel (add_right_cancel (congrArg Prod.snd he)))
    · rintro ⟨z, c⟩
      obtain ⟨y, hy⟩ := (Q.left_bijective x).2 z
      refine ⟨(y, c - a - h.eval x y), Prod.ext hy ?_⟩
      change a + (c - a - h.eval x y) + h.eval x y = c
      abel
  right_bijective := by
    rintro ⟨x, a⟩
    constructor
    · rintro ⟨y, b⟩ ⟨z, c⟩ he
      have hyz : y = z := Q.right_cancel (congrArg Prod.fst he)
      subst z
      exact Prod.ext rfl (add_right_cancel (add_right_cancel (congrArg Prod.snd he)))
    · rintro ⟨z, c⟩
      obtain ⟨y, hy⟩ := (Q.right_bijective x).2 z
      refine ⟨(y, c - a - h.eval y x), Prod.ext hy ?_⟩
      change c - a - h.eval y x + a + h.eval y x = c
      abel

@[simp] theorem extension_one (h : Cochain Q A) : h.extension.one = (Q.one, 0) := rfl

@[simp] theorem extension_mul (h : Cochain Q A) (x y : X × A) :
    h.extension.mul x y = (Q.mul x.1 y.1, x.2 + y.2 + h.eval x.1 y.1) := rfl

theorem kernel_central (h : Cochain Q A) (a : A) : h.extension.Central (Q.one, a) := by
  constructor
  · rintro ⟨x, b⟩
    simp only [extension_mul, Q.one_mul, Q.mul_one, eval_one_left, eval_one_right,
      add_zero, Prod.mk.injEq, true_and]
    exact add_comm _ _
  · rintro ⟨x, b⟩ ⟨y, c⟩
    simp only [extension_mul, Q.one_mul, eval_one_left, add_zero, Prod.mk.injEq, true_and]
    abel
  · rintro ⟨x, b⟩ ⟨y, c⟩
    simp only [extension_mul, Q.one_mul, Q.mul_one, eval_one_left, eval_one_right,
      add_zero, Prod.mk.injEq, true_and]
    abel
  · rintro ⟨x, b⟩ ⟨y, c⟩
    simp only [extension_mul, Q.mul_one, eval_one_right, add_zero, Prod.mk.injEq, true_and]
    abel

def quotientHom (h : Cochain Q A) : Hom h.extension Q :=
  ⟨Prod.fst, rfl, fun _ _ => rfl⟩

theorem quotientHom_surjective (h : Cochain Q A) : Surjective h.quotientHom :=
  fun x => ⟨(x, 0), rfl⟩

theorem extension_nilpotent_iff (h : Cochain Q A) :
    h.extension.CentrallyNilpotent ↔ Q.CentrallyNilpotent := by
  refine ⟨h.extension.nilpotent_image h.quotientHom h.quotientHom_surjective,
    h.extension.nilpotent_of_image h.quotientHom h.quotientHom_surjective 1 ?_⟩
  rintro ⟨x, a⟩ ⟨y, b⟩ he
  change x = y at he
  subst y
  have hc := h.kernel_central (b - a)
  apply ((Congruence.diagonal h.extension).next_rel_iff _ _).mpr
  refine ⟨(Q.one, b - a), ⟨hc.commute, hc.left_assoc, hc.mid_assoc, hc.right_assoc⟩, ?_⟩
  change h.extension.mul (Q.one, b - a) (x, a) = (x, b)
  simp

end Cochain

namespace Congruence

variable {L : Loop X} (H : AddSubgroup L.Center)


/-- Section coordinates recover a normalized array on the quotient. -/
noncomputable def sectionArray : Cochain (centralOrbit H).quotient H := by
  let c := centralOrbit H
  let s := c.proj.sectionOf c.proj_surjective
  let e := fiberEquiv H
  have section_inv (q : c.Carrier) : e.symm (s q) = (q, 0) := by
    apply e.injective
    rw [Equiv.apply_symm_apply]
    change s q = L.mul L.one (s q)
    rw [L.one_mul]
  refine ⟨fun x y => (e.symm (L.mul (s x) (s y))).2, ?_, ?_⟩
  · intro y
    change (e.symm (L.mul (c.proj.sectionOf c.proj_surjective c.quotient.one) (s y))).2 = 0
    rw [Hom.sectionOf_one, L.one_mul, section_inv]
  · intro x
    change (e.symm (L.mul (s x) (c.proj.sectionOf c.proj_surjective c.quotient.one))).2 = 0
    rw [Hom.sectionOf_one, L.mul_one, section_inv]

/-- Every central quotient has the product law attached to its section array. -/
noncomputable def sectionIso : Iso (sectionArray H).extension L := by
  let c := centralOrbit H
  let s := c.proj.sectionOf c.proj_surjective
  let e := fiberEquiv H
  have proj_e (q : c.Carrier) (z : H) : c.proj (e (q, z)) = q := by
    change c.classOf (L.mul z.1 (s q)) = q
    exact (c.mk_eq_mk.mpr (centralOrbit_rel.mpr ⟨z.1, z.2, rfl⟩)).symm.trans
      (Hom.apply_sectionOf c.proj c.proj_surjective q)
  have fst_inv (w : X) : (e.symm w).1 = c.proj w := by
    have he := proj_e (e.symm w).1 (e.symm w).2
    rw [Prod.mk.eta, Equiv.apply_symm_apply] at he
    exact he.symm
  refine ⟨e, ?_, ?_⟩
  · change L.mul L.one (c.proj.sectionOf c.proj_surjective c.quotient.one) = L.one
    rw [L.one_mul, Hom.sectionOf_one]
  · rintro ⟨x, a⟩ ⟨y, b⟩
    have hs : L.mul (s x) (s y) =
        L.mul ((sectionArray H).eval x y).1 (s (c.quotient.mul x y)) := by
      have he := e.apply_symm_apply (L.mul (s x) (s y))
      have hx : (e.symm (L.mul (s x) (s y))).1 = c.quotient.mul x y := by
        rw [fst_inv, c.proj.map_mul, Hom.apply_sectionOf, Hom.apply_sectionOf]
      calc
        _ = e (e.symm (L.mul (s x) (s y))) := he.symm
        _ = e (c.quotient.mul x y, (sectionArray H).eval x y) :=
          congrArg e (Prod.ext hx rfl)
        _ = _ := rfl
    change L.mul (a + b + (sectionArray H).eval x y).1 (s (c.quotient.mul x y)) =
      L.mul (L.mul a.1 (s x)) (L.mul b.1 (s y))
    rw [a.1.2.mul_shift b.1.2, hs]
    exact ((a + b : H).1.2.left_assoc ((sectionArray H).eval x y).1 _)

@[simp] theorem sectionIso_apply (q : (centralOrbit H).Carrier) (a : H) :
    sectionIso H (q, a) = L.mul a.1 ((centralOrbit H).proj.sectionOf (centralOrbit H).proj_surjective q) := rfl

@[simp] theorem sectionIso_kernel (a : H) : sectionIso H ((centralOrbit H).quotient.one, a) = a.1 := by
  rw [sectionIso_apply, Hom.sectionOf_one, L.mul_one]

end Congruence

end NilpotentLoops
