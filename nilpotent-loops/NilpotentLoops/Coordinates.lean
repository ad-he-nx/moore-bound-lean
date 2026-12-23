module

public import NilpotentLoops.Nilpotence
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Prod

@[expose] public section

namespace NilpotentLoops

open Function

universe u v

namespace Loop

variable {X : Type u} {Y : Type v} (L : Loop X)

/-- Transport a loop law along a change of labels. -/
def transport (e : X ≃ Y) : Loop Y where
  one := e L.one
  mul x y := e (L.mul (e.symm x) (e.symm y))
  one_mul x := by simp only [Equiv.symm_apply_apply, L.one_mul, Equiv.apply_symm_apply]
  mul_one x := by simp only [Equiv.symm_apply_apply, L.mul_one, Equiv.apply_symm_apply]
  left_bijective x := e.bijective.comp ((L.left_bijective (e.symm x)).comp e.symm.bijective)
  right_bijective x := e.bijective.comp ((L.right_bijective (e.symm x)).comp e.symm.bijective)

def transportIso (e : X ≃ Y) : Iso L (L.transport e) where
  toEquiv := e
  map_one := rfl
  map_mul x y := by simp only [transport, Equiv.symm_apply_apply]

theorem normalized_of_card [Fintype X] {n : Nat} [NeZero n] (h : Fintype.card X = n) :
    ∃ T : NormalizedLoop n, Nonempty (Iso L T.1) := by
  let f := Fintype.equivFinOfCardEq h
  let e := f.trans (Equiv.swap (f L.one) 0)
  exact ⟨⟨L.transport e, Equiv.swap_apply_left _ _⟩, ⟨L.transportIso e⟩⟩

theorem nilpotentTable_of_card [Fintype X] {n : Nat} [NeZero n]
    (h : Fintype.card X = n) (hnil : L.CentrallyNilpotent) :
    ∃ T : nilpotentTables n, Nonempty (Iso L T.1.1) := by
  obtain ⟨T, ⟨e⟩⟩ := L.normalized_of_card h
  exact ⟨⟨T, e.nilpotent_iff.mp hnil⟩, ⟨e⟩⟩

end Loop

namespace Hom

variable {X : Type u} {Y : Type v} {L : Loop X} {K : Loop Y}

/-- A section of a surjective loop homomorphism, chosen to fix the identity. -/
noncomputable def sectionOf (f : Hom L K) (hf : Surjective f) (q : Y) : X :=
  by classical exact if q = K.one then L.one else Classical.choose (hf q)

@[simp] theorem sectionOf_one (f : Hom L K) (hf : Surjective f) :
    f.sectionOf hf K.one = L.one := by
  classical
  simp [sectionOf]

@[simp] theorem apply_sectionOf (f : Hom L K) (hf : Surjective f) (q : Y) :
    f (f.sectionOf hf q) = q := by
  classical
  unfold sectionOf
  split
  · next h => exact f.map_one.trans h.symm
  · exact Classical.choose_spec (hf q)

end Hom

namespace Congruence

variable {X : Type u} {L : Loop X} (H : AddSubgroup L.Center)


/-- Multiplying a section value by a central element gives all points of that fiber, once. -/
theorem fiber_bijective :
    Bijective (fun p : (centralOrbit H).Carrier × H =>
      L.mul p.2.1 ((centralOrbit H).proj.sectionOf (centralOrbit H).proj_surjective p.1)) := by
  let C := centralOrbit H
  let s := C.proj.sectionOf C.proj_surjective
  have proj_mul (q : C.Carrier) (z : H) : C.classOf (L.mul z.1 (s q)) = q := by
    have h := Hom.apply_sectionOf C.proj C.proj_surjective q
    change C.classOf (s q) = q at h
    exact (C.mk_eq_mk.mpr (centralOrbit_rel.mpr ⟨z.1, z.2, rfl⟩)).symm.trans h
  change Bijective (fun p : C.Carrier × H => L.mul p.2.1 (s p.1))
  constructor
  · rintro ⟨q, z⟩ ⟨q', z'⟩ h
    change L.mul z.1 (s q) = L.mul z'.1 (s q') at h
    have hq : q = q' :=
      (proj_mul q z).symm.trans ((congrArg C.classOf h).trans (proj_mul q' z'))
    subst q'
    exact Prod.ext rfl (Subtype.ext (Subtype.ext (L.right_cancel h)))
  · intro x
    have h := Hom.apply_sectionOf C.proj C.proj_surjective (C.classOf x)
    obtain ⟨z, hz, he⟩ := centralOrbit_rel.mp (C.mk_eq_mk.mp h)
    exact ⟨⟨C.classOf x, ⟨z, hz⟩⟩, he⟩

noncomputable def fiberEquiv : (centralOrbit H).Carrier × H ≃ X :=
  Equiv.ofBijective _ (fiber_bijective H)

theorem card_eq_card_quotient_mul_card [Fintype X]
    [Fintype (centralOrbit H).Carrier] [Fintype H] :
    Fintype.card X = Fintype.card (centralOrbit H).Carrier * Fintype.card H := by
  rw [← Fintype.card_prod]
  exact (Fintype.card_congr (fiberEquiv H)).symm

end Congruence
end NilpotentLoops
