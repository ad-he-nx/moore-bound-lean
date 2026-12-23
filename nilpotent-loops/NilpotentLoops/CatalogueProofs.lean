module

public import NilpotentLoops.Characteristic

/-! Isomorphism coverage and automorphism enumeration for the computed catalogues. -/

@[expose] public section

namespace NilpotentLoops

open Function

universe u v w

namespace Cochain

variable {X : Type u} {Q : Loop X} [DecidableEq X] [Fintype X]
variable {A : Type v} [AddCommGroup A] [DecidableEq A] [Fintype A]

omit [DecidableEq X] [Fintype X] [DecidableEq A] [Fintype A] in
theorem orbits_iff_iso_of_characteristic {h k : Cochain Q A}
    (hh : ∀ e : Iso h.extension k.extension, ∀ z : X × A,
      (e z).1 = Q.one ↔ z.1 = Q.one) :
    OrbitCatalog.SameOrbit (G := Relabel.All Q A) h k ↔ Nonempty (Iso h.extension k.extension) := by
  constructor
  · rintro ⟨r, he⟩
    change r.push k = h at he
    subst h
    exact ⟨(r.pushIso k).symm⟩
  · rintro ⟨e⟩
    obtain ⟨q, b, f, h0, hf⟩ := iso_factors e (hh e)
    have marked : Respects (⊤ : Subgroup (Multiplicative (AddAut A))) e := by
      refine ⟨⟨Multiplicative.ofAdd b, Subgroup.mem_top _⟩, ?_⟩
      intro a
      rw [hf Q.one a, h0, add_zero]
      exact Prod.ext q.map_one rfl
    have hr := (marked_iso_iff_orbit _ _ _).mp ⟨e, marked⟩
    exact (MulAction.orbitRel (Relabel.All Q A) (Cochain Q A)).symm hr

theorem catalogue_iso {n l : Nat} (q : PointLabels Q.one n) (a : PointLabels (0 : A) l)
    (good : Cochain Q A → Bool) {h : Cochain Q A} (hh : good h = true) :
    ∃ r ∈ catalogue q a good, Nonempty (Iso h.extension r.extension) := by
  obtain ⟨r, hr, ⟨g, hg⟩⟩ := (catalogue_spec q a good).2.2 h hh
  change g.push r = h at hg
  subst h
  exact ⟨r, hr, ⟨(g.pushIso r).symm⟩⟩

def castTarget {h k k' : Cochain Q A} (he : k = k')
    (e : Iso h.extension k.extension) : Iso h.extension k'.extension := by
  cases he
  exact e

def automorphismList {n l : Nat} (q : PointLabels Q.one n) (a : PointLabels (0 : A) l)
    (h : Cochain Q A) : List (Iso h.extension h.extension) :=
  let enc := code q a.equiv
  (Relabel.enum q a).filterMap fun r =>
    if hf : enc (r.push h) = enc h then
      some (castTarget (enc.injective hf) (r.pushIso h)) else none

omit [DecidableEq X] [Fintype X] [DecidableEq A] [Fintype A] in
theorem cast_pushIso_apply (r : Relabel.All Q A) {h k : Cochain Q A}
    (he : r.push h = k) (z : X × A) :
    (castTarget he (r.pushIso h)) z = r.apply z := by
  cases he
  rfl

theorem mem_automorphismList {n l : Nat} (q : PointLabels Q.one n)
    (a : PointLabels (0 : A) l) (h : Cochain Q A)
    (hh : ∀ e : Iso h.extension h.extension, ∀ z : X × A,
      (e z).1 = Q.one ↔ z.1 = Q.one) (e : Iso h.extension h.extension) :
    e ∈ automorphismList q a h := by
  obtain ⟨p, b, t, ht, hform⟩ := iso_factors e (hh e)
  let r : Relabel.All Q A := ⟨p, ⟨Multiplicative.ofAdd b, Subgroup.mem_top _⟩, t, ht⟩
  have hr (z : X × A) : e z = r.apply z := hform z.1 z.2
  have hfix : r.push h = h := r.push_unique h h (by
    intro x y
    simpa only [hr] using e.map_mul x y)
  unfold automorphismList
  apply List.mem_filterMap.mpr
  refine ⟨r, Relabel.mem_enum q a r, ?_⟩
  rw [dite_eq_left (congrArg (code q a.equiv) hfix)]
  congr 1
  apply Relabel.iso_ext
  intro x
  rw [cast_pushIso_apply]
  exact (hr x).symm

end Cochain

end NilpotentLoops
