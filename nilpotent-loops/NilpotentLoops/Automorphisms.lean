module

public import NilpotentLoops.OrderSixTables
public import NilpotentLoops.ExceptionalNumbers

/-! Each executable automorphism list contains every automorphism once. -/

@[expose] public section

namespace NilpotentLoops

open Loop CatalogData

namespace Relabel

variable {X : Type*} {Q : Loop X} [DecidableEq X] [Fintype X]
variable {A : Type*} [AddCommGroup A] [DecidableEq A] [Fintype A]

omit [Fintype X] [DecidableEq A] [Fintype A] in
theorem fromShift_injective {n k : Nat} (q : PointLabels Q.one n) (a : A ≃ Fin k)
    (p : Iso Q Q) (b : AddAut A) : Function.Injective (fromShift q a p b) := by
  intro i j h
  apply (shiftCode q a).symm.injective
  exact Subtype.ext (congrArg Relabel.shift h)

theorem enum_nodup {n l : Nat} (q : PointLabels Q.one n) (a : PointLabels (0 : A) l) :
    (enum q a).Nodup := by
  unfold enum
  let L := Loop.ofAddGroup A
  let shifts (p : Iso Q Q) (b : Iso L L) :=
    (List.finRange ((l + 1) ^ n)).map (fromShift q a.equiv p b.toAddEquiv)
  let kernels (p : Iso Q Q) := (L.isoList L a).flatMap (shifts p)
  change ((Q.isoList Q q).flatMap kernels).Nodup
  rw [List.nodup_flatMap]
  constructor
  · intro p _
    change ((L.isoList L a).flatMap (shifts p)).Nodup
    rw [List.nodup_flatMap]
    constructor
    · intro b _
      exact (List.nodup_finRange _).map (fromShift_injective q a.equiv p b.toAddEquiv)
    · apply (L.isoList_nodup L a).imp
      intro b b' hne
      apply List.disjoint_left.mpr
      intro r hr hs
      obtain ⟨i, _, hi⟩ := List.mem_map.mp hr
      obtain ⟨j, _, hj⟩ := List.mem_map.mp hs
      have he := congrArg Relabel.kernel (hi.trans hj.symm)
      apply hne
      exact Relabel.iso_ext (fun x => congrArg (fun f : AddAut A => f x) he)
  · apply (Q.isoList_nodup Q q).imp
    intro p p' hne
    apply List.disjoint_left.mpr
    intro r hr hs
    obtain ⟨b, _, hi⟩ := List.mem_flatMap.mp hr
    obtain ⟨c, _, hj⟩ := List.mem_flatMap.mp hs
    obtain ⟨i, _, hi⟩ := List.mem_map.mp hi
    obtain ⟨j, _, hj⟩ := List.mem_map.mp hj
    exact hne (congrArg Relabel.p (hi.trans hj.symm))

end Relabel

namespace Cochain

variable {X : Type*} {Q : Loop X} [DecidableEq X] [Fintype X]
variable {A : Type*} [AddCommGroup A] [DecidableEq A] [Fintype A]

theorem automorphismList_nodup {n l : Nat} (q : PointLabels Q.one n)
    (a : PointLabels (0 : A) l) (h : Cochain Q A) : (automorphismList q a h).Nodup := by
  unfold automorphismList
  apply List.Nodup.filterMap _ (Relabel.enum_nodup q a)
  intro p r e hp hr
  have hp_apply (x : X × A) : e x = p.apply x := by
    split at hp
    · have he := Option.mem_some_iff.mp hp
      rw [← he, cast_pushIso_apply]
    · exact (Option.not_mem_none _ hp).elim
  have hr_apply (x : X × A) : e x = r.apply x := by
    split at hr
    · have he := Option.mem_some_iff.mp hr
      rw [← he, cast_pushIso_apply]
    · exact (Option.not_mem_none _ hr).elim
  exact Relabel.apply_injective (funext fun x => (hp_apply x).symm.trans (hr_apply x))

end Cochain

/-- An executable list with its completeness and nonduplication proofs. -/
structure AutEnumeration {X : Type*} (L : Loop X) where
  values : List (Iso L L)
  complete : ∀ e : Iso L L, e ∈ values
  nodup : values.Nodup

def AutEnumeration.literal {X : Type*} [Fintype X] [DecidableEq X] (L : Loop X)
    {n : Nat} (labels : PointLabels L.one n) : AutEnumeration L :=
  ⟨L.isoList L labels, fun e => Loop.mem_isoList e rfl labels, L.isoList_nodup L labels⟩

def AutEnumeration.extension {X A : Type*} [Fintype X] [DecidableEq X]
    [AddCommGroup A] [Fintype A] [DecidableEq A] {Q : Loop X} {n l : Nat}
    (q : PointLabels Q.one n) (a : PointLabels (0 : A) l) (h : Cochain Q A)
    (characteristic : ∀ e : Iso h.extension h.extension, ∀ z : X × A,
      (e z).1 = Q.one ↔ z.1 = Q.one) : AutEnumeration h.extension :=
  ⟨Cochain.automorphismList q a h, Cochain.mem_automorphismList q a h characteristic,
    Cochain.automorphismList_nodup q a h⟩

/-- The characteristic kernel enables enumeration over the small quotient and
kernel rather than all permutations of eleven nonidentity labels. -/
def exceptionalAutEnumeration (i : ExceptionalIndex) : AutEnumeration (exceptionalRep i).law :=
  match i with
  | .inl (.inl h) => AutEnumeration.extension (PointLabels.zmod 3) (PointLabels.zmod 2) h.1
    (fun f => Cochain.preserves_prime_kernel f Nat.prime_three
      (by simp) (by simp) (by simp) (by simp))
  | .inl (.inr h) => AutEnumeration.extension PointLabels.v4 (PointLabels.zmod 2) h.1
    (fun f => Cochain.preserves_prime_kernel f Nat.prime_three
      (by simp) (by simp) (by simp) (by simp))
  | .inr (.inl h) =>
    let hc := Cochain.catalogue_full_kernel (Q := cyc 3) (A := ZMod 4)
      (PointLabels.zmod 2) (PointLabels.zmod 3) h
    AutEnumeration.extension (PointLabels.zmod 2) (PointLabels.zmod 3) h.1
      (fun f => Cochain.preserves_full_kernel f hc hc)
  | .inr (.inr h) =>
    let hc := Cochain.catalogue_full_kernel (Q := cyc 3) (A := ZMod 2 × ZMod 2)
      (PointLabels.zmod 2) PointLabels.v4 h
    AutEnumeration.extension (PointLabels.zmod 2) PointLabels.v4 h.1
      (fun f => Cochain.preserves_full_kernel f hc hc)

abbrev exceptionalAutList (i : ExceptionalIndex) := (exceptionalAutEnumeration i).values

theorem exceptionalAutList_complete (i : ExceptionalIndex)
    (e : Iso (exceptionalRep i).law (exceptionalRep i).law) : e ∈ exceptionalAutList i :=
  (exceptionalAutEnumeration i).complete e

theorem exceptionalAutList_nodup (i : ExceptionalIndex) : (exceptionalAutList i).Nodup :=
  (exceptionalAutEnumeration i).nodup

def abelianEightAutEnumeration (i : Fin 3) : AutEnumeration (orderEightAbelianRep i).law :=
  Fin.cases (motive := fun i => AutEnumeration (orderEightAbelianRep i).law)
    (AutEnumeration.literal (cyc 8) (PointLabels.zmod 7))
    (Fin.cases (motive := fun i => AutEnumeration (orderEightAbelianRep i.succ).law)
      (AutEnumeration.literal c4c2 ⟨finProdFinEquiv, rfl⟩)
      (fun _ => AutEnumeration.literal v8
        ⟨((finProdFinEquiv.prodCongr (Equiv.refl (Fin 2))).trans finProdFinEquiv), rfl⟩))
    i

def orderEightAutEnumeration (i : OrderEightIndex) : AutEnumeration (orderEightRep i).law :=
  match i with
  | .inl (.inl h) => AutEnumeration.extension (PointLabels.zmod 3) (PointLabels.zmod 1) h.1
    (fun f => Cochain.preserves_full_kernel f (order8_full_c4 h) (order8_full_c4 h))
  | .inl (.inr h) => AutEnumeration.extension PointLabels.v4 (PointLabels.zmod 1) h.1
    (fun f => Cochain.preserves_full_kernel f (order8_full_v4 h) (order8_full_v4 h))
  | .inr j => abelianEightAutEnumeration j

abbrev orderEightAutList (i : OrderEightIndex) := (orderEightAutEnumeration i).values

theorem orderEightAutList_complete (i : OrderEightIndex)
    (e : Iso (orderEightRep i).law (orderEightRep i).law) : e ∈ orderEightAutList i :=
  (orderEightAutEnumeration i).complete e

theorem orderEightAutList_nodup (i : OrderEightIndex) : (orderEightAutList i).Nodup :=
  (orderEightAutEnumeration i).nodup

end NilpotentLoops
