module

public import NilpotentLoops.OrbitCatalog
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.Fin.Tuple.Basic

/-! Executable representations of normalized arrays and permitted relabelings. -/

@[expose] public section

namespace NilpotentLoops

open Function

universe u v

/-- Identity-first labels, where the number of nonidentity labels is (n). -/
structure PointLabels {X : Type u} (one : X) (n : Nat) where
  equiv : X ≃ Fin (n + 1)
  equiv_one : equiv one = 0

namespace PointLabels

variable {X : Type u} {one : X} {n : Nat} (l : PointLabels one n)

def nonzeroFin : {x : Fin (n + 1) // x ≠ 0} ≃ Fin n where
  toFun x := x.1.pred x.2
  invFun x := ⟨x.succ, Fin.succ_ne_zero _⟩
  left_inv x := Subtype.ext (Fin.succ_pred x.1 x.2)
  right_inv x := Fin.pred_succ x

def outside : {x : X // x ≠ one} ≃ Fin n :=
  (l.equiv.subtypeEquiv (fun x => by
    rw [← l.equiv_one]
    exact not_congr l.equiv.injective.eq_iff.symm)).trans nonzeroFin

def tail : List X := (List.finRange n).map fun x => (l.outside.symm x).1

theorem mem_tail (x : X) : x ∈ l.tail ↔ x ≠ one := by
  constructor
  · intro h
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
    exact (l.outside.symm i).2
  · intro h
    apply List.mem_map.mpr
    refine ⟨l.outside ⟨x, h⟩, List.mem_finRange _, ?_⟩
    exact congrArg Subtype.val (l.outside.symm_apply_apply ⟨x, h⟩)

def zmod (n : Nat) : PointLabels (0 : ZMod (n + 1)) n :=
  ⟨Equiv.refl _, rfl⟩

def v4 : PointLabels (0 : ZMod 2 × ZMod 2) 3 :=
  ⟨finProdFinEquiv, rfl⟩

end PointLabels

/-- Base-(k) indices of assignments to a fixed number of cells. -/
def digits (k : Nat) : (n : Nat) → (Fin n → Fin k) ≃ Fin (k ^ n)
  | 0 => ⟨fun _ => ⟨0, by simp⟩, fun _ x => x.elim0,
      fun _ => funext fun x => x.elim0, fun x => Fin.ext (by
        have hx : x.val < 1 := by simpa using x.isLt
        change 0 = x.val
        omega)⟩
  | n + 1 =>
    (Fin.succFunEquiv (Fin k) n).trans <|
      ((digits k n).prodCongr (Equiv.refl _)).trans <|
        finProdFinEquiv.trans (finCongr (pow_succ k n).symm)

namespace Cochain

variable {X : Type u} {Q : Loop X} {A : Type v} [AddCommGroup A]

def cellsEquiv [DecidableEq X] : Cochain Q A ≃
    ({x : X // x ≠ Q.one} × {y : X // y ≠ Q.one} → A) where
  toFun h xy := h.eval xy.1.1 xy.2.1
  invFun f := {
    eval x y := if hx : x ≠ Q.one then if hy : y ≠ Q.one then f (⟨x, hx⟩, ⟨y, hy⟩)
      else 0 else 0
    left_zero _ := by simp
    right_zero x := by by_cases hx : x ≠ Q.one <;> simp [hx] }
  left_inv h := by
    apply Cochain.ext
    intro x y
    by_cases hx : x ≠ Q.one
    · by_cases hy : y ≠ Q.one
      · simp [hx, hy]
      · have he : y = Q.one := not_ne_iff.mp hy
        subst y
        simp [hx]
    · have he : x = Q.one := not_ne_iff.mp hx
      subst x
      simp
  right_inv f := by
    funext xy
    simp [xy.1.2, xy.2.2]

def code [DecidableEq X] {n k : Nat} (l : PointLabels Q.one n) (a : A ≃ Fin k) :
    Cochain Q A ≃ Fin (k ^ (n * n)) :=
  cellsEquiv.trans <|
    (Equiv.arrowCongr ((l.outside.prodCongr l.outside).trans finProdFinEquiv) a).trans <|
      digits k (n * n)

end Cochain

namespace Loop

variable {X : Type u} [DecidableEq X] [Fintype X]

def isoList {n : Nat} (Q R : Loop X) (l : PointLabels Q.one n) : List (Iso Q R) :=
  (permsOfList l.tail).filterMap fun p =>
    if h : p Q.one = R.one ∧ ∀ x y, p (Q.mul x y) = R.mul (p x) (p y)
    then some ⟨p, h.1, h.2⟩ else none

theorem mem_isoList {n : Nat} {Q R : Loop X} (e : Iso Q R) (well : Q.one = R.one)
    (l : PointLabels Q.one n) : e ∈ isoList Q R l := by
  unfold isoList
  apply List.mem_filterMap.mpr
  refine ⟨e.toEquiv, mem_permsOfList_iff.mpr ?_, ?_⟩
  · intro x hx
    apply (l.mem_tail x).mpr
    intro h
    subst x
    exact hx (e.map_one.trans well.symm)
  · have he : e.toEquiv Q.one = R.one ∧ ∀ x y, e.toEquiv (Q.mul x y) =
        R.mul (e.toEquiv x) (e.toEquiv y) := ⟨e.map_one, e.map_mul⟩
    rw [dite_eq_left he]

theorem isoList_nodup {n : Nat} (Q R : Loop X) (l : PointLabels Q.one n) :
    (isoList Q R l).Nodup := by
  have ht : l.tail.Nodup := by
    apply List.Nodup.map
    · intro i j h
      apply l.outside.symm.injective
      exact Subtype.ext h
    · exact List.nodup_finRange _
  unfold isoList
  refine List.Nodup.filterMap ?_ (nodup_permsOfList ht)
  intro p p' e he he'
  split at he <;> split at he' <;> simp_all
  exact (congrArg Iso.toEquiv he).trans (congrArg Iso.toEquiv he').symm

instance decidableCentral (Q : Loop X) (z : X) : Decidable (Q.Central z) :=
  decidable_of_iff
    ((∀ x, Q.mul z x = Q.mul x z) ∧
    (∀ x y, Q.mul (Q.mul z x) y = Q.mul z (Q.mul x y)) ∧
    (∀ x y, Q.mul (Q.mul x z) y = Q.mul x (Q.mul z y)) ∧
    (∀ x y, Q.mul (Q.mul x y) z = Q.mul x (Q.mul y z)))
    ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩,
      fun h => ⟨h.commute, h.left_assoc, h.mid_assoc, h.right_assoc⟩⟩

def centerSize (Q : Loop X) : Nat :=
  (Finset.univ.filter Q.Central).card

theorem centerSize_eq_card (Q : Loop X) : Q.centerSize = Nat.card Q.Center := by
  rw [Nat.card_eq_fintype_card]
  exact (Fintype.card_subtype Q.Central).symm

end Loop

namespace Relabel

variable {X : Type u} {Q : Loop X} [DecidableEq X] [Fintype X]
variable {A : Type v} [AddCommGroup A] [DecidableEq A] [Fintype A]

abbrev All (Q : Loop X) (A : Type v) [AddCommGroup A] :=
  Relabel Q (⊤ : Subgroup (Multiplicative (AddAut A)))

def shiftCode {n k : Nat} (l : PointLabels Q.one n) (a : A ≃ Fin k) :
    {t : X → A // t Q.one = 0} ≃ Fin (k ^ n) :=
  (shiftEquiv (Q := Q)).trans <| (Equiv.arrowCongr l.outside a).trans (digits k n)

def fromShift {n k : Nat} (l : PointLabels Q.one n) (a : A ≃ Fin k)
    (p : Iso Q Q) (b : AddAut A) (i : Fin (k ^ n)) : All Q A :=
  let t := (shiftCode l a).symm i
  ⟨p, ⟨Multiplicative.ofAdd b, Subgroup.mem_top _⟩, t.1, t.2⟩

def enum {n l : Nat} (q : PointLabels Q.one n) (a : PointLabels (0 : A) l) :
    List (All Q A) :=
  (Q.isoList Q q).flatMap fun p =>
    ((Loop.ofAddGroup A).isoList (Loop.ofAddGroup A) a).flatMap fun b =>
      (List.finRange ((l + 1) ^ n)).map (fromShift q a.equiv p b.toAddEquiv)

theorem mem_enum {n l : Nat} (q : PointLabels Q.one n) (a : PointLabels (0 : A) l)
    (r : All Q A) : r ∈ enum q a := by
  unfold enum
  apply List.mem_flatMap.mpr
  refine ⟨r.p, Loop.mem_isoList r.p rfl q, ?_⟩
  let b : Iso (Loop.ofAddGroup A) (Loop.ofAddGroup A) :=
    ⟨r.kernel.toEquiv, map_zero r.kernel, map_add r.kernel⟩
  apply List.mem_flatMap.mpr
  refine ⟨b, Loop.mem_isoList b rfl a, ?_⟩
  apply List.mem_map.mpr
  refine ⟨shiftCode q a.equiv ⟨r.shift, r.shift_one⟩, List.mem_finRange _, ?_⟩
  exact congrArg (fun t : {t : X → A // t Q.one = 0} =>
    (⟨r.p, r.b, t.1, t.2⟩ : All Q A)) ((shiftCode q a.equiv).symm_apply_apply _)

end Relabel

namespace Cochain

variable {X : Type u} {Q : Loop X} [DecidableEq X] [Fintype X]
variable {A : Type v} [AddCommGroup A] [DecidableEq A] [Fintype A]

def fullCenterIsKernel (h : Cochain Q A) : Bool :=
  decide (∀ z : X × A, h.extension.Central z → z.1 = Q.one)

theorem fullCenterIsKernel_iff (h : Cochain Q A) :
    h.fullCenterIsKernel = true ↔ ∀ z : X × A, h.extension.Central z ↔ z.1 = Q.one := by
  rw [fullCenterIsKernel, decide_eq_true_eq]
  constructor
  · intro hf z
    constructor
    · exact hf z
    · obtain ⟨x, a⟩ := z
      intro hx
      change x = Q.one at hx
      subst x
      exact h.kernel_central a
  · exact fun hf z => (hf z).mp

def catalogue {n l : Nat} (q : PointLabels Q.one n) (a : PointLabels (0 : A) l)
    (good : Cochain Q A → Bool) : List (Cochain Q A) :=
  let enc := code q a.equiv
  OrbitCatalog.run (fun h => (enc h).val) (Relabel.enum q a) good
    ((List.finRange ((l + 1) ^ (n * n))).map enc.symm)

theorem catalogue_spec {n l : Nat} (q : PointLabels Q.one n) (a : PointLabels (0 : A) l)
    (good : Cochain Q A → Bool) :
    (∀ r ∈ catalogue q a good, good r = true) ∧
    (catalogue q a good).Pairwise (fun x y => ¬ OrbitCatalog.SameOrbit (G := Relabel.All Q A) x y) ∧
    (∀ x, good x = true → ∃ r ∈ catalogue q a good,
      OrbitCatalog.SameOrbit (G := Relabel.All Q A) x r) := by
  let enc := code q a.equiv
  obtain ⟨hgood, hpair, hcov⟩ := OrbitCatalog.run_spec (fun h => (enc h).val)
    (fun _ _ h => enc.injective (Fin.ext h)) (Relabel.enum q a) (Relabel.mem_enum q a)
    good ((List.finRange ((l + 1) ^ (n * n))).map enc.symm)
  refine ⟨hgood, hpair, fun x hx => hcov x ?_ hx⟩
  exact List.mem_map.mpr ⟨enc x, List.mem_finRange _, enc.symm_apply_apply x⟩

end Cochain

end NilpotentLoops
