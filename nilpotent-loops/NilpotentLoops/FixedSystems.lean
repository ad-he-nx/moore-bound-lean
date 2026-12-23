module

public import NilpotentLoops.AffineCount
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.BigOperators.Pi

/-! Sparse construction of the one-level Burnside equations. -/

@[expose] public section

namespace NilpotentLoops.Affine

open scoped BigOperators

universe u v

structure Sparse {F : Type u} [Field F] (E : Encoding F) where
  zero : {n : Nat} → E.Row n
  single : {n : Nat} → Fin n → F → E.Row n
  add : {n : Nat} → E.Row n → E.Row n → E.Row n
  coefficient_zero : ∀ {n} (i : Fin n), E.coefficient zero i = 0
  coefficient_single : ∀ {n} (i j : Fin n) (c : F),
    E.coefficient (single i c) j = if j = i then c else 0
  coefficient_add : ∀ {n} (r s : E.Row n) (i : Fin n),
    E.coefficient (add r s) i = E.coefficient r i + E.coefficient s i

namespace Sparse

variable {F : Type u} [Field F] {E : Encoding F} (S : Sparse E)

def terms {n : Nat} : List (Option (Fin n) × F) → E.Row n
  | [] => S.zero
  | (none, _) :: rs => terms rs
  | (some i, c) :: rs => S.add (S.single i c) (terms rs)

def value {n : Nat} (v : Fin n → F) (r : Option (Fin n) × F) : F :=
  r.1.elim 0 (fun i => r.2 * v i)

theorem dot_zero {n : Nat} (v : Fin n → F) : E.dot S.zero v = 0 := by
  simp [Encoding.dot, S.coefficient_zero]

theorem dot_single {n : Nat} (i : Fin n) (c : F) (v : Fin n → F) :
    E.dot (S.single i c) v = c * v i := by
  simp only [Encoding.dot, S.coefficient_single, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem dot_add {n : Nat} (r s : E.Row n) (v : Fin n → F) :
    E.dot (S.add r s) v = E.dot r v + E.dot s v := by
  simp only [Encoding.dot, S.coefficient_add, add_mul, Finset.sum_add_distrib]

theorem dot_terms {n : Nat} (l : List (Option (Fin n) × F)) (v : Fin n → F) :
    E.dot (S.terms l) v = (l.map (value v)).sum := by
  induction l with
  | nil => exact S.dot_zero v
  | cons a rest ih =>
    obtain ⟨i, c⟩ := a
    cases i
    · simpa [terms, value] using ih
    · simp only [terms, dot_add, dot_single, ih, List.map_cons, List.sum_cons, value, Option.elim_some]

end Sparse

def sparseVector (F : Type u) [Field F] : Sparse (vectorEncoding F) where
  zero := Vector.ofFn (fun _ => 0)
  single i c := Vector.ofFn (fun j => if j = i then c else 0)
  add {n} (r s : Vector F n) := Vector.ofFn (fun j => r[j] + s[j])
  coefficient_zero := by simp [vectorEncoding]
  coefficient_single := by simp [vectorEncoding]
  coefficient_add := by simp [vectorEncoding]

def sparseBinary : Sparse binaryEncoding where
  zero := fun {_} => (0 : Nat)
  single i c := if c = 0 then (0 : Nat) else (1 : Nat) <<< i.val
  add (r s : Nat) := r ^^^ s
  coefficient_zero := by simp [binaryEncoding]
  coefficient_single := by
    intro n i j c
    have hc : c = 0 ∨ c = 1 := (by decide : ∀ a : Bit, a = 0 ∨ a = 1) c
    rcases hc with rfl | rfl
    · simp [binaryEncoding]
    · have h : (1 : Bit) ≠ 0 := by decide
      by_cases he : j = i
      · subst j
        simp [binaryEncoding, h, Nat.testBit_shiftLeft]
      · have ht : (1 <<< i.val).testBit j.val = false :=
          Bool.eq_false_iff.mpr (fun hh => he (Fin.ext
            ((OrbitCatalog.testBit_single i.val j.val).mp hh)))
        simp [binaryEncoding, h, he, ht]
  coefficient_add := by simp [binaryEncoding, Nat.testBit_xor]

end NilpotentLoops.Affine

namespace NilpotentLoops

open scoped BigOperators

namespace PointLabels

def all {X : Type*} {one : X} {n : Nat} (l : PointLabels one n) : List X :=
  (List.finRange (n + 1)).map l.equiv.symm

theorem mem_all {X : Type*} {one : X} {n : Nat} (l : PointLabels one n) (x : X) :
    x ∈ l.all :=
  List.mem_map.mpr ⟨l.equiv x, List.mem_finRange _, l.equiv.symm_apply_apply x⟩

def prod {X Y : Type*} {x : X} {y : Y} {m n : Nat}
    (a : PointLabels x m) (b : PointLabels y n) {k : Nat}
    (h : (m + 1) * (n + 1) = k + 1) : PointLabels (x, y) k where
  equiv := (a.equiv.prodCongr b.equiv).trans (finProdFinEquiv.trans (finCongr h))
  equiv_one := by
    apply Fin.ext
    simp [a.equiv_one, b.equiv_one, finProdFinEquiv]

end PointLabels

namespace FixedSystem

variable {X : Type*} {Q : Loop X} [DecidableEq X]
variable {p k n : Nat} [Fact p.Prime]

abbrev Kernel (p k : Nat) := Fin k → ZMod p
abbrev SectionChanges (Q : Loop X) (A : Type*) [Zero A] := {t : X → A // t Q.one = 0}
abbrev Variables (n k : Nat) := n * n * k + n * k

abbrev Cell (Q : Loop X) := {x : X // x ≠ Q.one} × {y : X // y ≠ Q.one}
abbrev Coord (Q : Loop X) (k : Nat) := (Cell Q × Fin k) ⊕ ({x : X // x ≠ Q.one} × Fin k)

def keys (l : PointLabels Q.one n) : Coord Q k ≃ Fin (Variables n k) :=
  ((((l.outside.prodCongr l.outside).trans finProdFinEquiv).prodCongr (Equiv.refl (Fin k))).trans
    finProdFinEquiv).sumCongr
    ((l.outside.prodCongr (Equiv.refl (Fin k))).trans finProdFinEquiv)
    |>.trans finSumFinEquiv

def arrayKey (l : PointLabels Q.one n) (x y : X) (j : Fin k) :
    Option (Fin (Variables n k)) :=
  if hx : x = Q.one then none else
    if hy : y = Q.one then none else some (keys l (.inl ((⟨x, hx⟩, ⟨y, hy⟩), j)))

def shiftKey (l : PointLabels Q.one n) (x : X) (j : Fin k) :
    Option (Fin (Variables n k)) :=
  if hx : x = Q.one then none else some (keys l (.inr (⟨x, hx⟩, j)))

def coords (l : PointLabels Q.one n) :
    (Cochain Q (Kernel p k) × SectionChanges Q (Kernel p k)) ≃
      (Fin (Variables n k) → ZMod p) where
  toFun ht i :=
    match (keys l).symm i with
    | .inl (xy, j) => ht.1.eval xy.1.1 xy.2.1 j
    | .inr (x, j) => ht.2.1 x.1 j
  invFun f := (Cochain.cellsEquiv.symm (fun xy j => f (keys l (.inl (xy, j)))),
    Relabel.shiftEquiv.symm (fun x j => f (keys l (.inr (x, j)))))
  left_inv ht := by
    apply Prod.ext
    · change Cochain.cellsEquiv.symm _ = ht.1
      apply Cochain.cellsEquiv.injective
      rw [Equiv.apply_symm_apply]
      funext x j
      dsimp only
      rw [Equiv.symm_apply_apply]
      rfl
    · apply Relabel.shiftEquiv.injective
      rw [Equiv.apply_symm_apply]
      funext x j
      dsimp only
      rw [Equiv.symm_apply_apply]
      rfl
  right_inv f := by
    funext i
    obtain ⟨x, rfl⟩ := (keys l).surjective i
    dsimp only
    rw [Equiv.symm_apply_apply]
    cases x with
    | inl x =>
      rcases x with ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, j⟩
      simp [Cochain.cellsEquiv, ha, hb]
    | inr x =>
      rcases x with ⟨⟨a, ha⟩, j⟩
      simp [Relabel.shiftEquiv, ha]

theorem eval_arrayKey (l : PointLabels Q.one n)
    (ht : Cochain Q (Kernel p k) × SectionChanges Q (Kernel p k)) (x y : X) (j : Fin k)
    (c : ZMod p) :
    Affine.Sparse.value (coords l ht) (arrayKey l x y j, c) = c * ht.1.eval x y j := by
  by_cases hx : x = Q.one
  · subst x
    simp [Affine.Sparse.value, arrayKey]
  by_cases hy : y = Q.one
  · subst y
    simp [Affine.Sparse.value, arrayKey, hx]
  simp [Affine.Sparse.value, arrayKey, hx, hy, coords]

theorem eval_shiftKey (l : PointLabels Q.one n)
    (ht : Cochain Q (Kernel p k) × SectionChanges Q (Kernel p k)) (x : X) (j : Fin k)
    (c : ZMod p) :
    Affine.Sparse.value (coords l ht) (shiftKey l x j, c) = c * ht.2.1 x j := by
  by_cases hx : x = Q.one
  · subst x
    simp [Affine.Sparse.value, shiftKey, ht.2.2]
  simp [Affine.Sparse.value, shiftKey, hx, coords]

theorem kernelLinear (b : AddAut (Kernel p k)) (a : Kernel p k) (j : Fin k) :
    b a j = ∑ i, b (Pi.single i 1) j * a i := by
  let f := b.toAddMonoidHom.toZModLinearMap p
  have ha : ∑ i : Fin k, a i • Pi.single i (1 : ZMod p) = a := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply, mul_ite, Finset.sum_ite_eq]
  nth_rw 1 [← ha]
  change f _ j = _
  rw [map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

def equation {E : Affine.Encoding (ZMod p)} (S : Affine.Sparse E)
    (l : PointLabels Q.one n) (a : Iso Q Q) (b : AddAut (Kernel p k)) (x y : X) (j : Fin k) :
    E.Equation (Variables n k) :=
  let terms := [(arrayKey l (a x) (a y) j, 1), (shiftKey l (Q.mul x y) j, -1),
    (shiftKey l x j, 1), (shiftKey l y j, 1)] ++
      (List.finRange k).map (fun i => (arrayKey l x y i, -b (Pi.single i 1) j))
  (S.terms terms, 0)

theorem equation_iff {E : Affine.Encoding (ZMod p)} (S : Affine.Sparse E)
    (l : PointLabels Q.one n) (a : Iso Q Q) (b : AddAut (Kernel p k)) (x y : X) (j : Fin k)
    (ht : Cochain Q (Kernel p k) × SectionChanges Q (Kernel p k)) :
    E.dot (equation S l a b x y j).1 (coords l ht) = (equation S l a b x y j).2 ↔
      ht.1.eval (a x) (a y) j - b (ht.1.eval x y) j =
       ht.2.1 (Q.mul x y) j - ht.2.1 x j - ht.2.1 y j := by
  simp only [equation, S.dot_terms, List.map_append, List.sum_append, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, List.map_map, Function.comp_def,
    eval_arrayKey, eval_shiftKey, one_mul, neg_mul, add_zero]
  rw [show ((List.finRange k).map (fun i => -(b (Pi.single i 1) j * ht.1.eval x y i))).sum =
      -(∑ i, b (Pi.single i 1) j * ht.1.eval x y i) by
    simp [List.finRange, List.sum_ofFn, Finset.sum_neg_distrib]]
  rw [← kernelLinear]
  constructor <;> intro h <;> linear_combination h

def rows {E : Affine.Encoding (ZMod p)} (S : Affine.Sparse E)
    (l : PointLabels Q.one n) (a : Iso Q Q) (b : AddAut (Kernel p k)) :
    List (E.Equation (Variables n k)) :=
  l.all.flatMap (fun x => l.all.flatMap (fun y => (List.finRange k).map (equation S l a b x y)))

def FixedOn {A : Type*} [AddCommGroup A] (a : Iso Q Q) (b : AddAut A) :=
  {ht : Cochain Q A × SectionChanges Q A // ∀ x y,
    ht.1.eval (a x) (a y) - b (ht.1.eval x y) =
      ht.2.1 (Q.mul x y) - ht.2.1 x - ht.2.1 y}

abbrev Fixed (a : Iso Q Q) (b : AddAut (Kernel p k)) := FixedOn a b

def solutionEquiv {E : Affine.Encoding (ZMod p)} (S : Affine.Sparse E)
    (l : PointLabels Q.one n) (a : Iso Q Q) (b : AddAut (Kernel p k)) :
    Fixed a b ≃ E.Solutions (rows S l a b) :=
  (coords l).subtypeEquiv (fun ht => by
    constructor
    · intro hf r hr
      obtain ⟨x, _, hx⟩ := List.mem_flatMap.mp hr
      obtain ⟨y, _, hy⟩ := List.mem_flatMap.mp hx
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
      apply (equation_iff S l a b x y j ht).mpr
      exact congrFun (hf x y) j
    · intro hf x y
      funext j
      apply (equation_iff S l a b x y j ht).mp
      apply hf
      exact List.mem_flatMap.mpr ⟨x, l.mem_all x, List.mem_flatMap.mpr
        ⟨y, l.mem_all y, List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩⟩⟩)

def number {E : Affine.Encoding (ZMod p)} (S : Affine.Sparse E)
    (l : PointLabels Q.one n) (a : Iso Q Q) (b : AddAut (Kernel p k)) : Nat :=
  E.count (Variables n k) (rows S l a b)

theorem number_eq_card {E : Affine.Encoding (ZMod p)} (S : Affine.Sparse E)
    (l : PointLabels Q.one n) (a : Iso Q Q) (b : AddAut (Kernel p k)) :
    number S l a b = Nat.card (Fixed a b) := by
  rw [number, E.count_eq_card, Nat.card_congr (solutionEquiv S l a b)]

end FixedSystem

end NilpotentLoops
