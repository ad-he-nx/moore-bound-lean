module

public import NilpotentLoops.Tower
public import NilpotentLoops.TowerElimination

/-! Fixed towers and their affine equations over the lower array. -/

@[expose] public section

namespace NilpotentLoops.Tower

open Affine

variable {X : Type} {Q : Loop X}

def LowerEquation (r : Relabel.All Q Bit) (h : Cochain Q Bit) : Prop :=
  ∀ x y, h.eval (r.p x) (r.p y) - h.eval x y =
    r.shift (Q.mul x y) - r.shift x - r.shift y

theorem lower_push_eq_iff (r : Relabel.All Q Bit) (h : Cochain Q Bit) :
    r.push h = h ↔ LowerEquation r h := by
  change r • h = h ↔ LowerEquation r h
  simpa only [LowerEquation, bitAut_apply] using
    Cochain.relabel_fixed_iff (⊤ : FixedSystem.Allowed Bit) r h

def UpperEquation (r : Relabeling Q) (h : Cochain Q Bit)
    (f : Cochain h.extension Bit) : Prop :=
  ∀ x y, f.eval (r.lower.apply x) (r.lower.apply y) - f.eval x y =
    r.upper (h.extension.mul x y) - r.upper x - r.upper y

theorem fixed_iff (r : Relabeling Q) (a : Data Q) :
    r • a = a ↔ LowerEquation r.lower a.1.1 ∧ UpperEquation r a.1.1 a.2 := by
  constructor
  · intro he
    change r.push a = a at he
    refine ⟨(lower_push_eq_iff _ _).mp (congrArg (fun b : Data Q => b.1.1) he), ?_⟩
    intro x y
    have hm := r.push_mul a (x,0) (y,0)
    rw [he] at hm
    have hs := congrArg Prod.snd hm
    change 0 + 0 + a.2.eval x y + r.upper (a.1.1.extension.mul x y) =
      0 + r.upper x + (0 + r.upper y) + a.2.eval (r.lower.apply x) (r.lower.apply y) at hs
    simp only [zero_add] at hs
    linear_combination -hs
  · rintro ⟨hl,hu⟩
    apply r.push_unique
    intro x y
    have hf := r.lower.push_mul a.1.1 x.1 y.1
    rw [(lower_push_eq_iff _ _).mpr hl] at hf
    apply Prod.ext hf
    change x.2 + y.2 + a.2.eval x.1 y.1 + r.upper (a.1.1.extension.mul x.1 y.1) =
      x.2 + r.upper x.1 + (y.2 + r.upper y.1) + a.2.eval (r.lower.apply x.1) (r.lower.apply y.1)
    linear_combination -(hu x.1 y.1)

namespace ArrayCoords

variable [DecidableEq X] {n : Nat}

def cells (l : PointLabels Q.one n) : Cochain Q Bit ≃ (Fin (n*n) → Bit) :=
  Cochain.cellsEquiv.trans <|
    Equiv.arrowCongr ((l.outside.prodCongr l.outside).trans finProdFinEquiv) (Equiv.refl _)

def key (l : PointLabels Q.one n) (x y : X) : Option (Fin (n*n)) :=
  if hx : x ≠ Q.one then
    if hy : y ≠ Q.one then some (finProdFinEquiv (l.outside ⟨x,hx⟩, l.outside ⟨y,hy⟩))
    else none
  else none

theorem eval_key (l : PointLabels Q.one n) (h : Cochain Q Bit) (x y : X) :
    (key l x y).elim 0 (cells l h) = h.eval x y := by
  by_cases hx : x = Q.one
  · subst x
    simp [key]
  by_cases hy : y = Q.one
  · subst y
    simp [key, hx]
  simp [key, hx, hy, cells, Cochain.cellsEquiv]

end ArrayCoords

abbrev Form (_ : Nat) := Nat × Bit

namespace Form

variable {n : Nat}

def eval (a : Form n) (x : Fin n → Bit) : Bit := binaryEncoding.dot (n := n) a.1 x + a.2

def add (a b : Form n) : Form n := (a.1 ^^^ b.1, a.2 + b.2)

def scale (c : Bit) (a : Form n) : Form n := if c = 0 then (0,0) else a

def ofKey (i : Option (Fin n)) : Form n :=
  (i.elim 0 (fun j => (1 : Nat) <<< j.val), 0)

def sum (l : List (Form n)) : Form n := l.foldr add (0,0)

theorem eval_constant (c : Bit) (x : Fin n → Bit) : eval (0,c) x = c := by
  change binaryEncoding.dot (n := n) sparseBinary.zero x + c = c
  rw [sparseBinary.dot_zero, zero_add]

theorem eval_add (a b : Form n) (x : Fin n → Bit) :
    eval (add a b) x = eval a x + eval b x := by
  have he := sparseBinary.dot_add (n := n) a.1 b.1 x
  change binaryEncoding.dot (a.1 ^^^ b.1) x =
    binaryEncoding.dot a.1 x + binaryEncoding.dot b.1 x at he
  unfold eval add
  rw [he]
  abel_nf

theorem eval_scale (c : Bit) (a : Form n) (x : Fin n → Bit) :
    eval (scale c a) x = c * eval a x := by
  rcases bit_cases c with rfl | rfl
  · simpa only [scale, ite_true, zero_mul] using eval_constant 0 x
  · have h : (1 : Bit) ≠ 0 := by decide
    simp only [scale, h, ite_false, one_mul]

theorem eval_variable (i : Option (Fin n)) (x : Fin n → Bit) :
    eval (ofKey i) x = i.elim 0 x := by
  cases i with
  | none => exact eval_constant 0 x
  | some j =>
    change binaryEncoding.dot (sparseBinary.single j 1) x + 0 = x j
    rw [sparseBinary.dot_single, one_mul, add_zero]

theorem eval_sum (l : List (Form n)) (x : Fin n → Bit) :
    eval (sum l) x = (l.map (fun a => eval a x)).sum := by
  induction l with
  | nil => exact eval_constant 0 x
  | cons a l ih =>
    change eval (add a (sum l)) x = _
    rw [eval_add, ih, List.map_cons, List.sum_cons]

theorem solve_iff (a : Form n) (x : Fin n → Bit) :
    binaryEncoding.dot (n := n) a.1 x = a.2 ↔ eval a x = 0 := by
  unfold eval
  rw [← sub_eq_zero, bit_sub]

end Form

section Coordinates

variable [DecidableEq X] {n m : Nat}

def cell (l : PointLabels Q.one n) (x y : X) : Form (n*n) :=
  Form.ofKey (ArrayCoords.key l x y)

@[simp] theorem eval_variable (l : PointLabels Q.one n) (h : Cochain Q Bit) (x y : X) :
    Form.eval (cell l x y) (ArrayCoords.cells l h) = h.eval x y := by
  rw [cell, Form.eval_variable, ArrayCoords.eval_key]

def lowerRow (l : PointLabels Q.one n) (r : Relabel.All Q Bit) (x y : X) :
    Form (n*n) :=
  Form.add (Form.add (cell l (r.p x) (r.p y)) (cell l x y))
    (0, r.shift (Q.mul x y) + r.shift x + r.shift y)

theorem lowerRow_iff (l : PointLabels Q.one n) (r : Relabel.All Q Bit) (h : Cochain Q Bit)
    (x y : X) :
    Form.eval (lowerRow l r x y) (ArrayCoords.cells l h) = 0 ↔
      h.eval (r.p x) (r.p y) - h.eval x y = r.shift (Q.mul x y) - r.shift x - r.shift y := by
  simp only [lowerRow, Form.eval_add, eval_variable, Form.eval_constant]
  rw [bit_sub, bit_sub, bit_sub]
  rw [← bit_sub, sub_eq_zero]

def upperRow (l : PointLabels (Q.one, (0 : Bit)) m) (r : Relabel.All Q Bit)
    (xy : Points X × Points X) : SymbolicRow (Points X × Points X) :=
  (sparseBinary.terms [(ArrayCoords.key (Q := referenceLaw Q) l
      (r.apply xy.1) (r.apply xy.2), 1),
    (ArrayCoords.key (Q := referenceLaw Q) l xy.1 xy.2, 1)], [xy])

def upperRhs (r : Relabeling Q) (h : Cochain Q Bit) (xy : Points X × Points X) : Bit :=
  r.upper (h.extension.mul xy.1 xy.2) - r.upper xy.1 - r.upper xy.2

def upperForm (l : PointLabels Q.one n) (t : Points X → Bit) (xy : Points X × Points X) :
    Form (n*n) :=
  let x := xy.1
  let y := xy.2
  let w := (Q.mul x.1 y.1, x.2 + y.2)
  let w' := (w.1, w.2 + 1)
  Form.add (0, t w + t x + t y)
    (Form.scale (t w + t w') (cell l x.1 y.1))

theorem eval_upperForm (l : PointLabels Q.one n) (r : Relabeling Q)
    (h : Cochain Q Bit) (xy : Points X × Points X) :
    Form.eval (upperForm l r.upper xy) (ArrayCoords.cells l h) = upperRhs r h xy := by
  simp only [upperForm, Form.eval_add, Form.eval_scale, eval_variable, Form.eval_constant,
    upperRhs, Cochain.extension_mul, bit_sub]
  rcases bit_cases (h.eval xy.1.1 xy.2.1) with h | h
  · simp only [h, mul_zero, add_zero]
  · simp only [h, mul_one]
    let w := r.upper (Q.mul xy.1.1 xy.2.1, xy.1.2 + xy.2.2)
    let w' := r.upper (Q.mul xy.1.1 xy.2.1, xy.1.2 + xy.2.2 + 1)
    change w + r.upper xy.1 + r.upper xy.2 + (w + w') =
      w' + r.upper xy.1 + r.upper xy.2
    calc
      _ = (w + w) + (w' + r.upper xy.1 + r.upper xy.2) := by abel
      _ = _ := by rw [bit_add_self, zero_add]

def upperRows (l : PointLabels (Q.one, (0 : Bit)) m) (r : Relabel.All Q Bit) :
    List (SymbolicRow (Points X × Points X)) :=
  (l.tail.product l.tail).map (upperRow l r)

theorem upper_system_iff (l : PointLabels (Q.one, (0 : Bit)) m)
    (r : Relabeling Q) (h : Cochain Q Bit) (f : Cochain h.extension Bit) :
    (∀ row ∈ (upperRows l r.lower).map (specialize (n := m*m) (upperRhs r h)),
      binaryEncoding.dot row.1 (ArrayCoords.cells (Q := h.extension) l f) = row.2) ↔
        UpperEquation r h f := by
  have row_iff (xy : Points X × Points X) :
      binaryEncoding.dot (specialize (n := m*m) (upperRhs r h) (upperRow l r.lower xy)).1
        (ArrayCoords.cells (Q := h.extension) l f) =
          (specialize (n := m*m) (upperRhs r h) (upperRow l r.lower xy)).2 ↔
        f.eval (r.lower.apply xy.1) (r.lower.apply xy.2) - f.eval xy.1 xy.2 = upperRhs r h xy := by
    simp only [upperRow, specialize, sparseBinary.dot_terms, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, Sparse.value]
    change (ArrayCoords.key (Q := h.extension) l (r.lower.apply xy.1) (r.lower.apply xy.2)).elim 0
      (fun i => 1 * ArrayCoords.cells (Q := h.extension) l f i) +
        (ArrayCoords.key (Q := h.extension) l xy.1 xy.2).elim 0
          (fun i => 1 * ArrayCoords.cells (Q := h.extension) l f i) = _ ↔ _
    simp only [one_mul, bit_sub]
    rw [ArrayCoords.eval_key (Q := h.extension) l f, ArrayCoords.eval_key (Q := h.extension) l f]
  constructor
  · intro hf x y
    by_cases hx : x = h.extension.one
    · subst x
      change f.eval (r.lower.apply (Q.one,0)) (r.lower.apply y) - f.eval h.extension.one y =
        r.upper (h.extension.mul h.extension.one y) - r.upper (Q.one,0) - r.upper y
      have hnorm : r.lower.apply (Q.one,0) = h.extension.one := r.lower.apply_one
      simp only [hnorm, Cochain.eval_one_left, Loop.one_mul, r.upper_one, sub_zero, sub_self]
    by_cases hy : y = h.extension.one
    · subst y
      change f.eval (r.lower.apply x) (r.lower.apply (Q.one,0)) - f.eval x h.extension.one =
        r.upper (h.extension.mul x h.extension.one) - r.upper x - r.upper (Q.one,0)
      have hnorm : r.lower.apply (Q.one,0) = h.extension.one := r.lower.apply_one
      simp only [hnorm, Cochain.eval_one_right, Loop.mul_one, r.upper_one, sub_self]
    apply (row_iff (x,y)).mp
    apply hf
    exact List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨(x,y),
      List.mem_product.mpr ⟨(l.mem_tail x).mpr hx, (l.mem_tail y).mpr hy⟩,rfl⟩,rfl⟩
  · intro hf row hr
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
    obtain ⟨xy,_,rfl⟩ := List.mem_map.mp hs
    exact (row_iff xy).mpr (hf xy.1 xy.2)

def upperProjection (l : PointLabels (Q.one, (0 : Bit)) m) (r : Relabel.All Q Bit) :
    Nat × List (List (Points X × Points X)) :=
  project (m*m) (upperRows l r)

theorem upper_count (l : PointLabels (Q.one, (0 : Bit)) m)
    (r : Relabeling Q) (h : Cochain Q Bit) :
    Nat.card {f : Cochain h.extension Bit // UpperEquation r h f} =
      2 ^ (upperProjection l r.lower).1 *
        (if (upperProjection l r.lower).2.all (fun row => (row.map (upperRhs r h)).sum == 0)
          then 1 else 0) := by
  let e : {f : Cochain h.extension Bit // UpperEquation r h f} ≃
      binaryEncoding.Solutions ((upperRows l r.lower).map (specialize (n := m*m) (upperRhs r h))) :=
    (ArrayCoords.cells (Q := h.extension) l).subtypeEquiv
      (fun f => (upper_system_iff l r h f).symm)
  rw [Nat.card_congr e, ← binaryEncoding.count_eq_card, project_count, upperProjection]

end Coordinates

end NilpotentLoops.Tower
