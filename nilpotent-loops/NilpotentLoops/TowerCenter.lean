module

public import NilpotentLoops.TowerFixed

/-! A central lift is described by homogeneous rows on the lower array. -/

@[expose] public section

namespace NilpotentLoops.Tower

open Affine

variable {X : Type} {Q : Loop X}

def AssocArray (h : Cochain Q Bit) (a b c : X) : Prop :=
  h.eval a b + h.eval (Q.mul a b) c = h.eval b c + h.eval a (Q.mul b c)

def CentralArray (h : Cochain Q Bit) (z : X) : Prop :=
  (∀ x, h.eval z x = h.eval x z) ∧
    (∀ x y, AssocArray h z x y ∧ AssocArray h x z y ∧ AssocArray h x y z)

theorem mul_comm_iff (h : Cochain Q Bit) (x y : Points X) :
    h.extension.mul x y = h.extension.mul y x ↔
    Q.mul x.1 y.1 = Q.mul y.1 x.1 ∧ h.eval x.1 y.1 = h.eval y.1 x.1 := by
  simp only [Cochain.extension_mul, Prod.mk.injEq]
  apply and_congr_right
  intro _
  rw [add_comm y.2 x.2, add_right_inj]

theorem mul_assoc_iff (h : Cochain Q Bit) (x y z : Points X) :
    h.extension.mul (h.extension.mul x y) z = h.extension.mul x (h.extension.mul y z) ↔
    Q.mul (Q.mul x.1 y.1) z.1 = Q.mul x.1 (Q.mul y.1 z.1) ∧
    AssocArray h x.1 y.1 z.1 := by
  simp only [Cochain.extension_mul, Prod.mk.injEq, AssocArray]
  apply and_congr_right
  intro _
  constructor <;> intro he <;> linear_combination he

theorem central_iff (h : Cochain Q Bit) (z : Points X) :
    h.extension.Central z ↔ Q.Central z.1 ∧ CentralArray h z.1 := by
  constructor
  · intro hc
    have hc₁ (x : X) := (mul_comm_iff h z (x,0)).mp (hc.commute (x,0))
    have hc₂ (x y : X) := (mul_assoc_iff h z (x,0) (y,0)).mp (hc.left_assoc (x,0) (y,0))
    have hc₃ (x y : X) := (mul_assoc_iff h (x,0) z (y,0)).mp (hc.mid_assoc (x,0) (y,0))
    have hc₄ (x y : X) := (mul_assoc_iff h (x,0) (y,0) z).mp (hc.right_assoc (x,0) (y,0))
    exact ⟨⟨fun x => (hc₁ x).1, fun x y => (hc₂ x y).1,
      fun x y => (hc₃ x y).1, fun x y => (hc₄ x y).1⟩,
      fun x => (hc₁ x).2, fun x y => ⟨(hc₂ x y).2,(hc₃ x y).2,(hc₄ x y).2⟩⟩
  · rintro ⟨hc,hm,ha⟩
    exact ⟨fun x => (mul_comm_iff h z x).mpr ⟨hc.commute x.1,hm x.1⟩,
      fun x y => (mul_assoc_iff h z x y).mpr ⟨hc.left_assoc x.1 y.1,(ha x.1 y.1).1⟩,
      fun x y => (mul_assoc_iff h x z y).mpr ⟨hc.mid_assoc x.1 y.1,(ha x.1 y.1).2.1⟩,
      fun x y => (mul_assoc_iff h x y z).mpr ⟨hc.right_assoc x.1 y.1,(ha x.1 y.1).2.2⟩⟩

theorem exactCenter_iff (h : Cochain Q Bit) :
    ExactCenter h ↔ ∀ z, z ≠ Q.one → Q.Central z → ¬ CentralArray h z := by
  constructor
  · intro he z hn hz hf
    exact hn ((he (z,0)).mp ((central_iff h (z,0)).mpr ⟨hz,hf⟩))
  · intro he
    rintro ⟨z,a⟩
    constructor
    · intro hz
      by_contra hne
      obtain ⟨hb,hc⟩ := (central_iff h (z,a)).mp hz
      exact he z hne hb hc
    · intro hz
      change z = Q.one at hz
      subst z
      exact h.kernel_central a

section Rows

variable [DecidableEq X] {n : Nat}

def commRow (l : PointLabels Q.one n) (z x : X) : Form (n*n) :=
  Form.add (cell l z x) (cell l x z)

def assocRow (l : PointLabels Q.one n) (a b c : X) : Form (n*n) :=
  Form.add (Form.add (cell l a b) (cell l (Q.mul a b) c))
    (Form.add (cell l b c) (cell l a (Q.mul b c)))

theorem commRow_iff (l : PointLabels Q.one n) (h : Cochain Q Bit) (z x : X) :
    Form.eval (commRow l z x) (ArrayCoords.cells l h) = 0 ↔ h.eval z x = h.eval x z := by
  simp only [commRow, Form.eval_add, eval_variable, ← bit_sub, sub_eq_zero]

theorem assocRow_iff (l : PointLabels Q.one n) (h : Cochain Q Bit) (a b c : X) :
    Form.eval (assocRow l a b c) (ArrayCoords.cells l h) = 0 ↔ AssocArray h a b c := by
  simp only [assocRow, Form.eval_add, eval_variable, AssocArray, ← bit_sub, sub_eq_zero]

def liftRows (l : PointLabels Q.one n) (z : X) : List (Form (n*n)) :=
  (l.all.map (commRow l z) ++
    (l.all.product l.all).flatMap (fun (x,y) =>
      [assocRow l z x y, assocRow l x z y, assocRow l x y z])).eraseDups

theorem eval_liftRows_iff (l : PointLabels Q.one n) (h : Cochain Q Bit) (z : X) :
    (∀ row ∈ liftRows l z, Form.eval row (ArrayCoords.cells l h) = 0) ↔ CentralArray h z := by
  simp only [liftRows, List.mem_eraseDups, List.mem_append, List.mem_map,
    List.mem_flatMap, l.mem_all, true_and]
  constructor
  · intro he
    refine ⟨fun x => (commRow_iff l h z x).mp (he _ (Or.inl ⟨x,rfl⟩)), ?_⟩
    intro x y
    exact ⟨(assocRow_iff l h z x y).mp (he _ (Or.inr ⟨(x,y), List.mem_product.mpr ⟨l.mem_all x,l.mem_all y⟩, by simp⟩)),
      (assocRow_iff l h x z y).mp (he _ (Or.inr ⟨(x,y), List.mem_product.mpr ⟨l.mem_all x,l.mem_all y⟩, by simp⟩)),
      (assocRow_iff l h x y z).mp (he _ (Or.inr ⟨(x,y), List.mem_product.mpr ⟨l.mem_all x,l.mem_all y⟩, by simp⟩))⟩
  · rintro ⟨hc,ha⟩ row (⟨x,rfl⟩ | ⟨⟨x,y⟩,hr⟩)
    · exact (commRow_iff l h z x).mpr (hc x)
    · rcases (by simpa only [List.mem_cons, List.not_mem_nil, or_false] using hr.2 :
        row = assocRow l z x y ∨ row = assocRow l x z y ∨ row = assocRow l x y z) with
        rfl | rfl | rfl
      · exact (assocRow_iff l h z x y).mpr (ha x y).1
      · exact (assocRow_iff l h x z y).mpr (ha x y).2.1
      · exact (assocRow_iff l h x y z).mpr (ha x y).2.2

variable [Fintype X]

def centerEvents (l : PointLabels Q.one n) : List (List (Form (n*n))) :=
  (l.tail.filter (fun z => decide (Q.Central z))).map (liftRows l)

theorem exactCenter_rows_iff (l : PointLabels Q.one n) (h : Cochain Q Bit) :
    ExactCenter h ↔ ∀ rows ∈ centerEvents l,
      ¬ (∀ row ∈ rows, Form.eval row (ArrayCoords.cells l h) = 0) := by
  rw [exactCenter_iff]
  constructor
  · intro he rows hrows hs
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hrows
    obtain ⟨ht,hc⟩ := List.mem_filter.mp hz
    exact he z ((l.mem_tail z).mp ht) (of_decide_eq_true hc) ((eval_liftRows_iff l h z).mp hs)
  · intro he z hn hz hs
    refine he _ (List.mem_map.mpr ⟨z, List.mem_filter.mpr ⟨(l.mem_tail z).mpr hn,
      decide_eq_true hz⟩, rfl⟩) ((eval_liftRows_iff l h z).mpr hs)

end Rows

end NilpotentLoops.Tower
