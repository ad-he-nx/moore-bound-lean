module

public import NilpotentLoops.Automorphisms
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.Field.ZMod

/-! Executable affine elimination with a cardinality proof. A row is reduced
by the first variable, using any nonzero coefficient as the pivot. -/

@[expose] public section

namespace NilpotentLoops.Affine

open scoped BigOperators

universe u v

variable (F : Type u) [Field F]

structure Encoding where
  Row : Nat → Type v
  coefficient : {n : Nat} → Row n → Fin n → F
  tail : {n : Nat} → Row (n + 1) → Row n
  subtract : {n : Nat} → Row n → F → Row n → Row n
  coefficient_tail : ∀ {n} (r : Row (n + 1)) (i : Fin n),
    coefficient (tail r) i = coefficient r i.succ
  coefficient_subtract : ∀ {n} (r s : Row n) (k : F) (i : Fin n),
    coefficient (subtract r k s) i = coefficient r i - k * coefficient s i

namespace Encoding

variable {F} (E : Encoding F)

abbrev Equation (n : Nat) := E.Row n × F

def dot {n : Nat} (r : E.Row n) (x : Fin n → F) : F :=
  ∑ i, E.coefficient r i * x i

theorem dot_tail {n : Nat} (r : E.Row (n + 1)) (x : Fin (n + 1) → F) :
    E.dot r x = E.coefficient r 0 * x 0 + E.dot (E.tail r) (fun i => x i.succ) := by
  simp only [dot, Fin.sum_univ_succ, E.coefficient_tail]

theorem dot_subtract {n : Nat} (r s : E.Row n) (k : F) (x : Fin n → F) :
    E.dot (E.subtract r k s) x = E.dot r x - k * E.dot s x := by
  simp only [dot, E.coefficient_subtract, sub_mul, Finset.sum_sub_distrib,
    Finset.mul_sum, mul_assoc]

abbrev Solutions {n : Nat} (rows : List (E.Equation n)) :=
  {x : Fin n → F // ∀ row ∈ rows, E.dot row.1 x = row.2}

def drop {n : Nat} (rows : List (E.Equation (n + 1))) : List (E.Equation n) :=
  rows.map (fun (r, b) => (E.tail r, b))

def eliminate {n : Nat} (pivot : E.Equation (n + 1))
    (rows : List (E.Equation (n + 1))) : List (E.Equation n) :=
  let a := E.coefficient pivot.1 0
  let rt := E.tail pivot.1
  rows.map (fun (r, b) =>
    let c := E.coefficient r 0 / a
    (E.subtract (E.tail r) c rt, b - c * pivot.2))

def freeEquiv {n : Nat} (rows : List (E.Equation (n + 1)))
    (hzero : ∀ r ∈ rows, E.coefficient r.1 0 = 0) :
    E.Solutions rows ≃ F × E.Solutions (E.drop rows) where
  toFun x := (x.1 0, ⟨fun i => x.1 i.succ, by
    intro r hr
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
    have hx := x.2 s hs
    rwa [E.dot_tail, hzero s hs, zero_mul, zero_add] at hx⟩)
  invFun x := ⟨Fin.cons x.1 x.2.1, by
    intro s hs
    rw [E.dot_tail, hzero s hs, zero_mul, zero_add]
    exact x.2.2 _ (List.mem_map.mpr ⟨s, hs, rfl⟩)⟩
  left_inv x := Subtype.ext (Fin.cons_self_tail x.1)
  right_inv x := Prod.ext rfl (Subtype.ext rfl)

def pivotEquiv {n : Nat} (rows : List (E.Equation (n + 1)))
    (pivot : E.Equation (n + 1)) (hp : pivot ∈ rows)
    (ha : E.coefficient pivot.1 0 ≠ 0) :
    E.Solutions rows ≃ E.Solutions (E.eliminate pivot rows) where
  toFun x := ⟨fun i => x.1 i.succ, by
    intro r hr
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
    have h1 := x.2 s hs
    have h2 := x.2 pivot hp
    rw [E.dot_tail] at h1 h2
    dsimp only
    rw [E.dot_subtract]
    have hc : E.coefficient s.1 0 / E.coefficient pivot.1 0 *
        E.coefficient pivot.1 0 = E.coefficient s.1 0 :=
      div_mul_cancel₀ _ ha
    linear_combination h1 - (E.coefficient s.1 0 / E.coefficient pivot.1 0) * h2 +
      x.1 0 * hc⟩
  invFun z :=
    ⟨Fin.cons ((pivot.2 - E.dot (E.tail pivot.1) z.1) / E.coefficient pivot.1 0) z.1, by
      intro s hs
      let c := E.coefficient s.1 0 / E.coefficient pivot.1 0
      have hrow := z.2 _ (List.mem_map.mpr ⟨s, hs, rfl⟩)
      change E.dot (E.subtract (E.tail s.1) c (E.tail pivot.1)) z.1 = s.2 - c * pivot.2 at hrow
      rw [E.dot_subtract] at hrow
      rw [E.dot_tail]
      change E.coefficient s.1 0 *
        ((pivot.2 - E.dot (E.tail pivot.1) z.1) / E.coefficient pivot.1 0) +
          E.dot (E.tail s.1) z.1 = s.2
      rw [show E.coefficient s.1 0 *
          ((pivot.2 - E.dot (E.tail pivot.1) z.1) / E.coefficient pivot.1 0) =
          c * (pivot.2 - E.dot (E.tail pivot.1) z.1) by simp only [c, div_eq_mul_inv]; ring]
      linear_combination hrow⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun _ => rfl) i
    change (pivot.2 - E.dot (E.tail pivot.1) (fun j => x.1 j.succ)) /
      E.coefficient pivot.1 0 = x.1 0
    apply (div_eq_iff ha).2
    have hx := x.2 pivot hp
    rw [E.dot_tail] at hx
    linear_combination -hx
  right_inv z := Subtype.ext rfl

variable [DecidableEq F] [Fintype F]

def count : (n : Nat) → List (E.Equation n) → Nat
  | 0, rows => if rows.all (fun r => r.2 == 0) then 1 else 0
  | n + 1, rows =>
    match rows.find? (fun r => E.coefficient r.1 0 != 0) with
    | none => Fintype.card F * count n (E.drop rows)
    | some pivot => count n (E.eliminate pivot rows)

theorem count_eq_card (n : Nat) (rows : List (E.Equation n)) :
    E.count n rows = Nat.card (E.Solutions rows) := by
  induction n with
  | zero =>
    rw [count]
    by_cases h : rows.all (fun r => r.2 == 0) = true
    · rw [ite_eq_left h]
      have hs (r : E.Equation 0) (hr : r ∈ rows) : r.2 = 0 :=
        beq_iff_eq.mp (List.all_eq_true.mp h r hr)
      have hn : Nonempty (E.Solutions rows) :=
        ⟨⟨fun i => i.elim0, fun r hr => by simp [dot, hs r hr]⟩⟩
      have : Unique (E.Solutions rows) := uniqueOfSubsingleton (Classical.choice hn)
      exact (Nat.card_unique).symm
    · rw [ite_eq_right h]
      have : IsEmpty (E.Solutions rows) := ⟨fun x => h (List.all_eq_true.mpr fun r hr =>
        beq_iff_eq.mpr (by simpa [dot] using (x.2 r hr).symm))⟩
      simp
  | succ n ih =>
    rw [count]
    split
    · rename_i he
      have hz (r : E.Equation (n+1)) (hr : r ∈ rows) : E.coefficient r.1 0 = 0 := by
        have hf := List.find?_eq_none.mp he r hr
        simpa using hf
      rw [ih, Nat.card_congr (E.freeEquiv rows hz), Nat.card_prod, Nat.card_eq_fintype_card (α := F)]
    · rename_i pivot he
      have hm := List.mem_of_find?_eq_some he
      have hn : E.coefficient pivot.1 0 ≠ 0 := by
        have hf := List.find?_some he
        simpa using hf
      rw [ih, Nat.card_congr (E.pivotEquiv rows pivot hm hn)]

end Encoding

def vectorEncoding : Encoding F where
  Row n := Vector F n
  coefficient r i := r[i]
  tail r := Vector.ofFn (fun i => r[i.succ])
  subtract r c s := Vector.ofFn (fun i => r[i] - c * s[i])
  coefficient_tail := by simp
  coefficient_subtract := by simp

abbrev Bit := ZMod 2

def toBit (b : Bool) : Bit := if b then 1 else 0

@[simp] theorem toBit_false : toBit false = 0 := rfl
@[simp] theorem toBit_true : toBit true = 1 := rfl

@[simp] theorem toBit_xor (x y : Bool) : toBit (x ^^ y) = toBit x + toBit y := by
  cases x <;> cases y <;> decide

theorem bit_sub_eq_add (x y : Bit) : x - y = x + y := by
  revert x y
  decide

def binaryEncoding : Encoding Bit where
  Row _ := Nat
  coefficient r i := toBit (r.testBit i.val)
  tail r := r >>> 1
  subtract r c s := if c = 0 then r else r ^^^ s
  coefficient_tail := by
    intro n r i
    simp only [Nat.testBit_shiftRight, Fin.val_succ, Nat.add_comm]
  coefficient_subtract := by
    intro n r s k i
    have hk : k = 0 ∨ k = 1 := (by decide : ∀ a : Bit, a = 0 ∨ a = 1) k
    rcases hk with rfl | rfl
    · simp
    · have h : (1 : Bit) ≠ 0 := by decide
      simp [h, bit_sub_eq_add]

end NilpotentLoops.Affine
