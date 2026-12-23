module

public import NilpotentLoops.FixedSystems

/-! Two bit masks store the coordinates of a row over the field of order three. -/

@[expose] public section

namespace NilpotentLoops.Affine

namespace Ternary

abbrev Row := Nat × Nat

def read (a b : Bool) : ZMod 3 := (if a then 1 else 0) - (if b then 1 else 0)

def coefficient (r : Row) (i : Nat) : ZMod 3 := read (r.1.testBit i) (r.2.testBit i)

def difference (a b : Nat) : Nat := a ^^^ (a &&& b)

theorem testBit_difference (a b i : Nat) :
    (difference a b).testBit i = (a.testBit i && !(b.testBit i)) := by
  simp only [difference, Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl

def add (r s : Row) : Row :=
  let a := difference r.1 r.2
  let b := difference r.2 r.1
  let c := difference s.1 s.2
  let d := difference s.2 s.1
  (difference a (c ||| d) ||| difference c (a ||| b) ||| (b &&& d),
    difference b (c ||| d) ||| difference d (a ||| b) ||| (a &&& c))

theorem coefficient_add (r s : Row) (i : Nat) :
    coefficient (add r s) i = coefficient r i + coefficient s i := by
  simp only [coefficient, add, Nat.testBit_or, Nat.testBit_and, testBit_difference]
  cases r.1.testBit i <;> cases r.2.testBit i <;>
    cases s.1.testBit i <;> cases s.2.testBit i <;> decide

def negate (r : Row) : Row := (r.2, r.1)

theorem coefficient_negate (r : Row) (i : Nat) :
    coefficient (negate r) i = -coefficient r i := by
  simp only [coefficient, negate]
  cases r.1.testBit i <;> cases r.2.testBit i <;> decide

def scale (c : ZMod 3) (r : Row) : Row :=
  if c = 0 then (0,0) else if c = 1 then r else negate r

theorem coefficient_scale (c : ZMod 3) (r : Row) (i : Nat) :
    coefficient (scale c r) i = c * coefficient r i := by
  have h : c = 0 ∨ c = 1 ∨ c = -1 := (by decide : ∀ c : ZMod 3, c = 0 ∨ c = 1 ∨ c = -1) c
  have h₀ : (-1 : ZMod 3) ≠ 0 := by decide
  have h₁ : (-1 : ZMod 3) ≠ 1 := by decide
  rcases h with rfl | rfl | rfl
  · simp [scale, coefficient, read]
  · simp [scale]
  · rw [scale, ite_eq_right h₀, ite_eq_right h₁, coefficient_negate, neg_one_mul]

def tail (r : Row) : Row := (r.1 >>> 1, r.2 >>> 1)

theorem coefficient_tail (r : Row) (i : Nat) : coefficient (tail r) i = coefficient r (i + 1) := by
  simp [coefficient, tail, Nat.testBit_shiftRight, Nat.add_comm]

def sparse : Encoding (ZMod 3) where
  Row _ := Row
  coefficient r i := coefficient r i.val
  tail r := tail r
  subtract r c s := add r (negate (scale c s))
  coefficient_tail := fun r i => coefficient_tail r i.val
  coefficient_subtract := by
    intro n r s c i
    rw [coefficient_add, coefficient_negate, coefficient_scale, sub_eq_add_neg]

def single (i : Nat) (c : ZMod 3) : Row := scale c (1 <<< i,0)

def encoding : Sparse sparse where
  zero := fun {_} => ((0,0) : Row)
  single i c := single i.val c
  add r s := add r s
  coefficient_zero := by
    intro n i
    change coefficient ((0,0) : Row) i.val = 0
    simp [coefficient, read]
  coefficient_add := fun r s i => coefficient_add r s i.val
  coefficient_single := by
    intro n i j c
    change coefficient (single i.val c) j.val = _
    rw [single, coefficient_scale]
    by_cases h : j = i
    · subst j
      simp [coefficient, read, Nat.testBit_shiftLeft]
    · have hb : ((1 : Nat) <<< i.val).testBit j.val = false :=
        Bool.eq_false_iff.mpr (fun ht => h (Fin.ext ((OrbitCatalog.testBit_single _ _).mp ht)))
      simp [coefficient, read, hb, h]

end Ternary
end NilpotentLoops.Affine
