module

public import NilpotentLoops.FixedGauge

/-! A cyclic permutation determines the free fixed entries of a scaled
array. A certificate supplies its cycle representatives and distances. -/

@[expose] public section

namespace NilpotentLoops.FixedSystem

open Equiv.Perm Function
open scoped BigOperators

variable {X : Type} (p : Equiv.Perm X)

abbrev Color := ZMod 3

def FixedColors (v : Color) := {f : X → Color // ∀ x, f (p x) = v * f x}

structure CycleData (X : Type) (n : Nat) where
  block : X → Fin n
  seed : Fin n → X
  period : Fin n → Nat
  distance : X → Nat

structure CycleData.Valid {n : Nat} (d : CycleData X n) : Prop where
  seed_block : ∀ i, d.block (d.seed i) = i
  seed_distance : ∀ i, d.distance (d.seed i) = 0
  reaches : ∀ x, (p ^ d.distance x) (d.seed (d.block x)) = x
  returns : ∀ i, (p ^ d.period i) (d.seed i) = d.seed i
  next_block : ∀ x, d.block (p x) = d.block x
  next_distance : ∀ x, d.distance (p x) = d.distance x + 1 ∨
    (d.distance (p x) = 0 ∧ d.distance x + 1 = d.period (d.block x))

private theorem iterate_fixed (v : Color) (f : FixedColors p v) (i : Nat) (x : X) :
    f.1 ((p ^ i) x) = v ^ i * f.1 x := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', mul_apply, f.2, ih, pow_succ', mul_assoc]

noncomputable def colorEquiv {n : Nat} (v : Color) (d : CycleData X n) (hd : d.Valid p) :
    FixedColors p v ≃ ∀ i : Fin n, {z : Color // v ^ d.period i * z = z} where
  toFun f i := ⟨f.1 (d.seed i), by simpa only [hd.returns] using
    (iterate_fixed p v f (d.period i) (d.seed i)).symm⟩
  invFun f := ⟨fun x => v ^ d.distance x * (f (d.block x)).1, fun x => by
    change v ^ d.distance (p x) * (f (d.block (p x))).1 = v * (v ^ d.distance x * (f (d.block x)).1)
    rw [hd.next_block, ← mul_assoc, ← pow_succ']
    rcases hd.next_distance x with h | ⟨h,h'⟩
    · rw [h]
    · rw [h,h',pow_zero,one_mul,(f _).2]⟩
  left_inv f := by
    apply Subtype.ext
    funext x
    change v ^ d.distance x * f.1 (d.seed (d.block x)) = f.1 x
    rw [← iterate_fixed p v f, hd.reaches]
  right_inv f := by
    funext i
    apply Subtype.ext
    change v ^ d.distance (d.seed i) * (f (d.block (d.seed i))).1 = (f i).1
    rw [hd.seed_block,hd.seed_distance,pow_zero,one_mul]

theorem fixed_scalar_card (a : Color) : Nat.card {z : Color // a * z = z} =
    if a = 1 then 3 else 1 := by
  by_cases h : a = 1
  · subst a
    simp only [ite_true]
    let e : {z : Color // (1 : Color) * z = z} ≃ Color :=
      ⟨Subtype.val,fun z => ⟨z,one_mul _⟩,fun _ => rfl,fun _ => rfl⟩
    exact (Nat.card_congr e).trans (Nat.card_zmod 3)
  · rw [ite_eq_right h, Nat.card_eq_one_iff_exists]
    refine ⟨⟨0,mul_zero _⟩,fun z => Subtype.ext ?_⟩
    have hz : (a - 1) * z.1 = 0 := by rw [sub_mul,one_mul,z.2,sub_self]
    exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr h)

def cycleDimension {n : Nat} (v : Color) (d : CycleData X n) : Nat :=
  ((List.finRange n).filter (fun i => decide (v ^ d.period i = 1))).length

theorem fixedColors_card {n : Nat} (v : Color) (d : CycleData X n) (hd : d.Valid p) :
    Nat.card (FixedColors p v) = 3 ^ cycleDimension v d := by
  rw [Nat.card_congr (colorEquiv p v d hd), Nat.card_pi]
  simp_rw [fixed_scalar_card]
  rw [← List.prod_ofFn]
  have hprod (l : List (Fin n)) :
      (l.map (fun i => if v ^ d.period i = 1 then 3 else 1)).prod =
        3 ^ (l.filter (fun i => decide (v ^ d.period i = 1))).length := by
    induction l with
    | nil => rfl
    | cons j js ih =>
      by_cases h : v ^ d.period j = 1
      · simp [h,ih,pow_succ,Nat.mul_comm]
      · simp [h,ih]
  change (List.ofFn (fun i : Fin n => if v ^ d.period i = 1 then 3 else 1)).prod = _
  rw [List.ofFn_eq_map]
  exact hprod _

end NilpotentLoops.FixedSystem
