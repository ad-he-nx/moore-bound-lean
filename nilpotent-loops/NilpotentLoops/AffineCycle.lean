module

public import NilpotentLoops.CycleCharts
public import NilpotentLoops.Tower

/-! A binary affine cycle has one free initial value exactly when the sum
of all right-hand sides around the cycle vanishes. -/

@[expose] public section

namespace NilpotentLoops.Tower

open Equiv.Perm FixedSystem

variable {X : Type} (p : Equiv.Perm X) (rhs : X → Bit)

def accumulate (x : X) : Nat → Bit
  | 0 => 0
  | n+1 => accumulate x n + rhs ((p ^ n) x)

def AffineColor := {f : X → Bit // ∀ x, f (p x) = f x + rhs x}

theorem affine_color_iterate (f : AffineColor p rhs) (x : X) (n : Nat) :
    f.1 ((p ^ n) x) = f.1 x + accumulate p rhs x n := by
  induction n with
  | zero => simp [accumulate]
  | succ n ih =>
    rw [pow_succ',mul_apply,f.2,ih,accumulate,add_assoc]

theorem cycle_necessary {n : Nat} (d : CycleData X n) (hd : d.Valid p)
    (f : AffineColor p rhs) (i : Fin n) : accumulate p rhs (d.seed i) (d.period i) = 0 := by
  have he := affine_color_iterate p rhs f (d.seed i) (d.period i)
  rw [hd.returns] at he
  exact add_left_cancel (he.symm.trans (add_zero _).symm)

noncomputable def affineCycleEquiv {n : Nat} (d : CycleData X n) (hd : d.Valid p)
    (h : ∀ i, accumulate p rhs (d.seed i) (d.period i) = 0) : AffineColor p rhs ≃ (Fin n → Bit) where
  toFun f i := f.1 (d.seed i)
  invFun f := ⟨fun x => f (d.block x) + accumulate p rhs (d.seed (d.block x)) (d.distance x),by
    intro x
    change f (d.block (p x)) + accumulate p rhs (d.seed (d.block (p x))) (d.distance (p x)) =
      f (d.block x) + accumulate p rhs (d.seed (d.block x)) (d.distance x) + rhs x
    rw [hd.next_block]
    have ht : accumulate p rhs (d.seed (d.block x)) (d.distance x + 1) =
        accumulate p rhs (d.seed (d.block x)) (d.distance x) + rhs x := by
      rw [accumulate,hd.reaches]
    rw [add_assoc,← ht]
    rcases hd.next_distance x with he | ⟨he,hr⟩
    · rw [he]
    · rw [he,hr,accumulate,h]⟩
  left_inv f := by
    apply Subtype.ext
    funext x
    change f.1 (d.seed (d.block x)) + accumulate p rhs (d.seed (d.block x)) (d.distance x) = f.1 x
    rw [← affine_color_iterate,hd.reaches]
  right_inv f := by
    funext i
    change f (d.block (d.seed i)) + accumulate p rhs (d.seed (d.block (d.seed i))) (d.distance (d.seed i)) = f i
    rw [hd.seed_block,hd.seed_distance,accumulate,add_zero]

theorem affineCycle_card {n : Nat} (d : CycleData X n) (hd : d.Valid p) :
    Nat.card (AffineColor p rhs) = 2 ^ n *
      (if (List.finRange n).all (fun i => accumulate p rhs (d.seed i) (d.period i) == 0) then 1 else 0) := by
  by_cases h : (List.finRange n).all (fun i => accumulate p rhs (d.seed i) (d.period i) == 0) = true
  · rw [ite_eq_left h, mul_one]
    have he (i : Fin n) : accumulate p rhs (d.seed i) (d.period i) = 0 :=
      beq_iff_eq.mp (List.all_eq_true.mp h _ (List.mem_finRange _))
    rw [Nat.card_congr (affineCycleEquiv p rhs d hd he),Nat.card_fun,Nat.card_fin,Nat.card_zmod]
  · rw [ite_eq_right h,mul_zero]
    have : IsEmpty (AffineColor p rhs) := ⟨fun f => h (List.all_eq_true.mpr (fun i _ =>
      beq_iff_eq.mpr (cycle_necessary p rhs d hd f i)))⟩
    exact Nat.card_eq_zero.mpr (Or.inl inferInstance)

end NilpotentLoops.Tower
