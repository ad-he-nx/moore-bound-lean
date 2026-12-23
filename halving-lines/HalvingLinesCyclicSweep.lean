module

public import HalvingLinesRound3Sweep
public import Mathlib.Algebra.Group.Fin.Basic

@[expose] public section

set_option backward.privateInPublic true


namespace HalvingLines
namespace AllowableHalfPeriod

def swappedPair {n m : ℕ} (trace : AllowableHalfPeriod n m) (t : Fin m) : Finset (Fin (n + 1)) :=
  {trace.order t.castSucc (trace.gate t).castSucc, trace.order t.castSucc (trace.gate t).succ}

def shiftedStep {m : ℕ} (s : Fin m) : Equiv.Perm (Fin m) := by
  letI : NeZero m := ⟨by have := s.isLt; omega⟩
  exact Equiv.addLeft s

private theorem shiftedStep_before {m : ℕ} (s t : Fin m) (h : s.val + t.val < m) :
    shiftedStep s t = ⟨s.val + t.val, h⟩ :=
  Fin.ext (Nat.mod_eq_of_lt h)

private theorem shiftedStep_after {m : ℕ} (s t : Fin m) (h : m ≤ s.val + t.val) :
    (shiftedStep s t).val = s.val + t.val - m := by
  change (s.val + t.val) % m = _
  rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt]
  have := s.isLt
  have := t.isLt
  omega

private theorem reverse_swap {n : ℕ} (g : Fin n) (i : Fin (n + 1)) :
    (Equiv.swap g.rev.castSucc g.rev.succ i).rev =
      Equiv.swap g.castSucc g.succ i.rev := by
  have h := Fin.revPerm.injective.swap_apply g.rev.castSucc g.rev.succ i
  simpa [Fin.rev_castSucc, Fin.rev_succ, Equiv.swap_comm] using h.symm

private def shiftedOrder {n m : ℕ} (trace : AllowableHalfPeriod n m) (s : Fin m)
    (t : Fin (m + 1)) : Equiv.Perm (Fin (n + 1)) :=
  if h : s.val + t.val ≤ m then trace.order ⟨s.val + t.val, by omega⟩
  else Fin.revPerm.trans (trace.order ⟨s.val + t.val - m, by have := s.isLt; omega⟩)

private def shiftedGate {n m : ℕ} (trace : AllowableHalfPeriod n m) (s t : Fin m) : Fin n :=
  if s.val + t.val < m then trace.gate (shiftedStep s t)
  else (trace.gate (shiftedStep s t)).rev

private theorem shiftedOrder_at_wrap {n m : ℕ} (trace : AllowableHalfPeriod n m) (s : Fin m)
    (t : Fin (m + 1)) (h : m ≤ s.val + t.val) (i : Fin (n + 1)) :
    shiftedOrder trace s t i =
      trace.order ⟨s.val + t.val - m, by have := s.isLt; omega⟩ i.rev := by
  by_cases before : s.val + t.val ≤ m
  · have eq : s.val + t.val = m := by omega
    unfold shiftedOrder
    rw [dite_eq_left before]
    have last : (⟨s.val + t.val, by omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext eq
    have first : (⟨s.val + t.val - m, by omega⟩ : Fin (m + 1)) = 0 :=
      Fin.ext (by change s.val + t.val - m = 0; omega)
    rw [last, first, trace.reversal]
  · simp [shiftedOrder, before]

private theorem shifted_pair {n m : ℕ} (trace : AllowableHalfPeriod n m) (s t : Fin m) :
    ({shiftedOrder trace s t.castSucc (shiftedGate trace s t).castSucc,
      shiftedOrder trace s t.castSucc (shiftedGate trace s t).succ} : Finset (Fin (n + 1))) =
        trace.swappedPair (shiftedStep s t) := by
  by_cases before : s.val + t.val < m
  · have lo : s.val + t.castSucc.val ≤ m := before.le
    rw [shiftedGate, ite_eq_left before, shiftedOrder, dite_eq_left lo]
    rw [shiftedStep_before s t before]
    rfl
  · have wrap : m ≤ s.val + t.castSucc.val := Nat.le_of_not_gt before
    rw [shiftedGate, ite_eq_right before, shiftedOrder_at_wrap trace s _ wrap,
      shiftedOrder_at_wrap trace s _ wrap]
    simp only [Fin.rev_castSucc, Fin.rev_succ, Fin.rev_rev]
    have eq : (⟨s.val + t.castSucc.val - m, by have := s.isLt; omega⟩ : Fin (m + 1)) =
        (shiftedStep s t).castSucc := Fin.ext (shiftedStep_after s t wrap).symm
    rw [eq, swappedPair, Finset.pair_comm]

/-- Start the same circular sweep at a different step. Steps after the old
end have mirrored positions and gates. -/
def shift {n m : ℕ} (trace : AllowableHalfPeriod n m) (s : Fin m) : AllowableHalfPeriod n m where
  order := shiftedOrder trace s
  gate := shiftedGate trace s
  adjacent t i := by
    by_cases before : s.val + t.val < m
    · have lo : s.val + t.castSucc.val ≤ m := before.le
      have hi : s.val + t.succ.val ≤ m := by change s.val + (t.val + 1) ≤ m; omega
      rw [shiftedGate, ite_eq_left before, shiftedOrder, dite_eq_left hi, shiftedOrder,
        dite_eq_left lo, shiftedStep_before s t before]
      exact trace.adjacent ⟨s.val + t.val, before⟩ i
    · have lo : m ≤ s.val + t.castSucc.val := Nat.le_of_not_gt before
      have hi : m ≤ s.val + t.succ.val := by change m ≤ s.val + (t.val + 1); omega
      rw [shiftedGate, ite_eq_right before, shiftedOrder_at_wrap trace s _ hi,
        shiftedOrder_at_wrap trace s _ lo, reverse_swap]
      let j := shiftedStep s t
      have jval : j.val = s.val + t.val - m := shiftedStep_after s t lo
      have first : (⟨s.val + t.castSucc.val - m, by have := s.isLt; omega⟩ : Fin (m + 1)) =
          j.castSucc := Fin.ext jval.symm
      have next : (⟨s.val + t.succ.val - m, by have := s.isLt; omega⟩ : Fin (m + 1)) =
          j.succ := Fin.ext (by change s.val + (t.val + 1) - m = j.val + 1; omega)
      rw [first, next]
      exact trace.adjacent j i.rev
  reversal i := by
    have finish : m ≤ s.val + (Fin.last m).val := by simp
    have start : s.val + (0 : Fin (m + 1)).val ≤ m := by simp [s.isLt.le]
    rw [shiftedOrder_at_wrap trace s _ finish, shiftedOrder, dite_eq_left start]
    exact congrArg (fun t => trace.order t i.rev) (Fin.ext (by simp))
  noRepeat := by
    intro t u eq
    apply (shiftedStep s).injective
    apply trace.noRepeat
    exact (shifted_pair trace s t).symm.trans (eq.trans (shifted_pair trace s u))
  eachPair := by
    intro a b distinct
    obtain ⟨j, hj⟩ := trace.eachPair a b distinct
    refine ⟨(shiftedStep s).symm j, ?_⟩
    rw [shifted_pair, Equiv.apply_symm_apply]
    exact hj

theorem shift_pair {n m : ℕ} (trace : AllowableHalfPeriod n m) (s t : Fin m) :
    (trace.shift s).swappedPair t = trace.swappedPair (shiftedStep s t) :=
  shifted_pair trace s t

theorem shift_initial {n m : ℕ} (trace : AllowableHalfPeriod n m) (s : Fin m) :
    (trace.shift s).order 0 = trace.order s.castSucc := by
  change shiftedOrder trace s 0 = _
  unfold shiftedOrder
  rw [dite_eq_left (show s.val + (0 : Fin (m + 1)).val ≤ m by simp [s.isLt.le])]
  congr 1

theorem gateSmallerSide_rev {n : ℕ} (g : Fin n) : gateSmallerSide g.rev = gateSmallerSide g := by
  unfold gateSmallerSide
  have h := g.isLt
  rw [Fin.val_rev]
  rw [show n - (g.val + 1) = n - 1 - g.val by omega,
    show n - 1 - (n - 1 - g.val) = g.val by omega, min_comm]

theorem shift_gateSmallerSide {n m : ℕ} (trace : AllowableHalfPeriod n m) (s t : Fin m) :
    gateSmallerSide ((trace.shift s).gate t) = gateSmallerSide (trace.gate (shiftedStep s t)) := by
  change gateSmallerSide (shiftedGate trace s t) = _
  unfold shiftedGate
  split_ifs
  · rfl
  · apply gateSmallerSide_rev

theorem shift_criticalGateCount {n m : ℕ} (trace : AllowableHalfPeriod n m) (s : Fin m) (k : ℕ) :
    criticalGateCount (trace.shift s) k = criticalGateCount trace k := by
  apply Finset.card_equiv (shiftedStep s)
  intro t
  simp [shift_gateSmallerSide]

/-- Reflect the positions in every permutation of a half-period. -/
def mirror {n m : ℕ} (trace : AllowableHalfPeriod n m) : AllowableHalfPeriod n m where
  order t := Fin.revPerm.trans (trace.order t)
  gate t := (trace.gate t).rev
  adjacent t i := by
    change trace.order t.succ i.rev = trace.order t.castSucc
      ((Equiv.swap (trace.gate t).rev.castSucc (trace.gate t).rev.succ i).rev)
    rw [reverse_swap]
    exact trace.adjacent t i.rev
  reversal i := by
    change trace.order (Fin.last m) i.rev = trace.order 0 i.rev.rev
    exact trace.reversal i.rev
  noRepeat := by
    intro t u eq
    apply trace.noRepeat
    change ({trace.order t.castSucc (trace.gate t).rev.castSucc.rev,
      trace.order t.castSucc (trace.gate t).rev.succ.rev} : Finset (Fin (n + 1))) =
      {trace.order u.castSucc (trace.gate u).rev.castSucc.rev,
        trace.order u.castSucc (trace.gate u).rev.succ.rev} at eq
    simpa only [Fin.rev_castSucc, Fin.rev_succ, Fin.rev_rev, Finset.pair_comm] using eq
  eachPair a b h := by
    obtain ⟨t, ht⟩ := trace.eachPair a b h
    refine ⟨t, ?_⟩
    change ({trace.order t.castSucc (trace.gate t).rev.castSucc.rev,
      trace.order t.castSucc (trace.gate t).rev.succ.rev} : Finset (Fin (n + 1))) = {a, b}
    simp only [Fin.rev_castSucc, Fin.rev_succ, Fin.rev_rev]
    rw [Finset.pair_comm (trace.order t.castSucc (trace.gate t).succ)
      (trace.order t.castSucc (trace.gate t).castSucc)]
    exact ht

theorem mirror_pair {n m : ℕ} (trace : AllowableHalfPeriod n m) (t : Fin m) :
    trace.mirror.swappedPair t = trace.swappedPair t := by
  change ({trace.order t.castSucc (trace.gate t).rev.castSucc.rev,
      trace.order t.castSucc (trace.gate t).rev.succ.rev} : Finset (Fin (n + 1))) = _
  simp only [Fin.rev_castSucc, Fin.rev_succ, Fin.rev_rev, swappedPair, Finset.pair_comm]

theorem mirror_gateSmallerSide {n m : ℕ} (trace : AllowableHalfPeriod n m) (t : Fin m) :
    gateSmallerSide (trace.mirror.gate t) = gateSmallerSide (trace.gate t) :=
  gateSmallerSide_rev _

theorem mirror_criticalGateCount {n m : ℕ} (trace : AllowableHalfPeriod n m) (k : ℕ) :
    criticalGateCount trace.mirror k = criticalGateCount trace k := by
  simp [criticalGateCount, mirror_gateSmallerSide]

def position {n m : ℕ} (trace : AllowableHalfPeriod n m) (x : Fin (n + 1)) (t : Fin (m + 1)) :
    Fin (n + 1) := (trace.order t).symm x

theorem position_step {n m : ℕ} (trace : AllowableHalfPeriod n m) (x : Fin (n + 1)) (t : Fin m) :
    trace.position x t.succ = Equiv.swap (trace.gate t).castSucc (trace.gate t).succ
      (trace.position x t.castSucc) := by
  apply (trace.order t.succ).injective
  change (trace.order t.succ) ((trace.order t.succ).symm x) =
    trace.order t.succ (Equiv.swap _ _ ((trace.order t.castSucc).symm x))
  rw [Equiv.apply_symm_apply, trace.adjacent, Equiv.swap_apply_self, Equiv.apply_symm_apply]

private theorem position_eq_endpoint_iff {n m : ℕ} (trace : AllowableHalfPeriod n m) (t : Fin m)
    (x i : Fin (n + 1)) : trace.position x t.castSucc = i ↔ x = trace.order t.castSucc i :=
  (trace.order t.castSucc).symm_apply_eq

theorem position_step_unchanged {n m : ℕ} (trace : AllowableHalfPeriod n m) (t : Fin m)
    (x : Fin (n + 1)) (off : x ∉ trace.swappedPair t) :
    trace.position x t.succ = trace.position x t.castSucc := by
  rw [position_step, Equiv.swap_apply_of_ne_of_ne]
  · intro eq
    apply off
    simp [swappedPair, (position_eq_endpoint_iff trace t x _).mp eq]
  · intro eq
    apply off
    simp [swappedPair, (position_eq_endpoint_iff trace t x _).mp eq]

theorem relative_order_unchanged {n m : ℕ} (trace : AllowableHalfPeriod n m) (t : Fin m)
    (x y : Fin (n + 1)) (other : trace.swappedPair t ≠ {x, y}) :
    trace.position x t.succ < trace.position y t.succ ↔
      trace.position x t.castSucc < trace.position y t.castSucc := by
  rw [position_step, position_step, adjacent_order]
  split_ifs with pair
  · exfalso
    apply other
    rcases pair with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · simp [swappedPair, ← (position_eq_endpoint_iff trace t x _).mp hx,
        ← (position_eq_endpoint_iff trace t y _).mp hy]
    · rw [swappedPair, ← (position_eq_endpoint_iff trace t x _).mp hx,
        ← (position_eq_endpoint_iff trace t y _).mp hy, Finset.pair_comm]
  · rfl

theorem relative_order_before_swap {n m : ℕ} (trace : AllowableHalfPeriod n m) (t : Fin m)
    (x y : Fin (n + 1)) (swaps : trace.swappedPair t = {x, y}) :
    trace.position x t.castSucc < trace.position y t.castSucc ↔
      trace.position x 0 < trace.position y 0 := by
  have go (j : ℕ) (hj : j ≤ t.val) :
      trace.position x ⟨j, by omega⟩ < trace.position y ⟨j, by omega⟩ ↔
        trace.position x 0 < trace.position y 0 := by
    induction j with
    | zero => rfl
    | succ j ih =>
      let u : Fin m := ⟨j, by omega⟩
      have other : trace.swappedPair u ≠ {x, y} := by
        intro eq
        have same := trace.noRepeat (eq.trans swaps.symm)
        have v := congrArg Fin.val same
        change j = t.val at v
        omega
      exact (relative_order_unchanged trace u x y other).trans (ih (by omega))
  exact go t.val le_rfl

theorem first_at_gate {n m : ℕ} (trace : AllowableHalfPeriod n m) (x : Fin (n + 1))
    (first : trace.order 0 0 = x) (t : Fin m) (hit : x ∈ trace.swappedPair t) :
    x = trace.order t.castSucc (trace.gate t).castSucc := by
  have alternatives := Finset.mem_insert.mp hit
  rcases alternatives with h | h
  · exact h
  · have right := Finset.mem_singleton.mp h
    let y := trace.order t.castSucc (trace.gate t).castSucc
    have pair : trace.swappedPair t = {y, x} := by rw [swappedPair, right]
    have pre : trace.position y t.castSucc < trace.position x t.castSucc := by
      have l := (position_eq_endpoint_iff trace t y _).mpr rfl
      have r := (position_eq_endpoint_iff trace t x _).mpr right
      rw [l, r]
      change (trace.gate t).val < (trace.gate t).val + 1
      omega
    have init := (relative_order_before_swap trace t y x pair).mp pre
    have atZero : trace.position x 0 = 0 := by rw [← first]; simp [position]
    rw [atZero] at init
    exact (Fin.not_lt_zero _ init).elim

/-- A label initially in the first position moves only to the right, and it
moves at exactly the steps that swap it. -/
theorem first_position_step {n m : ℕ} (trace : AllowableHalfPeriod n m) (x : Fin (n + 1))
    (first : trace.order 0 0 = x) (t : Fin m) :
    (trace.position x t.succ).val = (trace.position x t.castSucc).val +
      if x ∈ trace.swappedPair t then 1 else 0 := by
  by_cases hit : x ∈ trace.swappedPair t
  · rw [ite_eq_left hit]
    have isLeft := first_at_gate trace x first t hit
    have atGate := (position_eq_endpoint_iff trace t x _).mpr isLeft
    rw [position_step, atGate, Equiv.swap_apply_left]
    rfl
  · rw [ite_eq_right hit, position_step_unchanged trace t x hit]
    rfl

theorem first_position_monotone {n m : ℕ} (trace : AllowableHalfPeriod n m) (x : Fin (n + 1))
    (first : trace.order 0 0 = x) : Monotone (trace.position x) := by
  apply Fin.monotone_iff_le_succ.mpr
  intro t
  change (trace.position x t.castSucc).val ≤ (trace.position x t.succ).val
  rw [first_position_step trace x first t]
  exact Nat.le_add_right _ _

theorem mirror_position {n m : ℕ} (trace : AllowableHalfPeriod n m) (x : Fin (n + 1))
    (t : Fin (m + 1)) : trace.mirror.position x t = (trace.position x t).rev := by
  simp [position, mirror, Fin.revPerm_symm]

theorem last_at_gate {n m : ℕ} (trace : AllowableHalfPeriod n m) (x : Fin (n + 1))
    (last : trace.order 0 (Fin.last n) = x) (t : Fin m) (hit : x ∈ trace.swappedPair t) :
    x = trace.order t.castSucc (trace.gate t).succ := by
  have start : trace.mirror.order 0 0 = x := by simpa [mirror] using last
  have h := first_at_gate trace.mirror x start t (by rwa [mirror_pair])
  change x = trace.order t.castSucc (trace.gate t).rev.castSucc.rev at h
  simpa only [Fin.rev_castSucc, Fin.rev_rev] using h

theorem last_position_antitone {n m : ℕ} (trace : AllowableHalfPeriod n m) (x : Fin (n + 1))
    (last : trace.order 0 (Fin.last n) = x) : Antitone (trace.position x) := by
  have start : trace.mirror.order 0 0 = x := by simpa [mirror] using last
  intro i j le
  have track := first_position_monotone trace.mirror x start le
  rw [mirror_position, mirror_position, Fin.rev_le_rev] at track
  exact track

theorem shift_order_before {n m : ℕ} (trace : AllowableHalfPeriod n m) (s : Fin m)
    (t : Fin (m + 1)) (before : s.val + t.val ≤ m) :
    (trace.shift s).order t = trace.order ⟨s.val + t.val, by omega⟩ := by
  change shiftedOrder trace s t = _
  rw [shiftedOrder, dite_eq_left before]

theorem shift_order_after {n m : ℕ} (trace : AllowableHalfPeriod n m) (s : Fin m)
    (t : Fin (m + 1)) (after : m ≤ s.val + t.val) :
    (trace.shift s).order t = Fin.revPerm.trans (trace.order ⟨s.val + t.val - m, by omega⟩) :=
  Equiv.ext (shiftedOrder_at_wrap trace s t after)

theorem shift_gate_zero {n m : ℕ} (trace : AllowableHalfPeriod n m) (s : Fin m)
    (zero : Fin m) (hz : zero.val = 0) : (trace.shift s).gate zero = trace.gate s := by
  have before : s.val + zero.val < m := by rw [hz, Nat.add_zero]; exact s.isLt
  change shiftedGate trace s zero = _
  rw [shiftedGate, ite_eq_left before, shiftedStep_before s zero before]
  exact congrArg trace.gate (Fin.ext (by simp [hz]))

end AllowableHalfPeriod
end HalvingLines
