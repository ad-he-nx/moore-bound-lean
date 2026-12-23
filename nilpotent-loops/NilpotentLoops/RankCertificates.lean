module

public import NilpotentLoops.TowerElimination

/-! A binary elimination certificate supplies the row lists after pivots.
The checker compares each supplied list with the verified row operations. -/

@[expose] public section

namespace NilpotentLoops.Affine.PackedBinary

def validate : Nat → Nat → List Nat → List (List Nat) → Option Nat
  | 0, _, rows, trace =>
    if trace.isEmpty then some (if rows.all (fun r => !r.testBit 0) then 1 else 0)
    else none
  | n+1, c, rows, trace =>
    match rows.find? (fun r => r.testBit (c+1)) with
    | none => (validate n (c+1) rows trace).map (2 * ·)
    | some pivot =>
      match trace with
      | [] => none
      | next :: rest =>
        if ((rows.map (step c pivot)).filter (· != 0)) == next then
          validate n (c+1) next rest
        else none

theorem validate_sound (n c : Nat) (rows : List Nat) (trace : List (List Nat)) (value : Nat)
    (h : validate n c rows trace = some value) : run n c rows = value := by
  induction n generalizing c rows trace value with
  | zero =>
    rw [validate] at h
    split at h
    · exact Option.some.inj h
    · contradiction
  | succ n ih =>
    rw [validate] at h
    rw [run]
    cases hfind : rows.find? (fun r => r.testBit (c+1)) with
    | none =>
      rw [hfind] at h
      obtain ⟨result, he, hr⟩ := Option.map_eq_some_iff.mp h
      rw [ih (c+1) rows trace result he, hr]
    | some pivot =>
      rw [hfind] at h
      cases trace with
      | nil => contradiction
      | cons next rest =>
        change (if ((rows.map (step c pivot)).filter (· != 0)) == next then
          validate n (c+1) next rest else none) = some value at h
        split at h
        · rename_i he
          change run n (c+1) ((rows.map (step c pivot)).filter (· != 0)) = value
          rw [beq_iff_eq.mp he]
          exact ih _ _ _ _ h
        · contradiction

def validateCount (n : Nat) (rows : List (Nat × Bit)) (trace : List (List Nat)) : Option Nat :=
  validate n 0 ((rows.map pack).filter (· != 0)) trace

theorem validateCount_sound (n : Nat) (rows : List (Nat × Bit)) (trace : List (List Nat))
    (value : Nat) (h : validateCount n rows trace = some value) : count n rows = value :=
  validate_sound _ _ _ _ _ h

end NilpotentLoops.Affine.PackedBinary
