module

public import NilpotentLoops.FastCatalogue

/-! The finite catalogue scanner stores only codes. Its fold can be checked
in independent contiguous batches with a supplied state at each boundary. -/

@[expose] public section

namespace NilpotentLoops.OrbitCatalog

universe u v
variable {G : Type u} [Group G] {X : Type v} [MulAction G X] {k : Nat}

structure ScanState (k : Nat) where
  mask : Nat
  reps : List (Fin k)
  deriving DecidableEq, Repr

def ScanState.decode (e : X ≃ Fin k) (s : ScanState k) : State X :=
  ⟨s.mask,s.reps.map e.symm⟩

def scanStep (e : X ≃ Fin k) (gs : List G) (good : X → Bool)
    (s : ScanState k) (i : Fin k) : ScanState k :=
  if good (e.symm i) && !readMask s.mask i.val then
    ⟨markFast (fun h => (e h).val) gs (e.symm i) s.mask, i :: s.reps⟩
  else s

theorem scanStep_decode (e : X ≃ Fin k) (gs : List G) (good : X → Bool)
    (s : ScanState k) (i : Fin k) :
    (scanStep e gs good s i).decode e =
      stepFast (fun h => (e h).val) gs good (s.decode e) (e.symm i) := by
  simp only [scanStep, stepFast, Equiv.apply_symm_apply]
  have hm : (s.decode e).mask = s.mask := rfl
  rw [hm]
  split <;> rfl

def scanFold (e : X ≃ Fin k) (gs : List G) (good : X → Bool)
    (s : ScanState k) (xs : List (Fin k)) : ScanState k :=
  xs.foldl (scanStep e gs good) s

theorem scanFold_decode (e : X ≃ Fin k) (gs : List G) (good : X → Bool)
    (s : ScanState k) (xs : List (Fin k)) :
    (scanFold e gs good s xs).decode e =
      (xs.map e.symm).foldl (stepFast (fun h => (e h).val) gs good) (s.decode e) := by
  induction xs generalizing s with
  | nil => rfl
  | cons i rest ih =>
    change (scanFold e gs good (scanStep e gs good s i) rest).decode e = _
    rw [ih, scanStep_decode]
    rfl

theorem scanFold_append (e : X ≃ Fin k) (gs : List G) (good : X → Bool)
    (s : ScanState k) (xs ys : List (Fin k)) :
    scanFold e gs good s (xs ++ ys) = scanFold e gs good (scanFold e gs good s xs) ys :=
  List.foldl_append ..

theorem runFast_eq_codes (e : X ≃ Fin k) (gs : List G) (good : X → Bool)
    (xs : List (Fin k)) (target : ScanState k)
    (h : scanFold e gs good ⟨0,[]⟩ xs = target) :
    runFast (fun x => (e x).val) gs good (xs.map e.symm) = target.reps.map e.symm := by
  have he := scanFold_decode e gs good ⟨0,[]⟩ xs
  rw [h] at he
  exact (congrArg State.reps he).symm

/-- Scan witnesses are separate from the code that generates them. -/
structure Batch (k : Nat) where
  input : List (Fin k)
  result : ScanState k
  deriving Repr

def Batch.correct (e : X ≃ Fin k) (gs : List G) (good : X → Bool)
    (s : ScanState k) (b : Batch k) : Prop := scanFold e gs good s b.input = b.result

instance Batch.decCorrect (e : X ≃ Fin k) (gs : List G) (good : X → Bool)
    (s : ScanState k) (b : Batch k) : Decidable (b.correct e gs good s) :=
  inferInstanceAs (Decidable (_ = b.result))

inductive ScanTrace (e : X ≃ Fin k) (gs : List G) (good : X → Bool) :
    ScanState k → List (Batch k) → ScanState k → Prop
  | nil (s) : ScanTrace e gs good s [] s
  | cons {s t : ScanState k} {b : Batch k} {bs : List (Batch k)} :
    b.correct e gs good s → ScanTrace e gs good b.result bs t →
    ScanTrace e gs good s (b :: bs) t

theorem ScanTrace.sound {e : X ≃ Fin k} {gs : List G} {good : X → Bool}
    {s t : ScanState k} {bs : List (Batch k)} (h : ScanTrace e gs good s bs t) :
    scanFold e gs good s (bs.flatMap Batch.input) = t := by
  induction h with
  | nil => rfl
  | cons hc _ ih =>
    rw [List.flatMap_cons, scanFold_append, hc, ih]

end NilpotentLoops.OrbitCatalog
