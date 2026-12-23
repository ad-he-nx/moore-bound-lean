module

public import NilpotentLoops.ExceptionalRowsTransfer
public import NilpotentLoops.ReducedPlansC4C3

/-! Checked marked counts grouped by center size. -/

@[expose] public section

namespace NilpotentLoops.RoundFour.ReducedC4C3

open Loop FixedSystem

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000

private def cell (i : Fin 256) : Nat × Nat :=
  let h := (Cochain.code q a.equiv).symm i
  (h.centralSizeFast, compiledExceptionalWeight q a p plans h)

private theorem cert0 :
    ([170, 215, 218, 221] : List (Fin 256)).map cell =
    [(4,649037107316872080454370845523968), (4,649037107316853741796688192864256), (4,1298074214633706907132624082305024), (4,649037107316853489595109060116480)] := by
  decide +kernel

private theorem cert1 :
    ([10, 13] : List (Fin 256)).map cell =
    [(4,1298074214633743800620771501408256), (4,1298074214633706907132624082305024)] := by
  decide +kernel

private theorem checked : checkedFamilyWeights q a test (compiledExceptionalWeight q a p plans) =
  [(4,649037107316872080454370845523968), (4,649037107316853741796688192864256), (4,1298074214633706907132624082305024), (4,649037107316853489595109060116480), (4,1298074214633743800620771501408256), (4,1298074214633706907132624082305024)] := by
  unfold checkedFamilyWeights
  rw [verified,List.map_map]
  change representatives.map cell = _
  unfold representatives
  have he :
      ([170, 215, 218, 221, 10, 13] : List (Fin 256)) =
      [170, 215, 218, 221] ++ [10, 13] := by decide +kernel
  rw [he]
  simp only [List.map_append,cert0,cert1]
  rfl

theorem subtotal :
    let xs := checkedFamilyWeights q a test (compiledExceptionalWeight q a p plans)
    (byCenter xs 3,byCenter xs 4,byCenter xs 12) =
    (0,5841333965851736926732187764523008,0) := by
  dsimp only
  rw [checked]
  all_goals decide +kernel

end NilpotentLoops.RoundFour.ReducedC4C3
