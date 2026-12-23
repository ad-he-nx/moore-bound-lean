module

public import NilpotentLoops.ExceptionalRowsTransfer
public import NilpotentLoops.ReducedPlansV4C3

/-! Checked marked counts grouped by center size. -/

@[expose] public section

namespace NilpotentLoops.RoundFour.ReducedV4C3

open Loop FixedSystem

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000

private def cell (i : Fin 256) : Nat × Nat :=
  let h := (Cochain.code q a.equiv).symm i
  (h.centralSizeFast, compiledExceptionalWeight q a p plans h)

private theorem cert0 :
    ([90, 85, 5] : List (Fin 256)).map cell =
    [(4,649037107316853489595109060116480), (4,649037107316872224569558921379840), (4,1298074214633743800620771501408256)] := by
  decide +kernel

private theorem checked : checkedFamilyWeights q a test (compiledExceptionalWeight q a p plans) =
  [(4,649037107316853489595109060116480), (4,649037107316872224569558921379840), (4,1298074214633743800620771501408256)] := by
  unfold checkedFamilyWeights
  rw [verified,List.map_map]
  change representatives.map cell = _
  unfold representatives
  have he :
      ([90, 85, 5] : List (Fin 256)) =
      [90, 85, 5] := by decide +kernel
  rw [he]
  exact cert0

theorem subtotal :
    let xs := checkedFamilyWeights q a test (compiledExceptionalWeight q a p plans)
    (byCenter xs 3,byCenter xs 4,byCenter xs 12) =
    (0,2596148429267469514785439482904576,0) := by
  dsimp only
  rw [checked]
  all_goals decide +kernel

end NilpotentLoops.RoundFour.ReducedV4C3
