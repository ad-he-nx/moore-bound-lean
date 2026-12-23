module

public import NilpotentLoops.ChartBatches

/-! Permutations and weights for the central-three contribution.
The tables are checked in Lean, including the cyclic travel of their points. -/

@[expose] public section

namespace NilpotentLoops.RoundFour.ThreeNumeric

open Loop FixedSystem CatalogData

set_option maxRecDepth 30000
set_option maxHeartbeats 1000000

def C8Codes : List TailCode := [
  #v[0,1,2,3,4,5,6], #v[2,5,0,3,6,1,4], #v[4,1,6,3,0,5,2], #v[6,5,4,3,2,1,0]
]

def C8Weights : List Nat := [
  109418989131512359210, 20920706406, 282816956970, 20920706406
]

private theorem C8Weight0 : checkedWeight #v[0,1,2,3,4,5,6] 109418989131512359210 := by decide +kernel
private theorem C8Weight1 : checkedWeight #v[2,5,0,3,6,1,4] 20920706406 := by decide +kernel
private theorem C8Weight2 : checkedWeight #v[4,1,6,3,0,5,2] 282816956970 := by decide +kernel
private theorem C8Weight3 : checkedWeight #v[6,5,4,3,2,1,0] 20920706406 := by decide +kernel

theorem C8Cert : WeightCert C8Codes C8Weights :=
  .cons C8Weight0 ( .cons C8Weight1 ( .cons C8Weight2 ( .cons C8Weight3 (
  .nil))))

private theorem C8CodeEq : autTailCodes (PointLabels.zmod 7) cyclicEightFast.values = C8Codes := by
  decide +kernel

attribute [local irreducible] ternaryCount autTailCodes in
theorem C8_value : ternaryCount (Q := cyc 8) (PointLabels.zmod 7) cyclicEightFast = 13677373682021341124 :=
  (ternaryCount_of_cert (Q := cyc 8) (PointLabels.zmod 7) cyclicEightFast C8Codes C8Weights C8CodeEq C8Cert).trans (by decide +kernel)

def C4C2Codes : List TailCode := [
  #v[0,1,2,3,4,5,6], #v[4,1,6,3,0,5,2], #v[0,2,1,3,4,6,5], #v[4,2,5,3,0,6,1], #v[0,5,6,3,4,1,2], #v[4,5,2,3,0,1,6],
  #v[0,6,5,3,4,2,1], #v[4,6,1,3,0,2,5]
]

def C4C2Weights : List Nat := [
  109418989131512359210, 282816956970, 282816956970, 1062882, 282816956970, 282816956970,
  282816956970, 1062882
]

private theorem C4C2Weight0 : checkedWeight #v[0,1,2,3,4,5,6] 109418989131512359210 := by decide +kernel
private theorem C4C2Weight1 : checkedWeight #v[4,1,6,3,0,5,2] 282816956970 := by decide +kernel
private theorem C4C2Weight2 : checkedWeight #v[0,2,1,3,4,6,5] 282816956970 := by decide +kernel
private theorem C4C2Weight3 : checkedWeight #v[4,2,5,3,0,6,1] 1062882 := by decide +kernel
private theorem C4C2Weight4 : checkedWeight #v[0,5,6,3,4,1,2] 282816956970 := by decide +kernel
private theorem C4C2Weight5 : checkedWeight #v[4,5,2,3,0,1,6] 282816956970 := by decide +kernel
private theorem C4C2Weight6 : checkedWeight #v[0,6,5,3,4,2,1] 282816956970 := by decide +kernel
private theorem C4C2Weight7 : checkedWeight #v[4,6,1,3,0,2,5] 1062882 := by decide +kernel

theorem C4C2Cert : WeightCert C4C2Codes C4C2Weights :=
  .cons C4C2Weight0 ( .cons C4C2Weight1 ( .cons C4C2Weight2 ( .cons C4C2Weight3 ( .cons C4C2Weight4 (
  .cons C4C2Weight5 ( .cons C4C2Weight6 ( .cons C4C2Weight7 (
  .nil))))))))

private theorem C4C2CodeEq : autTailCodes ⟨finProdFinEquiv, rfl⟩ fourTwoEightFast.values = C4C2Codes := by
  decide +kernel

attribute [local irreducible] ternaryCount autTailCodes in
theorem C4C2_value : ternaryCount (Q := c4c2) ⟨finProdFinEquiv, rfl⟩ fourTwoEightFast = 6838686909099954364 :=
  (ternaryCount_of_cert (Q := c4c2) ⟨finProdFinEquiv, rfl⟩ fourTwoEightFast C4C2Codes C4C2Weights C4C2CodeEq C4C2Cert).trans (by decide +kernel)

end NilpotentLoops.RoundFour.ThreeNumeric
