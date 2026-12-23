module

public import NilpotentLoops.ChartBatches

/-! Permutations and weights for the central-three contribution.
The tables are checked in Lean, including the cyclic travel of their points. -/

@[expose] public section

namespace NilpotentLoops.RoundFour.ThreeNumeric

open Loop FixedSystem CatalogData

set_option maxRecDepth 30000
set_option maxHeartbeats 1000000

def V8Codes : List TailCode := [
  #v[3,1,5,0,4,2,6], #v[4,1,6,0,3,2,5], #v[5,1,3,0,6,2,4], #v[6,1,4,0,5,2,3], #v[3,2,6,0,4,1,5], #v[4,2,5,0,3,1,6],
  #v[5,2,4,0,6,1,3], #v[6,2,3,0,5,1,4], #v[1,3,5,0,2,4,6], #v[2,3,6,0,1,4,5], #v[5,3,1,0,6,4,2], #v[6,3,2,0,5,4,1],
  #v[1,4,6,0,2,3,5], #v[2,4,5,0,1,3,6], #v[5,4,2,0,6,3,1], #v[6,4,1,0,5,3,2], #v[1,5,3,0,2,6,4], #v[2,5,4,0,1,6,3],
  #v[3,5,1,0,4,6,2], #v[4,5,2,0,3,6,1], #v[1,6,4,0,2,5,3], #v[2,6,3,0,1,5,4], #v[3,6,2,0,4,5,1], #v[4,6,1,0,3,5,2],
  #v[3,0,4,1,5,2,6], #v[4,0,3,1,6,2,5], #v[5,0,6,1,3,2,4], #v[6,0,5,1,4,2,3], #v[3,2,6,1,5,0,4], #v[4,2,5,1,6,0,3],
  #v[5,2,4,1,3,0,6], #v[6,2,3,1,4,0,5], #v[0,3,4,1,2,5,6], #v[2,3,6,1,0,5,4], #v[4,3,0,1,6,5,2], #v[6,3,2,1,4,5,0],
  #v[0,4,3,1,2,6,5], #v[2,4,5,1,0,6,3], #v[3,4,0,1,5,6,2], #v[5,4,2,1,3,6,0], #v[0,5,6,1,2,3,4], #v[2,5,4,1,0,3,6],
  #v[4,5,2,1,6,3,0], #v[6,5,0,1,4,3,2], #v[0,6,5,1,2,4,3], #v[2,6,3,1,0,4,5], #v[3,6,2,1,5,4,0], #v[5,6,0,1,3,4,2],
  #v[3,0,4,2,6,1,5], #v[4,0,3,2,5,1,6], #v[5,0,6,2,4,1,3], #v[6,0,5,2,3,1,4], #v[3,1,5,2,6,0,4], #v[4,1,6,2,5,0,3],
  #v[5,1,3,2,4,0,6], #v[6,1,4,2,3,0,5], #v[0,3,4,2,1,6,5], #v[1,3,5,2,0,6,4], #v[4,3,0,2,5,6,1], #v[5,3,1,2,4,6,0],
  #v[0,4,3,2,1,5,6], #v[1,4,6,2,0,5,3], #v[3,4,0,2,6,5,1], #v[6,4,1,2,3,5,0], #v[0,5,6,2,1,4,3], #v[1,5,3,2,0,4,6],
  #v[3,5,1,2,6,4,0], #v[6,5,0,2,3,4,1], #v[0,6,5,2,1,3,4], #v[1,6,4,2,0,3,5], #v[4,6,1,2,5,3,0], #v[5,6,0,2,4,3,1],
  #v[1,0,2,3,5,4,6], #v[2,0,1,3,6,4,5], #v[5,0,6,3,1,4,2], #v[6,0,5,3,2,4,1], #v[0,1,2,3,4,5,6], #v[2,1,0,3,6,5,4],
  #v[4,1,6,3,0,5,2], #v[6,1,4,3,2,5,0], #v[0,2,1,3,4,6,5], #v[1,2,0,3,5,6,4], #v[4,2,5,3,0,6,1], #v[5,2,4,3,1,6,0],
  #v[1,4,6,3,5,0,2], #v[2,4,5,3,6,0,1], #v[5,4,2,3,1,0,6], #v[6,4,1,3,2,0,5], #v[0,5,6,3,4,1,2], #v[2,5,4,3,6,1,0],
  #v[4,5,2,3,0,1,6], #v[6,5,0,3,2,1,4], #v[0,6,5,3,4,2,1], #v[1,6,4,3,5,2,0], #v[4,6,1,3,0,2,5], #v[5,6,0,3,1,2,4],
  #v[1,0,2,4,6,3,5], #v[2,0,1,4,5,3,6], #v[5,0,6,4,2,3,1], #v[6,0,5,4,1,3,2], #v[0,1,2,4,3,6,5], #v[2,1,0,4,5,6,3],
  #v[3,1,5,4,0,6,2], #v[5,1,3,4,2,6,0], #v[0,2,1,4,3,5,6], #v[1,2,0,4,6,5,3], #v[3,2,6,4,0,5,1], #v[6,2,3,4,1,5,0],
  #v[1,3,5,4,6,0,2], #v[2,3,6,4,5,0,1], #v[5,3,1,4,2,0,6], #v[6,3,2,4,1,0,5], #v[0,5,6,4,3,2,1], #v[1,5,3,4,6,2,0],
  #v[3,5,1,4,0,2,6], #v[6,5,0,4,1,2,3], #v[0,6,5,4,3,1,2], #v[2,6,3,4,5,1,0], #v[3,6,2,4,0,1,5], #v[5,6,0,4,2,1,3],
  #v[1,0,2,5,3,6,4], #v[2,0,1,5,4,6,3], #v[3,0,4,5,1,6,2], #v[4,0,3,5,2,6,1], #v[0,1,2,5,6,3,4], #v[2,1,0,5,4,3,6],
  #v[4,1,6,5,2,3,0], #v[6,1,4,5,0,3,2], #v[0,2,1,5,6,4,3], #v[1,2,0,5,3,4,6], #v[3,2,6,5,1,4,0], #v[6,2,3,5,0,4,1],
  #v[0,3,4,5,6,1,2], #v[2,3,6,5,4,1,0], #v[4,3,0,5,2,1,6], #v[6,3,2,5,0,1,4], #v[0,4,3,5,6,2,1], #v[1,4,6,5,3,2,0],
  #v[3,4,0,5,1,2,6], #v[6,4,1,5,0,2,3], #v[1,6,4,5,3,0,2], #v[2,6,3,5,4,0,1], #v[3,6,2,5,1,0,4], #v[4,6,1,5,2,0,3],
  #v[1,0,2,6,4,5,3], #v[2,0,1,6,3,5,4], #v[3,0,4,6,2,5,1], #v[4,0,3,6,1,5,2], #v[0,1,2,6,5,4,3], #v[2,1,0,6,3,4,5],
  #v[3,1,5,6,2,4,0], #v[5,1,3,6,0,4,2], #v[0,2,1,6,5,3,4], #v[1,2,0,6,4,3,5], #v[4,2,5,6,1,3,0], #v[5,2,4,6,0,3,1],
  #v[0,3,4,6,5,2,1], #v[1,3,5,6,4,2,0], #v[4,3,0,6,1,2,5], #v[5,3,1,6,0,2,4], #v[0,4,3,6,5,1,2], #v[2,4,5,6,3,1,0],
  #v[3,4,0,6,2,1,5], #v[5,4,2,6,0,1,3], #v[1,5,3,6,4,0,2], #v[2,5,4,6,3,0,1], #v[3,5,1,6,2,0,4], #v[4,5,2,6,1,0,3]
]

def V8Weights : List Nat := [
  282816956970, 4782970, 1062882, 4782970, 1062882, 4782970,
  730, 730, 4782970, 730, 730, 1062882,
  730, 1062882, 4782970, 730, 730, 730,
  1062882, 4782970, 1062882, 4782970, 282816956970, 4782970,
  4782970, 730, 730, 1062882, 730, 730,
  1062882, 4782970, 282816956970, 1062882, 1062882, 282816956970,
  1062882, 730, 730, 4782970, 4782970, 4782970,
  4782970, 4782970, 4782970, 730, 1062882, 730,
  730, 1062882, 4782970, 730, 1062882, 4782970,
  282816956970, 4782970, 1062882, 730, 730, 4782970,
  282816956970, 4782970, 4782970, 1062882, 4782970, 1062882,
  730, 730, 4782970, 730, 730, 1062882,
  282816956970, 4782970, 1062882, 4782970, 109418989131512359210, 282816956970,
  282816956970, 282816956970, 282816956970, 4782970, 1062882, 4782970,
  1062882, 4782970, 282816956970, 4782970, 282816956970, 1062882,
  282816956970, 1062882, 282816956970, 4782970, 1062882, 4782970,
  1062882, 4782970, 730, 730, 282816956970, 1062882,
  4782970, 4782970, 282816956970, 4782970, 4782970, 1062882,
  730, 730, 1062882, 4782970, 1062882, 730,
  4782970, 730, 1062882, 730, 4782970, 730,
  1062882, 4782970, 730, 730, 282816956970, 282816956970,
  1062882, 1062882, 1062882, 4782970, 730, 730,
  4782970, 4782970, 4782970, 4782970, 4782970, 730,
  1062882, 730, 730, 1062882, 4782970, 730,
  282816956970, 4782970, 1062882, 4782970, 282816956970, 1062882,
  4782970, 4782970, 1062882, 4782970, 730, 730,
  4782970, 1062882, 730, 730, 4782970, 730,
  730, 1062882, 4782970, 730, 730, 1062882
]

private theorem V8Weight0 : checkedWeight #v[3,1,5,0,4,2,6] 282816956970 := by decide +kernel
private theorem V8Weight1 : checkedWeight #v[4,1,6,0,3,2,5] 4782970 := by decide +kernel
private theorem V8Weight2 : checkedWeight #v[5,1,3,0,6,2,4] 1062882 := by decide +kernel
private theorem V8Weight3 : checkedWeight #v[6,1,4,0,5,2,3] 4782970 := by decide +kernel
private theorem V8Weight4 : checkedWeight #v[3,2,6,0,4,1,5] 1062882 := by decide +kernel
private theorem V8Weight5 : checkedWeight #v[4,2,5,0,3,1,6] 4782970 := by decide +kernel
private theorem V8Weight6 : checkedWeight #v[5,2,4,0,6,1,3] 730 := by decide +kernel
private theorem V8Weight7 : checkedWeight #v[6,2,3,0,5,1,4] 730 := by decide +kernel
private theorem V8Weight8 : checkedWeight #v[1,3,5,0,2,4,6] 4782970 := by decide +kernel
private theorem V8Weight9 : checkedWeight #v[2,3,6,0,1,4,5] 730 := by decide +kernel
private theorem V8Weight10 : checkedWeight #v[5,3,1,0,6,4,2] 730 := by decide +kernel
private theorem V8Weight11 : checkedWeight #v[6,3,2,0,5,4,1] 1062882 := by decide +kernel
private theorem V8Weight12 : checkedWeight #v[1,4,6,0,2,3,5] 730 := by decide +kernel
private theorem V8Weight13 : checkedWeight #v[2,4,5,0,1,3,6] 1062882 := by decide +kernel
private theorem V8Weight14 : checkedWeight #v[5,4,2,0,6,3,1] 4782970 := by decide +kernel
private theorem V8Weight15 : checkedWeight #v[6,4,1,0,5,3,2] 730 := by decide +kernel
private theorem V8Weight16 : checkedWeight #v[1,5,3,0,2,6,4] 730 := by decide +kernel
private theorem V8Weight17 : checkedWeight #v[2,5,4,0,1,6,3] 730 := by decide +kernel
private theorem V8Weight18 : checkedWeight #v[3,5,1,0,4,6,2] 1062882 := by decide +kernel
private theorem V8Weight19 : checkedWeight #v[4,5,2,0,3,6,1] 4782970 := by decide +kernel
private theorem V8Weight20 : checkedWeight #v[1,6,4,0,2,5,3] 1062882 := by decide +kernel
private theorem V8Weight21 : checkedWeight #v[2,6,3,0,1,5,4] 4782970 := by decide +kernel
private theorem V8Weight22 : checkedWeight #v[3,6,2,0,4,5,1] 282816956970 := by decide +kernel
private theorem V8Weight23 : checkedWeight #v[4,6,1,0,3,5,2] 4782970 := by decide +kernel
private theorem V8Weight24 : checkedWeight #v[3,0,4,1,5,2,6] 4782970 := by decide +kernel
private theorem V8Weight25 : checkedWeight #v[4,0,3,1,6,2,5] 730 := by decide +kernel
private theorem V8Weight26 : checkedWeight #v[5,0,6,1,3,2,4] 730 := by decide +kernel
private theorem V8Weight27 : checkedWeight #v[6,0,5,1,4,2,3] 1062882 := by decide +kernel
private theorem V8Weight28 : checkedWeight #v[3,2,6,1,5,0,4] 730 := by decide +kernel
private theorem V8Weight29 : checkedWeight #v[4,2,5,1,6,0,3] 730 := by decide +kernel
private theorem V8Weight30 : checkedWeight #v[5,2,4,1,3,0,6] 1062882 := by decide +kernel
private theorem V8Weight31 : checkedWeight #v[6,2,3,1,4,0,5] 4782970 := by decide +kernel
private theorem V8Weight32 : checkedWeight #v[0,3,4,1,2,5,6] 282816956970 := by decide +kernel
private theorem V8Weight33 : checkedWeight #v[2,3,6,1,0,5,4] 1062882 := by decide +kernel
private theorem V8Weight34 : checkedWeight #v[4,3,0,1,6,5,2] 1062882 := by decide +kernel
private theorem V8Weight35 : checkedWeight #v[6,3,2,1,4,5,0] 282816956970 := by decide +kernel
private theorem V8Weight36 : checkedWeight #v[0,4,3,1,2,6,5] 1062882 := by decide +kernel
private theorem V8Weight37 : checkedWeight #v[2,4,5,1,0,6,3] 730 := by decide +kernel
private theorem V8Weight38 : checkedWeight #v[3,4,0,1,5,6,2] 730 := by decide +kernel
private theorem V8Weight39 : checkedWeight #v[5,4,2,1,3,6,0] 4782970 := by decide +kernel
private theorem V8Weight40 : checkedWeight #v[0,5,6,1,2,3,4] 4782970 := by decide +kernel
private theorem V8Weight41 : checkedWeight #v[2,5,4,1,0,3,6] 4782970 := by decide +kernel
private theorem V8Weight42 : checkedWeight #v[4,5,2,1,6,3,0] 4782970 := by decide +kernel
private theorem V8Weight43 : checkedWeight #v[6,5,0,1,4,3,2] 4782970 := by decide +kernel
private theorem V8Weight44 : checkedWeight #v[0,6,5,1,2,4,3] 4782970 := by decide +kernel
private theorem V8Weight45 : checkedWeight #v[2,6,3,1,0,4,5] 730 := by decide +kernel
private theorem V8Weight46 : checkedWeight #v[3,6,2,1,5,4,0] 1062882 := by decide +kernel
private theorem V8Weight47 : checkedWeight #v[5,6,0,1,3,4,2] 730 := by decide +kernel
private theorem V8Weight48 : checkedWeight #v[3,0,4,2,6,1,5] 730 := by decide +kernel
private theorem V8Weight49 : checkedWeight #v[4,0,3,2,5,1,6] 1062882 := by decide +kernel
private theorem V8Weight50 : checkedWeight #v[5,0,6,2,4,1,3] 4782970 := by decide +kernel
private theorem V8Weight51 : checkedWeight #v[6,0,5,2,3,1,4] 730 := by decide +kernel
private theorem V8Weight52 : checkedWeight #v[3,1,5,2,6,0,4] 1062882 := by decide +kernel
private theorem V8Weight53 : checkedWeight #v[4,1,6,2,5,0,3] 4782970 := by decide +kernel
private theorem V8Weight54 : checkedWeight #v[5,1,3,2,4,0,6] 282816956970 := by decide +kernel
private theorem V8Weight55 : checkedWeight #v[6,1,4,2,3,0,5] 4782970 := by decide +kernel
private theorem V8Weight56 : checkedWeight #v[0,3,4,2,1,6,5] 1062882 := by decide +kernel
private theorem V8Weight57 : checkedWeight #v[1,3,5,2,0,6,4] 730 := by decide +kernel
private theorem V8Weight58 : checkedWeight #v[4,3,0,2,5,6,1] 730 := by decide +kernel
private theorem V8Weight59 : checkedWeight #v[5,3,1,2,4,6,0] 4782970 := by decide +kernel
private theorem V8Weight60 : checkedWeight #v[0,4,3,2,1,5,6] 282816956970 := by decide +kernel
private theorem V8Weight61 : checkedWeight #v[1,4,6,2,0,5,3] 4782970 := by decide +kernel
private theorem V8Weight62 : checkedWeight #v[3,4,0,2,6,5,1] 4782970 := by decide +kernel
private theorem V8Weight63 : checkedWeight #v[6,4,1,2,3,5,0] 1062882 := by decide +kernel
private theorem V8Weight64 : checkedWeight #v[0,5,6,2,1,4,3] 4782970 := by decide +kernel
private theorem V8Weight65 : checkedWeight #v[1,5,3,2,0,4,6] 1062882 := by decide +kernel
private theorem V8Weight66 : checkedWeight #v[3,5,1,2,6,4,0] 730 := by decide +kernel
private theorem V8Weight67 : checkedWeight #v[6,5,0,2,3,4,1] 730 := by decide +kernel
private theorem V8Weight68 : checkedWeight #v[0,6,5,2,1,3,4] 4782970 := by decide +kernel
private theorem V8Weight69 : checkedWeight #v[1,6,4,2,0,3,5] 730 := by decide +kernel
private theorem V8Weight70 : checkedWeight #v[4,6,1,2,5,3,0] 730 := by decide +kernel
private theorem V8Weight71 : checkedWeight #v[5,6,0,2,4,3,1] 1062882 := by decide +kernel
private theorem V8Weight72 : checkedWeight #v[1,0,2,3,5,4,6] 282816956970 := by decide +kernel
private theorem V8Weight73 : checkedWeight #v[2,0,1,3,6,4,5] 4782970 := by decide +kernel
private theorem V8Weight74 : checkedWeight #v[5,0,6,3,1,4,2] 1062882 := by decide +kernel
private theorem V8Weight75 : checkedWeight #v[6,0,5,3,2,4,1] 4782970 := by decide +kernel
private theorem V8Weight76 : checkedWeight #v[0,1,2,3,4,5,6] 109418989131512359210 := by decide +kernel
private theorem V8Weight77 : checkedWeight #v[2,1,0,3,6,5,4] 282816956970 := by decide +kernel
private theorem V8Weight78 : checkedWeight #v[4,1,6,3,0,5,2] 282816956970 := by decide +kernel
private theorem V8Weight79 : checkedWeight #v[6,1,4,3,2,5,0] 282816956970 := by decide +kernel
private theorem V8Weight80 : checkedWeight #v[0,2,1,3,4,6,5] 282816956970 := by decide +kernel
private theorem V8Weight81 : checkedWeight #v[1,2,0,3,5,6,4] 4782970 := by decide +kernel
private theorem V8Weight82 : checkedWeight #v[4,2,5,3,0,6,1] 1062882 := by decide +kernel
private theorem V8Weight83 : checkedWeight #v[5,2,4,3,1,6,0] 4782970 := by decide +kernel
private theorem V8Weight84 : checkedWeight #v[1,4,6,3,5,0,2] 1062882 := by decide +kernel
private theorem V8Weight85 : checkedWeight #v[2,4,5,3,6,0,1] 4782970 := by decide +kernel
private theorem V8Weight86 : checkedWeight #v[5,4,2,3,1,0,6] 282816956970 := by decide +kernel
private theorem V8Weight87 : checkedWeight #v[6,4,1,3,2,0,5] 4782970 := by decide +kernel
private theorem V8Weight88 : checkedWeight #v[0,5,6,3,4,1,2] 282816956970 := by decide +kernel
private theorem V8Weight89 : checkedWeight #v[2,5,4,3,6,1,0] 1062882 := by decide +kernel
private theorem V8Weight90 : checkedWeight #v[4,5,2,3,0,1,6] 282816956970 := by decide +kernel
private theorem V8Weight91 : checkedWeight #v[6,5,0,3,2,1,4] 1062882 := by decide +kernel
private theorem V8Weight92 : checkedWeight #v[0,6,5,3,4,2,1] 282816956970 := by decide +kernel
private theorem V8Weight93 : checkedWeight #v[1,6,4,3,5,2,0] 4782970 := by decide +kernel
private theorem V8Weight94 : checkedWeight #v[4,6,1,3,0,2,5] 1062882 := by decide +kernel
private theorem V8Weight95 : checkedWeight #v[5,6,0,3,1,2,4] 4782970 := by decide +kernel
private theorem V8Weight96 : checkedWeight #v[1,0,2,4,6,3,5] 1062882 := by decide +kernel
private theorem V8Weight97 : checkedWeight #v[2,0,1,4,5,3,6] 4782970 := by decide +kernel
private theorem V8Weight98 : checkedWeight #v[5,0,6,4,2,3,1] 730 := by decide +kernel
private theorem V8Weight99 : checkedWeight #v[6,0,5,4,1,3,2] 730 := by decide +kernel
private theorem V8Weight100 : checkedWeight #v[0,1,2,4,3,6,5] 282816956970 := by decide +kernel
private theorem V8Weight101 : checkedWeight #v[2,1,0,4,5,6,3] 1062882 := by decide +kernel
private theorem V8Weight102 : checkedWeight #v[3,1,5,4,0,6,2] 4782970 := by decide +kernel
private theorem V8Weight103 : checkedWeight #v[5,1,3,4,2,6,0] 4782970 := by decide +kernel
private theorem V8Weight104 : checkedWeight #v[0,2,1,4,3,5,6] 282816956970 := by decide +kernel
private theorem V8Weight105 : checkedWeight #v[1,2,0,4,6,5,3] 4782970 := by decide +kernel
private theorem V8Weight106 : checkedWeight #v[3,2,6,4,0,5,1] 4782970 := by decide +kernel
private theorem V8Weight107 : checkedWeight #v[6,2,3,4,1,5,0] 1062882 := by decide +kernel
private theorem V8Weight108 : checkedWeight #v[1,3,5,4,6,0,2] 730 := by decide +kernel
private theorem V8Weight109 : checkedWeight #v[2,3,6,4,5,0,1] 730 := by decide +kernel
private theorem V8Weight110 : checkedWeight #v[5,3,1,4,2,0,6] 1062882 := by decide +kernel
private theorem V8Weight111 : checkedWeight #v[6,3,2,4,1,0,5] 4782970 := by decide +kernel
private theorem V8Weight112 : checkedWeight #v[0,5,6,4,3,2,1] 1062882 := by decide +kernel
private theorem V8Weight113 : checkedWeight #v[1,5,3,4,6,2,0] 730 := by decide +kernel
private theorem V8Weight114 : checkedWeight #v[3,5,1,4,0,2,6] 4782970 := by decide +kernel
private theorem V8Weight115 : checkedWeight #v[6,5,0,4,1,2,3] 730 := by decide +kernel
private theorem V8Weight116 : checkedWeight #v[0,6,5,4,3,1,2] 1062882 := by decide +kernel
private theorem V8Weight117 : checkedWeight #v[2,6,3,4,5,1,0] 730 := by decide +kernel
private theorem V8Weight118 : checkedWeight #v[3,6,2,4,0,1,5] 4782970 := by decide +kernel
private theorem V8Weight119 : checkedWeight #v[5,6,0,4,2,1,3] 730 := by decide +kernel
private theorem V8Weight120 : checkedWeight #v[1,0,2,5,3,6,4] 1062882 := by decide +kernel
private theorem V8Weight121 : checkedWeight #v[2,0,1,5,4,6,3] 4782970 := by decide +kernel
private theorem V8Weight122 : checkedWeight #v[3,0,4,5,1,6,2] 730 := by decide +kernel
private theorem V8Weight123 : checkedWeight #v[4,0,3,5,2,6,1] 730 := by decide +kernel
private theorem V8Weight124 : checkedWeight #v[0,1,2,5,6,3,4] 282816956970 := by decide +kernel
private theorem V8Weight125 : checkedWeight #v[2,1,0,5,4,3,6] 282816956970 := by decide +kernel
private theorem V8Weight126 : checkedWeight #v[4,1,6,5,2,3,0] 1062882 := by decide +kernel
private theorem V8Weight127 : checkedWeight #v[6,1,4,5,0,3,2] 1062882 := by decide +kernel
private theorem V8Weight128 : checkedWeight #v[0,2,1,5,6,4,3] 1062882 := by decide +kernel
private theorem V8Weight129 : checkedWeight #v[1,2,0,5,3,4,6] 4782970 := by decide +kernel
private theorem V8Weight130 : checkedWeight #v[3,2,6,5,1,4,0] 730 := by decide +kernel
private theorem V8Weight131 : checkedWeight #v[6,2,3,5,0,4,1] 730 := by decide +kernel
private theorem V8Weight132 : checkedWeight #v[0,3,4,5,6,1,2] 4782970 := by decide +kernel
private theorem V8Weight133 : checkedWeight #v[2,3,6,5,4,1,0] 4782970 := by decide +kernel
private theorem V8Weight134 : checkedWeight #v[4,3,0,5,2,1,6] 4782970 := by decide +kernel
private theorem V8Weight135 : checkedWeight #v[6,3,2,5,0,1,4] 4782970 := by decide +kernel
private theorem V8Weight136 : checkedWeight #v[0,4,3,5,6,2,1] 4782970 := by decide +kernel
private theorem V8Weight137 : checkedWeight #v[1,4,6,5,3,2,0] 730 := by decide +kernel
private theorem V8Weight138 : checkedWeight #v[3,4,0,5,1,2,6] 1062882 := by decide +kernel
private theorem V8Weight139 : checkedWeight #v[6,4,1,5,0,2,3] 730 := by decide +kernel
private theorem V8Weight140 : checkedWeight #v[1,6,4,5,3,0,2] 730 := by decide +kernel
private theorem V8Weight141 : checkedWeight #v[2,6,3,5,4,0,1] 1062882 := by decide +kernel
private theorem V8Weight142 : checkedWeight #v[3,6,2,5,1,0,4] 4782970 := by decide +kernel
private theorem V8Weight143 : checkedWeight #v[4,6,1,5,2,0,3] 730 := by decide +kernel
private theorem V8Weight144 : checkedWeight #v[1,0,2,6,4,5,3] 282816956970 := by decide +kernel
private theorem V8Weight145 : checkedWeight #v[2,0,1,6,3,5,4] 4782970 := by decide +kernel
private theorem V8Weight146 : checkedWeight #v[3,0,4,6,2,5,1] 1062882 := by decide +kernel
private theorem V8Weight147 : checkedWeight #v[4,0,3,6,1,5,2] 4782970 := by decide +kernel
private theorem V8Weight148 : checkedWeight #v[0,1,2,6,5,4,3] 282816956970 := by decide +kernel
private theorem V8Weight149 : checkedWeight #v[2,1,0,6,3,4,5] 1062882 := by decide +kernel
private theorem V8Weight150 : checkedWeight #v[3,1,5,6,2,4,0] 4782970 := by decide +kernel
private theorem V8Weight151 : checkedWeight #v[5,1,3,6,0,4,2] 4782970 := by decide +kernel
private theorem V8Weight152 : checkedWeight #v[0,2,1,6,5,3,4] 1062882 := by decide +kernel
private theorem V8Weight153 : checkedWeight #v[1,2,0,6,4,3,5] 4782970 := by decide +kernel
private theorem V8Weight154 : checkedWeight #v[4,2,5,6,1,3,0] 730 := by decide +kernel
private theorem V8Weight155 : checkedWeight #v[5,2,4,6,0,3,1] 730 := by decide +kernel
private theorem V8Weight156 : checkedWeight #v[0,3,4,6,5,2,1] 4782970 := by decide +kernel
private theorem V8Weight157 : checkedWeight #v[1,3,5,6,4,2,0] 1062882 := by decide +kernel
private theorem V8Weight158 : checkedWeight #v[4,3,0,6,1,2,5] 730 := by decide +kernel
private theorem V8Weight159 : checkedWeight #v[5,3,1,6,0,2,4] 730 := by decide +kernel
private theorem V8Weight160 : checkedWeight #v[0,4,3,6,5,1,2] 4782970 := by decide +kernel
private theorem V8Weight161 : checkedWeight #v[2,4,5,6,3,1,0] 730 := by decide +kernel
private theorem V8Weight162 : checkedWeight #v[3,4,0,6,2,1,5] 730 := by decide +kernel
private theorem V8Weight163 : checkedWeight #v[5,4,2,6,0,1,3] 1062882 := by decide +kernel
private theorem V8Weight164 : checkedWeight #v[1,5,3,6,4,0,2] 4782970 := by decide +kernel
private theorem V8Weight165 : checkedWeight #v[2,5,4,6,3,0,1] 730 := by decide +kernel
private theorem V8Weight166 : checkedWeight #v[3,5,1,6,2,0,4] 730 := by decide +kernel
private theorem V8Weight167 : checkedWeight #v[4,5,2,6,1,0,3] 1062882 := by decide +kernel

theorem V8Cert : WeightCert V8Codes V8Weights :=
  .cons V8Weight0 ( .cons V8Weight1 ( .cons V8Weight2 ( .cons V8Weight3 ( .cons V8Weight4 (
  .cons V8Weight5 ( .cons V8Weight6 ( .cons V8Weight7 ( .cons V8Weight8 ( .cons V8Weight9 (
  .cons V8Weight10 ( .cons V8Weight11 ( .cons V8Weight12 ( .cons V8Weight13 ( .cons V8Weight14 (
  .cons V8Weight15 ( .cons V8Weight16 ( .cons V8Weight17 ( .cons V8Weight18 ( .cons V8Weight19 (
  .cons V8Weight20 ( .cons V8Weight21 ( .cons V8Weight22 ( .cons V8Weight23 ( .cons V8Weight24 (
  .cons V8Weight25 ( .cons V8Weight26 ( .cons V8Weight27 ( .cons V8Weight28 ( .cons V8Weight29 (
  .cons V8Weight30 ( .cons V8Weight31 ( .cons V8Weight32 ( .cons V8Weight33 ( .cons V8Weight34 (
  .cons V8Weight35 ( .cons V8Weight36 ( .cons V8Weight37 ( .cons V8Weight38 ( .cons V8Weight39 (
  .cons V8Weight40 ( .cons V8Weight41 ( .cons V8Weight42 ( .cons V8Weight43 ( .cons V8Weight44 (
  .cons V8Weight45 ( .cons V8Weight46 ( .cons V8Weight47 ( .cons V8Weight48 ( .cons V8Weight49 (
  .cons V8Weight50 ( .cons V8Weight51 ( .cons V8Weight52 ( .cons V8Weight53 ( .cons V8Weight54 (
  .cons V8Weight55 ( .cons V8Weight56 ( .cons V8Weight57 ( .cons V8Weight58 ( .cons V8Weight59 (
  .cons V8Weight60 ( .cons V8Weight61 ( .cons V8Weight62 ( .cons V8Weight63 ( .cons V8Weight64 (
  .cons V8Weight65 ( .cons V8Weight66 ( .cons V8Weight67 ( .cons V8Weight68 ( .cons V8Weight69 (
  .cons V8Weight70 ( .cons V8Weight71 ( .cons V8Weight72 ( .cons V8Weight73 ( .cons V8Weight74 (
  .cons V8Weight75 ( .cons V8Weight76 ( .cons V8Weight77 ( .cons V8Weight78 ( .cons V8Weight79 (
  .cons V8Weight80 ( .cons V8Weight81 ( .cons V8Weight82 ( .cons V8Weight83 ( .cons V8Weight84 (
  .cons V8Weight85 ( .cons V8Weight86 ( .cons V8Weight87 ( .cons V8Weight88 ( .cons V8Weight89 (
  .cons V8Weight90 ( .cons V8Weight91 ( .cons V8Weight92 ( .cons V8Weight93 ( .cons V8Weight94 (
  .cons V8Weight95 ( .cons V8Weight96 ( .cons V8Weight97 ( .cons V8Weight98 ( .cons V8Weight99 (
  .cons V8Weight100 ( .cons V8Weight101 ( .cons V8Weight102 ( .cons V8Weight103 ( .cons V8Weight104 (
  .cons V8Weight105 ( .cons V8Weight106 ( .cons V8Weight107 ( .cons V8Weight108 ( .cons V8Weight109 (
  .cons V8Weight110 ( .cons V8Weight111 ( .cons V8Weight112 ( .cons V8Weight113 ( .cons V8Weight114 (
  .cons V8Weight115 ( .cons V8Weight116 ( .cons V8Weight117 ( .cons V8Weight118 ( .cons V8Weight119 (
  .cons V8Weight120 ( .cons V8Weight121 ( .cons V8Weight122 ( .cons V8Weight123 ( .cons V8Weight124 (
  .cons V8Weight125 ( .cons V8Weight126 ( .cons V8Weight127 ( .cons V8Weight128 ( .cons V8Weight129 (
  .cons V8Weight130 ( .cons V8Weight131 ( .cons V8Weight132 ( .cons V8Weight133 ( .cons V8Weight134 (
  .cons V8Weight135 ( .cons V8Weight136 ( .cons V8Weight137 ( .cons V8Weight138 ( .cons V8Weight139 (
  .cons V8Weight140 ( .cons V8Weight141 ( .cons V8Weight142 ( .cons V8Weight143 ( .cons V8Weight144 (
  .cons V8Weight145 ( .cons V8Weight146 ( .cons V8Weight147 ( .cons V8Weight148 ( .cons V8Weight149 (
  .cons V8Weight150 ( .cons V8Weight151 ( .cons V8Weight152 ( .cons V8Weight153 ( .cons V8Weight154 (
  .cons V8Weight155 ( .cons V8Weight156 ( .cons V8Weight157 ( .cons V8Weight158 ( .cons V8Weight159 (
  .cons V8Weight160 ( .cons V8Weight161 ( .cons V8Weight162 ( .cons V8Weight163 ( .cons V8Weight164 (
  .cons V8Weight165 ( .cons V8Weight166 ( .cons V8Weight167 (
  .nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

private def v8Slice0 : List (Fin 512) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]
private def v8Out0 : List TailCode := []
private theorem v8Part0 : v8CodeBlock v8Slice0 = v8Out0 := by decide +kernel

private def v8Slice1 : List (Fin 512) := [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31]
private def v8Out1 : List TailCode := []
private theorem v8Part1 : v8CodeBlock v8Slice1 = v8Out1 := by decide +kernel

private def v8Slice2 : List (Fin 512) := [32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47]
private def v8Out2 : List TailCode := []
private theorem v8Part2 : v8CodeBlock v8Slice2 = v8Out2 := by decide +kernel

private def v8Slice3 : List (Fin 512) := [48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63]
private def v8Out3 : List TailCode := []
private theorem v8Part3 : v8CodeBlock v8Slice3 = v8Out3 := by decide +kernel

private def v8Slice4 : List (Fin 512) := [64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79]
private def v8Out4 : List TailCode := []
private theorem v8Part4 : v8CodeBlock v8Slice4 = v8Out4 := by decide +kernel

private def v8Slice5 : List (Fin 512) := [80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95]
private def v8Out5 : List TailCode := [#v[3,1,5,0,4,2,6], #v[4,1,6,0,3,2,5], #v[5,1,3,0,6,2,4], #v[6,1,4,0,5,2,3], #v[3,2,6,0,4,1,5], #v[4,2,5,0,3,1,6], #v[5,2,4,0,6,1,3], #v[6,2,3,0,5,1,4]]
private theorem v8Part5 : v8CodeBlock v8Slice5 = v8Out5 := by decide +kernel

private def v8Slice6 : List (Fin 512) := [96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111]
private def v8Out6 : List TailCode := [#v[1,3,5,0,2,4,6], #v[2,3,6,0,1,4,5], #v[5,3,1,0,6,4,2], #v[6,3,2,0,5,4,1], #v[1,4,6,0,2,3,5], #v[2,4,5,0,1,3,6], #v[5,4,2,0,6,3,1], #v[6,4,1,0,5,3,2]]
private theorem v8Part6 : v8CodeBlock v8Slice6 = v8Out6 := by decide +kernel

private def v8Slice7 : List (Fin 512) := [112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127]
private def v8Out7 : List TailCode := [#v[1,5,3,0,2,6,4], #v[2,5,4,0,1,6,3], #v[3,5,1,0,4,6,2], #v[4,5,2,0,3,6,1], #v[1,6,4,0,2,5,3], #v[2,6,3,0,1,5,4], #v[3,6,2,0,4,5,1], #v[4,6,1,0,3,5,2]]
private theorem v8Part7 : v8CodeBlock v8Slice7 = v8Out7 := by decide +kernel

private def v8Slice8 : List (Fin 512) := [128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143]
private def v8Out8 : List TailCode := [#v[3,0,4,1,5,2,6], #v[4,0,3,1,6,2,5], #v[5,0,6,1,3,2,4], #v[6,0,5,1,4,2,3]]
private theorem v8Part8 : v8CodeBlock v8Slice8 = v8Out8 := by decide +kernel

private def v8Slice9 : List (Fin 512) := [144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159]
private def v8Out9 : List TailCode := [#v[3,2,6,1,5,0,4], #v[4,2,5,1,6,0,3], #v[5,2,4,1,3,0,6], #v[6,2,3,1,4,0,5]]
private theorem v8Part9 : v8CodeBlock v8Slice9 = v8Out9 := by decide +kernel

private def v8Slice10 : List (Fin 512) := [160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175]
private def v8Out10 : List TailCode := [#v[0,3,4,1,2,5,6], #v[2,3,6,1,0,5,4], #v[4,3,0,1,6,5,2], #v[6,3,2,1,4,5,0], #v[0,4,3,1,2,6,5], #v[2,4,5,1,0,6,3], #v[3,4,0,1,5,6,2], #v[5,4,2,1,3,6,0]]
private theorem v8Part10 : v8CodeBlock v8Slice10 = v8Out10 := by decide +kernel

private def v8Slice11 : List (Fin 512) := [176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191]
private def v8Out11 : List TailCode := [#v[0,5,6,1,2,3,4], #v[2,5,4,1,0,3,6], #v[4,5,2,1,6,3,0], #v[6,5,0,1,4,3,2], #v[0,6,5,1,2,4,3], #v[2,6,3,1,0,4,5], #v[3,6,2,1,5,4,0], #v[5,6,0,1,3,4,2]]
private theorem v8Part11 : v8CodeBlock v8Slice11 = v8Out11 := by decide +kernel

private def v8Slice12 : List (Fin 512) := [192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207]
private def v8Out12 : List TailCode := [#v[3,0,4,2,6,1,5], #v[4,0,3,2,5,1,6], #v[5,0,6,2,4,1,3], #v[6,0,5,2,3,1,4]]
private theorem v8Part12 : v8CodeBlock v8Slice12 = v8Out12 := by decide +kernel

private def v8Slice13 : List (Fin 512) := [208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223]
private def v8Out13 : List TailCode := [#v[3,1,5,2,6,0,4], #v[4,1,6,2,5,0,3], #v[5,1,3,2,4,0,6], #v[6,1,4,2,3,0,5]]
private theorem v8Part13 : v8CodeBlock v8Slice13 = v8Out13 := by decide +kernel

private def v8Slice14 : List (Fin 512) := [224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239]
private def v8Out14 : List TailCode := [#v[0,3,4,2,1,6,5], #v[1,3,5,2,0,6,4], #v[4,3,0,2,5,6,1], #v[5,3,1,2,4,6,0], #v[0,4,3,2,1,5,6], #v[1,4,6,2,0,5,3], #v[3,4,0,2,6,5,1], #v[6,4,1,2,3,5,0]]
private theorem v8Part14 : v8CodeBlock v8Slice14 = v8Out14 := by decide +kernel

private def v8Slice15 : List (Fin 512) := [240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255]
private def v8Out15 : List TailCode := [#v[0,5,6,2,1,4,3], #v[1,5,3,2,0,4,6], #v[3,5,1,2,6,4,0], #v[6,5,0,2,3,4,1], #v[0,6,5,2,1,3,4], #v[1,6,4,2,0,3,5], #v[4,6,1,2,5,3,0], #v[5,6,0,2,4,3,1]]
private theorem v8Part15 : v8CodeBlock v8Slice15 = v8Out15 := by decide +kernel

private def v8Slice16 : List (Fin 512) := [256, 257, 258, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271]
private def v8Out16 : List TailCode := [#v[1,0,2,3,5,4,6], #v[2,0,1,3,6,4,5], #v[5,0,6,3,1,4,2], #v[6,0,5,3,2,4,1]]
private theorem v8Part16 : v8CodeBlock v8Slice16 = v8Out16 := by decide +kernel

private def v8Slice17 : List (Fin 512) := [272, 273, 274, 275, 276, 277, 278, 279, 280, 281, 282, 283, 284, 285, 286, 287]
private def v8Out17 : List TailCode := [#v[0,1,2,3,4,5,6], #v[2,1,0,3,6,5,4], #v[4,1,6,3,0,5,2], #v[6,1,4,3,2,5,0], #v[0,2,1,3,4,6,5], #v[1,2,0,3,5,6,4], #v[4,2,5,3,0,6,1], #v[5,2,4,3,1,6,0]]
private theorem v8Part17 : v8CodeBlock v8Slice17 = v8Out17 := by decide +kernel

private def v8Slice18 : List (Fin 512) := [288, 289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299, 300, 301, 302, 303]
private def v8Out18 : List TailCode := [#v[1,4,6,3,5,0,2], #v[2,4,5,3,6,0,1], #v[5,4,2,3,1,0,6], #v[6,4,1,3,2,0,5]]
private theorem v8Part18 : v8CodeBlock v8Slice18 = v8Out18 := by decide +kernel

private def v8Slice19 : List (Fin 512) := [304, 305, 306, 307, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319]
private def v8Out19 : List TailCode := [#v[0,5,6,3,4,1,2], #v[2,5,4,3,6,1,0], #v[4,5,2,3,0,1,6], #v[6,5,0,3,2,1,4], #v[0,6,5,3,4,2,1], #v[1,6,4,3,5,2,0], #v[4,6,1,3,0,2,5], #v[5,6,0,3,1,2,4]]
private theorem v8Part19 : v8CodeBlock v8Slice19 = v8Out19 := by decide +kernel

private def v8Slice20 : List (Fin 512) := [320, 321, 322, 323, 324, 325, 326, 327, 328, 329, 330, 331, 332, 333, 334, 335]
private def v8Out20 : List TailCode := [#v[1,0,2,4,6,3,5], #v[2,0,1,4,5,3,6], #v[5,0,6,4,2,3,1], #v[6,0,5,4,1,3,2]]
private theorem v8Part20 : v8CodeBlock v8Slice20 = v8Out20 := by decide +kernel

private def v8Slice21 : List (Fin 512) := [336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350, 351]
private def v8Out21 : List TailCode := [#v[0,1,2,4,3,6,5], #v[2,1,0,4,5,6,3], #v[3,1,5,4,0,6,2], #v[5,1,3,4,2,6,0], #v[0,2,1,4,3,5,6], #v[1,2,0,4,6,5,3], #v[3,2,6,4,0,5,1], #v[6,2,3,4,1,5,0]]
private theorem v8Part21 : v8CodeBlock v8Slice21 = v8Out21 := by decide +kernel

private def v8Slice22 : List (Fin 512) := [352, 353, 354, 355, 356, 357, 358, 359, 360, 361, 362, 363, 364, 365, 366, 367]
private def v8Out22 : List TailCode := [#v[1,3,5,4,6,0,2], #v[2,3,6,4,5,0,1], #v[5,3,1,4,2,0,6], #v[6,3,2,4,1,0,5]]
private theorem v8Part22 : v8CodeBlock v8Slice22 = v8Out22 := by decide +kernel

private def v8Slice23 : List (Fin 512) := [368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383]
private def v8Out23 : List TailCode := [#v[0,5,6,4,3,2,1], #v[1,5,3,4,6,2,0], #v[3,5,1,4,0,2,6], #v[6,5,0,4,1,2,3], #v[0,6,5,4,3,1,2], #v[2,6,3,4,5,1,0], #v[3,6,2,4,0,1,5], #v[5,6,0,4,2,1,3]]
private theorem v8Part23 : v8CodeBlock v8Slice23 = v8Out23 := by decide +kernel

private def v8Slice24 : List (Fin 512) := [384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399]
private def v8Out24 : List TailCode := [#v[1,0,2,5,3,6,4], #v[2,0,1,5,4,6,3], #v[3,0,4,5,1,6,2], #v[4,0,3,5,2,6,1]]
private theorem v8Part24 : v8CodeBlock v8Slice24 = v8Out24 := by decide +kernel

private def v8Slice25 : List (Fin 512) := [400, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 414, 415]
private def v8Out25 : List TailCode := [#v[0,1,2,5,6,3,4], #v[2,1,0,5,4,3,6], #v[4,1,6,5,2,3,0], #v[6,1,4,5,0,3,2], #v[0,2,1,5,6,4,3], #v[1,2,0,5,3,4,6], #v[3,2,6,5,1,4,0], #v[6,2,3,5,0,4,1]]
private theorem v8Part25 : v8CodeBlock v8Slice25 = v8Out25 := by decide +kernel

private def v8Slice26 : List (Fin 512) := [416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 428, 429, 430, 431]
private def v8Out26 : List TailCode := [#v[0,3,4,5,6,1,2], #v[2,3,6,5,4,1,0], #v[4,3,0,5,2,1,6], #v[6,3,2,5,0,1,4], #v[0,4,3,5,6,2,1], #v[1,4,6,5,3,2,0], #v[3,4,0,5,1,2,6], #v[6,4,1,5,0,2,3]]
private theorem v8Part26 : v8CodeBlock v8Slice26 = v8Out26 := by decide +kernel

private def v8Slice27 : List (Fin 512) := [432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 443, 444, 445, 446, 447]
private def v8Out27 : List TailCode := [#v[1,6,4,5,3,0,2], #v[2,6,3,5,4,0,1], #v[3,6,2,5,1,0,4], #v[4,6,1,5,2,0,3]]
private theorem v8Part27 : v8CodeBlock v8Slice27 = v8Out27 := by decide +kernel

private def v8Slice28 : List (Fin 512) := [448, 449, 450, 451, 452, 453, 454, 455, 456, 457, 458, 459, 460, 461, 462, 463]
private def v8Out28 : List TailCode := [#v[1,0,2,6,4,5,3], #v[2,0,1,6,3,5,4], #v[3,0,4,6,2,5,1], #v[4,0,3,6,1,5,2]]
private theorem v8Part28 : v8CodeBlock v8Slice28 = v8Out28 := by decide +kernel

private def v8Slice29 : List (Fin 512) := [464, 465, 466, 467, 468, 469, 470, 471, 472, 473, 474, 475, 476, 477, 478, 479]
private def v8Out29 : List TailCode := [#v[0,1,2,6,5,4,3], #v[2,1,0,6,3,4,5], #v[3,1,5,6,2,4,0], #v[5,1,3,6,0,4,2], #v[0,2,1,6,5,3,4], #v[1,2,0,6,4,3,5], #v[4,2,5,6,1,3,0], #v[5,2,4,6,0,3,1]]
private theorem v8Part29 : v8CodeBlock v8Slice29 = v8Out29 := by decide +kernel

private def v8Slice30 : List (Fin 512) := [480, 481, 482, 483, 484, 485, 486, 487, 488, 489, 490, 491, 492, 493, 494, 495]
private def v8Out30 : List TailCode := [#v[0,3,4,6,5,2,1], #v[1,3,5,6,4,2,0], #v[4,3,0,6,1,2,5], #v[5,3,1,6,0,2,4], #v[0,4,3,6,5,1,2], #v[2,4,5,6,3,1,0], #v[3,4,0,6,2,1,5], #v[5,4,2,6,0,1,3]]
private theorem v8Part30 : v8CodeBlock v8Slice30 = v8Out30 := by decide +kernel

private def v8Slice31 : List (Fin 512) := [496, 497, 498, 499, 500, 501, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511]
private def v8Out31 : List TailCode := [#v[1,5,3,6,4,0,2], #v[2,5,4,6,3,0,1], #v[3,5,1,6,2,0,4], #v[4,5,2,6,1,0,3]]
private theorem v8Part31 : v8CodeBlock v8Slice31 = v8Out31 := by decide +kernel

private theorem V8CodeEq :
    autTailCodes v8Labels (vectorEightAut (flagEnumeration 3 [])).values = V8Codes := by
  rw [← v8CodeBlock_all]
  rw [show List.finRange 512 = v8Slice0 ++ v8Slice1 ++ v8Slice2 ++ v8Slice3 ++ v8Slice4 ++ v8Slice5 ++ v8Slice6 ++ v8Slice7 ++ v8Slice8 ++ v8Slice9 ++ v8Slice10 ++ v8Slice11 ++ v8Slice12 ++ v8Slice13 ++ v8Slice14 ++ v8Slice15 ++ v8Slice16 ++ v8Slice17 ++ v8Slice18 ++ v8Slice19 ++ v8Slice20 ++ v8Slice21 ++ v8Slice22 ++ v8Slice23 ++ v8Slice24 ++ v8Slice25 ++ v8Slice26 ++ v8Slice27 ++ v8Slice28 ++ v8Slice29 ++ v8Slice30 ++ v8Slice31 by decide +kernel]
  simp only [v8CodeBlock_append, v8Part0, v8Part1, v8Part2, v8Part3, v8Part4, v8Part5, v8Part6, v8Part7, v8Part8, v8Part9, v8Part10, v8Part11, v8Part12, v8Part13, v8Part14, v8Part15, v8Part16, v8Part17, v8Part18, v8Part19, v8Part20, v8Part21, v8Part22, v8Part23, v8Part24, v8Part25, v8Part26, v8Part27, v8Part28, v8Part29, v8Part30, v8Part31]
  decide +kernel

attribute [local irreducible] ternaryCount autTailCodes in
theorem V8_value : ternaryCount (Q := v8) v8Labels (vectorEightAut (flagEnumeration 3 [])) = 325651771044586244 :=
  (ternaryCount_of_cert (Q := v8) v8Labels (vectorEightAut (flagEnumeration 3 [])) V8Codes V8Weights V8CodeEq V8Cert).trans
    (by decide +kernel)

end NilpotentLoops.RoundFour.ThreeNumeric
