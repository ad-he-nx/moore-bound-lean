module

public import NilpotentLoops.SumCertificates
public import NilpotentLoops.ThreeCensusReduction
public import NilpotentLoops.EightScanKlein

/-! Permutations and weights for the central-three contribution.
The tables are checked in Lean, including the cyclic travel of their points. -/

@[expose] public section

namespace NilpotentLoops.RoundFour.ThreeNumeric

open Loop FixedSystem CatalogData

set_option maxRecDepth 30000
set_option maxHeartbeats 1000000

def kleinCodes : List TailCode := [
  #v[0,1,2,3,4,5,6], #v[0,1,2,3,4,6,5], #v[0,1,2,4,3,5,6], #v[0,1,2,4,3,6,5], #v[0,2,1,3,4,5,6], #v[0,2,1,3,4,6,5],
  #v[0,2,1,4,3,5,6], #v[0,2,1,4,3,6,5], #v[0,1,2,5,6,3,4], #v[0,1,2,5,6,4,3], #v[0,1,2,6,5,3,4], #v[0,1,2,6,5,4,3],
  #v[0,2,1,5,6,3,4], #v[0,2,1,5,6,4,3], #v[0,2,1,6,5,3,4], #v[0,2,1,6,5,4,3], #v[0,3,4,1,2,5,6], #v[0,3,4,1,2,6,5],
  #v[0,3,4,2,1,5,6], #v[0,3,4,2,1,6,5], #v[0,4,3,1,2,5,6], #v[0,4,3,1,2,6,5], #v[0,4,3,2,1,5,6], #v[0,4,3,2,1,6,5],
  #v[0,3,4,5,6,1,2], #v[0,3,4,5,6,2,1], #v[0,3,4,6,5,1,2], #v[0,3,4,6,5,2,1], #v[0,4,3,5,6,1,2], #v[0,4,3,5,6,2,1],
  #v[0,4,3,6,5,1,2], #v[0,4,3,6,5,2,1], #v[0,5,6,3,4,1,2], #v[0,5,6,3,4,2,1], #v[0,5,6,4,3,1,2], #v[0,5,6,4,3,2,1],
  #v[0,6,5,3,4,1,2], #v[0,6,5,3,4,2,1], #v[0,6,5,4,3,1,2], #v[0,6,5,4,3,2,1], #v[0,5,6,1,2,3,4], #v[0,5,6,1,2,4,3],
  #v[0,5,6,2,1,3,4], #v[0,5,6,2,1,4,3], #v[0,6,5,1,2,3,4], #v[0,6,5,1,2,4,3], #v[0,6,5,2,1,3,4], #v[0,6,5,2,1,4,3]
]

def kleinWeights : List Nat := [
  109418989131512359210, 617673396461094, 617673396461094, 282816956970, 617673396461094, 282816956970,
  282816956970, 20920706406, 282816956970, 14368590, 14368590, 282816956970,
  20920706406, 1062882, 1062882, 20920706406, 282816956970, 20920706406,
  14368590, 1062882, 14368590, 1062882, 282816956970, 20920706406,
  4782970, 4374, 4374, 4782970, 4374, 4782970,
  4782970, 4374, 282816956970, 14368590, 20920706406, 1062882,
  14368590, 282816956970, 1062882, 20920706406, 4782970, 4374,
  4374, 4782970, 4374, 4782970, 4782970, 4374
]

private theorem kleinWeight0 : checkedWeight #v[0,1,2,3,4,5,6] 109418989131512359210 := by decide +kernel
private theorem kleinWeight1 : checkedWeight #v[0,1,2,3,4,6,5] 617673396461094 := by decide +kernel
private theorem kleinWeight2 : checkedWeight #v[0,1,2,4,3,5,6] 617673396461094 := by decide +kernel
private theorem kleinWeight3 : checkedWeight #v[0,1,2,4,3,6,5] 282816956970 := by decide +kernel
private theorem kleinWeight4 : checkedWeight #v[0,2,1,3,4,5,6] 617673396461094 := by decide +kernel
private theorem kleinWeight5 : checkedWeight #v[0,2,1,3,4,6,5] 282816956970 := by decide +kernel
private theorem kleinWeight6 : checkedWeight #v[0,2,1,4,3,5,6] 282816956970 := by decide +kernel
private theorem kleinWeight7 : checkedWeight #v[0,2,1,4,3,6,5] 20920706406 := by decide +kernel
private theorem kleinWeight8 : checkedWeight #v[0,1,2,5,6,3,4] 282816956970 := by decide +kernel
private theorem kleinWeight9 : checkedWeight #v[0,1,2,5,6,4,3] 14368590 := by decide +kernel
private theorem kleinWeight10 : checkedWeight #v[0,1,2,6,5,3,4] 14368590 := by decide +kernel
private theorem kleinWeight11 : checkedWeight #v[0,1,2,6,5,4,3] 282816956970 := by decide +kernel
private theorem kleinWeight12 : checkedWeight #v[0,2,1,5,6,3,4] 20920706406 := by decide +kernel
private theorem kleinWeight13 : checkedWeight #v[0,2,1,5,6,4,3] 1062882 := by decide +kernel
private theorem kleinWeight14 : checkedWeight #v[0,2,1,6,5,3,4] 1062882 := by decide +kernel
private theorem kleinWeight15 : checkedWeight #v[0,2,1,6,5,4,3] 20920706406 := by decide +kernel
private theorem kleinWeight16 : checkedWeight #v[0,3,4,1,2,5,6] 282816956970 := by decide +kernel
private theorem kleinWeight17 : checkedWeight #v[0,3,4,1,2,6,5] 20920706406 := by decide +kernel
private theorem kleinWeight18 : checkedWeight #v[0,3,4,2,1,5,6] 14368590 := by decide +kernel
private theorem kleinWeight19 : checkedWeight #v[0,3,4,2,1,6,5] 1062882 := by decide +kernel
private theorem kleinWeight20 : checkedWeight #v[0,4,3,1,2,5,6] 14368590 := by decide +kernel
private theorem kleinWeight21 : checkedWeight #v[0,4,3,1,2,6,5] 1062882 := by decide +kernel
private theorem kleinWeight22 : checkedWeight #v[0,4,3,2,1,5,6] 282816956970 := by decide +kernel
private theorem kleinWeight23 : checkedWeight #v[0,4,3,2,1,6,5] 20920706406 := by decide +kernel
private theorem kleinWeight24 : checkedWeight #v[0,3,4,5,6,1,2] 4782970 := by decide +kernel
private theorem kleinWeight25 : checkedWeight #v[0,3,4,5,6,2,1] 4374 := by decide +kernel
private theorem kleinWeight26 : checkedWeight #v[0,3,4,6,5,1,2] 4374 := by decide +kernel
private theorem kleinWeight27 : checkedWeight #v[0,3,4,6,5,2,1] 4782970 := by decide +kernel
private theorem kleinWeight28 : checkedWeight #v[0,4,3,5,6,1,2] 4374 := by decide +kernel
private theorem kleinWeight29 : checkedWeight #v[0,4,3,5,6,2,1] 4782970 := by decide +kernel
private theorem kleinWeight30 : checkedWeight #v[0,4,3,6,5,1,2] 4782970 := by decide +kernel
private theorem kleinWeight31 : checkedWeight #v[0,4,3,6,5,2,1] 4374 := by decide +kernel
private theorem kleinWeight32 : checkedWeight #v[0,5,6,3,4,1,2] 282816956970 := by decide +kernel
private theorem kleinWeight33 : checkedWeight #v[0,5,6,3,4,2,1] 14368590 := by decide +kernel
private theorem kleinWeight34 : checkedWeight #v[0,5,6,4,3,1,2] 20920706406 := by decide +kernel
private theorem kleinWeight35 : checkedWeight #v[0,5,6,4,3,2,1] 1062882 := by decide +kernel
private theorem kleinWeight36 : checkedWeight #v[0,6,5,3,4,1,2] 14368590 := by decide +kernel
private theorem kleinWeight37 : checkedWeight #v[0,6,5,3,4,2,1] 282816956970 := by decide +kernel
private theorem kleinWeight38 : checkedWeight #v[0,6,5,4,3,1,2] 1062882 := by decide +kernel
private theorem kleinWeight39 : checkedWeight #v[0,6,5,4,3,2,1] 20920706406 := by decide +kernel
private theorem kleinWeight40 : checkedWeight #v[0,5,6,1,2,3,4] 4782970 := by decide +kernel
private theorem kleinWeight41 : checkedWeight #v[0,5,6,1,2,4,3] 4374 := by decide +kernel
private theorem kleinWeight42 : checkedWeight #v[0,5,6,2,1,3,4] 4374 := by decide +kernel
private theorem kleinWeight43 : checkedWeight #v[0,5,6,2,1,4,3] 4782970 := by decide +kernel
private theorem kleinWeight44 : checkedWeight #v[0,6,5,1,2,3,4] 4374 := by decide +kernel
private theorem kleinWeight45 : checkedWeight #v[0,6,5,1,2,4,3] 4782970 := by decide +kernel
private theorem kleinWeight46 : checkedWeight #v[0,6,5,2,1,3,4] 4782970 := by decide +kernel
private theorem kleinWeight47 : checkedWeight #v[0,6,5,2,1,4,3] 4374 := by decide +kernel

theorem kleinCert : WeightCert kleinCodes kleinWeights :=
  .cons kleinWeight0 ( .cons kleinWeight1 ( .cons kleinWeight2 ( .cons kleinWeight3 ( .cons kleinWeight4 (
  .cons kleinWeight5 ( .cons kleinWeight6 ( .cons kleinWeight7 ( .cons kleinWeight8 ( .cons kleinWeight9 (
  .cons kleinWeight10 ( .cons kleinWeight11 ( .cons kleinWeight12 ( .cons kleinWeight13 ( .cons kleinWeight14 (
  .cons kleinWeight15 ( .cons kleinWeight16 ( .cons kleinWeight17 ( .cons kleinWeight18 ( .cons kleinWeight19 (
  .cons kleinWeight20 ( .cons kleinWeight21 ( .cons kleinWeight22 ( .cons kleinWeight23 ( .cons kleinWeight24 (
  .cons kleinWeight25 ( .cons kleinWeight26 ( .cons kleinWeight27 ( .cons kleinWeight28 ( .cons kleinWeight29 (
  .cons kleinWeight30 ( .cons kleinWeight31 ( .cons kleinWeight32 ( .cons kleinWeight33 ( .cons kleinWeight34 (
  .cons kleinWeight35 ( .cons kleinWeight36 ( .cons kleinWeight37 ( .cons kleinWeight38 ( .cons kleinWeight39 (
  .cons kleinWeight40 ( .cons kleinWeight41 ( .cons kleinWeight42 ( .cons kleinWeight43 ( .cons kleinWeight44 (
  .cons kleinWeight45 ( .cons kleinWeight46 ( .cons kleinWeight47 (
  .nil))))))))))))))))))))))))))))))))))))))))))))))))

private def q : PointLabels klein.one 3 := PointLabels.v4
private def gs := Relabel.enum (Q := klein) q (PointLabels.zmod 1)
private def knownWeights : RelabelWeights klein := gs.zip kleinWeights

private theorem coded : (gs.map fun g => Vector.ofFn (relabelTail q g)) = kleinCodes := by
  decide +kernel

private theorem ws_eq : lowerWeights q = knownWeights := by
  have h := kleinCert.values
  rw [← coded] at h
  simp only [List.map_map, Function.comp_def, checkedWeight_code] at h
  unfold knownWeights lowerWeights
  rw [← h]
  change (gs.map fun r => (r,tailWeight (relabelTail q r))) = _
  have hz := List.zip_map' (l := gs) (f := id) (g := fun r => tailWeight (relabelTail q r))
  simpa only [List.map_id,id] using hz.symm

private theorem chartCheck : ∀ g ∈ gs, checkCharts (relabelTail q g) := by
  intro g hg
  have hm : Vector.ofFn (relabelTail q g) ∈ kleinCodes := coded ▸ List.mem_map_of_mem hg
  exact Eq.mp (congrArg checkCharts (checkedWeight_code _)) (kleinCert.charts _ hm)

private def terms0 : List (Fin 512) := [371, 347, 311, 309]
private theorem termsCheck0 : exactTerms q knownWeights (terms0.map codeV4.symm) = [2279562293866915497, 6838686876364586257, 6838686876364586257, 6838686909099954364] :=
  by decide +kernel

private def terms1 : List (Fin 512) := [287, 285, 283, 279]
private theorem termsCheck1 : exactTerms q knownWeights (terms1.map codeV4.symm) = [6838686876364586257, 13677373747495403765, 6838686909099954364, 6838686909099954364] :=
  by decide +kernel

private def terms2 : List (Fin 512) := [275, 273, 121, 115]
private theorem termsCheck2 : exactTerms q knownWeights (terms2.map codeV4.symm) = [13677373747495403765, 2279562326602283604, 6838686876364586257, 6838686876364586257] :=
  by decide +kernel

private def terms3 : List (Fin 512) := [113, 99, 98, 93]
private theorem termsCheck3 : exactTerms q knownWeights (terms3.map codeV4.symm) = [13677373747495403765, 6838686876364586257, 2279562293866915497, 6838686876364586257] :=
  by decide +kernel

private def terms4 : List (Fin 512) := [91, 90, 89, 87]
private theorem termsCheck4 : exactTerms q knownWeights (terms4.map codeV4.symm) = [13677373747495403765, 6838686876364586257, 13677373747495403765, 6838686876364586257] :=
  by decide +kernel

private def terms5 : List (Fin 512) := [85, 83, 82, 81]
private theorem termsCheck5 : exactTerms q knownWeights (terms5.map codeV4.symm) = [13677373747495403765, 13677373747495403765, 13677373747495403765, 13677373747495403765] :=
  by decide +kernel

private def terms6 : List (Fin 512) := [79, 75, 74, 73]
private theorem termsCheck6 : exactTerms q knownWeights (terms6.map codeV4.symm) = [6838686909099954364, 13677373747495403765, 6838686876364586257, 6838686909099954364] :=
  by decide +kernel

private def terms7 : List (Fin 512) := [63, 55, 53, 45]
private theorem termsCheck7 : exactTerms q knownWeights (terms7.map codeV4.symm) = [6838686909099954364, 13677373747495403765, 6838686909099954364, 6838686876364586257] :=
  by decide +kernel

private def terms8 : List (Fin 512) := [39, 38, 37, 36]
private theorem termsCheck8 : exactTerms q knownWeights (terms8.map codeV4.symm) = [13677373747495403765, 6838686876364586257, 13677373747495403765, 6838686909099954364] :=
  by decide +kernel

private def terms9 : List (Fin 512) := [31, 30, 29, 28]
private theorem termsCheck9 : exactTerms q knownWeights (terms9.map codeV4.symm) = [13677373747495403765, 6838686876364586257, 13677373747495403765, 13677373747495403765] :=
  by decide +kernel

private def terms10 : List (Fin 512) := [27, 23, 22, 21]
private theorem termsCheck10 : exactTerms q knownWeights (terms10.map codeV4.symm) = [0, 13677373747495403765, 13677373747495403765, 13677373747495403765] :=
  by decide +kernel

private def terms11 : List (Fin 512) := [20, 19, 17, 15]
private theorem termsCheck11 : exactTerms q knownWeights (terms11.map codeV4.symm) = [13677373747495403765, 13677373747495403765, 6838686909099954364, 13677373747495403765] :=
  by decide +kernel

private def terms12 : List (Fin 512) := [14, 13, 12, 11]
private theorem termsCheck12 : exactTerms q knownWeights (terms12.map codeV4.symm) = [6838686876364586257, 13677373747495403765, 13677373747495403765, 13677373747495403765] :=
  by decide +kernel

private def terms13 : List (Fin 512) := [10, 9, 7, 6]
private theorem termsCheck13 : exactTerms q knownWeights (terms13.map codeV4.symm) = [6838686909099954364, 13677373747495403765, 6838686909099954364, 6838686909099954364] :=
  by decide +kernel

private def terms14 : List (Fin 512) := [3, 2, 1, 0]
private theorem termsCheck14 : exactTerms q knownWeights (terms14.map codeV4.symm) = [13677373747495403765, 13677373747495403765, 6838686909099954364, 0] :=
  by decide +kernel

private def score (i : Fin 512) : Nat :=
  let h := codeV4.symm i
  if h.fullCenterIsKernel then weightCochain q knownWeights h else 0

private theorem readScores (xs : List (Fin 512)) :
    exactTerms q knownWeights (xs.map codeV4.symm) = xs.map score := by
  rw [exactTerms,List.map_map]
  rfl

private def blocks : List (List (Fin 512)) := [terms0, terms1, terms2, terms3, terms4, terms5, terms6, terms7, terms8, terms9, terms10, terms11, terms12, terms13, terms14]
private theorem scoreSum0 : (terms0.map score).sum = 22795622955696042375 := by
  rw [← readScores, termsCheck0]
  all_goals decide +kernel
private theorem scoreSum1 : (terms1.map score).sum = 34193434442059898750 := by
  rw [← readScores, termsCheck1]
  all_goals decide +kernel
private theorem scoreSum2 : (terms2.map score).sum = 29634309826826859883 := by
  rw [← readScores, termsCheck2]
  all_goals decide +kernel
private theorem scoreSum3 : (terms3.map score).sum = 29634309794091491776 := by
  rw [← readScores, termsCheck3]
  all_goals decide +kernel
private theorem scoreSum4 : (terms4.map score).sum = 41032121247719980044 := by
  rw [← readScores, termsCheck4]
  all_goals decide +kernel
private theorem scoreSum5 : (terms5.map score).sum = 54709494989981615060 := by
  rw [← readScores, termsCheck5]
  all_goals decide +kernel
private theorem scoreSum6 : (terms6.map score).sum = 34193434442059898750 := by
  rw [← readScores, termsCheck6]
  all_goals decide +kernel
private theorem scoreSum7 : (terms7.map score).sum = 34193434442059898750 := by
  rw [← readScores, termsCheck7]
  all_goals decide +kernel
private theorem scoreSum8 : (terms8.map score).sum = 41032121280455348151 := by
  rw [← readScores, termsCheck8]
  all_goals decide +kernel
private theorem scoreSum9 : (terms9.map score).sum = 47870808118850797552 := by
  rw [← readScores, termsCheck9]
  all_goals decide +kernel
private theorem scoreSum10 : (terms10.map score).sum = 41032121242486211295 := by
  rw [← readScores, termsCheck10]
  all_goals decide +kernel
private theorem scoreSum11 : (terms11.map score).sum = 47870808151586165659 := by
  rw [← readScores, termsCheck11]
  all_goals decide +kernel
private theorem scoreSum12 : (terms12.map score).sum = 47870808118850797552 := by
  rw [← readScores, termsCheck12]
  all_goals decide +kernel
private theorem scoreSum13 : (terms13.map score).sum = 34193434474795266857 := by
  rw [← readScores, termsCheck13]
  all_goals decide +kernel
private theorem scoreSum14 : (terms14.map score).sum = 34193434404090761894 := by
  rw [← readScores, termsCheck14]
  all_goals decide +kernel

private theorem verified : SumCertificate score blocks 574449697931611034348 :=
  .cons scoreSum0 ( .cons scoreSum1 ( .cons scoreSum2 ( .cons scoreSum3 (
  .cons scoreSum4 ( .cons scoreSum5 ( .cons scoreSum6 ( .cons scoreSum7 (
  .cons scoreSum8 ( .cons scoreSum9 ( .cons scoreSum10 ( .cons scoreSum11 (
  .cons scoreSum12 ( .cons scoreSum13 ( .cons scoreSum14 (
  .nil)))))))))))))))

private theorem catalogueBlocks : order8V4 = blocks.flatten.map codeV4.symm := by
  refine CatalogueCertificate.order8V4_codes.trans ?_
  exact congrArg (fun xs : List (Fin 512) => xs.map codeV4.symm)
    (by decide +kernel : ([371, 347, 311, 309, 287, 285, 283, 279, 275, 273, 121, 115, 113, 99, 98, 93, 91, 90, 89, 87, 85, 83, 82, 81, 79, 75, 74, 73, 63, 55, 53, 45, 39, 38, 37, 36, 31, 30, 29, 28, 27, 23, 22, 21, 20, 19, 17, 15, 14, 13, 12, 11, 10, 9, 7, 6, 3, 2, 1, 0] : List (Fin 512)) = blocks.flatten)

attribute [local irreducible] exactTerms weightCochain lowerWeights in
theorem klein_value : (order8V4Exact.attach.map (fun h => eightTerm (.inl (.inr h)))).sum = 574449697931611034348 := by
  rw [eightV4_subtotal chartCheck]
  change (exactTerms q (lowerWeights q) order8V4).sum = _
  rw [ws_eq, catalogueBlocks, readScores]
  exact verified.sound

end NilpotentLoops.RoundFour.ThreeNumeric
