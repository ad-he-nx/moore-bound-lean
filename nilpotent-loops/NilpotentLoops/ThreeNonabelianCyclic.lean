module

public import NilpotentLoops.SumCertificates
public import NilpotentLoops.ThreeCensusReduction
public import NilpotentLoops.EightScanCyclic

/-! Permutations and weights for the central-three contribution.
The tables are checked in Lean, including the cyclic travel of their points. -/

@[expose] public section

namespace NilpotentLoops.RoundFour.ThreeNumeric

open Loop FixedSystem CatalogData

set_option maxRecDepth 30000
set_option maxHeartbeats 1000000

def cyclicCodes : List TailCode := [
  #v[0,1,2,3,4,5,6], #v[0,1,2,3,4,6,5], #v[0,1,2,4,3,5,6], #v[0,1,2,4,3,6,5], #v[0,2,1,3,4,5,6], #v[0,2,1,3,4,6,5],
  #v[0,2,1,4,3,5,6], #v[0,2,1,4,3,6,5], #v[0,5,6,3,4,1,2], #v[0,5,6,3,4,2,1], #v[0,5,6,4,3,1,2], #v[0,5,6,4,3,2,1],
  #v[0,6,5,3,4,1,2], #v[0,6,5,3,4,2,1], #v[0,6,5,4,3,1,2], #v[0,6,5,4,3,2,1]
]

def cyclicWeights : List Nat := [
  109418989131512359210, 617673396461094, 617673396461094, 282816956970, 617673396461094, 282816956970,
  282816956970, 20920706406, 282816956970, 14368590, 20920706406, 1062882,
  14368590, 282816956970, 1062882, 20920706406
]

private theorem cyclicWeight0 : checkedWeight #v[0,1,2,3,4,5,6] 109418989131512359210 := by decide +kernel
private theorem cyclicWeight1 : checkedWeight #v[0,1,2,3,4,6,5] 617673396461094 := by decide +kernel
private theorem cyclicWeight2 : checkedWeight #v[0,1,2,4,3,5,6] 617673396461094 := by decide +kernel
private theorem cyclicWeight3 : checkedWeight #v[0,1,2,4,3,6,5] 282816956970 := by decide +kernel
private theorem cyclicWeight4 : checkedWeight #v[0,2,1,3,4,5,6] 617673396461094 := by decide +kernel
private theorem cyclicWeight5 : checkedWeight #v[0,2,1,3,4,6,5] 282816956970 := by decide +kernel
private theorem cyclicWeight6 : checkedWeight #v[0,2,1,4,3,5,6] 282816956970 := by decide +kernel
private theorem cyclicWeight7 : checkedWeight #v[0,2,1,4,3,6,5] 20920706406 := by decide +kernel
private theorem cyclicWeight8 : checkedWeight #v[0,5,6,3,4,1,2] 282816956970 := by decide +kernel
private theorem cyclicWeight9 : checkedWeight #v[0,5,6,3,4,2,1] 14368590 := by decide +kernel
private theorem cyclicWeight10 : checkedWeight #v[0,5,6,4,3,1,2] 20920706406 := by decide +kernel
private theorem cyclicWeight11 : checkedWeight #v[0,5,6,4,3,2,1] 1062882 := by decide +kernel
private theorem cyclicWeight12 : checkedWeight #v[0,6,5,3,4,1,2] 14368590 := by decide +kernel
private theorem cyclicWeight13 : checkedWeight #v[0,6,5,3,4,2,1] 282816956970 := by decide +kernel
private theorem cyclicWeight14 : checkedWeight #v[0,6,5,4,3,1,2] 1062882 := by decide +kernel
private theorem cyclicWeight15 : checkedWeight #v[0,6,5,4,3,2,1] 20920706406 := by decide +kernel

theorem cyclicCert : WeightCert cyclicCodes cyclicWeights :=
  .cons cyclicWeight0 ( .cons cyclicWeight1 ( .cons cyclicWeight2 ( .cons cyclicWeight3 ( .cons cyclicWeight4 (
  .cons cyclicWeight5 ( .cons cyclicWeight6 ( .cons cyclicWeight7 ( .cons cyclicWeight8 ( .cons cyclicWeight9 (
  .cons cyclicWeight10 ( .cons cyclicWeight11 ( .cons cyclicWeight12 ( .cons cyclicWeight13 ( .cons cyclicWeight14 (
  .cons cyclicWeight15 (
  .nil))))))))))))))))

private def q : PointLabels (cyc 4).one 3 := (PointLabels.zmod 3)
private def gs := Relabel.enum (Q := (cyc 4)) q (PointLabels.zmod 1)
private def knownWeights : RelabelWeights (cyc 4) := gs.zip cyclicWeights

private theorem coded : (gs.map fun g => Vector.ofFn (relabelTail q g)) = cyclicCodes := by
  decide +kernel

private theorem ws_eq : lowerWeights q = knownWeights := by
  have h := cyclicCert.values
  rw [← coded] at h
  simp only [List.map_map, Function.comp_def, checkedWeight_code] at h
  unfold knownWeights lowerWeights
  rw [← h]
  change (gs.map fun r => (r,tailWeight (relabelTail q r))) = _
  have hz := List.zip_map' (l := gs) (f := id) (g := fun r => tailWeight (relabelTail q r))
  simpa only [List.map_id,id] using hz.symm

private theorem chartCheck : ∀ g ∈ gs, checkCharts (relabelTail q g) := by
  intro g hg
  have hm : Vector.ofFn (relabelTail q g) ∈ cyclicCodes := coded ▸ List.mem_map_of_mem hg
  exact Eq.mp (congrArg checkCharts (checkedWeight_code _)) (cyclicCert.charts _ hm)

private def terms0 : List (Fin 512) := [124, 121, 119, 114]
private theorem termsCheck0 : exactTerms q knownWeights (terms0.map codeC4.symm) = [13677373747495403765, 13677373676791430243, 13677373682021341124, 13677373676794756670] :=
  by decide +kernel

private def terms1 : List (Fin 512) := [108, 105, 103, 98]
private theorem termsCheck1 : exactTerms q knownWeights (terms1.map codeC4.symm) = [13677373747495403765, 13677373676791430243, 13677373682021341124, 13677373676794756670] :=
  by decide +kernel

private def terms2 : List (Fin 512) := [95, 92, 90, 89]
private theorem termsCheck2 : exactTerms q knownWeights (terms2.map codeC4.symm) = [0, 27354747353582329045, 13677373676794756670, 27354747353582329045] :=
  by decide +kernel

private def terms3 : List (Fin 512) := [87, 84, 82, 81]
private theorem termsCheck3 : exactTerms q knownWeights (terms3.map codeC4.symm) = [27354747353582329045, 13677373747495403765, 27354747353582329045, 13677373676791430243] :=
  by decide +kernel

private def terms4 : List (Fin 512) := [79, 76, 74, 73]
private theorem termsCheck4 : exactTerms q knownWeights (terms4.map codeC4.symm) = [13677373682021341124, 27354747353582329045, 13677373676794756670, 27354747353582329045] :=
  by decide +kernel

private def terms5 : List (Fin 512) := [71, 68, 66, 65]
private theorem termsCheck5 : exactTerms q knownWeights (terms5.map codeC4.symm) = [27354747353582329045, 13677373747495403765, 27354747353582329045, 13677373676791430243] :=
  by decide +kernel

private def terms6 : List (Fin 512) := [63, 61, 60, 58]
private theorem termsCheck6 : exactTerms q knownWeights (terms6.map codeC4.symm) = [27354747353582329045, 13677373676791430243, 27354747353582329045, 27354747353582329045] :=
  by decide +kernel

private def terms7 : List (Fin 512) := [57, 56, 55, 54]
private theorem termsCheck7 : exactTerms q knownWeights (terms7.map codeC4.symm) = [27354747353582329045, 13677373747495403765, 27354747353582329045, 13677373676794756670] :=
  by decide +kernel

private def terms8 : List (Fin 512) := [52, 51, 50, 49]
private theorem termsCheck8 : exactTerms q knownWeights (terms8.map codeC4.symm) = [27354747353582329045, 13677373682021341124, 27354747353582329045, 27354747353582329045] :=
  by decide +kernel

private def terms9 : List (Fin 512) := [47, 45, 44, 42]
private theorem termsCheck9 : exactTerms q knownWeights (terms9.map codeC4.symm) = [27354747353582329045, 13677373676791430243, 27354747353582329045, 27354747353582329045] :=
  by decide +kernel

private def terms10 : List (Fin 512) := [41, 40, 39, 38]
private theorem termsCheck10 : exactTerms q knownWeights (terms10.map codeC4.symm) = [27354747353582329045, 13677373747495403765, 27354747353582329045, 13677373676794756670] :=
  by decide +kernel

private def terms11 : List (Fin 512) := [36, 35, 34, 33]
private theorem termsCheck11 : exactTerms q knownWeights (terms11.map codeC4.symm) = [27354747353582329045, 13677373682021341124, 27354747353582329045, 27354747353582329045] :=
  by decide +kernel

private def terms12 : List (Fin 512) := [31, 30, 29, 28]
private theorem termsCheck12 : exactTerms q knownWeights (terms12.map codeC4.symm) = [27354747353582329045, 13677373676794756670, 27354747353582329045, 27354747353582329045] :=
  by decide +kernel

private def terms13 : List (Fin 512) := [27, 26, 25, 24]
private theorem termsCheck13 : exactTerms q knownWeights (terms13.map codeC4.symm) = [13677373682021341124, 27354747353582329045, 27354747353582329045, 27354747353582329045] :=
  by decide +kernel

private def terms14 : List (Fin 512) := [23, 22, 21, 20]
private theorem termsCheck14 : exactTerms q knownWeights (terms14.map codeC4.symm) = [27354747353582329045, 27354747353582329045, 13677373676791430243, 27354747353582329045] :=
  by decide +kernel

private def terms15 : List (Fin 512) := [19, 18, 17, 16]
private theorem termsCheck15 : exactTerms q knownWeights (terms15.map codeC4.symm) = [27354747353582329045, 27354747353582329045, 27354747353582329045, 13677373747495403765] :=
  by decide +kernel

private def terms16 : List (Fin 512) := [15, 14, 13, 12]
private theorem termsCheck16 : exactTerms q knownWeights (terms16.map codeC4.symm) = [27354747353582329045, 13677373676794756670, 27354747353582329045, 27354747353582329045] :=
  by decide +kernel

private def terms17 : List (Fin 512) := [11, 10, 9, 8]
private theorem termsCheck17 : exactTerms q knownWeights (terms17.map codeC4.symm) = [13677373682021341124, 27354747353582329045, 27354747353582329045, 27354747353582329045] :=
  by decide +kernel

private def terms18 : List (Fin 512) := [7, 6, 5, 4]
private theorem termsCheck18 : exactTerms q knownWeights (terms18.map codeC4.symm) = [27354747353582329045, 27354747353582329045, 13677373676791430243, 27354747353582329045] :=
  by decide +kernel

private def terms19 : List (Fin 512) := [3, 2, 1, 0]
private theorem termsCheck19 : exactTerms q knownWeights (terms19.map codeC4.symm) = [27354747353582329045, 27354747353582329045, 27354747353582329045, 0] :=
  by decide +kernel

private def score (i : Fin 512) : Nat :=
  let h := codeC4.symm i
  if h.fullCenterIsKernel then weightCochain q knownWeights h else 0

private theorem readScores (xs : List (Fin 512)) :
    exactTerms q knownWeights (xs.map codeC4.symm) = xs.map score := by
  rw [exactTerms,List.map_map]
  rfl

private def blocks : List (List (Fin 512)) := [terms0, terms1, terms2, terms3, terms4, terms5, terms6, terms7, terms8, terms9, terms10, terms11, terms12, terms13, terms14, terms15, terms16, terms17, terms18, terms19]
private theorem scoreSum0 : (terms0.map score).sum = 54709494783102931802 := by
  rw [← readScores, termsCheck0]
  all_goals decide +kernel
private theorem scoreSum1 : (terms1.map score).sum = 54709494783102931802 := by
  rw [← readScores, termsCheck1]
  all_goals decide +kernel
private theorem scoreSum2 : (terms2.map score).sum = 68386868383959414760 := by
  rw [← readScores, termsCheck2]
  all_goals decide +kernel
private theorem scoreSum3 : (terms3.map score).sum = 82064242131451492098 := by
  rw [← readScores, termsCheck3]
  all_goals decide +kernel
private theorem scoreSum4 : (terms4.map score).sum = 82064242065980755884 := by
  rw [← readScores, termsCheck4]
  all_goals decide +kernel
private theorem scoreSum5 : (terms5.map score).sum = 82064242131451492098 := by
  rw [← readScores, termsCheck5]
  all_goals decide +kernel
private theorem scoreSum6 : (terms6.map score).sum = 95741615737538417378 := by
  rw [← readScores, termsCheck6]
  all_goals decide +kernel
private theorem scoreSum7 : (terms7.map score).sum = 82064242131454818525 := by
  rw [← readScores, termsCheck7]
  all_goals decide +kernel
private theorem scoreSum8 : (terms8.map score).sum = 95741615742768328259 := by
  rw [← readScores, termsCheck8]
  all_goals decide +kernel
private theorem scoreSum9 : (terms9.map score).sum = 95741615737538417378 := by
  rw [← readScores, termsCheck9]
  all_goals decide +kernel
private theorem scoreSum10 : (terms10.map score).sum = 82064242131454818525 := by
  rw [← readScores, termsCheck10]
  all_goals decide +kernel
private theorem scoreSum11 : (terms11.map score).sum = 95741615742768328259 := by
  rw [← readScores, termsCheck11]
  all_goals decide +kernel
private theorem scoreSum12 : (terms12.map score).sum = 95741615737541743805 := by
  rw [← readScores, termsCheck12]
  all_goals decide +kernel
private theorem scoreSum13 : (terms13.map score).sum = 95741615742768328259 := by
  rw [← readScores, termsCheck13]
  all_goals decide +kernel
private theorem scoreSum14 : (terms14.map score).sum = 95741615737538417378 := by
  rw [← readScores, termsCheck14]
  all_goals decide +kernel
private theorem scoreSum15 : (terms15.map score).sum = 95741615808242390900 := by
  rw [← readScores, termsCheck15]
  all_goals decide +kernel
private theorem scoreSum16 : (terms16.map score).sum = 95741615737541743805 := by
  rw [← readScores, termsCheck16]
  all_goals decide +kernel
private theorem scoreSum17 : (terms17.map score).sum = 95741615742768328259 := by
  rw [← readScores, termsCheck17]
  all_goals decide +kernel
private theorem scoreSum18 : (terms18.map score).sum = 95741615737538417378 := by
  rw [← readScores, termsCheck18]
  all_goals decide +kernel
private theorem scoreSum19 : (terms19.map score).sum = 82064242060746987135 := by
  rw [← readScores, termsCheck19]
  all_goals decide +kernel

private theorem verified : SumCertificate score blocks 1723349083807258503687 :=
  .cons scoreSum0 ( .cons scoreSum1 ( .cons scoreSum2 ( .cons scoreSum3 (
  .cons scoreSum4 ( .cons scoreSum5 ( .cons scoreSum6 ( .cons scoreSum7 (
  .cons scoreSum8 ( .cons scoreSum9 ( .cons scoreSum10 ( .cons scoreSum11 (
  .cons scoreSum12 ( .cons scoreSum13 ( .cons scoreSum14 ( .cons scoreSum15 (
  .cons scoreSum16 ( .cons scoreSum17 ( .cons scoreSum18 ( .cons scoreSum19 (
  .nil))))))))))))))))))))

private theorem catalogueBlocks : order8C4 = blocks.flatten.map codeC4.symm := by
  refine CatalogueCertificate.order8C4_codes.trans ?_
  exact congrArg (fun xs : List (Fin 512) => xs.map codeC4.symm)
    (by decide +kernel : ([124, 121, 119, 114, 108, 105, 103, 98, 95, 92, 90, 89, 87, 84, 82, 81, 79, 76, 74, 73, 71, 68, 66, 65, 63, 61, 60, 58, 57, 56, 55, 54, 52, 51, 50, 49, 47, 45, 44, 42, 41, 40, 39, 38, 36, 35, 34, 33, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0] : List (Fin 512)) = blocks.flatten)

attribute [local irreducible] exactTerms weightCochain lowerWeights in
theorem cyclic_value : (order8C4Exact.attach.map (fun h => eightTerm (.inl (.inl h)))).sum = 1723349083807258503687 := by
  rw [eightC4_subtotal chartCheck]
  change (exactTerms q (lowerWeights q) order8C4).sum = _
  rw [ws_eq, catalogueBlocks, readScores]
  exact verified.sound

end NilpotentLoops.RoundFour.ThreeNumeric
