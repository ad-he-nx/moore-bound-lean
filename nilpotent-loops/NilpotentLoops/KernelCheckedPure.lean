module

public import NilpotentLoops.PackedFlagCounts
public import NilpotentLoops.ThreeFlagCertificates

/-! Check both pure rows over order six by packed binary elimination.
The four remaining rows come from the smaller action on vector pairs. -/

@[expose] public section

namespace NilpotentLoops.RoundFour

open Loop FixedSystem

set_option maxHeartbeats 1000000
set_option maxRecDepth 30000

private theorem cycSix :
    binaryCountPacked (PointLabels.zmod 5) (AutEnumeration.literal (cyc 6) (PointLabels.zmod 5)) 2 [] =
      366505274027 := by decide +kernel

private theorem k₂Six :
    binaryCountPacked (PointLabels.zmod 5) (AutEnumeration.literal k2 (PointLabels.zmod 5)) 2 [] =
      183252462251 := by decide +kernel

private theorem k₃Six :
    binaryCountPacked (PointLabels.zmod 5) (AutEnumeration.literal k3 (PointLabels.zmod 5)) 2 [] =
      91626842795 := by decide +kernel

theorem six_plain_value : sixBinary 2 [] = 641384579073 := by
  refine (sixBinaryPacked_eq 2 []).symm.trans ?_
  change _ + _ + _ = _
  rw [cycSix, k₂Six, k₃Six]

theorem six_line_value : sixBinary 2 [1] = 1924149542912 :=
  (sixBinaryPacked_eq 2 [1]).symm.trans (by decide +kernel)

theorem pure_values_kernel : pureFlags = [641384579073,1924149542912,4,8,8,13] :=
  congrArg₂ List.cons six_plain_value <|
  congrArg₂ List.cons six_line_value <|
  congrArg₂ List.cons ThreeFlagPairs.plain_value <|
  congrArg₂ List.cons ThreeFlagPairs.line_value <|
  congrArg₂ List.cons ThreeFlagPairs.plane_value <|
  congrArg (fun n => [n]) ThreeFlagPairs.full_value

end NilpotentLoops.RoundFour
