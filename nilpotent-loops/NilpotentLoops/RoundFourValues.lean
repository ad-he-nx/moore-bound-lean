module

public import NilpotentLoops.KernelCheckedExceptional
public import NilpotentLoops.KernelCheckedThree
public import NilpotentLoops.RoundFourEval
public import NilpotentLoops.KernelCheckedMixed
public import NilpotentLoops.KernelCheckedPure

/-! The evaluated one-level rows, and the signed arithmetic that combines them. -/

@[expose] public section

namespace NilpotentLoops.RoundFour

set_option maxRecDepth 12000

def expectedPure : List Nat := [641384579073,1924149542912,4,8,8,13]
def expectedMixed : List Nat := [39804,2,3,1,1,1,1]
def expectedExceptional : List Nat :=
  [787498356877784110662006753881751552,8437482395119206441517627247427584,
    1081728512194829855169768217640960]

theorem pure_values : pureFlags = expectedPure := pure_values_kernel

theorem mixed_values : mixedFlags = expectedMixed := mixed_values_kernel

theorem three_value : centralThree = 2318640494101035419767 := three_value_kernel

theorem exceptional_values : exceptionalRows = expectedExceptional := exceptional_values_kernel

theorem evaluations :
    pureFlags = expectedPure ∧ mixedFlags = expectedMixed ∧
    centralThree = 2318640494101035419767 ∧ exceptionalRows = expectedExceptional :=
  ⟨pure_values,mixed_values,three_value,exceptional_values⟩

theorem correction_value :
    correction centralThree pureFlags mixedFlags = 2318640492818270416126 := by
  rw [evaluations.1, evaluations.2.1, evaluations.2.2.1]
  decide

theorem exceptional_value : exceptionalRows.sum = 797017567785098146958694149346820096 := by
  rw [evaluations.2.2.2]
  decide

end NilpotentLoops.RoundFour
