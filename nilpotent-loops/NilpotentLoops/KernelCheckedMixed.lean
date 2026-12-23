module

public import NilpotentLoops.TrivialBase

/-! Kernel evaluation of the order-four and order-two mixed rows.
The order-one rows follow from the normalization condition. -/

@[expose] public section

namespace NilpotentLoops.RoundFour

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem fourMixed_value : fourMixed 1 [] = 39804 := by decide +kernel

private theorem twoMixed_value : twoMixed 2 [] = 2 := by decide +kernel

private theorem twoMixed_line_value : twoMixed 2 [1] = 3 := by decide +kernel

theorem mixed_values_kernel : mixedFlags = [39804, 2, 3, 1, 1, 1, 1] := by
  simp only [mixedFlags, fourMixed_value, twoMixed_value, twoMixed_line_value, oneMixed_eq_one]

end NilpotentLoops.RoundFour
