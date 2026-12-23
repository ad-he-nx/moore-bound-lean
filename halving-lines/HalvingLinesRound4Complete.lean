module

public import HalvingLinesStripTotal
public import HalvingLinesStripCertificate0
public import HalvingLinesStripCertificate1
public import HalvingLinesStripCertificate2
public import HalvingLinesStripCertificate3

@[expose] public section


namespace HalvingLines
open scoped BigOperators
set_option maxRecDepth 5000
set_option maxHeartbeats 700000

/-- All four target states have a kernel-checked seven-reward bound.
The numerical codes are linked here to the explicit endpoint rows. -/
theorem strip_target_bound30 : StripTargetBound30 := by
  intro layout start reward path
  fin_cases layout
  · change StripPath30 0 start (stripPack30 10 (stripTargetDigits30 0)) reward at path
    have code : stripPack30 10 (stripTargetDigits30 0) = 444601071628 := by decide +kernel
    rw [code] at path
    exact strip_case_0_reward_le7 start reward path
  · change StripPath30 1 start (stripPack30 10 (stripTargetDigits30 1)) reward at path
    have code : stripPack30 10 (stripTargetDigits30 1) = 439871273104 := by decide +kernel
    rw [code] at path
    exact strip_case_1_reward_le7 start reward path
  · change StripPath30 2 start (stripPack30 10 (stripTargetDigits30 2)) reward at path
    have code : stripPack30 10 (stripTargetDigits30 2) = 382719540939 := by decide +kernel
    rw [code] at path
    exact strip_case_2_reward_le7 start reward path
  · change StripPath30 3 start (stripPack30 10 (stripTargetDigits30 3)) reward at path
    have code : stripPack30 10 (stripTargetDigits30 3) = 387449339463 := by decide +kernel
    rw [code] at path
    exact strip_case_3_reward_le7 start reward path

/-- The terminal combinatorial bound, with no terminal-case premise. -/
theorem tight_monochromatic_total_le54 (trace : AllowableHalfPeriod30)
    (blocks : ThreeBlockHalfPeriod30 trace) (tight : TightCriticalProfile30 trace) :
    (∑ c : Color, monochromaticMiddleCount trace blocks c) ≤ 54 :=
  strip_monochromatic_total_bound30 strip_target_bound30 trace blocks tight

theorem tight_high_score_exclusion30 : TightHighScoreExclusion30 :=
  strip_score_exclusion30 strip_target_bound30

/-- Every thirty-point real planar configuration in general position
has at least 9,726 rectilinear crossings. -/
theorem crossing_lower_bound_9726 (S : Configuration 30) (general : GeneralPosition S) :
    9726 ≤ crossingCount S :=
  crossingLowerBound30_of_score_exclusion tight_high_score_exclusion30 S general

theorem witnessP_is_crossing_minimizer (S : Configuration 30) (general : GeneralPosition S) :
    crossingCount witnessP ≤ crossingCount S := by
  rw [witnessP_crossingCount]
  exact crossing_lower_bound_9726 S general

/-- The halving-line conjecture for crossing minimizers is false,
over the real planar configurations used in the original statement. -/
theorem halving_line_counterexample : Counterexample :=
  counterexample_of_crossingLowerBound30 crossing_lower_bound_9726

end HalvingLines
