module

public import HalvingLinesHandoffs
public import HalvingLinesCyclicRelease

@[expose] public section


namespace HalvingLines

open scoped BigOperators

/-- Only the terminal propagation remains. The graphs in both cases are
the actual middle-gate graphs, whose rank bounds are already proved. -/
def TightTerminalCases30 : Prop :=
  ∀ trace : AllowableHalfPeriod30, ThreeBlockHalfPeriod30 trace → TightCriticalProfile30 trace →
    ∃ normalized : AllowableHalfPeriod30, ∃ blocks : ThreeBlockHalfPeriod30 normalized,
      SameCriticalProfile30 trace normalized ∧
        ((∀ c, monochromaticMiddleCount normalized blocks c ≤ 18) ∨
          ∃ (tight : TightCriticalProfile30 normalized) (backwards : Bool),
            CaseFourLinks (tightHalvingRankData30 normalized blocks tight) backwards ∨
              CaseThreeLinks (tightHalvingRankData30 normalized blocks tight) backwards)

theorem tightMonochromaticAnalysis30_of_terminalCases (terminal : TightTerminalCases30) :
    TightMonochromaticAnalysis30 := by
  intro trace blocks tight
  obtain ⟨normalized, b, same, all | ⟨h, backwards, cases⟩⟩ := terminal trace blocks tight
  · exact ⟨normalized, b, same, Or.inl all⟩
  · exact ⟨normalized, b, same, Or.inr ⟨tightHalvingRankData30 normalized b h, backwards, cases⟩⟩

theorem crossingLowerBound30_of_terminalCases (terminal : TightTerminalCases30) : CrossingLowerBound30 :=
  crossingLowerBound30_of_monochromatic (tightMonochromaticAnalysis30_of_terminalCases terminal)

theorem counterexample_of_terminalCases (terminal : TightTerminalCases30) : Counterexample :=
  counterexample_of_crossingLowerBound30 (crossingLowerBound30_of_terminalCases terminal)

/-- Without using the terminal propagation, the three verified per-color
bounds recover the threshold of 72 middle-gate swaps. -/
theorem tight_middleGateCount_le72 (trace : AllowableHalfPeriod30)
    (blocks : ThreeBlockHalfPeriod30 trace) (tight : TightCriticalProfile30 trace) :
    middleGateCount trace ≤ 72 := by
  rw [middle_gate_partition_three_blocks trace blocks, Fin.sum_univ_three]
  have a := tight_monochromatic_halving_le19 trace blocks tight 0
  have b := tight_monochromatic_halving_le19 trace blocks tight 1
  have c := tight_monochromatic_halving_le19 trace blocks tight 2
  omega

/-- The only score multisets above the target after the three per-color
bounds. The entries are listed in nondecreasing order. -/
def AboveTargetColorScores30 (score : Color → ℕ) : Prop :=
  ∃ perm : Equiv.Perm Color,
    (score (perm 0), score (perm 1), score (perm 2)) ∈
      ({(17, 19, 19), (18, 18, 19), (18, 19, 19), (19, 19, 19)} : Finset (ℕ × ℕ × ℕ))

theorem tight_high_color_score_patterns (trace : AllowableHalfPeriod30)
    (blocks : ThreeBlockHalfPeriod30 trace) (tight : TightCriticalProfile30 trace)
    (high : 54 < ∑ c : Color, monochromaticMiddleCount trace blocks c) :
    AboveTargetColorScores30 (monochromaticMiddleCount trace blocks) := by
  let score := monochromaticMiddleCount trace blocks
  let perm := Tuple.sort score
  have sorted := Tuple.monotone_sort score
  have total : 54 < score (perm 0) + score (perm 1) + score (perm 2) := by
    change 54 < ∑ c : Color, score c at high
    have h : (∑ c : Color, score (perm c)) = ∑ c : Color, score c :=
      Equiv.sum_comp perm score
    rw [Fin.sum_univ_three] at h
    omega
  have cap0 := tight_monochromatic_halving_le19 trace blocks tight (perm 0)
  have cap1 := tight_monochromatic_halving_le19 trace blocks tight (perm 1)
  have cap2 := tight_monochromatic_halving_le19 trace blocks tight (perm 2)
  change score (perm 0) ≤ 19 at cap0
  change score (perm 1) ≤ 19 at cap1
  change score (perm 2) ≤ 19 at cap2
  have order01 : score (perm 0) ≤ score (perm 1) := sorted (by decide)
  have order12 : score (perm 1) ≤ score (perm 2) := sorted (by decide)
  refine ⟨perm, ?_⟩
  change (score (perm 0), score (perm 1), score (perm 2)) ∈
    ({(17, 19, 19), (18, 18, 19), (18, 19, 19), (19, 19, 19)} : Finset (ℕ × ℕ × ℕ))
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  omega

/-- A direct remaining target for proving the exact bound. It suffices
to rule out the four high-scoring multisets in tight three-block traces. -/
def TightHighScoreExclusion30 : Prop :=
  ∀ trace : AllowableHalfPeriod30, ∀ blocks : ThreeBlockHalfPeriod30 trace,
    TightCriticalProfile30 trace →
      ¬ AboveTargetColorScores30 (monochromaticMiddleCount trace blocks)

theorem crossingLowerBound30_of_score_exclusion (exclude : TightHighScoreExclusion30) :
    CrossingLowerBound30 := by
  apply crossingLowerBound30_iff_halving_bound_near_minimum.mpr
  intro S general near
  obtain ⟨sweep⟩ := sweepRepresentation30 S general
  have tight := tightCriticalProfile_near_minimum30 S general near sweep
  obtain ⟨trace, same, ⟨blocks⟩⟩ := tight_three_block_realization30 sweep.trace tight
  have h : TightCriticalProfile30 trace := fun k => (same _).symm.trans (tight k)
  rw [halvingCount_eq_middleGateCount S general sweep, middleGateCount_eq_of_sameCriticalProfile30 same,
    middle_gate_partition_three_blocks trace blocks]
  by_contra! large
  exact exclude trace blocks h (tight_high_color_score_patterns trace blocks h (by omega))

theorem counterexample_of_score_exclusion (exclude : TightHighScoreExclusion30) : Counterexample :=
  counterexample_of_crossingLowerBound30 (crossingLowerBound30_of_score_exclusion exclude)

end HalvingLines
