module

public import HalvingLinesRound4Complete

@[expose] public section


namespace HalvingLines

/-- The published upper bound on halving lines for thirty points. -/
theorem halving_upper_bound_72 (S : Configuration 30)
    (general : GeneralPosition S) : halvingCount S ≤ 72 := by
  have low : 291 ≤ cumulativeEdgeCount S 12 := lowEdgeBounds30_proved S general (12 : Fin 13)
  have center := centerEdgeBalance30 S general
  unfold CenterEdgeBalance30 at center
  have partition := halving_add_cumulative13 S general
  omega

/-- A set with 70 halving lines exists, and every such set has at most 72. -/
theorem halving_bounds30 :
    (∃ S : Configuration 30, GeneralPosition S ∧ halvingCount S = 70) ∧
    (∀ S : Configuration 30, GeneralPosition S → halvingCount S ≤ 72) := by
  exact ⟨⟨witnessQ, witnessQ_generalPosition, witnessQ_halvingCount⟩, halving_upper_bound_72⟩

/-- Every crossing minimizer among real thirty-point configurations in
general position has exactly 69 halving lines. -/
theorem crossing_minimizer_halving_eq_69 (S : Configuration 30)
    (general : GeneralPosition S)
    (minimal : ∀ T : Configuration 30, GeneralPosition T →
      crossingCount S ≤ crossingCount T) : halvingCount S = 69 := by
  have upper : crossingCount S ≤ 9726 := by
    simpa only [witnessP_crossingCount] using minimal witnessP witnessP_generalPosition
  have lower := crossing_lower_bound_9726 S general
  have total := crossing_add_halving_eq_9795_near_minimum30 S general upper
  omega

/-- No real thirty-point configuration in general position simultaneously
minimizes crossings and maximizes halving lines. -/
theorem no_simultaneous_optimizer30 :
    ¬ ∃ S : Configuration 30, GeneralPosition S ∧
      (∀ T : Configuration 30, GeneralPosition T → crossingCount S ≤ crossingCount T) ∧
      (∀ T : Configuration 30, GeneralPosition T → halvingCount T ≤ halvingCount S) := by
  rintro ⟨S, general, minimal, maximal⟩
  have count := crossing_minimizer_halving_eq_69 S general minimal
  have comparison := maximal witnessQ witnessQ_generalPosition
  rw [witnessQ_halvingCount, count] at comparison
  omega

end HalvingLines
