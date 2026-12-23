module

public import HalvingLinesRound1
public import HalvingLinesGeometry

@[expose] public section

set_option backward.privateInPublic true


namespace HalvingLines

open scoped BigOperators

private theorem sumPairs_finRange {n : ℕ} (f : Fin n → Fin n → ℕ) :
    sumPairs f (List.finRange n) = ∑ e ∈ edges n, f e.1 e.2 := by
  rw [sumPairs_eq _ (List.pairwise_lt_finRange _), List.toFinset_finRange]
  simp only [edges, Finset.sum_filter, ← Finset.univ_product_univ, Finset.sum_product]

private theorem countLabelFilter {n : ℕ} (p : Fin n → Prop) [DecidablePred p] :
    (List.finRange n).countP (fun k => decide (p k)) = (Finset.univ.filter p).card := by
  rw [List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _),
    List.toFinset_filter, List.toFinset_finRange]
  simp only [decide_eq_true_eq]

/-- The real open-side counts are preserved by the integer-to-real embedding. -/
theorem halvingCount_eq_integerHalvingCount {n : ℕ} (coordinates : Vector (Point ℤ) n) :
    halvingCount (realConfiguration coordinates) = integerHalvingCount coordinates := by
  classical
  rw [integerHalvingCount, sumPairs_finRange, halvingCount, Finset.card_filter]
  apply Finset.sum_congr rfl
  rintro ⟨i, j⟩ _
  simp only [integerHalvingWeight, countLabelFilter, orientation_realConfiguration,
    Int.cast_pos, Int.cast_lt_zero]

private theorem vector_toList_eq_map {n : ℕ} (coordinates : Vector (Point ℤ) n) :
    coordinates.toList = (List.finRange n).map coordinates.get := by
  rw [← List.ofFn_eq_map, ← Vector.toList_ofFn]
  exact congrArg Vector.toList Vector.ofFn_getElem.symm

private def crossingPredicate {n : ℕ} (S : Configuration n) (e : Edge n × Edge n) : Prop :=
  ∃ x : Point ℝ, InOpenSegment x (S e.1.1) (S e.1.2) ∧ InOpenSegment x (S e.2.1) (S e.2.2)

private theorem crossingPredicate_iff_determinant {n : ℕ} (coordinates : Vector (Point ℤ) n)
    (general : GeneralPosition (realConfiguration coordinates))
    {e : Edge n × Edge n} (valid : e ∈ disjointEdgePairs n) :
    crossingPredicate (realConfiguration coordinates) e ↔
      determinantCrosses (coordinates.get e.1.1) (coordinates.get e.1.2)
        (coordinates.get e.2.1) (coordinates.get e.2.2) = true := by
  rcases e with ⟨⟨a, b⟩, c, d⟩
  obtain ⟨hab, hcd, hac, hbc, hbd⟩ := (mem_disjointEdgePairs a b c d).mp valid
  have had := lt_trans hac hcd
  simp only [crossingPredicate]
  rw [openSegmentsIntersect_iff _ _ _ _
    (general.2 a b c hab.ne hac.ne hbc)
    (general.2 a b d hab.ne had.ne hbd)
    (general.2 c d a hcd.ne hac.ne.symm had.ne.symm)
    (general.2 c d b hcd.ne hbc.symm hbd.symm)]
  simp only [orientation_realConfiguration, ← Int.cast_mul, Int.cast_lt_zero,
    determinantCrosses, Bool.and_eq_true, decide_eq_true_eq]

/-- The integer enumeration gives the open-segment crossing count in general position. -/
theorem crossingCount_eq_integerCrossingCount {n : ℕ} (coordinates : Vector (Point ℤ) n)
    (general : GeneralPosition (realConfiguration coordinates)) :
    crossingCount (realConfiguration coordinates) = integerCrossingCount coordinates := by
  classical
  let S := realConfiguration coordinates
  let weight : Edge n × Edge n → ℕ := fun (ab, cd) =>
    (determinantCrosses (coordinates.get ab.1) (coordinates.get ab.2)
      (coordinates.get cd.1) (coordinates.get cd.2)).toNat
  rw [integerCrossingCount, vector_toList_eq_map, sumQuadruples_map]
  change crossingCount S = sumQuadruples (fun a b c d =>
    weight ((a, b), (c, d)) + weight ((a, c), (b, d)) + weight ((a, d), (b, c))) _
  rw [sumCrossingPairings]
  have hcount : crossingCount S = ((disjointEdgePairs n).filter (crossingPredicate S)).card := by
    simp only [crossingCount, disjointEdgePairs, Finset.filter_filter, crossingPredicate, and_assoc]
  rw [hcount, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro e he
  rw [crossingPredicate_iff_determinant coordinates general he]
  rcases e with ⟨⟨a, b⟩, c, d⟩
  cases h : determinantCrosses (coordinates.get a) (coordinates.get b) (coordinates.get c)
    (coordinates.get d) <;> simp [weight, h]

theorem witnessP_crossingCount : crossingCount witnessP = 9726 :=
  (crossingCount_eq_integerCrossingCount pCoordinates witnessP_generalPosition).trans
    p_integerCrossingCount

theorem witnessQ_crossingCount : crossingCount witnessQ = 9865 :=
  (crossingCount_eq_integerCrossingCount qCoordinates witnessQ_generalPosition).trans
    q_integerCrossingCount

theorem witnessP_halvingCount : halvingCount witnessP = 69 :=
  (halvingCount_eq_integerHalvingCount pCoordinates).trans p_integerHalvingCount

theorem witnessQ_halvingCount : halvingCount witnessQ = 70 :=
  (halvingCount_eq_integerHalvingCount qCoordinates).trans q_integerHalvingCount

/-- The counterexample, conditional only on the published universal lower bound. -/
theorem counterexample_of_crossingLowerBound30
    (lowerBound : CrossingLowerBound30) : Counterexample :=
  counterexample_of_certificates lowerBound witnessP_generalPosition witnessQ_generalPosition
    witnessP_crossingCount witnessP_halvingCount witnessQ_halvingCount

end HalvingLines
