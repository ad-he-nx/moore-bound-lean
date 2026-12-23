module

public import HalvingLinesTripleDeletion

@[expose] public section

set_option backward.privateInPublic true


namespace HalvingLines

open AllowableHalfPeriod

namespace TripleDeletion

private theorem side_counts {n m k : ℕ} {trace : AllowableHalfPeriod (n + 3) m}
    (A : AlignedExtremes trace k) (D : TripleDeletion trace {A.p, A.r, A.q}) (j : Fin D.steps) :
    1 ≤ (D.beforeRemoved j).card ∧ (D.beforeRemoved j).card ≤ 2 ∧
      1 ≤ (D.afterRemoved j).card ∧ (D.afterRemoved j).card ≤ 2 := by
  let u := D.lift j
  let old := trace.gate u
  have onLeft : (0 : Fin (n + 4)) ∈ D.removedRanks j := by
    apply (D.mem_removedRanks j _).mpr
    exact Finset.mem_insert.mpr ((A.all _ ⟨u.castSucc, Or.inl rfl⟩).imp id (fun h => by simpa using h))
  have onRight : Fin.last (n + 3) ∈ D.removedRanks j := by
    apply (D.mem_removedRanks j _).mpr
    exact Finset.mem_insert.mpr ((A.all _ ⟨u.castSucc, Or.inr rfl⟩).imp id (fun h => by simpa using h))
  have leftOff : old.castSucc ∉ D.removedRanks j := by
    intro h
    apply (D.retained j _).mp ⟨_, D.leftRank j⟩
    exact (D.mem_removedRanks j _).mp h
  have rightOff : old.succ ∉ D.removedRanks j := by
    intro h
    apply (D.retained j _).mp ⟨_, D.rightRank j⟩
    exact (D.mem_removedRanks j _).mp h
  have beforeNonempty : (D.beforeRemoved j).Nonempty := by
    refine ⟨0, Finset.mem_inter.mpr ⟨onLeft, Finset.mem_Iio.mpr ?_⟩⟩
    have ne : (0 : Fin (n + 4)) ≠ old.castSucc := fun eq => leftOff (eq ▸ onLeft)
    exact lt_of_le_of_ne (Fin.zero_le _) ne
  have afterNonempty : (D.afterRemoved j).Nonempty := by
    refine ⟨Fin.last (n + 3), Finset.mem_inter.mpr ⟨onRight, Finset.mem_Ioi.mpr ?_⟩⟩
    have ne : old.succ ≠ Fin.last (n + 3) := fun eq => rightOff (eq.symm ▸ onRight)
    exact lt_of_le_of_ne (Fin.le_last _) ne
  have lb := Finset.card_pos.mpr beforeNonempty
  have rb := Finset.card_pos.mpr afterNonempty
  have left := D.rank_count_left j
  have right := D.rank_count_right j
  have boundOld := (trace.gate (D.lift j)).isLt
  have boundNew := (D.reduced.gate j).isLt
  exact ⟨by omega, by omega, by omega, by omega⟩

private theorem removed_rank_options {n m k : ℕ} {trace : AllowableHalfPeriod (n + 3) m}
    (A : AlignedExtremes trace k) (D : TripleDeletion trace {A.p, A.r, A.q}) (j : Fin D.steps)
    (i : Fin (n + 4)) (h : i ∈ D.removedRanks j) :
    i = trace.position A.p (D.lift j).castSucc ∨ i = trace.position A.r (D.lift j).castSucc ∨
      i = trace.position A.q (D.lift j).castSucc := by
  simpa [removedRanks, position] using h

private theorem retained_baseline {n m k : ℕ} {trace : AllowableHalfPeriod (n + 3) m}
    (A : AlignedExtremes trace k) (D : TripleDeletion trace {A.p, A.r, A.q}) (j : Fin D.steps)
    (low : gateSmallerSide (D.reduced.gate j) < k - 2) :
    gateSmallerSide (trace.gate (D.lift j)) < k := by
  have sizes := side_counts A D j
  have left := D.rank_count_left j
  have right := D.rank_count_right j
  unfold gateSmallerSide at low ⊢
  rw [min_lt_iff] at low ⊢
  rcases low with h | h
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

private theorem retained_extra_left {n m k : ℕ} {trace : AllowableHalfPeriod (n + 3) m}
    (A : AlignedExtremes trace k) (D : TripleDeletion trace {A.p, A.r, A.q}) (j : Fin D.steps)
    (target : (D.reduced.gate j).val + 1 = k - 1) (hk : 2 ≤ k)
    (high : k ≤ (trace.position A.r (D.lift j).castSucc).val ∨
      k ≤ (trace.position A.p (D.lift j).castSucc).val) :
    gateSmallerSide (trace.gate (D.lift j)) < k := by
  have sizes := side_counts A D j
  have left := D.rank_count_left j
  have oldBound : (trace.gate (D.lift j)).val ≤ k := by omega
  have qHigh := A.third_rank (D.lift j).castSucc
  have atMost : (D.beforeRemoved j).card ≤ 1 := by
    rcases high with rHigh | pHigh
    · refine (Finset.card_le_card (s := D.beforeRemoved j)
        (t := {trace.position A.p (D.lift j).castSucc}) ?_).trans (by simp)
      intro i hi
      obtain ⟨gone, before⟩ := Finset.mem_inter.mp hi
      have rank := Finset.mem_Iio.mp before
      change i.val < (trace.gate (D.lift j)).val at rank
      rcases removed_rank_options A D j i gone with h | h | h
      · exact Finset.mem_singleton.mpr h
      · rw [h] at rank; omega
      · rw [h] at rank; omega
    · refine (Finset.card_le_card (s := D.beforeRemoved j)
        (t := {trace.position A.r (D.lift j).castSucc}) ?_).trans (by simp)
      intro i hi
      obtain ⟨gone, before⟩ := Finset.mem_inter.mp hi
      have rank := Finset.mem_Iio.mp before
      change i.val < (trace.gate (D.lift j)).val at rank
      rcases removed_rank_options A D j i gone with h | h | h
      · rw [h] at rank; omega
      · exact Finset.mem_singleton.mpr h
      · rw [h] at rank; omega
  unfold gateSmallerSide
  rw [min_lt_iff]
  exact Or.inl (by omega)

private theorem retained_extra_right {n m k : ℕ} {trace : AllowableHalfPeriod (n + 3) m}
    (A : AlignedExtremes trace k) (D : TripleDeletion trace {A.p, A.r, A.q}) (j : Fin D.steps)
    (target : (D.reduced.gate j).val + 1 = n + 1 - (k - 1))
    (hk : 2 ≤ k) (sides : 2 * k < n + 4)
    (pLow : (trace.position A.p (D.lift j).castSucc).val < n + 4 - k)
    (rLow : (trace.position A.r (D.lift j).castSucc).val < k) :
    gateSmallerSide (trace.gate (D.lift j)) < k := by
  have sizes := side_counts A D j
  have right := D.rank_count_right j
  have rightOld : n + 2 - (trace.gate (D.lift j)).val ≤ k := by omega
  have atMost : (D.afterRemoved j).card ≤ 1 := by
    refine (Finset.card_le_card (s := D.afterRemoved j)
      (t := {trace.position A.q (D.lift j).castSucc}) ?_).trans (by simp)
    intro i hi
    obtain ⟨gone, after⟩ := Finset.mem_inter.mp hi
    have rank := Finset.mem_Ioi.mp after
    change (trace.gate (D.lift j)).val + 1 < i.val at rank
    rcases removed_rank_options A D j i gone with h | h | h
    · rw [h] at rank; omega
    · rw [h] at rank; omega
    · exact Finset.mem_singleton.mpr h
  unfold gateSmallerSide
  rw [min_lt_iff]
  exact Or.inr (by omega)

end TripleDeletion

private theorem card_initial_segment {m : ℕ} (P : Fin m → Prop) [DecidablePred P]
    (closed : ∀ a b : Fin m, a ≤ b → P b → P a) (j : Fin m) :
    j.val < (Finset.univ.filter P).card ↔ P j := by
  constructor
  · intro h
    by_contra! missing
    have incl : Finset.univ.filter P ⊆ Finset.Iio j := by
      intro i hi
      apply Finset.mem_Iio.mpr
      exact lt_of_not_ge (fun ge => missing (closed j i ge (Finset.mem_filter.mp hi).2))
    have bound := Finset.card_le_card incl
    rw [Fin.card_Iio] at bound
    omega
  · intro hit
    have incl : Finset.Iic j ⊆ Finset.univ.filter P := by
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, closed i j (Finset.mem_Iic.mp hi) hit⟩
    have bound := Finset.card_le_card incl
    rw [Fin.card_Iic] at bound
    omega

private def extendStep {p m : ℕ} (f : Fin p ↪o Fin m) : ℕ ↪ ℕ where
  toFun j := if h : j < p then (f ⟨j, h⟩).val else m + j
  inj' := by
    intro a b eq
    by_cases ha : a < p <;> by_cases hb : b < p
    · simp only [dite_eq_left ha, dite_eq_left hb] at eq
      exact congrArg Fin.val (f.injective (Fin.ext eq))
    · simp only [dite_eq_left ha, dite_eq_right hb] at eq
      have := (f ⟨a, ha⟩).isLt
      omega
    · simp only [dite_eq_right ha, dite_eq_left hb] at eq
      have := (f ⟨b, hb⟩).isLt
      omega
    · simp only [dite_eq_right ha, dite_eq_right hb] at eq
      omega

private theorem extendStep_val {p m : ℕ} (f : Fin p ↪o Fin m) (t : Fin p) :
    extendStep f t.val = (f t).val := by
  change (if h : t.val < p then (f ⟨t.val, h⟩).val else m + t.val) = _
  rw [dite_eq_left t.isLt]

private theorem adjacent_gate_val {n m : ℕ} (trace : AllowableHalfPeriod n m)
    (positive : 0 < n) (j : Fin m) : (trace.toAdjacentTrace positive).gate j.val = trace.gate j := by
  have eta : (⟨j.val, j.isLt⟩ : Fin m) = j := Fin.ext rfl
  simp only [AllowableHalfPeriod.toAdjacentTrace, dite_eq_left j.isLt, eta]

private theorem mem_criticalSteps_iff {n m : ℕ} (trace : AllowableHalfPeriod n m)
    (positive : 0 < n) (k : ℕ) (j : Fin m) :
    j.val ∈ (trace.toAdjacentTrace positive).criticalSteps k ↔ gateSmallerSide (trace.gate j) < k := by
  rw [AdjacentTrace.criticalSteps, Finset.mem_filter, Finset.mem_Ico,
    adjacent_gate_val trace positive j, gateSmallerSide, min_lt_iff]
  simp only [Nat.zero_le, j.isLt, true_and]
  have := (trace.gate j).isLt
  omega

private theorem criticalGateCount_eq_nat {n m : ℕ} (trace : AllowableHalfPeriod n m)
    (positive : 0 < n) (k : ℕ) :
    criticalGateCount trace k = ((trace.toAdjacentTrace positive).criticalSteps k).card := by
  have same : (Finset.univ.filter fun t : Fin m => gateSmallerSide (trace.gate t) < k).map
      Fin.valEmbedding = (trace.toAdjacentTrace positive).criticalSteps k := by
    ext j
    constructor
    · intro h
      obtain ⟨t, ht, rfl⟩ := Finset.mem_map.mp h
      exact (mem_criticalSteps_iff trace positive k t).mpr (Finset.mem_filter.mp ht).2
    · intro h
      have bound := (Finset.mem_Ico.mp (Finset.mem_filter.mp h).1).2
      let t : Fin m := ⟨j, bound⟩
      exact Finset.mem_map.mpr ⟨t, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (mem_criticalSteps_iff trace positive k t).mp h⟩, rfl⟩
  rw [← same, Finset.card_map]
  rfl

private theorem aligned_deletion_bound {n m k : ℕ} (trace : AllowableHalfPeriod (n + 3) m)
    (A : AlignedExtremes trace k) (hk : 2 ≤ k) (sides : 2 * k < n + 4) :
    ∃ (p : ℕ) (reduced : AllowableHalfPeriod n p),
      criticalGateCount reduced (k - 2) + (6 * k - 3) + (3 * k - (n + 4)) ≤
        criticalGateCount trace k := by
  classical
  have positive : 0 < n := by omega
  have origPositive : 0 < n + 3 := by omega
  obtain ⟨D⟩ := exists_tripleDeletion trace A.p A.r A.q A.distinctPR A.distinctPQ A.distinctRQ
  let rHigh (j : Fin D.steps) := k ≤ (trace.position A.r (D.lift j).castSucc).val
  let pLow (j : Fin D.steps) := (trace.position A.p (D.lift j).castSucc).val < n + 4 - k
  let early := Finset.univ.filter rHigh
  let notLate := Finset.univ.filter pLow
  let s := early.card
  let t := notLate.card
  have firstCut (j : Fin D.steps) : j.val < s ↔ rHigh j := by
    apply card_initial_segment
    intro i j le h
    exact h.trans (last_position_antitone trace A.r A.last (show (D.lift i).castSucc ≤
      (D.lift j).castSucc from D.lift.monotone le))
  have secondCut (j : Fin D.steps) : j.val < t ↔ pLow j := by
    apply card_initial_segment
    intro i j le h
    exact lt_of_le_of_lt (first_position_monotone trace A.p A.first (show (D.lift i).castSucc ≤
      (D.lift j).castSucc from D.lift.monotone le)) h
  have ordered : s ≤ t := by
    apply Finset.card_le_card
    intro j hj
    have high := (Finset.mem_filter.mp hj).2
    let v := (D.lift j).castSucc
    have qHigh := A.third_rank v
    have leftP : trace.order v 0 = A.p := by
      rcases A.all _ ⟨v, Or.inl rfl⟩ with p | r | q
      · exact p
      · have pos : trace.position A.r v = 0 := (trace.order v).symm_apply_eq.mpr r.symm
        change k ≤ (trace.position A.r v).val at high
        rw [pos] at high
        change k ≤ 0 at high
        omega
      · have pos : trace.position A.q v = 0 := (trace.order v).symm_apply_eq.mpr q.symm
        rw [pos] at qHigh
        change k ≤ 0 at qHigh
        omega
    have pos : trace.position A.p v = 0 := (trace.order v).symm_apply_eq.mpr leftP.symm
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    change (trace.position A.p v).val < n + 4 - k
    rw [pos]
    change 0 < n + 4 - k
    omega
  have timeBound : t ≤ D.steps := Finset.card_le_univ _ |>.trans (by simp)
  let incident := trace.incidentSteps A.p k ∪ trace.incidentSteps A.r k ∪ trace.incidentSteps A.q k
  let incidentNat := incident.map Fin.valEmbedding
  have incidentBound : 6 * k - 3 ≤ incidentNat.card := by
    rw [Finset.card_map]
    exact three_extreme_incident_card trace k origPositive sides
      ⟨0, Or.inl A.first⟩ ⟨0, Or.inr A.last⟩ A.third A.distinctPR A.distinctPQ A.distinctRQ
  have incidentDepth (j : Fin m) (hj : j ∈ incident) : gateSmallerSide (trace.gate j) < k := by
    simp only [incident, Finset.mem_union] at hj
    rcases hj with (h | h) | h <;> exact (Finset.mem_filter.mp h).2.1
  have incidentOnRemoved (j : Fin m) (hj : j ∈ incident) :
      ∃ x ∈ ({A.p, A.r, A.q} : Finset (Fin (n + 4))), x ∈ trace.swappedPair j := by
    simp only [incident, Finset.mem_union] at hj
    rcases hj with (h | h) | h
    · exact ⟨A.p, by simp, (Finset.mem_filter.mp h).2.2⟩
    · exact ⟨A.r, by simp, (Finset.mem_filter.mp h).2.2⟩
    · exact ⟨A.q, by simp, (Finset.mem_filter.mp h).2.2⟩
  let orig := trace.toAdjacentTrace origPositive
  let reduced := D.reduced.toAdjacentTrace positive
  let lift := extendStep D.lift
  have incidentCritical : incidentNat ⊆ orig.criticalSteps k := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
    exact (mem_criticalSteps_iff trace origPositive k j).mpr (incidentDepth j hj)
  have retainedDisjoint (i : ℕ) (hi : i < D.steps) : lift i ∉ incidentNat := by
    let j : Fin D.steps := ⟨i, hi⟩
    intro inInc
    have heq : lift i = (D.lift j).val := extendStep_val D.lift j
    rw [heq] at inInc
    obtain ⟨u, hu, ueq⟩ := Finset.mem_map.mp inInc
    have same : u = D.lift j := Fin.ext ueq
    obtain ⟨x, hx, hits⟩ := incidentOnRemoved u hu
    rw [same] at hits
    exact Finset.disjoint_left.mp (D.endpoints_retained j) hits hx
  have retainedCritical :
      (reduced.criticalSteps (k - 2) ∪ reduced.gateSteps 0 s (k - 1) ∪
        reduced.gateSteps s t (n + 1 - (k - 1)) ∪ reduced.gateSteps t D.steps (k - 1)).map lift
        ⊆ orig.criticalSteps k := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
    have levels := hj
    simp only [Finset.mem_union] at levels
    have jlt : j < D.steps := by
      have bounds := levels
      simp only [AdjacentTrace.gateSteps, AdjacentTrace.criticalSteps, Finset.mem_filter, Finset.mem_Ico] at bounds
      rcases bounds with ((⟨⟨_, h⟩, _⟩ | ⟨⟨_, h⟩, _⟩) | ⟨⟨_, h⟩, _⟩) | ⟨⟨_, h⟩, _⟩ <;> omega
    let v : Fin D.steps := ⟨j, jlt⟩
    have hLift : lift j = (D.lift v).val := extendStep_val D.lift v
    rw [hLift]
    apply (mem_criticalSteps_iff trace origPositive k (D.lift v)).mpr
    have hGate : reduced.gate j = D.reduced.gate v := adjacent_gate_val D.reduced positive v
    rcases levels with ((base | first) | second) | last
    · exact TripleDeletion.retained_baseline A D v
        ((mem_criticalSteps_iff D.reduced positive (k - 2) v).mp base)
    · obtain ⟨interval, gate⟩ := Finset.mem_filter.mp first
      rw [hGate] at gate
      exact TripleDeletion.retained_extra_left A D v gate hk
        (Or.inl ((firstCut v).mp (Finset.mem_Ico.mp interval).2))
    · obtain ⟨interval, gate⟩ := Finset.mem_filter.mp second
      obtain ⟨fromS, toT⟩ := Finset.mem_Ico.mp interval
      rw [hGate] at gate
      have rLow : ¬ rHigh v := fun high => (not_lt_of_ge fromS) ((firstCut v).mpr high)
      exact TripleDeletion.retained_extra_right A D v gate hk sides ((secondCut v).mp toT)
        (Nat.lt_of_not_ge rLow)
    · obtain ⟨interval, gate⟩ := Finset.mem_filter.mp last
      rw [hGate] at gate
      have pHigh : ¬ pLow v := fun low => (not_lt_of_ge (Finset.mem_Ico.mp interval).1) ((secondCut v).mpr low)
      change ¬ (trace.position A.p (D.lift v).castSucc).val < n + 4 - k at pHigh
      exact TripleDeletion.retained_extra_left A D v gate hk (Or.inr (by omega))
  have counts := AdjacentTrace.deletion_step_bound orig reduced ordered timeBound hk sides lift
    incidentNat incidentCritical incidentBound retainedDisjoint retainedCritical
  refine ⟨D.steps, D.reduced, ?_⟩
  rw [criticalGateCount_eq_nat D.reduced positive, criticalGateCount_eq_nat trace origPositive]
  exact counts

/-- The deletion recurrence used for the lower bounds on small-side edges. -/
theorem threeLabelDeletion_proved : ThreeLabelDeletion := by
  intro n m k trace hk sides
  have size : 3 ≤ n + 3 := by omega
  obtain ⟨normalized, dominated, outer⟩ := exists_oppositesOuter_dominated trace size
  obtain ⟨S, sizeS, extremes⟩ := exactly_three_extremes normalized (by omega) outer
  obtain ⟨aligned, same, ⟨A⟩⟩ := exists_alignedExtremes normalized S sizeS extremes k hk sides
  obtain ⟨p, reduced, count⟩ := aligned_deletion_bound aligned A hk sides
  exact ⟨p, reduced, count.trans ((same k).le.trans (dominated k))⟩

theorem lowEdgeBounds30_proved (S : Configuration 30) (general : GeneralPosition S) :
    LowEdgeBounds30 S := lowEdgeBounds30_of_threeLabelDeletion threeLabelDeletion_proved S general

/-- Every 30-point configuration in general position has at least 9,723 crossing pairs. -/
theorem crossing_lower_bound_9723 (S : Configuration 30) (general : GeneralPosition S) :
    9723 ≤ crossingCount S := crossing_lower_bound_9723_of_threeLabelDeletion threeLabelDeletion_proved S general

theorem witnessP_within_three (S : Configuration 30) (general : GeneralPosition S) :
    crossingCount witnessP ≤ crossingCount S + 3 := by
  have count := crossing_lower_bound_9723 S general
  rw [witnessP_crossingCount]
  omega

theorem low_edges_tight_near_minimum30 (S : Configuration 30) (general : GeneralPosition S)
    (upper : crossingCount S ≤ 9726) (k : Fin 13) :
    cumulativeEdgeCount S k.val = lowEdgeMinimum k.val :=
  low_edges_tight_of_crossings_le_9726 S general (lowEdgeBounds30_proved S general)
    (centerEdgeBalance30 S general) upper k

theorem crossing_add_halving_eq_9795_near_minimum30 (S : Configuration 30) (general : GeneralPosition S)
    (upper : crossingCount S ≤ 9726) : crossingCount S + halvingCount S = 9795 :=
  crossing_add_halving_eq_9795_of_crossings_le_9726 S general (lowEdgeBounds30_proved S general)
    (centerEdgeBalance30 S general) upper

theorem crossingLowerBound30_iff_halving_bound_near_minimum :
    CrossingLowerBound30 ↔
      ∀ S : Configuration 30, GeneralPosition S → crossingCount S ≤ 9726 → halvingCount S ≤ 69 :=
  crossingLowerBound30_iff_near_minimum_halving lowEdgeBounds30_proved centerEdgeBalance30

end HalvingLines
