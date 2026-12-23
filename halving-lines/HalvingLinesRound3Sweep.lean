module

public import HalvingLinesProjectionRealization
public import HalvingLinesLowEdges

@[expose] public section


namespace HalvingLines

theorem sweepRepresentation30 (S : Configuration 30) (general : GeneralPosition S) :
    Nonempty (SweepRepresentation30 S) :=
  sweepRepresentation_of_projectionRealization30 projectionRealization30_proved S general

theorem centerEdgeBalance30 (S : Configuration 30) (general : GeneralPosition S) :
    CenterEdgeBalance30 S := by
  obtain ⟨sweep⟩ := sweepRepresentation30 S general
  exact centerEdgeBalance_of_sweep30 S sweep

theorem profile_eq_criticalSteps {n m : ℕ} (S : Configuration (n + 1))
    (sweep : SweepRepresentation S m) (hn : 0 < n) (k : ℕ) :
    cumulativeEdgeCount S k = ((sweep.trace.toAdjacentTrace hn).criticalSteps (k + 1)).card := by
  rw [profile_eq_gateCount S sweep]
  symm
  refine Finset.card_bij' (fun j hj => ⟨j, (Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1).2⟩)
    (fun (j : Fin m) _ => j.val) ?_ ?_ ?_ ?_
  · intro j hj
    have inner := (Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1).2
    have near := (Finset.mem_filter.mp hj).2
    simp only [AllowableHalfPeriod.toAdjacentTrace, dite_eq_left inner] at near
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have gateBound := (sweep.trace.gate ⟨j, inner⟩).isLt
    rw [gateSmallerSide, min_le_iff]
    omega
  · intro j hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.zero_le _, j.isLt⟩, ?_⟩
    have near := (Finset.mem_filter.mp hj).2
    have gateBound := (sweep.trace.gate j).isLt
    rw [gateSmallerSide, min_le_iff] at near
    have eta : (⟨j.val, j.isLt⟩ : Fin m) = j := Fin.ext rfl
    simp only [AllowableHalfPeriod.toAdjacentTrace, dite_eq_left j.isLt, eta]
    omega
  · intro j _
    rfl
  · intro j _
    exact Fin.ext rfl

theorem exists_slot_change {α : Type} {m : ℕ} (state : Fin (m + 1) → α) (last : Fin (m + 1))
    (changed : state 0 ≠ state last) :
    ∃ t : Fin m, t.val < last.val ∧ state t.castSucc ≠ state t.succ ∧
      state t.succ = state last := by
  let extState (t : ℕ) := state ⟨min t m, by omega⟩
  have lastValue : extState last.val = state last := by
    dsimp [extState]
    congr 1
    apply Fin.ext
    exact min_eq_left (by omega)
  obtain ⟨t, _, ht, before, after⟩ :=
    transition_into extState (Nat.zero_le last.val) (by simpa [extState] using changed) lastValue
  have htm : t < m := by omega
  have hbefore : state (Fin.castSucc (⟨t, htm⟩ : Fin m)) ≠ state last := by
    simpa [extState, min_eq_left (Nat.le_of_lt htm)] using before
  have hafter : state (Fin.succ (⟨t, htm⟩ : Fin m)) = state last := by
    simpa [extState, min_eq_left (show t + 1 ≤ m by omega)] using after
  exact ⟨⟨t, htm⟩, ht, fun same => hbefore (same.trans hafter), hafter⟩

theorem left_change_gate {n m : ℕ} (trace : AllowableHalfPeriod n m) (t : Fin m)
    (changed : trace.order t.castSucc 0 ≠ trace.order t.succ 0) : (trace.gate t).val = 0 := by
  by_contra neq
  rw [trace.adjacent] at changed
  apply changed
  have hlo : (0 : Fin (n + 1)) ≠ (trace.gate t).castSucc := by
    intro eq
    exact neq (congrArg Fin.val eq.symm)
  have hhi : (0 : Fin (n + 1)) ≠ (trace.gate t).succ := by
    intro eq
    have h := congrArg Fin.val eq
    simp at h
  rw [Equiv.swap_apply_of_ne_of_ne hlo hhi]

theorem right_change_gate {n m : ℕ} (trace : AllowableHalfPeriod n m) (t : Fin m)
    (changed : trace.order t.castSucc (Fin.last n) ≠ trace.order t.succ (Fin.last n)) :
    (trace.gate t).val = n - 1 := by
  by_contra neq
  rw [trace.adjacent] at changed
  apply changed
  have hlo : Fin.last n ≠ (trace.gate t).castSucc := by
    intro eq
    have h := congrArg Fin.val eq
    simp at h
    omega
  have hhi : Fin.last n ≠ (trace.gate t).succ := by
    intro eq
    have h := congrArg Fin.val eq
    simp at h
    omega
  rw [Equiv.swap_apply_of_ne_of_ne hlo hhi]

/-- Reversing the two extreme labels needs at least three outer-gate swaps.
The first extreme label to arrive would otherwise find its destination occupied. -/
theorem outerGateCount_ge_three {n m : ℕ} (trace : AllowableHalfPeriod n m) (hn : 2 ≤ n) :
    3 ≤ (Finset.univ.filter fun t : Fin m => gateSmallerSide (trace.gate t) ≤ 0).card := by
  let left (t : Fin (m + 1)) := trace.order t 0
  let right (t : Fin (m + 1)) := trace.order t (Fin.last n)
  have distinct (t : Fin (m + 1)) : left t ≠ right t := by
    intro eq
    have indices : (0 : Fin (n + 1)) = Fin.last n := (trace.order t).injective eq
    have h := congrArg Fin.val indices
    simp at h
    omega
  have leftEnd : left (Fin.last m) = right 0 := by simpa [left, right] using trace.reversal 0
  have rightEnd : right (Fin.last m) = left 0 := by simpa [left, right] using trace.reversal (Fin.last n)
  obtain ⟨l, _, lChange, lTarget⟩ := exists_slot_change left (Fin.last m)
    (by rw [leftEnd]; exact distinct 0)
  obtain ⟨r, _, rChange, rTarget⟩ := exists_slot_change right (Fin.last m)
    (by rw [rightEnd]; exact (distinct 0).symm)
  have lg : (trace.gate l).val = 0 := left_change_gate trace l lChange
  have rg : (trace.gate r).val = n - 1 := right_change_gate trace r rChange
  have lr : l ≠ r := by
    intro eq
    rw [eq, rg] at lg
    omega
  have third : ∃ t, t ≠ l ∧ t ≠ r ∧ ((trace.gate t).val = 0 ∨ (trace.gate t).val = n - 1) := by
    rcases lt_or_gt_of_ne lr with h | h
    · change l.val < r.val at h
      have moved : right 0 ≠ right l.succ := by
        rw [← leftEnd, ← lTarget]
        exact distinct l.succ
      obtain ⟨t, ht, hc, _⟩ := exists_slot_change right l.succ moved
      change t.val < l.val + 1 at ht
      have tg := right_change_gate trace t hc
      have tl : t ≠ l := by
        intro eq
        rw [eq, lg] at tg
        omega
      exact ⟨t, tl, (show t < r by change t.val < r.val; omega).ne, Or.inr tg⟩
    · change r.val < l.val at h
      have moved : left 0 ≠ left r.succ := by
        rw [← rightEnd, ← rTarget]
        exact (distinct r.succ).symm
      obtain ⟨t, ht, hc, _⟩ := exists_slot_change left r.succ moved
      change t.val < r.val + 1 at ht
      have tg := left_change_gate trace t hc
      have tr : t ≠ r := by
        intro eq
        rw [eq, rg] at tg
        omega
      exact ⟨t, (show t < l by change t.val < l.val; omega).ne, tr, Or.inl tg⟩
  obtain ⟨t, tl, tr, tg⟩ := third
  have bound := Finset.card_le_card (s := ({t, l, r} : Finset (Fin m)))
    (t := Finset.univ.filter fun u : Fin m => gateSmallerSide (trace.gate u) ≤ 0) (by
      intro u hu
      have gate : (trace.gate u).val = 0 ∨ (trace.gate u).val = n - 1 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl
        · exact tg
        · exact Or.inl lg
        · exact Or.inr rg
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      unfold gateSmallerSide
      rcases gate with h | h <;> simp [h])
  simpa [tl, tr, lr] using bound

theorem cumulativeEdgeCount_zero_ge_three {n : ℕ} (S : Configuration (n + 1))
    (general : GeneralPosition S) (hn : 2 ≤ n) : 3 ≤ cumulativeEdgeCount S 0 := by
  obtain ⟨sweep⟩ := exists_sweepRepresentation S general rfl
  rw [profile_eq_gateCount S sweep]
  exact outerGateCount_ge_three sweep.trace hn

theorem lowEdgeMinimum_zero_le (S : Configuration 30) (general : GeneralPosition S) :
    lowEdgeMinimum 0 ≤ cumulativeEdgeCount S 0 :=
  cumulativeEdgeCount_zero_ge_three S general (by decide)

/-- The remaining low-edge inequalities, for `1 ≤ k ≤ 12`. -/
def PositiveLowEdgeBounds30 : Prop :=
  ∀ S : Configuration 30, GeneralPosition S → ∀ k : Fin 13, k.val > 0 →
    lowEdgeMinimum k.val ≤ cumulativeEdgeCount S k.val

theorem lowEdgeBounds30_of_positive (low : PositiveLowEdgeBounds30)
    (S : Configuration 30) (general : GeneralPosition S) : LowEdgeBounds30 S := by
  intro k
  rcases Nat.eq_zero_or_pos k.val with h | h
  · rw [h]
    exact lowEdgeMinimum_zero_le S general
  · exact low S general k h

theorem crossing_lower_bound_9723_of_positive_low_edges (low : PositiveLowEdgeBounds30)
    (S : Configuration 30) (general : GeneralPosition S) : 9723 ≤ crossingCount S :=
  crossing_lower_bound_9723_of_edge_bounds S general (lowEdgeBounds30_of_positive low S general)
    (centerEdgeBalance30 S general)

/-- All thirteen target constants come from the deletion recurrence at 30 points. -/
theorem deletionLowerBound_eq_lowEdgeMinimum30 (k : Fin 13) :
    deletionLowerBound 30 (k.val + 1) = lowEdgeMinimum k.val := by
  revert k
  decide +kernel

def criticalGateCount {n m : ℕ} (trace : AllowableHalfPeriod n m) (k : ℕ) : ℕ :=
  (Finset.univ.filter fun t : Fin m => gateSmallerSide (trace.gate t) < k).card

/-- The structural deletion estimate used in the low-edge induction. -/
def ThreeLabelDeletion : Prop :=
  ∀ {n m k : ℕ} (trace : AllowableHalfPeriod (n + 3) m), 2 ≤ k → 2 * k < n + 4 →
    ∃ (p : ℕ) (reduced : AllowableHalfPeriod n p),
      criticalGateCount reduced (k - 2) + (6 * k - 3) + (3 * k - (n + 4)) ≤
        criticalGateCount trace k

theorem deletionLowerBound_le_criticalGateCount (deletion : ThreeLabelDeletion)
    {n m : ℕ} (trace : AllowableHalfPeriod n m) (k : ℕ) (valid : 2 * k < n + 1) :
    deletionLowerBound (n + 1) k ≤ criticalGateCount trace k := by
  induction k using Nat.strong_induction_on generalizing n m with
  | h k ih =>
    rcases k with _ | _ | k
    · exact Nat.zero_le _
    · simpa [deletionLowerBound, criticalGateCount] using outerGateCount_ge_three trace (by omega)
    · have enough : 3 ≤ n := by omega
      let r := n - 3
      have eq : n = r + 3 := by dsimp [r]; omega
      obtain ⟨adjusted, rfl⟩ : ∃ r, n = r + 3 := ⟨r, eq⟩
      have valid' : 2 * (k + 2) < adjusted + 4 := by omega
      obtain ⟨p, reduced, step⟩ := deletion trace (show 2 ≤ k + 2 by omega) valid'
      have smaller := ih k (by omega) reduced (by omega)
      rw [show k + 2 - 2 = k by omega] at step
      rw [deletionLowerBound]
      change deletionLowerBound (adjusted + 3 + 1 - 3) k + _ + _ ≤
        criticalGateCount trace (k + 2)
      rw [show adjusted + 3 + 1 - 3 = adjusted + 1 by omega]
      omega

theorem lowEdgeBounds30_of_threeLabelDeletion (deletion : ThreeLabelDeletion)
    (S : Configuration 30) (general : GeneralPosition S) : LowEdgeBounds30 S := by
  obtain ⟨sweep⟩ := sweepRepresentation30 S general
  intro k
  rw [← deletionLowerBound_eq_lowEdgeMinimum30 k, profile_eq_gateCount S sweep]
  have valid : 2 * (k.val + 1) < 29 + 1 := by omega
  simpa only [criticalGateCount, Nat.lt_succ_iff] using
    deletionLowerBound_le_criticalGateCount deletion sweep.trace (k.val + 1) valid

theorem crossing_lower_bound_9723_of_threeLabelDeletion (deletion : ThreeLabelDeletion)
    (S : Configuration 30) (general : GeneralPosition S) : 9723 ≤ crossingCount S :=
  crossing_lower_bound_9723_of_edge_bounds S general
    (lowEdgeBounds30_of_threeLabelDeletion deletion S general) (centerEdgeBalance30 S general)

end HalvingLines
