module

public import HalvingLinesRound4Profile

@[expose] public section


namespace HalvingLines

open AllowableHalfPeriod

private theorem realize_raw_half_period {n m : ℕ} (reference : AllowableHalfPeriod n m)
    (order : Fin (m + 1) → Equiv.Perm (Fin (n + 1))) (gate : Fin m → Fin n)
    (adjacent : ∀ (t : Fin m) (i : Fin (n + 1)), order t.succ i =
      order t.castSucc (Equiv.swap (gate t).castSucc (gate t).succ i))
    (reversal : ∀ i, order (Fin.last m) i = order 0 i.rev) :
    ∃ trace : AllowableHalfPeriod n m, trace.order = order ∧ trace.gate = gate := by
  let word := List.ofFn gate
  have length : word.length = m := List.length_ofFn
  have prefixRun (j : Fin (m + 1)) : GateWord.run (order 0) (word.take j.val) = order j := by
    induction j using Fin.induction with
    | zero => rfl
    | succ j ih =>
      have h : j.val < word.length := by rw [length]; exact j.isLt
      have step := GateWord.run_take_succ (order 0) word ⟨j.val, h⟩
      change GateWord.run (order 0) (word.take j.succ.val) =
        GateWord.advance (GateWord.run (order 0) (word.take j.castSucc.val)) word[j.val] at step
      have atGate : word[j.val] = gate j := by
        dsimp only [word]
        rw [List.getElem_ofFn]
      rw [step, atGate, ih]
      exact (Equiv.ext (adjacent j)).symm
  have reverses (i : Fin (n + 1)) : GateWord.run (order 0) word i = order 0 i.rev := by
    have h := prefixRun (Fin.last m)
    change GateWord.run (order 0) (word.take m) = order (Fin.last m) at h
    rw [show word.take m = word from List.take_of_length_le length.le] at h
    rw [h, reversal]
  obtain ⟨trace, first, gates, _⟩ := GateWord.exists_trace_of_word reference (order 0) word length reverses
  have gateEq (t : Fin m) : trace.gate t = gate t := by
    rw [gates t]
    dsimp only [word]
    rw [List.getElem_ofFn]
  refine ⟨trace, funext ?_, funext gateEq⟩
  intro j
  induction j using Fin.induction with
  | zero => exact first
  | succ j ih =>
    apply Equiv.ext
    intro i
    rw [trace.adjacent, adjacent, ih, gateEq]

def initialAdjacentLabels {n m : ℕ} (trace : AllowableHalfPeriod n m) (g : Fin n) : Equiv.Perm (Fin (n + 1)) :=
  Equiv.swap (trace.order 0 g.castSucc) (trace.order 0 g.succ)

/-- Delete the original swap of two initially adjacent labels, interchange
their names along the suffix, and perform their swap at the end. -/
structure DelayedSwap {n m : ℕ} (original : AllowableHalfPeriod n m) (oldStep : Fin m)
    (initialGate : Fin n) where
  trace : AllowableHalfPeriod n m
  orderBefore (j : Fin (m + 1)) (h : j.val ≤ oldStep.val) : trace.order j = original.order j
  orderAfter (j : Fin (m + 1)) (h : oldStep.val ≤ j.val) (preEnd : j.val < m) :
    trace.order j = (original.order ⟨j.val + 1, by omega⟩).trans (initialAdjacentLabels original initialGate)
  gateBefore (j : Fin m) (h : j < oldStep) : trace.gate j = original.gate j
  gateAfter (j : Fin m) (h : oldStep ≤ j) (preEnd : j.val + 1 < m) :
    trace.gate j = original.gate ⟨j.val + 1, preEnd⟩
  gateFinal (j : Fin m) (endAt : j.val + 1 = m) : trace.gate j = initialGate.rev

theorem exists_delayedSwap {n m : ℕ} (original : AllowableHalfPeriod n m)
    (oldStep : Fin m) (initialGate : Fin n)
    (pair : original.swappedPair oldStep =
      {original.order 0 initialGate.castSucc, original.order 0 initialGate.succ}) :
    Nonempty (DelayedSwap original oldStep initialGate) := by
  let labelSwap := initialAdjacentLabels original initialGate
  let order (j : Fin (m + 1)) :=
    if j.val ≤ oldStep.val then original.order j
    else if h : j.val < m then (original.order ⟨j.val + 1, by omega⟩).trans labelSwap
    else original.order (Fin.last m)
  let gate (j : Fin m) :=
    if j < oldStep then original.gate j
    else if h : j.val + 1 < m then original.gate ⟨j.val + 1, h⟩
    else initialGate.rev
  have before (j : Fin (m + 1)) (h : j.val ≤ oldStep.val) : order j = original.order j := by
    simp [order, h]
  have glue : (original.order oldStep.succ).trans labelSwap = original.order oldStep.castSucc := by
    let beforeSwap := original.order oldStep.castSucc
    let g := original.gate oldStep
    have distinct : beforeSwap g.castSucc ≠ beforeSwap g.succ := by
      intro eq
      have v := congrArg Fin.val (beforeSwap.injective eq)
      simp at v
    have labels : labelSwap = Equiv.swap (beforeSwap g.castSucc) (beforeSwap g.succ) := by
      change ({beforeSwap g.castSucc, beforeSwap g.succ} : Finset _) = _ at pair
      rcases (unordered_pair_eq distinct).mp pair with ⟨h, k⟩ | ⟨h, k⟩
      · simp [labelSwap, initialAdjacentLabels, h, k]
      · simp [labelSwap, initialAdjacentLabels, h, k, Equiv.swap_comm]
    apply Equiv.ext
    intro i
    change labelSwap (original.order oldStep.succ i) = beforeSwap i
    rw [original.adjacent, labels, beforeSwap.injective.swap_apply, Equiv.swap_apply_self]
  have after (j : Fin (m + 1)) (h : oldStep.val ≤ j.val) (preEnd : j.val < m) :
      order j = (original.order ⟨j.val + 1, by omega⟩).trans labelSwap := by
    by_cases eq : j.val ≤ oldStep.val
    · have time : j = oldStep.castSucc := Fin.ext (by change j.val = oldStep.val; omega)
      subst j
      rw [before _ le_rfl]
      exact glue.symm
    · simp [order, eq, preEnd]
  have last : order (Fin.last m) = original.order (Fin.last m) := by
    have late : ¬ m ≤ oldStep.val := Nat.not_le_of_lt oldStep.isLt
    simp [order, late]
  have earlyGate (j : Fin m) (h : j < oldStep) : gate j = original.gate j := by simp [gate, h]
  have lateGate (j : Fin m) (h : oldStep ≤ j) (preEnd : j.val + 1 < m) :
      gate j = original.gate ⟨j.val + 1, preEnd⟩ := by simp [gate, not_lt_of_ge h, preEnd]
  have lastGate (j : Fin m) (h : j.val + 1 = m) : gate j = initialGate.rev := by
    have notEarly : ¬ j < oldStep := by
      intro lt
      have := oldStep.isLt
      change j.val < oldStep.val at lt
      omega
    simp [gate, notEarly, h]
  have lastGlue (i : Fin (n + 1)) :
      ((original.order (Fin.last m)).trans labelSwap)
        (Equiv.swap initialGate.rev.castSucc initialGate.rev.succ i) =
          original.order (Fin.last m) i := by
    let endOrder := original.order (Fin.last m)
    have l : endOrder initialGate.rev.castSucc = original.order 0 initialGate.succ := by
      dsimp only [endOrder]
      simp only [original.reversal, Fin.rev_castSucc, Fin.rev_rev]
    have r : endOrder initialGate.rev.succ = original.order 0 initialGate.castSucc := by
      dsimp only [endOrder]
      simp only [original.reversal, Fin.rev_succ, Fin.rev_rev]
    have eq : labelSwap = Equiv.swap (endOrder initialGate.rev.castSucc) (endOrder initialGate.rev.succ) := by
      rw [l, r]
      exact Equiv.swap_comm _ _
    change labelSwap (endOrder (Equiv.swap _ _ i)) = endOrder i
    rw [eq, endOrder.injective.swap_apply, Equiv.swap_apply_self]
  have adj (j : Fin m) (i : Fin (n + 1)) :
      order j.succ i = order j.castSucc (Equiv.swap (gate j).castSucc (gate j).succ i) := by
    by_cases early : j < oldStep
    · rw [earlyGate j early, before j.castSucc (Nat.le_of_lt early),
        before j.succ (Nat.succ_le_of_lt early)]
      exact original.adjacent j i
    · have late : oldStep ≤ j := le_of_not_gt early
      by_cases active : j.val + 1 < m
      · let next : Fin m := ⟨j.val + 1, active⟩
        rw [lateGate j late active, after j.castSucc late j.isLt,
          after j.succ (by change oldStep.val ≤ j.val + 1; omega) active]
        change labelSwap (original.order next.succ i) =
          labelSwap (original.order next.castSucc (Equiv.swap _ _ i))
        rw [original.adjacent]
      · have endAt : j.val + 1 = m := by have := j.isLt; omega
        have final : j.succ = Fin.last m := Fin.ext endAt
        have prev : (⟨j.castSucc.val + 1, by change j.val + 1 < m + 1; omega⟩ : Fin (m + 1)) =
            Fin.last m := Fin.ext endAt
        rw [lastGate j endAt, final, last, after j.castSucc late j.isLt, prev]
        exact (lastGlue i).symm
  have rev (i : Fin (n + 1)) : order (Fin.last m) i = order 0 i.rev := by
    rw [last, before 0 (Nat.zero_le _), original.reversal]
  obtain ⟨trace, orders, gates⟩ := realize_raw_half_period original order gate adj rev
  exact ⟨{
    trace := trace
    orderBefore := fun j h => by rw [orders]; exact before j h
    orderAfter := fun j h active => by rw [orders]; exact after j h active
    gateBefore := fun j h => by rw [gates]; exact earlyGate j h
    gateAfter := fun j h active => by rw [gates]; exact lateGate j h active
    gateFinal := fun j h => by rw [gates]; exact lastGate j h }⟩

end HalvingLines
