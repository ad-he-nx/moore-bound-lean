module

public import HalvingLinesStripTraceWord

@[expose] public section


namespace HalvingLines
open AllowableHalfPeriod
set_option maxRecDepth 5000
set_option maxHeartbeats 700000

def stripDigitCountC30 (d : Fin 10 → Fin 12) : ℕ :=
  (Finset.univ.filter fun p : Fin 10 => 6 ≤ (d p).val).card

theorem strip_digit_count_swap30 (d : Fin 10 → Fin 12) (p : Fin 9) :
    stripDigitCountC30 (stripSwapDigits30 d p) = stripDigitCountC30 d := by
  unfold stripDigitCountC30
  apply Finset.card_equiv (Equiv.swap p.castSucc p.succ)
  intro q
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

theorem strip_digit_count_update30 (d : Fin 10 → Fin 12) (q : Fin 10) (x : Fin 12)
    (oldA : (d q).val < 6) (newC : 6 ≤ x.val) :
    stripDigitCountC30 (Function.update d q x) = stripDigitCountC30 d + 1 := by
  have off : q ∉ Finset.univ.filter (fun p : Fin 10 => 6 ≤ (d p).val) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Nat.not_le.mpr oldA
  have eq : Finset.univ.filter (fun p : Fin 10 => 6 ≤ ((Function.update d q x) p).val) =
      insert q (Finset.univ.filter fun p : Fin 10 => 6 ≤ (d p).val) := by
    ext p
    by_cases same : p = q
    · subst p
      simp [newC]
    · simp [same]
  unfold stripDigitCountC30
  rw [eq, Finset.card_insert_of_notMem off]

theorem strip_band_position_injective30 : Function.Injective stripBandPosition30 := by
  intro p q eq
  have h := congrArg (fun r : Fin 30 => r.val) eq
  apply Fin.ext
  change 10 + p.val = 10 + q.val at h
  omega

theorem strip_band_swap_commutes30 (p : Fin 9) (q : Fin 10) :
    Equiv.swap (stripBandPosition30 p.castSucc) (stripBandPosition30 p.succ) (stripBandPosition30 q) =
      stripBandPosition30 (Equiv.swap p.castSucc p.succ q) := by
  by_cases left : q = p.castSucc
  · subst q
    rw [Equiv.swap_apply_left, Equiv.swap_apply_left]
  by_cases right : q = p.succ
  · subst q
    rw [Equiv.swap_apply_right, Equiv.swap_apply_right]
  have left' : stripBandPosition30 q ≠ stripBandPosition30 p.castSucc :=
    fun eq => left (strip_band_position_injective30 eq)
  have right' : stripBandPosition30 q ≠ stripBandPosition30 p.succ :=
    fun eq => right (strip_band_position_injective30 eq)
  rw [Equiv.swap_apply_of_ne_of_ne left' right', Equiv.swap_apply_of_ne_of_ne left right]

theorem strip_internal_trace_digits30 (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace)
    (t : Fin 435) (p : Fin 9) (gate : (trace.gate t).val = 10 + p.val) :
    stripTraceDigits30 trace blocks t.succ = stripSwapDigits30 (stripTraceDigits30 trace blocks t.castSucc) p := by
  have left : stripBandPosition30 p.castSucc = (trace.gate t).castSucc := Fin.ext gate.symm
  have right : stripBandPosition30 p.succ = (trace.gate t).succ := Fin.ext (by
    change 10 + (p.val + 1) = (trace.gate t).val + 1
    omega)
  funext q
  change stripLabelClass30 trace blocks (trace.order t.succ (stripBandPosition30 q)) =
    stripLabelClass30 trace blocks (trace.order t.castSucc (stripBandPosition30 (Equiv.swap p.castSucc p.succ q)))
  rw [trace.adjacent, ← left, ← right, strip_band_swap_commutes30]

theorem strip_internal_trace_phase30 (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace)
    (t : Fin 435) (p : Fin 9) (gate : (trace.gate t).val = 10 + p.val) :
    stripTracePhase30 trace blocks t.succ = stripTracePhase30 trace blocks t.castSucc := by
  apply Fin.ext
  change stripDigitCountC30 (stripTraceDigits30 trace blocks t.succ) =
    stripDigitCountC30 (stripTraceDigits30 trace blocks t.castSucc)
  rw [strip_internal_trace_digits30 trace blocks t p gate, strip_digit_count_swap30]

theorem strip_internal_endpoint_classes30 (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace)
    (t : Fin 435) (p : Fin 9) (gate : (trace.gate t).val = 10 + p.val) :
    stripTraceDigits30 trace blocks t.castSucc p.castSucc = stripLabelClass30 trace blocks (swapEndpoint trace t false) ∧
      stripTraceDigits30 trace blocks t.castSucc p.succ = stripLabelClass30 trace blocks (swapEndpoint trace t true) := by
  have left : stripBandPosition30 p.castSucc = (trace.gate t).castSucc := Fin.ext gate.symm
  have right : stripBandPosition30 p.succ = (trace.gate t).succ := Fin.ext (by
    change 10 + (p.val + 1) = (trace.gate t).val + 1
    omega)
  constructor
  · change stripLabelClass30 trace blocks (trace.order t.castSucc (stripBandPosition30 p.castSucc)) = _
    rw [left]
    rfl
  · change stripLabelClass30 trace blocks (trace.order t.castSucc (stripBandPosition30 p.succ)) = _
    rw [right]
    rfl

def stripTraceReward30 (layout : Fin 4) (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace)
    (t : Fin 435) : ℕ :=
  if trace.gate t = 14 ∧ stripLowPair30 layout (stripLabelClass30 trace blocks (swapEndpoint trace t false)).val
      (stripLabelClass30 trace blocks (swapEndpoint trace t true)).val = true then 1 else 0

theorem strip_internal_reward30 (layout : Fin 4) (trace : AllowableHalfPeriod30)
    (blocks : ThreeBlockHalfPeriod30 trace) (t : Fin 435) (p : Fin 9)
    (gate : (trace.gate t).val = 10 + p.val) :
    stripTraceReward30 layout trace blocks t = stripSwapReward30 layout
      (stripTraceDigits30 trace blocks t.castSucc p.castSucc).val
      (stripTraceDigits30 trace blocks t.castSucc p.succ).val p.val := by
  have halves : trace.gate t = 14 ↔ p.val = 4 := by
    constructor
    · intro h
      have value := congrArg (fun g : Fin 29 => g.val) h
      change (trace.gate t).val = 14 at value
      omega
    · intro h
      apply Fin.ext
      change (trace.gate t).val = 14
      omega
  have labels := strip_internal_endpoint_classes30 trace blocks t p gate
  unfold stripTraceReward30 stripSwapReward30
  simp only [halves, ← labels.1, ← labels.2]

/-- An actual internal swap with legal symbol classes has exactly the
model transition and reward. Legality is discharged separately from
the ranked snapshot positions. -/
theorem strip_internal_trace_transition30 (layout : Fin 4) (trace : AllowableHalfPeriod30)
    (blocks : ThreeBlockHalfPeriod30 trace) (t : Fin 435) (p : Fin 9)
    (gate : (trace.gate t).val = 10 + p.val)
    (legal : stripLegalSwap30 layout (stripTraceDigits30 trace blocks t.castSucc p.castSucc).val
      (stripTraceDigits30 trace blocks t.castSucc p.succ).val p.val = true) :
    stripPredecessor30 layout (stripTraceCode30 trace blocks t.succ) p.val =
      some (stripTraceCode30 trace blocks t.castSucc, stripTraceReward30 layout trace blocks t) := by
  unfold stripTraceCode30
  rw [strip_internal_trace_digits30 trace blocks t p gate, strip_internal_trace_phase30 trace blocks t p gate]
  rw [strip_internal_reward30 layout trace blocks t p gate]
  exact strip_swap_pack_transition30 layout _ _ p legal

end HalvingLines
