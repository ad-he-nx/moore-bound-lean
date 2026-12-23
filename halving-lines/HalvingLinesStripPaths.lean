module

public import HalvingLinesStripBoundary
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section


namespace HalvingLines
open AllowableHalfPeriod
open scoped BigOperators
set_option maxRecDepth 5000
set_option maxHeartbeats 700000

theorem strip_outside_trace_stutters30 (layout : Fin 4) (trace : AllowableHalfPeriod30)
    (blocks : ThreeBlockHalfPeriod30 trace) (t : Fin 435) (outer : 20 ≤ (trace.gate t).val) :
    stripTraceCode30 trace blocks t.succ = stripTraceCode30 trace blocks t.castSucc ∧
      stripTraceReward30 layout trace blocks t = 0 := by
  have digits : stripTraceDigits30 trace blocks t.succ = stripTraceDigits30 trace blocks t.castSucc := by
    funext q
    change stripLabelClass30 trace blocks (trace.order t.succ (stripBandPosition30 q)) =
      stripLabelClass30 trace blocks (trace.order t.castSucc (stripBandPosition30 q))
    have neL : stripBandPosition30 q ≠ (trace.gate t).castSucc := by
      intro eq
      have h := congrArg (fun p : Fin 30 => p.val) eq
      change 10 + q.val = (trace.gate t).val at h
      have := q.isLt
      omega
    have neR : stripBandPosition30 q ≠ (trace.gate t).succ := by
      intro eq
      have h := congrArg (fun p : Fin 30 => p.val) eq
      change 10 + q.val = (trace.gate t).val + 1 at h
      have := q.isLt
      omega
    rw [trace.adjacent, Equiv.swap_apply_of_ne_of_ne neL neR]
  constructor
  · have phase : stripTracePhase30 trace blocks t.succ = stripTracePhase30 trace blocks t.castSucc := by
      apply Fin.ext
      change stripDigitCountC30 (stripTraceDigits30 trace blocks t.succ) = stripDigitCountC30 (stripTraceDigits30 trace blocks t.castSucc)
      rw [digits]
    unfold stripTraceCode30
    rw [digits, phase]
  · unfold stripTraceReward30
    have ne : trace.gate t ≠ 14 := by
      intro eq
      have h := congrArg (fun p : Fin 29 => p.val) eq
      change (trace.gate t).val = 14 at h
      omega
    simp only [ne, false_and, ite_false]

theorem strip_path_compose30 {layout : Fin 4} {start middle finish first second : ℕ}
    (left : StripPath30 layout start middle first) (right : StripPath30 layout middle finish second) :
    StripPath30 layout start finish (first + second) := by
  induction left with
  | refl code => simpa only [zero_add] using right
  | step op transition tail ih =>
    simpa only [Nat.add_assoc] using StripPath30.step op transition (ih right)

theorem AC_strip_single_step_path30 (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace)
    (tight : TightCriticalProfile30 trace) (layout : Fin 4)
    (source : stripTraceDigits30 trace blocks (AC_snapshotA30 trace) = stripSourceDigits30 layout)
    (target : stripTraceDigits30 trace blocks (AC_snapshotC30 trace) = stripTargetDigits30 layout)
    (t : Fin 435) (start : AC_snapshotA30 trace ≤ t.castSucc) (finish : t.succ ≤ AC_snapshotC30 trace) :
    StripPath30 layout (stripTraceCode30 trace blocks t.castSucc) (stripTraceCode30 trace blocks t.succ)
      (stripTraceReward30 layout trace blocks t) := by
  have lower := AC_gate_at_least_ten30 trace blocks tight t start finish
  by_cases internal : (trace.gate t).val < 19
  · let p : Fin 9 := ⟨(trace.gate t).val - 10, by omega⟩
    have gate : (trace.gate t).val = 10 + p.val := by dsimp only [p]; omega
    rcases strip_internal_classes_legal30 trace blocks tight layout source target t p gate start finish with same | legal
    · have h := strip_internal_equal_stutters30 trace blocks layout t p gate same
      rw [h.1, h.2]
      exact StripPath30.refl _
    · have endpoints := strip_internal_endpoint_classes30 trace blocks t p gate
      have legal' : stripLegalSwap30 layout (stripTraceDigits30 trace blocks t.castSucc p.castSucc).val
          (stripTraceDigits30 trace blocks t.castSucc p.succ).val p.val = true := by
        rwa [endpoints.1, endpoints.2]
      have transition := strip_internal_trace_transition30 layout trace blocks t p gate legal'
      have path := StripPath30.step (⟨p.val, by have := p.isLt; omega⟩ : Fin 10) transition
        (StripPath30.refl (stripTraceCode30 trace blocks t.succ))
      simpa only [Nat.add_zero] using path
  · by_cases boundary : (trace.gate t).val = 19
    · have transition := strip_boundary_trace_transition30 layout trace blocks tight t start finish boundary
      have path := StripPath30.step (9 : Fin 10) transition (StripPath30.refl (stripTraceCode30 trace blocks t.succ))
      simpa only [Nat.add_zero] using path
    · have h := strip_outside_trace_stutters30 layout trace blocks t (by omega)
      rw [h.1, h.2]
      exact StripPath30.refl _

def stripIntervalReward30 (reward : Fin 435 → ℕ) (s u : Fin 436) : ℕ :=
  ∑ n ∈ Finset.Ico s.val u.val, if h : n < 435 then reward ⟨n, h⟩ else 0

theorem strip_path_of_interval_steps30 (layout : Fin 4) (code : Fin 436 → ℕ) (reward : Fin 435 → ℕ)
    (s u : Fin 436) (ordered : s ≤ u)
    (steps : ∀ t : Fin 435, s ≤ t.castSucc → t.succ ≤ u →
      StripPath30 layout (code t.castSucc) (code t.succ) (reward t)) :
    StripPath30 layout (code s) (code u) (stripIntervalReward30 reward s u) := by
  have go : ∀ u : Fin 436, ∀ s : Fin 436, s ≤ u →
      (∀ t : Fin 435, s ≤ t.castSucc → t.succ ≤ u → StripPath30 layout (code t.castSucc) (code t.succ) (reward t)) →
      StripPath30 layout (code s) (code u) (stripIntervalReward30 reward s u) := by
    intro u
    induction u using Fin.induction with
    | zero =>
      intro s le steps
      have same : s = 0 := Fin.ext (by change s.val ≤ 0 at le; omega)
      subst s
      simpa [stripIntervalReward30] using StripPath30.refl (layout := layout) (code 0)
    | succ t ih =>
      intro s le steps
      by_cases same : s = t.succ
      · subst s
        simpa [stripIntervalReward30] using StripPath30.refl (layout := layout) (code t.succ)
      · have earlier : s ≤ t.castSucc := by
          have ne : s.val ≠ t.val + 1 := fun eq => same (Fin.ext eq)
          change s.val ≤ t.val + 1 at le
          change s.val ≤ t.val
          omega
        have prior := ih s earlier (fun v sv vu => steps v sv (vu.trans (Nat.le_succ _)))
        have last := steps t earlier le_rfl
        have sum : stripIntervalReward30 reward s t.succ = stripIntervalReward30 reward s t.castSucc + reward t := by
          unfold stripIntervalReward30
          change (∑ n ∈ Finset.Ico s.val (t.val + 1), if h : n < 435 then reward ⟨n, h⟩ else 0) = _
          have earlierNat : s.val ≤ t.val := earlier
          rw [Finset.sum_Ico_succ_top earlierNat]
          rw [dite_eq_left t.isLt]
          rfl
        rw [sum]
        exact strip_path_compose30 prior last
  exact go u s ordered steps

theorem AC_strip_trace_path30 (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace)
    (tight : TightCriticalProfile30 trace) (layout : Fin 4)
    (source : stripTraceDigits30 trace blocks (AC_snapshotA30 trace) = stripSourceDigits30 layout)
    (target : stripTraceDigits30 trace blocks (AC_snapshotC30 trace) = stripTargetDigits30 layout) :
    StripPath30 layout (stripTraceCode30 trace blocks (AC_snapshotA30 trace))
      (stripTraceCode30 trace blocks (AC_snapshotC30 trace))
      (stripIntervalReward30 (stripTraceReward30 layout trace blocks) (AC_snapshotA30 trace) (AC_snapshotC30 trace)) := by
  apply strip_path_of_interval_steps30
  · exact (AC_snapshot_order30 trace blocks tight).le
  · exact AC_strip_single_step_path30 trace blocks tight layout source target

end HalvingLines
