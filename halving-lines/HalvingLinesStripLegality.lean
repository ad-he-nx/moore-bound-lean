module

public import HalvingLinesStripTransitions

@[expose] public section


namespace HalvingLines
open AllowableHalfPeriod
set_option maxRecDepth 5000
set_option maxHeartbeats 700000

theorem strip_source_pair_table30 (layout : Fin 4) (i j : Fin 10)
    (ordered : i < j)
    (descending : (stripSourceDigits30 layout j).val < (stripSourceDigits30 layout i).val) :
    ((stripSourceDigits30 layout i).val < 5 ∧ (stripSourceDigits30 layout j).val < 5 ∧
      stripLowPair30 layout (stripSourceDigits30 layout i).val (stripSourceDigits30 layout j).val = true) ∨
      stripHighPair30 layout (stripSourceDigits30 layout i).val (stripSourceDigits30 layout j).val = true := by
  revert layout i j
  decide +kernel

theorem strip_target_pair_table30 (layout : Fin 4) (i j : Fin 10)
    (ordered : j < i)
    (ascending : (stripTargetDigits30 layout i).val < (stripTargetDigits30 layout j).val) :
    ((stripTargetDigits30 layout i).val < 11 ∧ (stripTargetDigits30 layout j).val < 11 ∧
      stripLowPair30 layout (stripTargetDigits30 layout i).val (stripTargetDigits30 layout j).val = true) ∨
      stripHighPair30 layout (stripTargetDigits30 layout i).val (stripTargetDigits30 layout j).val = true := by
  revert layout i j
  decide +kernel

theorem strip_class_at_position30 (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace)
    (j : Fin 436) (d : Fin 10 → Fin 12) (digits : stripTraceDigits30 trace blocks j = d)
    (x : Fin 30) (lower : 10 ≤ (trace.position x j).val) (upper : (trace.position x j).val < 20) :
    ∃ p : Fin 10, stripBandPosition30 p = trace.position x j ∧ stripLabelClass30 trace blocks x = d p := by
  let p : Fin 10 := ⟨(trace.position x j).val - 10, by omega⟩
  have pos : stripBandPosition30 p = trace.position x j := Fin.ext (by
    change 10 + ((trace.position x j).val - 10) = (trace.position x j).val
    omega)
  refine ⟨p, pos, ?_⟩
  have h := congrFun digits p
  change stripLabelClass30 trace blocks (trace.order j (stripBandPosition30 p)) = d p at h
  rw [pos] at h
  simpa only [position, Equiv.apply_symm_apply] using h

theorem firstTen_C_initial_position30 (trace : AllowableHalfPeriod30) (a : Fin 10) :
    (trace.position (firstTenLabel trace.mirror a) 0).val = 20 + a.val := by
  have h := firstTenLabel_position trace.mirror a
  rw [mirror_position, Fin.val_rev] at h
  have := (trace.position (firstTenLabel trace.mirror a) 0).isLt
  have := a.isLt
  omega

theorem strip_A_internal_legal30 (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace)
    (tight : TightCriticalProfile30 trace) (layout : Fin 4)
    (digits : stripTraceDigits30 trace blocks (AC_snapshotA30 trace) = stripSourceDigits30 layout)
    (t : Fin 435) (p : Fin 9) (gate : (trace.gate t).val = 10 + p.val)
    (start : AC_snapshotA30 trace ≤ t.castSucc) (a b : Fin 10)
    (left : firstTenLabel trace a = swapEndpoint trace t false)
    (right : firstTenLabel trace b = swapEndpoint trace t true)
    (different : min a.val 5 ≠ min b.val 5) :
    stripLegalSwap30 layout (stripLabelClass30 trace blocks (swapEndpoint trace t false)).val
      (stripLabelClass30 trace blocks (swapEndpoint trace t true)).val p.val = true := by
  have initial := (precedes_at_interval_of_swap trace 0 (Fin.last 435) t (Nat.zero_le _) t.isLt).1
  change trace.position (swapEndpoint trace t false) 0 < trace.position (swapEndpoint trace t true) 0 at initial
  rw [← left, ← right] at initial
  have ba : b < a := by
    change (trace.position (firstTenLabel trace a) 0).val < (trace.position (firstTenLabel trace b) 0).val at initial
    rw [firstTenLabel_position, firstTenLabel_position] at initial
    have := a.isLt
    change b.val < a.val
    omega
  have atStart := (precedes_at_interval_of_swap trace (AC_snapshotA30 trace) (Fin.last 435) t start t.isLt).1
  change trace.position (swapEndpoint trace t false) (AC_snapshotA30 trace) <
    trace.position (swapEndpoint trace t true) (AC_snapshotA30 trace) at atStart
  rw [← left, ← right] at atStart
  have presentA := tight_color_present_at_top_entry trace blocks tight 0 a
  have presentB := tight_color_present_at_top_entry trace blocks tight 0 b
  obtain ⟨i, ipos, iclass⟩ := strip_class_at_position30 trace blocks _ _ digits (firstTenLabel trace a) presentA.1 presentA.2
  obtain ⟨j, jpos, jclass⟩ := strip_class_at_position30 trace blocks _ _ digits (firstTenLabel trace b) presentB.1 presentB.2
  have ij : i < j := by
    rw [← ipos, ← jpos] at atStart
    change 10 + i.val < 10 + j.val at atStart
    change i.val < j.val
    omega
  have ia := congrArg (fun x : Fin 12 => x.val) iclass
  have jb := congrArg (fun x : Fin 12 => x.val) jclass
  rw [strip_A_label_class30] at ia jb
  have descending : (stripSourceDigits30 layout j).val < (stripSourceDigits30 layout i).val := by
    change b.val < a.val at ba
    omega
  have pair : trace.swappedPair t = {firstTenLabel trace a, firstTenLabel trace b} := by
    rw [left, right]
    rfl
  rw [← left, ← right, strip_A_label_class30, strip_A_label_class30]
  unfold stripLegalSwap30
  rw [show decide (p.val < 9) = true from decide_eq_true p.isLt]
  rcases strip_source_pair_table30 layout i j ij descending with low | high
  · have aLow : a.val ≤ 6 := by omega
    have band := low_pair_center trace blocks tight 0 a b ba aLow t pair
    change 13 ≤ gateSmallerSide (trace.gate t) at band
    unfold gateSmallerSide at band
    have range : 3 ≤ p.val ∧ p.val ≤ 5 := by omega
    simp only [← ia, ← jb] at low
    simp [low.2.2, range.1, range.2]
  · simp only [← ia, ← jb] at high
    simp [high]

theorem strip_C_internal_legal30 (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace)
    (tight : TightCriticalProfile30 trace) (layout : Fin 4)
    (digits : stripTraceDigits30 trace blocks (AC_snapshotC30 trace) = stripTargetDigits30 layout)
    (t : Fin 435) (p : Fin 9) (gate : (trace.gate t).val = 10 + p.val)
    (finish : t.succ ≤ AC_snapshotC30 trace) (a b : Fin 10)
    (left : firstTenLabel trace.mirror a = swapEndpoint trace t false)
    (right : firstTenLabel trace.mirror b = swapEndpoint trace t true)
    (different : min a.val 5 ≠ min b.val 5) :
    stripLegalSwap30 layout (stripLabelClass30 trace blocks (swapEndpoint trace t false)).val
      (stripLabelClass30 trace blocks (swapEndpoint trace t true)).val p.val = true := by
  have initial := (precedes_at_interval_of_swap trace 0 (Fin.last 435) t (Nat.zero_le _) t.isLt).1
  change trace.position (swapEndpoint trace t false) 0 < trace.position (swapEndpoint trace t true) 0 at initial
  rw [← left, ← right] at initial
  have ab : a < b := by
    change (trace.position (firstTenLabel trace.mirror a) 0).val < (trace.position (firstTenLabel trace.mirror b) 0).val at initial
    rw [firstTen_C_initial_position30, firstTen_C_initial_position30] at initial
    change a.val < b.val
    omega
  have atEnd := (precedes_at_interval_of_swap trace 0 (AC_snapshotC30 trace) t (Nat.zero_le _) finish).2
  change ¬ trace.position (swapEndpoint trace t false) (AC_snapshotC30 trace) <
    trace.position (swapEndpoint trace t true) (AC_snapshotC30 trace) at atEnd
  rw [← left, ← right] at atEnd
  have distinct := (firstTenLabel_injective trace.mirror).ne (ne_of_lt ab)
  have posNe := ((trace.order (AC_snapshotC30 trace)).symm.injective.ne distinct)
  have presentA := AC_C_middle_at_last_snapshot30 trace blocks tight a
  have presentB := AC_C_middle_at_last_snapshot30 trace blocks tight b
  obtain ⟨i, ipos, iclass⟩ := strip_class_at_position30 trace blocks _ _ digits (firstTenLabel trace.mirror a) presentA.1 presentA.2
  obtain ⟨j, jpos, jclass⟩ := strip_class_at_position30 trace blocks _ _ digits (firstTenLabel trace.mirror b) presentB.1 presentB.2
  have ji : j < i := by
    change trace.position (firstTenLabel trace.mirror a) (AC_snapshotC30 trace) ≠
      trace.position (firstTenLabel trace.mirror b) (AC_snapshotC30 trace) at posNe
    rw [← ipos, ← jpos] at atEnd posNe
    have ne : i ≠ j := fun eq => posNe (congrArg stripBandPosition30 eq)
    change ¬ 10 + i.val < 10 + j.val at atEnd
    have n := Fin.val_ne_iff.mpr ne
    change j.val < i.val
    omega
  have ia := congrArg (fun x : Fin 12 => x.val) iclass
  have jb := congrArg (fun x : Fin 12 => x.val) jclass
  rw [strip_C_label_class30] at ia jb
  have ascending : (stripTargetDigits30 layout i).val < (stripTargetDigits30 layout j).val := by
    change a.val < b.val at ab
    omega
  have pair : trace.mirror.swappedPair t = {firstTenLabel trace.mirror b, firstTenLabel trace.mirror a} := by
    rw [mirror_pair, left, right, Finset.pair_comm]
    rfl
  rw [← left, ← right, strip_C_label_class30, strip_C_label_class30]
  unfold stripLegalSwap30
  rw [show decide (p.val < 9) = true from decide_eq_true p.isLt]
  rcases strip_target_pair_table30 layout i j ji ascending with low | high
  · have bLow : b.val ≤ 6 := by omega
    have band := low_pair_center trace blocks tight 2 b a ab bLow t pair
    change 13 ≤ gateSmallerSide (trace.mirror.gate t) at band
    rw [mirror_gateSmallerSide] at band
    unfold gateSmallerSide at band
    have range : 3 ≤ p.val ∧ p.val ≤ 5 := by omega
    simp only [← ia, ← jb] at low
    simp [low.2.2, range.1, range.2]
  · simp only [← ia, ← jb] at high
    simp [high]

theorem strip_internal_classes_legal30 (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace)
    (tight : TightCriticalProfile30 trace) (layout : Fin 4)
    (source : stripTraceDigits30 trace blocks (AC_snapshotA30 trace) = stripSourceDigits30 layout)
    (target : stripTraceDigits30 trace blocks (AC_snapshotC30 trace) = stripTargetDigits30 layout)
    (t : Fin 435) (p : Fin 9) (gate : (trace.gate t).val = 10 + p.val)
    (start : AC_snapshotA30 trace ≤ t.castSucc) (finish : t.succ ≤ AC_snapshotC30 trace) :
    stripLabelClass30 trace blocks (swapEndpoint trace t false) = stripLabelClass30 trace blocks (swapEndpoint trace t true) ∨
      stripLegalSwap30 layout (stripLabelClass30 trace blocks (swapEndpoint trace t false)).val
        (stripLabelClass30 trace blocks (swapEndpoint trace t true)).val p.val = true := by
  by_cases same : stripLabelClass30 trace blocks (swapEndpoint trace t false) = stripLabelClass30 trace blocks (swapEndpoint trace t true)
  · exact Or.inl same
  right
  have notBX := AC_no_third_color_swap30 trace blocks tight t start finish false
  have notBY := AC_no_third_color_swap30 trace blocks tight t start finish true
  have colors (x : Fin 30) (notB : blocks.color x ≠ 1) : blocks.color x = 0 ∨ blocks.color x = 2 := by
    have h := (blocks.color x).isLt
    rcases show (blocks.color x).val = 0 ∨ (blocks.color x).val = 2 from by
      have ne : (blocks.color x).val ≠ 1 := fun eq => notB (Fin.ext eq)
      omega with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
  rcases colors _ notBX with xA | xC
  · obtain ⟨a, left⟩ := exists_firstTenLabel trace (swapEndpoint trace t false)
      (((colorLeftView30 trace blocks 0).leftmost _).mpr xA)
    rcases colors _ notBY with yA | yC
    · obtain ⟨b, right⟩ := exists_firstTenLabel trace (swapEndpoint trace t true)
        (((colorLeftView30 trace blocks 0).leftmost _).mpr yA)
      apply strip_A_internal_legal30 trace blocks tight layout source t p gate start a b left right
      intro eq
      apply same
      apply Fin.ext
      rw [← left, ← right, strip_A_label_class30, strip_A_label_class30, eq]
    · obtain ⟨b, right⟩ := exists_firstTenLabel trace.mirror (swapEndpoint trace t true)
        (((colorLeftView30 trace blocks 2).leftmost _).mpr yC)
      rw [← left, ← right, strip_A_label_class30, strip_C_label_class30]
      have ha := Nat.min_le_right a.val 5
      have hb := Nat.min_le_right b.val 5
      simp [stripLegalSwap30, stripForeignPair30, p.isLt, show min a.val 5 < 6 from by omega,
        show 6 + min b.val 5 < 12 from by omega]
  · obtain ⟨a, left⟩ := exists_firstTenLabel trace.mirror (swapEndpoint trace t false)
      (((colorLeftView30 trace blocks 2).leftmost _).mpr xC)
    rcases colors _ notBY with yA | yC
    · obtain ⟨b, right⟩ := exists_firstTenLabel trace (swapEndpoint trace t true)
        (((colorLeftView30 trace blocks 0).leftmost _).mpr yA)
      have initial := (precedes_at_interval_of_swap trace 0 (Fin.last 435) t (Nat.zero_le _) t.isLt).1
      change trace.position (swapEndpoint trace t false) 0 < trace.position (swapEndpoint trace t true) 0 at initial
      rw [← left, ← right] at initial
      change (trace.position (firstTenLabel trace.mirror a) 0).val < (trace.position (firstTenLabel trace b) 0).val at initial
      rw [firstTen_C_initial_position30, firstTenLabel_position] at initial
      omega
    · obtain ⟨b, right⟩ := exists_firstTenLabel trace.mirror (swapEndpoint trace t true)
        (((colorLeftView30 trace blocks 2).leftmost _).mpr yC)
      apply strip_C_internal_legal30 trace blocks tight layout target t p gate finish a b left right
      intro eq
      apply same
      apply Fin.ext
      rw [← left, ← right, strip_C_label_class30, strip_C_label_class30, eq]

theorem strip_low_pair_irreflexive30 (layout : Fin 4) (a : Fin 12) : stripLowPair30 layout a.val a.val = false := by
  revert layout a
  decide +kernel

theorem strip_swap_equal_digits30 (d : Fin 10 → Fin 12) (p : Fin 9) (same : d p.castSucc = d p.succ) :
    stripSwapDigits30 d p = d := by
  funext q
  by_cases left : q = p.castSucc
  · subst q
    simpa only [stripSwapDigits30, Equiv.swap_apply_left] using same.symm
  by_cases right : q = p.succ
  · subst q
    simpa only [stripSwapDigits30, Equiv.swap_apply_right] using same
  simp only [stripSwapDigits30, Equiv.swap_apply_of_ne_of_ne left right]

theorem strip_internal_equal_stutters30 (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace)
    (layout : Fin 4) (t : Fin 435) (p : Fin 9) (gate : (trace.gate t).val = 10 + p.val)
    (same : stripLabelClass30 trace blocks (swapEndpoint trace t false) = stripLabelClass30 trace blocks (swapEndpoint trace t true)) :
    stripTraceCode30 trace blocks t.succ = stripTraceCode30 trace blocks t.castSucc ∧
      stripTraceReward30 layout trace blocks t = 0 := by
  constructor
  · unfold stripTraceCode30
    rw [strip_internal_trace_phase30 trace blocks t p gate, strip_internal_trace_digits30 trace blocks t p gate]
    rw [strip_swap_equal_digits30]
    obtain ⟨left, right⟩ := strip_internal_endpoint_classes30 trace blocks t p gate
    rw [left, right, same]
  · unfold stripTraceReward30
    rw [same, strip_low_pair_irreflexive30]
    simp

end HalvingLines
