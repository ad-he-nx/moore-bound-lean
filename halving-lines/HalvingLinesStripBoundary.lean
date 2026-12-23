module

public import HalvingLinesStripCounts

@[expose] public section


namespace HalvingLines
open AllowableHalfPeriod
set_option maxRecDepth 5000
set_option maxHeartbeats 700000

theorem AC_outer_swap_ranks30 (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace)
    (tight : TightCriticalProfile30 trace) (t : Fin 435)
    (start : AC_snapshotA30 trace ≤ t.castSucc) (finish : t.succ ≤ AC_snapshotC30 trace)
    (outer : 19 ≤ (trace.gate t).val) :
    ∃ a b : Fin 10, firstTenLabel trace a = swapEndpoint trace t false ∧
      firstTenLabel trace.mirror b = swapEndpoint trace t true := by
  have notBX := AC_no_third_color_swap30 trace blocks tight t start finish false
  have notBY := AC_no_third_color_swap30 trace blocks tight t start finish true
  have different : blocks.color (swapEndpoint trace t false) ≠ blocks.color (swapEndpoint trace t true) := by
    intro same
    have h := same_color_swaps_in_middle_third trace blocks (tight 9) t same
    omega
  have colors (x : Fin 30) (notB : blocks.color x ≠ 1) : blocks.color x = 0 ∨ blocks.color x = 2 := by
    have h := (blocks.color x).isLt
    rcases show (blocks.color x).val = 0 ∨ (blocks.color x).val = 2 from by
      have ne : (blocks.color x).val ≠ 1 := fun eq => notB (Fin.ext eq)
      omega with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
  rcases colors _ notBX with xA | xC
  · have yC : blocks.color (swapEndpoint trace t true) = 2 := by
      rcases colors _ notBY with yA | yC
      · exact (different (xA.trans yA.symm)).elim
      · exact yC
    obtain ⟨a, left⟩ := exists_firstTenLabel trace (swapEndpoint trace t false)
      (((colorLeftView30 trace blocks 0).leftmost _).mpr xA)
    obtain ⟨b, right⟩ := exists_firstTenLabel trace.mirror (swapEndpoint trace t true)
      (((colorLeftView30 trace blocks 2).leftmost _).mpr yC)
    exact ⟨a, b, left, right⟩
  · have yA : blocks.color (swapEndpoint trace t true) = 0 := by
      rcases colors _ notBY with yA | yC
      · exact yA
      · exact (different (xC.trans yC.symm)).elim
    obtain ⟨a, left⟩ := exists_firstTenLabel trace.mirror (swapEndpoint trace t false)
      (((colorLeftView30 trace blocks 2).leftmost _).mpr xC)
    obtain ⟨b, right⟩ := exists_firstTenLabel trace (swapEndpoint trace t true)
      (((colorLeftView30 trace blocks 0).leftmost _).mpr yA)
    have initial := (precedes_at_interval_of_swap trace 0 (Fin.last 435) t (Nat.zero_le _) t.isLt).1
    change trace.position (swapEndpoint trace t false) 0 < trace.position (swapEndpoint trace t true) 0 at initial
    rw [← left, ← right] at initial
    change (trace.position (firstTenLabel trace.mirror a) 0).val < (trace.position (firstTenLabel trace b) 0).val at initial
    rw [firstTen_C_initial_position30, firstTenLabel_position] at initial
    omega

theorem strip_boundary_trace_digits30 (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace)
    (t : Fin 435) (gate : (trace.gate t).val = 19) :
    stripTraceDigits30 trace blocks t.succ = Function.update (stripTraceDigits30 trace blocks t.castSucc) 9
      (stripLabelClass30 trace blocks (swapEndpoint trace t true)) := by
  have left : stripBandPosition30 9 = (trace.gate t).castSucc := Fin.ext (by change 10 + 9 = (trace.gate t).val; omega)
  funext q
  by_cases last : q = 9
  · subst q
    simp only [Function.update_self]
    change stripLabelClass30 trace blocks (trace.order t.succ (stripBandPosition30 9)) = _
    rw [left, trace.adjacent, Equiv.swap_apply_left]
    rfl
  · rw [Function.update_of_ne last]
    change stripLabelClass30 trace blocks (trace.order t.succ (stripBandPosition30 q)) =
      stripLabelClass30 trace blocks (trace.order t.castSucc (stripBandPosition30 q))
    have qlast : q.val ≠ 9 := fun h => last (Fin.ext h)
    have neL : stripBandPosition30 q ≠ (trace.gate t).castSucc := by
      intro eq
      have h := congrArg (fun p : Fin 30 => p.val) eq
      change 10 + q.val = (trace.gate t).val at h
      omega
    have neR : stripBandPosition30 q ≠ (trace.gate t).succ := by
      intro eq
      have h := congrArg (fun p : Fin 30 => p.val) eq
      change 10 + q.val = (trace.gate t).val + 1 at h
      have := q.isLt
      omega
    rw [trace.adjacent, Equiv.swap_apply_of_ne_of_ne neL neR]

theorem strip_boundary_phase_increment30 (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace)
    (t : Fin 435) (gate : (trace.gate t).val = 19) (a b : Fin 10)
    (left : firstTenLabel trace a = swapEndpoint trace t false)
    (right : firstTenLabel trace.mirror b = swapEndpoint trace t true) :
    (stripTracePhase30 trace blocks t.succ).val = (stripTracePhase30 trace blocks t.castSucc).val + 1 := by
  have atLast : stripTraceDigits30 trace blocks t.castSucc 9 = stripLabelClass30 trace blocks (swapEndpoint trace t false) := by
    change stripLabelClass30 trace blocks (trace.order t.castSucc (stripBandPosition30 9)) = _
    have pos : stripBandPosition30 9 = (trace.gate t).castSucc := Fin.ext (by change 10 + 9 = (trace.gate t).val; omega)
    rw [pos]
    rfl
  change stripDigitCountC30 (stripTraceDigits30 trace blocks t.succ) =
    stripDigitCountC30 (stripTraceDigits30 trace blocks t.castSucc) + 1
  rw [strip_boundary_trace_digits30 trace blocks t gate]
  apply strip_digit_count_update30
  · rw [atLast, ← left, strip_A_label_class30]
    have := Nat.min_le_right a.val 5
    omega
  · rw [← right, strip_C_label_class30]
    omega

theorem strip_boundary_rank_values30 (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace)
    (tight : TightCriticalProfile30 trace) (t : Fin 435)
    (start : AC_snapshotA30 trace ≤ t.castSucc) (finish : t.succ ≤ AC_snapshotC30 trace)
    (gate : (trace.gate t).val = 19) (a b : Fin 10)
    (left : firstTenLabel trace a = swapEndpoint trace t false)
    (right : firstTenLabel trace.mirror b = swapEndpoint trace t true) :
    a.val = 9 - (stripTracePhase30 trace blocks t.castSucc).val ∧
      b.val = (stripTracePhase30 trace blocks t.castSucc).val := by
  have beforeCounts := AC_strip_phase_counts30 trace blocks tight t.castSucc start
    ((show t.castSucc ≤ t.succ from Nat.le_succ _).trans finish)
  have afterCounts := AC_strip_phase_counts30 trace blocks tight t.succ
    (start.trans (Nat.le_succ _)) finish
  have increment := strip_boundary_phase_increment30 trace blocks t gate a b left right
  have near : trace.position (swapEndpoint trace t false) t.castSucc = (trace.gate t).castSucc := sidePosition_near trace false t
  have far : trace.position (swapEndpoint trace t true) t.castSucc = (trace.gate t).succ := sidePosition_far trace false t
  have aBefore := tight_band_exited_rank_count30 trace blocks tight 0 t.castSucc a
  have aAfter := tight_band_exited_rank_count30 trace blocks tight 0 t.succ a
  change 20 ≤ (trace.position (firstTenLabel trace a) t.castSucc).val ↔
    10 - (Finset.univ.filter fun r : Fin 10 => 20 ≤ (trace.position (firstTenLabel trace r) t.castSucc).val).card ≤ a.val at aBefore
  change 20 ≤ (trace.position (firstTenLabel trace a) t.succ).val ↔
    10 - (Finset.univ.filter fun r : Fin 10 => 20 ≤ (trace.position (firstTenLabel trace r) t.succ).val).card ≤ a.val at aAfter
  rw [← beforeCounts.2] at aBefore
  rw [← afterCounts.2] at aAfter
  have beforeA : ¬ 20 ≤ (trace.position (firstTenLabel trace a) t.castSucc).val := by
    rw [left, near]
    change ¬ 20 ≤ (trace.gate t).val
    omega
  have afterA : 20 ≤ (trace.position (firstTenLabel trace a) t.succ).val := by
    rw [left, position_step, near, Equiv.swap_apply_left]
    change 20 ≤ (trace.gate t).val + 1
    omega
  have aLow := not_iff_not.mpr aBefore |>.mp beforeA
  have aHigh := aAfter.mp afterA
  have cCount (j : Fin 436) :
      (Finset.univ.filter fun r : Fin 10 => 10 ≤ (trace.mirror.position (firstTenLabel trace.mirror r) j).val).card =
        (Finset.univ.filter fun r : Fin 10 => (trace.position (firstTenLabel trace.mirror r) j).val < 20).card := by
    congr 1
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mirror_position, Fin.val_rev]
    have := (trace.position (firstTenLabel trace.mirror r) j).isLt
    omega
  have bBefore := tight_band_entered_rank_count30 trace blocks tight 2 t.castSucc b
  have bAfter := tight_band_entered_rank_count30 trace blocks tight 2 t.succ b
  change 10 ≤ (trace.mirror.position (firstTenLabel trace.mirror b) t.castSucc).val ↔
    b.val < (Finset.univ.filter fun r : Fin 10 => 10 ≤ (trace.mirror.position (firstTenLabel trace.mirror r) t.castSucc).val).card at bBefore
  change 10 ≤ (trace.mirror.position (firstTenLabel trace.mirror b) t.succ).val ↔
    b.val < (Finset.univ.filter fun r : Fin 10 => 10 ≤ (trace.mirror.position (firstTenLabel trace.mirror r) t.succ).val).card at bAfter
  rw [cCount, ← beforeCounts.1] at bBefore
  rw [cCount, ← afterCounts.1] at bAfter
  have beforeB : ¬ 10 ≤ (trace.mirror.position (firstTenLabel trace.mirror b) t.castSucc).val := by
    rw [right, mirror_position, far, Fin.val_rev]
    simp only [Fin.val_succ]
    omega
  have afterB : 10 ≤ (trace.mirror.position (firstTenLabel trace.mirror b) t.succ).val := by
    rw [right, mirror_position, position_step, far, Equiv.swap_apply_right, Fin.val_rev]
    simp only [Fin.val_castSucc]
    omega
  have bHigh := not_iff_not.mpr bBefore |>.mp beforeB
  have bLow := bAfter.mp afterB
  have bound := (stripTracePhase30 trace blocks t.succ).isLt
  omega

theorem strip_boundary_pack_transition30 (layout : Fin 4) (k k' : Fin 11)
    (increment : k'.val = k.val + 1) (d : Fin 10 → Fin 12) (x : Fin 12)
    (outgoing : (d 9).val = if k.val < 5 then 5 else 9 - k.val)
    (incoming : x.val = if k.val < 5 then 6 + k.val else 11) :
    stripPredecessor30 layout (stripPack30 k' (Function.update d 9 x)) 9 = some (stripPack30 k d, 0) := by
  have oldK : k'.val - 1 = k.val := by omega
  have positive : 0 < k'.val := by omega
  have lastDigit : (stripPackWord30 (Function.update d 9 x) / 12 ^ 9) % 12 =
      if k.val < 5 then 6 + k.val else 11 := by
    have h := strip_word_digit30 (Function.update d 9 x) 9
    rw [show (9 : Fin 10).val = 9 from by decide] at h
    simpa only [Function.update_self, incoming] using h
  unfold stripPredecessor30
  simp only [strip_pack_word30, strip_pack_phase30, show ¬ (9 : ℕ) < 9 from by omega, ite_false,
    show (9 : ℕ) = 9 ∧ 0 < k'.val from ⟨rfl, positive⟩, ite_true, oldK, lastDigit]
  rw [← outgoing, strip_replace_last_word30]
  rfl

theorem strip_boundary_trace_transition30 (layout : Fin 4) (trace : AllowableHalfPeriod30)
    (blocks : ThreeBlockHalfPeriod30 trace) (tight : TightCriticalProfile30 trace)
    (t : Fin 435) (start : AC_snapshotA30 trace ≤ t.castSucc) (finish : t.succ ≤ AC_snapshotC30 trace)
    (gate : (trace.gate t).val = 19) :
    stripPredecessor30 layout (stripTraceCode30 trace blocks t.succ) 9 =
      some (stripTraceCode30 trace blocks t.castSucc, stripTraceReward30 layout trace blocks t) := by
  obtain ⟨a, b, left, right⟩ := AC_outer_swap_ranks30 trace blocks tight t start finish gate.ge
  have ranks := strip_boundary_rank_values30 trace blocks tight t start finish gate a b left right
  have increment := strip_boundary_phase_increment30 trace blocks t gate a b left right
  have atLast : stripTraceDigits30 trace blocks t.castSucc 9 = stripLabelClass30 trace blocks (swapEndpoint trace t false) := by
    change stripLabelClass30 trace blocks (trace.order t.castSucc (stripBandPosition30 9)) = _
    have pos : stripBandPosition30 9 = (trace.gate t).castSucc := Fin.ext (by change 10 + 9 = (trace.gate t).val; omega)
    rw [pos]
    rfl
  have reward : stripTraceReward30 layout trace blocks t = 0 := by
    unfold stripTraceReward30
    have ne : trace.gate t ≠ 14 := by
      intro eq
      have h := congrArg (fun p : Fin 29 => p.val) eq
      change (trace.gate t).val = 14 at h
      omega
    simp only [ne, false_and, ite_false]
  unfold stripTraceCode30
  rw [strip_boundary_trace_digits30 trace blocks t gate, reward]
  apply strip_boundary_pack_transition30 layout _ _ increment
  · rw [atLast, ← left, strip_A_label_class30, ranks.1]
    have bound := (stripTracePhase30 trace blocks t.succ).isLt
    split <;> omega
  · rw [← right, strip_C_label_class30, ranks.2]
    split <;> omega

end HalvingLines
