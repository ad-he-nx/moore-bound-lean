module

public import HalvingLinesFlankCycles

@[expose] public section


namespace HalvingLines
open AllowableHalfPeriod
set_option maxRecDepth 5000

/-- In the central part of the A-to-C handoff, every center occupant is
one of the six low A ranks or six low C ranks. The third color and all
higher ranks are excluded by the phase and entry/exit orders. -/
theorem AC_handoff_center_low_ranks30 (trace : AllowableHalfPeriod30)
    (blocks : ThreeBlockHalfPeriod30 trace) (tight : TightCriticalProfile30 trace)
    (j : Fin 436)
    (start : (entryStep30 trace blocks 2 0).succ ≤ j)
    (finish : j ≤ (entryStep30 trace blocks 2 6).castSucc)
    (x : Fin 30) (center : 13 ≤ (trace.position x j).val ∧ (trace.position x j).val < 17) :
    ∃ i : Fin 6, x = firstTenLabel trace (Fin.castLE (by decide) i) ∨
      x = firstTenLabel trace.mirror (Fin.castLE (by decide) i) := by
  have early := (low_handoff_steps30 trace blocks tight 2 0).1
  have late := (low_handoff_steps30 trace blocks tight 2 6).1
  change entryStep30 trace blocks 2 0 ∈ phaseGateSteps30 trace blocks 1 16 at early
  change entryStep30 trace blocks 2 6 ∈ phaseGateSteps30 trace blocks 1 16 at late
  have cutLo : (blocks.cut 1) ≤ j := by
    have h := (Finset.mem_filter.mp early).2.1
    change (blocks.cut 1).val ≤ (entryStep30 trace blocks 2 0).val at h
    change (entryStep30 trace blocks 2 0).val + 1 ≤ j.val at start
    change (blocks.cut 1).val ≤ j.val
    omega
  have cutHi : j ≤ blocks.cut 2 := by
    have h := (Finset.mem_filter.mp late).2.2.1
    change (entryStep30 trace blocks 2 6).val < (blocks.cut 2).val at h
    change j.val ≤ (entryStep30 trace blocks 2 6).val at finish
    change j.val ≤ (blocks.cut 2).val
    omega
  have notB : blocks.color x ≠ 1 := by
    intro own
    have loc := blocks.color_at_cut 1 (trace.position x (blocks.cut 1))
    rw [show trace.order (blocks.cut 1) (trace.position x (blocks.cut 1)) = x from
      (trace.order (blocks.cut 1)).apply_symm_apply x, own] at loc
    have table : ∀ p : Fin 30, cutRank 1 1 = blockOfPosition p → p.val < 10 := by decide +kernel
    have outer := table _ loc
    have idle := inactive_phase_fixes_position30 trace blocks tight 1 1 (by decide) (by decide)
      x own (Or.inl outer) j cutLo cutHi
    change trace.position x j = trace.position x (blocks.cut 1) at idle
    rw [idle] at center
    omega
  by_cases ownA : blocks.color x = 0
  · obtain ⟨r, rank⟩ := exists_firstTenLabel trace x
      (((colorLeftView30 trace blocks 0).leftmost x).mpr ownA)
    have small : r.val < 6 := by
      by_contra! high
      have matchTime := low_handoff_matching30 trace blocks tight 1 0
      change (firstTenCenterEntry30 trace.mirror 0).time = (firstTenCenterExit30 trace 6).time at matchTime
      have after : (firstTenCenterExit30 trace 6).time.succ ≤ j := by
        rw [← matchTime]
        exact start
      have order := (tight_center_entry_exit_order trace blocks tight 0).2
      have earlier : (firstTenCenterExit30 trace r).time ≤ (firstTenCenterExit30 trace 6).time :=
        order.antitone high
      have outside := (firstTenCenterExit30 trace r).after j
        ((show (firstTenCenterExit30 trace r).time.succ ≤ (firstTenCenterExit30 trace 6).time.succ from Fin.succ_le_succ_iff.mpr earlier).trans after)
      rw [rank] at outside
      omega
    exact ⟨⟨r.val, small⟩, Or.inl rank.symm⟩
  · have ownC : blocks.color x = 2 := by
      have table : ∀ c : Color, c ≠ 0 → c ≠ 1 → c = 2 := by decide +kernel
      exact table _ ownA notB
    obtain ⟨r, rank⟩ := exists_firstTenLabel trace.mirror x
      (((colorLeftView30 trace blocks 2).leftmost x).mpr ownC)
    have small : r.val < 6 := by
      by_contra! high
      have order := (tight_center_entry_exit_order trace blocks tight 2).1
      have later : (firstTenCenterEntry30 trace.mirror 6).time ≤ (firstTenCenterEntry30 trace.mirror r).time :=
        order.monotone high
      have before : j ≤ (firstTenCenterEntry30 trace.mirror r).time.castSucc :=
        finish.trans later
      have outside := (firstTenCenterEntry30 trace.mirror r).before j before
      rw [rank, mirror_position, Fin.val_rev] at outside
      omega
    exact ⟨⟨r.val, small⟩, Or.inr rank.symm⟩

/-- Between consecutive low-rank entries, the center uses at most seven
specific labels: the A ranks below the complementary exit rank and the
C ranks which have already entered. -/
theorem AC_handoff_between_entries30 (trace : AllowableHalfPeriod30)
    (blocks : ThreeBlockHalfPeriod30 trace) (tight : TightCriticalProfile30 trace)
    (i : Fin 6) (j : Fin 436)
    (start : (entryStep30 trace blocks 2 (Fin.castLE (by decide) i)).succ ≤ j)
    (finish : j ≤ (entryStep30 trace blocks 2 ⟨i.val + 1, by have := i.isLt; omega⟩).castSucc)
    (x : Fin 30) (center : 13 ≤ (trace.position x j).val ∧ (trace.position x j).val < 17) :
    ∃ r : Fin 6,
      (r.val < 6 - i.val ∧ x = firstTenLabel trace (Fin.castLE (by decide) r)) ∨
      (r.val ≤ i.val ∧ x = firstTenLabel trace.mirror (Fin.castLE (by decide) r)) := by
  let a : Fin 7 := Fin.castLE (by decide) i
  let b : Fin 7 := ⟨i.val + 1, by have := i.isLt; omega⟩
  have order := (low_handoff_order30 trace blocks tight 2).1
  have lo : (entryStep30 trace blocks 2 0).succ ≤ j :=
    (Fin.succ_le_succ_iff.mpr (order.monotone (Fin.zero_le a))).trans start
  have hi : j ≤ (entryStep30 trace blocks 2 6).castSucc :=
    finish.trans (order.monotone (Fin.le_last b))
  obtain ⟨r, ownA | ownC⟩ := AC_handoff_center_low_ranks30 trace blocks tight j lo hi x center
  · have small : r.val < 6 - i.val := by
      by_contra! high
      have matchTime := low_handoff_matching30 trace blocks tight 1 a
      change (firstTenCenterEntry30 trace.mirror (lowRank30 a)).time =
        (firstTenCenterExit30 trace (lowRank30 a.rev)).time at matchTime
      have after : (firstTenCenterExit30 trace (lowRank30 a.rev)).time.succ ≤ j := by
        rw [← matchTime]
        exact start
      have ranks : lowRank30 a.rev ≤ (Fin.castLE (by decide) r : Fin 10) := by
        change a.rev.val ≤ r.val
        rw [Fin.val_rev]
        change 7 - (i.val + 1) ≤ r.val
        omega
      have earlier := (tight_center_entry_exit_order trace blocks tight 0).2.antitone ranks
      have outside := (firstTenCenterExit30 trace (Fin.castLE (by decide) r)).after j
        ((Fin.succ_le_succ_iff.mpr earlier).trans after)
      rw [← ownA] at outside
      omega
    exact ⟨r, Or.inl ⟨small, ownA⟩⟩
  · have small : r.val ≤ i.val := by
      by_contra! high
      have ranks : lowRank30 b ≤ (Fin.castLE (by decide) r : Fin 10) := high
      have later := (tight_center_entry_exit_order trace blocks tight 2).1.monotone ranks
      have before : j ≤ (firstTenCenterEntry30 trace.mirror (Fin.castLE (by decide) r)).time.castSucc :=
        finish.trans later
      have outside := (firstTenCenterEntry30 trace.mirror (Fin.castLE (by decide) r)).before j before
      rw [← ownC, mirror_position, Fin.val_rev] at outside
      omega
    exact ⟨r, Or.inr ⟨small, ownC⟩⟩

end HalvingLines
