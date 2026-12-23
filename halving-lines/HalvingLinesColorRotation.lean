module

public import HalvingLinesPrefixTransport

@[expose] public section


namespace HalvingLines
open AllowableHalfPeriod

set_option maxRecDepth 5000

def rotateColor30 (c : Color) : Color := c + 2

theorem cut2_active30 (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace) :
    (blocks.cut 2).val < 435 := by
  by_contra! late
  have last : blocks.cut 2 = blocks.cut 3 := by
    rw [blocks.last_cut]
    apply Fin.ext
    have := (blocks.cut 2).isLt
    change (blocks.cut 2).val = 435
    omega
  have before := blocks.color_at_cut 2 0
  have after := blocks.color_at_cut 3 0
  rw [last] at before
  have table : ∀ c : Color, cutRank 2 c = 0 → cutRank 3 c = 0 → False := by decide +kernel
  exact table _ before after

def colorRotationStep30 (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace) : Fin 435 :=
  ⟨(blocks.cut 2).val, cut2_active30 trace blocks⟩

def rotateBlocks30 (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace) :
    ThreeBlockHalfPeriod30 (trace.shift (colorRotationStep30 trace blocks)) := by
  let s := colorRotationStep30 trace blocks
  let V := trace.shift s
  let cut (p : Fin 4) : Fin 436 :=
    if p = 0 then 0 else if p = 1 then ⟨435 - s.val, by omega⟩
    else if p = 2 then ⟨435 + (blocks.cut 1).val - s.val, by
      have mono := blocks.cut_mono (by decide : (1 : Fin 4) ≤ 2)
      change (blocks.cut 1).val ≤ s.val at mono
      omega⟩ else Fin.last 435
  have mono12 : (blocks.cut 1).val ≤ s.val := blocks.cut_mono (by decide : (1 : Fin 4) ≤ 2)
  have finalBound := s.isLt
  have table : ∀ c : Color,
      cutRank 0 (rotateColor30 c) = cutRank 2 c ∧
      cutRank 1 (rotateColor30 c) = cutRank 3 c ∧
      cutRank 2 (rotateColor30 c) = (cutRank 1 c).rev := by decide +kernel
  have revBlock (i : Fin 30) : blockOfPosition i.rev = (blockOfPosition i).rev := by revert i; decide +kernel
  refine ⟨fun x => rotateColor30 (blocks.color x), cut, ?_, rfl, rfl, ?_⟩
  · apply Fin.monotone_iff_le_succ.mpr
    intro j
    fin_cases j
    · exact Fin.zero_le _
    · change 435 - s.val ≤ 435 + (blocks.cut 1).val - s.val
      omega
    · change 435 + (blocks.cut 1).val - s.val ≤ 435
      omega
  · intro p i
    fin_cases p
    · change cutRank 0 (rotateColor30 (blocks.color (V.order 0 i))) = _
      rw [show V.order 0 = trace.order (blocks.cut 2) from shift_initial trace s]
      rw [(table _).1]
      exact blocks.color_at_cut 2 i
    · let j : Fin 436 := ⟨435 - s.val, by omega⟩
      have sum : s.val + j.val = 435 := by change s.val + (435 - s.val) = 435; omega
      have order := shift_order_before trace s j sum.le
      have t : (⟨s.val + j.val, by omega⟩ : Fin 436) = blocks.cut 3 := by rw [blocks.last_cut]; exact Fin.ext sum
      rw [t] at order
      change cutRank 1 (rotateColor30 (blocks.color (V.order j i))) = _
      rw [order, (table _).2.1]
      exact blocks.color_at_cut 3 i
    · let j : Fin 436 := ⟨435 + (blocks.cut 1).val - s.val, by omega⟩
      have sum : s.val + j.val = 435 + (blocks.cut 1).val := by
        change s.val + (435 + (blocks.cut 1).val - s.val) = _
        omega
      have order := shift_order_after trace s j (by omega)
      have t : (⟨s.val + j.val - 435, by omega⟩ : Fin 436) = blocks.cut 1 := Fin.ext (by change s.val + j.val - 435 = (blocks.cut 1).val; omega)
      rw [t] at order
      change cutRank 2 (rotateColor30 (blocks.color (V.order j i))) = _
      rw [order]
      change cutRank 2 (rotateColor30 (blocks.color (trace.order (blocks.cut 1) i.rev))) = _
      rw [(table _).2.2, blocks.color_at_cut, revBlock, Fin.rev_rev]
    · change cutRank 3 (rotateColor30 (blocks.color (V.order (Fin.last 435) i))) = _
      rw [V.reversal, show V.order 0 = trace.order (blocks.cut 2) from shift_initial trace s]
      change (rotateColor30 (blocks.color (trace.order (blocks.cut 2) i.rev))).rev = _
      rw [show rotateColor30 (blocks.color (trace.order (blocks.cut 2) i.rev)) =
        cutRank 2 (blocks.color (trace.order (blocks.cut 2) i.rev)) from (table _).1,
        blocks.color_at_cut, revBlock, Fin.rev_rev]

theorem rotateBlocks30_color (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace) :
    (rotateBlocks30 trace blocks).color = fun x => rotateColor30 (blocks.color x) := rfl

theorem rotated_tight_profile30 (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace)
    (tight : TightCriticalProfile30 trace) :
    TightCriticalProfile30 (trace.shift (colorRotationStep30 trace blocks)) := by
  intro k
  rw [shift_criticalGateCount]
  exact tight k

theorem inactive_phase_fixes_position30 (trace : AllowableHalfPeriod30)
    (blocks : ThreeBlockHalfPeriod30 trace) (tight : TightCriticalProfile30 trace)
    (p : Fin 3) (c : Color) (leftInactive : c ≠ phaseLeft p) (rightInactive : c ≠ phaseRight p)
    (x : Fin 30) (color : blocks.color x = c)
    (outer : (trace.position x (blocks.cut p.castSucc)).val < 10 ∨
      20 ≤ (trace.position x (blocks.cut p.castSucc)).val)
    (j : Fin 436) (start : (blocks.cut p.castSucc) ≤ j) (finish : j ≤ blocks.cut p.succ) :
    trace.position x j = trace.position x (blocks.cut p.castSucc) := by
  by_contra changes
  obtain ⟨t, begin, end', prior, hit⟩ := exists_transition_between30
    (fun k => trace.position x k ≠ trace.position x (blocks.cut p.castSucc))
      (blocks.cut p.castSucc) j start (by simp) changes
  have before : trace.position x t.castSucc = trace.position x (blocks.cut p.castSucc) :=
    not_not.mp (prior _ begin le_rfl)
  have moved : x ∈ trace.swappedPair t := by
    by_contra off
    exact hit ((position_step_unchanged trace t x off).trans before)
  have tEnd : t.val < (blocks.cut p.succ).val :=
    lt_of_lt_of_le (Nat.lt_succ_self t.val) (end'.trans finish)
  have colors : blocks.color (swapEndpoint trace t false) = blocks.color (swapEndpoint trace t true) := by
    by_contra different
    have active := threeBlock_swap_direction trace blocks p t begin tEnd different
    rcases Finset.mem_insert.mp moved with eq | eq
    · exact leftInactive (color.symm.trans ((congrArg blocks.color eq).trans active.1))
    · exact rightInactive (color.symm.trans ((congrArg blocks.color (Finset.mem_singleton.mp eq)).trans active.2))
  have mid := same_color_swaps_in_middle_third trace blocks (tight (9 : Fin 13)) t colors
  have loc : 10 ≤ (trace.position x t.castSucc).val ∧ (trace.position x t.castSucc).val < 20 := by
    rcases Finset.mem_insert.mp moved with eq | eq
    · have atPos : trace.position x t.castSucc = (trace.gate t).castSucc := (trace.order t.castSucc).symm_apply_eq.mpr eq
      rw [atPos]
      exact ⟨mid.1, lt_trans mid.2 (by decide)⟩
    · have atPos : trace.position x t.castSucc = (trace.gate t).succ :=
        (trace.order t.castSucc).symm_apply_eq.mpr (Finset.mem_singleton.mp eq)
      rw [atPos]
      change 10 ≤ (trace.gate t).val + 1 ∧ (trace.gate t).val + 1 < 20
      omega
  rw [before] at loc
  omega

private theorem shift_gate_before30 (trace : AllowableHalfPeriod30) (s t : Fin 435)
    (h : s.val + t.val < 435) : (trace.shift s).gate t = trace.gate (shiftedStep s t) := by
  change (if s.val + t.val < 435 then trace.gate (shiftedStep s t) else
    (trace.gate (shiftedStep s t)).rev) = _
  rw [ite_eq_left h]

/-- Starting later in an idle prefix preserves each first-block rank and
its position at the highest rank's entry snapshot. -/
theorem idle_shift_snapshot30 (V : AllowableHalfPeriod30) (s : Fin 435)
    (labels : ∀ i : Fin 10, firstTenLabel (V.shift s) i = firstTenLabel V i) :
    ∀ i : Fin 10,
      (V.shift s).position (firstTenLabel (V.shift s) i)
        (firstTenCenterEntry30 (V.shift s) 9).time.succ =
      V.position (firstTenLabel V i) (firstTenCenterEntry30 V 9).time.succ := by
  let x := firstTenLabel V 9
  let old := firstTenCenterEntry30 V 9
  let new := firstTenCenterEntry30 (V.shift s) 9
  have topAt : V.position x s.castSucc = 0 := by
    have h := labels 9
    change (V.shift s).order 0 0 = V.order 0 0 at h
    rw [shift_initial] at h
    apply (V.order s.castSucc).symm_apply_eq.mpr
    exact h.symm
  have mono := first_position_monotone V x (firstTenLabel_top V).symm
  have before : s ≤ old.time := by
    by_contra! late
    have le : old.time.succ ≤ s.castSucc := Nat.succ_le_of_lt late
    have higher := mono le
    change (V.position x old.time.succ).val ≤ (V.position x s.castSucc).val at higher
    have atLeast : 13 ≤ (V.position x old.time.succ).val := old.after
    rw [topAt] at higher
    change (V.position x old.time.succ).val ≤ 0 at higher
    omega
  let t : Fin 435 := ⟨old.time.val - s.val, by have := old.time.isLt; omega⟩
  have add : s.val + t.val = old.time.val := by change s.val + (old.time.val - s.val) = _; exact Nat.add_sub_of_le before
  have active : s.val + t.val < 435 := by rw [add]; exact old.time.isLt
  have stepEq : shiftedStep s t = old.time := by
    apply Fin.ext
    change (s.val + t.val) % 435 = old.time.val
    rw [Nat.mod_eq_of_lt active, add]
  have pairEq : (V.shift s).swappedPair t = V.swappedPair old.time := by rw [shift_pair, stepEq]
  have oldGate : V.gate old.time = 12 := by
    have h := (exit_gate V false x old.time 13 (old.before _ le_rfl) old.after).2
    apply Fin.ext
    change (V.gate old.time).val + 1 = 13 at h
    change (V.gate old.time).val = 12
    omega
  have newGate : (V.shift s).gate new.time = 12 := by
    have h := (exit_gate (V.shift s) false (firstTenLabel (V.shift s) 9) new.time 13
      (new.before _ le_rfl) new.after).2
    apply Fin.ext
    change ((V.shift s).gate new.time).val + 1 = 13 at h
    change ((V.shift s).gate new.time).val = 12
    omega
  have gateT : (V.shift s).gate t = 12 := by rw [shift_gate_before30 V s t active, stepEq, oldGate]
  have oldHit : x ∈ V.swappedPair old.time := by
    have h := (position_before_of_right_crossing V x old.time 13 (old.before _ le_rfl) old.after).2.2
    rw [h, side_pair_eq V false old.time]
    exact Finset.mem_insert_self _ _
  have newHit : x ∈ (V.shift s).swappedPair new.time := by
    have h := (position_before_of_right_crossing (V.shift s) (firstTenLabel (V.shift s) 9)
      new.time 13 (new.before _ le_rfl) new.after).2.2
    have hx : x = swapEndpoint (V.shift s) new.time false := (labels 9).symm.trans h
    rw [hx, side_pair_eq (V.shift s) false new.time]
    exact Finset.mem_insert_self _ _
  have first : (V.shift s).order 0 0 = x := (labels 9)
  have atT : x ∈ (V.shift s).swappedPair t := by rw [pairEq]; exact oldHit
  have same : new.time = t := first_incident_gate_injective (V.shift s) x first newHit
    atT (newGate.trans gateT.symm)
  intro i
  rw [same, labels i]
  have order := shift_order_before V s t.succ (by
    change s.val + (t.val + 1) ≤ 435
    rw [← Nat.add_assoc, add]
    exact Nat.succ_le_of_lt old.time.isLt)
  have cast : (⟨s.val + t.succ.val, by change s.val + (t.val + 1) < 436; have := old.time.isLt; omega⟩ : Fin 436) = old.time.succ := Fin.ext (by
    change s.val + (t.val + 1) = old.time.val + 1
    omega)
  unfold position
  rw [order, cast]

private theorem trace_ext30 (A B : AllowableHalfPeriod30)
    (orders : A.order = B.order) (gates : A.gate = B.gate) : A = B := by
  cases A
  cases B
  cases orders
  cases gates
  rfl

private theorem initial_gate_ext30 (A B : AllowableHalfPeriod30)
    (start : A.order 0 = B.order 0) (gates : A.gate = B.gate) : A = B := by
  apply trace_ext30 A B _ gates
  funext j
  apply Equiv.ext
  induction j using Fin.induction with
  | zero => intro k; exact congrArg (fun e : Equiv.Perm (Fin 30) => e k) start
  | succ j ih =>
    intro k
    rw [A.adjacent, B.adjacent, congrFun gates j]
    exact ih _

private theorem shift_gate_formula30 (trace : AllowableHalfPeriod30) (s t : Fin 435) :
    (trace.shift s).gate t =
      if s.val + t.val < 435 then trace.gate (shiftedStep s t) else (trace.gate (shiftedStep s t)).rev := rfl

private theorem shiftedStep_val30 (s t : Fin 435) :
    (shiftedStep s t).val = if s.val + t.val < 435 then s.val + t.val else s.val + t.val - 435 := by
  change (s.val + t.val) % 435 = _
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (Nat.le_of_not_gt h), Nat.mod_eq_of_lt]
    have := s.isLt
    have := t.isLt
    omega

theorem shift_shift_before30 (trace : AllowableHalfPeriod30) (s t : Fin 435)
    (active : s.val + t.val < 435) :
    (trace.shift s).shift t = trace.shift ⟨s.val + t.val, active⟩ := by
  let r : Fin 435 := ⟨s.val + t.val, active⟩
  apply initial_gate_ext30
  · rw [shift_initial, shift_order_before trace s t.castSucc active.le, shift_initial]
    rfl
  · funext u
    have index : shiftedStep s (shiftedStep t u) = shiftedStep r u := by
      change s + (t + u) = r + u
      have sr : s + t = r := Fin.ext (Nat.mod_eq_of_lt active)
      rw [← sr, add_assoc]
    simp only [shift_gate_formula30, index]
    have value := shiftedStep_val30 t u
    have tBound := t.isLt
    have sBound := s.isLt
    have uBound := u.isLt
    have rVal : r.val = s.val + t.val := rfl
    by_cases h : t.val + u.val < 435
    · rw [ite_eq_left h] at value
      split_ifs <;> first | rfl | (simp only [rVal] at *; omega)
    · rw [ite_eq_right h] at value
      split_ifs <;> first | rfl | (simp only [rVal] at *; omega)

theorem shift_shift_full30 (trace : AllowableHalfPeriod30) (s t : Fin 435)
    (full : s.val + t.val = 435) : (trace.shift s).shift t = trace.mirror := by
  apply initial_gate_ext30
  · rw [shift_initial, shift_order_before trace s t.castSucc full.le]
    have eq : (⟨s.val + t.castSucc.val, by change s.val + t.val < 436; omega⟩ : Fin 436) = Fin.last 435 := Fin.ext full
    rw [eq]
    apply Equiv.ext
    intro i
    exact trace.reversal i
  · funext u
    have index : shiftedStep s (shiftedStep t u) = u := by
      apply Fin.ext
      change (s + (t + u)).val = u.val
      have zero : s + t = 0 := by
        apply Fin.ext
        change (s.val + t.val) % 435 = 0
        rw [full]
      rw [← add_assoc, zero, zero_add]
    simp only [shift_gate_formula30, index]
    change (if t.val + u.val < 435 then
      (if s.val + (shiftedStep t u).val < 435 then trace.gate u else (trace.gate u).rev)
      else (if s.val + (shiftedStep t u).val < 435 then trace.gate u else (trace.gate u).rev).rev) =
        (trace.gate u).rev
    have value := shiftedStep_val30 t u
    have := u.isLt
    by_cases h : t.val + u.val < 435
    · rw [ite_eq_left h] at value
      split_ifs <;> first | rfl | omega
    · rw [ite_eq_right h] at value
      split_ifs <;> first | rfl | omega

theorem mirror_shift30 (trace : AllowableHalfPeriod30) (s : Fin 435) :
    trace.mirror.shift s = (trace.shift s).mirror := by
  apply initial_gate_ext30
  · rw [shift_initial]
    apply Equiv.ext
    intro i
    change trace.order s.castSucc i.rev = (trace.shift s).order 0 i.rev
    rw [shift_initial]
  · funext t
    simp only [shift_gate_formula30]
    change (if s.val + t.val < 435 then (trace.gate (shiftedStep s t)).rev
      else (trace.gate (shiftedStep s t)).rev.rev) =
      (if s.val + t.val < 435 then trace.gate (shiftedStep s t)
        else (trace.gate (shiftedStep s t)).rev).rev
    split <;> rfl

theorem mirror_mirror30 (trace : AllowableHalfPeriod30) : trace.mirror.mirror = trace := by
  apply initial_gate_ext30
  · apply Equiv.ext
    intro i
    change trace.order 0 i.rev.rev = trace.order 0 i
    rw [Fin.rev_rev]
  · funext i
    exact Fin.rev_rev _

/-- Rank position at the snapshot just after the highest rank enters. -/
noncomputable def rankSnapshot30 (V : AllowableHalfPeriod30) (i : Fin 10) : Fin 30 :=
  V.position (firstTenLabel V i) (firstTenCenterEntry30 V 9).time.succ

noncomputable def colorRankSnapshot30 (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace)
    (c : Color) (i : Fin 10) : Fin 30 := rankSnapshot30 (colorLeftView30 trace blocks c).view i

private theorem firstTenLabel_eq_of_initial_position30 (A B : AllowableHalfPeriod30)
    (i : Fin 10) (pos : (B.position (firstTenLabel A i) 0).val = 9 - i.val) :
    firstTenLabel B i = firstTenLabel A i := by
  apply (B.order 0).symm.injective
  apply Fin.ext
  exact (firstTenLabel_position B i).trans pos.symm

private theorem rotated_B_labels30 (trace : AllowableHalfPeriod30)
    (blocks : ThreeBlockHalfPeriod30 trace) (tight : TightCriticalProfile30 trace) :
    let R := trace.shift (colorRotationStep30 trace blocks)
    let B := (colorLeftView30 trace blocks 1).view
    ∀ i : Fin 10, firstTenLabel R i = firstTenLabel B i := by
  dsimp only
  let R := trace.shift (colorRotationStep30 trace blocks)
  let B := (colorLeftView30 trace blocks 1).view
  intro i
  let x := firstTenLabel B i
  have own : blocks.color x = 1 :=
    ((colorLeftView30 trace blocks 1).leftmost x).mp (firstTenLabel_is_firstTen B i)
  have origin : trace.position x (blocks.cut 1) = B.position x 0 := by
    change trace.position x (blocks.cut 1) = (trace.shift (colorLeftShift30 trace blocks)).position x 0
    unfold position
    rw [shift_initial]
    rfl
  have outer : (trace.position x (blocks.cut (1 : Fin 3).castSucc)).val < 10 := by
    change (trace.position x (blocks.cut 1)).val < 10
    rw [origin]
    change (B.position (firstTenLabel B i) 0).val < 10
    rw [firstTenLabel_position]
    omega
  have idle := inactive_phase_fixes_position30 trace blocks tight 1 1 (by decide) (by decide)
    x own (Or.inl outer) (blocks.cut 2)
    (blocks.cut_mono (by decide)) le_rfl
  apply firstTenLabel_eq_of_initial_position30 B R i
  have start : R.position x 0 = trace.position x (blocks.cut 2) := by
    unfold position
    rw [shift_initial]
    rfl
  change (R.position x 0).val = _
  rw [start, idle]
  change (trace.position x (blocks.cut 1)).val = _
  rw [origin]
  exact firstTenLabel_position B i

private theorem rotated_A_labels30 (trace : AllowableHalfPeriod30)
    (blocks : ThreeBlockHalfPeriod30 trace) (tight : TightCriticalProfile30 trace) :
    let R := trace.shift (colorRotationStep30 trace blocks)
    ∀ i : Fin 10, firstTenLabel R.mirror i = firstTenLabel trace i := by
  dsimp only
  let R := trace.shift (colorRotationStep30 trace blocks)
  intro i
  let x := firstTenLabel trace i
  have own : blocks.color x = 0 :=
    ((colorLeftView30 trace blocks 0).leftmost x).mp (firstTenLabel_is_firstTen trace i)
  have atCut := blocks.color_at_cut 2 (trace.position x (blocks.cut 2))
  rw [show trace.order (blocks.cut 2) (trace.position x (blocks.cut 2)) = x from
    (trace.order (blocks.cut 2)).apply_symm_apply x, own] at atCut
  have outer : 20 ≤ (trace.position x (blocks.cut 2)).val := by
    have table : ∀ j : Fin 30, cutRank 2 0 = blockOfPosition j → 20 ≤ j.val := by decide +kernel
    exact table _ atCut
  have idle := inactive_phase_fixes_position30 trace blocks tight 2 0 (by decide) (by decide)
    x own (Or.inr outer) (blocks.cut 3) (blocks.cut_mono (by decide)) le_rfl
  have final : (trace.position x (blocks.cut 3)).val = 20 + i.val := by
    rw [blocks.last_cut]
    exact firstTenLabel_final_position trace i
  apply firstTenLabel_eq_of_initial_position30 trace R.mirror i
  have start : R.position x 0 = trace.position x (blocks.cut 2) := by
    unfold position
    rw [shift_initial]
    rfl
  rw [mirror_position, start, Fin.val_rev]
  have := i.isLt
  have eq := congrArg (fun j : Fin 30 => j.val) idle
  change 30 - ((trace.position x (blocks.cut 2)).val + 1) = _
  change (trace.position x (blocks.cut 3)).val = (trace.position x (blocks.cut 2)).val at eq
  omega

/-- Cyclically changing the initial three-block cut preserves the
rank snapshots, including the idle portions of each color's history. -/
theorem rotated_rank_snapshot30 (trace : AllowableHalfPeriod30)
    (blocks : ThreeBlockHalfPeriod30 trace) (tight : TightCriticalProfile30 trace)
    (c : Color) (i : Fin 10) :
    colorRankSnapshot30 (trace.shift (colorRotationStep30 trace blocks))
      (rotateBlocks30 trace blocks) (rotateColor30 c) i = colorRankSnapshot30 trace blocks c i := by
  let s := colorRotationStep30 trace blocks
  let R := trace.shift s
  let rb := rotateBlocks30 trace blocks
  let b := colorLeftShift30 trace blocks
  let w : Fin 435 := ⟨435 - s.val, by
    have positive : 0 < s.val := by
      by_contra! zero
      have eq : blocks.cut 2 = blocks.cut 0 := by rw [blocks.first_cut]; exact Fin.ext (Nat.eq_zero_of_le_zero zero)
      have a := blocks.color_at_cut 0 0
      have z := blocks.color_at_cut 2 0
      rw [eq] at z
      have table : ∀ c : Color, cutRank 0 c = 0 → cutRank 2 c = 0 → False := by decide +kernel
      exact table _ a z
    omega⟩
  have full : s.val + w.val = 435 := by change s.val + (435 - s.val) = 435; have := s.isLt; omega
  have shiftW : R.shift w = trace.mirror := shift_shift_full30 trace s w full
  have cutW : colorLeftShift30 R rb = w := by apply Fin.ext; rfl
  have reflected : R.mirror.shift w = trace := by rw [mirror_shift30, shiftW, mirror_mirror30]
  fin_cases c
  · change rankSnapshot30 R.mirror i = rankSnapshot30 trace i
    have labels := rotated_A_labels30 trace blocks tight
    have idle := idle_shift_snapshot30 R.mirror w (fun j => by rw [reflected]; exact (labels j).symm) i
    change rankSnapshot30 (R.mirror.shift w) i = rankSnapshot30 R.mirror i at idle
    rw [reflected] at idle
    exact idle.symm
  · change rankSnapshot30 R i = rankSnapshot30 (trace.shift b) i
    have mono : b.val ≤ s.val := blocks.cut_mono (by decide : (1 : Fin 4) ≤ 2)
    let delta : Fin 435 := ⟨s.val - b.val, by have := s.isLt; omega⟩
    have add : b.val + delta.val = s.val := by change b.val + (s.val - b.val) = s.val; omega
    have comp : (trace.shift b).shift delta = R := by
      have h := shift_shift_before30 trace b delta (by rw [add]; exact s.isLt)
      have eq : (⟨b.val + delta.val, by rw [add]; exact s.isLt⟩ : Fin 435) = s := Fin.ext add
      simpa only [eq] using h
    have labels := rotated_B_labels30 trace blocks tight
    have idle := idle_shift_snapshot30 (trace.shift b) delta (fun j => by rw [comp]; exact labels j) i
    change rankSnapshot30 ((trace.shift b).shift delta) i = rankSnapshot30 (trace.shift b) i at idle
    rwa [comp] at idle
  · change rankSnapshot30 (R.shift (colorLeftShift30 R rb)) i = rankSnapshot30 trace.mirror i
    rw [cutW, shiftW]

private theorem B_left_prefix_forces_A_right_prefix (trace : AllowableHalfPeriod30)
    (blocks : ThreeBlockHalfPeriod30 trace) (tight : TightCriticalProfile30 trace) (i : Fin 7)
    (d : Fin 4) (positive : 0 < d.val)
    (initial : (colorRankSnapshot30 trace blocks 1 (lowRank30 i)).val = 13 - d.val) :
    ∀ j : Fin 10, 20 - d.val ≤ (colorRankSnapshot30 trace blocks 0 j).val → j < lowRank30 i.rev := by
  let R := trace.shift (colorRotationStep30 trace blocks)
  let rb := rotateBlocks30 trace blocks
  have tightR := rotated_tight_profile30 trace blocks tight
  have eq0 (j : Fin 10) : colorRankSnapshot30 R rb 0 j = colorRankSnapshot30 trace blocks 1 j :=
    rotated_rank_snapshot30 trace blocks tight 1 j
  have eq2 (j : Fin 10) : colorRankSnapshot30 R rb 2 j = colorRankSnapshot30 trace blocks 0 j :=
    rotated_rank_snapshot30 trace blocks tight 0 j
  have begin : (R.position (firstTenLabel R (lowRank30 i))
      (firstTenCenterEntry30 R 9).time.succ).val = 13 - d.val := by
    change (colorRankSnapshot30 R rb 0 (lowRank30 i)).val = _
    rw [eq0]
    exact initial
  have transport := A_left_prefix_forces_C_right_prefix R rb tightR i d positive begin
  change ∀ j : Fin 10, 20 - d.val ≤ (colorRankSnapshot30 R rb 2 j).val → j < lowRank30 i.rev at transport
  simpa only [eq2] using transport

/-- Prefix transport for each of the three cyclic color handoffs. -/
theorem tight_cyclic_prefix_transport30 (trace : AllowableHalfPeriod30)
    (blocks : ThreeBlockHalfPeriod30 trace) (tight : TightCriticalProfile30 trace)
    (c : Color) (i : Fin 7) (d : Fin 4) (positive : 0 < d.val)
    (initial : (colorRankSnapshot30 trace blocks c (lowRank30 i)).val = 13 - d.val) :
    ∀ j : Fin 10, 20 - d.val ≤ (colorRankSnapshot30 trace blocks (rotateColor30 c) j).val →
      j < lowRank30 i.rev := by
  fin_cases c
  · exact A_left_prefix_forces_C_right_prefix trace blocks tight i d positive initial
  · exact B_left_prefix_forces_A_right_prefix trace blocks tight i d positive initial
  · let R := trace.shift (colorRotationStep30 trace blocks)
    let rb := rotateBlocks30 trace blocks
    have tightR := rotated_tight_profile30 trace blocks tight
    have eq1 (j : Fin 10) : colorRankSnapshot30 R rb 1 j = colorRankSnapshot30 trace blocks 2 j :=
      rotated_rank_snapshot30 trace blocks tight 2 j
    have eq0 (j : Fin 10) : colorRankSnapshot30 R rb 0 j = colorRankSnapshot30 trace blocks 1 j :=
      rotated_rank_snapshot30 trace blocks tight 1 j
    have begin : (colorRankSnapshot30 R rb 1 (lowRank30 i)).val = 13 - d.val := by
      rw [eq1]; exact initial
    have transport := B_left_prefix_forces_A_right_prefix R rb tightR i d positive begin
    change ∀ j : Fin 10, 20 - d.val ≤ (colorRankSnapshot30 trace blocks 1 j).val → j < lowRank30 i.rev
    simpa only [eq0] using transport

end HalvingLines
