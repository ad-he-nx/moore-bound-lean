module

public import HalvingLinesFlanks

@[expose] public section

set_option backward.privateInPublic true


namespace HalvingLines

open AllowableHalfPeriod
open scoped BigOperators

set_option maxRecDepth 5000

def lowRank30 (i : Fin 7) : Fin 10 := Fin.castLE (by decide) i

private theorem entryExit_quantile (V : AllowableHalfPeriod30) (s : Fin 436)
    (whole : ∀ i : Fin 10, 10 ≤ (V.position (firstTenLabel V i) s).val ∧
      (V.position (firstTenLabel V i) s).val < 20)
    (entryOrder : StrictMono fun i : Fin 10 => (firstTenCenterEntry30 V i).time)
    (exitOrder : StrictAnti fun i : Fin 10 => (firstTenCenterExit30 V i).time) (i : Fin 7) :
    (firstTenCenterEntry30 V (lowRank30 i)).time.succ ≤ s ∧
      s ≤ (firstTenCenterExit30 V (lowRank30 i)).time.castSucc := by
  classical
  let r := lowRank30 i
  let p (a : Fin 10) := V.position (firstTenLabel V a) s
  have bound (start : ℕ) (lo : 10 ≤ start) (hi : start + 7 ≤ 20)
      (miss : ∀ a : Fin 10, start ≤ (p a).val → (p a).val < start + 7 → a < r) : False := by
    let target (a : Fin 7) : Fin 30 := ⟨start + a.val, by have := a.isLt; omega⟩
    have found (a : Fin 7) : ∃ b : Fin 10, p b = target a :=
      position_band_filled V s (firstTenLabel V) (firstTenLabel_injective V) 10 whole (target a)
        (by change 10 ≤ start + a.val; omega) (by change start + a.val < 20; have := a.isLt; omega)
    let rank (a : Fin 7) := Classical.choose (found a)
    have spec (a : Fin 7) : p (rank a) = target a := Classical.choose_spec (found a)
    have size : (Finset.univ : Finset (Fin 7)).card ≤ (Finset.Iio r).card := by
      apply Finset.card_le_card_of_injOn rank
      · intro a _
        apply Finset.mem_Iio.mpr
        apply miss
        · rw [spec]; change start ≤ start + a.val; omega
        · rw [spec]; change start + a.val < start + 7; have := a.isLt; omega
      · intro a _ b _ eq
        have same : target a = target b := (spec a).symm.trans ((congrArg p eq).trans (spec b))
        apply Fin.ext
        have h := congrArg (fun k : Fin 30 => k.val) same
        change start + a.val = start + b.val at h
        omega
    rw [Finset.card_univ, Fintype.card_fin, Fin.card_Iio] at size
    change 7 ≤ i.val at size
    exact (not_le_of_gt i.isLt) size
  constructor
  · by_contra! early
    apply bound 13 (by decide) (by decide)
    intro a h _
    by_contra! ar
    have le : s ≤ (firstTenCenterEntry30 V a).time.castSucc :=
      (show s ≤ (firstTenCenterEntry30 V r).time.castSucc from Nat.le_of_lt_succ early).trans
        (show (firstTenCenterEntry30 V r).time.castSucc ≤ (firstTenCenterEntry30 V a).time.castSucc from entryOrder.monotone ar)
    exact (not_lt_of_ge h) ((firstTenCenterEntry30 V a).before s le)
  · by_contra! late
    apply bound 10 (by decide) (by decide)
    intro a _ h
    by_contra! ar
    have le : (firstTenCenterExit30 V a).time.succ ≤ s :=
      (Fin.succ_le_succ_iff.mpr (exitOrder.antitone ar)).trans (Nat.succ_le_of_lt late)
    exact (not_lt_of_ge ((firstTenCenterExit30 V a).after s le)) h

private theorem low_right_crossing_bichromatic (trace : AllowableHalfPeriod30)
    (blocks : ThreeBlockHalfPeriod30 trace) (tight : TightCriticalProfile30 trace) (c : Color)
    (i : Fin 7) (t : Fin 435) (level : ℕ) (boundary : level = 13 ∨ level = 17)
    (before : ((colorLeftView30 trace blocks c).view.position
      (firstTenLabel (colorLeftView30 trace blocks c).view (lowRank30 i)) t.castSucc).val < level)
    (after : level ≤ ((colorLeftView30 trace blocks c).view.position
      (firstTenLabel (colorLeftView30 trace blocks c).view (lowRank30 i)) t.succ).val) :
    let D := colorLeftView30 trace blocks c
    (D.view.gate t).val + 1 = level ∧
      ∃ x y : Fin 30, trace.swappedPair (D.step t) = {x, y} ∧ blocks.color x = c ∧ blocks.color y ≠ c := by
  let D := colorLeftView30 trace blocks c
  let V := D.view
  let r := lowRank30 i
  let x := firstTenLabel V r
  let y := swapEndpoint V t true
  obtain ⟨endp, gate⟩ := exit_gate V false x t level before after
  change x = swapEndpoint V t false at endp
  change (V.gate t).val + 1 = level at gate
  have pair : V.swappedPair t = {x, y} := by rw [side_pair_eq V false t, endp]; rfl
  have xColor : blocks.color x = c := (D.leftmost x).mp (firstTenLabel_is_firstTen V r)
  change (V.gate t).val + 1 = level ∧ _
  refine ⟨gate, x, y, (D.pairs t).symm.trans pair, xColor, ?_⟩
  intro own
  obtain ⟨a, rank⟩ := exists_firstTenLabel V y ((D.leftmost y).mpr own)
  have earlier := (precedes_at_interval_of_swap V 0 (Fin.last 435) t (Nat.zero_le _) t.isLt).1
  change (V.position (swapEndpoint V t false) 0).val <
    (V.position (swapEndpoint V t true) 0).val at earlier
  change (V.position (swapEndpoint V t false) 0).val < (V.position y 0).val at earlier
  rw [← endp, ← rank] at earlier
  change (V.position (firstTenLabel V r) 0).val < (V.position (firstTenLabel V a) 0).val at earlier
  rw [firstTenLabel_position, firstTenLabel_position] at earlier
  have ar : a < r := by change a.val < r.val; omega
  have rLow : r.val ≤ 6 := Nat.le_of_lt_succ i.isLt
  have band := low_pair_center trace blocks tight c r a ar rLow t (by rw [rank]; exact pair)
  change 13 ≤ gateSmallerSide (V.gate t) at band
  unfold gateSmallerSide at band
  rcases boundary with h | h <;> omega

private theorem bichromatic_colors_at_phase (trace : AllowableHalfPeriod30)
    (blocks : ThreeBlockHalfPeriod30 trace) (p : Fin 3) (t : Fin 435)
    (start : (blocks.cut p.castSucc).val ≤ t.val) (finish : t.val < (blocks.cut p.succ).val)
    (c : Color) (x y : Fin 30) (pair : trace.swappedPair t = {x, y})
    (hx : blocks.color x = c) (hy : blocks.color y ≠ c) :
    (blocks.color (swapEndpoint trace t false) ≠ blocks.color (swapEndpoint trace t true)) ∧
      (c = phaseLeft p ∨ c = phaseRight p) := by
  have ne : x ≠ y := fun eq => hy (eq ▸ hx)
  rcases (unordered_pair_eq ne).mp (pair.symm.trans (side_pair_eq trace false t)) with h | h
  · have right : y = swapEndpoint trace t true := h.2
    have distinct : blocks.color (swapEndpoint trace t false) ≠ blocks.color (swapEndpoint trace t true) := by
      rw [← h.1, ← right, hx]
      exact Ne.symm hy
    have active := threeBlock_swap_direction trace blocks p t start finish distinct
    exact ⟨distinct, Or.inl (hx.symm.trans ((congrArg blocks.color h.1).trans active.1))⟩
  · have right : x = swapEndpoint trace t true := h.1
    have distinct : blocks.color (swapEndpoint trace t false) ≠ blocks.color (swapEndpoint trace t true) := by
      rw [← h.2, ← right, hx]
      exact hy
    have active := threeBlock_swap_direction trace blocks p t start finish distinct
    exact ⟨distinct, Or.inr (hx.symm.trans ((congrArg blocks.color h.1).trans active.2))⟩

private def middleReference30 (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace)
    (c : Color) : Fin 436 :=
  if c = 0 then blocks.cut 1
  else if c = 1 then ⟨435 - (colorLeftShift30 trace blocks).val, by omega⟩
  else blocks.cut 2

private theorem reference_occupancy30 (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace)
    (c : Color) (i : Fin 10) :
    let V := (colorLeftView30 trace blocks c).view
    let p := V.position (firstTenLabel V i) (middleReference30 trace blocks c)
    10 ≤ p.val ∧ p.val < 20 := by
  let D := colorLeftView30 trace blocks c
  let x := firstTenLabel D.view i
  have hx : blocks.color x = c := (D.leftmost x).mp (firstTenLabel_is_firstTen D.view i)
  have band (cut : Fin 4) (h : cutRank cut c = 1) :
      10 ≤ (trace.position x (blocks.cut cut)).val ∧ (trace.position x (blocks.cut cut)).val < 20 := by
    let p := trace.position x (blocks.cut cut)
    have atPos := blocks.color_at_cut cut p
    change cutRank cut (blocks.color (trace.order (blocks.cut cut) ((trace.order (blocks.cut cut)).symm x))) = _ at atPos
    rw [Equiv.apply_symm_apply, hx, h] at atPos
    have iff' : ∀ p : Fin 30, blockOfPosition p = 1 ↔ 10 ≤ p.val ∧ p.val < 20 := by decide +kernel
    exact (iff' p).mp atPos.symm
  change 10 ≤ (D.view.position x (middleReference30 trace blocks c)).val ∧
    (D.view.position x (middleReference30 trace blocks c)).val < 20
  fin_cases c
  · change 10 ≤ ((colorLeftView30 trace blocks 0).view.position x (blocks.cut 1)).val ∧
      ((colorLeftView30 trace blocks 0).view.position x (blocks.cut 1)).val < 20
    rw [(colorLeftView30_zero trace blocks).1]
    exact band 1 rfl
  · let shift := colorLeftShift30 trace blocks
    let j : Fin 436 := ⟨435 - shift.val, by omega⟩
    change 10 ≤ ((colorLeftView30 trace blocks 1).view.position x j).val ∧
      ((colorLeftView30 trace blocks 1).view.position x j).val < 20
    rw [(colorLeftView30_one trace blocks).1]
    have eq : shift.val + j.val = 435 := by change shift.val + (435 - shift.val) = 435; have := shift.isLt; omega
    have order := shift_order_before trace shift j eq.le
    have state : (⟨shift.val + j.val, by omega⟩ : Fin 436) = Fin.last 435 := Fin.ext eq
    rw [state] at order
    unfold position
    rw [order, ← blocks.last_cut]
    exact band 3 rfl
  · change 10 ≤ ((colorLeftView30 trace blocks 2).view.position x (blocks.cut 2)).val ∧
      ((colorLeftView30 trace blocks 2).view.position x (blocks.cut 2)).val < 20
    rw [(colorLeftView30_two trace blocks).1, mirror_position]
    have h := band 2 rfl
    rw [Fin.val_rev]
    omega

private theorem shiftedStep_val_before (s t : Fin 435) (h : s.val + t.val < 435) :
    (shiftedStep s t).val = s.val + t.val :=
  Nat.mod_eq_of_lt h

private theorem shiftedStep_val_after (s t : Fin 435) (h : 435 ≤ s.val + t.val) :
    (shiftedStep s t).val = s.val + t.val - 435 := by
  change (s.val + t.val) % 435 = _
  rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt]
  have := s.isLt
  have := t.isLt
  omega

private theorem shiftedGate_before30 (trace : AllowableHalfPeriod30) (s t : Fin 435)
    (h : s.val + t.val < 435) : (trace.shift s).gate t = trace.gate (shiftedStep s t) := by
  change (if s.val + t.val < 435 then trace.gate (shiftedStep s t) else
    (trace.gate (shiftedStep s t)).rev) = _
  rw [ite_eq_left h]

private theorem shiftedGate_after30 (trace : AllowableHalfPeriod30) (s t : Fin 435)
    (h : 435 ≤ s.val + t.val) : (trace.shift s).gate t = (trace.gate (shiftedStep s t)).rev := by
  change (if s.val + t.val < 435 then trace.gate (shiftedStep s t) else
    (trace.gate (shiftedStep s t)).rev) = _
  rw [ite_eq_right (not_lt_of_ge h)]

def enterPhase30 (c : Color) : Fin 3 := if c = 0 then 0 else if c = 1 then 2 else 1
def exitPhase30 (c : Color) : Fin 3 := if c = 0 then 1 else if c = 1 then 0 else 2
def handoffGate30 (p : Fin 3) : Fin 29 := if p = 1 then 16 else 12

def handoffEnterColor30 (p : Fin 3) : Color := if p = 0 then 0 else if p = 1 then 2 else 1
def handoffExitColor30 (p : Fin 3) : Color := if p = 0 then 1 else if p = 1 then 0 else 2

noncomputable def entryStep30 (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace)
    (c : Color) (i : Fin 7) : Fin 435 :=
  let D := colorLeftView30 trace blocks c
  D.step (firstTenCenterEntry30 D.view (lowRank30 i)).time

noncomputable def exitStep30 (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace)
    (c : Color) (i : Fin 7) : Fin 435 :=
  let D := colorLeftView30 trace blocks c
  D.step (firstTenCenterExit30 D.view (lowRank30 i)).time

/-- The ranks below the top three enter the four-position center during the
first handoff and leave it during the second, in the original sweep order. -/
theorem low_handoff_steps30 (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace)
    (tight : TightCriticalProfile30 trace) (c : Color) (i : Fin 7) :
    entryStep30 trace blocks c i ∈ phaseGateSteps30 trace blocks (enterPhase30 c) (handoffGate30 (enterPhase30 c)) ∧
    exitStep30 trace blocks c i ∈ phaseGateSteps30 trace blocks (exitPhase30 c) (handoffGate30 (exitPhase30 c)) := by
  let D := colorLeftView30 trace blocks c
  let V := D.view
  let enter := firstTenCenterEntry30 V (lowRank30 i)
  let exit := firstTenCenterExit30 V (lowRank30 i)
  let e := D.step enter.time
  let x := D.step exit.time
  have order := tight_center_entry_exit_order trace blocks tight c
  have quantile := entryExit_quantile V (middleReference30 trace blocks c)
    (reference_occupancy30 trace blocks c) order.1 order.2 i
  have eBefore : enter.time.val < (middleReference30 trace blocks c).val := quantile.1
  have xAfter : (middleReference30 trace blocks c).val ≤ exit.time.val := quantile.2
  obtain ⟨eg, a, b, ab, ac, bc⟩ := low_right_crossing_bichromatic trace blocks tight c i enter.time 13
    (Or.inl rfl) (enter.before _ le_rfl) enter.after
  obtain ⟨xg, d, f, df, dc, fc⟩ := low_right_crossing_bichromatic trace blocks tight c i exit.time 17
    (Or.inr rfl) exit.before (exit.after _ le_rfl)
  have actE (p : Fin 3) (l : (blocks.cut p.castSucc).val ≤ e.val) (r : e.val < (blocks.cut p.succ).val) :=
    bichromatic_colors_at_phase trace blocks p e l r c a b ab ac bc
  have actX (p : Fin 3) (l : (blocks.cut p.castSucc).val ≤ x.val) (r : x.val < (blocks.cut p.succ).val) :=
    bichromatic_colors_at_phase trace blocks p x l r c d f df dc fc
  have begin' (t : Fin 435) : (blocks.cut 0).val ≤ t.val := by rw [blocks.first_cut]; exact Nat.zero_le _
  have end' (t : Fin 435) : t.val < (blocks.cut 3).val := by rw [blocks.last_cut]; exact t.isLt
  change e ∈ phaseGateSteps30 trace blocks (enterPhase30 c) (handoffGate30 (enterPhase30 c)) ∧
    x ∈ phaseGateSteps30 trace blocks (exitPhase30 c) (handoffGate30 (exitPhase30 c))
  fin_cases c
  · have et : e = enter.time := by
      change (colorLeftView30 trace blocks 0).step enter.time = _
      rw [(colorLeftView30_zero trace blocks).2]; rfl
    have xt : x = exit.time := by
      change (colorLeftView30 trace blocks 0).step exit.time = _
      rw [(colorLeftView30_zero trace blocks).2]; rfl
    have eb : e.val < (blocks.cut 1).val := by rw [et]; exact eBefore
    have xb : (blocks.cut 1).val ≤ x.val := by rw [xt]; exact xAfter
    have xe : x.val < (blocks.cut 2).val := by
      by_contra! later
      have h := (actX 2 later (end' x)).2
      rcases h with h | h <;> contradiction
    have eGate : trace.gate e = 12 := by
      apply Fin.ext
      have g := eg
      change ((colorLeftView30 trace blocks 0).view.gate enter.time).val + 1 = 13 at g
      rw [(colorLeftView30_zero trace blocks).1, ← et] at g
      change (trace.gate e).val = 12
      omega
    have xGate : trace.gate x = 16 := by
      apply Fin.ext
      have g := xg
      change ((colorLeftView30 trace blocks 0).view.gate exit.time).val + 1 = 17 at g
      rw [(colorLeftView30_zero trace blocks).1, ← xt] at g
      change (trace.gate x).val = 16
      omega
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, begin' e, eb, eGate, (actE 0 (begin' e) eb).1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, xb, xe, xGate, (actX 1 xb xe).1⟩⟩
  · let s := colorLeftShift30 trace blocks
    have es : s.val + enter.time.val < 435 := by
      change enter.time.val < 435 - s.val at eBefore
      omega
    have xs : 435 ≤ s.val + exit.time.val := by
      change 435 - s.val ≤ exit.time.val at xAfter
      omega
    have et : e = shiftedStep s enter.time := by
      change (colorLeftView30 trace blocks 1).step enter.time = _
      rw [(colorLeftView30_one trace blocks).2]
    have xt : x = shiftedStep s exit.time := by
      change (colorLeftView30 trace blocks 1).step exit.time = _
      rw [(colorLeftView30_one trace blocks).2]
    have ev : e.val = s.val + enter.time.val := by rw [et, shiftedStep_val_before s enter.time es]
    have xv : x.val = s.val + exit.time.val - 435 := by rw [xt, shiftedStep_val_after s exit.time xs]
    have xEnd : x.val < (blocks.cut 1).val := by
      change x.val < s.val
      have := exit.time.isLt
      omega
    have eBegin : (blocks.cut 1).val ≤ e.val := by change s.val ≤ e.val; omega
    have eb : (blocks.cut 2).val ≤ e.val := by
      by_contra! early
      have h := (actE 1 eBegin early).2
      rcases h with h | h <;> contradiction
    have eGate : trace.gate e = 12 := by
      apply Fin.ext
      have g := eg
      change ((colorLeftView30 trace blocks 1).view.gate enter.time).val + 1 = 13 at g
      rw [(colorLeftView30_one trace blocks).1, shiftedGate_before30 trace s enter.time es, ← et] at g
      change (trace.gate e).val = 12
      omega
    have xGate : trace.gate x = 12 := by
      apply Fin.ext
      have g := xg
      change ((colorLeftView30 trace blocks 1).view.gate exit.time).val + 1 = 17 at g
      rw [(colorLeftView30_one trace blocks).1, shiftedGate_after30 trace s exit.time xs, ← xt, Fin.val_rev] at g
      have := (trace.gate x).isLt
      change (trace.gate x).val = 12
      omega
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, eb, end' e, eGate, (actE 2 eb (end' e)).1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, begin' x, xEnd, xGate, (actX 0 (begin' x) xEnd).1⟩⟩
  · have et : e = enter.time := by
      change (colorLeftView30 trace blocks 2).step enter.time = _
      rw [(colorLeftView30_two trace blocks).2]; rfl
    have xt : x = exit.time := by
      change (colorLeftView30 trace blocks 2).step exit.time = _
      rw [(colorLeftView30_two trace blocks).2]; rfl
    have eb : e.val < (blocks.cut 2).val := by rw [et]; exact eBefore
    have xb : (blocks.cut 2).val ≤ x.val := by rw [xt]; exact xAfter
    have eBegin : (blocks.cut 1).val ≤ e.val := by
      by_contra! early
      have h := (actE 0 (begin' e) early).2
      rcases h with h | h <;> contradiction
    have eGate : trace.gate e = 16 := by
      apply Fin.ext
      have g := eg
      change ((colorLeftView30 trace blocks 2).view.gate enter.time).val + 1 = 13 at g
      rw [(colorLeftView30_two trace blocks).1, ← et] at g
      change (trace.gate e).rev.val + 1 = 13 at g
      rw [Fin.val_rev] at g
      have := (trace.gate e).isLt
      change (trace.gate e).val = 16
      omega
    have xGate : trace.gate x = 12 := by
      apply Fin.ext
      have g := xg
      change ((colorLeftView30 trace blocks 2).view.gate exit.time).val + 1 = 17 at g
      rw [(colorLeftView30_two trace blocks).1, ← xt] at g
      change (trace.gate x).rev.val + 1 = 17 at g
      rw [Fin.val_rev] at g
      have := (trace.gate x).isLt
      change (trace.gate x).val = 12
      omega
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, eBegin, eb, eGate, (actE 1 eBegin eb).1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, xb, end' x, xGate, (actX 2 xb (end' x)).1⟩⟩

private theorem lowRank30_strictMono : StrictMono lowRank30 := Fin.strictMono_castLE (by decide : 7 ≤ 10)

theorem low_handoff_order30 (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace)
    (tight : TightCriticalProfile30 trace) (c : Color) :
    StrictMono (entryStep30 trace blocks c) ∧ StrictAnti (exitStep30 trace blocks c) := by
  let D := colorLeftView30 trace blocks c
  let enter (i : Fin 7) := (firstTenCenterEntry30 D.view (lowRank30 i)).time
  let exit (i : Fin 7) := (firstTenCenterExit30 D.view (lowRank30 i)).time
  have order := tight_center_entry_exit_order trace blocks tight c
  have eOrder : StrictMono enter := order.1.comp lowRank30_strictMono
  have xOrder : StrictAnti exit := order.2.comp_strictMono lowRank30_strictMono
  change StrictMono (fun i => D.step (enter i)) ∧ StrictAnti (fun i => D.step (exit i))
  fin_cases c
  · change StrictMono (fun i => (colorLeftView30 trace blocks 0).step (enter i)) ∧
      StrictAnti (fun i => (colorLeftView30 trace blocks 0).step (exit i))
    rw [(colorLeftView30_zero trace blocks).2]
    exact ⟨eOrder, xOrder⟩
  · let s := colorLeftShift30 trace blocks
    have before (i : Fin 7) : s.val + (enter i).val < 435 := by
      have h := (entryExit_quantile D.view (middleReference30 trace blocks 1)
        (reference_occupancy30 trace blocks 1) order.1 order.2 i).1
      change (enter i).val + 1 ≤ 435 - s.val at h
      omega
    have after (i : Fin 7) : 435 ≤ s.val + (exit i).val := by
      have h := (entryExit_quantile D.view (middleReference30 trace blocks 1)
        (reference_occupancy30 trace blocks 1) order.1 order.2 i).2
      change 435 - s.val ≤ (exit i).val at h
      omega
    change StrictMono (fun i => (colorLeftView30 trace blocks 1).step (enter i)) ∧
      StrictAnti (fun i => (colorLeftView30 trace blocks 1).step (exit i))
    rw [(colorLeftView30_one trace blocks).2]
    constructor
    · intro a b h
      change (shiftedStep s (enter a)).val < (shiftedStep s (enter b)).val
      rw [shiftedStep_val_before s _ (before a), shiftedStep_val_before s _ (before b)]
      exact Nat.add_lt_add_left (eOrder h) _
    · intro a b h
      change (shiftedStep s (exit b)).val < (shiftedStep s (exit a)).val
      rw [shiftedStep_val_after s _ (after b), shiftedStep_val_after s _ (after a)]
      have e : (exit b).val < (exit a).val := xOrder h
      have lo := after b
      omega
  · change StrictMono (fun i => (colorLeftView30 trace blocks 2).step (enter i)) ∧
      StrictAnti (fun i => (colorLeftView30 trace blocks 2).step (exit i))
    rw [(colorLeftView30_two trace blocks).2]
    exact ⟨eOrder, xOrder⟩

/-- Across each of the three color handoffs, rank i enters the center
exactly when the complementary rank leaves it. -/
theorem low_handoff_matching30 (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace)
    (tight : TightCriticalProfile30 trace) (phase : Fin 3) (i : Fin 7) :
    entryStep30 trace blocks (handoffEnterColor30 phase) i =
      exitStep30 trace blocks (handoffExitColor30 phase) i.rev := by
  let E := entryStep30 trace blocks (handoffEnterColor30 phase)
  let X := exitStep30 trace blocks (handoffExitColor30 phase)
  let steps := phaseGateSteps30 trace blocks phase (handoffGate30 phase)
  have count : steps.card = 7 := by
    rw [show steps = phaseGateSteps30 trace blocks phase (handoffGate30 phase) from rfl, phaseGateSteps30_card]
    have table : ∀ p : Fin 3, phaseGateTarget p (handoffGate30 p) = 7 := by decide +kernel
    exact table phase
  have ep : ∀ p : Fin 3, enterPhase30 (handoffEnterColor30 p) = p := by decide +kernel
  have xp : ∀ p : Fin 3, exitPhase30 (handoffExitColor30 p) = p := by decide +kernel
  have eMem (i : Fin 7) : E i ∈ steps := by
    have h := (low_handoff_steps30 trace blocks tight (handoffEnterColor30 phase) i).1
    rwa [ep] at h
  have xMem (i : Fin 7) : X i ∈ steps := by
    have h := (low_handoff_steps30 trace blocks tight (handoffExitColor30 phase) i).2
    rwa [xp] at h
  have eo : StrictMono E := (low_handoff_order30 trace blocks tight (handoffEnterColor30 phase)).1
  have xo : StrictAnti X := (low_handoff_order30 trace blocks tight (handoffExitColor30 phase)).2
  have Eeq := Finset.orderEmbOfFin_unique count eMem eo
  have Xeq := Finset.orderEmbOfFin_unique count (fun i => xMem i.rev) (fun _ _ h => xo (Fin.rev_strictAnti h))
  exact (congrFun Eeq i).trans (congrFun Xeq i).symm

private theorem rank_at_handoff_step (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace)
    (c : Color) (i : Fin 7) (entry : Bool) :
    firstTenLabel (colorLeftView30 trace blocks c).view (lowRank30 i) ∈
      trace.swappedPair (if entry then entryStep30 trace blocks c i else exitStep30 trace blocks c i) := by
  let D := colorLeftView30 trace blocks c
  let V := D.view
  let x := firstTenLabel V (lowRank30 i)
  cases entry
  · let exit := firstTenCenterExit30 V (lowRank30 i)
    change x ∈ trace.swappedPair (D.step exit.time)
    rw [← D.pairs]
    have h := (position_before_of_right_crossing V x exit.time 17 exit.before (exit.after _ le_rfl)).2.2
    rw [h, side_pair_eq V false exit.time]
    exact Finset.mem_insert_self _ _
  · let enter := firstTenCenterEntry30 V (lowRank30 i)
    change x ∈ trace.swappedPair (D.step enter.time)
    rw [← D.pairs]
    have h := (position_before_of_right_crossing V x enter.time 13 (enter.before _ le_rfl) enter.after).2.2
    rw [h, side_pair_eq V false enter.time]
    exact Finset.mem_insert_self _ _

theorem low_handoff_pair30 (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace)
    (tight : TightCriticalProfile30 trace) (phase : Fin 3) (i : Fin 7) :
    trace.swappedPair (entryStep30 trace blocks (handoffEnterColor30 phase) i) =
      {firstTenLabel (colorLeftView30 trace blocks (handoffEnterColor30 phase)).view (lowRank30 i),
        firstTenLabel (colorLeftView30 trace blocks (handoffExitColor30 phase)).view (lowRank30 i.rev)} := by
  classical
  let a := handoffEnterColor30 phase
  let b := handoffExitColor30 phase
  let A := colorLeftView30 trace blocks a
  let B := colorLeftView30 trace blocks b
  let x := firstTenLabel A.view (lowRank30 i)
  let y := firstTenLabel B.view (lowRank30 i.rev)
  let t := entryStep30 trace blocks a i
  have xMem : x ∈ trace.swappedPair t := rank_at_handoff_step trace blocks a i true
  have yMem : y ∈ trace.swappedPair t := by
    rw [show t = exitStep30 trace blocks b i.rev from low_handoff_matching30 trace blocks tight phase i]
    exact rank_at_handoff_step trace blocks b i.rev false
  have different : x ≠ y := by
    intro eq
    have colX := (A.leftmost x).mp (firstTenLabel_is_firstTen A.view (lowRank30 i))
    have colY := (B.leftmost y).mp (firstTenLabel_is_firstTen B.view (lowRank30 i.rev))
    rw [eq] at colX
    have table : ∀ p : Fin 3, handoffEnterColor30 p ≠ handoffExitColor30 p := by decide +kernel
    exact table phase (colX.symm.trans colY)
  change trace.swappedPair t = {x, y}
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro z hz
    rcases Finset.mem_insert.mp hz with h | h
    · exact h ▸ xMem
    · exact (Finset.mem_singleton.mp h) ▸ yMem
  · rw [Finset.card_pair different, side_pair_eq trace false t]
    simpa using (Finset.card_insert_le (s := ({swapEndpoint trace t true} : Finset (Fin 30))) (swapEndpoint trace t false))

private theorem at_initial_color_block (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace)
    (p : Fin 4) (x : Fin 30) :
    blockOfPosition (trace.position x (blocks.cut p)) = cutRank p (blocks.color x) := by
  have h := blocks.color_at_cut p (trace.position x (blocks.cut p))
  change cutRank p (blocks.color (trace.order (blocks.cut p) ((trace.order (blocks.cut p)).symm x))) = _ at h
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

theorem original_at_A_entry_background (trace : AllowableHalfPeriod30)
    (blocks : ThreeBlockHalfPeriod30 trace) (tight : TightCriticalProfile30 trace) :
    let s := (firstTenCenterEntry30 trace 9).time.succ
    (∀ x : Fin 30, blocks.color x = 1 → (trace.position x s).val < 10) ∧
      (∀ x : Fin 30, blocks.color x = 2 → 20 ≤ (trace.position x s).val) := by
  let s := (firstTenCenterEntry30 trace 9).time.succ
  have view := (colorLeftView30_zero trace blocks).1
  have mid := tight_color_present_at_top_entry trace blocks tight 0
  change ∀ i : Fin 10, 10 ≤ (trace.position (firstTenLabel trace i) s).val ∧
    (trace.position (firstTenLabel trace i) s).val < 20 at mid
  have own (i : Fin 10) : blocks.color (firstTenLabel trace i) = 0 :=
    ((colorLeftView30 trace blocks 0).leftmost _).mp (by rw [view]; exact firstTenLabel_is_firstTen trace i)
  have future20 (i : Fin 10) :
      ∀ a b : Fin 436, a ≤ b → 20 ≤ (trace.position (firstTenLabel trace i) a).val →
        20 ≤ (trace.position (firstTenLabel trace i) b).val := by
    apply no_left_crossing_at_band_boundary trace _ 10 20 (Or.inr rfl)
    intro t left
    obtain ⟨j, _, pair⟩ := firstTen_left_motion trace i t left
    exact firstTen_pair_middle trace blocks tight 0 j i t pair
  have beforeBC : s ≤ blocks.cut 2 := by
    by_contra! late
    let x := firstTenLabel trace 9
    have atCut := at_initial_color_block trace blocks 2 x
    rw [own 9] at atCut
    have inside : 20 ≤ (trace.position x (blocks.cut 2)).val := by
      have table : ∀ p : Fin 30, blockOfPosition p = 2 → 20 ≤ p.val := by decide +kernel
      exact table _ atCut
    exact (not_lt_of_ge (future20 9 (blocks.cut 2) s late.le inside)) (mid 9).2
  have outer (x : Fin 30) (ne : blocks.color x ≠ 0) :
      (trace.position x s).val < 10 ∨ 20 ≤ (trace.position x s).val := by
    by_contra! no
    obtain ⟨i, eq⟩ := position_band_filled trace s (firstTenLabel trace) (firstTenLabel_injective trace)
      10 mid _ no.1 no.2
    have eq' := (trace.order s).symm.injective eq
    exact ne (eq' ▸ own i)
  have BC (x y : Fin 30) (hx : blocks.color x = 1) (hy : blocks.color y = 2) :
      trace.position x s < trace.position y s := by
    have distinct : x ≠ y := by intro h; rw [h, hy] at hx; contradiction
    obtain ⟨t, pair⟩ := trace.eachPair x y distinct
    change trace.swappedPair t = {x, y} at pair
    have later : (blocks.cut 2).val ≤ t.val := by
      by_contra! early
      by_cases e : t.val < (blocks.cut 1).val
      · have first : (blocks.cut 0).val ≤ t.val := by rw [blocks.first_cut]; exact Nat.zero_le _
        have h := (bichromatic_colors_at_phase trace blocks 0 t first e 2 y x
          (pair.trans (Finset.pair_comm _ _)) hy (by rw [hx]; decide)).2
        rcases h with h | h <;> contradiction
      · have h := (bichromatic_colors_at_phase trace blocks 1 t (Nat.le_of_not_gt e) early 1 x y pair
          hx (by rw [hy]; decide)).2
        rcases h with h | h <;> contradiction
    apply (side_order_before_pair trace false x y t pair s (Nat.le_trans beforeBC later)).mpr
    have startX := at_initial_color_block trace blocks 0 x
    have startY := at_initial_color_block trace blocks 0 y
    rw [hx, blocks.first_cut] at startX
    rw [hy, blocks.first_cut] at startY
    have table : ∀ p q : Fin 30, blockOfPosition p = 1 → blockOfPosition q = 2 → p < q := by decide +kernel
    exact table _ _ startX startY
  change (∀ x : Fin 30, blocks.color x = 1 → (trace.position x s).val < 10) ∧
    (∀ x : Fin 30, blocks.color x = 2 → 20 ≤ (trace.position x s).val)
  constructor
  · intro x hx
    rcases outer x (by rw [hx]; decide) with h | h
    · exact h
    let D := colorLeftView30 trace blocks 2
    let pos (i : Fin 10) := trace.position (firstTenLabel D.view i) s
    have size : (Finset.univ : Finset (Fin 10)).card ≤ (Finset.Ioi (trace.position x s)).card := by
      apply Finset.card_le_card_of_injOn pos
      · intro i _
        apply Finset.mem_Ioi.mpr
        exact BC _ _ hx ((D.leftmost _).mp (firstTenLabel_is_firstTen D.view i))
      · exact fun _ _ _ _ eq => firstTenLabel_injective D.view ((trace.order s).symm.injective eq)
    rw [Finset.card_univ, Fintype.card_fin, Fin.card_Ioi] at size
    omega
  · intro y hy
    rcases outer y (by rw [hy]; decide) with h | h
    · let D := colorLeftView30 trace blocks 1
      let pos (i : Fin 10) := trace.position (firstTenLabel D.view i) s
      have size : (Finset.univ : Finset (Fin 10)).card ≤ (Finset.Iio (trace.position y s)).card := by
        apply Finset.card_le_card_of_injOn pos
        · intro i _
          apply Finset.mem_Iio.mpr
          exact BC _ _ ((D.leftmost _).mp (firstTenLabel_is_firstTen D.view i)) hy
        · exact fun _ _ _ _ eq => firstTenLabel_injective D.view ((trace.order s).symm.injective eq)
      rw [Finset.card_univ, Fintype.card_fin, Fin.card_Iio] at size
      omega
    · exact h

theorem A_low_does_not_move_left_on_left_flank (trace : AllowableHalfPeriod30)
    (blocks : ThreeBlockHalfPeriod30 trace) (tight : TightCriticalProfile30 trace) (i : Fin 10)
    (t : Fin 435) (after : (firstTenCenterEntry30 trace 9).time.succ ≤ t.castSucc)
    (flank : (trace.position (firstTenLabel trace i) t.castSucc).val < 13) :
    (trace.position (firstTenLabel trace i) t.castSucc).val ≤ (trace.position (firstTenLabel trace i) t.succ).val := by
  by_contra! left
  obtain ⟨j, ij, pair⟩ := firstTen_left_motion trace i t left
  have yLess : trace.position (firstTenLabel trace j) t.castSucc < trace.position (firstTenLabel trace i) t.castSucc := by
    have init : trace.position (firstTenLabel trace j) 0 < trace.position (firstTenLabel trace i) 0 := by
      change (trace.position (firstTenLabel trace j) 0).val < (trace.position (firstTenLabel trace i) 0).val
      rw [firstTenLabel_position, firstTenLabel_position]
      change i.val < j.val at ij
      omega
    exact (side_order_before_pair trace false _ _ t pair t.castSucc (Nat.le_refl _)).mpr init
  by_cases high : 6 < j.val
  · let s := (firstTenCenterEntry30 trace 9).time.succ
    have wasHigh := (tight_top_four_present_at_top_entry trace blocks tight 0 j high.le).1
    have keep := top_keeps_boundary trace blocks tight 0 j high.le 13 (Or.inl rfl) s t.castSucc after wasHigh
    change 13 ≤ (trace.position (firstTenLabel trace j) t.castSucc).val at keep
    change (trace.position (firstTenLabel trace j) t.castSucc).val <
      (trace.position (firstTenLabel trace i) t.castSucc).val at yLess
    omega
  · have band := low_pair_center trace blocks tight 0 j i ij (Nat.le_of_not_gt high) t pair
    have inCenter := band_pair_pre_position trace (firstTenLabel trace i) (firstTenLabel trace j) t 13
      (pair.trans (Finset.pair_comm _ _)) band
    exact (not_lt_of_ge inCenter.1) flank

theorem has_position_change_of_pair (trace : AllowableHalfPeriod30) (x : Fin 30) (t : Fin 435)
    (hit : x ∈ trace.swappedPair t) :
    trace.position x t.castSucc ≠ trace.position x t.succ := by
  rw [side_pair_eq trace false t, Finset.mem_insert, Finset.mem_singleton] at hit
  rcases hit with h | h
  · have pos : trace.position x t.castSucc = (trace.gate t).castSucc := by rw [h]; exact sidePosition_near trace false t
    rw [position_step trace x t, pos, Equiv.swap_apply_left]
    intro eq
    have h := congrArg (fun i : Fin 30 => i.val) eq
    change (trace.gate t).val = (trace.gate t).val + 1 at h
    omega
  · have pos : trace.position x t.castSucc = (trace.gate t).succ := by rw [h]; exact sidePosition_far trace false t
    rw [position_step trace x t, pos, Equiv.swap_apply_right]
    intro eq
    have h := congrArg (fun i : Fin 30 => i.val) eq
    change (trace.gate t).val + 1 = (trace.gate t).val at h
    omega

/-- Transport across the A--C handoff from the inner left flank.
The outermost C label at its entry cut has a rank below the partner
that sends this A label out of the four-position center. -/
theorem A_inner_left_forces_C_outer (trace : AllowableHalfPeriod30)
    (blocks : ThreeBlockHalfPeriod30 trace) (tight : TightCriticalProfile30 trace)
    (i : Fin 7)
    (inner : (trace.position (firstTenLabel trace (lowRank30 i)) (firstTenCenterEntry30 trace 9).time.succ).val = 12) :
    let C := (colorLeftView30 trace blocks 2).view
    ∃ j : Fin 10, j < lowRank30 i.rev ∧
      (C.position (firstTenLabel C j) (firstTenCenterEntry30 C 9).time.succ).val = 19 := by
  let s := (firstTenCenterEntry30 trace 9).time.succ
  let x := firstTenLabel trace (lowRank30 i)
  let stop := firstTenCenterExit30 trace (lowRank30 i)
  let C := (colorLeftView30 trace blocks 2).view
  let sn := (firstTenCenterEntry30 C 9).time.succ
  let target := firstTenCenterEntry30 C (lowRank30 i.rev)
  have st : s ≤ stop.time.castSucc := by
    have order := (tight_center_entry_exit_order trace blocks tight 0).2
    have le : (firstTenCenterExit30 trace 9).time ≤ stop.time := order.antitone (Nat.le_of_lt_succ (lowRank30 i).isLt)
    exact (top_center_entry_before_exit_state trace).trans (show (firstTenCenterExit30 trace 9).time.castSucc ≤ stop.time.castSucc from le)
  have stopPos := (position_before_of_right_crossing trace x stop.time 17 stop.before (stop.after _ le_rfl)).1
  have endDiff : (trace.position x stop.time.castSucc).val ≠ 12 := by omega
  obtain ⟨w, sw, ww, prior, changes⟩ := exists_transition_between30
    (fun j => (trace.position x j).val ≠ 12) s stop.time.castSucc st (by exact not_not.mpr inner) endDiff
  have was (j : Fin 436) (lo : s ≤ j) (hi : j ≤ w.castSucc) :
      (trace.position x j).val = 12 := not_not.mp (prior j lo hi)
  have old := was w.castSucc sw le_rfl
  have notLeft := A_low_does_not_move_left_on_left_flank trace blocks tight (lowRank30 i) w sw (by
    change (trace.position x w.castSucc).val < 13
    omega)
  change (trace.position x w.castSucc).val ≤ (trace.position x w.succ).val at notLeft
  have enters : 13 ≤ (trace.position x w.succ).val := by omega
  have moved := position_before_of_right_crossing trace x w 13 (by omega) enters
  have newX : (trace.position x w.succ).val = 13 := moved.2.1
  have endpoint : x = swapEndpoint trace w false := moved.2.2
  let y := swapEndpoint trace w true
  have pair : trace.swappedPair w = {x, y} := by rw [side_pair_eq trace false w, endpoint]; rfl
  have gate : (trace.gate w).val = 12 := by
    have h := sidePosition_near trace false w
    rw [← endpoint] at h
    change trace.position x w.castSucc = (trace.gate w).castSucc at h
    rw [h] at old
    exact old
  have oldY : trace.position y w.castSucc = (trace.gate w).succ := sidePosition_far trace false w
  have newY : (trace.position y w.succ).val = 12 := by
    rw [position_step trace y w, oldY, Equiv.swap_apply_right]
    exact gate
  have background := original_at_A_entry_background trace blocks tight
  have yC : blocks.color y = 2 := by
    have notB : blocks.color y ≠ 1 := by
      intro hy
      have left := background.1 y hy
      change (trace.position y s).val < 10 at left
      have order := (precedes_at_interval_of_swap trace s (Fin.last 435) w (show s.val ≤ w.val from sw) w.isLt).1
      change trace.position (swapEndpoint trace w false) s < trace.position y s at order
      rw [← endpoint] at order
      change (trace.position x s).val < (trace.position y s).val at order
      change (trace.position x s).val = 12 at inner
      omega
    have notA : blocks.color y ≠ 0 := by
      intro hy
      have inA : initiallyFirstTen trace y := ((colorLeftView30 trace blocks 0).leftmost y).mpr hy
      obtain ⟨j, hj⟩ := exists_firstTenLabel trace y inA
      have order := (precedes_at_interval_of_swap trace 0 (Fin.last 435) w (Nat.zero_le _) w.isLt).1
      change (trace.position (swapEndpoint trace w false) 0).val < (trace.position y 0).val at order
      rw [← endpoint, ← hj] at order
      change (trace.position (firstTenLabel trace (lowRank30 i)) 0).val < (trace.position (firstTenLabel trace j) 0).val at order
      rw [firstTenLabel_position, firstTenLabel_position] at order
      have low : j < lowRank30 i := by change j.val < (lowRank30 i).val; omega
      have band := low_pair_center trace blocks tight 0 (lowRank30 i) j low
        (Nat.le_of_lt_succ i.isLt) w (by
        change trace.swappedPair w = {x, firstTenLabel trace j}
        rw [hj]
        exact pair)
      change 13 ≤ gateSmallerSide (trace.gate w) at band
      have l := le_trans band (min_le_left (trace.gate w).val _)
      omega
    have table : ∀ c : Color, c ≠ 0 → c ≠ 1 → c = 2 := by decide +kernel
    exact table _ notA notB
  have match' : stop.time = target.time := by
    have h := low_handoff_matching30 trace blocks tight 1 i.rev
    change target.time = (firstTenCenterExit30 trace (lowRank30 i.rev.rev)).time at h
    rw [Fin.rev_rev] at h
    exact h.symm
  obtain ⟨j, rank⟩ := exists_firstTenLabel C y (((colorLeftView30 trace blocks 2).leftmost y).mpr yC)
  have entryOrder := (tight_center_entry_exit_order trace blocks tight 2).1
  have yCPre : (C.position y w.castSucc).val = 16 := by
    change (trace.mirror.position y w.castSucc).val = 16
    rw [mirror_position, oldY, Fin.val_rev]
    change 30 - ((trace.gate w).val + 1 + 1) = 16
    omega
  have jEarlier : j < lowRank30 i.rev := by
    by_contra! le
    have tLe : w.castSucc ≤ (firstTenCenterEntry30 C j).time.castSucc := by
      have h : w.castSucc ≤ w.succ := Nat.le_succ _
      have after : stop.time.castSucc ≤ (firstTenCenterEntry30 C j).time.castSucc := by
        rw [match']
        exact entryOrder.monotone le
      exact h.trans (ww.trans after)
    have no := (firstTenCenterEntry30 C j).before _ tLe
    rw [rank, yCPre] at no
    omega
  have jLow : j.val ≤ 6 := by
    have small := jEarlier
    change j.val < i.rev.val at small
    have := i.rev.isLt
    omega
  have closeBeforeTop : w.succ ≤ sn := by
    have low : lowRank30 i.rev < (9 : Fin 10) := by
      change i.rev.val < 9
      have := i.rev.isLt
      omega
    have le : target.time < (firstTenCenterEntry30 C 9).time := entryOrder low
    rw [match'] at ww
    have short : target.time.castSucc ≤ sn := by
      change target.time.val ≤ (firstTenCenterEntry30 C 9).time.val + 1
      change target.time.val < (firstTenCenterEntry30 C 9).time.val at le
      omega
    exact ww.trans short
  have yAtStart : 17 ≤ (C.position (firstTenLabel C j) w.succ).val := by
    rw [rank]
    change 17 ≤ (trace.mirror.position y w.succ).val
    rw [mirror_position, Fin.val_rev, newY]
  have stays (u : Fin 436) (wu : w.succ ≤ u) (us : u ≤ sn) : 17 ≤ (C.position (firstTenLabel C j) u).val := by
    by_contra! left
    obtain ⟨t, wt, tu, prior, after⟩ := exists_transition_between30
      (fun q => (C.position (firstTenLabel C j) q).val < 17) w.succ u wu (Nat.not_lt.mpr yAtStart) left
    obtain ⟨b, high, _, enters⟩ := low_boundary_move_partner trace blocks tight 2 j t 17 (Or.inr rfl)
      (Nat.le_of_not_gt (prior _ wt le_rfl)) after
    have target := (tight_top_four_present_at_top_entry trace blocks tight 2 b high.le).2
    exact (not_lt_of_ge (top_keeps_boundary trace blocks tight 2 b high.le 17 (Or.inr rfl)
      t.succ sn (tu.trans us) enters)) target
  have Cleftmost_at_w (z : Fin 30) (cz : blocks.color z = 2) (zy : z ≠ y) :
      trace.position y w.succ < trace.position z w.succ := by
    have xz : x ≠ z := by
      intro eq
      have xc : blocks.color x = 0 :=
        ((colorLeftView30 trace blocks 0).leftmost x).mp (firstTenLabel_is_firstTen trace (lowRank30 i))
      rw [eq, cz] at xc
      contradiction
    have init : trace.position x s < trace.position z s := by
      have right := background.2 z cz
      change 20 ≤ (trace.position z s).val at right
      change (trace.position x s).val = 12 at inner
      change (trace.position x s).val < (trace.position z s).val
      omega
    have xLeft : trace.position x w.succ < trace.position z w.succ := by
      apply (relative_order_of_no_pair_between trace x z xz s w.succ (sw.trans (Nat.le_succ _)) ?_).mp init
      intro t st tw pair'
      by_cases eq : t = w
      · subst t
        have same := pair'.symm.trans pair
        rcases (unordered_pair_eq xz).mp same with h | h
        · exact zy h.2
        · exact (xz h.2.symm)
      · have strict : t < w := lt_of_le_of_ne (Fin.succ_le_succ_iff.mp tw) eq
        have before : t.succ ≤ w.castSucc := Nat.succ_le_of_lt strict
        have u := was t.castSucc st ((show t.castSucc ≤ t.succ from Nat.le_succ _).trans before)
        have v := was t.succ (st.trans (Nat.le_succ _)) before
        apply has_position_change_of_pair trace x t (by rw [pair']; simp)
        exact Fin.ext (u.trans v.symm)
    change (trace.position x w.succ).val < (trace.position z w.succ).val at xLeft
    change (trace.position y w.succ).val < (trace.position z w.succ).val
    omega
  have rightmost (a : Fin 10) (different : a ≠ j) :
      C.position (firstTenLabel C a) sn < C.position (firstTenLabel C j) sn := by
    by_cases high : 6 ≤ a.val
    · have h := (tight_top_four_present_at_top_entry trace blocks tight 2 a high).2
      have r := stays sn closeBeforeTop le_rfl
      change (C.position (firstTenLabel C a) sn).val < 17 at h
      change (C.position (firstTenLabel C a) sn).val < (C.position (firstTenLabel C j) sn).val
      omega
    have diff : firstTenLabel C a ≠ firstTenLabel C j :=
      fun eq => different (firstTenLabel_injective C eq)
    have cz : blocks.color (firstTenLabel C a) = 2 :=
      ((colorLeftView30 trace blocks 2).leftmost _).mp (firstTenLabel_is_firstTen C a)
    have init : C.position (firstTenLabel C a) w.succ < C.position (firstTenLabel C j) w.succ := by
      rw [rank]
      change trace.mirror.position (firstTenLabel C a) w.succ < trace.mirror.position y w.succ
      rw [mirror_position, mirror_position, Fin.rev_lt_rev]
      exact Cleftmost_at_w _ cz (rank ▸ diff)
    apply (relative_order_of_no_pair_between C _ _ diff w.succ sn closeBeforeTop ?_).mp init
    intro t wt ts pair'
    have depth : 13 ≤ gateSmallerSide (C.gate t) := by
      rcases lt_or_gt_of_ne different with alt | alt
      · exact low_pair_center trace blocks tight 2 j a alt jLow t (pair'.trans (Finset.pair_comm _ _))
      · exact low_pair_center trace blocks tight 2 a j alt (Nat.le_of_lt (Nat.lt_of_not_ge high)) t pair'
    have before := band_pair_pre_position C (firstTenLabel C j) (firstTenLabel C a) t 13
      (pair'.trans (Finset.pair_comm _ _)) depth
    exact (not_lt_of_ge (stays t.castSucc wt ((show t.castSucc ≤ t.succ from Nat.le_succ _).trans ts))) before.2
  have all := tight_color_present_at_top_entry trace blocks tight 2
  obtain ⟨a, far⟩ := position_band_filled C sn (firstTenLabel C) (firstTenLabel_injective C) 10 all 19 (by decide) (by decide)
  have aj : a = j := by
    by_contra ne
    have order := rightmost a ne
    rw [far] at order
    have mid := (all j).2
    exact (not_lt_of_ge (show (C.position (firstTenLabel C j) sn).val ≤ 19 from Nat.le_of_lt_succ mid)) order
  subst a
  exact ⟨j, jEarlier, congrArg (fun p : Fin 30 => p.val) far⟩

theorem sixth_A_left_forces_lowest_C_outer (trace : AllowableHalfPeriod30)
    (blocks : ThreeBlockHalfPeriod30 trace) (tight : TightCriticalProfile30 trace)
    (inner : (trace.position (firstTenLabel trace 5) (firstTenCenterEntry30 trace 9).time.succ).val = 12) :
    let C := (colorLeftView30 trace blocks 2).view
    (C.position (firstTenLabel C 0) (firstTenCenterEntry30 C 9).time.succ).val = 19 := by
  obtain ⟨j, low, outer⟩ := A_inner_left_forces_C_outer trace blocks tight (5 : Fin 7) inner
  have zero : j = 0 := by
    apply Fin.ext
    change j.val < 1 at low
    change j.val = 0
    omega
  rwa [zero] at outer

end HalvingLines
