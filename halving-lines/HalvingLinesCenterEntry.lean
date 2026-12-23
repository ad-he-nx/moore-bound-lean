module

public import HalvingLinesRound4Ranks

@[expose] public section

set_option backward.privateInPublic true


namespace HalvingLines

open AllowableHalfPeriod

theorem position_before_of_right_crossing (trace : AllowableHalfPeriod30) (x : Fin 30)
    (t : Fin 435) (k : ℕ) (before : (trace.position x t.castSucc).val < k)
    (after : k ≤ (trace.position x t.succ).val) :
    (trace.position x t.castSucc).val + 1 = k ∧
      (trace.position x t.succ).val = k ∧ x = swapEndpoint trace t false := by
  rw [position_step] at after
  by_cases left : trace.position x t.castSucc = (trace.gate t).castSucc
  · rw [left, Equiv.swap_apply_left] at after
    rw [left] at before
    have val : (trace.gate t).val + 1 = k := by
      change (trace.gate t).val < k at before
      change k ≤ (trace.gate t).val + 1 at after
      omega
    rw [left, position_step, left, Equiv.swap_apply_left]
    exact ⟨val, val, (trace.order t.castSucc).symm_apply_eq.mp left⟩
  by_cases right : trace.position x t.castSucc = (trace.gate t).succ
  · rw [right, Equiv.swap_apply_right] at after
    rw [right] at before
    change (trace.gate t).val + 1 < k at before
    change k ≤ (trace.gate t).val at after
    omega
  · rw [Equiv.swap_apply_of_ne_of_ne left right] at after
    omega

/-- The first crossing into a range of positions from the left. -/
structure FirstRightCrossing30 (trace : AllowableHalfPeriod30) (x : Fin 30) (k : ℕ) where
  time : Fin 435
  before (j : Fin 436) : j ≤ time.castSucc → (trace.position x j).val < k
  after : k ≤ (trace.position x time.succ).val

/-- The last crossing of a threshold from the left. -/
structure LastRightCrossing30 (trace : AllowableHalfPeriod30) (x : Fin 30) (k : ℕ) where
  time : Fin 435
  before : (trace.position x time.castSucc).val < k
  after (j : Fin 436) : time.succ ≤ j → k ≤ (trace.position x j).val

theorem exists_firstRightCrossing30 (trace : AllowableHalfPeriod30) (x : Fin 30) (k : ℕ)
    (initial : (trace.position x 0).val < k) (final : k ≤ (trace.position x (Fin.last 435)).val) :
    Nonempty (FirstRightCrossing30 trace x k) := by
  obtain ⟨t, before, after⟩ := exists_first_transition30
    (fun j => k ≤ (trace.position x j).val) (by omega) final
  exact ⟨⟨t, fun j hj => Nat.lt_of_not_ge (before j hj), after⟩⟩

theorem exists_lastRightCrossing30 (trace : AllowableHalfPeriod30) (x : Fin 30) (k : ℕ)
    (initial : (trace.position x 0).val < k) (final : k ≤ (trace.position x (Fin.last 435)).val) :
    Nonempty (LastRightCrossing30 trace x k) := by
  obtain ⟨t, before, after⟩ := exists_first_transition30
    (fun j : Fin 436 => (trace.position x j.rev).val < k)
    (by simpa using Nat.not_lt.mpr final) (by simpa using initial)
  refine ⟨⟨t.rev, ?_, ?_⟩⟩
  · simpa only [Fin.rev_succ] using after
  · intro j hj
    apply Nat.le_of_not_gt
    have le : j.rev ≤ t.castSucc := by
      simpa only [Fin.rev_succ, Fin.rev_rev] using Fin.rev_le_rev.mpr hj
    simpa using before j.rev le

private theorem pair_pre_positions (trace : AllowableHalfPeriod30) (x : Fin 30) (t : Fin 435)
    (hit : x ∈ trace.swappedPair t) :
    trace.position x t.castSucc = (trace.gate t).castSucc ∨
      trace.position x t.castSucc = (trace.gate t).succ := by
  simpa [AllowableHalfPeriod.swappedPair, AllowableHalfPeriod.position, Equiv.symm_apply_eq] using hit

theorem band_pair_pre_position (trace : AllowableHalfPeriod30) (a b : Fin 30) (t : Fin 435)
    (k : ℕ) (pair : trace.swappedPair t = {a, b}) (band : k ≤ gateSmallerSide (trace.gate t)) :
    k ≤ (trace.position a t.castSucc).val ∧ (trace.position a t.castSucc).val < 30 - k := by
  have hit : a ∈ trace.swappedPair t := by rw [pair]; simp
  have low := le_trans band (min_le_left (trace.gate t).val _)
  have high := le_trans band (min_le_right (trace.gate t).val _)
  rcases pair_pre_positions trace a t hit with p | p
  · rw [p]
    change k ≤ (trace.gate t).val ∧ (trace.gate t).val < 30 - k
    omega
  · rw [p]
    change k ≤ (trace.gate t).val + 1 ∧ (trace.gate t).val + 1 < 30 - k
    omega

/-- Two labels that swap inside a center reach its first position in
their initial right-to-left order. -/
theorem first_center_entry_lt_of_pair (trace : AllowableHalfPeriod30) (a b : Fin 30)
    (k : ℕ) (order : precedes trace 0 a b) (crossA : FirstRightCrossing30 trace a k)
    (crossB : FirstRightCrossing30 trace b k) (t : Fin 435)
    (pair : trace.swappedPair t = {a, b}) (band : k ≤ gateSmallerSide (trace.gate t)) :
    crossB.time < crossA.time := by
  by_contra! le
  have within := band_pair_pre_position trace a b t k pair band
  have after : crossA.time.val < t.val := by
    by_contra! opposite
    have h := crossA.before t.castSucc opposite
    omega
  have leftOf := (precedes_before_pair30 trace a b t pair crossA.time.castSucc (by
    change crossA.time.val ≤ t.val; omega)).mpr order
  have lastLeft := position_before_of_right_crossing trace a crossA.time k
    (crossA.before _ le_rfl) crossA.after
  have otherLeft := crossB.before crossA.time.castSucc le
  change (trace.position a crossA.time.castSucc).val < (trace.position b crossA.time.castSucc).val at leftOf
  omega

/-- Two labels that swap inside a center cross its right boundary for
the last time in their final right-to-left order. -/
theorem last_center_exit_lt_of_pair (trace : AllowableHalfPeriod30) (a b : Fin 30)
    (k : ℕ) (order : precedes trace (Fin.last 435) b a) (crossA : LastRightCrossing30 trace a (30 - k))
    (crossB : LastRightCrossing30 trace b (30 - k)) (t : Fin 435)
    (pair : trace.swappedPair t = {a, b}) (band : k ≤ gateSmallerSide (trace.gate t)) :
    crossA.time < crossB.time := by
  by_contra! le
  have within := band_pair_pre_position trace a b t k pair band
  have before : t.val < crossA.time.succ.val := by
    by_contra! opposite
    have h := crossA.after t.castSucc opposite
    omega
  have reversed : trace.swappedPair t = {b, a} := pair.trans (Finset.pair_comm _ _)
  have leftOf := (precedes_after_pair30 trace b a t reversed crossA.time.succ before).mpr order
  have firstRight := position_before_of_right_crossing trace a crossA.time (30 - k)
    crossA.before (crossA.after _ le_rfl)
  have otherRight := crossB.after crossA.time.succ (Fin.succ_le_succ_iff.mpr le)
  change (trace.position b crossA.time.succ).val < (trace.position a crossA.time.succ).val at leftOf
  omega

theorem firstTenLabel_final_position (trace : AllowableHalfPeriod30) (i : Fin 10) :
    (trace.position (firstTenLabel trace i) (Fin.last 435)).val = 20 + i.val := by
  have reverse := sidePosition_final trace false (firstTenLabel trace i)
  change trace.position (firstTenLabel trace i) (Fin.last 435) =
    (trace.position (firstTenLabel trace i) 0).rev at reverse
  rw [reverse, Fin.val_rev]
  rw [firstTenLabel_position]
  omega

noncomputable def firstTenCenterEntry30 (trace : AllowableHalfPeriod30) (i : Fin 10) :
    FirstRightCrossing30 trace (firstTenLabel trace i) 13 :=
  Classical.choice (exists_firstRightCrossing30 trace _ _ (by rw [firstTenLabel_position]; omega)
    (by rw [firstTenLabel_final_position]; omega))

noncomputable def firstTenCenterExit30 (trace : AllowableHalfPeriod30) (i : Fin 10) :
    LastRightCrossing30 trace (firstTenLabel trace i) 17 :=
  Classical.choice (exists_lastRightCrossing30 trace _ _ (by rw [firstTenLabel_position]; omega)
    (by rw [firstTenLabel_final_position]; omega))

/-- In the leftmost view of each color, entries into the four-position
center are strictly increasing by rank, and final exits strictly decrease. -/
theorem tight_center_entry_exit_order (trace : AllowableHalfPeriod30)
    (blocks : ThreeBlockHalfPeriod30 trace) (tight : TightCriticalProfile30 trace) (c : Color) :
    let D := (colorLeftView30 trace blocks c).view
    StrictMono (fun i : Fin 10 => (firstTenCenterEntry30 D i).time) ∧
      StrictAnti (fun i : Fin 10 => (firstTenCenterExit30 D i).time) := by
  let data := colorLeftView30 trace blocks c
  let D := data.view
  let entry (i : Fin 10) := (firstTenCenterEntry30 D i).time
  let exit (i : Fin 10) := (firstTenCenterExit30 D i).time
  have ordered (a b : Fin 10) (ba : b < a)
      (both : a.val ≤ 6 ∨ 6 ≤ b.val) : entry b < entry a ∧ exit a < exit b := by
    have original : ∃ t : Fin 435, 13 ≤ gateSmallerSide (trace.gate t) ∧ trace.swappedPair t =
        {firstTenLabel D a, firstTenLabel D b} := by
      rcases both with low | high
      · exact tight_lower_rank_pair_in_band trace blocks tight 2 c a b ba (by
          change a.val < 7
          omega)
      · obtain ⟨t, gate, pair⟩ := tight_top_four_pairs_in_center trace blocks tight c a b ba high
        exact ⟨t, (centeredBand_iff 13 (by decide) _).mp gate, pair⟩
    obtain ⟨t, band, pair⟩ := original
    let u := data.step.symm t
    have step : data.step u = t := data.step.apply_symm_apply t
    have atBand : 13 ≤ gateSmallerSide (D.gate u) := by
      change 13 ≤ gateSmallerSide (data.view.gate u)
      rw [data.depth u, step]
      exact band
    have atPair : D.swappedPair u = {firstTenLabel D a, firstTenLabel D b} := by
      change data.view.swappedPair u = _
      rw [data.pairs u, step, pair]
    have initial : precedes D 0 (firstTenLabel D a) (firstTenLabel D b) := by
      change (D.position (firstTenLabel D a) 0).val < (D.position (firstTenLabel D b) 0).val
      rw [firstTenLabel_position, firstTenLabel_position]
      omega
    have final : precedes D (Fin.last 435) (firstTenLabel D b) (firstTenLabel D a) := by
      change (D.position (firstTenLabel D b) (Fin.last 435)).val <
        (D.position (firstTenLabel D a) (Fin.last 435)).val
      rw [firstTenLabel_final_position, firstTenLabel_final_position]
      omega
    exact ⟨first_center_entry_lt_of_pair D _ _ 13 initial _ _ u atPair atBand,
      last_center_exit_lt_of_pair D _ _ 13 final _ _ u atPair atBand⟩
  have all (a b : Fin 10) (ba : b < a) : entry b < entry a ∧ exit a < exit b := by
    by_cases within : a.val ≤ 6 ∨ 6 ≤ b.val
    · exact ordered a b ba within
    · have left := ordered (6 : Fin 10) b (by
        change b.val < 6
        omega) (Or.inl le_rfl)
      have right := ordered a (6 : Fin 10) (by
        change 6 < a.val
        omega) (Or.inr le_rfl)
      exact ⟨left.1.trans right.1, right.2.trans left.2⟩
  exact ⟨fun a b ab => (all b a ab).1, fun a b ab => (all b a ab).2⟩

theorem firstTen_left_motion (V : AllowableHalfPeriod30) (a : Fin 10) (t : Fin 435)
    (leftMove : (V.position (firstTenLabel V a) t.succ).val <
      (V.position (firstTenLabel V a) t.castSucc).val) :
    ∃ b : Fin 10, a < b ∧ V.swappedPair t = {firstTenLabel V b, firstTenLabel V a} := by
  let x := firstTenLabel V a
  change (V.position x t.succ).val < (V.position x t.castSucc).val at leftMove
  have atRight : V.position x t.castSucc = (V.gate t).succ := by
    have step := position_step V x t
    rw [step] at leftMove
    by_contra! right
    by_cases left : V.position x t.castSucc = (V.gate t).castSucc
    · rw [left, Equiv.swap_apply_left] at leftMove
      exact (not_lt_of_ge (Nat.le_succ (V.gate t).val)) leftMove
    · rw [Equiv.swap_apply_of_ne_of_ne left right] at leftMove
      exact (lt_irrefl _) leftMove
  have endpoint : x = swapEndpoint V t true := (V.order t.castSucc).symm_apply_eq.mp atRight
  let y := swapEndpoint V t false
  have pair : V.swappedPair t = {y, x} := by
    change ({swapEndpoint V t false, swapEndpoint V t true} : Finset (Fin 30)) = _
    rw [endpoint]
  have starts := (precedes_at_interval_of_swap V 0 (Fin.last 435) t (Nat.zero_le _) t.isLt).1
  change (V.position y 0).val < (V.position (swapEndpoint V t true) 0).val at starts
  rw [← endpoint, show x = firstTenLabel V a from rfl, firstTenLabel_position] at starts
  have first : initiallyFirstTen V y := by
    change (V.position y 0).val < 10
    omega
  obtain ⟨b, hb⟩ := exists_firstTenLabel V y first
  have ab : a < b := by
    rw [← hb, firstTenLabel_position] at starts
    change a.val < b.val
    omega
  exact ⟨b, ab, pair.trans (by rw [hb])⟩

theorem top_four_left_motion (trace : AllowableHalfPeriod30)
    (blocks : ThreeBlockHalfPeriod30 trace) (tight : TightCriticalProfile30 trace) (c : Color)
    (a : Fin 10) (top : 6 ≤ a.val) (t : Fin 435) :
    let D := colorLeftView30 trace blocks c
    let x := firstTenLabel D.view a
    (D.view.position x t.succ).val < (D.view.position x t.castSucc).val →
      13 ≤ gateSmallerSide (D.view.gate t) := by
  let D := colorLeftView30 trace blocks c
  let V := D.view
  let x := firstTenLabel V a
  change (V.position x t.succ).val < (V.position x t.castSucc).val →
    13 ≤ gateSmallerSide (V.gate t)
  intro leftMove
  obtain ⟨b, ab, pair⟩ := firstTen_left_motion V a t leftMove
  obtain ⟨u, gate, otherPair⟩ := tight_top_four_pairs_in_center trace blocks tight c b a ab top
  have same : D.step t = u := trace.noRepeat ((D.pairs t).symm.trans (pair.trans otherPair.symm))
  rw [show gateSmallerSide (V.gate t) = gateSmallerSide (trace.gate (D.step t)) from D.depth t, same]
  exact (centeredBand_iff 13 (by decide) _).mp gate

theorem no_left_crossing_at_band_boundary (D : AllowableHalfPeriod30) (x : Fin 30)
    (depth k : ℕ) (boundary : k = depth ∨ k = 30 - depth)
    (leftInside : ∀ t : Fin 435, (D.position x t.succ).val < (D.position x t.castSucc).val →
      depth ≤ gateSmallerSide (D.gate t)) :
    ∀ s u : Fin 436, s ≤ u → k ≤ (D.position x s).val → k ≤ (D.position x u).val := by
  let high (j : Fin 436) : ℕ := if k ≤ (D.position x j).val then 1 else 0
  have increase : Monotone high := by
    apply Fin.monotone_iff_le_succ.mpr
    intro t
    by_cases before : k ≤ (D.position x t.castSucc).val
    · have after : k ≤ (D.position x t.succ).val := by
        by_contra! below
        have decrease : (D.position x t.succ).val < (D.position x t.castSucc).val := by omega
        have inside := leftInside t decrease
        have step := position_step D x t
        rw [step] at below
        by_cases right : D.position x t.castSucc = (D.gate t).succ
        · rw [right, Equiv.swap_apply_right] at below
          rw [right] at before
          change (D.gate t).val < k at below
          change k ≤ (D.gate t).val + 1 at before
          have l := le_trans inside (min_le_left (D.gate t).val (28 - (D.gate t).val))
          have r := le_trans inside (min_le_right (D.gate t).val (28 - (D.gate t).val))
          rcases boundary with h | h <;> omega
        · by_cases left : D.position x t.castSucc = (D.gate t).castSucc
          · rw [left, Equiv.swap_apply_left] at below
            rw [left] at before
            change (D.gate t).val + 1 < k at below
            change k ≤ (D.gate t).val at before
            omega
          · rw [Equiv.swap_apply_of_ne_of_ne left right] at below
            omega
      simp [high, before, after]
    · simp [high, before]
  change ∀ s u : Fin 436, s ≤ u → k ≤ (D.position x s).val → k ≤ (D.position x u).val
  intro s u su before
  have count := increase su
  by_contra! after
  simp [high, before, Nat.not_le.mpr after] at count

theorem top_center_entry_le_exit (D : AllowableHalfPeriod30) :
    (firstTenCenterEntry30 D 9).time ≤ (firstTenCenterExit30 D 9).time := by
  let entry := firstTenCenterEntry30 D 9
  let exit := firstTenCenterExit30 D 9
  change entry.time ≤ exit.time
  by_contra! wrong
  have cap := entry.before exit.time.castSucc wrong.le
  have boundary := position_before_of_right_crossing D (firstTenLabel D 9) exit.time 17
    exit.before (exit.after _ le_rfl)
  omega

/-- The four highest ranks remain in the four-position center from the
highest rank's first entry through the state before its last exit. -/
theorem tight_top_four_through_center (trace : AllowableHalfPeriod30)
    (blocks : ThreeBlockHalfPeriod30 trace) (tight : TightCriticalProfile30 trace) (c : Color)
    (s : Fin 436)
    (afterEntry : (firstTenCenterEntry30 (colorLeftView30 trace blocks c).view 9).time.succ ≤ s)
    (beforeExit : s ≤ (firstTenCenterExit30 (colorLeftView30 trace blocks c).view 9).time.castSucc)
    (i : Fin 10) (top : 6 ≤ i.val) :
    let D := (colorLeftView30 trace blocks c).view
    13 ≤ (D.position (firstTenLabel D i) s).val ∧ (D.position (firstTenLabel D i) s).val < 17 := by
  let D := (colorLeftView30 trace blocks c).view
  let entry (i : Fin 10) := firstTenCenterEntry30 D i
  let exit (i : Fin 10) := firstTenCenterExit30 D i
  have order := tight_center_entry_exit_order trace blocks tight c
  have iLe : i ≤ (9 : Fin 10) := Nat.le_of_lt_succ i.isLt
  have entered : (entry i).time.succ ≤ s :=
    (Fin.succ_le_succ_iff.mpr (order.1.monotone iLe)).trans afterEntry
  have later : s ≤ (exit i).time.castSucc :=
    beforeExit.trans (show (exit 9).time.castSucc ≤ (exit i).time.castSucc from order.2.antitone iLe)
  change 13 ≤ (D.position (firstTenLabel D i) s).val ∧ (D.position (firstTenLabel D i) s).val < 17
  refine ⟨no_left_crossing_at_band_boundary D (firstTenLabel D i) 13 13 (Or.inl rfl)
    (top_four_left_motion trace blocks tight c i top) (entry i).time.succ s entered (entry i).after, ?_⟩
  by_contra! tooFar
  exact (Nat.not_le.mpr (exit i).before)
    (no_left_crossing_at_band_boundary D (firstTenLabel D i) 13 17 (Or.inr rfl)
      (top_four_left_motion trace blocks tight c i top) s (exit i).time.castSucc later tooFar)

theorem top_center_entry_before_exit_state (D : AllowableHalfPeriod30) :
    (firstTenCenterEntry30 D 9).time.succ ≤ (firstTenCenterExit30 D 9).time.castSucc := by
  let a := firstTenCenterEntry30 D 9
  let b := firstTenCenterExit30 D 9
  have le := top_center_entry_le_exit D
  have ne : a.time ≠ b.time := by
    intro eq
    have atEntry := (position_before_of_right_crossing D _ a.time 13 (a.before _ le_rfl) a.after).2.1
    have atExit := (position_before_of_right_crossing D _ b.time 17 b.before (b.after _ le_rfl)).2.1
    rw [eq] at atEntry
    omega
  have strict : a.time < b.time := lt_of_le_of_ne le ne
  exact Nat.succ_le_of_lt strict

/-- At the first entry of the highest rank, the four highest ranks fill
the four-position center. -/
theorem tight_top_four_present_at_top_entry (trace : AllowableHalfPeriod30)
    (blocks : ThreeBlockHalfPeriod30 trace) (tight : TightCriticalProfile30 trace) (c : Color) :
    let D := (colorLeftView30 trace blocks c).view
    let s := (firstTenCenterEntry30 D 9).time.succ
    ∀ i : Fin 10, 6 ≤ i.val →
      13 ≤ (D.position (firstTenLabel D i) s).val ∧ (D.position (firstTenLabel D i) s).val < 17 :=
  tight_top_four_through_center trace blocks tight c _ le_rfl (top_center_entry_before_exit_state _)

theorem firstTen_pair_middle (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace)
    (tight : TightCriticalProfile30 trace) (c : Color) (a b : Fin 10) (t : Fin 435)
    (pair : (colorLeftView30 trace blocks c).view.swappedPair t =
      {firstTenLabel (colorLeftView30 trace blocks c).view a,
       firstTenLabel (colorLeftView30 trace blocks c).view b}) :
    10 ≤ gateSmallerSide ((colorLeftView30 trace blocks c).view.gate t) := by
  let D := colorLeftView30 trace blocks c
  let v := D.step t
  have colors (x : Fin 30) (mem : x ∈ trace.swappedPair v) : blocks.color x = c := by
    rw [← D.pairs, pair, Finset.mem_insert, Finset.mem_singleton] at mem
    rcases mem with h | h
    · exact h ▸ (D.leftmost _).mp (firstTenLabel_is_firstTen D.view a)
    · exact h ▸ (D.leftmost _).mp (firstTenLabel_is_firstTen D.view b)
  have cl := colors (swapEndpoint trace v false) (by simp [AllowableHalfPeriod.swappedPair, swapEndpoint])
  have cr := colors (swapEndpoint trace v true) (by simp [AllowableHalfPeriod.swappedPair, swapEndpoint])
  have mid := same_color_swaps_in_middle_third trace blocks (tight (9 : Fin 13)) v (cl.trans cr.symm)
  rw [D.depth t]
  change 10 ≤ gateSmallerSide (trace.gate v)
  exact le_min mid.1 (by omega)

private noncomputable def firstTenMiddleEntry (trace : AllowableHalfPeriod30) (i : Fin 10) :
    FirstRightCrossing30 trace (firstTenLabel trace i) 10 :=
  Classical.choice (exists_firstRightCrossing30 trace _ _ (by rw [firstTenLabel_position]; omega)
    (by rw [firstTenLabel_final_position]; omega))

private noncomputable def firstTenMiddleExit (trace : AllowableHalfPeriod30) (i : Fin 10) :
    LastRightCrossing30 trace (firstTenLabel trace i) 20 :=
  Classical.choice (exists_lastRightCrossing30 trace _ _ (by rw [firstTenLabel_position]; omega)
    (by rw [firstTenLabel_final_position]; omega))

/-- The whole color occupies the middle third throughout the highest
rank's stay in the four-position center. -/
theorem tight_color_through_top_center (trace : AllowableHalfPeriod30)
    (blocks : ThreeBlockHalfPeriod30 trace) (tight : TightCriticalProfile30 trace) (c : Color)
    (s : Fin 436)
    (afterEntry : (firstTenCenterEntry30 (colorLeftView30 trace blocks c).view 9).time.succ ≤ s)
    (beforeExit : s ≤ (firstTenCenterExit30 (colorLeftView30 trace blocks c).view 9).time.castSucc) :
    let D := (colorLeftView30 trace blocks c).view
    ∀ i : Fin 10, 10 ≤ (D.position (firstTenLabel D i) s).val ∧
      (D.position (firstTenLabel D i) s).val < 20 := by
  let D := (colorLeftView30 trace blocks c).view
  let entry (i : Fin 10) := firstTenMiddleEntry D i
  let exit (i : Fin 10) := firstTenMiddleExit D i
  let topEntry := firstTenCenterEntry30 D 9
  let topExit := firstTenCenterExit30 D 9
  have topIn : (entry 9).time.succ ≤ s := by
    by_contra! h
    have cap := (entry 9).before topEntry.time.succ (afterEntry.trans (Nat.le_of_lt_succ h))
    have reached := topEntry.after
    omega
  have topOut : s ≤ (exit 9).time.castSucc := by
    by_contra! h
    have cap := (exit 9).after topExit.time.castSucc
      ((show (exit 9).time.succ ≤ s from Nat.succ_le_of_lt h).trans beforeExit)
    have low := topExit.before
    omega
  have order (a b : Fin 10) (ba : b < a) : (entry b).time < (entry a).time ∧
      (exit a).time < (exit b).time := by
    have ne : firstTenLabel D a ≠ firstTenLabel D b :=
      fun eq => (ne_of_gt ba) (firstTenLabel_injective D eq)
    obtain ⟨t, pair⟩ := D.eachPair _ _ ne
    have band := firstTen_pair_middle trace blocks tight c a b t pair
    have initial : precedes D 0 (firstTenLabel D a) (firstTenLabel D b) := by
      change (D.position (firstTenLabel D a) 0).val < (D.position (firstTenLabel D b) 0).val
      rw [firstTenLabel_position, firstTenLabel_position]
      omega
    have final : precedes D (Fin.last 435) (firstTenLabel D b) (firstTenLabel D a) := by
      change (D.position (firstTenLabel D b) (Fin.last 435)).val <
        (D.position (firstTenLabel D a) (Fin.last 435)).val
      rw [firstTenLabel_final_position, firstTenLabel_final_position]
      omega
    exact ⟨first_center_entry_lt_of_pair D _ _ 10 initial _ _ t pair band,
      last_center_exit_lt_of_pair D _ _ 10 final _ _ t pair band⟩
  have moves (i : Fin 10) (t : Fin 435) (left : (D.position (firstTenLabel D i) t.succ).val <
      (D.position (firstTenLabel D i) t.castSucc).val) : 10 ≤ gateSmallerSide (D.gate t) := by
    obtain ⟨a, _, pair⟩ := firstTen_left_motion D i t left
    exact firstTen_pair_middle trace blocks tight c a i t pair
  change ∀ i : Fin 10, 10 ≤ (D.position (firstTenLabel D i) s).val ∧
    (D.position (firstTenLabel D i) s).val < 20
  intro i
  have times : (entry i).time.succ ≤ s ∧ s ≤ (exit i).time.castSucc := by
    by_cases hi : i = 9
    · subst i
      exact ⟨topIn, topOut⟩
    · have bound : i < (9 : Fin 10) := lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) hi
      exact ⟨(Fin.succ_le_succ_iff.mpr (order 9 i bound).1.le).trans topIn,
        topOut.trans (show (exit 9).time.castSucc ≤ (exit i).time.castSucc from (order 9 i bound).2.le)⟩
  refine ⟨no_left_crossing_at_band_boundary D _ 10 10 (Or.inl rfl) (moves i) _ _ times.1 (entry i).after, ?_⟩
  by_contra! tooFar
  exact (Nat.not_le.mpr (exit i).before)
    (no_left_crossing_at_band_boundary D _ 10 20 (Or.inr rfl) (moves i) _ _ times.2 tooFar)

/-- At the highest rank's entry, all ten labels of the color occupy the middle third. -/
theorem tight_color_present_at_top_entry (trace : AllowableHalfPeriod30)
    (blocks : ThreeBlockHalfPeriod30 trace) (tight : TightCriticalProfile30 trace) (c : Color) :
    let D := (colorLeftView30 trace blocks c).view
    let s := (firstTenCenterEntry30 D 9).time.succ
    ∀ i : Fin 10, 10 ≤ (D.position (firstTenLabel D i) s).val ∧
      (D.position (firstTenLabel D i) s).val < 20 :=
  tight_color_through_top_center trace blocks tight c _ le_rfl (top_center_entry_before_exit_state _)

end HalvingLines
