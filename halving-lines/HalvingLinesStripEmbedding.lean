module

public import HalvingLinesStripModel

@[expose] public section


namespace HalvingLines
open AllowableHalfPeriod
set_option maxRecDepth 5000

noncomputable def firstTenBandEntry30 (V : AllowableHalfPeriod30) (a : Fin 10) :
    FirstRightCrossing30 V (firstTenLabel V a) 10 :=
  Classical.choice (exists_firstRightCrossing30 V _ _
    (by rw [firstTenLabel_position]; omega) (by rw [firstTenLabel_final_position]; omega))

noncomputable def firstTenBandExit30 (V : AllowableHalfPeriod30) (a : Fin 10) :
    LastRightCrossing30 V (firstTenLabel V a) 20 :=
  Classical.choice (exists_lastRightCrossing30 V _ _
    (by rw [firstTenLabel_position]; omega) (by rw [firstTenLabel_final_position]; omega))

/-- A label of a color cannot cross either boundary of the middle third
back to the left in that color's leftmost view. -/
theorem tight_middle_boundary_stays30 (trace : AllowableHalfPeriod30)
    (blocks : ThreeBlockHalfPeriod30 trace) (tight : TightCriticalProfile30 trace)
    (c : Color) (a : Fin 10) (k : ℕ) (boundary : k = 10 ∨ k = 20) :
    let V := (colorLeftView30 trace blocks c).view
    ∀ s u : Fin 436, s ≤ u → k ≤ (V.position (firstTenLabel V a) s).val →
      k ≤ (V.position (firstTenLabel V a) u).val := by
  let V := (colorLeftView30 trace blocks c).view
  apply no_left_crossing_at_band_boundary V _ 10 k boundary
  intro t left
  obtain ⟨b, ab, pair⟩ := firstTen_left_motion V a t left
  exact firstTen_pair_middle trace blocks tight c b a t pair

/-- Middle-third entries are increasing and exits decreasing by rank,
so the boundary replacements form queues of ranks. -/
theorem tight_middle_entry_exit_order30 (trace : AllowableHalfPeriod30)
    (blocks : ThreeBlockHalfPeriod30 trace) (tight : TightCriticalProfile30 trace) (c : Color) :
    let V := (colorLeftView30 trace blocks c).view
    StrictMono (fun a : Fin 10 => (firstTenBandEntry30 V a).time) ∧
      StrictAnti (fun a : Fin 10 => (firstTenBandExit30 V a).time) := by
  let V := (colorLeftView30 trace blocks c).view
  have ordered (a b : Fin 10) (ba : b < a) :
      (firstTenBandEntry30 V b).time < (firstTenBandEntry30 V a).time ∧
      (firstTenBandExit30 V a).time < (firstTenBandExit30 V b).time := by
    have distinct : firstTenLabel V a ≠ firstTenLabel V b :=
      fun eq => (ne_of_gt ba) (firstTenLabel_injective V eq)
    obtain ⟨t, pair⟩ := V.eachPair _ _ distinct
    have band := firstTen_pair_middle trace blocks tight c a b t pair
    have initial : precedes V 0 (firstTenLabel V a) (firstTenLabel V b) := by
      change (V.position (firstTenLabel V a) 0).val < (V.position (firstTenLabel V b) 0).val
      rw [firstTenLabel_position, firstTenLabel_position]
      change b.val < a.val at ba
      have := a.isLt
      omega
    have final : precedes V (Fin.last 435) (firstTenLabel V b) (firstTenLabel V a) := by
      change (V.position (firstTenLabel V b) (Fin.last 435)).val < (V.position (firstTenLabel V a) (Fin.last 435)).val
      rw [firstTenLabel_final_position, firstTenLabel_final_position]
      exact Nat.add_lt_add_left ba 20
    exact ⟨first_center_entry_lt_of_pair V _ _ 10 initial _ _ t pair band,
      last_center_exit_lt_of_pair V _ _ 10 final _ _ t pair band⟩
  exact ⟨fun a b ab => (ordered b a ab).1, fun a b ab => (ordered b a ab).2⟩

/-- The two queue times characterize actual boundary membership at every
state, rather than only the first or last crossing state. -/
theorem tight_middle_boundary_membership30 (trace : AllowableHalfPeriod30)
    (blocks : ThreeBlockHalfPeriod30 trace) (tight : TightCriticalProfile30 trace)
    (c : Color) (a : Fin 10) (j : Fin 436) :
    let V := (colorLeftView30 trace blocks c).view
    ((firstTenBandEntry30 V a).time.succ ≤ j ↔ 10 ≤ (V.position (firstTenLabel V a) j).val) ∧
      ((firstTenBandExit30 V a).time.succ ≤ j ↔ 20 ≤ (V.position (firstTenLabel V a) j).val) := by
  let V := (colorLeftView30 trace blocks c).view
  change ((firstTenBandEntry30 V a).time.succ ≤ j ↔ 10 ≤ (V.position (firstTenLabel V a) j).val) ∧
    ((firstTenBandExit30 V a).time.succ ≤ j ↔ 20 ≤ (V.position (firstTenLabel V a) j).val)
  constructor
  · constructor
    · intro after
      exact tight_middle_boundary_stays30 trace blocks tight c a 10 (Or.inl rfl)
        _ _ after (firstTenBandEntry30 V a).after
    · intro high
      by_contra! before
      have h := (firstTenBandEntry30 V a).before j (Nat.le_of_lt_succ before)
      omega
  · constructor
    · exact (firstTenBandExit30 V a).after j
    · intro high
      by_contra! before
      have h := tight_middle_boundary_stays30 trace blocks tight c a 20 (Or.inr rfl)
        j (firstTenBandExit30 V a).time.castSucc (Nat.le_of_lt_succ before) high
      have low := (firstTenBandExit30 V a).before
      change 20 ≤ (V.position (firstTenLabel V a) (firstTenBandExit30 V a).time.castSucc).val at h
      omega

private theorem lower_set_rank_count30 (P : Fin 10 → Prop) [DecidablePred P]
    (closed : ∀ a b, a ≤ b → P b → P a) (a : Fin 10) :
    P a ↔ a.val < (Finset.univ.filter P).card := by
  constructor
  · intro ha
    have subset : Finset.Iic a ⊆ Finset.univ.filter P := by
      intro b hb
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, closed b a (Finset.mem_Iic.mp hb) ha⟩
    have size := Finset.card_le_card subset
    rw [Fin.card_Iic] at size
    omega
  · intro high
    by_contra off
    have subset : Finset.univ.filter P ⊆ Finset.Iio a := by
      intro b hb
      by_contra! notLt
      have ba : a ≤ b := Nat.le_of_not_gt (by simpa only [Finset.mem_Iio, Fin.lt_def] using notLt)
      exact off (closed a b ba (Finset.mem_filter.mp hb).2)
    have size := Finset.card_le_card subset
    rw [Fin.card_Iio] at size
    omega

private theorem upper_set_rank_count30 (P : Fin 10 → Prop) [DecidablePred P]
    (closed : ∀ a b, a ≤ b → P a → P b) (a : Fin 10) :
    P a ↔ 10 - (Finset.univ.filter P).card ≤ a.val := by
  constructor
  · intro ha
    have subset : Finset.Ici a ⊆ Finset.univ.filter P := by
      intro b hb
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, closed a b (Finset.mem_Ici.mp hb) ha⟩
    have size := Finset.card_le_card subset
    rw [Fin.card_Ici] at size
    omega
  · intro high
    by_contra off
    have subset : Finset.univ.filter P ⊆ Finset.Ioi a := by
      intro b hb
      by_contra! notGt
      have ba : b ≤ a := Nat.le_of_not_gt (by simpa only [Finset.mem_Ioi, Fin.lt_def] using notGt)
      exact off (closed b a ba (Finset.mem_filter.mp hb).2)
    have size := Finset.card_le_card subset
    rw [Fin.card_Ioi] at size
    have := a.isLt
    omega

/-- The number of middle-third entries determines the entered ranks exactly. -/
theorem tight_band_entered_rank_count30 (trace : AllowableHalfPeriod30)
    (blocks : ThreeBlockHalfPeriod30 trace) (tight : TightCriticalProfile30 trace)
    (c : Color) (j : Fin 436) (a : Fin 10) :
    let V := (colorLeftView30 trace blocks c).view
    10 ≤ (V.position (firstTenLabel V a) j).val ↔
      a.val < (Finset.univ.filter fun b : Fin 10 => 10 ≤ (V.position (firstTenLabel V b) j).val).card := by
  let V := (colorLeftView30 trace blocks c).view
  change 10 ≤ (V.position (firstTenLabel V a) j).val ↔ a.val <
    (Finset.univ.filter fun b : Fin 10 => 10 ≤ (V.position (firstTenLabel V b) j).val).card
  refine lower_set_rank_count30 (fun b : Fin 10 => 10 ≤ (V.position (firstTenLabel V b) j).val) ?_ a
  intro b d bd entered
  have before := (tight_middle_entry_exit_order30 trace blocks tight c).1.monotone bd
  have after := ((tight_middle_boundary_membership30 trace blocks tight c d j).1).mpr entered
  apply ((tight_middle_boundary_membership30 trace blocks tight c b j).1).mp
  exact (Fin.succ_le_succ_iff.mpr before).trans after

/-- The number of exits determines the released ranks exactly: they are
the highest ranks, in decreasing release order. -/
theorem tight_band_exited_rank_count30 (trace : AllowableHalfPeriod30)
    (blocks : ThreeBlockHalfPeriod30 trace) (tight : TightCriticalProfile30 trace)
    (c : Color) (j : Fin 436) (a : Fin 10) :
    let V := (colorLeftView30 trace blocks c).view
    20 ≤ (V.position (firstTenLabel V a) j).val ↔
      10 - (Finset.univ.filter fun b : Fin 10 => 20 ≤ (V.position (firstTenLabel V b) j).val).card ≤ a.val := by
  let V := (colorLeftView30 trace blocks c).view
  change 20 ≤ (V.position (firstTenLabel V a) j).val ↔ 10 -
    (Finset.univ.filter fun b : Fin 10 => 20 ≤ (V.position (firstTenLabel V b) j).val).card ≤ a.val
  refine upper_set_rank_count30 (fun b : Fin 10 => 20 ≤ (V.position (firstTenLabel V b) j).val) ?_ a
  intro b d bd exited
  have before := (tight_middle_entry_exit_order30 trace blocks tight c).2.antitone bd
  have after := ((tight_middle_boundary_membership30 trace blocks tight c b j).2).mpr exited
  apply ((tight_middle_boundary_membership30 trace blocks tight c d j).2).mp
  exact (Fin.succ_le_succ_iff.mpr before).trans after

end HalvingLines
