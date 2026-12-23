module

public import HalvingLinesStripEmbedding

@[expose] public section


namespace HalvingLines
open AllowableHalfPeriod
set_option maxRecDepth 5000
set_option maxHeartbeats 700000

noncomputable def AC_snapshotA30 (trace : AllowableHalfPeriod30) : Fin 436 :=
  (firstTenCenterEntry30 trace 9).time.succ
noncomputable def AC_snapshotC30 (trace : AllowableHalfPeriod30) : Fin 436 :=
  (firstTenCenterEntry30 trace.mirror 9).time.succ

theorem firstTen_A_color30 (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace) (a : Fin 10) :
    blocks.color (firstTenLabel trace a) = 0 :=
  ((colorLeftView30 trace blocks 0).leftmost _).mp (firstTenLabel_is_firstTen trace a)

theorem firstTen_C_color30 (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace) (a : Fin 10) :
    blocks.color (firstTenLabel trace.mirror a) = 2 :=
  ((colorLeftView30 trace blocks 2).leftmost _).mp (firstTenLabel_is_firstTen trace.mirror a)

theorem AC_labels_distinct30 (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace)
    (a b : Fin 10) : firstTenLabel trace a ≠ firstTenLabel trace.mirror b := by
  intro same
  have left := firstTen_A_color30 trace blocks a
  rw [same, firstTen_C_color30] at left
  contradiction

theorem AC_snapshot_order30 (trace : AllowableHalfPeriod30)
    (blocks : ThreeBlockHalfPeriod30 trace) (tight : TightCriticalProfile30 trace) :
    AC_snapshotA30 trace < AC_snapshotC30 trace := by
  let x := firstTenLabel trace.mirror 9
  have background : 20 ≤ (trace.position x (AC_snapshotA30 trace)).val :=
    (original_at_A_entry_background trace blocks tight).2 x (firstTen_C_color30 trace blocks 9)
  have below : (trace.mirror.position x (AC_snapshotA30 trace)).val < 13 := by
    rw [mirror_position, Fin.val_rev]
    have := (trace.position x (AC_snapshotA30 trace)).isLt
    omega
  have entered : 13 ≤ (trace.mirror.position x (AC_snapshotC30 trace)).val :=
    (firstTenCenterEntry30 trace.mirror 9).after
  by_contra! backwards
  have mono := first_position_monotone trace.mirror x (firstTenLabel_top trace.mirror).symm backwards
  change (trace.mirror.position x (AC_snapshotC30 trace)).val ≤
    (trace.mirror.position x (AC_snapshotA30 trace)).val at mono
  omega

theorem AC_C_middle_at_last_snapshot30 (trace : AllowableHalfPeriod30)
    (blocks : ThreeBlockHalfPeriod30 trace) (tight : TightCriticalProfile30 trace) (a : Fin 10) :
    10 ≤ (trace.position (firstTenLabel trace.mirror a) (AC_snapshotC30 trace)).val ∧
      (trace.position (firstTenLabel trace.mirror a) (AC_snapshotC30 trace)).val < 20 := by
  have h := tight_color_present_at_top_entry trace blocks tight 2 a
  change 10 ≤ (trace.mirror.position (firstTenLabel trace.mirror a) (AC_snapshotC30 trace)).val ∧
    (trace.mirror.position (firstTenLabel trace.mirror a) (AC_snapshotC30 trace)).val < 20 at h
  rw [mirror_position, Fin.val_rev] at h
  omega

theorem AC_A_released_at_last_snapshot30 (trace : AllowableHalfPeriod30)
    (blocks : ThreeBlockHalfPeriod30 trace) (tight : TightCriticalProfile30 trace) (a : Fin 10) :
    20 ≤ (trace.position (firstTenLabel trace a) (AC_snapshotC30 trace)).val := by
  have start : 10 ≤ (trace.position (firstTenLabel trace a) (AC_snapshotA30 trace)).val :=
    (tight_color_present_at_top_entry trace blocks tight 0 a).1
  have after := tight_middle_boundary_stays30 trace blocks tight 0 a 10 (Or.inl rfl)
    (AC_snapshotA30 trace) (AC_snapshotC30 trace) (AC_snapshot_order30 trace blocks tight).le start
  change 10 ≤ (trace.position (firstTenLabel trace a) (AC_snapshotC30 trace)).val at after
  by_contra! inside
  obtain ⟨b, eq⟩ := position_band_filled trace (AC_snapshotC30 trace) (firstTenLabel trace.mirror)
    (firstTenLabel_injective trace.mirror) 10 (AC_C_middle_at_last_snapshot30 trace blocks tight)
    (trace.position (firstTenLabel trace a) (AC_snapshotC30 trace)) after inside
  exact AC_labels_distinct30 trace blocks a b ((trace.order (AC_snapshotC30 trace)).symm.injective eq).symm

theorem AC_B_left_at_last_snapshot30 (trace : AllowableHalfPeriod30)
    (blocks : ThreeBlockHalfPeriod30 trace) (tight : TightCriticalProfile30 trace)
    (x : Fin 30) (own : blocks.color x = 1) :
    (trace.position x (AC_snapshotC30 trace)).val < 10 := by
  have differentA (a : Fin 10) : firstTenLabel trace a ≠ x := by
    intro eq
    have h := firstTen_A_color30 trace blocks a
    rw [eq, own] at h
    contradiction
  have differentC (a : Fin 10) : firstTenLabel trace.mirror a ≠ x := by
    intro eq
    have h := firstTen_C_color30 trace blocks a
    rw [eq, own] at h
    contradiction
  by_contra! high
  by_cases far : 20 ≤ (trace.position x (AC_snapshotC30 trace)).val
  · have allA (a : Fin 10) : 20 ≤ (trace.position (firstTenLabel trace a) (AC_snapshotC30 trace)).val ∧
        (trace.position (firstTenLabel trace a) (AC_snapshotC30 trace)).val < 20 + 10 :=
      ⟨AC_A_released_at_last_snapshot30 trace blocks tight a, (trace.position _ _).isLt⟩
    obtain ⟨a, eq⟩ := position_band_filled trace (AC_snapshotC30 trace) (firstTenLabel trace)
      (firstTenLabel_injective trace) 20 allA (trace.position x (AC_snapshotC30 trace)) far
      (trace.position x _).isLt
    exact differentA a ((trace.order (AC_snapshotC30 trace)).symm.injective eq)
  · obtain ⟨a, eq⟩ := position_band_filled trace (AC_snapshotC30 trace) (firstTenLabel trace.mirror)
      (firstTenLabel_injective trace.mirror) 10 (AC_C_middle_at_last_snapshot30 trace blocks tight)
      (trace.position x (AC_snapshotC30 trace)) high (Nat.lt_of_not_ge far)
    exact differentC a ((trace.order (AC_snapshotC30 trace)).symm.injective eq)

private theorem AC_nonB_above_first_block30 (trace : AllowableHalfPeriod30)
    (blocks : ThreeBlockHalfPeriod30 trace) (tight : TightCriticalProfile30 trace)
    (x : Fin 30) (notB : blocks.color x ≠ 1) :
    10 ≤ (trace.position x (AC_snapshotA30 trace)).val ∧
      10 ≤ (trace.position x (AC_snapshotC30 trace)).val := by
  by_cases ownA : blocks.color x = 0
  · obtain ⟨a, rank⟩ := exists_firstTenLabel trace x (((colorLeftView30 trace blocks 0).leftmost x).mpr ownA)
    rw [← rank]
    exact ⟨(tight_color_present_at_top_entry trace blocks tight 0 a).1,
      (by have h := AC_A_released_at_last_snapshot30 trace blocks tight a; omega)⟩
  · have ownC : blocks.color x = 2 := by
      have table : ∀ c : Color, c ≠ 0 → c ≠ 1 → c = 2 := by decide +kernel
      exact table _ ownA notB
    obtain ⟨a, rank⟩ := exists_firstTenLabel trace.mirror x (((colorLeftView30 trace blocks 2).leftmost x).mpr ownC)
    have first := (original_at_A_entry_background trace blocks tight).2 x ownC
    change 20 ≤ (trace.position x (AC_snapshotA30 trace)).val at first
    have last := (AC_C_middle_at_last_snapshot30 trace blocks tight a).1
    rw [rank] at last
    exact ⟨by omega, last⟩

/-- The third color stays fixed outside the strip for the whole handoff,
including any idle portions before or after the named block cut. -/
theorem AC_third_color_fixed30 (trace : AllowableHalfPeriod30)
    (blocks : ThreeBlockHalfPeriod30 trace) (tight : TightCriticalProfile30 trace)
    (x : Fin 30) (own : blocks.color x = 1) (j : Fin 436)
    (start : AC_snapshotA30 trace ≤ j) (finish : j ≤ AC_snapshotC30 trace) :
    trace.position x j = trace.position x (AC_snapshotA30 trace) := by
  let s := AC_snapshotA30 trace
  let u := AC_snapshotC30 trace
  have outside : (trace.position x s).val < 10 :=
    (original_at_A_entry_background trace blocks tight).1 x own
  by_contra changes
  obtain ⟨t, st, tj, prior, hit⟩ := exists_transition_between30
    (fun q => trace.position x q ≠ trace.position x s) s j start (by simp) changes
  have before : trace.position x t.castSucc = trace.position x s := not_not.mp (prior _ st le_rfl)
  have moved : x ∈ trace.swappedPair t := by
    by_contra off
    exact hit ((position_step_unchanged trace t x off).trans before)
  have tu : t.val < u.val := by
    have h := tj.trans finish
    change t.val + 1 ≤ u.val at h
    omega
  have pairOrder := precedes_at_interval_of_swap trace s u t st tu
  have sameColor : blocks.color (swapEndpoint trace t false) = blocks.color (swapEndpoint trace t true) := by
    by_contra different
    rcases Finset.mem_insert.mp moved with eq | eq
    · change x = swapEndpoint trace t false at eq
      have leftB : blocks.color (swapEndpoint trace t false) = 1 := by rwa [← eq]
      have rightNotB : blocks.color (swapEndpoint trace t true) ≠ 1 :=
        fun h => different (leftB.trans h.symm)
      have leftPos := AC_B_left_at_last_snapshot30 trace blocks tight _ leftB
      have rightPos := (AC_nonB_above_first_block30 trace blocks tight _ rightNotB).2
      have impossible := pairOrder.2
      change ¬ (trace.position (swapEndpoint trace t false) u).val <
        (trace.position (swapEndpoint trace t true) u).val at impossible
      apply impossible
      change (trace.position (swapEndpoint trace t false) u).val < 10 at leftPos
      change 10 ≤ (trace.position (swapEndpoint trace t true) u).val at rightPos
      omega
    · have eq := Finset.mem_singleton.mp eq
      change x = swapEndpoint trace t true at eq
      have rightB : blocks.color (swapEndpoint trace t true) = 1 := by rwa [← eq]
      have leftNotB : blocks.color (swapEndpoint trace t false) ≠ 1 :=
        fun h => different (h.trans rightB.symm)
      have rightPos := (original_at_A_entry_background trace blocks tight).1 _ rightB
      have leftPos := (AC_nonB_above_first_block30 trace blocks tight _ leftNotB).1
      have impossible := pairOrder.1
      change (trace.position (swapEndpoint trace t false) s).val <
        (trace.position (swapEndpoint trace t true) s).val at impossible
      change (trace.position (swapEndpoint trace t true) s).val < 10 at rightPos
      change 10 ≤ (trace.position (swapEndpoint trace t false) s).val at leftPos
      omega
  have middle := same_color_swaps_in_middle_third trace blocks (tight (9 : Fin 13)) t sameColor
  have loc : 10 ≤ (trace.position x t.castSucc).val := by
    rcases Finset.mem_insert.mp moved with eq | eq
    · change x = swapEndpoint trace t false at eq
      rw [eq]
      simpa [position, swapEndpoint] using middle.1
    · have eq := Finset.mem_singleton.mp eq
      change x = swapEndpoint trace t true at eq
      rw [eq]
      have : (trace.position (swapEndpoint trace t true) t.castSucc).val = (trace.gate t).val + 1 := by
        simp [position, swapEndpoint]
      rw [this]
      omega
  rw [before] at loc
  omega

theorem AC_no_third_color_in_strip30 (trace : AllowableHalfPeriod30)
    (blocks : ThreeBlockHalfPeriod30 trace) (tight : TightCriticalProfile30 trace)
    (j : Fin 436) (start : AC_snapshotA30 trace ≤ j) (finish : j ≤ AC_snapshotC30 trace)
    (x : Fin 30) (inside : 10 ≤ (trace.position x j).val) : blocks.color x ≠ 1 := by
  intro own
  have fixed := AC_third_color_fixed30 trace blocks tight x own j start finish
  have outside := (original_at_A_entry_background trace blocks tight).1 x own
  change (trace.position x (AC_snapshotA30 trace)).val < 10 at outside
  rw [fixed] at inside
  omega

/-- Both active colors stay above the fixed first block throughout the handoff. -/
theorem AC_active_above_first_block30 (trace : AllowableHalfPeriod30)
    (blocks : ThreeBlockHalfPeriod30 trace) (tight : TightCriticalProfile30 trace)
    (j : Fin 436) (start : AC_snapshotA30 trace ≤ j) (finish : j ≤ AC_snapshotC30 trace)
    (x : Fin 30) (notB : blocks.color x ≠ 1) : 10 ≤ (trace.position x j).val := by
  by_cases ownA : blocks.color x = 0
  · obtain ⟨a, rank⟩ := exists_firstTenLabel trace x (((colorLeftView30 trace blocks 0).leftmost x).mpr ownA)
    have initial := (tight_color_present_at_top_entry trace blocks tight 0 a).1
    have h := tight_middle_boundary_stays30 trace blocks tight 0 a 10 (Or.inl rfl)
      (AC_snapshotA30 trace) j start initial
    change 10 ≤ (trace.position (firstTenLabel trace a) j).val at h
    rwa [rank] at h
  · have ownC : blocks.color x = 2 := by
      have table : ∀ c : Color, c ≠ 0 → c ≠ 1 → c = 2 := by decide +kernel
      exact table _ ownA notB
    obtain ⟨a, rank⟩ := exists_firstTenLabel trace.mirror x (((colorLeftView30 trace blocks 2).leftmost x).mpr ownC)
    have last := (tight_color_present_at_top_entry trace blocks tight 2 a).2
    change (trace.mirror.position (firstTenLabel trace.mirror a) (AC_snapshotC30 trace)).val < 20 at last
    rw [rank] at last
    by_contra! low
    have far : 20 ≤ (trace.mirror.position x j).val := by
      rw [mirror_position, Fin.val_rev]
      omega
    have h := tight_middle_boundary_stays30 trace blocks tight 2 a 20 (Or.inr rfl) j
      (AC_snapshotC30 trace) finish (by
        change 20 ≤ (trace.mirror.position (firstTenLabel trace.mirror a) j).val
        rwa [rank])
    change 20 ≤ (trace.mirror.position (firstTenLabel trace.mirror a) (AC_snapshotC30 trace)).val at h
    rw [rank] at h
    omega

theorem AC_no_third_color_swap30 (trace : AllowableHalfPeriod30)
    (blocks : ThreeBlockHalfPeriod30 trace) (tight : TightCriticalProfile30 trace)
    (t : Fin 435) (start : AC_snapshotA30 trace ≤ t.castSucc)
    (finish : t.succ ≤ AC_snapshotC30 trace) (right : Bool) :
    blocks.color (swapEndpoint trace t right) ≠ 1 := by
  let x := swapEndpoint trace t right
  intro own
  have before := AC_third_color_fixed30 trace blocks tight x own t.castSucc start
    ((show t.castSucc ≤ t.succ from Nat.le_succ _).trans finish)
  have after := AC_third_color_fixed30 trace blocks tight x own t.succ
    (start.trans (Nat.le_succ _)) finish
  have moved := has_position_change_of_pair trace x t (by
    cases right
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  exact moved (before.trans after.symm)

theorem AC_gate_at_least_ten30 (trace : AllowableHalfPeriod30)
    (blocks : ThreeBlockHalfPeriod30 trace) (tight : TightCriticalProfile30 trace)
    (t : Fin 435) (start : AC_snapshotA30 trace ≤ t.castSucc)
    (finish : t.succ ≤ AC_snapshotC30 trace) : 10 ≤ (trace.gate t).val := by
  have nonB := AC_no_third_color_swap30 trace blocks tight t start finish false
  have above := AC_active_above_first_block30 trace blocks tight t.castSucc start
    ((show t.castSucc ≤ t.succ from Nat.le_succ _).trans finish) (swapEndpoint trace t false) nonB
  have pos : trace.position (swapEndpoint trace t false) t.castSucc = (trace.gate t).castSucc := sidePosition_near trace false t
  rw [pos] at above
  exact above

end HalvingLines
