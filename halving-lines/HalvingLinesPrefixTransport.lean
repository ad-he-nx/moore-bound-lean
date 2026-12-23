module

public import HalvingLinesHandoffs

@[expose] public section


namespace HalvingLines
open AllowableHalfPeriod
open scoped BigOperators

set_option maxRecDepth 5000
set_option maxHeartbeats 700000

private theorem left_flank_partner_is_C (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace)
    (tight : TightCriticalProfile30 trace) (i : Fin 7) (t : Fin 435)
    (after : (firstTenCenterEntry30 trace 9).time.succ ≤ t.castSucc)
    (before : (trace.position (firstTenLabel trace (lowRank30 i)) t.castSucc).val < 13)
    (endpoint : firstTenLabel trace (lowRank30 i) = swapEndpoint trace t false) :
    blocks.color (swapEndpoint trace t true) = 2 := by
  let s := (firstTenCenterEntry30 trace 9).time.succ
  let x := firstTenLabel trace (lowRank30 i)
  let y := swapEndpoint trace t true
  have pair : trace.swappedPair t = {x, y} := by
    change trace.swappedPair t = {firstTenLabel trace (lowRank30 i), swapEndpoint trace t true}
    rw [endpoint]
    rfl
  have own : blocks.color x = 0 :=
    ((colorLeftView30 trace blocks 0).leftmost x).mp (firstTenLabel_is_firstTen trace (lowRank30 i))
  have notB : blocks.color y ≠ 1 := by
    intro h
    have left := (original_at_A_entry_background trace blocks tight).1 y h
    change (trace.position y s).val < 10 at left
    have order := (precedes_at_interval_of_swap trace s (Fin.last 435) t after t.isLt).1
    change trace.position (swapEndpoint trace t false) s < trace.position y s at order
    rw [← endpoint] at order
    have mid := (tight_color_present_at_top_entry trace blocks tight 0 (lowRank30 i)).1
    change 10 ≤ (trace.position x s).val at mid
    change (trace.position x s).val < (trace.position y s).val at order
    omega
  have notA : blocks.color y ≠ 0 := by
    intro h
    obtain ⟨j, hj⟩ := exists_firstTenLabel trace y (((colorLeftView30 trace blocks 0).leftmost y).mpr h)
    have order := (precedes_at_interval_of_swap trace 0 (Fin.last 435) t (Nat.zero_le _) t.isLt).1
    change (trace.position (swapEndpoint trace t false) 0).val < (trace.position y 0).val at order
    rw [← endpoint, ← hj] at order
    change (trace.position (firstTenLabel trace (lowRank30 i)) 0).val <
      (trace.position (firstTenLabel trace j) 0).val at order
    rw [firstTenLabel_position, firstTenLabel_position] at order
    have ji : j < lowRank30 i := by change j.val < (lowRank30 i).val; omega
    have band := low_pair_center trace blocks tight 0 (lowRank30 i) j ji
      (Nat.le_of_lt_succ i.isLt) t (by
        change trace.swappedPair t = {x, firstTenLabel trace j}
        rwa [hj])
    have pos := band_pair_pre_position trace x y t 13 pair band
    exact (not_lt_of_ge pos.1) before
  have table : ∀ c : Color, c ≠ 0 → c ≠ 1 → c = 2 := by decide +kernel
  exact table _ notA notB

/-- A lower A rank in the left flank forces a prefix of low C ranks
into the far end of the next color's flank. Indices and positions are
zero based. -/
theorem A_left_prefix_forces_C_right_prefix (trace : AllowableHalfPeriod30)
    (blocks : ThreeBlockHalfPeriod30 trace) (tight : TightCriticalProfile30 trace) (i : Fin 7)
    (d : Fin 4) (positive : 0 < d.val)
    (initial : (trace.position (firstTenLabel trace (lowRank30 i))
      (firstTenCenterEntry30 trace 9).time.succ).val = 13 - d.val) :
    let C := (colorLeftView30 trace blocks 2).view
    let sn := (firstTenCenterEntry30 C 9).time.succ
    ∀ j : Fin 10, 20 - d.val ≤ (C.position (firstTenLabel C j) sn).val → j < lowRank30 i.rev := by
  classical
  let s := (firstTenCenterEntry30 trace 9).time.succ
  let x := firstTenLabel trace (lowRank30 i)
  let stop := firstTenCenterExit30 trace (lowRank30 i)
  let C := (colorLeftView30 trace blocks 2).view
  let sn := (firstTenCenterEntry30 C 9).time.succ
  let target := firstTenCenterEntry30 C (lowRank30 i.rev)
  have own : blocks.color x = 0 :=
    ((colorLeftView30 trace blocks 0).leftmost x).mp (firstTenLabel_is_firstTen trace (lowRank30 i))
  have st : s ≤ stop.time.castSucc := by
    have order := (tight_center_entry_exit_order trace blocks tight 0).2
    exact (top_center_entry_before_exit_state trace).trans
      (show (firstTenCenterExit30 trace 9).time.castSucc ≤ stop.time.castSucc from
        order.antitone (Nat.le_of_lt_succ (lowRank30 i).isLt))
  have endHigh : 13 ≤ (trace.position x stop.time.castSucc).val := by
    have h := (position_before_of_right_crossing trace x stop.time 17 stop.before (stop.after _ le_rfl)).1
    omega
  obtain ⟨v, sv, vs, prior, hit⟩ := exists_transition_between30
    (fun t => 13 ≤ (trace.position x t).val) s stop.time.castSucc st
    (by change (trace.position x s).val = 13 - d.val at initial; have := d.isLt; omega) endHigh
  let u := v.succ
  have old (t : Fin 436) (lo : s ≤ t) (hi : t ≤ v.castSucc) : (trace.position x t).val < 13 :=
    Nat.lt_of_not_ge (prior t lo hi)
  have moved := position_before_of_right_crossing trace x v 13 (old _ sv le_rfl) hit
  have atU : (trace.position x u).val = 13 := moved.2.1
  have su : s ≤ u := sv.trans (Nat.le_succ _)
  have match' : stop.time = target.time := by
    have h := low_handoff_matching30 trace blocks tight 1 i.rev
    change target.time = (firstTenCenterExit30 trace (lowRank30 i.rev.rev)).time at h
    rw [Fin.rev_rev] at h
    exact h.symm
  have orderC := (tight_center_entry_exit_order trace blocks tight 2).1
  have lowComp : lowRank30 i.rev < (9 : Fin 10) := by change i.rev.val < 9; have := i.rev.isLt; omega
  have uBefore : u ≤ sn := by
    have h : target.time < (firstTenCenterEntry30 C 9).time := orderC lowComp
    rw [match'] at vs
    exact vs.trans (show target.time.castSucc ≤ sn from by
      change target.time.val ≤ (firstTenCenterEntry30 C 9).time.val + 1
      change target.time.val < (firstTenCenterEntry30 C 9).time.val at h
      omega)
  have noLeft (t : Fin 435) (lo : s ≤ t.castSucc) (hi : t.succ ≤ u) :
      (trace.position x t.castSucc).val ≤ (trace.position x t.succ).val := by
    have vt : t.castSucc ≤ v.castSucc := Fin.succ_le_succ_iff.mp hi
    exact A_low_does_not_move_left_on_left_flank trace blocks tight (lowRank30 i) t lo (old _ lo vt)
  have newBefore_is_C (y : Fin 30) (now : trace.position y u < trace.position x u)
      (wasRight : trace.position x s < trace.position y s) :
      blocks.color y = 2 ∧ ∃ t : Fin 435, s ≤ t.castSucc ∧ t.succ ≤ u ∧
        x = swapEndpoint trace t false ∧ y = swapEndpoint trace t true := by
    have ne : x ≠ y := fun eq => (lt_irrefl _) (eq ▸ wasRight)
    obtain ⟨t, pair⟩ := trace.eachPair x y ne
    change trace.swappedPair t = {x, y} at pair
    have afterS : s ≤ t.castSucc := by
      by_contra! early
      have h := (side_order_after_pair trace false x y t pair s early).mp wasRight
      rw [sidePosition_final, sidePosition_final, Fin.rev_lt_rev] at h
      have ini := (side_order_after_pair trace false x y t pair u (early.trans_le su)).mpr
        (by rw [sidePosition_final, sidePosition_final, Fin.rev_lt_rev]; exact h)
      exact lt_asymm ini now
    have beforeU : t.succ ≤ u := by
      by_contra! late
      have ts : u ≤ t.castSucc := Nat.le_of_lt_succ late
      have init := (side_order_before_pair trace false x y t pair s (su.trans ts)).mp wasRight
      have before := (side_order_before_pair trace false x y t pair u ts).mpr init
      exact lt_asymm before now
    have orientation : x = swapEndpoint trace t false ∧ y = swapEndpoint trace t true := by
      rcases (unordered_pair_eq ne).mp (pair.symm.trans (side_pair_eq trace false t)) with h | h
      · exact h
      · have atPos : trace.position x t.castSucc = (trace.gate t).succ := by rw [h.1]; exact sidePosition_far trace false t
        have next : trace.position x t.succ = (trace.gate t).castSucc := by
          rw [position_step trace x t, atPos, Equiv.swap_apply_right]
        have forward := noLeft t afterS beforeU
        rw [atPos, next] at forward
        change (trace.gate t).val + 1 ≤ (trace.gate t).val at forward
        omega
    refine ⟨?_, t, afterS, beforeU, orientation.1, orientation.2⟩
    rw [orientation.2]
    exact left_flank_partner_is_C trace blocks tight i t afterS
      (old _ afterS (Fin.succ_le_succ_iff.mp beforeU)) orientation.1
  let beforeSet := Finset.univ.filter fun y : Fin 30 => trace.position y u < trace.position x u
  let selected := beforeSet.filter fun y => blocks.color y = 2
  have selected_rank (y : Fin 30) (hy : y ∈ selected) :
      ∃ j : Fin 10, firstTenLabel C j = y ∧ j < lowRank30 i.rev := by
    obtain ⟨mem, color⟩ := Finset.mem_filter.mp hy
    have now := (Finset.mem_filter.mp mem).2
    have orig := (original_at_A_entry_background trace blocks tight).2 y color
    change 20 ≤ (trace.position y s).val at orig
    have wasRight : trace.position x s < trace.position y s := by
      change (trace.position x s).val = 13 - d.val at initial
      change (trace.position x s).val < (trace.position y s).val
      omega
    obtain ⟨_, t, st', tu, endX, endY⟩ := newBefore_is_C y now wasRight
    obtain ⟨j, rank⟩ := exists_firstTenLabel C y (((colorLeftView30 trace blocks 2).leftmost y).mpr color)
    refine ⟨j, rank, ?_⟩
    have preX : trace.position x t.castSucc = (trace.gate t).castSucc := by rw [endX]; exact sidePosition_near trace false t
    have preY : trace.position y t.castSucc = (trace.gate t).succ := by rw [endY]; exact sidePosition_far trace false t
    have top : (trace.position y t.castSucc).val ≤ 13 := by
      have low := old _ st' (Fin.succ_le_succ_iff.mp tu)
      rw [preX] at low
      rw [preY]
      change (trace.gate t).val < 13 at low
      exact Nat.succ_le_of_lt low
    have yReached : 13 ≤ (C.position y t.castSucc).val := by
      change 13 ≤ (trace.mirror.position y t.castSucc).val
      rw [mirror_position, Fin.val_rev]
      have := (trace.position y t.castSucc).isLt
      omega
    by_contra! le
    have ti : t.castSucc ≤ (firstTenCenterEntry30 C j).time.castSucc := by
      have bound : t.castSucc ≤ target.time.castSucc := (show t.castSucc ≤ t.succ from Nat.le_succ _).trans (tu.trans (by rwa [match'] at vs))
      exact bound.trans (show target.time.castSucc ≤ (firstTenCenterEntry30 C j).time.castSucc from orderC.monotone le)
    have no := (firstTenCenterEntry30 C j).before _ ti
    rw [rank] at no
    omega
  have selected_stays (y : Fin 30) (hy : y ∈ selected) (r : Fin 436) (ur : u ≤ r) (rs : r ≤ sn) :
      17 ≤ (C.position y r).val := by
    obtain ⟨j, rank, low⟩ := selected_rank y hy
    have here : 17 ≤ (C.position y u).val := by
      have before := (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2
      change (trace.position y u).val < (trace.position x u).val at before
      rw [atU] at before
      change 17 ≤ (trace.mirror.position y u).val
      rw [mirror_position, Fin.val_rev]
      have := (trace.position y u).isLt
      omega
    by_contra! below
    obtain ⟨t, ut, tr, prior', crossed⟩ := exists_transition_between30
      (fun a => (C.position y a).val < 17) u r ur (Nat.not_lt.mpr here) below
    obtain ⟨b, high, _, moving⟩ := low_boundary_move_partner trace blocks tight 2 j t 17 (Or.inr rfl)
      (by rw [rank]; exact Nat.le_of_not_gt (prior' _ ut le_rfl)) (by rwa [rank])
    have later := top_keeps_boundary trace blocks tight 2 b high.le 17 (Or.inr rfl)
      t.succ sn (tr.trans rs) moving
    have cap := (tight_top_four_present_at_top_entry trace blocks tight 2 b high.le).2
    exact (not_lt_of_ge later) cap
  have selected_after_other (y z : Fin 30) (hy : y ∈ selected) (zC : blocks.color z = 2)
      (hz : z ∉ selected) : C.position z sn < C.position y sn := by
    obtain ⟨a, arank, alow⟩ := selected_rank y hy
    obtain ⟨b, brank⟩ := exists_firstTenLabel C z (((colorLeftView30 trace blocks 2).leftmost z).mpr zC)
    by_cases high : 6 ≤ b.val
    · have center := (tight_top_four_present_at_top_entry trace blocks tight 2 b high).2
      rw [brank] at center
      have outer := selected_stays y hy sn uBefore le_rfl
      change (C.position z sn).val < 17 at center
      change (C.position z sn).val < (C.position y sn).val
      exact lt_of_lt_of_le center outer
    have ne : z ≠ y := fun eq => hz (eq.symm ▸ hy)
    have initialOrder : C.position z u < C.position y u := by
      have ypos := (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2
      have zpos : ¬ trace.position z u < trace.position x u := by
        intro h
        exact hz (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, zC⟩)
      change trace.mirror.position z u < trace.mirror.position y u
      rw [mirror_position, mirror_position, Fin.rev_lt_rev]
      exact ypos.trans_le (le_of_not_gt zpos)
    apply (relative_order_of_no_pair_between C z y ne u sn uBefore ?_).mp initialOrder
    intro t ut ts pair
    have alow' : a.val ≤ 6 := by
      change a.val < i.rev.val at alow
      have := i.rev.isLt
      omega
    have ab : a ≠ b := by intro eq; exact ne (brank.symm.trans (eq ▸ arank))
    have depth : 13 ≤ gateSmallerSide (C.gate t) := by
      rcases lt_or_gt_of_ne ab with h | h
      · exact low_pair_center trace blocks tight 2 b a h (Nat.le_of_lt (Nat.lt_of_not_ge high)) t (by rw [brank, arank]; exact pair)
      · exact low_pair_center trace blocks tight 2 a b h alow' t (by rw [brank, arank]; exact pair.trans (Finset.pair_comm _ _))
    have pos := band_pair_pre_position C y z t 13 (pair.trans (Finset.pair_comm _ _)) depth
    exact (not_lt_of_ge (selected_stays y hy t.castSucc ut ((show t.castSucc ≤ t.succ from Nat.le_succ _).trans ts))) pos.2
  have countBefore : beforeSet.card = 13 := by
    have eq : beforeSet = Finset.univ.filter fun y => (trace.position y u).val < 13 := by
      ext y
      simp only [beforeSet, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, atU]
    rw [eq]
    have card : (Finset.univ.filter fun y => (trace.position y u).val < 13).card =
        (Finset.Iio (13 : Fin 30)).card := by
      apply Finset.card_equiv (trace.order u).symm
      intro y
      change y ∈ (Finset.univ.filter fun z : Fin 30 => (trace.position z u).val < 13) ↔
        (trace.position y u) ∈ Finset.Iio (13 : Fin 30)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio, Fin.lt_def]
      rfl
    rw [card]
    decide +kernel
  have nonC : (beforeSet.filter fun y => blocks.color y ≠ 2).card ≤ 13 - d.val := by
    have ownPos : (trace.position x s).val = 13 - d.val := initial
    rw [← ownPos, ← Fin.card_Iio]
    apply Finset.card_le_card_of_injOn (fun y => trace.position y s)
    · intro y hy
      obtain ⟨mem, nc⟩ := Finset.mem_filter.mp hy
      have now := (Finset.mem_filter.mp mem).2
      apply Finset.mem_Iio.mpr
      by_contra! after
      have neq : trace.position x s ≠ trace.position y s := by
        intro eq
        have same := (trace.order s).symm.injective eq
        exact (lt_irrefl _) (same ▸ now)
      exact nc (newBefore_is_C y now (lt_of_le_of_ne after neq)).1
    · exact fun _ _ _ _ eq => (trace.order s).symm.injective eq
  have plenty : d.val ≤ selected.card := by
    have count := Finset.card_filter_add_card_filter_not (s := beforeSet) (fun y => blocks.color y = 2)
    change selected.card + (beforeSet.filter fun y => blocks.color y ≠ 2).card = beforeSet.card at count
    rw [countBefore] at count
    have := d.isLt
    omega
  change ∀ j : Fin 10, 20 - d.val ≤ (C.position (firstTenLabel C j) sn).val → j < lowRank30 i.rev
  intro j outer
  by_cases chosen : firstTenLabel C j ∈ selected
  · obtain ⟨k, same, lower⟩ := selected_rank _ chosen
    exact (firstTenLabel_injective C same).symm ▸ lower
  have tooFew : selected.card ≤ (Finset.Ioo (C.position (firstTenLabel C j) sn) (20 : Fin 30)).card := by
    apply Finset.card_le_card_of_injOn (fun y => C.position y sn)
    · intro y hy
      obtain ⟨k, same, _⟩ := selected_rank y hy
      have above := selected_after_other y (firstTenLabel C j) hy
        (((colorLeftView30 trace blocks 2).leftmost _).mp (firstTenLabel_is_firstTen C j)) chosen
      have under := (tight_color_present_at_top_entry trace blocks tight 2 k).2
      rw [same] at under
      exact Finset.mem_Ioo.mpr ⟨above, under⟩
    · exact fun _ _ _ _ eq => (C.order sn).symm.injective eq
  rw [Fin.card_Ioo] at tooFew
  change selected.card ≤ 20 - (C.position (firstTenLabel C j) sn).val - 1 at tooFew
  have ownCap := (tight_color_present_at_top_entry trace blocks tight 2 j).2
  change (C.position (firstTenLabel C j) sn).val < 20 at ownCap
  omega

end HalvingLines
