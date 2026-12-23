module

public import HalvingLinesSeparatedBlocks

@[expose] public section

set_option backward.privateInPublic true


namespace HalvingLines

open AllowableHalfPeriod
open scoped BigOperators

set_option maxRecDepth 5000
set_option maxHeartbeats 1800000

/-- The first transition in a specified subinterval. -/
theorem exists_transition_between30 (P : Fin 436 → Prop) [DecidablePred P]
    (a b : Fin 436) (ab : a ≤ b) (before : ¬ P a) (after : P b) :
    ∃ t : Fin 435, a ≤ t.castSucc ∧ t.succ ≤ b ∧
      (∀ j, a ≤ j → j ≤ t.castSucc → ¬ P j) ∧ P t.succ := by
  let Q (j : Fin 436) := a ≤ j ∧ (P j ∨ b ≤ j)
  have strict : a < b := lt_of_le_of_ne ab (fun eq => before (eq.symm ▸ after))
  obtain ⟨t, prior, hit⟩ := exists_first_transition30 Q (by
    intro h
    have eq : a = 0 := Fin.le_zero_iff.mp h.1
    rcases h.2 with h | h
    · exact before (eq ▸ h)
    · exact (not_lt_of_ge (eq ▸ h)) strict)
    ⟨ab.trans (Fin.le_last _), Or.inr (Fin.le_last _)⟩
  have ta : a ≤ t.castSucc := by
    by_contra! no
    have eq : a = t.succ := Fin.ext (le_antisymm hit.1 (Nat.succ_le_of_lt no))
    rcases hit.2 with h | h
    · exact before (eq ▸ h)
    · exact (not_lt_of_ge (eq ▸ h)) strict
  have tb : t.succ ≤ b := by
    by_contra! no
    exact prior b (Nat.le_of_lt_succ no) ⟨ab, Or.inl after⟩
  refine ⟨t, ta, tb, fun j aj jt h => prior j jt ⟨aj, Or.inl h⟩, ?_⟩
  rcases hit.2 with h | h
  · exact h
  · exact (le_antisymm h tb) ▸ after

theorem side_order_before_pair (trace : AllowableHalfPeriod30) (side : Bool)
    (a b : Fin 30) (t : Fin 435) (pair : trace.swappedPair t = {a, b})
    (j : Fin 436) (before : j.val ≤ t.val) :
    sidePosition trace side a j < sidePosition trace side b j ↔
      sidePosition trace side a 0 < sidePosition trace side b 0 := by
  cases side
  · exact precedes_before_pair30 trace a b t pair j before
  · simp only [sidePosition, ↓reduceIte, Fin.rev_lt_rev]
    exact precedes_before_pair30 trace b a t (pair.trans (Finset.pair_comm _ _)) j before

theorem side_label_at (trace : AllowableHalfPeriod30) (side : Bool) (j : Fin 436) (p : Fin 30) :
    sidePosition trace side (trace.order j (if side then p.rev else p)) j = p := by
  cases side <;> simp [sidePosition, position]

theorem side_opposite_label_initial (trace : AllowableHalfPeriod30) (side : Bool) (i : Fin 10) :
    (sidePosition trace side (outerLabel30 trace (!side) i) 0).val = 20 + i.val := by
  have h := sidePosition_other_value trace (!side) (outerLabel30 trace (!side) i) 0
  rw [Bool.not_not, outerLabel_sidePosition] at h
  omega

theorem side_opposite_label_final (trace : AllowableHalfPeriod30) (side : Bool) (i : Fin 10) :
    (sidePosition trace side (outerLabel30 trace (!side) i) (Fin.last 435)).val = 9 - i.val := by
  rw [sidePosition_final, Fin.val_rev, side_opposite_label_initial]
  omega

theorem side_initial_lt10_iff (trace : AllowableHalfPeriod30) (side : Bool) (x : Fin 30) :
    (sidePosition trace side x 0).val < 10 ↔ ∃ i : Fin 10, outerLabel30 trace side i = x := by
  constructor
  · intro h
    let i : Fin 10 := ⟨9 - (sidePosition trace side x 0).val, by omega⟩
    refine ⟨i, sidePosition_injective trace side 0 (Fin.ext ?_)⟩
    change (sidePosition trace side (outerLabel30 trace side i) 0).val = (sidePosition trace side x 0).val
    rw [outerLabel_sidePosition]
    change 9 - (9 - (sidePosition trace side x 0).val) = _
    omega
  · rintro ⟨i, rfl⟩
    rw [outerLabel_sidePosition]
    omega

theorem perfect_zone_discovery (trace : AllowableHalfPeriod30) (perfect : PerfectOuterSchedule30 trace)
    (side : Bool) (t : Fin 435) (zone : (sideGate30 trace side t).val < 10) :
    (∃ d : DiscoveryIndex30, d.entry = false ∧ (discovery30 trace side d).time = t) ∨
    (∃ d : DiscoveryIndex30, d.entry = true ∧ (discovery30 trace (!side) d).time = t) := by
  have depth : gateSmallerSide (trace.gate t) < 10 := by
    cases side
    · exact (min_le_left _ _).trans_lt zone
    · exact (min_le_right (trace.gate t).val (28 - (trace.gate t).val)).trans_lt
        (by simpa [sideGate30, Fin.val_rev] using zone)
  have mem : t ∈ discoverySteps30 trace false ∪ discoverySteps30 trace true := by
    rw [perfect.critical_eq]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, depth⟩
  have choices : t ∈ discoverySteps30 trace side ∨ t ∈ discoverySteps30 trace (!side) := by
    cases side
    · exact Finset.mem_union.mp mem
    · exact (Finset.mem_union.mp mem).symm
  rcases choices with h | h
  · obtain ⟨d, _, dt⟩ := Finset.mem_image.mp h
    have dest := discovery_target_of_sideGate_lt trace side d side t dt zone
    have exit : d.entry = false := by cases side <;> cases eq : d.entry <;>
      simp_all [DiscoveryIndex30.targetSide]
    exact Or.inl ⟨d, exit, dt⟩
  · obtain ⟨d, _, dt⟩ := Finset.mem_image.mp h
    have dest := discovery_target_of_sideGate_lt trace (!side) d side t dt zone
    have entry : d.entry = true := by cases side <;> cases eq : d.entry <;>
      simp_all [DiscoveryIndex30.targetSide]
    exact Or.inr ⟨d, entry, dt⟩

theorem side_pair_eq (trace : AllowableHalfPeriod30) (side : Bool) (t : Fin 435) :
    trace.swappedPair t = {swapEndpoint trace t side, swapEndpoint trace t (!side)} := by
  cases side
  · rfl
  · exact Finset.pair_comm _ _

private theorem other_endpoint_initial_nearer (trace : AllowableHalfPeriod30) (side : Bool)
    (t : Fin 435) :
    sidePosition trace side (swapEndpoint trace t side) 0 <
      sidePosition trace side (swapEndpoint trace t (!side)) 0 := by
  apply (side_order_before_pair trace side _ _ t (side_pair_eq trace side t) t.castSucc (Nat.le_refl _)).mp
  rw [sidePosition_near, sidePosition_far]
  exact Nat.lt_succ_self _

/-- A label on the opposite side can move towards the center in this
zone only when it exchanges with an initially more distant label
from its own side. -/
theorem opposite_near_move_has_higher_partner (trace : AllowableHalfPeriod30)
    (side : Bool) (i : Fin 10) (t : Fin 435)
    (endpoint : outerLabel30 trace (!side) i = swapEndpoint trace t side) :
    ∃ j : Fin 10, i < j ∧ outerLabel30 trace (!side) j = swapEndpoint trace t (!side) := by
  have earlier := other_endpoint_initial_nearer trace side t
  rw [← endpoint] at earlier
  change (sidePosition trace side (outerLabel30 trace (!side) i) 0).val <
    (sidePosition trace side (swapEndpoint trace t (!side)) 0).val at earlier
  rw [side_opposite_label_initial] at earlier
  have opposite := sidePosition_other_value trace side (swapEndpoint trace t (!side)) 0
  obtain ⟨j, hj⟩ := (side_initial_lt10_iff trace (!side) (swapEndpoint trace t (!side))).mp (by omega)
  refine ⟨j, ?_, hj⟩
  rw [← hj, side_opposite_label_initial] at earlier
  omega

theorem confined_after_cut (trace : AllowableHalfPeriod30) (lib : Liberation30 trace)
    (side : Bool) (i : Fin 10) (j : Fin 436) (bound : j ≤ (lib.time side i).castSucc) :
    (sidePosition trace (!side) (outerLabel30 trace side i) j).val ≥ 20 := by
  have h := lib.confined side i j bound
  rw [sidePosition_other_value]
  omega

theorem zone_swap_endpoint (trace : AllowableHalfPeriod30) (side : Bool) (t : Fin 435)
    (zone : (sideGate30 trace side t).val < 10) :
    (sidePosition trace side (swapEndpoint trace t (!side)) t.castSucc).val ≤ 10 := by
  rw [sidePosition_far]
  exact Nat.succ_le_of_lt zone

/-- An outward swap of an incoming label stays compulsory if the other
endpoint cannot be an outgoing discovery. -/
private theorem incoming_discovery_of_no_exit (trace : AllowableHalfPeriod30)
    (perfect : PerfectOuterSchedule30 trace) (side : Bool) (i : Fin 10) (t : Fin 435)
    (zone : (sideGate30 trace side t).val < 10)
    (endp : outerLabel30 trace (!side) i = swapEndpoint trace t (!side))
    (noExit : ∀ d : DiscoveryIndex30, d.entry = false → (discovery30 trace side d).time ≠ t) :
    ∃ d : DiscoveryIndex30, d.entry = true ∧ d.labelRank = i ∧ (discovery30 trace (!side) d).time = t := by
  rcases perfect_zone_discovery trace perfect side t zone with ⟨d, de, dt⟩ | ⟨d, de, dt⟩
  · exact (noExit d de dt).elim
  · have e := (discovery30 trace (!side) d).endpoint
    rw [dt, ← endp] at e
    exact ⟨d, de, outerLabel_injective trace (!side) e, dt⟩

/-- If an incoming label crosses an outer gate as a discovery, then
that crossing is its first, and its final position is beyond the gate. -/
theorem incoming_discovery_history (trace : AllowableHalfPeriod30)
    (side : Bool) (i : Fin 10) (t : Fin 435) (level : ℕ)
    (gate : (sideGate30 trace side t).val + 1 = level)
    (d : DiscoveryIndex30) (entry : d.entry = true) (rank : d.labelRank = i)
    (time : (discovery30 trace (!side) d).time = t) :
    (∀ j ≤ t.castSucc, level ≤ (sidePosition trace side (outerLabel30 trace (!side) i) j).val) ∧
      (sidePosition trace side (outerLabel30 trace (!side) i) (Fin.last 435)).val < level := by
  have dest : d.targetSide (!side) = side := by simp [DiscoveryIndex30.targetSide, entry]
  have atGate := (discovery30 trace (!side) d).level
  rw [time, dest] at atGate
  constructor
  · intro j hj
    have prior := (discovery30 trace (!side) d).history j (time.symm ▸ hj)
    simp only [entry, ↓reduceIte, dest, rank] at prior
    omega
  · rw [side_opposite_label_final]
    have compulsory := d.1.property
    change 9 - d.labelRank.val ≤ d.gateRank.val at compulsory
    rw [rank] at compulsory
    omega

private theorem opposite_stays_in_zone_until (trace : AllowableHalfPeriod30)
    (lib : Liberation30 trace) (side : Bool) (i : Fin 10) (s u : Fin 436)
    (su : s ≤ u) (inside : (sidePosition trace side (outerLabel30 trace (!side) i) s).val < 10)
    (higherConfined : ∀ j : Fin 10, i < j → u ≤ (lib.time (!side) j).castSucc) :
    (sidePosition trace side (outerLabel30 trace (!side) i) u).val < 10 := by
  let x := outerLabel30 trace (!side) i
  change (sidePosition trace side x u).val < 10
  change (sidePosition trace side x s).val < 10 at inside
  by_contra! outside
  obtain ⟨w, sw, wu, prior, hit⟩ := exists_transition_between30
    (fun j => 10 ≤ (sidePosition trace side x j).val) s u su (by omega) outside
  obtain ⟨endpoint, gate⟩ := exit_gate trace side x w 10 (Nat.lt_of_not_ge (prior _ sw le_rfl)) hit
  obtain ⟨j, ij, hj⟩ := opposite_near_move_has_higher_partner trace side i w endpoint
  have h := confined_after_cut trace lib (!side) j w.castSucc
    ((show w.castSucc ≤ w.succ from Nat.le_succ _).trans (wu.trans (higherConfined j ij)))
  rw [Bool.not_not, hj, sidePosition_far] at h
  change 20 ≤ (sideGate30 trace side w).val + 1 at h
  omega

private theorem top_crosses_in_zone (trace : AllowableHalfPeriod30)
    (perfect : PerfectOuterSchedule30 trace) (side : Bool) (i : Fin 10)
    (before : perfect.liberation.time (!side) i < perfect.liberation.time side 9)
    (higher : ∀ j : Fin 10, i < j → perfect.liberation.time side 9 < perfect.liberation.time (!side) j) :
    ∃ u : Fin 435, u ≤ perfect.liberation.time side 9 ∧ (sideGate30 trace side u).val < 10 ∧
      trace.swappedPair u = {outerLabel30 trace side 9, outerLabel30 trace (!side) i} := by
  classical
  let x := outerLabel30 trace (!side) i
  let top := outerLabel30 trace side 9
  let lib := perfect.liberation
  have diff : top ≠ x := by
    intro eq
    have left := outerLabel_sidePosition trace side 9
    rw [show outerLabel30 trace side 9 = top from rfl, eq, side_opposite_label_initial] at left
    omega
  obtain ⟨u, pair⟩ := trace.eachPair top x diff
  change trace.swappedPair u = {top, x} at pair
  have cap : 0 < liberationCapacity (lib.time (!side)) (lib.time side) i := by
    apply lt_min (Nat.zero_lt_succ _)
    apply Finset.card_pos.mpr
    exact ⟨9, Finset.mem_filter.mpr ⟨Finset.mem_univ _, before⟩⟩
  have credit : (doubleCredit30 trace (!side) i).Nonempty :=
    Finset.card_pos.mp (by rw [perfect.savings_eq, Bool.not_not]; exact cap)
  obtain ⟨d, hd⟩ := credit
  obtain ⟨di, de, other⟩ := (Finset.mem_filter.mp hd).2
  obtain ⟨e, _, et⟩ := Finset.mem_image.mp other
  let v := (discovery30 trace (!side) d).time
  have same : (discovery30 trace side e).time = v := by cases side <;> exact et
  have ee : e.entry = false := by
    have h := matching_discovery_opposite_entry trace side e d same
    rw [de] at h
    cases he : e.entry
    · rfl
    · simpa only [he, Bool.not_true] using h
  have earlier : v ≤ lib.time side 9 := by
    rw [← same]
    exact (exit_before_liberation lib side e ee).trans
      ((lib.increasing perfect.unconfined side).monotone (Nat.le_of_lt_succ e.labelRank.isLt))
  have inside : (sidePosition trace side x v.succ).val < 10 := by
    have h := (discovery30 trace (!side) d).crosses
    have dest : d.targetSide (!side) = side := by simp [DiscoveryIndex30.targetSide, de]
    simp only [de, ↓reduceIte, dest, di] at h
    change (sidePosition trace side x v.succ).val < d.gateRank.val + 1 at h
    have := d.gateRank.isLt
    omega
  have done : u ≤ lib.time side 9 := by
    by_contra! late
    let last := (lib.time side 9).succ
    have stays := opposite_stays_in_zone_until trace lib side i v.succ last
      (Fin.succ_le_succ_iff.mpr earlier) inside
      (fun j ij => Nat.succ_le_of_lt (higher j ij))
    have topOut := lib.free side 9
    have original : sidePosition trace side top 0 < sidePosition trace side x 0 := by
      change (sidePosition trace side (outerLabel30 trace side 9) 0).val <
        (sidePosition trace side (outerLabel30 trace (!side) i) 0).val
      rw [outerLabel_sidePosition, side_opposite_label_initial]
      omega
    have h := (side_order_before_pair trace side top x u pair last (Nat.succ_le_of_lt late)).mpr original
    change (sidePosition trace side top last).val < (sidePosition trace side x last).val at h
    change 10 ≤ (sidePosition trace side top last).val at topOut
    change (sidePosition trace side x last).val < 10 at stays
    omega
  have topNear : top = swapEndpoint trace u side := by
    have opts := (unordered_pair_eq diff).mp (pair.symm.trans (side_pair_eq trace side u))
    rcases opts with h | h
    · exact h.1
    · have earlier := other_endpoint_initial_nearer trace side u
      rw [← h.1, ← h.2] at earlier
      change (sidePosition trace side (outerLabel30 trace (!side) i) 0).val <
        (sidePosition trace side (outerLabel30 trace side 9) 0).val at earlier
      rw [side_opposite_label_initial, outerLabel_sidePosition] at earlier
      omega
  have confined := lib.confined side 9 u.castSucc done
  rw [show outerLabel30 trace side 9 = top from rfl, topNear, sidePosition_near] at confined
  exact ⟨u, done, confined, pair⟩

private theorem entry_history_of_top_cross (trace : AllowableHalfPeriod30)
    (perfect : PerfectOuterSchedule30 trace) (side : Bool) (i : Fin 10) (u : Fin 435)
    (pair : trace.swappedPair u = {outerLabel30 trace side 9, outerLabel30 trace (!side) i})
    (uLast : u ≤ perfect.liberation.time side 9)
    (uZone : (sideGate30 trace side u).val < 10) :
    (sidePosition trace side (outerLabel30 trace (!side) i) u.succ).val < 10 ∧
    ∀ t : Fin 435, u < t → (sideGate30 trace side t).val < 10 →
      outerLabel30 trace (!side) i = swapEndpoint trace t (!side) →
      ∃ d : DiscoveryIndex30, d.entry = true ∧ d.labelRank = i ∧ (discovery30 trace (!side) d).time = t := by
  let x := outerLabel30 trace (!side) i
  let top := outerLabel30 trace side 9
  let lib := perfect.liberation
  have diff : top ≠ x := by
    intro eq
    have h := outerLabel_sidePosition trace side 9
    rw [show outerLabel30 trace side 9 = top from rfl, eq, side_opposite_label_initial] at h
    omega
  have oriented : top = swapEndpoint trace u side ∧ x = swapEndpoint trace u (!side) := by
    rcases (unordered_pair_eq diff).mp (pair.symm.trans (side_pair_eq trace side u)) with h | h
    · exact h
    · have h0 := other_endpoint_initial_nearer trace side u
      rw [← h.1, ← h.2] at h0
      change (sidePosition trace side (outerLabel30 trace (!side) i) 0).val <
        (sidePosition trace side (outerLabel30 trace side 9) 0).val at h0
      rw [side_opposite_label_initial, outerLabel_sidePosition] at h0
      omega
  have xAfter : sidePosition trace side x u.succ = (sideGate30 trace side u).castSucc := by
    rw [oriented.2, sidePosition_step, sidePosition_far, Equiv.swap_apply_right]
  have topAfter : sidePosition trace side top u.succ = (sideGate30 trace side u).succ := by
    rw [oriented.1, sidePosition_step, sidePosition_near, Equiv.swap_apply_left]
  refine ⟨by rw [xAfter]; exact uZone, ?_⟩
  intro t ut tZone xEnd
  apply incoming_discovery_of_no_exit trace perfect side i t tZone xEnd
  intro d de dt
  let y := outerLabel30 trace side d.labelRank
  have yEnd := (discovery30 trace side d).endpoint
  rw [dt] at yEnd
  change y = swapEndpoint trace t side at yEnd
  have early := exit_before_liberation lib side d de
  rw [dt] at early
  have topMax := (lib.increasing perfect.unconfined side).monotone
    (show d.labelRank ≤ (9 : Fin 10) from Nat.le_of_lt_succ d.labelRank.isLt)
  have jNe : d.labelRank ≠ 9 := by
    intro eq
    have pair' : trace.swappedPair t = {top, x} := by
      rw [side_pair_eq trace side, ← xEnd, ← yEnd]
      change {outerLabel30 trace side d.labelRank, x} = _
      rw [eq]
    exact (ne_of_lt ut) (trace.noRepeat (pair.trans pair'.symm))
  have rankLt : d.labelRank < (9 : Fin 10) :=
    lt_of_le_of_ne (Nat.le_of_lt_succ d.labelRank.isLt) jNe
  have less : sidePosition trace side top u.succ < sidePosition trace side y u.succ := by
    have distinct : top ≠ y := fun eq => jNe (outerLabel_injective trace side eq).symm
    obtain ⟨w, hw⟩ := trace.eachPair top y distinct
    change trace.swappedPair w = {top, y} at hw
    have future : u.succ ≤ w.castSucc := by
      by_contra! past
      have wu : w ≤ u := Nat.le_of_lt_succ past
      have confinedTop : ConfinedOn30 trace side top w.castSucc := fun j hj =>
        lib.confined side 9 j (hj.trans (wu.trans (ut.le.trans (early.trans topMax))))
      have confinedY : ConfinedOn30 trace side y w.castSucc := fun j hj =>
        lib.confined side d.labelRank j (hj.trans (wu.trans (ut.le.trans early)))
      rcases (unordered_pair_eq distinct).mp (hw.symm.trans (side_pair_eq trace side w)) with h | h
      · rw [h.1] at confinedTop
        rw [h.2] at confinedY
        apply perfect.unconfined w
        cases side
        · exact ⟨false, confinedTop, confinedY⟩
        · exact ⟨true, confinedY, confinedTop⟩
      · rw [h.1] at confinedTop
        rw [h.2] at confinedY
        apply perfect.unconfined w
        cases side
        · exact ⟨false, confinedY, confinedTop⟩
        · exact ⟨true, confinedTop, confinedY⟩
    apply (side_order_before_pair trace side top y w hw u.succ future).mpr
    change (sidePosition trace side (outerLabel30 trace side 9) 0).val <
      (sidePosition trace side (outerLabel30 trace side d.labelRank) 0).val
    rw [outerLabel_sidePosition, outerLabel_sidePosition]
    change d.labelRank.val < 9 at rankLt
    omega
  have yBefore : sidePosition trace side y u.succ < sidePosition trace side x u.succ := by
    have pair' : trace.swappedPair t = {y, x} := by rw [side_pair_eq trace side, ← yEnd, ← xEnd]
    apply (side_order_before_pair trace side y x t pair' u.succ (Nat.succ_le_of_lt ut)).mpr
    change (sidePosition trace side (outerLabel30 trace side d.labelRank) 0).val <
      (sidePosition trace side (outerLabel30 trace (!side) i) 0).val
    rw [outerLabel_sidePosition, side_opposite_label_initial]
    omega
  have xBefore : sidePosition trace side x u.succ < sidePosition trace side top u.succ := by
    rw [xAfter, topAfter]
    exact Nat.lt_succ_self _
  exact (not_lt_of_ge (xBefore.trans less).le) yBefore

private noncomputable def partnerExitSteps (trace : AllowableHalfPeriod30) (side : Bool) (i : Fin 10) :
    Finset (Fin 435) :=
  (directionalDiscoverySteps30 trace side false).filter
    fun t => swapEndpoint trace t (!side) = outerLabel30 trace (!side) i

private theorem partnerExitSteps_cap (trace : AllowableHalfPeriod30) (lib : Liberation30 trace)
    (side : Bool) (i : Fin 10) :
    (partnerExitSteps trace side i).card ≤
      ((Finset.univ : Finset (Fin 10)).filter fun j => lib.time (!side) i < lib.time side j).card := by
  classical
  let src := partnerExitSteps trace side i
  have witness (t : Fin 435) (ht : t ∈ src) :
      ∃ d : DiscoveryIndex30, d.entry = false ∧ (discovery30 trace side d).time = t := by
    obtain ⟨d, hd, time⟩ := Finset.mem_image.mp (Finset.mem_filter.mp ht).1
    exact ⟨d, (Finset.mem_filter.mp hd).2, time⟩
  let index (t : {t : Fin 435 // t ∈ src}) := Classical.choose (witness t.val t.property)
  have atTime (t : {t : Fin 435 // t ∈ src}) :
      (index t).entry = false ∧ (discovery30 trace side (index t)).time = t.val :=
    Classical.choose_spec (witness t.val t.property)
  change src.card ≤ _
  rw [← Finset.card_attach]
  apply Finset.card_le_card_of_injOn (fun t => (index t).labelRank)
  · intro t _
    have facts := atTime t
    have exit := exit_before_liberation lib side (index t) facts.1
    rw [facts.2] at exit
    have level := (discovery30 trace side (index t)).level
    have dest : (index t).targetSide side = side := by simp [DiscoveryIndex30.targetSide, facts.1]
    rw [facts.2, dest] at level
    have inZone := zone_swap_endpoint trace side t.val (by rw [level]; exact (index t).gateRank.isLt)
    have opposite := (Finset.mem_filter.mp t.property).2
    rw [opposite] at inZone
    have old : lib.time (!side) i < t.val := by
      by_contra! no
      have conf := confined_after_cut trace lib (!side) i t.val.castSucc no
      rw [Bool.not_not] at conf
      omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, old.trans_le exit⟩
  · intro t _ u _ eq
    have nearT := (discovery30 trace side (index t)).endpoint
    have nearU := (discovery30 trace side (index u)).endpoint
    change (index t).labelRank = (index u).labelRank at eq
    rw [(atTime t).2, eq] at nearT
    rw [(atTime u).2] at nearU
    apply Subtype.ext
    apply trace.noRepeat
    change trace.swappedPair t.val = trace.swappedPair u.val
    rw [side_pair_eq trace side, side_pair_eq trace side u.val, ← nearT, ← nearU,
      (Finset.mem_filter.mp t.property).2, (Finset.mem_filter.mp u.property).2]

private theorem top_cross_not_outermost (trace : AllowableHalfPeriod30)
    (perfect : PerfectOuterSchedule30 trace) (side : Bool) (i : Fin 10) (rank : i.val < 9)
    (earlier : perfect.liberation.time side 0 < perfect.liberation.time (!side) i)
    (s : Fin 436) :
    0 < (sidePosition trace side (outerLabel30 trace (!side) i) s).val := by
  classical
  let x := outerLabel30 trace (!side) i
  let lib := perfect.liberation
  let g0 := 9 - i.val
  let later := (Finset.univ : Finset (Fin 10)).filter fun j => lib.time (!side) i < lib.time side j
  have fewer : later.card < 10 := by
    have sub : later ⊆ (Finset.univ : Finset (Fin 10)).erase 0 := by
      intro j hj
      exact Finset.mem_erase.mpr ⟨fun eq => (not_lt_of_ge earlier.le) (eq ▸ (Finset.mem_filter.mp hj).2),
        Finset.mem_univ _⟩
    exact lt_of_le_of_lt (Finset.card_le_card sub) (by decide +kernel)
  by_contra! extreme
  let credit := doubleCredit30 trace (!side) i
  let creditSteps := credit.image (fun d => (discovery30 trace (!side) d).time)
  have csCard : creditSteps.card = min (i.val + 1) later.card := by
    rw [Finset.card_image_of_injective _ (discovery_time_injective trace (!side))]
    change (doubleCredit30 trace (!side) i).card = _
    rw [perfect.savings_eq, Bool.not_not]
    rfl
  have csIn : creditSteps ⊆ partnerExitSteps trace side i := by
    intro t ht
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨di, de, other⟩ := (Finset.mem_filter.mp hd).2
    obtain ⟨e, _, same⟩ := Finset.mem_image.mp other
    have et : (discovery30 trace side e).time = (discovery30 trace (!side) d).time := by
      cases side <;> exact same
    have ee : e.entry = false := by
      have h := matching_discovery_opposite_entry trace side e d et
      rw [de] at h
      cases he : e.entry
      · rfl
      · simpa only [he, Bool.not_true] using h
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ee⟩, et⟩, ?_⟩
    exact (di ▸ (discovery30 trace (!side) d).endpoint).symm
  have csGate (t : Fin 435) (ht : t ∈ creditSteps) : g0 ≤ (sideGate30 trace side t).val := by
    obtain ⟨d, hd, dt⟩ := Finset.mem_image.mp ht
    obtain ⟨di, de, _⟩ := (Finset.mem_filter.mp hd).2
    have dest : d.targetSide (!side) = side := by simp [DiscoveryIndex30.targetSide, de]
    have atGate := (discovery30 trace (!side) d).level
    rw [dest, dt] at atGate
    rw [atGate]
    have g := d.1.property
    change 9 - d.labelRank.val ≤ d.gateRank.val at g
    rwa [di] at g
  have each (g : Fin g0) : ∃ t : Fin 435, t ∈ partnerExitSteps trace side i ∧
      (sideGate30 trace side t).val = g.val := by
    obtain ⟨t, _, _, prior, hit⟩ := exists_transition_between30
      (fun j => (sidePosition trace side x j).val < g.val + 1) 0 s (Fin.zero_le _)
      (by rw [side_opposite_label_initial]; have := g.isLt; change g.val < 9 - i.val at this; omega)
      (by change (sidePosition trace side x s).val ≤ 0 at extreme; omega)
    obtain ⟨endp, gate⟩ := entry_gate trace side x t (g.val + 1)
      (Nat.le_of_not_gt (prior _ (Fin.zero_le _) le_rfl)) hit
    have eq : (sideGate30 trace side t).val = g.val := Nat.succ_inj.mp gate
    have gz : g.val < 9 - i.val := g.isLt
    have zone : (sideGate30 trace side t).val < 10 := by omega
    refine ⟨t, Finset.mem_filter.mpr ⟨?_, endp.symm⟩, eq⟩
    rcases perfect_zone_discovery trace perfect side t zone with ⟨d, de, dt⟩ | ⟨d, de, dt⟩
    · exact Finset.mem_image.mpr ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, de⟩, dt⟩
    · have endpoint := (discovery30 trace (!side) d).endpoint
      rw [dt, ← endp] at endpoint
      have di : d.labelRank = i := outerLabel_injective trace (!side) endpoint
      have dest : d.targetSide (!side) = side := by simp [DiscoveryIndex30.targetSide, de]
      have level := (discovery30 trace (!side) d).level
      rw [dest, dt, eq] at level
      have bound := d.1.property
      change 9 - d.labelRank.val ≤ d.gateRank.val at bound
      rw [di] at bound
      omega
  let exTime (g : Fin g0) := Classical.choose (each g)
  have exSpec (g : Fin g0) := Classical.choose_spec (each g)
  let exSteps := Finset.univ.image exTime
  have exIn : exSteps ⊆ partnerExitSteps trace side i := by
    intro t ht
    obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp ht
    exact (exSpec g).1
  have exCard : exSteps.card = g0 := by
    rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
    intro g h eq
    apply Fin.ext
    exact (exSpec g).2.symm.trans ((congrArg (fun t => (sideGate30 trace side t).val) eq).trans (exSpec h).2)
  have disjoint : Disjoint creditSteps exSteps := Finset.disjoint_left.mpr (by
    intro t hc he
    obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp he
    have lower := csGate (exTime g) hc
    rw [(exSpec g).2] at lower
    exact (not_lt_of_ge lower) g.isLt)
  have sum := Finset.card_le_card (Finset.union_subset csIn exIn)
  rw [Finset.card_union_of_disjoint disjoint, csCard, exCard] at sum
  have le := partnerExitSteps_cap trace lib side i
  change (partnerExitSteps trace side i).card ≤ later.card at le
  dsimp [g0] at sum
  omega

private theorem stays_inside_after_visit (trace : AllowableHalfPeriod30)
    (side : Bool) (i : Fin 10) (level : ℕ) (s u : Fin 436) (su : s ≤ u)
    (inside : (sidePosition trace side (outerLabel30 trace (!side) i) s).val < level)
    (final : (sidePosition trace side (outerLabel30 trace (!side) i) (Fin.last 435)).val < level)
    (allEntries : ∀ t : Fin 435, s ≤ t.castSucc →
      level ≤ (sidePosition trace side (outerLabel30 trace (!side) i) t.castSucc).val →
      (sidePosition trace side (outerLabel30 trace (!side) i) t.succ).val < level →
      ∀ j ≤ t.castSucc, level ≤ (sidePosition trace side (outerLabel30 trace (!side) i) j).val) :
    (sidePosition trace side (outerLabel30 trace (!side) i) u).val < level := by
  by_contra! outside
  obtain ⟨t, ut, _, prior, hit⟩ := exists_transition_between30
    (fun j => (sidePosition trace side (outerLabel30 trace (!side) i) j).val < level)
    u (Fin.last 435) (Fin.le_last _) (Nat.not_lt.mpr outside) final
  exact (not_lt_of_ge (allEntries t (su.trans ut) (Nat.le_of_not_gt (prior _ ut le_rfl)) hit
    s (su.trans ut))) inside

/-- The last label of one side released before the opposite outermost
label must precede the entire opposite release run. -/
theorem last_before_opposite_run (trace : AllowableHalfPeriod30)
    (perfect : PerfectOuterSchedule30 trace) (side : Bool) (i : Fin 10) (rank : i.val < 9)
    (before : perfect.liberation.time (!side) i < perfect.liberation.time side 9)
    (higher : ∀ j : Fin 10, i < j → perfect.liberation.time side 9 < perfect.liberation.time (!side) j) :
    perfect.liberation.time (!side) i < perfect.liberation.time side 0 := by
  classical
  let x := outerLabel30 trace (!side) i
  let lib := perfect.liberation
  by_contra! notBefore
  have sep : lib.time side 0 ≠ lib.time (!side) i := by
    cases side
    · exact lib.separate _ _
    · exact (lib.separate _ _).symm
  have earlier := lt_of_le_of_ne notBefore sep
  obtain ⟨u, uLast, uZone, pair⟩ := top_crosses_in_zone trace perfect side i before higher
  obtain ⟨inside, entryOnly⟩ := entry_history_of_top_cross trace perfect side i u pair uLast uZone
  let s := u.succ
  let r := (sidePosition trace side x s).val
  have rPos : 0 < r := top_cross_not_outermost trace perfect side i rank earlier s
  have rLt : r < 10 := inside
  have stays (v : Fin 436) (sv : s ≤ v) : (sidePosition trace side x v).val < 10 := by
    apply stays_inside_after_visit trace side i 10 s v sv inside
    · rw [side_opposite_label_final]; omega
    · intro t st bt at' j jt
      obtain ⟨endp, gate⟩ := entry_gate trace side x t 10 bt at'
      have late : u < t := st
      obtain ⟨d, de, di, dt⟩ := entryOnly t late (by omega) endp
      exact (incoming_discovery_history trace side i t 10 gate d de di dt).1 j jt
  let pos (k : Fin r) : Fin 30 := ⟨k.val, lt_of_lt_of_le k.isLt (by omega)⟩
  let label (k : Fin r) := trace.order s (if side then (pos k).rev else pos k)
  have atPos (k : Fin r) : sidePosition trace side (label k) s = pos k :=
    side_label_at trace side s (pos k)
  have leftOf (k : Fin r) : sidePosition trace side (label k) s < sidePosition trace side x s := by
    rw [atPos]
    exact k.isLt
  have initialOrder (k : Fin r) : sidePosition trace side (label k) 0 < sidePosition trace side x 0 := by
    by_contra! no
    have diff : label k ≠ x := fun eq => (lt_irrefl _) (eq ▸ leftOf k)
    have strict := lt_of_le_of_ne no (fun eq => diff (sidePosition_injective trace side 0 eq.symm))
    change (sidePosition trace side x 0).val < (sidePosition trace side (label k) 0).val at strict
    change (sidePosition trace side (outerLabel30 trace (!side) i) 0).val <
      (sidePosition trace side (label k) 0).val at strict
    rw [side_opposite_label_initial] at strict
    have opposite := sidePosition_other_value trace side (label k) 0
    obtain ⟨j, hj⟩ := (side_initial_lt10_iff trace (!side) (label k)).mp (by omega)
    rw [← hj, side_opposite_label_initial] at strict
    have jHigh : i < j := by change i.val < j.val; omega
    have conf := confined_after_cut trace lib (!side) j s (Nat.succ_le_of_lt (uLast.trans_lt (higher j jHigh)))
    rw [Bool.not_not, hj, atPos] at conf
    change 20 ≤ k.val at conf
    have := k.isLt
    omega
  have each (k : Fin r) : ∃ d : DiscoveryIndex30, d.entry = true ∧ d.labelRank = i ∧
      d.gateRank.val < r ∧ 0 < d.gateRank.val ∧
      trace.swappedPair (discovery30 trace (!side) d).time = {label k, x} := by
    have diff : label k ≠ x := fun eq => (lt_irrefl _) (eq ▸ leftOf k)
    obtain ⟨t, pair'⟩ := trace.eachPair (label k) x diff
    change trace.swappedPair t = {label k, x} at pair'
    have late : s ≤ t.castSucc := by
      by_contra! no
      have h := (side_order_after_pair trace side (label k) x t pair' s no).mp (leftOf k)
      rw [sidePosition_final, sidePosition_final, Fin.rev_lt_rev] at h
      exact lt_asymm h (initialOrder k)
    have oriented : label k = swapEndpoint trace t side ∧ x = swapEndpoint trace t (!side) := by
      rcases (unordered_pair_eq diff).mp (pair'.symm.trans (side_pair_eq trace side t)) with h | h
      · exact h
      · have p := other_endpoint_initial_nearer trace side t
        rw [← h.1, ← h.2] at p
        exact (lt_asymm p (initialOrder k)).elim
    have vInside := stays t.castSucc late
    rw [oriented.2, sidePosition_far] at vInside
    change (sideGate30 trace side t).val + 1 < 10 at vInside
    have ut : u < t := late
    obtain ⟨d, de, di, dt⟩ := entryOnly t ut (by omega) oriented.2
    have dest : d.targetSide (!side) = side := by simp [DiscoveryIndex30.targetSide, de]
    have h := (discovery30 trace (!side) d).history s (dt.symm ▸ late)
    simp only [de, ↓reduceIte, dest, di] at h
    change d.gateRank.val + 1 ≤ r at h
    have compulsory := d.1.property
    change 9 - d.labelRank.val ≤ d.gateRank.val at compulsory
    rw [di] at compulsory
    exact ⟨d, de, di, by omega, by omega, dt.symm ▸ pair'⟩
  let find (k : Fin r) := Classical.choose (each k)
  have found (k : Fin r) := Classical.choose_spec (each k)
  let key (k : Fin r) : Fin r := ⟨(find k).gateRank.val, (found k).2.2.1⟩
  let zero : Fin r := ⟨0, rPos⟩
  have impossible : (Finset.univ : Finset (Fin r)).card ≤
      ((Finset.univ : Finset (Fin r)).erase zero).card := by
    apply Finset.card_le_card_of_injOn key
    · intro k _
      apply Finset.mem_erase.mpr
      refine ⟨?_, Finset.mem_univ _⟩
      intro eq
      have p := congrArg Fin.val eq
      change (find k).gateRank.val = 0 at p
      have h : 0 < (find k).gateRank.val := (found k).2.2.2.1
      omega
    · intro k _ l _ eq
      have same : find k = find l := by
        apply Prod.ext
        · apply Subtype.ext
          have eq' : (find k).gateRank.val = (find l).gateRank.val := congrArg (fun i : Fin r => i.val) eq
          exact Prod.ext ((found k).2.1.trans (found l).2.1.symm) (Fin.ext eq')
        · exact (found k).1.trans (found l).1.symm
      have pairK := (found k).2.2.2.2
      have pairL := (found l).2.2.2.2
      change trace.swappedPair (discovery30 trace (!side) (find k)).time = {label k, x} at pairK
      change trace.swappedPair (discovery30 trace (!side) (find l)).time = {label l, x} at pairL
      rw [same] at pairK
      have belongs : label k ∈ ({label l, x} : Finset (Fin 30)) := by rw [← pairL, pairK]; simp
      rcases Finset.mem_insert.mp belongs with equal | equal
      · apply Fin.ext
        have equal' : pos k = pos l := (atPos k).symm.trans
          ((congrArg (fun a => sidePosition trace side a s) equal).trans (atPos l))
        exact congrArg (fun p : Fin 30 => p.val) equal'
      · have neq : label k ≠ x := fun eq' => (lt_irrefl _) (eq' ▸ leftOf k)
        exact (neq (Finset.mem_singleton.mp equal)).elim
  rw [Finset.card_erase_of_mem (Finset.mem_univ zero), Finset.card_univ, Fintype.card_fin] at impossible
  omega

/-- One complete outer release run occurs between a prefix and a suffix
of the other side. The suffix is nonempty. -/
theorem perfect_release_runs (trace : AllowableHalfPeriod30) (perfect : PerfectOuterSchedule30 trace) :
    ∃ (side : Bool) (cut : Fin 10),
      (∀ i : Fin 10, i < cut → ∀ j : Fin 10, perfect.liberation.time (!side) i < perfect.liberation.time side j) ∧
      (∀ i : Fin 10, cut ≤ i → ∀ j : Fin 10, perfect.liberation.time side j < perfect.liberation.time (!side) i) := by
  classical
  let lib := perfect.liberation
  have oriented : ∃ side : Bool, lib.time side 9 < lib.time (!side) 9 := by
    rcases lt_or_gt_of_ne (lib.separate 9 9) with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  obtain ⟨side, top⟩ := oriented
  let before := (Finset.univ : Finset (Fin 10)).filter fun i => lib.time (!side) i < lib.time side 9
  have sideNe (i : Fin 10) : lib.time side 9 ≠ lib.time (!side) i := by
    cases side
    · exact lib.separate _ _
    · exact (lib.separate _ _).symm
  by_cases some : before.Nonempty
  · let i := before.max' some
    have hiMem : i ∈ before := Finset.max'_mem before some
    have hi : lib.time (!side) i < lib.time side 9 := (Finset.mem_filter.mp hiMem).2
    have rank : i.val < 9 := by
      have ine : i ≠ 9 := fun eq => (lt_asymm top) (eq ▸ hi)
      exact lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) (fun eq => ine (Fin.ext eq))
    let cut : Fin 10 := ⟨i.val + 1, by omega⟩
    have higher (j : Fin 10) (ij : i < j) : lib.time side 9 < lib.time (!side) j := by
      rcases lt_or_gt_of_ne (sideNe j) with h | h
      · exact h
      · exact (not_lt_of_ge (Finset.le_max' before j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))) ij |>.elim
    have first := last_before_opposite_run trace perfect side i rank hi higher
    refine ⟨side, cut, ?_, ?_⟩
    · intro j jc k
      have ji : j ≤ i := Nat.le_of_lt_succ jc
      exact (((lib.increasing perfect.unconfined (!side)).monotone ji).trans_lt first).trans_le
        ((lib.increasing perfect.unconfined side).monotone (Fin.zero_le k))
    · intro j cj k
      have ij : i < j := cj
      exact ((lib.increasing perfect.unconfined side).monotone
        (show k ≤ (9 : Fin 10) from Nat.le_of_lt_succ k.isLt)).trans_lt (higher j ij)
  · refine ⟨side, 0, fun i hi => (Fin.not_lt_zero i hi).elim, ?_⟩
    intro i _ j
    have after : lib.time side 9 < lib.time (!side) i := by
      rcases lt_or_gt_of_ne (sideNe i) with h | h
      · exact h
      · exact (some ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩).elim
    exact ((lib.increasing perfect.unconfined side).monotone
      (show j ≤ (9 : Fin 10) from Nat.le_of_lt_succ j.isLt)).trans_lt after

/-- Every exit discovery made by a label of the terminal suffix is
paired with an incoming discovery of the other side. -/
theorem suffix_exits_are_double (trace : AllowableHalfPeriod30) (perfect : PerfectOuterSchedule30 trace)
    (early : Bool) (cut : Fin 10)
    (preRun : ∀ i : Fin 10, i < cut → ∀ j : Fin 10, perfect.liberation.time (!early) i < perfect.liberation.time early j)
    (postRun : ∀ i : Fin 10, cut ≤ i → ∀ j : Fin 10, perfect.liberation.time early j < perfect.liberation.time (!early) i)
    (e : DiscoveryIndex30) (exit : e.entry = false) (late : cut ≤ e.labelRank) :
    (discovery30 trace (!early) e).time ∈ discoverySteps30 trace early := by
  classical
  let lib := perfect.liberation
  let E := (Finset.univ : Finset DiscoveryIndex30).filter
    fun d => d.entry = true ∧ (discovery30 trace early d).time ∈ discoverySteps30 trace (!early)
  let X := (Finset.univ : Finset DiscoveryIndex30).filter
    fun d => d.entry = false ∧ (discovery30 trace (!early) d).time ∈ discoverySteps30 trace early
  let S := (Finset.univ : Finset DiscoveryIndex30).filter fun d => d.entry = false ∧ cut ≤ d.labelRank
  have pairs : E.image (fun d => (discovery30 trace early d).time) =
      X.image (fun d => (discovery30 trace (!early) d).time) := by
    ext t
    constructor
    · intro ht
      obtain ⟨d, hd, dt⟩ := Finset.mem_image.mp ht
      obtain ⟨de, partner⟩ := (Finset.mem_filter.mp hd).2
      obtain ⟨q, _, same⟩ := Finset.mem_image.mp partner
      have qexit := matching_discovery_opposite_entry trace early d q same.symm
      rw [de] at qexit
      refine Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, qexit, ?_⟩, same.trans dt⟩
      exact Finset.mem_image.mpr ⟨d, Finset.mem_univ _, same.symm⟩
    · intro ht
      obtain ⟨q, hq, qt⟩ := Finset.mem_image.mp ht
      obtain ⟨qe, partner⟩ := (Finset.mem_filter.mp hq).2
      obtain ⟨d, _, same⟩ := Finset.mem_image.mp partner
      have qExit := matching_discovery_opposite_entry trace early d q same
      have dEntry : d.entry = true := by
        rw [qe] at qExit
        cases h : d.entry
        · exact False.elim (Bool.noConfusion (by simpa only [h, Bool.not_false] using qExit))
        · rfl
      refine Finset.mem_image.mpr ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, dEntry, ?_⟩, same.trans qt⟩
      exact Finset.mem_image.mpr ⟨q, Finset.mem_univ _, same.symm⟩
  have cardEq := congrArg Finset.card pairs
  rw [Finset.card_image_of_injective _ (discovery_time_injective trace early),
    Finset.card_image_of_injective _ (discovery_time_injective trace (!early))] at cardEq
  have subset : X ⊆ S := by
    intro q hq
    obtain ⟨qe, partner⟩ := (Finset.mem_filter.mp hq).2
    obtain ⟨d, _, time⟩ := Finset.mem_image.mp partner
    have dd := matching_discovery_opposite_entry trace early d q time
    have de : d.entry = true := by
      rw [qe] at dd
      cases h : d.entry
      · exact False.elim (Bool.noConfusion (by simpa only [h, Bool.not_false] using dd))
      · rfl
    have before := liberation_before_entry lib early d de
    have after := exit_before_liberation lib (!early) q qe
    rw [time] at before
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, qe, ?_⟩
    by_contra! no
    exact (lt_asymm (before.trans_le after)) (preRun q.labelRank no d.labelRank)
  have later (i : Fin 10) : (Finset.univ.filter fun j : Fin 10 => lib.time early i < lib.time (!early) j) =
      (Finset.univ.filter fun j : Fin 10 => cut ≤ j) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => le_of_not_gt (fun no => lt_asymm h (preRun j no i)), fun h => postRun j h i⟩
  have sum : E.card =
      ∑ i : Fin 10, min (i.val + 1) ((Finset.univ : Finset (Fin 10)).filter fun j => cut ≤ j).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := DiscoveryIndex30.labelRank)
      (s := E) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    apply Finset.sum_congr rfl
    intro i _
    have fiber : (E.filter fun d => d.labelRank = i) = doubleCredit30 trace early i := by
      ext d
      simp only [E, doubleCredit30, Finset.mem_filter, Finset.mem_univ, true_and]
      exact and_comm
    rw [fiber, perfect.savings_eq, liberationCapacity, later i]
  have table : ∀ p : Fin 10,
      (∑ i : Fin 10, min (i.val + 1) ((Finset.univ : Finset (Fin 10)).filter fun j => p ≤ j).card) =
        ((Finset.univ : Finset DiscoveryIndex30).filter fun d => d.entry = false ∧ p ≤ d.labelRank).card := by
    decide +kernel
  have eq : X = S := Finset.eq_of_subset_of_card_le subset (by
    rw [← cardEq, sum, table cut])
  have mem : e ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, exit, late⟩
  rw [← eq] at mem
  exact (Finset.mem_filter.mp mem).2.2

theorem suffix_zone_entry_after (trace : AllowableHalfPeriod30) (perfect : PerfectOuterSchedule30 trace)
    (early : Bool) (cut : Fin 10)
    (preRun : ∀ i : Fin 10, i < cut → ∀ j : Fin 10, perfect.liberation.time (!early) i < perfect.liberation.time early j)
    (postRun : ∀ i : Fin 10, cut ≤ i → ∀ j : Fin 10, perfect.liberation.time early j < perfect.liberation.time (!early) i)
    (t : Fin 435) (after : perfect.liberation.time early 0 ≤ t)
    (zone : (sideGate30 trace (!early) t).val < 10) :
    ∃ d : DiscoveryIndex30, d.entry = true ∧ (discovery30 trace early d).time = t := by
  rcases perfect_zone_discovery trace perfect (!early) t zone with ⟨e, ee, et⟩ | ⟨d, de, dt⟩
  · have late : cut ≤ e.labelRank := by
      by_contra! p
      have bound := exit_before_liberation perfect.liberation (!early) e ee
      rw [et] at bound
      exact (not_lt_of_ge (after.trans bound)) (preRun e.labelRank p 0)
    obtain ⟨d, _, same⟩ := Finset.mem_image.mp (suffix_exits_are_double trace perfect early cut preRun postRun e ee late)
    have enters := matching_discovery_opposite_entry trace early d e same
    rw [ee] at enters
    have de : d.entry = true := by
      cases h : d.entry
      · exact False.elim (Bool.noConfusion (by simpa only [h, Bool.not_false] using enters))
      · rfl
    exact ⟨d, de, same.trans et⟩
  · exact ⟨d, de, by cases early <;> exact dt⟩

private theorem suffix_entry_history (trace : AllowableHalfPeriod30) (perfect : PerfectOuterSchedule30 trace)
    (early : Bool) (cut : Fin 10)
    (preRun : ∀ i : Fin 10, i < cut → ∀ j : Fin 10, perfect.liberation.time (!early) i < perfect.liberation.time early j)
    (postRun : ∀ i : Fin 10, cut ≤ i → ∀ j : Fin 10, perfect.liberation.time early j < perfect.liberation.time (!early) i)
    (i : Fin 10) (level : ℕ) (outer : level ≤ 10) (t : Fin 435)
    (before : level ≤ (sidePosition trace (!early) (outerLabel30 trace early i) t.castSucc).val)
    (after : (sidePosition trace (!early) (outerLabel30 trace early i) t.succ).val < level) :
    (∀ j ≤ t.castSucc, level ≤ (sidePosition trace (!early) (outerLabel30 trace early i) j).val) ∧
      (sidePosition trace (!early) (outerLabel30 trace early i) (Fin.last 435)).val < level := by
  let x := outerLabel30 trace early i
  have started : perfect.liberation.time early 0 ≤ t := by
    by_contra! past
    have keep := confined_after_cut trace perfect.liberation early i t.succ
      ((show t.succ ≤ (perfect.liberation.time early 0).castSucc from Nat.succ_le_of_lt past).trans
        ((perfect.liberation.increasing perfect.unconfined early).monotone (Fin.zero_le i)))
    omega
  obtain ⟨endp, gate⟩ := entry_gate trace (!early) x t level before after
  obtain ⟨d, de, dt⟩ := suffix_zone_entry_after trace perfect early cut preRun postRun t started (by omega)
  have positionD := (discovery30 trace early d).endpoint
  rw [Bool.not_not] at endp
  rw [dt, ← endp] at positionD
  have rank : d.labelRank = i := outerLabel_injective trace early positionD
  cases early <;> exact incoming_discovery_history trace _ i t level gate d de rank dt

private theorem suffix_stay_after_entry (trace : AllowableHalfPeriod30) (perfect : PerfectOuterSchedule30 trace)
    (early : Bool) (cut : Fin 10)
    (preRun : ∀ i : Fin 10, i < cut → ∀ j : Fin 10, perfect.liberation.time (!early) i < perfect.liberation.time early j)
    (postRun : ∀ i : Fin 10, cut ≤ i → ∀ j : Fin 10, perfect.liberation.time early j < perfect.liberation.time (!early) i)
    (i : Fin 10) (level : ℕ) (outer : level ≤ 10) (s u : Fin 436) (su : s ≤ u)
    (inside : (sidePosition trace (!early) (outerLabel30 trace early i) s).val < level) :
    (sidePosition trace (!early) (outerLabel30 trace early i) u).val < level := by
  let x := outerLabel30 trace early i
  let P (j : Fin 436) := (sidePosition trace (!early) x j).val < level
  have init : ¬ P 0 := by
    have h := side_opposite_label_initial trace (!early) i
    rw [Bool.not_not] at h
    change ¬ (sidePosition trace (!early) x 0).val < level
    change (sidePosition trace (!early) x 0).val = 20 + i.val at h
    omega
  obtain ⟨t, t0, _, prior, hit⟩ := exists_transition_between30 P 0 s (Fin.zero_le _) init inside
  have H := suffix_entry_history trace perfect early cut preRun postRun i level outer
  have final := (H t (Nat.le_of_not_gt (prior _ t0 le_rfl)) hit).2
  cases early <;> exact stays_inside_after_visit trace _ i level s u su inside final (fun t _ before after =>
    (H t before after).1)

/-- From the first release in the middle run until its last release,
there are no critical swaps in the opposite zone. -/
theorem suffix_zone_unchanged (trace : AllowableHalfPeriod30) (perfect : PerfectOuterSchedule30 trace)
    (early : Bool) (cut : Fin 10)
    (preRun : ∀ i : Fin 10, i < cut → ∀ j : Fin 10, perfect.liberation.time (!early) i < perfect.liberation.time early j)
    (postRun : ∀ i : Fin 10, cut ≤ i → ∀ j : Fin 10, perfect.liberation.time early j < perfect.liberation.time (!early) i)
    (t : Fin 435) (start : perfect.liberation.time early 0 ≤ t) (finish : t ≤ perfect.liberation.time early 9) :
    10 ≤ (sideGate30 trace (!early) t).val := by
  have stay (i : Fin 10) (level : ℕ) (outer : level ≤ 10) (s u : Fin 436) (su : s ≤ u) :
      (sidePosition trace (!early) (outerLabel30 trace (!!early) i) s).val < level →
      (sidePosition trace (!early) (outerLabel30 trace (!!early) i) u).val < level := by
    cases early <;> exact suffix_stay_after_entry trace perfect _ cut preRun postRun i level outer s u su
  obtain ⟨w, wBefore, _, first⟩ := first_opposite_entrant_of_stays trace (!early) stay
  have later : perfect.liberation.time early 9 < w := by
    by_contra! earlier
    have h := confined_after_cut trace perfect.liberation early 9 w.castSucc earlier
    have pos : (sidePosition trace (!early) (outerLabel30 trace early 9) w.castSucc).val = 10 := by
      cases early <;> exact wBefore
    omega
  by_contra! zone
  obtain ⟨d, de, dt⟩ := suffix_zone_entry_after trace perfect early cut preRun postRun t start zone
  have crossed := (discovery30 trace early d).crosses
  have dest : d.targetSide early = !early := by simp [DiscoveryIndex30.targetSide, de]
  simp only [de, ↓reduceIte, dest, dt] at crossed
  have gap := first d.labelRank t.succ (show t.succ ≤ w.castSucc from Nat.succ_le_of_lt (finish.trans_lt later))
  have same : 10 ≤ (sidePosition trace (!early) (outerLabel30 trace early d.labelRank) t.succ).val := by
    cases early <;> exact gap
  have := d.gateRank.isLt
  omega

end HalvingLines
