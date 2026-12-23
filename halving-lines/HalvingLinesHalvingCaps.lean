module

public import HalvingLinesCenterEntry

@[expose] public section

set_option backward.privateInPublic true


namespace HalvingLines

open AllowableHalfPeriod
open scoped Classical

private def middleMoves (trace : AllowableHalfPeriod30) (x : Fin 30) (right : Bool) :
    Finset (Fin 435) :=
  Finset.univ.filter fun t => trace.gate t = 14 ∧ x = swapEndpoint trace t (!right)

private noncomputable def middleOut (trace : AllowableHalfPeriod30) (x : Fin 30) : Finset (Fin 435) := by
  classical
  exact (middleMoves trace x true).filter fun t => initiallyFirstTen trace (swapEndpoint trace t true)

private def earlierThan (s : Fin 436) (t : Fin 435) : Prop := t.val < s.val
private instance (s : Fin 436) (t : Fin 435) : Decidable (earlierThan s t) :=
  inferInstanceAs (Decidable (t.val < s.val))

private def halfPosition (p : Fin 30) : ℕ := if 15 ≤ p.val then 1 else 0

private theorem middle_move_numeric (g : Fin 29) (p : Fin 30) :
    halfPosition p + (if g = 14 ∧ p = g.castSucc then 1 else 0) =
      halfPosition (Equiv.swap g.castSucc g.succ p) + (if g = 14 ∧ p = g.succ then 1 else 0) := by
  revert g p
  decide +kernel

private theorem middle_move_at_step (trace : AllowableHalfPeriod30) (x : Fin 30) (t : Fin 435) :
    halfPosition (trace.position x t.castSucc) + (if t ∈ middleMoves trace x true then 1 else 0) =
      halfPosition (trace.position x t.succ) + (if t ∈ middleMoves trace x false then 1 else 0) := by
  rw [position_step]
  simpa only [middleMoves, Finset.mem_filter, Finset.mem_univ, true_and, position, swapEndpoint,
    Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_false, ite_true, Equiv.symm_apply_eq] using
    middle_move_numeric (trace.gate t) (trace.position x t.castSucc)

private theorem count_at_succ (S : Finset (Fin 435)) (t : Fin 435) :
    (S.filter (earlierThan t.succ)).card =
      (S.filter (earlierThan t.castSucc)).card + if t ∈ S then 1 else 0 := by
  by_cases h : t ∈ S
  · have same : S.filter (earlierThan t.succ) = insert t (S.filter (earlierThan t.castSucc)) := by
      ext v
      by_cases eq : v = t
      · subst v
        simp [earlierThan, h]
      · have indices : v.val ≠ t.val := fun e => eq (Fin.ext e)
        have time : v.val < t.val + 1 ↔ v.val < t.val := by omega
        simp only [Finset.mem_filter, Finset.mem_insert, eq, false_or, earlierThan, Fin.val_succ, Fin.val_castSucc, time]
    have no : t ∉ S.filter (earlierThan t.castSucc) := by simp [earlierThan]
    rw [same, Finset.card_insert_of_notMem no, ite_eq_left h]
  · have same : S.filter (earlierThan t.succ) = S.filter (earlierThan t.castSucc) := by
      ext v
      by_cases eq : v = t
      · subst v
        simp [h]
      · have indices : v.val ≠ t.val := fun e => eq (Fin.ext e)
        have time : v.val < t.val + 1 ↔ v.val < t.val := by omega
        simp only [Finset.mem_filter, earlierThan, Fin.val_succ, Fin.val_castSucc, time]
    simp [same, h]

private theorem middle_move_prefix (trace : AllowableHalfPeriod30) (x : Fin 30) (s : Fin 436) :
    ((middleMoves trace x true).filter (earlierThan s)).card + halfPosition (trace.position x 0) =
      ((middleMoves trace x false).filter (earlierThan s)).card + halfPosition (trace.position x s) := by
  induction s using Fin.induction with
  | zero =>
    have empty (dir : Bool) : (middleMoves trace x dir).filter (earlierThan 0) = ∅ := by
      apply Finset.filter_false_of_mem
      intro t _
      exact Nat.not_lt_zero _
    rw [empty, empty]
  | succ t ih =>
    rw [count_at_succ, count_at_succ]
    have step := middle_move_at_step trace x t
    omega

private theorem middle_move_prefix_bound (trace : AllowableHalfPeriod30) (x : Fin 30) (s : Fin 436) :
    ((middleMoves trace x true).filter (earlierThan s)).card ≤
      1 + ((middleMoves trace x false).filter (earlierThan s)).card := by
  have balance := middle_move_prefix trace x s
  have cap : halfPosition (trace.position x s) ≤ 1 := by unfold halfPosition; split <;> decide
  omega

private theorem middle_move_suffix_bound (trace : AllowableHalfPeriod30) (x : Fin 30) (s : Fin 436) :
    ((middleMoves trace x true).filter (fun t => ¬ earlierThan s t)).card ≤
      1 + ((middleMoves trace x false).filter (fun t => ¬ earlierThan s t)).card := by
  have prefixEq := middle_move_prefix trace x s
  have totalEq := middle_move_prefix trace x (Fin.last 435)
  have all (dir : Bool) : (middleMoves trace x dir).filter (earlierThan (Fin.last 435)) =
      middleMoves trace x dir := Finset.filter_true_of_mem (fun t _ => t.isLt)
  rw [all, all] at totalEq
  have countR := Finset.card_filter_add_card_filter_not (s := middleMoves trace x true) (earlierThan s)
  have countL := Finset.card_filter_add_card_filter_not (s := middleMoves trace x false) (earlierThan s)
  have cap : halfPosition (trace.position x (Fin.last 435)) ≤ 1 := by unfold halfPosition; split <;> decide
  omega

private theorem inCenterGate_iff (g : Fin 29) : inCenterGates false g ↔ g = 14 := by
  revert g
  decide +kernel

private theorem rankOut_middle_eq (trace : AllowableHalfPeriod30) (a : Fin 10) :
    rankOut (firstTenCenterGraph trace false) a = (middleOut trace (firstTenLabel trace a)).card := by
  classical
  have h := graph_degree_motion trace 14 1 true a
  change rankOut (firstTenCenterGraph trace false) a =
    firstTenBandMotionCount trace 14 1 true (firstTenLabel trace a) at h
  rw [h, firstTenBandMotionCount, middleOut, middleMoves, Finset.card_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro t _
  have gate : inBandGates 14 1 (trace.gate t) ↔ trace.gate t = 14 := inCenterGate_iff _
  by_cases init : initiallyFirstTen trace (swapEndpoint trace t true) <;>
    simp [motionWeight, gate, init]

private theorem endpoints_ne (trace : AllowableHalfPeriod30) (t : Fin 435) :
    swapEndpoint trace t false ≠ swapEndpoint trace t true := by
  intro eq
  have h := (trace.order t.castSucc).injective eq
  have val := congrArg (fun p : Fin 30 => p.val) h
  change (trace.gate t).val = (trace.gate t).val + 1 at val
  omega

private theorem endpoints_before_cut (trace : AllowableHalfPeriod30) (t : Fin 435) (s : Fin 436)
    (future : ¬ earlierThan s t) :
    trace.position (swapEndpoint trace t false) s < trace.position (swapEndpoint trace t true) s := by
  have before : s.val ≤ t.val := Nat.le_of_not_gt future
  exact (precedes_at_interval_of_swap trace s (Fin.last 435) t before t.isLt).1

private theorem endpoints_after_cut (trace : AllowableHalfPeriod30) (t : Fin 435) (s : Fin 436)
    (past : earlierThan s t) :
    trace.position (swapEndpoint trace t true) s < trace.position (swapEndpoint trace t false) s := by
  have no := (precedes_at_interval_of_swap trace 0 s t (Nat.zero_le _) past).2
  have distinct : trace.position (swapEndpoint trace t true) s ≠ trace.position (swapEndpoint trace t false) s :=
    fun eq => (endpoints_ne trace t) ((trace.order s).symm.injective eq.symm)
  exact lt_of_le_of_ne (le_of_not_gt no) distinct

private theorem left_partner_firstTen (trace : AllowableHalfPeriod30) (a : Fin 10)
    (t : Fin 435) (xRight : firstTenLabel trace a = swapEndpoint trace t true) :
    initiallyFirstTen trace (swapEndpoint trace t false) := by
  have earlier := (precedes_at_interval_of_swap trace 0 (Fin.last 435) t (Nat.zero_le _) t.isLt).1
  change (trace.position (swapEndpoint trace t false) 0).val <
    (trace.position (swapEndpoint trace t true) 0).val at earlier
  rw [← xRight, firstTenLabel_position] at earlier
  change (trace.position (swapEndpoint trace t false) 0).val < 10
  omega

private noncomputable def firstTenPeers (trace : AllowableHalfPeriod30) (x : Fin 30)
    (s : Fin 436) (front : Bool) : Finset (Fin 30) := by
  classical
  exact Finset.univ.filter fun y => initiallyFirstTen trace y ∧
    (if front then trace.position x s < trace.position y s else trace.position y s < trace.position x s)

/-- Count one subset of the outgoing swaps and the complementary subset of
the incoming swaps using distinct partners on one side of the snapshot. -/
private theorem partner_snapshot_bound (trace : AllowableHalfPeriod30) (a : Fin 10)
    (s : Fin 436) (front : Bool) :
    let x := firstTenLabel trace a
    let out := (middleOut trace x).filter fun t => if front then ¬ earlierThan s t else earlierThan s t
    let back := (middleMoves trace x false).filter fun t => if front then earlierThan s t else ¬ earlierThan s t
    out.card + back.card ≤ (firstTenPeers trace x s front).card := by
  classical
  let x := firstTenLabel trace a
  let out := (middleOut trace x).filter fun t => if front then ¬ earlierThan s t else earlierThan s t
  let back := (middleMoves trace x false).filter fun t => if front then earlierThan s t else ¬ earlierThan s t
  change out.card + back.card ≤ _
  have separate : Disjoint out back := Finset.disjoint_left.mpr (by
    intro t ho hb
    have sideO := (Finset.mem_filter.mp ho).2
    have sideB := (Finset.mem_filter.mp hb).2
    cases front
    · exact sideB sideO
    · exact sideO sideB)
  rw [← Finset.card_union_of_disjoint separate]
  let peer (t : Fin 435) : Fin 30 := if t ∈ out then swapEndpoint trace t true else swapEndpoint trace t false
  have info (t : Fin 435) (ht : t ∈ out ∪ back) :
      peer t ∈ firstTenPeers trace x s front ∧ trace.swappedPair t = {x, peer t} := by
    rcases Finset.mem_union.mp ht with ho | hb
    · obtain ⟨base, timed⟩ := Finset.mem_filter.mp ho
      obtain ⟨moves, own⟩ := Finset.mem_filter.mp base
      have endp : x = swapEndpoint trace t false := (Finset.mem_filter.mp moves).2.2
      have label : peer t = swapEndpoint trace t true := ite_eq_left ho
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, label.symm ▸ own, ?_⟩, ?_⟩
      · rw [endp, label]
        cases front
        · exact endpoints_after_cut trace t s timed
        · exact endpoints_before_cut trace t s timed
      · rw [endp, label]
        rfl
    · have no : t ∉ out := fun ho => Finset.disjoint_left.mp separate ho hb
      obtain ⟨moves, timed⟩ := Finset.mem_filter.mp hb
      have endp : x = swapEndpoint trace t true := (Finset.mem_filter.mp moves).2.2
      have own := left_partner_firstTen trace a t endp
      have label : peer t = swapEndpoint trace t false := ite_eq_right no
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, label.symm ▸ own, ?_⟩, ?_⟩
      · rw [endp, label]
        cases front
        · exact endpoints_before_cut trace t s timed
        · exact endpoints_after_cut trace t s timed
      · rw [endp, label]
        exact Finset.pair_comm _ _
  apply Finset.card_le_card_of_injOn peer
  · exact fun t ht => (info t ht).1
  · intro t ht u hu eq
    apply trace.noRepeat
    change trace.swappedPair t = trace.swappedPair u
    rw [(info t ht).2, (info u hu).2]
    change peer t = peer u at eq
    rw [eq]

private theorem middleOut_peer_bound (trace : AllowableHalfPeriod30) (a : Fin 10) (s : Fin 436)
    (front : Bool) :
    (middleOut trace (firstTenLabel trace a)).card ≤
      1 + (firstTenPeers trace (firstTenLabel trace a) s front).card := by
  let x := firstTenLabel trace a
  change (middleOut trace x).card ≤ 1 + (firstTenPeers trace x s front).card
  have sum := Finset.card_filter_add_card_filter_not (s := middleOut trace x) (earlierThan s)
  have pick := partner_snapshot_bound trace a s front
  have sub : middleOut trace x ⊆ middleMoves trace x true := Finset.filter_subset _ _
  cases front
  · have card := Finset.card_le_card (Finset.filter_subset_filter (fun t => ¬ earlierThan s t) sub)
    have flux := middle_move_suffix_bound trace x s
    change ((middleOut trace x).filter (earlierThan s)).card +
      ((middleMoves trace x false).filter (fun t => ¬ earlierThan s t)).card ≤
        (firstTenPeers trace x s false).card at pick
    omega
  · have card := Finset.card_le_card (Finset.filter_subset_filter (earlierThan s) sub)
    have flux := middle_move_prefix_bound trace x s
    change ((middleOut trace x).filter (fun t => ¬ earlierThan s t)).card +
      ((middleMoves trace x false).filter (earlierThan s)).card ≤
        (firstTenPeers trace x s true).card at pick
    omega

/-- A rank at a cut where its color fills the middle third has at most
one outgoing halving per slot from the closer end of the middle third. -/
theorem rankOut_halving_le_snapshot_slot (trace : AllowableHalfPeriod30) (a : Fin 10) (s : Fin 436)
    (middle : ∀ b : Fin 10, 10 ≤ (trace.position (firstTenLabel trace b) s).val ∧
      (trace.position (firstTenLabel trace b) s).val < 20)
    (front : Bool) :
    rankOut (firstTenCenterGraph trace false) a ≤
      if front then 20 - (trace.position (firstTenLabel trace a) s).val
      else (trace.position (firstTenLabel trace a) s).val - 9 := by
  classical
  let x := firstTenLabel trace a
  let p := trace.position x s
  let slots (q : Fin 30) := (Finset.univ : Finset (Fin 30)).filter
    fun j => 10 ≤ j.val ∧ j.val < 20 ∧ (if front then q < j else j < q)
  have inject : (firstTenPeers trace x s front).card ≤ (slots p).card := by
    apply Finset.card_le_card_of_injOn (fun y => trace.position y s)
    · intro y hy
      obtain ⟨init, before⟩ := (Finset.mem_filter.mp hy).2
      obtain ⟨b, rfl⟩ := exists_firstTenLabel trace y init
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (middle b).1, (middle b).2, before⟩
    · intro y _ z _ eq
      exact (trace.order s).symm.injective eq
  have table : ∀ q : Fin 30, 10 ≤ q.val → q.val < 20 →
      (slots q).card + 1 = if front then 20 - q.val else q.val - 9 := by
    cases front <;> decide +kernel
  have cap := middleOut_peer_bound trace a s front
  change (middleOut trace x).card ≤ 1 + (firstTenPeers trace x s front).card at cap
  change rankOut (firstTenCenterGraph trace false) a ≤ if front then 20 - p.val else p.val - 9
  rw [rankOut_middle_eq, ← table p (middle a).1 (middle a).2]
  change (middleOut trace x).card ≤ (slots p).card + 1
  omega

theorem tight_rankOut_halving_le_snapshot_slot (trace : AllowableHalfPeriod30)
    (blocks : ThreeBlockHalfPeriod30 trace) (tight : TightCriticalProfile30 trace) (c : Color)
    (a : Fin 10) (front : Bool) :
    let V := (colorLeftView30 trace blocks c).view
    let s := (firstTenCenterEntry30 V 9).time.succ
    rankOut (firstTenCenterGraph V false) a ≤
      if front then 20 - (V.position (firstTenLabel V a) s).val
      else (V.position (firstTenLabel V a) s).val - 9 :=
  rankOut_halving_le_snapshot_slot _ a _ (tight_color_present_at_top_entry trace blocks tight c) front

/-- An outgoing halving with another color, on the side of the snapshot
used in the peer bound. This consumes one unit of the same motion budget. -/
def ForeignMiddleWitness30 (trace : AllowableHalfPeriod30) (a : Fin 10) (s : Fin 436)
    (front : Bool) : Prop :=
  ∃ t : Fin 435, trace.gate t = 14 ∧ firstTenLabel trace a = swapEndpoint trace t false ∧
    ¬ initiallyFirstTen trace (swapEndpoint trace t true) ∧
      (if front then t.val < s.val else s.val ≤ t.val)

private theorem middleOut_peer_bound_of_foreign (trace : AllowableHalfPeriod30)
    (a : Fin 10) (s : Fin 436) (front : Bool) (foreign : ForeignMiddleWitness30 trace a s front) :
    (middleOut trace (firstTenLabel trace a)).card ≤
      (firstTenPeers trace (firstTenLabel trace a) s front).card := by
  classical
  let x := firstTenLabel trace a
  obtain ⟨t, gate, endpoint, notOwn, time⟩ := foreign
  have moves : t ∈ middleMoves trace x true :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, gate, endpoint⟩
  have notOut : t ∉ middleOut trace x := fun h => notOwn (Finset.mem_filter.mp h).2
  have strictCard (p : Fin 435 → Prop) [DecidablePred p] (timed : p t) :
      ((middleOut trace x).filter p).card + 1 ≤ ((middleMoves trace x true).filter p).card := by
    have off : t ∉ (middleOut trace x).filter p := fun h => notOut (Finset.mem_filter.mp h).1
    rw [← Finset.card_insert_of_notMem off]
    apply Finset.card_le_card
    intro u hu
    rcases Finset.mem_insert.mp hu with eq | hu
    · subst u
      exact Finset.mem_filter.mpr ⟨moves, timed⟩
    · obtain ⟨base, hp⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp base).1, hp⟩
  have sum := Finset.card_filter_add_card_filter_not (s := middleOut trace x) (earlierThan s)
  have pick := partner_snapshot_bound trace a s front
  cases front
  · have card := strictCard (fun u => ¬ earlierThan s u) (Nat.not_lt.mpr time)
    have flux := middle_move_suffix_bound trace x s
    change ((middleOut trace x).filter (earlierThan s)).card +
      ((middleMoves trace x false).filter (fun u => ¬ earlierThan s u)).card ≤
        (firstTenPeers trace x s false).card at pick
    change (middleOut trace x).card ≤ (firstTenPeers trace x s false).card
    omega
  · have card := strictCard (earlierThan s) time
    have flux := middle_move_prefix_bound trace x s
    change ((middleOut trace x).filter (fun u => ¬ earlierThan s u)).card +
      ((middleMoves trace x false).filter (earlierThan s)).card ≤
        (firstTenPeers trace x s true).card at pick
    change (middleOut trace x).card ≤ (firstTenPeers trace x s true).card
    omega

/-- A foreign outgoing halving reduces the snapshot bound by one. -/
theorem rankOut_halving_strict_snapshot_slot_of_foreign (trace : AllowableHalfPeriod30)
    (a : Fin 10) (s : Fin 436)
    (middle : ∀ b : Fin 10, 10 ≤ (trace.position (firstTenLabel trace b) s).val ∧
      (trace.position (firstTenLabel trace b) s).val < 20)
    (front : Bool) (foreign : ForeignMiddleWitness30 trace a s front) :
    rankOut (firstTenCenterGraph trace false) a + 1 ≤
      if front then 20 - (trace.position (firstTenLabel trace a) s).val
      else (trace.position (firstTenLabel trace a) s).val - 9 := by
  classical
  let x := firstTenLabel trace a
  let p := trace.position x s
  let slots (q : Fin 30) := (Finset.univ : Finset (Fin 30)).filter
    fun j => 10 ≤ j.val ∧ j.val < 20 ∧ (if front then q < j else j < q)
  have inject : (firstTenPeers trace x s front).card ≤ (slots p).card := by
    apply Finset.card_le_card_of_injOn (fun y => trace.position y s)
    · intro y hy
      obtain ⟨init, before⟩ := (Finset.mem_filter.mp hy).2
      obtain ⟨b, rfl⟩ := exists_firstTenLabel trace y init
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (middle b).1, (middle b).2, before⟩
    · intro y _ z _ eq
      exact (trace.order s).symm.injective eq
  have table : ∀ q : Fin 30, 10 ≤ q.val → q.val < 20 →
      (slots q).card + 1 = if front then 20 - q.val else q.val - 9 := by
    cases front <;> decide +kernel
  have cap := middleOut_peer_bound_of_foreign trace a s front foreign
  change (middleOut trace x).card ≤ (firstTenPeers trace x s front).card at cap
  change rankOut (firstTenCenterGraph trace false) a + 1 ≤ if front then 20 - p.val else p.val - 9
  rw [rankOut_middle_eq, ← table p (middle a).1 (middle a).2]
  change (middleOut trace x).card + 1 ≤ (slots p).card + 1
  omega

theorem tight_rankOut_strict_snapshot_of_foreign (trace : AllowableHalfPeriod30)
    (blocks : ThreeBlockHalfPeriod30 trace) (tight : TightCriticalProfile30 trace) (c : Color)
    (a : Fin 10) (front : Bool)
    (foreign : ForeignMiddleWitness30 (colorLeftView30 trace blocks c).view a
      (firstTenCenterEntry30 (colorLeftView30 trace blocks c).view 9).time.succ front) :
    let V := (colorLeftView30 trace blocks c).view
    rankOut (firstTenCenterGraph V false) a + 1 ≤
      if front then 20 - (V.position (firstTenLabel V a) (firstTenCenterEntry30 V 9).time.succ).val
      else (V.position (firstTenLabel V a) (firstTenCenterEntry30 V 9).time.succ).val - 9 :=
  rankOut_halving_strict_snapshot_slot_of_foreign _ a _
    (tight_color_present_at_top_entry trace blocks tight c) front foreign

end HalvingLines
