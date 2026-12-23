module

public import HalvingLinesStripAccounting

@[expose] public section


namespace HalvingLines
open AllowableHalfPeriod
set_option maxRecDepth 5000
set_option maxHeartbeats 700000

theorem swapEndpoint_mirror30 (trace : AllowableHalfPeriod30) (t : Fin 435) :
    swapEndpoint trace.mirror t false = swapEndpoint trace t true ∧
      swapEndpoint trace.mirror t true = swapEndpoint trace t false := by
  constructor
  · change trace.order t.castSucc (trace.gate t).rev.castSucc.rev = _
    rw [Fin.rev_castSucc, Fin.rev_rev]
    rfl
  · change trace.order t.castSucc (trace.gate t).rev.succ.rev = _
    rw [Fin.rev_succ, Fin.rev_rev]
    rfl

theorem AC_strip_out_arc_event30 (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace)
    (tight : TightCriticalProfile30 trace) (layout : Fin 4)
    (layoutEq : let e := flankRanks30 trace blocks tight 0
      ((flankLeft30 e 0).val, (flankLeft30 e 1).val, (flankLeft30 e 2).val) = stripLayoutLeftTriple30 layout)
    (a b : Fin 10) (arc : (a,b) ∈ stripOutArcs30 layout (firstTenCenterGraph trace false)) :
    ∃ t : Fin 435, t ∈ stripIntervalEvents30 layout trace blocks (AC_snapshotA30 trace) (AC_snapshotC30 trace) ∧
      firstTenLabel trace a = swapEndpoint trace t false ∧ firstTenLabel trace b = swapEndpoint trace t true := by
  obtain ⟨member, lowPair⟩ := Finset.mem_filter.mp arc
  obtain ⟨t, gate, left, right⟩ := firstTen_halving_arc_occurs30 trace a b member
  have descending := firstTenCenterGraph_descending trace false (a,b) member
  have slots := strip_out_slot_order30 layout a b descending lowPair
  have atA : trace.position (firstTenLabel trace a) (AC_snapshotA30 trace) <
      trace.position (firstTenLabel trace b) (AC_snapshotA30 trace) := by
    have ha := tight_strip_low_rank_slot30 trace blocks tight 0 layout layoutEq a slots.1
    have hb := tight_strip_low_rank_slot30 trace blocks tight 0 layout layoutEq b slots.2.1
    change trace.position (firstTenLabel trace a) (AC_snapshotA30 trace) = _ at ha
    change trace.position (firstTenLabel trace b) (AC_snapshotA30 trace) = _ at hb
    rw [ha, hb]
    exact slots.2.2
  have start : AC_snapshotA30 trace ≤ t.castSucc := by
    by_contra! past
    have flipped := (precedes_at_interval_of_swap trace 0 (AC_snapshotA30 trace) t (Nat.zero_le _) past).2
    change ¬ trace.position (swapEndpoint trace t false) (AC_snapshotA30 trace) <
      trace.position (swapEndpoint trace t true) (AC_snapshotA30 trace) at flipped
    rw [← left, ← right] at flipped
    exact flipped atA
  have finish : t.succ ≤ AC_snapshotC30 trace := by
    by_contra! late
    have below := tight_middle_boundary_stays30 trace blocks tight 0 a 20 (Or.inr rfl)
      (AC_snapshotC30 trace) t.castSucc (Nat.le_of_lt_succ late)
      (AC_A_released_at_last_snapshot30 trace blocks tight a)
    change 20 ≤ (trace.position (firstTenLabel trace a) t.castSucc).val at below
    rw [left] at below
    have pos : trace.position (swapEndpoint trace t false) t.castSucc = (trace.gate t).castSucc := sidePosition_near trace false t
    rw [pos, gate] at below
    exact (by decide : ¬ 20 ≤ (14 : Fin 29).castSucc.val) below
  refine ⟨t, ?_, left, right⟩
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, start, finish⟩, gate, ?_⟩
  rw [← left, ← right, strip_A_label_class30, strip_A_label_class30,
    Nat.min_eq_left slots.1.le, Nat.min_eq_left slots.2.1.le]
  exact lowPair

theorem AC_strip_in_arc_event30 (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace)
    (tight : TightCriticalProfile30 trace) (layout : Fin 4)
    (layoutEq : let e := flankRanks30 trace blocks tight 2
      ((flankLeft30 e 0).val, (flankLeft30 e 1).val, (flankLeft30 e 2).val) = stripLayoutLeftTriple30 layout)
    (a b : Fin 10) (arc : (a,b) ∈ stripInArcs30 layout (firstTenCenterGraph trace.mirror false)) :
    ∃ t : Fin 435, t ∈ stripIntervalEvents30 layout trace blocks (AC_snapshotA30 trace) (AC_snapshotC30 trace) ∧
      firstTenLabel trace.mirror b = swapEndpoint trace t false ∧
      firstTenLabel trace.mirror a = swapEndpoint trace t true := by
  obtain ⟨member, lowPair⟩ := Finset.mem_filter.mp arc
  obtain ⟨t, mirrorGate, mirrorLeft, mirrorRight⟩ := firstTen_halving_arc_occurs30 trace.mirror a b member
  have endpoints := swapEndpoint_mirror30 trace t
  have left := mirrorRight.trans endpoints.2
  have right := mirrorLeft.trans endpoints.1
  have gate : trace.gate t = 14 := by
    have h := congrArg (fun g : Fin 29 => g.val) mirrorGate
    change (trace.gate t).rev.val = (14 : Fin 29).val at h
    rw [Fin.val_rev] at h
    apply Fin.ext
    change (trace.gate t).val = 14
    have := (trace.gate t).isLt
    norm_num at h
    omega
  have slots := strip_in_slot_order30 layout a b lowPair
  have atC : trace.position (firstTenLabel trace.mirror a) (AC_snapshotC30 trace) <
      trace.position (firstTenLabel trace.mirror b) (AC_snapshotC30 trace) := by
    have ha := tight_strip_low_rank_slot30 trace blocks tight 2 layout layoutEq a slots.1
    have hb := tight_strip_low_rank_slot30 trace blocks tight 2 layout layoutEq b slots.2.1
    change trace.mirror.position (firstTenLabel trace.mirror a) (AC_snapshotC30 trace) = _ at ha
    change trace.mirror.position (firstTenLabel trace.mirror b) (AC_snapshotC30 trace) = _ at hb
    have h : trace.mirror.position (firstTenLabel trace.mirror b) (AC_snapshotC30 trace) <
        trace.mirror.position (firstTenLabel trace.mirror a) (AC_snapshotC30 trace) := by
      rw [ha, hb]
      exact slots.2.2
    simpa only [mirror_position, Fin.rev_lt_rev] using h
  have finish : t.succ ≤ AC_snapshotC30 trace := by
    by_contra! late
    have before := (precedes_at_interval_of_swap trace (AC_snapshotC30 trace) (Fin.last 435) t
      (Nat.le_of_lt_succ late) t.isLt).1
    change trace.position (swapEndpoint trace t false) (AC_snapshotC30 trace) <
      trace.position (swapEndpoint trace t true) (AC_snapshotC30 trace) at before
    rw [← left, ← right] at before
    exact (not_lt_of_gt atC) before
  have start : AC_snapshotA30 trace ≤ t.castSucc := by
    by_contra! past
    have old : 10 ≤ (trace.mirror.position (firstTenLabel trace.mirror b) t.castSucc).val := by
      rw [left, mirror_position]
      have pos : trace.position (swapEndpoint trace t false) t.castSucc = (trace.gate t).castSucc := sidePosition_near trace false t
      rw [pos, gate]
      decide
    have inside := tight_middle_boundary_stays30 trace blocks tight 2 b 10 (Or.inl rfl)
      t.castSucc (AC_snapshotA30 trace) (Nat.le_of_lt past) old
    change 10 ≤ (trace.mirror.position (firstTenLabel trace.mirror b) (AC_snapshotA30 trace)).val at inside
    have background := (original_at_A_entry_background trace blocks tight).2 _ (firstTen_C_color30 trace blocks b)
    change 20 ≤ (trace.position (firstTenLabel trace.mirror b) (AC_snapshotA30 trace)).val at background
    rw [mirror_position, Fin.val_rev] at inside
    omega
  refine ⟨t, ?_, left, right⟩
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, start, finish⟩, gate, ?_⟩
  rw [← left, ← right, strip_C_label_class30, strip_C_label_class30,
    Nat.min_eq_left slots.2.1.le, Nat.min_eq_left slots.1.le]
  exact lowPair

def stripArcLabels30 (trace : AllowableHalfPeriod30) :
    (Fin 10 × Fin 10) ⊕ (Fin 10 × Fin 10) → Fin 30 × Fin 30
  | .inl e => (firstTenLabel trace e.1, firstTenLabel trace e.2)
  | .inr e => (firstTenLabel trace.mirror e.2, firstTenLabel trace.mirror e.1)

theorem strip_arc_labels_injective30 (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace) :
    Function.Injective (stripArcLabels30 trace) := by
  intro e f eq
  cases e with
  | inl e =>
    cases f with
    | inl f =>
      have left := congrArg Prod.fst eq
      have right := congrArg Prod.snd eq
      exact congrArg Sum.inl (Prod.ext (firstTenLabel_injective trace left) (firstTenLabel_injective trace right))
    | inr f =>
      have left := congrArg Prod.fst eq
      change firstTenLabel trace e.1 = firstTenLabel trace.mirror f.2 at left
      have color := firstTen_A_color30 trace blocks e.1
      rw [left, firstTen_C_color30] at color
      contradiction
  | inr e =>
    cases f with
    | inl f =>
      have left := congrArg Prod.fst eq
      change firstTenLabel trace.mirror e.2 = firstTenLabel trace f.1 at left
      have color := firstTen_C_color30 trace blocks e.2
      rw [left, firstTen_A_color30] at color
      contradiction
    | inr f =>
      have left := congrArg Prod.fst eq
      have right := congrArg Prod.snd eq
      exact congrArg Sum.inr (Prod.ext (firstTenLabel_injective trace.mirror right) (firstTenLabel_injective trace.mirror left))

theorem AC_strip_graph_count_le_reward30 (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace)
    (tight : TightCriticalProfile30 trace) (layout : Fin 4)
    (sourceLayout : let e := flankRanks30 trace blocks tight 0
      ((flankLeft30 e 0).val, (flankLeft30 e 1).val, (flankLeft30 e 2).val) = stripLayoutLeftTriple30 layout)
    (targetLayout : let e := flankRanks30 trace blocks tight 2
      ((flankLeft30 e 0).val, (flankLeft30 e 1).val, (flankLeft30 e 2).val) = stripLayoutLeftTriple30 layout) :
    (stripOutArcs30 layout (firstTenCenterGraph trace false)).card +
      (stripInArcs30 layout (firstTenCenterGraph trace.mirror false)).card ≤
      stripIntervalReward30 (stripTraceReward30 layout trace blocks) (AC_snapshotA30 trace) (AC_snapshotC30 trace) := by
  classical
  let out := stripOutArcs30 layout (firstTenCenterGraph trace false)
  let incoming := stripInArcs30 layout (firstTenCenterGraph trace.mirror false)
  let events := stripIntervalEvents30 layout trace blocks (AC_snapshotA30 trace) (AC_snapshotC30 trace)
  have witness : ∀ e ∈ out.disjSum incoming, ∃ t : Fin 435, t ∈ events ∧
      stripArcLabels30 trace e = (swapEndpoint trace t false, swapEndpoint trace t true) := by
    intro e member
    cases e with
    | inl e =>
      have h : e ∈ out := by simpa using member
      obtain ⟨t, ht, left, right⟩ := AC_strip_out_arc_event30 trace blocks tight layout sourceLayout e.1 e.2 h
      exact ⟨t, ht, Prod.ext left right⟩
    | inr e =>
      have h : e ∈ incoming := by simpa using member
      obtain ⟨t, ht, left, right⟩ := AC_strip_in_arc_event30 trace blocks tight layout targetLayout e.1 e.2 h
      exact ⟨t, ht, Prod.ext left right⟩
  let f : {e // e ∈ out.disjSum incoming} → {t // t ∈ events} := fun e =>
    ⟨Classical.choose (witness e.val e.property), (Classical.choose_spec (witness e.val e.property)).1⟩
  have injective : Function.Injective f := by
    intro e d eq
    have times : (f e).val = (f d).val := congrArg Subtype.val eq
    have labelsE := (Classical.choose_spec (witness e.val e.property)).2
    have labelsD := (Classical.choose_spec (witness d.val d.property)).2
    apply Subtype.ext
    apply strip_arc_labels_injective30 trace blocks
    change stripArcLabels30 trace e.val = (swapEndpoint trace (f e).val false, swapEndpoint trace (f e).val true) at labelsE
    change stripArcLabels30 trace d.val = (swapEndpoint trace (f d).val false, swapEndpoint trace (f d).val true) at labelsD
    rw [labelsE, times, ← labelsD]
  have bound := Finset.card_le_card_of_injective injective
  rw [Finset.card_disjSum] at bound
  rw [strip_interval_reward_card30]
  exact bound

end HalvingLines
