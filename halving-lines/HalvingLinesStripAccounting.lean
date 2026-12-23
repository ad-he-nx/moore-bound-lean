module

public import HalvingLinesStripPaths

@[expose] public section


namespace HalvingLines
open AllowableHalfPeriod
open scoped BigOperators
set_option maxRecDepth 5000
set_option maxHeartbeats 700000

def stripOutArcs30 (layout : Fin 4) (arcs : RankArcs) : RankArcs :=
  arcs.filter fun e => stripLowPair30 layout e.1.val e.2.val = true

def stripInArcs30 (layout : Fin 4) (arcs : RankArcs) : RankArcs :=
  arcs.filter fun e => stripLowPair30 layout (6 + e.2.val) (6 + e.1.val) = true

theorem strip_low_pair_partition30 (layout : Fin 4) (a b : Fin 10) (descending : b < a) :
    (stripLowPair30 layout (6 + b.val) (6 + a.val) = true ↔
      a.val < 5 ∧ stripLowPair30 layout a.val b.val ≠ true) ∧
    (stripLowPair30 layout a.val b.val = true → a.val < 5) := by
  revert layout a b
  decide +kernel

theorem strip_low_graph_partition30 (layout : Fin 4) (arcs : RankArcs) (descending : DescendingArcs arcs) :
    (stripOutArcs30 layout arcs).card + (stripInArcs30 layout arcs).card =
      (arcs.filter fun e => e.1.val < 5).card := by
  let low := arcs.filter fun e => e.1.val < 5
  have outEq : low.filter (fun e => stripLowPair30 layout e.1.val e.2.val = true) = stripOutArcs30 layout arcs := by
    ext e
    simp only [low, stripOutArcs30, Finset.mem_filter]
    constructor
    · exact fun h => ⟨h.1.1, h.2⟩
    · intro h
      exact ⟨⟨h.1, (strip_low_pair_partition30 layout e.1 e.2 (descending e h.1)).2 h.2⟩, h.2⟩
  have inEq : low.filter (fun e => ¬ stripLowPair30 layout e.1.val e.2.val = true) = stripInArcs30 layout arcs := by
    ext e
    simp only [low, stripInArcs30, Finset.mem_filter]
    constructor
    · intro h
      exact ⟨h.1.1, (strip_low_pair_partition30 layout e.1 e.2 (descending e h.1.1)).1.mpr ⟨h.1.2, h.2⟩⟩
    · intro h
      have split := (strip_low_pair_partition30 layout e.1 e.2 (descending e h.1)).1.mp h.2
      exact ⟨⟨h.1, split.1⟩, split.2⟩
  have h := Finset.card_filter_add_card_filter_not (s := low) (fun e => stripLowPair30 layout e.1.val e.2.val = true)
  rwa [outEq, inEq] at h

theorem strip_interval_reward_sum30 (reward : Fin 435 → ℕ) (s u : Fin 436) :
    stripIntervalReward30 reward s u =
      ∑ t ∈ (Finset.univ.filter fun t : Fin 435 => s ≤ t.castSucc ∧ t.succ ≤ u), reward t := by
  unfold stripIntervalReward30
  let f : (n : ℕ) → n ∈ Finset.Ico s.val u.val → Fin 435 := fun n h => ⟨n, by
    have := (Finset.mem_Ico.mp h).2
    have := u.isLt
    omega⟩
  apply Finset.sum_bij f
  · intro n hn
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    have h := Finset.mem_Ico.mp hn
    constructor
    · exact h.1
    · change n + 1 ≤ u.val
      omega
  · intro n hn m hm eq
    exact congrArg (fun t : Fin 435 => t.val) eq
  · intro t ht
    have h := (Finset.mem_filter.mp ht).2
    have member : t.val ∈ Finset.Ico s.val u.val := Finset.mem_Ico.mpr ⟨h.1, h.2⟩
    exact ⟨t.val, member, Fin.ext rfl⟩
  · intro n hn
    rw [dite_eq_left (f n hn).isLt]

def stripIntervalEvents30 (layout : Fin 4) (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace)
    (s u : Fin 436) : Finset (Fin 435) :=
  (Finset.univ.filter fun t : Fin 435 => s ≤ t.castSucc ∧ t.succ ≤ u).filter fun t =>
    trace.gate t = 14 ∧ stripLowPair30 layout (stripLabelClass30 trace blocks (swapEndpoint trace t false)).val
      (stripLabelClass30 trace blocks (swapEndpoint trace t true)).val = true

theorem strip_interval_reward_card30 (layout : Fin 4) (trace : AllowableHalfPeriod30)
    (blocks : ThreeBlockHalfPeriod30 trace) (s u : Fin 436) :
    stripIntervalReward30 (stripTraceReward30 layout trace blocks) s u =
      (stripIntervalEvents30 layout trace blocks s u).card := by
  rw [strip_interval_reward_sum30]
  unfold stripIntervalEvents30
  rw [Finset.card_filter]
  rfl

def stripLowRankSlot30 (layout : Fin 4) (a : Fin 10) : Fin 30 :=
  flankSlot30 (stripLayoutRankIndex30 layout ⟨min a.val 5, by have := Nat.min_le_right a.val 5; omega⟩)

theorem strip_out_slot_order30 (layout : Fin 4) (a b : Fin 10) (descending : b < a)
    (pair : stripLowPair30 layout a.val b.val = true) :
    a.val < 5 ∧ b.val < 5 ∧ stripLowRankSlot30 layout a < stripLowRankSlot30 layout b := by
  revert layout a b
  decide +kernel

theorem strip_in_slot_order30 (layout : Fin 4) (a b : Fin 10)
    (pair : stripLowPair30 layout (6 + b.val) (6 + a.val) = true) :
    a.val < 5 ∧ b.val < 5 ∧ stripLowRankSlot30 layout b < stripLowRankSlot30 layout a := by
  revert layout a b
  decide +kernel

theorem tight_strip_low_rank_slot30 (trace : AllowableHalfPeriod30)
    (blocks : ThreeBlockHalfPeriod30 trace) (tight : TightCriticalProfile30 trace)
    (c : Color) (layout : Fin 4)
    (layoutEq : let e := flankRanks30 trace blocks tight c
      ((flankLeft30 e 0).val, (flankLeft30 e 1).val, (flankLeft30 e 2).val) = stripLayoutLeftTriple30 layout)
    (a : Fin 10) (low : a.val < 5) : colorRankSnapshot30 trace blocks c a = stripLowRankSlot30 layout a := by
  have h := tight_strip_layout_rank_position30 trace blocks tight c layout layoutEq ⟨a.val, by omega⟩
  have index : min a.val 5 = a.val := Nat.min_eq_left low.le
  have rankEq : Fin.castLE (by decide : 6 ≤ 10) (⟨a.val, by omega⟩ : Fin 6) = a := Fin.ext rfl
  rw [rankEq] at h
  simpa only [stripLowRankSlot30, index] using h

end HalvingLines
