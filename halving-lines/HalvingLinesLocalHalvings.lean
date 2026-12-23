module

public import HalvingLinesFlankMotion

@[expose] public section


namespace HalvingLines
open AllowableHalfPeriod
open scoped BigOperators
set_option maxRecDepth 5000
set_option maxHeartbeats 700000

theorem firstTen_pair_swap_direction30 (V : AllowableHalfPeriod30) (a b : Fin 10)
    (ba : b < a) (t : Fin 435)
    (pair : V.swappedPair t = {firstTenLabel V a, firstTenLabel V b}) :
    firstTenLabel V a = swapEndpoint V t false ∧ firstTenLabel V b = swapEndpoint V t true := by
  have distinct : firstTenLabel V a ≠ firstTenLabel V b :=
    fun eq => (ne_of_gt ba) (firstTenLabel_injective V eq)
  have order : V.position (firstTenLabel V a) t.castSucc < V.position (firstTenLabel V b) t.castSucc := by
    apply (relative_order_before_swap V t _ _ pair).mpr
    change (V.position (firstTenLabel V a) 0).val < (V.position (firstTenLabel V b) 0).val
    rw [firstTenLabel_position, firstTenLabel_position]
    change b.val < a.val at ba
    have := a.isLt
    omega
  rcases (unordered_pair_eq distinct).mp pair.symm with good | bad
  · exact good
  · rw [bad.1, bad.2] at order
    have impossible : (V.gate t).succ < (V.gate t).castSucc := by
      simpa [position, swapEndpoint] using order
    have : (V.gate t).val + 1 < (V.gate t).val := impossible
    omega

theorem firstTen_halving_arc_occurs30 (V : AllowableHalfPeriod30) (a b : Fin 10)
    (arc : (a, b) ∈ firstTenCenterGraph V false) :
    ∃ t : Fin 435, V.gate t = 14 ∧
      firstTenLabel V a = swapEndpoint V t false ∧ firstTenLabel V b = swapEndpoint V t true := by
  obtain ⟨t, band, pair⟩ := firstTenBandGraph_arc_occurs V 14 1 a b arc
  have ba := firstTenCenterGraph_descending V false (a, b) arc
  have direction := firstTen_pair_swap_direction30 V a b ba t pair
  refine ⟨t, ?_, direction⟩
  apply Fin.ext
  change 14 ≤ (V.gate t).val ∧ (V.gate t).val < 14 + 1 at band
  change (V.gate t).val = 14
  omega

/-- A monotone incoming flank rank can make at most one halving with
partners which are already behind it at the snapshot. -/
theorem rank_halving_prefix_partner_unique30 (V : AllowableHalfPeriod30) (a : Fin 10)
    (s : Fin 436)
    (record : ∀ b : Fin 10, a < b → V.position (firstTenLabel V b) s < V.position (firstTenLabel V a) s)
    (b d : Fin 10)
    (bPast : V.position (firstTenLabel V b) s < V.position (firstTenLabel V a) s)
    (dPast : V.position (firstTenLabel V d) s < V.position (firstTenLabel V a) s)
    (ab : (a, b) ∈ firstTenCenterGraph V false) (ad : (a, d) ∈ firstTenCenterGraph V false) : b = d := by
  obtain ⟨t, gateT, leftT, rightT⟩ := firstTen_halving_arc_occurs30 V a b ab
  obtain ⟨u, gateU, leftU, rightU⟩ := firstTen_halving_arc_occurs30 V a d ad
  have before (v : Fin 435) (e : Fin 10) (arc : (a, e) ∈ firstTenCenterGraph V false)
      (left : firstTenLabel V a = swapEndpoint V v false)
      (right : firstTenLabel V e = swapEndpoint V v true)
      (past : V.position (firstTenLabel V e) s < V.position (firstTenLabel V a) s) : v.val < s.val := by
    by_contra! late
    have atS := (precedes_at_interval_of_swap V s (Fin.last 435) v late v.isLt).1
    change V.position (swapEndpoint V v false) s < V.position (swapEndpoint V v true) s at atS
    rw [← left, ← right] at atS
    exact (not_lt_of_gt past) atS
  have ts := before t b ab leftT rightT bPast
  have us := before u d ad leftU rightU dPast
  have same : t = u := by
    have impossible (v w : Fin 435) (vw : v < w) (ws : w.val < s.val)
        (gv : V.gate v = 14) (gw : V.gate w = 14)
        (lv : firstTenLabel V a = swapEndpoint V v false)
        (lw : firstTenLabel V a = swapEndpoint V w false) : False := by
      have preV : V.position (firstTenLabel V a) v.castSucc = (V.gate v).castSucc := by
        rw [lv]; exact sidePosition_near V false v
      have postV : V.position (firstTenLabel V a) v.succ = (V.gate v).succ := by
        rw [position_step, preV, Equiv.swap_apply_left]
      have preW : V.position (firstTenLabel V a) w.castSucc = (V.gate w).castSucc := by
        rw [lw]; exact sidePosition_near V false w
      have mono := rank_monotone_before_record30 V a s record v.succ w.castSucc
        (Nat.succ_le_of_lt vw) ws.le
      rw [postV, preW, gv, gw] at mono
      exact (by decide : ¬ (14 : Fin 29).succ ≤ (14 : Fin 29).castSucc) mono
    rcases lt_trichotomy t u with lt | eq | gt
    · exact (impossible t u lt us gateT gateU leftT leftU).elim
    · exact eq
    · exact (impossible u t gt ts gateU gateT leftU leftT).elim
  apply firstTenLabel_injective V
  exact rightT.trans (same ▸ rightU.symm)

theorem rankOut_eq_head_filter30 (arcs : RankArcs) (a : Fin 10) :
    rankOut arcs a = (Finset.univ.filter fun b : Fin 10 => (a, b) ∈ arcs).card := by
  classical
  apply Finset.card_bij (fun e _ => e.2)
  · rintro ⟨x, y⟩ he
    obtain ⟨mem, eq⟩ := Finset.mem_filter.mp he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, eq ▸ mem⟩
  · rintro ⟨x, y⟩ he ⟨u, v⟩ hf eq
    have xeq := (Finset.mem_filter.mp he).2
    have ueq := (Finset.mem_filter.mp hf).2
    exact Prod.ext (xeq.trans ueq.symm) eq
  · intro b hb
    refine ⟨(a, b), Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hb).2, rfl⟩, rfl⟩

private theorem rank4_head_filter30 (arcs : RankArcs) (desc : DescendingArcs arcs) :
    Finset.univ.filter (fun b : Fin 10 => (4, b) ∈ arcs) =
      ({0, 1, 2, 3} : Finset (Fin 10)).filter (fun b => (4, b) ∈ arcs) := by
  ext b
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hb
    have below := desc (4, b) hb
    have table : ∀ b : Fin 10, b < 4 → b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by decide +kernel
    exact ⟨table b below, hb⟩
  · exact fun h => h.2

/-- Three outgoing arcs, with the two left-flank alternatives mutually
exclusive, force both right-flank partners. -/
theorem rank4_three_forces_heads02 (arcs : RankArcs) (desc : DescendingArcs arcs)
    (three : rankOut arcs 4 = 3) (exclusive : ¬ ((4, 1) ∈ arcs ∧ (4, 3) ∈ arcs)) :
    (4, 0) ∈ arcs ∧ (4, 2) ∈ arcs := by
  classical
  rw [rankOut_eq_head_filter30, rank4_head_filter30 arcs desc] at three
  by_cases h0 : (4, 0) ∈ arcs <;> by_cases h1 : (4, 1) ∈ arcs <;>
    by_cases h2 : (4, 2) ∈ arcs <;> by_cases h3 : (4, 3) ∈ arcs <;>
    simp_all [Finset.filter_insert, Finset.filter_singleton]

/-- A fifth rank with three outgoing arcs must meet one of ranks two
and three, the finite degree consequence used in the second local case. -/
theorem rank4_three_meets_heads12 (arcs : RankArcs) (desc : DescendingArcs arcs)
    (three : rankOut arcs 4 = 3) : (4, 1) ∈ arcs ∨ (4, 2) ∈ arcs := by
  classical
  rw [rankOut_eq_head_filter30, rank4_head_filter30 arcs desc] at three
  by_cases h0 : (4, 0) ∈ arcs <;> by_cases h1 : (4, 1) ∈ arcs <;>
    by_cases h2 : (4, 2) ∈ arcs <;> by_cases h3 : (4, 3) ∈ arcs <;>
    simp_all [Finset.filter_insert, Finset.filter_singleton]

theorem rank4_three_forces02_of_snapshot30 (V : AllowableHalfPeriod30) (s : Fin 436)
    (record : ∀ b : Fin 10, 4 < b → V.position (firstTenLabel V b) s < V.position (firstTenLabel V 4) s)
    (past1 : V.position (firstTenLabel V 1) s < V.position (firstTenLabel V 4) s)
    (past3 : V.position (firstTenLabel V 3) s < V.position (firstTenLabel V 4) s)
    (three : rankOut (firstTenCenterGraph V false) 4 = 3) :
    (4, 0) ∈ firstTenCenterGraph V false ∧ (4, 2) ∈ firstTenCenterGraph V false := by
  apply rank4_three_forces_heads02 _ (firstTenCenterGraph_descending V false) three
  rintro ⟨h1, h3⟩
  have eq := rank_halving_prefix_partner_unique30 V 4 s record 1 3 past1 past3 h1 h3
  exact (by decide : (1 : Fin 10) ≠ 3) eq

/-- Recover a rank's actual position from its index in the flank permutation. -/
theorem flank_rank_snapshot_position30 (trace : AllowableHalfPeriod30)
    (blocks : ThreeBlockHalfPeriod30 trace) (tight : TightCriticalProfile30 trace)
    (c : Color) (k : Fin 6) (a : Fin 10)
    (rank : (flankRanks30 trace blocks tight c k).val = a.val) :
    colorRankSnapshot30 trace blocks c a = flankSlot30 k := by
  have eq : (Fin.castLE (by decide) (flankRanks30 trace blocks tight c k) : Fin 10) = a := Fin.ext rank
  have h := flankRanks30_spec trace blocks tight c k
  rwa [eq] at h

/-- In the first terminal layout, three fifth-rank halvings force the
two specified actual same-color halving arcs. -/
theorem tight_case_four_fifth_three_forces02 (trace : AllowableHalfPeriod30)
    (blocks : ThreeBlockHalfPeriod30 trace) (tight : TightCriticalProfile30 trace) (c : Color)
    (layout : let e := flankRanks30 trace blocks tight c
      ((flankLeft30 e 0).val, (flankLeft30 e 1).val, (flankLeft30 e 2).val) = (1, 3, 5))
    (three : rankOut (firstTenCenterGraph (colorLeftView30 trace blocks c).view false) 4 = 3) :
    (4, 0) ∈ firstTenCenterGraph (colorLeftView30 trace blocks c).view false ∧
      (4, 2) ∈ firstTenCenterGraph (colorLeftView30 trace blocks c).view false := by
  let e := flankRanks30 trace blocks tight c
  let V := (colorLeftView30 trace blocks c).view
  let s := (firstTenCenterEntry30 V 9).time.succ
  change ((flankLeft30 e 0).val, (flankLeft30 e 1).val, (flankLeft30 e 2).val) = (1, 3, 5) at layout
  have left0 : (flankLeft30 e 0).val = 1 := (Prod.mk.inj layout).1
  have left1 : (flankLeft30 e 1).val = 3 := (Prod.mk.inj (Prod.mk.inj layout).2).1
  have d0 := flankRanks30_complementary trace blocks tight c 0
  change (flankLeft30 e 0).val + (flankRight30 e 0).val = 5 at d0
  have right0 : (flankRight30 e 0).val = 4 := by omega
  have eq4 : (Fin.castLE (by decide) (flankRight30 e 0) : Fin 10) = 4 := Fin.ext right0
  have record (b : Fin 10) (higher : (4 : Fin 10) < b) :
      V.position (firstTenLabel V b) s < V.position (firstTenLabel V 4) s := by
    have h := tight_right_flank_record30 trace blocks tight c 0 b (by rwa [eq4])
    rwa [eq4] at h
  have p1 := flank_rank_snapshot_position30 trace blocks tight c 0 1 left0
  have p3 := flank_rank_snapshot_position30 trace blocks tight c 1 3 left1
  have p4 := flank_rank_snapshot_position30 trace blocks tight c 3 4 right0
  apply rank4_three_forces02_of_snapshot30 V s record _ _ three
  · change colorRankSnapshot30 trace blocks c 1 < colorRankSnapshot30 trace blocks c 4
    rw [p1, p4]
    decide
  · change colorRankSnapshot30 trace blocks c 3 < colorRankSnapshot30 trace blocks c 4
    rw [p3, p4]
    decide

end HalvingLines
