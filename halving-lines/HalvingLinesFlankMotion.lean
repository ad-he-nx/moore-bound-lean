module

public import HalvingLinesHandoffWindows

@[expose] public section


namespace HalvingLines
open AllowableHalfPeriod
set_option maxRecDepth 5000
set_option maxHeartbeats 700000

/-- Local nondecreasing steps imply nondecreasing positions on an interval. -/
theorem position_nondecreasing_interval30 (V : AllowableHalfPeriod30) (x : Fin 30)
    (s u : Fin 436) (su : s ≤ u)
    (steps : ∀ t : Fin 435, s ≤ t.castSucc → t.succ ≤ u →
      V.position x t.castSucc ≤ V.position x t.succ) : V.position x s ≤ V.position x u := by
  induction u using Fin.induction with
  | zero =>
    have eq : s = 0 := le_antisymm su (Fin.zero_le _)
    subst s
    exact le_rfl
  | succ t ih =>
    by_cases before : s ≤ t.castSucc
    · exact (ih before (fun v lo hi => steps v lo (hi.trans (Nat.le_succ _)))).trans
        (steps t before le_rfl)
    · have eq : s = t.succ := Fin.ext (by
        change s.val ≤ t.val + 1 at su
        change ¬ s.val ≤ t.val at before
        change s.val = t.val + 1
        omega)
      rw [eq]

/-- If all higher ranks have passed a rank at a snapshot, it never
moves left after that snapshot. -/
theorem rank_monotone_after_record30 (V : AllowableHalfPeriod30) (a : Fin 10) (s : Fin 436)
    (record : ∀ b : Fin 10, a < b →
      V.position (firstTenLabel V a) s < V.position (firstTenLabel V b) s)
    (u v : Fin 436) (start : s ≤ u) (ordered : u ≤ v) :
    V.position (firstTenLabel V a) u ≤ V.position (firstTenLabel V a) v := by
  apply position_nondecreasing_interval30 V _ u v ordered
  intro t ut tv
  by_contra! left
  obtain ⟨b, ab, pair⟩ := firstTen_left_motion V a t left
  have init : V.position (firstTenLabel V b) 0 < V.position (firstTenLabel V a) 0 := by
    change (V.position (firstTenLabel V b) 0).val < (V.position (firstTenLabel V a) 0).val
    rw [firstTenLabel_position, firstTenLabel_position]
    change a.val < b.val at ab
    have := b.isLt
    omega
  have before := (precedes_before_pair30 V _ _ t pair s (start.trans ut)).mpr init
  exact (not_lt_of_gt (record b ab)) before

/-- If every higher rank is still before a rank at a snapshot, it has
never moved left before that snapshot. -/
theorem rank_monotone_before_record30 (V : AllowableHalfPeriod30) (a : Fin 10) (s : Fin 436)
    (record : ∀ b : Fin 10, a < b →
      V.position (firstTenLabel V b) s < V.position (firstTenLabel V a) s)
    (u v : Fin 436) (ordered : u ≤ v) (finish : v ≤ s) :
    V.position (firstTenLabel V a) u ≤ V.position (firstTenLabel V a) v := by
  apply position_nondecreasing_interval30 V _ u v ordered
  intro t ut tv
  by_contra! left
  obtain ⟨b, ab, pair⟩ := firstTen_left_motion V a t left
  have final : V.position (firstTenLabel V a) (Fin.last 435) <
      V.position (firstTenLabel V b) (Fin.last 435) := by
    change (V.position (firstTenLabel V a) (Fin.last 435)).val <
      (V.position (firstTenLabel V b) (Fin.last 435)).val
    rw [firstTenLabel_final_position, firstTenLabel_final_position]
    exact Nat.add_lt_add_left ab 20
  have after := (precedes_after_pair30 V _ _ t (pair.trans (Finset.pair_comm _ _)) s
    (by have h := tv.trans finish; change t.val + 1 ≤ s.val at h; omega)).mpr final
  exact (not_lt_of_gt (record b ab)) after

theorem tight_flank_left_strictMono30 (trace : AllowableHalfPeriod30)
    (blocks : ThreeBlockHalfPeriod30 trace) (tight : TightCriticalProfile30 trace) (c : Color) :
    StrictMono (flankLeft30 (flankRanks30 trace blocks tight c)) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro p
  have order := flankRanks30_sorted trace blocks tight c
  fin_cases p
  · exact order.1
  · exact order.2

/-- Each left flank rank has all higher ranks to its right at the snapshot. -/
theorem tight_left_flank_record30 (trace : AllowableHalfPeriod30)
    (blocks : ThreeBlockHalfPeriod30 trace) (tight : TightCriticalProfile30 trace) (c : Color)
    (p : Fin 3) (b : Fin 10)
    (higher : (Fin.castLE (by decide) (flankLeft30 (flankRanks30 trace blocks tight c) p) : Fin 10) < b) :
    colorRankSnapshot30 trace blocks c (Fin.castLE (by decide)
      (flankLeft30 (flankRanks30 trace blocks tight c) p)) < colorRankSnapshot30 trace blocks c b := by
  let e := flankRanks30 trace blocks tight c
  have ownPos := flankRanks30_spec trace blocks tight c (Fin.castLE (by decide) p)
  change colorRankSnapshot30 trace blocks c (Fin.castLE (by decide) (flankLeft30 e p)) = _ at ownPos
  rw [ownPos]
  by_cases high : 6 ≤ b.val
  · have loc := tight_top_four_present_at_top_entry trace blocks tight c b high
    change 13 ≤ (colorRankSnapshot30 trace blocks c b).val ∧ _ at loc
    change (flankSlot30 (Fin.castLE (by decide) p)).val < (colorRankSnapshot30 trace blocks c b).val
    dsimp only [flankSlot30, Fin.val_castLE]
    rw [ite_eq_left p.isLt]
    have := p.isLt
    omega
  · let b6 : Fin 6 := ⟨b.val, Nat.lt_of_not_ge high⟩
    obtain ⟨k, rank⟩ := e.surjective b6
    have pos := flankRanks30_spec trace blocks tight c k
    have castEq : (Fin.castLE (by decide) (e k) : Fin 10) = b := Fin.ext (congrArg (fun k : Fin 6 => k.val) rank)
    change colorRankSnapshot30 trace blocks c (Fin.castLE (by decide) (e k)) = _ at pos
    rw [castEq] at pos
    rw [pos]
    by_cases left : k.val < 3
    · let q : Fin 3 := ⟨k.val, left⟩
      have qRank : flankLeft30 e q = b6 := rank
      have more : flankLeft30 e p < flankLeft30 e q := by
        rw [qRank]
        exact higher
      have pq : p < q := by
        by_contra! qp
        exact (not_lt_of_ge ((tight_flank_left_strictMono30 trace blocks tight c).monotone qp)) more
      change (flankSlot30 (Fin.castLE (by decide) p)).val < (flankSlot30 k).val
      dsimp only [flankSlot30, Fin.val_castLE]
      rw [ite_eq_left p.isLt, ite_eq_left left]
      exact Nat.add_lt_add_left pq 10
    · change (flankSlot30 (Fin.castLE (by decide) p)).val < (flankSlot30 k).val
      dsimp only [flankSlot30, Fin.val_castLE]
      rw [ite_eq_left p.isLt, ite_eq_right left]
      have := p.isLt
      omega

/-- Each right flank rank still has all higher ranks to its left at the snapshot. -/
theorem tight_right_flank_record30 (trace : AllowableHalfPeriod30)
    (blocks : ThreeBlockHalfPeriod30 trace) (tight : TightCriticalProfile30 trace) (c : Color)
    (p : Fin 3) (b : Fin 10)
    (higher : (Fin.castLE (by decide) (flankRight30 (flankRanks30 trace blocks tight c) p) : Fin 10) < b) :
    colorRankSnapshot30 trace blocks c b < colorRankSnapshot30 trace blocks c
      (Fin.castLE (by decide) (flankRight30 (flankRanks30 trace blocks tight c) p)) := by
  let e := flankRanks30 trace blocks tight c
  let kp : Fin 6 := ⟨3 + p.val, by have := p.isLt; omega⟩
  have ownPos := flankRanks30_spec trace blocks tight c kp
  change colorRankSnapshot30 trace blocks c (Fin.castLE (by decide) (flankRight30 e p)) = _ at ownPos
  rw [ownPos]
  by_cases high : 6 ≤ b.val
  · have loc := tight_top_four_present_at_top_entry trace blocks tight c b high
    change _ ∧ (colorRankSnapshot30 trace blocks c b).val < 17 at loc
    change (colorRankSnapshot30 trace blocks c b).val < (flankSlot30 kp).val
    dsimp only [flankSlot30, kp]
    rw [ite_eq_right (by omega)]
    omega
  · let b6 : Fin 6 := ⟨b.val, Nat.lt_of_not_ge high⟩
    obtain ⟨k, rank⟩ := e.surjective b6
    have pos := flankRanks30_spec trace blocks tight c k
    have castEq : (Fin.castLE (by decide) (e k) : Fin 10) = b := Fin.ext (congrArg (fun k : Fin 6 => k.val) rank)
    change colorRankSnapshot30 trace blocks c (Fin.castLE (by decide) (e k)) = _ at pos
    rw [castEq] at pos
    rw [pos]
    by_cases left : k.val < 3
    · change (flankSlot30 k).val < (flankSlot30 kp).val
      dsimp only [flankSlot30, kp]
      rw [ite_eq_left left, ite_eq_right (by omega)]
      omega
    · let q : Fin 3 := ⟨k.val - 3, by have := k.isLt; omega⟩
      have qSlot : (⟨3 + q.val, by have := q.isLt; omega⟩ : Fin 6) = k := Fin.ext (by
        change 3 + (k.val - 3) = k.val; omega)
      have qRank : flankRight30 e q = b6 := by change e _ = _; rw [qSlot, rank]
      have more : flankRight30 e p < flankRight30 e q := by rw [qRank]; exact higher
      have dp := flankRanks30_complementary trace blocks tight c p
      have dq := flankRanks30_complementary trace blocks tight c q
      change (flankLeft30 e p).val + (flankRight30 e p).val = 5 at dp
      change (flankLeft30 e q).val + (flankRight30 e q).val = 5 at dq
      have revOrder : flankLeft30 e q < flankLeft30 e p := by
        change (flankRight30 e p).val < (flankRight30 e q).val at more
        change (flankLeft30 e q).val < (flankLeft30 e p).val
        omega
      have qp : q < p := by
        by_contra! pq
        exact (not_lt_of_ge ((tight_flank_left_strictMono30 trace blocks tight c).monotone pq)) revOrder
      change (flankSlot30 k).val < (flankSlot30 kp).val
      dsimp only [flankSlot30, kp]
      rw [ite_eq_right left, ite_eq_right (by omega)]
      change k.val - 3 < p.val at qp
      omega

/-- Outgoing left-flank labels move monotonically right after their snapshot. -/
theorem tight_left_flank_monotone_after30 (trace : AllowableHalfPeriod30)
    (blocks : ThreeBlockHalfPeriod30 trace) (tight : TightCriticalProfile30 trace) (c : Color) (p : Fin 3) :
    let V := (colorLeftView30 trace blocks c).view
    let a : Fin 10 := Fin.castLE (by decide) (flankLeft30 (flankRanks30 trace blocks tight c) p)
    ∀ u v : Fin 436, (firstTenCenterEntry30 V 9).time.succ ≤ u → u ≤ v →
      V.position (firstTenLabel V a) u ≤ V.position (firstTenLabel V a) v :=
  rank_monotone_after_record30 _ _ _ (tight_left_flank_record30 trace blocks tight c p)

/-- Incoming right-flank labels move monotonically right up to their snapshot. -/
theorem tight_right_flank_monotone_before30 (trace : AllowableHalfPeriod30)
    (blocks : ThreeBlockHalfPeriod30 trace) (tight : TightCriticalProfile30 trace) (c : Color) (p : Fin 3) :
    let V := (colorLeftView30 trace blocks c).view
    let a : Fin 10 := Fin.castLE (by decide) (flankRight30 (flankRanks30 trace blocks tight c) p)
    ∀ u v : Fin 436, u ≤ v → v ≤ (firstTenCenterEntry30 V 9).time.succ →
      V.position (firstTenLabel V a) u ≤ V.position (firstTenLabel V a) v :=
  rank_monotone_before_record30 _ _ _ (tight_right_flank_record30 trace blocks tight c p)

end HalvingLines
