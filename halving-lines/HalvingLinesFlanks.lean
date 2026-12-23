module

public import HalvingLinesHalvingCaps
public import HalvingLinesReleaseOrder

@[expose] public section

set_option backward.privateInPublic true


namespace HalvingLines

open AllowableHalfPeriod

set_option maxRecDepth 5000

theorem low_pair_center (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace)
    (tight : TightCriticalProfile30 trace) (c : Color) (a b : Fin 10) (ba : b < a) (low : a.val ≤ 6)
    (t : Fin 435)
    (pair : (colorLeftView30 trace blocks c).view.swappedPair t =
      {firstTenLabel (colorLeftView30 trace blocks c).view a,
       firstTenLabel (colorLeftView30 trace blocks c).view b}) :
    13 ≤ gateSmallerSide ((colorLeftView30 trace blocks c).view.gate t) := by
  let D := colorLeftView30 trace blocks c
  obtain ⟨u, depth, existsPair⟩ := tight_lower_rank_pair_in_band trace blocks tight 2 c a b ba (by
    change a.val < 7
    omega)
  have same : D.step t = u := trace.noRepeat ((D.pairs t).symm.trans (pair.trans existsPair.symm))
  rwa [D.depth t, same]

theorem low_boundary_move_partner (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace)
    (tight : TightCriticalProfile30 trace) (c : Color) (a : Fin 10)
    (t : Fin 435) (k : ℕ) (boundary : k = 13 ∨ k = 17) :
    let V := (colorLeftView30 trace blocks c).view
    k ≤ (V.position (firstTenLabel V a) t.castSucc).val →
      (V.position (firstTenLabel V a) t.succ).val < k →
      ∃ b : Fin 10, 6 < b.val ∧
        (V.position (firstTenLabel V b) t.castSucc).val < k ∧
        k ≤ (V.position (firstTenLabel V b) t.succ).val := by
  let V := (colorLeftView30 trace blocks c).view
  let x := firstTenLabel V a
  change k ≤ (V.position x t.castSucc).val → (V.position x t.succ).val < k →
    ∃ b : Fin 10, 6 < b.val ∧ (V.position (firstTenLabel V b) t.castSucc).val < k ∧
      k ≤ (V.position (firstTenLabel V b) t.succ).val
  intro before after
  obtain ⟨atRight, gate⟩ := entry_gate V false x t k before after
  change x = swapEndpoint V t true at atRight
  change (V.gate t).val + 1 = k at gate
  have left : (V.position x t.succ).val < (V.position x t.castSucc).val := by omega
  obtain ⟨b, ab, pair⟩ := firstTen_left_motion V a t left
  have high : 6 < b.val := by
    by_contra! small
    have depth := low_pair_center trace blocks tight c b a ab small t pair
    change 13 ≤ gateSmallerSide (V.gate t) at depth
    unfold gateSmallerSide at depth
    rcases boundary with h | h <;> omega
  let y := firstTenLabel V b
  have distinct : y ≠ x := fun eq => (ne_of_gt ab) (firstTenLabel_injective V eq)
  have endp : y = swapEndpoint V t false := by
    rcases (unordered_pair_eq distinct).mp (pair.symm.trans (side_pair_eq V false t)) with h | h
    · exact h.1
    · exact (distinct (h.1.trans atRight.symm)).elim
  have yBefore : V.position y t.castSucc = (V.gate t).castSucc := by
    rw [endp]
    exact sidePosition_near V false t
  have yAfter : V.position y t.succ = (V.gate t).succ := by
    rw [position_step V y t, yBefore, Equiv.swap_apply_left]
  refine ⟨b, high, ?_, ?_⟩
  · change (V.position y t.castSucc).val < k
    rw [yBefore]
    exact Nat.lt_of_succ_le gate.le
  · change k ≤ (V.position y t.succ).val
    rw [yAfter]
    exact gate.ge

theorem top_keeps_boundary (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace)
    (tight : TightCriticalProfile30 trace) (c : Color) (b : Fin 10) (high : 6 ≤ b.val)
    (k : ℕ) (boundary : k = 13 ∨ k = 17) :
    let V := (colorLeftView30 trace blocks c).view
    ∀ s u : Fin 436, s ≤ u → k ≤ (V.position (firstTenLabel V b) s).val →
      k ≤ (V.position (firstTenLabel V b) u).val :=
  no_left_crossing_at_band_boundary _ _ 13 k boundary (top_four_left_motion trace blocks tight c b high)

/-- If no swap of this pair lies between the two cuts, its relative
order agrees at the two cuts. -/
theorem relative_order_of_no_pair_between (V : AllowableHalfPeriod30) (x y : Fin 30) (ne : x ≠ y)
    (s u : Fin 436) (su : s ≤ u)
    (off : ∀ t : Fin 435, s ≤ t.castSucc → t.succ ≤ u → V.swappedPair t ≠ {x, y}) :
    V.position x s < V.position y s ↔ V.position x u < V.position y u := by
  obtain ⟨t, pair⟩ := V.eachPair x y ne
  change V.swappedPair t = {x, y} at pair
  by_cases early : t.val < s.val
  · exact (side_order_after_pair V false x y t pair s early).trans
      (side_order_after_pair V false x y t pair u (early.trans_le su)).symm
  by_cases late : u.val ≤ t.val
  · exact (side_order_before_pair V false x y t pair s (Nat.le_trans su late)).trans
      (side_order_before_pair V false x y t pair u late).symm
  exact (off t (Nat.le_of_not_gt early) (Nat.succ_le_of_lt (Nat.lt_of_not_ge late)) pair).elim

/-- If equally many distinct labels lie in a band as there are slots,
every slot contains one of those labels. -/
theorem position_band_filled (V : AllowableHalfPeriod30) (s : Fin 436)
    {n : ℕ} (labels : Fin n → Fin 30) (inj : Function.Injective labels) (start : ℕ)
    (inside : ∀ i, start ≤ (V.position (labels i) s).val ∧
      (V.position (labels i) s).val < start + n) (p : Fin 30)
    (low : start ≤ p.val) (high : p.val < start + n) :
    ∃ i, V.position (labels i) s = p := by
  let slot (i : Fin n) : Fin n := ⟨(V.position (labels i) s).val - start, by have h := inside i; omega⟩
  have one : Function.Injective slot := by
    intro a b eq
    apply inj
    apply (V.order s).symm.injective
    apply Fin.ext
    have h := congrArg (fun i : Fin n => i.val) eq
    change (V.position (labels a) s).val - start = (V.position (labels b) s).val - start at h
    have ha := (inside a).1
    have hb := (inside b).1
    change (V.position (labels a) s).val = (V.position (labels b) s).val
    omega
  obtain ⟨i, eq⟩ := Finite.injective_iff_surjective.mp one ⟨p.val - start, by omega⟩
  refine ⟨i, Fin.ext ?_⟩
  have h := congrArg (fun i : Fin n => i.val) eq
  change (V.position (labels i) s).val - start = p.val - start at h
  have lower := (inside i).1
  omega

theorem low_ranks_outside_four (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace)
    (tight : TightCriticalProfile30 trace) (c : Color) (s : Fin 436)
    (afterEntry : (firstTenCenterEntry30 (colorLeftView30 trace blocks c).view 9).time.succ ≤ s)
    (beforeExit : s ≤ (firstTenCenterExit30 (colorLeftView30 trace blocks c).view 9).time.castSucc)
    (i : Fin 10) (low : i.val < 6) :
    let V := (colorLeftView30 trace blocks c).view
    (V.position (firstTenLabel V i) s).val < 13 ∨ 17 ≤ (V.position (firstTenLabel V i) s).val := by
  let V := (colorLeftView30 trace blocks c).view
  let highRank (j : Fin 4) : Fin 10 := ⟨6 + j.val, by have := j.isLt; omega⟩
  let labels (j : Fin 4) := firstTenLabel V (highRank j)
  have one : Function.Injective labels := by
    intro a b eq
    have same := firstTenLabel_injective V eq
    apply Fin.ext
    have val := congrArg (fun x : Fin 10 => x.val) same
    change 6 + a.val = 6 + b.val at val
    omega
  have filled (j : Fin 4) : 13 ≤ (V.position (labels j) s).val ∧ (V.position (labels j) s).val < 13 + 4 :=
    tight_top_four_through_center trace blocks tight c s afterEntry beforeExit (highRank j) (Nat.le_add_right _ _)
  change (V.position (firstTenLabel V i) s).val < 13 ∨ 17 ≤ (V.position (firstTenLabel V i) s).val
  by_contra! inBand
  obtain ⟨j, eq⟩ := position_band_filled V s labels one 13 filled
    (V.position (firstTenLabel V i) s) inBand.1 inBand.2
  have same : highRank j = i := firstTenLabel_injective V ((V.order s).symm.injective eq)
  have val := congrArg (fun x : Fin 10 => x.val) same
  change 6 + j.val = i.val at val
  omega

private theorem flank_position_constant (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace)
    (tight : TightCriticalProfile30 trace) (c : Color) (i : Fin 10) (low : i.val < 6)
    (s u : Fin 436) (su : s ≤ u)
    (start : (firstTenCenterEntry30 (colorLeftView30 trace blocks c).view 9).time.succ ≤ s)
    (finish : u ≤ (firstTenCenterExit30 (colorLeftView30 trace blocks c).view 9).time.castSucc) :
    let V := (colorLeftView30 trace blocks c).view
    V.position (firstTenLabel V i) s = V.position (firstTenLabel V i) u := by
  let V := (colorLeftView30 trace blocks c).view
  let x := firstTenLabel V i
  have constant (t : Fin 435) (a : s ≤ t.castSucc) (b : t.succ ≤ u) :
      V.position x t.castSucc = V.position x t.succ := by
    by_contra ne
    have hit : x ∈ V.swappedPair t := by
      by_contra no
      exact ne (position_step_unchanged V t x no).symm
    have sameColor (j : Fin 436) (sj : s ≤ j) (ju : j ≤ u) :
        ∀ a : Fin 10, 10 ≤ (V.position (firstTenLabel V a) j).val ∧
          (V.position (firstTenLabel V a) j).val < 20 :=
      tight_color_through_top_center trace blocks tight c j (start.trans sj) (ju.trans finish)
    have tLe : t.castSucc ≤ t.succ := Nat.le_succ _
    have n := sameColor t.succ (a.trans tLe) b i
    have opposite : ∃ y : Fin 30, y ≠ x ∧ V.swappedPair t = {x, y} ∧
        V.position y t.castSucc = V.position x t.succ := by
      rw [side_pair_eq V false t, Finset.mem_insert, Finset.mem_singleton] at hit
      rcases hit with h | h
      · have ps : V.position x t.castSucc = (V.gate t).castSucc := by rw [h]; exact sidePosition_near V false t
        have moved : V.position x t.succ = (V.gate t).succ := by rw [position_step V x t, ps, Equiv.swap_apply_left]
        have far : V.position (swapEndpoint V t true) t.castSucc = (V.gate t).succ := sidePosition_far V false t
        refine ⟨swapEndpoint V t true, ?_, ?_, far.trans moved.symm⟩
        · intro eq
          rw [eq, ps] at far
          have v := congrArg (fun p : Fin 30 => p.val) far
          change (V.gate t).val = (V.gate t).val + 1 at v
          omega
        · rw [side_pair_eq V false t, h]
          rfl
      · have ps : V.position x t.castSucc = (V.gate t).succ := by rw [h]; exact sidePosition_far V false t
        have moved : V.position x t.succ = (V.gate t).castSucc := by rw [position_step V x t, ps, Equiv.swap_apply_right]
        have near : V.position (swapEndpoint V t false) t.castSucc = (V.gate t).castSucc := sidePosition_near V false t
        refine ⟨swapEndpoint V t false, ?_, ?_, near.trans moved.symm⟩
        · intro eq
          rw [eq, ps] at near
          have v := congrArg (fun p : Fin 30 => p.val) near
          change (V.gate t).val + 1 = (V.gate t).val at v
          omega
        · rw [side_pair_eq V false t, h, Finset.pair_comm]
    obtain ⟨y, different, pair, yPos⟩ := opposite
    have ym : 10 ≤ (V.position y t.castSucc).val ∧ (V.position y t.castSucc).val < 20 := by
      rw [yPos]; exact n
    obtain ⟨j, matchPos⟩ := position_band_filled V t.castSucc (firstTenLabel V)
      (firstTenLabel_injective V) 10 (sameColor t.castSucc a (tLe.trans b)) _ ym.1 ym.2
    have jy : firstTenLabel V j = y := (V.order t.castSucc).symm.injective matchPos
    have outsideAfter := low_ranks_outside_four trace blocks tight c t.succ (start.trans (a.trans tLe))
      (b.trans finish) i low
    have outsideBefore := low_ranks_outside_four trace blocks tight c t.castSucc (start.trans a)
      ((tLe.trans b).trans finish) i low
    by_cases high : 6 ≤ j.val
    · have pos := tight_top_four_through_center trace blocks tight c t.castSucc (start.trans a)
        ((tLe.trans b).trans finish) j high
      change 13 ≤ (V.position (firstTenLabel V j) t.castSucc).val ∧
        (V.position (firstTenLabel V j) t.castSucc).val < 17 at pos
      rw [jy, yPos] at pos
      change (V.position x t.succ).val < 13 ∨ 17 ≤ (V.position x t.succ).val at outsideAfter
      omega
    have ij : i ≠ j := fun eq => different (jy.symm.trans (congrArg (firstTenLabel V) eq.symm))
    have band : 13 ≤ gateSmallerSide (V.gate t) := by
      rw [← jy] at pair
      rcases lt_or_gt_of_ne ij with h | h
      · exact low_pair_center trace blocks tight c j i h (by omega) t (pair.trans (Finset.pair_comm _ _))
      · exact low_pair_center trace blocks tight c i j h (by omega) t pair
    have inBand := band_pair_pre_position V x y t 13 pair band
    change (V.position x t.castSucc).val < 13 ∨ 17 ≤ (V.position x t.castSucc).val at outsideBefore
    omega
  change V.position x s = V.position x u
  by_contra ne
  obtain ⟨t, st, tu, before, after⟩ := exists_transition_between30
    (fun j => V.position x j ≠ V.position x s) s u su (by simp) (fun eq => ne eq.symm)
  have old : V.position x t.castSucc = V.position x s := not_not.mp (before _ st le_rfl)
  exact after ((constant t st tu).symm.trans old)

private noncomputable def escapedRanks (V : AllowableHalfPeriod30) (r : Fin 436) (j : Fin 10) (right : Bool) :
    Finset (Fin 10) := (Finset.Iio j).filter fun i =>
  if right then 17 ≤ (V.position (firstTenLabel V i) r).val
  else (V.position (firstTenLabel V i) r).val < 13

private theorem escapedRanks_lower (V : AllowableHalfPeriod30) (r : Fin 436) (j : Fin 10) (right : Bool)
    (boundary : (V.position (firstTenLabel V j) r).val = if right then 13 else 16)
    (noOpposite : ∀ i : Fin 10, i < j → if right then 13 ≤ (V.position (firstTenLabel V i) r).val
      else (V.position (firstTenLabel V i) r).val < 17) :
    j.val - 3 ≤ (escapedRanks V r j right).card := by
  classical
  let p (i : Fin 10) := V.position (firstTenLabel V i) r
  let E (i : Fin 10) := if right then 17 ≤ (p i).val else (p i).val < 13
  let inside := (Finset.Iio j).filter fun i => ¬ E i
  have part := Finset.card_filter_add_card_filter_not (s := Finset.Iio j) E
  change (escapedRanks V r j right).card + inside.card = _ at part
  rw [Fin.card_Iio] at part
  have one : Function.Injective p := (V.order r).symm.injective.comp (firstTenLabel_injective V)
  have bound : inside.card ≤ 3 := by
    let slots : Finset (Fin 30) := if right then Finset.Ioo 13 17 else Finset.Ico 13 16
    have size : slots.card = 3 := by cases right <;> decide +kernel
    rw [← size]
    apply Finset.card_le_card_of_injOn p
    · intro i hi
      obtain ⟨ltJ, h⟩ := Finset.mem_filter.mp hi
      have ij : i < j := Finset.mem_Iio.mp ltJ
      have pos := noOpposite i ij
      have ne : (p i).val ≠ (p j).val := fun eq => (ne_of_lt ij) (one (Fin.ext eq))
      change (p j).val = _ at boundary
      cases right
      · change p i ∈ Finset.Ico (13 : Fin 30) 16
        change (p j).val = 16 at boundary
        change (p i).val < 17 at pos
        change ¬ (p i).val < 13 at h
        exact Finset.mem_Ico.mpr ⟨by change 13 ≤ (p i).val; omega, by change (p i).val < 16; omega⟩
      · change p i ∈ Finset.Ioo (13 : Fin 30) 17
        change (p j).val = 13 at boundary
        change 13 ≤ (p i).val at pos
        change ¬ 17 ≤ (p i).val at h
        exact Finset.mem_Ioo.mpr ⟨by change 13 < (p i).val; omega, by change (p i).val < 17; omega⟩
    · exact fun _ _ _ _ eq => one eq
  omega

private theorem enough_peers_force_slot (V : AllowableHalfPeriod30) (s : Fin 436)
    (i j : Fin 10) (right : Bool) (S : Finset (Fin 10))
    (many : j.val - 3 ≤ S.card)
    (middle : ∀ b : Fin 10, 10 ≤ (V.position (firstTenLabel V b) s).val ∧
      (V.position (firstTenLabel V b) s).val < 20)
    (peers : ∀ b ∈ S, if right then V.position (firstTenLabel V i) s < V.position (firstTenLabel V b) s
      else V.position (firstTenLabel V b) s < V.position (firstTenLabel V i) s)
    (j4 : 4 ≤ j.val) :
    if right then (V.position (firstTenLabel V i) s).val < 23 - j.val
    else 7 + j.val ≤ (V.position (firstTenLabel V i) s).val := by
  let p (b : Fin 10) := V.position (firstTenLabel V b) s
  let slots : Finset (Fin 30) := if right then Finset.Ioo (p i) 20 else Finset.Ico 10 (p i)
  have card : S.card ≤ slots.card := by
    apply Finset.card_le_card_of_injOn p
    · intro b hb
      have h := peers b hb
      have m := middle b
      cases right
      · exact Finset.mem_Ico.mpr ⟨m.1, h⟩
      · exact Finset.mem_Ioo.mpr ⟨h, m.2⟩
    · exact fun _ _ _ _ eq => firstTenLabel_injective V ((V.order s).symm.injective eq)
  have own := middle i
  change 10 ≤ (p i).val ∧ (p i).val < 20 at own
  cases right
  · change S.card ≤ (Finset.Ico (10 : Fin 30) (p i)).card at card
    rw [Fin.card_Ico] at card
    change 7 + j.val ≤ (p i).val
    omega
  · change S.card ≤ (Finset.Ioo (p i) (20 : Fin 30)).card at card
    rw [Fin.card_Ioo] at card
    change S.card ≤ 20 - (p i).val - 1 at card
    change (p i).val < 23 - j.val
    omega

private theorem right_flank_slot (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace)
    (tight : TightCriticalProfile30 trace) (c : Color) (i j : Fin 10)
    (j4 : 4 ≤ j.val) (ji : j ≤ i) (low : i.val < 6) :
    let V := (colorLeftView30 trace blocks c).view
    let s := (firstTenCenterEntry30 V 9).time.succ
    (V.position (firstTenLabel V i) s).val < 23 - j.val := by
  let V := (colorLeftView30 trace blocks c).view
  let en (a : Fin 10) := firstTenCenterEntry30 V a
  let r := (en j).time.succ
  let s := (en 9).time.succ
  let p (a : Fin 10) (t : Fin 436) := (V.position (firstTenLabel V a) t).val
  let S := escapedRanks V r j true
  change p i s < 23 - j.val
  have order := (tight_center_entry_exit_order trace blocks tight c).1
  have rs : r ≤ s := Fin.succ_le_succ_iff.mpr (order.monotone (Nat.le_of_lt_succ j.isLt))
  have jPos : p j r = 13 := (position_before_of_right_crossing V _ (en j).time 13
    ((en j).before _ le_rfl) (en j).after).2.1
  have notLeft (a : Fin 10) (aj : a < j) : 13 ≤ p a r := by
    by_contra! left
    have before : (en a).time.succ ≤ r := Fin.succ_le_succ_iff.mpr (order aj).le
    obtain ⟨w, aw, wr, prior, after⟩ := exists_transition_between30 (fun u => p a u < 13)
      (en a).time.succ r before (Nat.not_lt.mpr (en a).after) left
    have high := low_boundary_move_partner trace blocks tight c a w 13 (Or.inl rfl)
      (Nat.le_of_not_gt (prior _ aw le_rfl)) after
    obtain ⟨b, hb, _, cross⟩ := high
    have jb : j < b := by change j.val < b.val; change j.val ≤ i.val at ji; omega
    have beforeB : w.succ ≤ (en b).time.castSucc := wr.trans (Nat.succ_le_of_lt (order jb))
    exact (Nat.not_le.mpr ((en b).before _ beforeB)) cross
  have many : j.val - 3 ≤ S.card := escapedRanks_lower V r j true jPos notLeft
  have stayRight (a : Fin 10) (ha : a ∈ S) (u : Fin 436) (ru : r ≤ u) (us : u ≤ s) : 17 ≤ p a u := by
    have aRight : 17 ≤ p a r := (Finset.mem_filter.mp ha).2
    by_contra! left
    obtain ⟨w, rw', wu, prior, after⟩ := exists_transition_between30 (fun v => p a v < 17)
      r u ru (Nat.not_lt.mpr aRight) left
    obtain ⟨b, high, _, enters⟩ := low_boundary_move_partner trace blocks tight c a w 17 (Or.inr rfl)
      (Nat.le_of_not_gt (prior _ rw' le_rfl)) after
    have atTop := tight_top_four_present_at_top_entry trace blocks tight c b high.le
    exact (Nat.not_le.mpr atTop.2) (top_keeps_boundary trace blocks tight c b high.le 17 (Or.inr rfl)
      w.succ s (wu.trans us) enters)
  have precedes (a : Fin 10) (ha : a ∈ S) :
      V.position (firstTenLabel V i) s < V.position (firstTenLabel V a) s := by
    have aj : a < j := Finset.mem_Iio.mp (Finset.mem_filter.mp ha).1
    have neq : firstTenLabel V i ≠ firstTenLabel V a :=
      fun eq => (ne_of_gt (aj.trans_le ji)) (firstTenLabel_injective V eq)
    have iPos : p i r ≤ 13 := by
      by_cases same : j = i
      · subst j
        exact jPos.le
      · have before : r ≤ (en i).time.castSucc := Nat.succ_le_of_lt (order (lt_of_le_of_ne ji same))
        exact ((en i).before _ before).le
    have initial : V.position (firstTenLabel V i) r < V.position (firstTenLabel V a) r := by
      have ar : 17 ≤ p a r := (Finset.mem_filter.mp ha).2
      change p i r < p a r
      omega
    apply (relative_order_of_no_pair_between V _ _ neq r s rs ?_).mp initial
    intro t rt ts pair
    have inside := low_pair_center trace blocks tight c i a (aj.trans_le ji) low.le t pair
    have pos := band_pair_pre_position V (firstTenLabel V a) (firstTenLabel V i) t 13
      (pair.trans (Finset.pair_comm _ _)) inside
    have away := stayRight a ha t.castSucc rt ((show t.castSucc ≤ t.succ from Nat.le_succ _).trans ts)
    exact (not_lt_of_ge away) pos.2
  exact enough_peers_force_slot V s i j true S many (tight_color_present_at_top_entry trace blocks tight c) precedes j4

private theorem left_flank_slot_at_exit (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace)
    (tight : TightCriticalProfile30 trace) (c : Color) (i j : Fin 10)
    (j4 : 4 ≤ j.val) (ji : j ≤ i) (low : i.val < 6) :
    let V := (colorLeftView30 trace blocks c).view
    let s := (firstTenCenterExit30 V 9).time.castSucc
    7 + j.val ≤ (V.position (firstTenLabel V i) s).val := by
  let V := (colorLeftView30 trace blocks c).view
  let ex (a : Fin 10) := firstTenCenterExit30 V a
  let r := (ex j).time.castSucc
  let s := (ex 9).time.castSucc
  let p (a : Fin 10) (t : Fin 436) := (V.position (firstTenLabel V a) t).val
  let S := escapedRanks V r j false
  change 7 + j.val ≤ p i s
  have order := (tight_center_entry_exit_order trace blocks tight c).2
  have sr : s ≤ r := order.antitone (Nat.le_of_lt_succ j.isLt)
  have jPos : p j r = 16 := by
    have h := (position_before_of_right_crossing V _ (ex j).time 17 (ex j).before ((ex j).after _ le_rfl)).1
    change p j r + 1 = 17 at h
    omega
  have notRight (a : Fin 10) (aj : a < j) : p a r < 17 := by
    by_contra! right
    have after : r ≤ (ex a).time.castSucc := (order aj).le
    obtain ⟨w, rw', _, prior, below⟩ := exists_transition_between30 (fun u => p a u < 17)
      r (ex a).time.castSucc after (Nat.not_lt.mpr right) (ex a).before
    obtain ⟨b, hb, bBefore, _⟩ := low_boundary_move_partner trace blocks tight c a w 17 (Or.inr rfl)
      (Nat.le_of_not_gt (prior _ rw' le_rfl)) below
    have jb : j < b := by change j.val < b.val; change j.val ≤ i.val at ji; omega
    have later : (ex b).time.succ ≤ w.castSucc := (show (ex b).time.succ ≤ r from
      Nat.succ_le_of_lt (order jb)).trans rw'
    exact (not_lt_of_ge ((ex b).after _ later)) bBefore
  have many : j.val - 3 ≤ S.card := escapedRanks_lower V r j false jPos notRight
  have stayLeft (a : Fin 10) (ha : a ∈ S) (u : Fin 436) (su : s ≤ u) (ur : u ≤ r) : p a u < 13 := by
    have aLeft : p a r < 13 := (Finset.mem_filter.mp ha).2
    by_contra! high
    obtain ⟨w, uw, _, prior, below⟩ := exists_transition_between30 (fun v => p a v < 13)
      u r ur (Nat.not_lt.mpr high) aLeft
    obtain ⟨b, hb, bBefore, _⟩ := low_boundary_move_partner trace blocks tight c a w 13 (Or.inl rfl)
      (Nat.le_of_not_gt (prior _ uw le_rfl)) below
    have bHigh := tight_top_four_through_center trace blocks tight c s (top_center_entry_before_exit_state V) le_rfl b hb.le
    exact (not_lt_of_ge (top_keeps_boundary trace blocks tight c b hb.le 13 (Or.inl rfl)
      s w.castSucc (su.trans uw) bHigh.1)) bBefore
  have peers (a : Fin 10) (ha : a ∈ S) :
      V.position (firstTenLabel V a) s < V.position (firstTenLabel V i) s := by
    have aj : a < j := Finset.mem_Iio.mp (Finset.mem_filter.mp ha).1
    have neq : firstTenLabel V a ≠ firstTenLabel V i :=
      fun eq => (ne_of_lt (aj.trans_le ji)) (firstTenLabel_injective V eq)
    have iPos : 16 ≤ p i r := by
      by_cases same : j = i
      · subst j
        exact jPos.ge
      · have after : (ex i).time.succ ≤ r := Nat.succ_le_of_lt (order (lt_of_le_of_ne ji same))
        exact le_trans (by decide : 16 ≤ 17) ((ex i).after _ after)
    have initial : V.position (firstTenLabel V a) r < V.position (firstTenLabel V i) r := by
      have aLeft : p a r < 13 := (Finset.mem_filter.mp ha).2
      change p a r < p i r
      omega
    apply (relative_order_of_no_pair_between V _ _ neq s r sr ?_).mpr initial
    intro t st tr pair
    have inside := low_pair_center trace blocks tight c i a (aj.trans_le ji) low.le t
      (pair.trans (Finset.pair_comm _ _))
    have pos := band_pair_pre_position V (firstTenLabel V a) (firstTenLabel V i) t 13 pair inside
    have away := stayLeft a ha t.castSucc st ((show t.castSucc ≤ t.succ from Nat.le_succ _).trans tr)
    exact (not_lt_of_ge pos.1) away
  exact enough_peers_force_slot V s i j false S many
    (tight_color_through_top_center trace blocks tight c s (top_center_entry_before_exit_state V) le_rfl) peers j4

/-- The sixth rank can occupy only the innermost slot of either flank.
All lower ranks remain outside the four-position center at this cut. -/
theorem tight_sixth_rank_inner_flank (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace)
    (tight : TightCriticalProfile30 trace) (c : Color) :
    let V := (colorLeftView30 trace blocks c).view
    let s := (firstTenCenterEntry30 V 9).time.succ
    (V.position (firstTenLabel V 5) s).val = 12 ∨ (V.position (firstTenLabel V 5) s).val = 17 := by
  let V := (colorLeftView30 trace blocks c).view
  let s := (firstTenCenterEntry30 V 9).time.succ
  let u := (firstTenCenterExit30 V 9).time.castSucc
  have su := top_center_entry_before_exit_state V
  have right := right_flank_slot trace blocks tight c 5 5 (by decide) le_rfl (by decide)
  have left := left_flank_slot_at_exit trace blocks tight c 5 5 (by decide) le_rfl (by decide)
  have stays := flank_position_constant trace blocks tight c 5 (by decide) s u su le_rfl le_rfl
  have outside := low_ranks_outside_four trace blocks tight c s le_rfl su 5 (by decide)
  change (V.position (firstTenLabel V 5) s).val < 18 at right
  change 12 ≤ (V.position (firstTenLabel V 5) u).val at left
  change V.position (firstTenLabel V 5) s = V.position (firstTenLabel V 5) u at stays
  rw [← stays] at left
  change (V.position (firstTenLabel V 5) s).val < 13 ∨ 17 ≤ (V.position (firstTenLabel V 5) s).val at outside
  change (V.position (firstTenLabel V 5) s).val = 12 ∨ (V.position (firstTenLabel V 5) s).val = 17
  omega

theorem tight_middle_flank_rank_cap (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace)
    (tight : TightCriticalProfile30 trace) (c : Color) :
    let V := (colorLeftView30 trace blocks c).view
    rankOut (firstTenCenterGraph V false) 3 + rankOut (firstTenCenterGraph V false) 4 ≤ 5 := by
  let V := (colorLeftView30 trace blocks c).view
  let s := (firstTenCenterEntry30 V 9).time.succ
  let p (a : Fin 10) := (V.position (firstTenLabel V a) s).val
  let score (a : Fin 10) := rankOut (firstTenCenterGraph V false) a
  change score 3 + score 4 ≤ 5
  have p5 : p 5 = 12 ∨ p 5 = 17 := tight_sixth_rank_inner_flank trace blocks tight c
  have positionInj : Function.Injective p := by
    intro a b eq
    exact firstTenLabel_injective V ((V.order s).symm.injective (Fin.ext eq))
  have near (a : Fin 10) (low : a.val < 6) :
      score a ≤ 3 ∧ (3 ≤ score a → p a = 12 ∨ p a = 17) := by
    have left : score a ≤ p a - 9 := tight_rankOut_halving_le_snapshot_slot trace blocks tight c a false
    have right : score a ≤ 20 - p a := tight_rankOut_halving_le_snapshot_slot trace blocks tight c a true
    have flank : p a < 13 ∨ 17 ≤ p a :=
      low_ranks_outside_four trace blocks tight c s le_rfl (top_center_entry_before_exit_state V) a low
    omega
  obtain ⟨h3, slot3⟩ := near 3 (by decide)
  obtain ⟨h4, slot4⟩ := near 4 (by decide)
  by_contra! high
  have p3 := slot3 (by omega)
  have p4 := slot4 (by omega)
  have ne34 : p 3 ≠ p 4 := fun eq => (by decide : (3 : Fin 10) ≠ 4) (positionInj eq)
  have ne35 : p 3 ≠ p 5 := fun eq => (by decide : (3 : Fin 10) ≠ 5) (positionInj eq)
  have ne45 : p 4 ≠ p 5 := fun eq => (by decide : (4 : Fin 10) ≠ 5) (positionInj eq)
  omega

/-- The actual halving graphs satisfy the joint bound on ranks four and
five. Their individual bounds depend on which flank slots they occupy. -/
noncomputable def tightHalvingRankData30 (trace : AllowableHalfPeriod30)
    (blocks : ThreeBlockHalfPeriod30 trace) (tight : TightCriticalProfile30 trace) :
    ColorRankData trace blocks where
  arcs c := firstTenCenterGraph (colorLeftView30 trace blocks c).view false
  descending _ := firstTenCenterGraph_descending _ false
  allowance _ := firstTenCenterGraph_allowance _ false
  agrees c := ((colorLeftView30 trace blocks c).graph_card false).symm
  flank_cap c := tight_middle_flank_rank_cap trace blocks tight c

/-- Each color contributes at most nineteen within-color halving swaps. -/
theorem tight_monochromatic_halving_le19 (trace : AllowableHalfPeriod30)
    (blocks : ThreeBlockHalfPeriod30 trace) (tight : TightCriticalProfile30 trace) (c : Color) :
    monochromaticMiddleCount trace blocks c ≤ 19 :=
  monochromaticMiddleCount_le19_of_ranks (tightHalvingRankData30 trace blocks tight) c

theorem tight_flank_rank_slots (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace)
    (tight : TightCriticalProfile30 trace) (c : Color) (i : Fin 10) (lo : 4 ≤ i.val) (hi : i.val < 6) :
    let V := (colorLeftView30 trace blocks c).view
    let s := (firstTenCenterEntry30 V 9).time.succ
    7 + i.val ≤ (V.position (firstTenLabel V i) s).val ∧
      (V.position (firstTenLabel V i) s).val < 23 - i.val := by
  let V := (colorLeftView30 trace blocks c).view
  let s := (firstTenCenterEntry30 V 9).time.succ
  let u := (firstTenCenterExit30 V 9).time.castSucc
  have su := top_center_entry_before_exit_state V
  have left := left_flank_slot_at_exit trace blocks tight c i i lo le_rfl hi
  have stable := flank_position_constant trace blocks tight c i hi s u su le_rfl le_rfl
  change 7 + i.val ≤ (V.position (firstTenLabel V i) u).val at left
  change V.position (firstTenLabel V i) s = V.position (firstTenLabel V i) u at stable
  rw [← stable] at left
  exact ⟨left, right_flank_slot trace blocks tight c i i lo le_rfl hi⟩

theorem tight_score19_saturates (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace)
    (tight : TightCriticalProfile30 trace) (c : Color) (maximum : monochromaticMiddleCount trace blocks c = 19) :
    let V := (colorLeftView30 trace blocks c).view
    let G := firstTenCenterGraph V false
    rankHighContribution G = 11 ∧ rankOut G 3 + rankOut G 4 = 5 ∧ rankBottomContribution G = 3 := by
  let V := (colorLeftView30 trace blocks c).view
  let G := firstTenCenterGraph V false
  change rankHighContribution G = 11 ∧ rankOut G 3 + rankOut G 4 = 5 ∧ rankBottomContribution G = 3
  have desc := firstTenCenterGraph_descending V false
  have allowance := firstTenCenterGraph_allowance V false
  have top := rank_high_bound11 G desc allowance
  have bottom := rank_bottom_bound3 G desc
  have flank : rankOut G 3 + rankOut G 4 ≤ 5 := tight_middle_flank_rank_cap trace blocks tight c
  have card : G.card = 19 := ((colorLeftView30 trace blocks c).graph_card false).trans maximum
  have sum := rank_components G desc
  omega

/-- A color attaining nineteen halvings has its two lowest ranks at
opposite ends of the middle third when its highest rank enters. -/
theorem tight_score19_extreme_ranks (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace)
    (tight : TightCriticalProfile30 trace) (c : Color) (maximum : monochromaticMiddleCount trace blocks c = 19) :
    let V := (colorLeftView30 trace blocks c).view
    let s := (firstTenCenterEntry30 V 9).time.succ
    let pos := fun a : Fin 10 => (V.position (firstTenLabel V a) s).val
    (pos 0 = 10 ∧ pos 1 = 19) ∨ (pos 0 = 19 ∧ pos 1 = 10) := by
  classical
  let V := (colorLeftView30 trace blocks c).view
  let s := (firstTenCenterEntry30 V 9).time.succ
  let p (a : Fin 10) := (V.position (firstTenLabel V a) s).val
  let G := firstTenCenterGraph V false
  let out (a : Fin 10) := rankOut G a
  have saturation := tight_score19_saturates trace blocks tight c maximum
  change rankHighContribution G = 11 ∧ out 3 + out 4 = 5 ∧ rankBottomContribution G = 3 at saturation
  have desc := firstTenCenterGraph_descending V false
  have lowArcs := rank_bottom_complete G desc saturation.2.2
  have a2 : 2 ≤ out 2 := by
    have subset : ({((2 : Fin 10), (0 : Fin 10)), (2, 1)} : RankArcs) ⊆ G.filter (fun e => e.1 = 2) := by
      intro a ha
      rcases Finset.mem_insert.mp ha with h | h
      · rw [h]
        exact Finset.mem_filter.mpr ⟨lowArcs 2 0 (by decide) (by decide), rfl⟩
      · rw [Finset.mem_singleton.mp h]
        exact Finset.mem_filter.mpr ⟨lowArcs 2 1 (by decide) (by decide), rfl⟩
    have card := Finset.card_le_card subset
    simpa [out, rankOut] using card
  have near (a : Fin 10) (low : a.val < 6) : out a ≤ 3 := by
    have h1 : out a ≤ p a - 9 := tight_rankOut_halving_le_snapshot_slot trace blocks tight c a false
    have h2 : out a ≤ 20 - p a := tight_rankOut_halving_le_snapshot_slot trace blocks tight c a true
    have flank : p a < 13 ∨ 17 ≤ p a :=
      low_ranks_outside_four trace blocks tight c s le_rfl (top_center_entry_before_exit_state V) a low
    omega
  have a3 : 2 ≤ out 3 := by have h := near 4 (by decide); omega
  have a4 : 2 ≤ out 4 := by have h := near 3 (by decide); omega
  have extreme (a : Fin 10) (h : p a = 10 ∨ p a = 19) : a = 0 ∨ a = 1 := by
    have h1 : out a ≤ p a - 9 := tight_rankOut_halving_le_snapshot_slot trace blocks tight c a false
    have h2 : out a ≤ 20 - p a := tight_rankOut_halving_le_snapshot_slot trace blocks tight c a true
    have cap : out a ≤ 1 := by omega
    have p5 : p 5 = 12 ∨ p 5 = 17 := tight_sixth_rank_inner_flank trace blocks tight c
    by_cases high : 6 ≤ a.val
    · have middle : 13 ≤ p a ∧ p a < 17 := tight_top_four_present_at_top_entry trace blocks tight c a high
      omega
    have other : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 := by
      have table : ∀ a : Fin 10, a.val < 6 → a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 := by decide +kernel
      exact table a (Nat.lt_of_not_ge high)
    rcases other with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · omega
    · omega
    · omega
    · omega
  have whole := tight_color_present_at_top_entry trace blocks tight c
  obtain ⟨a, pA⟩ := position_band_filled V s (firstTenLabel V) (firstTenLabel_injective V) 10 whole 10 (by decide) (by decide)
  obtain ⟨b, pB⟩ := position_band_filled V s (firstTenLabel V) (firstTenLabel_injective V) 10 whole 19 (by decide) (by decide)
  have pa : p a = 10 := congrArg (fun x : Fin 30 => x.val) pA
  have pb : p b = 19 := congrArg (fun x : Fin 30 => x.val) pB
  change (p 0 = 10 ∧ p 1 = 19) ∨ (p 0 = 19 ∧ p 1 = 10)
  rcases extreme a (Or.inl pa) with rfl | rfl <;> rcases extreme b (Or.inr pb) with rfl | rfl <;> omega

private theorem four_slots (a b c d : ℕ)
    (ha : a = 11 ∨ a = 12 ∨ a = 17 ∨ a = 18) (hb : b = 11 ∨ b = 12 ∨ b = 17 ∨ b = 18)
    (hc : c = 12 ∨ c = 17) (hd : d = 12 ∨ d = 17)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    c + d = 29 ∧ ((a = 11 ∧ b = 18) ∨ (a = 18 ∧ b = 11)) := by
  rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;> omega

/-- The inner flank slots of a nineteen-halving color contain its sixth
rank and exactly one of its fourth and fifth ranks. Its third rank and
the remaining one of ranks four and five take the two middle flank
slots. This separates the two positional possibilities without assuming
a fixed orientation of the sweep. -/
theorem tight_score19_flank_template (trace : AllowableHalfPeriod30)
    (blocks : ThreeBlockHalfPeriod30 trace) (tight : TightCriticalProfile30 trace)
    (c : Color) (maximum : monochromaticMiddleCount trace blocks c = 19) :
    let V := (colorLeftView30 trace blocks c).view
    let s := (firstTenCenterEntry30 V 9).time.succ
    let p (a : Fin 10) := (V.position (firstTenLabel V a) s).val
    (p 5 = 12 ∨ p 5 = 17) ∧
      ((p 3 + p 5 = 29 ∧ ((p 2 = 11 ∧ p 4 = 18) ∨ (p 2 = 18 ∧ p 4 = 11))) ∨
        (p 4 + p 5 = 29 ∧ ((p 2 = 11 ∧ p 3 = 18) ∨ (p 2 = 18 ∧ p 3 = 11)))) := by
  let V := (colorLeftView30 trace blocks c).view
  let s := (firstTenCenterEntry30 V 9).time.succ
  let p (a : Fin 10) := (V.position (firstTenLabel V a) s).val
  let G := firstTenCenterGraph V false
  have extreme := tight_score19_extreme_ranks trace blocks tight c maximum
  change (p 0 = 10 ∧ p 1 = 19) ∨ (p 0 = 19 ∧ p 1 = 10) at extreme
  have sixth : p 5 = 12 ∨ p 5 = 17 := tight_sixth_rank_inner_flank trace blocks tight c
  have injective : Function.Injective p := by
    intro a b eq
    exact firstTenLabel_injective V ((V.order s).symm.injective (Fin.ext eq))
  have flank (a : Fin 10) (lo : 2 ≤ a.val) (hi : a.val < 6) :
      p a = 11 ∨ p a = 12 ∨ p a = 17 ∨ p a = 18 := by
    have band : 10 ≤ p a ∧ p a < 20 := tight_color_present_at_top_entry trace blocks tight c a
    have side : p a < 13 ∨ 17 ≤ p a :=
      low_ranks_outside_four trace blocks tight c s le_rfl (top_center_entry_before_exit_state V) a hi
    have ne0 : p a ≠ p 0 := fun eq => by
      have h := congrArg (fun x : Fin 10 => x.val) (injective eq)
      change a.val = 0 at h
      omega
    have ne1 : p a ≠ p 1 := fun eq => by
      have h := congrArg (fun x : Fin 10 => x.val) (injective eq)
      change a.val = 1 at h
      omega
    omega
  have p2 := flank 2 (by decide) (by decide)
  have p3 := flank 3 (by decide) (by decide)
  have p4 := flank 4 (by decide) (by decide)
  have saturated := (tight_score19_saturates trace blocks tight c maximum).2.1
  change rankOut G 3 + rankOut G 4 = 5 at saturated
  have deep (a : Fin 10) (low : a.val < 6) (count : 3 ≤ rankOut G a) : p a = 12 ∨ p a = 17 := by
    have left : rankOut G a ≤ p a - 9 := tight_rankOut_halving_le_snapshot_slot trace blocks tight c a false
    have right : rankOut G a ≤ 20 - p a := tight_rankOut_halving_le_snapshot_slot trace blocks tight c a true
    have side : p a < 13 ∨ 17 ≤ p a :=
      low_ranks_outside_four trace blocks tight c s le_rfl (top_center_entry_before_exit_state V) a low
    omega
  have ne23 : p 2 ≠ p 3 := fun eq => (by decide : (2 : Fin 10) ≠ 3) (injective eq)
  have ne24 : p 2 ≠ p 4 := fun eq => (by decide : (2 : Fin 10) ≠ 4) (injective eq)
  have ne25 : p 2 ≠ p 5 := fun eq => (by decide : (2 : Fin 10) ≠ 5) (injective eq)
  have ne34 : p 3 ≠ p 4 := fun eq => (by decide : (3 : Fin 10) ≠ 4) (injective eq)
  have ne35 : p 3 ≠ p 5 := fun eq => (by decide : (3 : Fin 10) ≠ 5) (injective eq)
  have ne45 : p 4 ≠ p 5 := fun eq => (by decide : (4 : Fin 10) ≠ 5) (injective eq)
  change (p 5 = 12 ∨ p 5 = 17) ∧
    ((p 3 + p 5 = 29 ∧ ((p 2 = 11 ∧ p 4 = 18) ∨ (p 2 = 18 ∧ p 4 = 11))) ∨
      (p 4 + p 5 = 29 ∧ ((p 2 = 11 ∧ p 3 = 18) ∨ (p 2 = 18 ∧ p 3 = 11))))
  refine ⟨sixth, ?_⟩
  by_cases high : 3 ≤ rankOut G 3
  · exact Or.inl (four_slots _ _ _ _ p2 p4 (deep 3 (by decide) high) sixth
      ne24 ne23 ne25 ne34.symm ne45 ne35)
  · have out4 : 3 ≤ rankOut G 4 := by omega
    exact Or.inr (four_slots _ _ _ _ p2 p3 (deep 4 (by decide) out4) sixth
      ne23 ne24 ne25 ne34 ne35 ne45)

end HalvingLines
