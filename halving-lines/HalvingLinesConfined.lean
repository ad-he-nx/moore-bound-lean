module

public import HalvingLinesDelay

@[expose] public section

set_option backward.privateInPublic true


namespace HalvingLines

open AllowableHalfPeriod

def sidePosition (trace : AllowableHalfPeriod30) (right : Bool) (x : Fin 30)
    (time : Fin 436) : Fin 30 :=
  if right then (trace.position x time).rev else trace.position x time

/-- A label remains confined to a side until its first exit from that
side's outer block of ten positions. -/
def ConfinedOn30 (trace : AllowableHalfPeriod30) (right : Bool) (x : Fin 30)
    (time : Fin 436) : Prop :=
  ∀ j ≤ time, (sidePosition trace right x j).val < 10

def ConfinedSwap30 (trace : AllowableHalfPeriod30) (t : Fin 435) : Prop :=
  ∃ right : Bool, ConfinedOn30 trace right (swapEndpoint trace t false) t.castSucc ∧
    ConfinedOn30 trace right (swapEndpoint trace t true) t.castSucc

private theorem swapEndpoint_distinct (trace : AllowableHalfPeriod30) (t : Fin 435) :
    swapEndpoint trace t false ≠ swapEndpoint trace t true := by
  intro eq
  have h := congrArg Fin.val ((trace.order t.castSucc).injective eq)
  change (trace.gate t).val = (trace.gate t).val + 1 at h
  omega

private theorem confined_pair (trace : AllowableHalfPeriod30) (t : Fin 435) (side : Bool)
    {x y : Fin 30} (pair : trace.swappedPair t = {x, y})
    (hx : ConfinedOn30 trace side x t.castSucc) (hy : ConfinedOn30 trace side y t.castSucc) :
    ConfinedSwap30 trace t := by
  have ordered := (unordered_pair_eq (swapEndpoint_distinct trace t)).mp pair
  rcases ordered with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact ⟨side, h₁.symm ▸ hx, h₂.symm ▸ hy⟩
  · exact ⟨side, h₁.symm ▸ hy, h₂.symm ▸ hx⟩

private theorem side_relative_unchanged (trace : AllowableHalfPeriod30) (side : Bool)
    (t : Fin 435) (x y : Fin 30) (off : trace.swappedPair t ≠ {x, y}) :
    sidePosition trace side x t.succ < sidePosition trace side y t.succ ↔
      sidePosition trace side x t.castSucc < sidePosition trace side y t.castSucc := by
  cases side
  · exact relative_order_unchanged trace t x y off
  · simp only [sidePosition, ↓reduceIte, Fin.rev_lt_rev]
    apply relative_order_unchanged trace t y x
    rwa [Finset.pair_comm y x]

private theorem side_relative_before_swap (trace : AllowableHalfPeriod30) (side : Bool)
    (t : Fin 435) (x y : Fin 30) (pair : trace.swappedPair t = {x, y}) :
    sidePosition trace side x t.castSucc < sidePosition trace side y t.castSucc ↔
      sidePosition trace side x 0 < sidePosition trace side y 0 := by
  cases side
  · exact relative_order_before_swap trace t x y pair
  · simp only [sidePosition, ↓reduceIte, Fin.rev_lt_rev]
    apply relative_order_before_swap trace t y x
    rwa [Finset.pair_comm y x]

theorem earlier_rank_stays_confined (trace : AllowableHalfPeriod30) (side : Bool)
    (limit : Fin 436) (x y : Fin 30)
    (ordered : sidePosition trace side x 0 < sidePosition trace side y 0)
    (hy : ConfinedOn30 trace side y limit)
    (noEarlier : ∀ t : Fin 435, t.val < limit.val → ¬ ConfinedSwap30 trace t) :
    ConfinedOn30 trace side x limit ∧
      sidePosition trace side x limit < sidePosition trace side y limit := by
  have go (j : Fin 436) : j ≤ limit → ConfinedOn30 trace side x j ∧
      sidePosition trace side x j < sidePosition trace side y j := by
    induction j using Fin.induction with
    | zero =>
      intro zeroLe
      refine ⟨?_, ordered⟩
      intro i atZero
      have eq : i = 0 := le_antisymm atZero (Fin.zero_le _)
      rw [eq]
      exact lt_trans ordered (hy 0 zeroLe)
    | succ t ih =>
      intro le
      have earlier : t.castSucc ≤ limit := (show t.castSucc ≤ t.succ from Nat.le_succ _).trans le
      have before := ih earlier
      have off : trace.swappedPair t ≠ {x, y} := by
        intro pair
        have stepBefore : t.val < limit.val := by
          change t.val + 1 ≤ limit.val at le
          omega
        exact noEarlier t stepBefore (confined_pair trace t side pair before.1
          (fun j h => hy j (h.trans earlier)))
      have newOrder := (side_relative_unchanged trace side t x y off).mpr before.2
      refine ⟨?_, newOrder⟩
      intro i hi
      by_cases old : i ≤ t.castSucc
      · exact before.1 i old
      · have eq : i = t.succ := Fin.ext (by
          change i.val ≤ t.val + 1 at hi
          change ¬ i.val ≤ t.val at old
          change i.val = t.val + 1
          omega)
        rw [eq]
        exact lt_trans newOrder (hy t.succ le)
  exact go limit le_rfl

private def nearEndpoint (trace : AllowableHalfPeriod30) (side : Bool) (t : Fin 435) : Fin 30 :=
  swapEndpoint trace t side

private def farEndpoint (trace : AllowableHalfPeriod30) (side : Bool) (t : Fin 435) : Fin 30 :=
  swapEndpoint trace t (!side)

private theorem near_far_gap (trace : AllowableHalfPeriod30) (side : Bool) (t : Fin 435) :
    (sidePosition trace side (nearEndpoint trace side t) t.castSucc).val + 1 =
      (sidePosition trace side (farEndpoint trace side t) t.castSucc).val := by
  cases side
  · simp [nearEndpoint, farEndpoint, sidePosition, swapEndpoint, position]
  · simp only [nearEndpoint, farEndpoint, sidePosition, swapEndpoint, position, Bool.not_true,
      Bool.false_eq_true, ite_false, ite_true, Equiv.symm_apply_apply, Fin.rev_succ,
      Fin.rev_castSucc, Fin.val_castSucc, Fin.val_succ]

private theorem near_far_pair (trace : AllowableHalfPeriod30) (side : Bool) (t : Fin 435) :
    trace.swappedPair t = {nearEndpoint trace side t, farEndpoint trace side t} := by
  cases side
  · rfl
  · exact Finset.pair_comm _ _

private theorem confined_depth (trace : AllowableHalfPeriod30) (t : Fin 435)
    (confined : ConfinedSwap30 trace t) : gateSmallerSide (trace.gate t) < 10 := by
  obtain ⟨side, h₁, h₂⟩ := confined
  have h := h₁ t.castSucc le_rfl
  unfold gateSmallerSide
  rw [min_lt_iff]
  cases side
  · left
    simpa [sidePosition, position, swapEndpoint] using h
  · right
    simp only [sidePosition, ↓reduceIte, position, swapEndpoint, Bool.false_eq_true,
      Equiv.symm_apply_apply, Fin.rev_castSucc, Fin.val_succ, Fin.val_rev] at h
    have := (trace.gate t).isLt
    omega

private theorem earliest_confined_initial_pair (trace : AllowableHalfPeriod30) (t : Fin 435)
    (confined : ConfinedSwap30 trace t)
    (noEarlier : ∀ j : Fin 435, j < t → ¬ ConfinedSwap30 trace j) :
    ∃ (g : Fin 29) (side : Bool), gateSmallerSide g < 10 ∧
      trace.swappedPair t = {trace.order 0 g.castSucc, trace.order 0 g.succ} ∧
      ConfinedOn30 trace side (trace.order 0 g.castSucc) t.castSucc ∧
      ConfinedOn30 trace side (trace.order 0 g.succ) t.castSucc := by
  obtain ⟨side, left, right⟩ := confined
  let x := nearEndpoint trace side t
  let y := farEndpoint trace side t
  have hx : ConfinedOn30 trace side x t.castSucc := by cases side <;> assumption
  have hy : ConfinedOn30 trace side y t.castSucc := by cases side <;> assumption
  have pair : trace.swappedPair t = {x, y} := near_far_pair trace side t
  have adjacent := near_far_gap trace side t
  change (sidePosition trace side x t.castSucc).val + 1 =
    (sidePosition trace side y t.castSucc).val at adjacent
  have now : sidePosition trace side x t.castSucc < sidePosition trace side y t.castSucc := by
    change (sidePosition trace side x t.castSucc).val < (sidePosition trace side y t.castSucc).val
    omega
  have start := (side_relative_before_swap trace side t x y pair).mp now
  have gap : (sidePosition trace side x 0).val + 1 = (sidePosition trace side y 0).val := by
    by_contra! notAdjacent
    have bound := (sidePosition trace side y 0).isLt
    have start' : (sidePosition trace side x 0).val < (sidePosition trace side y 0).val := start
    let i : Fin 30 := ⟨(sidePosition trace side x 0).val + 1, by omega⟩
    let z := trace.order 0 (if side then i.rev else i)
    have atStart : sidePosition trace side z 0 = i := by cases side <;> simp [z, sidePosition, position]
    have betweenX : sidePosition trace side x 0 < sidePosition trace side z 0 := by
      rw [atStart]
      exact Nat.lt_succ_self _
    have betweenY : sidePosition trace side z 0 < sidePosition trace side y 0 := by
      rw [atStart]
      change (sidePosition trace side x 0).val + 1 < (sidePosition trace side y 0).val
      omega
    have rightGap := earlier_rank_stays_confined trace side t.castSucc z y betweenY hy noEarlier
    have leftGap := earlier_rank_stays_confined trace side t.castSucc x z betweenX rightGap.1 noEarlier
    have lr : (sidePosition trace side x t.castSucc).val < (sidePosition trace side z t.castSucc).val := leftGap.2
    have rr : (sidePosition trace side z t.castSucc).val < (sidePosition trace side y t.castSucc).val := rightGap.2
    omega
  have firstRank : (sidePosition trace side x 0).val < 10 := hx 0 (Fin.zero_le _)
  have secondRank : (sidePosition trace side y 0).val < 10 := hy 0 (Fin.zero_le _)
  cases side
  · change (trace.position x 0).val + 1 = (trace.position y 0).val at gap
    change (trace.position x 0).val < 10 at firstRank
    let g : Fin 29 := ⟨(trace.position x 0).val, by omega⟩
    have xAt : trace.order 0 g.castSucc = x := by
      have eq : g.castSucc = trace.position x 0 := Fin.ext rfl
      rw [eq]
      exact Equiv.apply_symm_apply _ _
    have yAt : trace.order 0 g.succ = y := by
      have eq : g.succ = trace.position y 0 := Fin.ext gap
      rw [eq]
      exact Equiv.apply_symm_apply _ _
    refine ⟨g, false, ?_, ?_, ?_, ?_⟩
    · exact (min_le_left _ _).trans_lt firstRank
    · rwa [xAt, yAt]
    · rwa [xAt]
    · rwa [yAt]
  · simp only [sidePosition, ↓reduceIte, Fin.val_rev] at gap secondRank
    have xBound := (trace.position x 0).isLt
    have yBound := (trace.position y 0).isLt
    let g : Fin 29 := ⟨(trace.position y 0).val, by omega⟩
    have yAt : trace.order 0 g.castSucc = y := by
      have eq : g.castSucc = trace.position y 0 := Fin.ext rfl
      rw [eq]
      exact Equiv.apply_symm_apply _ _
    have xAt : trace.order 0 g.succ = x := by
      have eq : g.succ = trace.position x 0 := Fin.ext (by change (trace.position y 0).val + 1 = _; omega)
      rw [eq]
      exact Equiv.apply_symm_apply _ _
    refine ⟨g, true, ?_, ?_, ?_, ?_⟩
    · have h : 28 - g.val < 10 := by dsimp [g]; omega
      exact (min_le_right _ _).trans_lt h
    · rw [xAt, yAt, Finset.pair_comm y x]
      exact pair
    · rwa [yAt]
    · rwa [xAt]

private def delayTime (old : Fin 435) : Equiv.Perm (Fin 435) :=
  (finSuccEquiv' (Fin.last 434)).trans (finSuccEquiv' old).symm

private theorem delayTime_last (old : Fin 435) : delayTime old (Fin.last 434) = old := by
  simp [delayTime, finSuccEquiv'_symm_none]

private theorem delayTime_before (old j : Fin 435) (h : j < old) : delayTime old j = j := by
  let i : Fin 434 := ⟨j.val, by have := old.isLt; change j.val < old.val at h; omega⟩
  have hi : (Fin.last 434).succAbove i = j := by
    rw [Fin.succAbove_last]
    exact Fin.ext rfl
  have below : i.castSucc < old := h
  rw [← hi, delayTime, Equiv.trans_apply, finSuccEquiv'_succAbove, finSuccEquiv'_symm_some,
    Fin.succAbove_of_castSucc_lt _ _ below, Fin.succAbove_last]

private theorem delayTime_after (old j : Fin 435) (h : old ≤ j) (active : j.val + 1 < 435) :
    delayTime old j = ⟨j.val + 1, active⟩ := by
  let i : Fin 434 := ⟨j.val, by omega⟩
  have hi : (Fin.last 434).succAbove i = j := by
    rw [Fin.succAbove_last]
    exact Fin.ext rfl
  have above : old ≤ i.castSucc := h
  calc
    delayTime old j = old.succAbove i := by
      rw [← hi, delayTime, Equiv.trans_apply, finSuccEquiv'_succAbove, finSuccEquiv'_symm_some]
    _ = _ := by rw [Fin.succAbove_of_le_castSucc _ _ above]; exact Fin.ext rfl

private theorem delayed_profiles_ge10 {trace : AllowableHalfPeriod30} {t : Fin 435} {g : Fin 29}
    (D : DelayedSwap trace t g) (oldDepth : gateSmallerSide (trace.gate t) < 10)
    (initialDepth : gateSmallerSide g < 10) (k : ℕ) (high : 10 ≤ k) :
    criticalGateCount D.trace k = criticalGateCount trace k := by
  unfold criticalGateCount
  apply Finset.card_equiv (delayTime t)
  intro j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases before : j < t
  · rw [D.gateBefore j before, delayTime_before t j before]
  · by_cases active : j.val + 1 < 435
    · rw [D.gateAfter j (le_of_not_gt before) active, delayTime_after t j (le_of_not_gt before) active]
    · have last : j = Fin.last 434 := Fin.ext (by
        change j.val = 434
        have := j.isLt
        omega)
      rw [last, delayTime_last, D.gateFinal _ rfl, AllowableHalfPeriod.gateSmallerSide_rev]
      exact iff_of_true (initialDepth.trans_le high) (oldDepth.trans_le high)

private theorem side_rank_disjoint (trace : AllowableHalfPeriod30) (x : Fin 30) (j : Fin 436) :
    ¬ ((sidePosition trace false x j).val < 10 ∧ (sidePosition trace true x j).val < 10) := by
  simp only [sidePosition, Bool.false_eq_true, ↓reduceIte, Fin.val_rev]
  have := (trace.position x j).isLt
  omega

private theorem before_zone_label_swap {trace : AllowableHalfPeriod30} {t : Fin 435} {g : Fin 29}
    (side : Bool) (x : Fin 30) (j : Fin 436) (before : j ≤ t.castSucc)
    (hx : ConfinedOn30 trace side (trace.order 0 g.castSucc) t.castSucc)
    (hy : ConfinedOn30 trace side (trace.order 0 g.succ) t.castSucc)
    (test : Bool) :
    (sidePosition trace test (initialAdjacentLabels trace g x) j).val < 10 ↔
      (sidePosition trace test x j).val < 10 := by
  let a := trace.order 0 g.castSucc
  let b := trace.order 0 g.succ
  have agree : (sidePosition trace test a j).val < 10 ↔ (sidePosition trace test b j).val < 10 := by
    by_cases same : test = side
    · rw [same]
      exact iff_of_true (hx j before) (hy j before)
    · cases side <;> cases test
      · exact (same rfl).elim
      · exact iff_of_false (fun h => side_rank_disjoint trace a j ⟨hx j before, h⟩)
          (fun h => side_rank_disjoint trace b j ⟨hy j before, h⟩)
      · exact iff_of_false (fun h => side_rank_disjoint trace a j ⟨h, hx j before⟩)
          (fun h => side_rank_disjoint trace b j ⟨h, hy j before⟩)
      · exact (same rfl).elim
  change (sidePosition trace test (Equiv.swap a b x) j).val < 10 ↔ _
  by_cases ha : x = a
  · rw [ha, Equiv.swap_apply_left]
    exact agree.symm
  by_cases hb : x = b
  · rw [hb, Equiv.swap_apply_right]
    exact agree
  rw [Equiv.swap_apply_of_ne_of_ne ha hb]

private theorem confined_transferred_after {trace : AllowableHalfPeriod30} {t : Fin 435} {g : Fin 29}
    (D : DelayedSwap trace t g) (side test : Bool) (x : Fin 30) (j : Fin 436)
    (late : t.val ≤ j.val) (preEnd : j.val < 435)
    (hx : ConfinedOn30 trace side (trace.order 0 g.castSucc) t.castSucc)
    (hy : ConfinedOn30 trace side (trace.order 0 g.succ) t.castSucc)
    (confined : ConfinedOn30 D.trace test (initialAdjacentLabels trace g x) j) :
    ConfinedOn30 trace test x ⟨j.val + 1, by omega⟩ := by
  intro i hi
  by_cases before : i ≤ t.castSucc
  · have iLe : i ≤ j := before.trans late
    have h := confined i iLe
    unfold sidePosition position at h
    rw [D.orderBefore i before] at h
    exact (before_zone_label_swap side x i before hx hy test).mp h
  · have larger : t.val < i.val := lt_of_not_ge before
    let previous : Fin 436 := ⟨i.val - 1, by have := i.isLt; omega⟩
    have atTime : (⟨previous.val + 1, by dsimp [previous]; have := i.isLt; omega⟩ : Fin 436) = i :=
      Fin.ext (by dsimp [previous]; omega)
    have after : D.trace.order previous = (trace.order i).trans (initialAdjacentLabels trace g) := by
      rw [D.orderAfter previous (by dsimp [previous]; omega) (by dsimp [previous]; have := i.isLt; omega), atTime]
    have earlier : previous ≤ j := by
      change previous.val ≤ j.val
      change i.val ≤ j.val + 1 at hi
      dsimp [previous]
      omega
    have h := confined previous earlier
    unfold sidePosition position at h
    rw [after, Equiv.symm_trans_apply, Equiv.symm_apply_apply] at h
    exact h

private theorem not_confined_final (trace : AllowableHalfPeriod30) (side : Bool) (x : Fin 30) :
    ¬ ConfinedOn30 trace side x (Fin.last 435) := by
  intro h
  have start := h 0 (Fin.zero_le _)
  have finish := h (Fin.last 435) le_rfl
  have pos : trace.position x (Fin.last 435) = (trace.position x 0).rev := by
    apply (trace.order (Fin.last 435)).symm_apply_eq.mpr
    rw [trace.reversal, Fin.rev_rev]
    exact ((trace.order 0).apply_symm_apply x).symm
  unfold sidePosition at finish
  rw [pos] at finish
  cases side
  · exact side_rank_disjoint trace x 0 ⟨start, finish⟩
  · simp only [↓reduceIte, Fin.rev_rev] at finish
    exact side_rank_disjoint trace x 0 ⟨finish, start⟩

private theorem delayed_confined_to_old {trace : AllowableHalfPeriod30} {t : Fin 435} {g : Fin 29}
    (D : DelayedSwap trace t g) (side : Bool)
    (hx : ConfinedOn30 trace side (trace.order 0 g.castSucc) t.castSucc)
    (hy : ConfinedOn30 trace side (trace.order 0 g.succ) t.castSucc) (j : Fin 435)
    (confined : ConfinedSwap30 D.trace j) : ConfinedSwap30 trace (delayTime t j) ∧ delayTime t j ≠ t := by
  obtain ⟨test, left, right⟩ := confined
  by_cases early : j < t
  · rw [delayTime_before t j early]
    refine ⟨⟨test, ?_, ?_⟩, early.ne⟩
    · intro i hi
      have h := left i hi
      unfold sidePosition position swapEndpoint at h
      rw [D.orderBefore i ((show i.val ≤ j.val from hi).trans early.le),
        D.orderBefore j.castSucc early.le, D.gateBefore j early] at h
      exact h
    · intro i hi
      have h := right i hi
      unfold sidePosition position swapEndpoint at h
      rw [D.orderBefore i ((show i.val ≤ j.val from hi).trans early.le),
        D.orderBefore j.castSucc early.le, D.gateBefore j early] at h
      exact h
  · have late : t ≤ j := le_of_not_gt early
    by_cases active : j.val + 1 < 435
    · let old : Fin 435 := ⟨j.val + 1, active⟩
      have step : delayTime t j = old := delayTime_after t j late active
      have label (r : Bool) : swapEndpoint D.trace j r = initialAdjacentLabels trace g (swapEndpoint trace old r) := by
        unfold swapEndpoint
        rw [D.orderAfter j.castSucc late j.isLt, D.gateAfter j late active]
        rfl
      rw [label false] at left
      rw [label true] at right
      rw [step]
      refine ⟨⟨test,
        confined_transferred_after D side test _ j.castSucc late j.isLt hx hy left,
        confined_transferred_after D side test _ j.castSucc late j.isLt hx hy right⟩, ?_⟩
      intro eq
      have rank := congrArg Fin.val eq
      change j.val + 1 = t.val at rank
      change t.val ≤ j.val at late
      omega
    · let x := (initialAdjacentLabels trace g).symm (swapEndpoint D.trace j false)
      have label : initialAdjacentLabels trace g x = swapEndpoint D.trace j false :=
        Equiv.apply_symm_apply _ _
      rw [← label] at left
      have final := confined_transferred_after D side test x j.castSucc late j.isLt hx hy left
      have eq : (⟨j.castSucc.val + 1, by change j.val + 1 < 436; have := j.isLt; omega⟩ : Fin 436) =
          Fin.last 435 := Fin.ext (by change j.val + 1 = 435; have := j.isLt; omega)
      rw [eq] at final
      exact (not_confined_final trace test x final).elim

noncomputable def confinedSteps30 (trace : AllowableHalfPeriod30) : Finset (Fin 435) := by
  classical
  exact Finset.univ.filter (ConfinedSwap30 trace)

private theorem delayed_confined_decreases {trace : AllowableHalfPeriod30} {t : Fin 435} {g : Fin 29}
    (D : DelayedSwap trace t g) (atOld : ConfinedSwap30 trace t) (side : Bool)
    (hx : ConfinedOn30 trace side (trace.order 0 g.castSucc) t.castSucc)
    (hy : ConfinedOn30 trace side (trace.order 0 g.succ) t.castSucc) :
    (confinedSteps30 D.trace).card < (confinedSteps30 trace).card := by
  classical
  have subset : (confinedSteps30 D.trace).card ≤ ((confinedSteps30 trace).erase t).card := by
    apply Finset.card_le_card_of_injOn (delayTime t) _ (delayTime t).injective.injOn
    intro j hj
    have hit := (Finset.mem_filter.mp hj).2
    obtain ⟨old, other⟩ := delayed_confined_to_old D side hx hy j hit
    exact Finset.mem_erase.mpr ⟨other, Finset.mem_filter.mpr ⟨Finset.mem_univ _, old⟩⟩
  have mem : t ∈ confinedSteps30 trace := Finset.mem_filter.mpr ⟨Finset.mem_univ _, atOld⟩
  rw [Finset.card_erase_of_mem mem] at subset
  have nonzero := Finset.card_pos.mpr ⟨t, mem⟩
  omega

/-- The confined-swap normalization preserves every cumulative count from
gate level 10 onward. This is the 30-label specialization of Proposition 3. -/
theorem exists_unconfined_halfPeriod30 (trace : AllowableHalfPeriod30) :
    ∃ normalized : AllowableHalfPeriod30,
      (∀ k ≥ 10, criticalGateCount normalized k = criticalGateCount trace k) ∧
      ∀ t, ¬ ConfinedSwap30 normalized t := by
  classical
  let candidate (c : ℕ) := ∃ T : AllowableHalfPeriod30,
    (∀ k ≥ 10, criticalGateCount T k = criticalGateCount trace k) ∧ (confinedSteps30 T).card = c
  have existsCandidate : ∃ c, candidate c := ⟨_, trace, fun _ _ => rfl, rfl⟩
  obtain ⟨normalized, profiles, minCard⟩ := Nat.find_spec existsCandidate
  refine ⟨normalized, profiles, fun j hj => ?_⟩
  have nonempty : (confinedSteps30 normalized).Nonempty :=
    ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  let t := (confinedSteps30 normalized).min' nonempty
  have ht : ConfinedSwap30 normalized t :=
    (Finset.mem_filter.mp (Finset.min'_mem _ nonempty)).2
  have earliest (u : Fin 435) (early : u < t) : ¬ ConfinedSwap30 normalized u := by
    intro hu
    exact (not_lt_of_ge (Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩))) early
  obtain ⟨g, side, shallow, pair, hx, hy⟩ := earliest_confined_initial_pair normalized t ht earliest
  obtain ⟨D⟩ := exists_delayedSwap normalized t g pair
  have better : (confinedSteps30 D.trace).card < (confinedSteps30 normalized).card :=
    delayed_confined_decreases D ht side hx hy
  have keep (k : ℕ) (high : 10 ≤ k) : criticalGateCount D.trace k = criticalGateCount trace k :=
    (delayed_profiles_ge10 D (confined_depth normalized t ht) shallow k high).trans (profiles k high)
  have lower := Nat.find_min' existsCandidate (show candidate (confinedSteps30 D.trace).card from
    ⟨D.trace, keep, rfl⟩)
  rw [minCard] at better
  omega

end HalvingLines
