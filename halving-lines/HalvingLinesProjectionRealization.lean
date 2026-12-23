module

public import HalvingLinesSweep
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section

set_option backward.privateInPublic true


namespace HalvingLines

private abbrev ProjectionOrder (n : ℕ) := Equiv.Perm (Fin (n + 1))

private def leftLabel {n : ℕ} (order : ProjectionOrder n) (g : Fin n) : Fin (n + 1) := order g.castSucc
private def rightLabel {n : ℕ} (order : ProjectionOrder n) (g : Fin n) : Fin (n + 1) := order g.succ

private def advanceOrder {n : ℕ} (order : ProjectionOrder n) (g : Fin n) : ProjectionOrder n :=
  (Equiv.swap g.castSucc g.succ).trans order

private theorem labels_distinct {n : ℕ} (order : ProjectionOrder n) (g : Fin n) :
    leftLabel order g ≠ rightLabel order g := by
  intro eq
  have h := congrArg Fin.val (order.injective eq)
  simp at h

private def swappedEdge {n : ℕ} (order : ProjectionOrder n) (g : Fin n) : {e : Edge (n + 1) // e ∈ edges (n + 1)} := by
  let a := leftLabel order g
  let b := rightLabel order g
  refine ⟨(min a b, max a b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  change min a b < max a b
  have distinct : a ≠ b := labels_distinct order g
  rcases lt_or_gt_of_ne distinct with h | h
  · rwa [min_eq_left h.le, max_eq_right h.le]
  · rwa [min_eq_right h.le, max_eq_left h.le]

private theorem swappedEdge_endpoints {n : ℕ} (order : ProjectionOrder n) (g : Fin n) :
    ({(swappedEdge order g).val.1, (swappedEdge order g).val.2} : Finset (Fin (n + 1))) =
      {leftLabel order g, rightLabel order g} := by
  let a := leftLabel order g
  let b := rightLabel order g
  change ({min a b, max a b} : Finset (Fin (n + 1))) = {a, b}
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, Finset.pair_comm]

private theorem swap_positions {n : ℕ} (order : ProjectionOrder n) (g : Fin n) (a b : Fin (n + 1)) :
    (advanceOrder order g).symm a < (advanceOrder order g).symm b ↔
      if ({leftLabel order g, rightLabel order g} : Finset (Fin (n + 1))) = {a, b} then
        order.symm b < order.symm a else order.symm a < order.symm b := by
  have inverse (x : Fin (n + 1)) : (advanceOrder order g).symm x =
      Equiv.swap g.castSucc g.succ (order.symm x) := by
    simp [advanceOrder, Equiv.symm_swap]
  rw [inverse, inverse, adjacent_order]
  have samePair : ({leftLabel order g, rightLabel order g} : Finset (Fin (n + 1))) = {a, b} ↔
      (order.symm a = g.castSucc ∧ order.symm b = g.succ) ∨
        (order.symm a = g.succ ∧ order.symm b = g.castSucc) := by
    rw [unordered_pair_eq (labels_distinct order g)]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl ⟨by simpa [leftLabel] using congrArg order.symm h1.symm,
          by simpa [rightLabel] using congrArg order.symm h2.symm⟩
      · exact Or.inr ⟨by simpa [rightLabel] using congrArg order.symm h2.symm,
          by simpa [leftLabel] using congrArg order.symm h1.symm⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl ⟨by simpa [leftLabel] using (congrArg order h1).symm,
          by simpa [rightLabel] using (congrArg order h2).symm⟩
      · exact Or.inr ⟨by simpa [leftLabel] using (congrArg order h2).symm,
          by simpa [rightLabel] using (congrArg order h1).symm⟩
  simp only [samePair]

private def slopeInversion {n : ℕ} (S : Configuration (n + 1)) (order : ProjectionOrder n) (e : Edge (n + 1)) : Prop :=
  (order.symm e.1 < order.symm e.2 ∧ (S e.2).2 < (S e.1).2) ∨
    (order.symm e.2 < order.symm e.1 ∧ (S e.1).2 < (S e.2).2)

private noncomputable def inversions {n : ℕ} (S : Configuration (n + 1)) (order : ProjectionOrder n) : Finset (Edge (n + 1)) := by
  classical
  exact (edges (n + 1)).filter (slopeInversion S order)

private theorem swapped_mem_inversions {n : ℕ} (S : Configuration (n + 1)) (order : ProjectionOrder n) (g : Fin n)
    (slopes : (S (rightLabel order g)).2 < (S (leftLabel order g)).2) :
    (swappedEdge order g).val ∈ inversions S order := by
  classical
  let a := leftLabel order g
  let b := rightLabel order g
  have before : order.symm a < order.symm b := by simp [a, b, leftLabel, rightLabel, Fin.lt_def]
  apply Finset.mem_filter.mpr
  refine ⟨(swappedEdge order g).property, ?_⟩
  change slopeInversion S order (min a b, max a b)
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h]
    exact Or.inl ⟨before, slopes⟩
  · rw [min_eq_right h, max_eq_left h]
    exact Or.inr ⟨before, slopes⟩

private theorem swapped_not_inversions {n : ℕ} (S : Configuration (n + 1)) (order : ProjectionOrder n) (g : Fin n)
    (slopes : (S (rightLabel order g)).2 < (S (leftLabel order g)).2) :
    (swappedEdge order g).val ∉ inversions S (advanceOrder order g) := by
  classical
  let a := leftLabel order g
  let b := rightLabel order g
  have after : (advanceOrder order g).symm b < (advanceOrder order g).symm a := by
    simp [a, b, leftLabel, rightLabel, advanceOrder, Equiv.symm_swap, Fin.lt_def]
  intro h
  have h := (Finset.mem_filter.mp h).2
  change slopeInversion S (advanceOrder order g) (min a b, max a b) at h
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, max_eq_right hab] at h
    exact h.elim (fun hi => (not_lt_of_gt after) hi.1) (fun hi => (not_lt_of_gt slopes) hi.2)
  · rw [min_eq_right hba, max_eq_left hba] at h
    exact h.elim (fun hi => (not_lt_of_gt slopes) hi.2) (fun hi => (not_lt_of_gt after) hi.1)

/-- A single adjacent slope-inversion swap erases exactly one inverted edge. -/
private theorem inversions_advance {n : ℕ} (S : Configuration (n + 1)) (order : ProjectionOrder n) (g : Fin n)
    (slopes : (S (rightLabel order g)).2 < (S (leftLabel order g)).2) :
    inversions S (advanceOrder order g) = (inversions S order).erase (swappedEdge order g).val := by
  classical
  ext e
  by_cases he : e ∈ edges (n + 1)
  · by_cases eq : e = (swappedEdge order g).val
    · rw [eq]
      simp [swapped_not_inversions S order g slopes]
    · have different : ({leftLabel order g, rightLabel order g} : Finset (Fin (n + 1))) ≠ {e.1, e.2} := by
        intro h
        apply eq
        exact congrArg Subtype.val (orderedEdge_unique ⟨e, he⟩ (swappedEdge order g)
          (h.symm.trans (swappedEdge_endpoints order g).symm))
      have diff' : ({leftLabel order g, rightLabel order g} : Finset (Fin (n + 1))) ≠ {e.2, e.1} := by
        rwa [Finset.pair_comm e.2 e.1]
      have h1 := swap_positions order g e.1 e.2
      have h2 := swap_positions order g e.2 e.1
      rw [ite_eq_right different] at h1
      rw [ite_eq_right diff'] at h2
      simp only [inversions, Finset.mem_erase, Finset.mem_filter, he, true_and,
        slopeInversion, h1, h2]
      exact ⟨fun h => ⟨eq, h⟩, And.right⟩
  · simp [inversions, he]

private theorem inversions_empty_iff {n : ℕ} (S : Configuration (n + 1)) (order : ProjectionOrder n) :
    inversions S order = ∅ ↔ Monotone (fun i => (S (order i)).2) := by
  classical
  constructor
  · intro empty i j h
    by_contra! neg
    have strict : i < j := lt_of_le_of_ne h (fun eq => by subst j; exact (lt_irrefl _) neg)
    let a := order i
    let b := order j
    have hbefore : order.symm a < order.symm b := by simpa [a, b] using strict
    have hne : a ≠ b := fun eq => strict.ne (order.injective eq)
    have hinv : (min a b, max a b) ∈ inversions S order := by
      apply Finset.mem_filter.mpr
      rcases lt_or_gt_of_ne hne with h | h
      · rw [min_eq_left h.le, max_eq_right h.le]
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, Or.inl ⟨hbefore, neg⟩⟩
      · rw [min_eq_right h.le, max_eq_left h.le]
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, Or.inr ⟨hbefore, neg⟩⟩
    simp [empty] at hinv
  · intro monotone
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e he
    rcases (Finset.mem_filter.mp he).2 with ⟨hpos, hslope⟩ | ⟨hpos, hslope⟩
    · exact (not_lt_of_ge (by simpa using monotone hpos.le)) hslope
    · exact (not_lt_of_ge (by simpa using monotone hpos.le)) hslope

private theorem inversions_full_of_descending {n : ℕ} (S : Configuration (n + 1)) (order : ProjectionOrder n)
    (descending : StrictAnti (fun i => (S (order i)).2)) : inversions S order = edges (n + 1) := by
  ext e
  simp only [inversions, Finset.mem_filter, and_iff_left_iff_imp]
  intro he
  have hne : order.symm e.1 ≠ order.symm e.2 := fun eq => (Finset.mem_filter.mp he).2.ne (order.symm.injective eq)
  rcases lt_or_gt_of_ne hne with h | h
  · exact Or.inl ⟨h, by simpa using descending h⟩
  · exact Or.inr ⟨h, by simpa using descending h⟩

private structure ProjectionPath {n : ℕ} (S : Configuration (n + 1)) (m : ℕ) (initial : ProjectionOrder n) (start : ℝ) where
  order : Fin (m + 1) → ProjectionOrder n
  gate : Fin m → Fin n
  time : Fin m → ℝ
  future (t : Fin m) : start ≤ time t
  chronological : Monotone time
  first : order 0 = initial
  sorted (t : Fin m) : Monotone (fun i => sweepProjection (time t) (S (order t.castSucc i)))
  tie (t : Fin m) :
    sweepProjection (time t) (S (leftLabel (order t.castSucc) (gate t))) =
      sweepProjection (time t) (S (rightLabel (order t.castSucc) (gate t)))
  adjacent (t : Fin m) : order t.succ = advanceOrder (order t.castSucc) (gate t)
  active (t : Fin m) : (swappedEdge (order t.castSucc) (gate t)).val ∈ inversions S (order t.castSucc)
  deletes (t : Fin m) : inversions S (order t.succ) =
    (inversions S (order t.castSucc)).erase (swappedEdge (order t.castSucc) (gate t)).val
  terminal : inversions S (order (Fin.last m)) = ∅

private theorem exists_projectionPath {n : ℕ} (S : Configuration (n + 1)) (m : ℕ) (initial : ProjectionOrder n) (current : ℝ)
    (sorted : Monotone (fun i => sweepProjection current (S (initial i))))
    (size : (inversions S initial).card = m) : Nonempty (ProjectionPath S m initial current) := by
  induction m generalizing initial current with
  | zero =>
    exact ⟨{
      order := fun _ => initial
      gate := Fin.elim0
      time := Fin.elim0
      future := fun t => t.elim0
      chronological := fun {t} => t.elim0
      first := rfl
      sorted := fun t => t.elim0
      tie := fun t => t.elim0
      adjacent := fun t => t.elim0
      active := fun t => t.elim0
      deletes := fun t => t.elim0
      terminal := Finset.card_eq_zero.mp size }⟩
  | succ m ih =>
    have inversion : ∃ g : Fin n, (S (initial g.succ)).2 < (S (initial g.castSucc)).2 := by
      by_contra! noInversion
      have slopeSorted : Monotone (fun i => (S (initial i)).2) :=
        Fin.monotone_iff_le_succ.mpr noInversion
      have empty := (inversions_empty_iff S initial).mpr slopeSorted
      simp [empty] at size
    obtain ⟨g, time, forward, slopes, sortedBefore, tie, sortedAfter⟩ :=
      exists_next_projection_swap S initial current sorted inversion
    let next := advanceOrder initial g
    have active := swapped_mem_inversions S initial g slopes
    have deletes : inversions S next = (inversions S initial).erase (swappedEdge initial g).val :=
      inversions_advance S initial g slopes
    have nextSize : (inversions S next).card = m := by
      rw [deletes, Finset.card_erase_of_mem active, size]
      omega
    obtain ⟨tail⟩ := ih next time sortedAfter nextSize
    refine ⟨{
      order := Fin.cases initial tail.order
      gate := Fin.cases g tail.gate
      time := Fin.cases time tail.time
      future := ?_
      chronological := ?_
      first := rfl
      sorted := ?_
      tie := ?_
      adjacent := ?_
      active := ?_
      deletes := ?_
      terminal := ?_ }⟩
    · intro t
      refine Fin.cases ?_ (fun i => ?_) t
      · exact forward
      · exact forward.trans (tail.future i)
    · intro i j
      refine Fin.cases ?_ (fun i => ?_) i
      · refine Fin.cases ?_ (fun j => ?_) j
        · exact fun _ => le_rfl
        · exact fun _ => tail.future j
      · refine Fin.cases ?_ (fun j => ?_) j
        · intro h
          change i.val + 1 ≤ 0 at h
          omega
        · intro h
          change i.val + 1 ≤ j.val + 1 at h
          exact tail.chronological (show i.val ≤ j.val by omega)
    · intro t
      refine Fin.cases ?_ (fun i => ?_) t
      · exact sortedBefore
      · exact tail.sorted i
    · intro t
      refine Fin.cases ?_ (fun i => ?_) t
      · exact tie
      · exact tail.tie i
    · intro t
      refine Fin.cases ?_ (fun i => ?_) t
      · exact tail.first
      · exact tail.adjacent i
    · intro t
      refine Fin.cases ?_ (fun i => ?_) t
      · exact active
      · exact tail.active i
    · intro t
      refine Fin.cases ?_ (fun i => ?_) t
      · change inversions S (tail.order 0) = _
        rw [tail.first]
        exact deletes
      · exact tail.deletes i
    · exact tail.terminal

private theorem exists_initial_projection_order {n : ℕ} (S : Configuration (n + 1))
    (distinctY : Function.Injective (fun i => (S i).2)) :
    ∃ (order : ProjectionOrder n) (time : ℝ),
      StrictAnti (fun i => (S (order i)).2) ∧
      Monotone (fun i => sweepProjection time (S (order i))) := by
  classical
  let order := Tuple.sort (fun i => -(S i).2)
  have sorted : Monotone (fun i => -(S (order i)).2) := Tuple.monotone_sort (fun i => -(S i).2)
  have descending : StrictAnti (fun i => (S (order i)).2) := by
    intro i j h
    have hle : (S (order j)).2 ≤ (S (order i)).2 := neg_le_neg_iff.mp (sorted h.le)
    apply lt_of_le_of_ne hle
    exact fun eq => h.ne (order.injective (distinctY eq.symm))
  let events := insert (0 : ℝ) ((Finset.univ : Finset (Fin n)).image fun g =>
    projectionTieTime (S (leftLabel order g)) (S (rightLabel order g)))
  have nonempty : events.Nonempty := ⟨0, Finset.mem_insert_self _ _⟩
  refine ⟨order, events.min' nonempty, descending, Fin.monotone_iff_le_succ.mpr ?_⟩
  intro g
  have hgate : g.castSucc < g.succ := by simp [Fin.lt_def]
  exact (projection_le_iff_before_tie _ _ _ (descending hgate)).mpr
    (Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨g, Finset.mem_univ _, rfl⟩)))

private theorem path_reversal {n m : ℕ} (S : Configuration (n + 1)) (initial : ProjectionOrder n) {start : ℝ}
    (distinctY : Function.Injective (fun i => (S i).2)) (descending : StrictAnti (fun i => (S (initial i)).2))
    (path : ProjectionPath S m initial start) (i : Fin (n + 1)) :
    path.order (Fin.last m) i = path.order 0 i.rev := by
  let y := fun j : Fin (n + 1) => (S j).2
  let finish := path.order (Fin.last m)
  let reversed := Fin.revPerm.trans initial
  have mono : Monotone (y ∘ finish) := (inversions_empty_iff S _).mp path.terminal
  have revMono : Monotone (y ∘ reversed) := by
    intro i j h
    exact descending.antitone (Fin.rev_anti h)
  have h := congrFun (Tuple.unique_monotone mono revMono) i
  rw [path.first]
  exact distinctY h

private theorem path_swapped_injective {n m : ℕ} (S : Configuration (n + 1)) (initial : ProjectionOrder n) {start : ℝ}
    (path : ProjectionPath S m initial start) :
    Function.Injective (fun t : Fin m => (swappedEdge (path.order t.castSucc) (path.gate t)).val) := by
  have anti : Antitone (fun t => inversions S (path.order t)) := by
    apply Fin.antitone_iff_succ_le.mpr
    intro t
    rw [path.deletes]
    exact Finset.erase_subset _ _
  intro i j eq
  by_contra! different
  have impossible (a b : Fin m) (lt : a < b)
      (same : (swappedEdge (path.order a.castSucc) (path.gate a)).val =
        (swappedEdge (path.order b.castSucc) (path.gate b)).val) : False := by
    have hle : a.succ ≤ b.castSucc := by
      change a.val + 1 ≤ b.val
      exact Nat.succ_le_of_lt lt
    have h := anti hle (path.active b)
    change _ ∈ inversions S (path.order a.succ) at h
    rw [path.deletes a] at h
    exact (Finset.mem_erase.mp h).1 same.symm
  rcases lt_or_gt_of_ne different with h | h
  · exact impossible i j h eq
  · exact impossible j i h eq.symm

/-- A generic projection admits a full allowable half-period. Sorting slopes
by successive projection ties removes one inversion at each step. -/
theorem exists_sortedProjectionHalfPeriod {n m : ℕ} (S : Configuration (n + 1))
    (distinctY : Function.Injective (fun i => (S i).2)) (count : (edges (n + 1)).card = m) :
    Nonempty (SortedProjectionHalfPeriod S m) := by
  classical
  obtain ⟨initial, time, descending, sorted⟩ := exists_initial_projection_order S distinctY
  have size : (inversions S initial).card = m := by
    rw [inversions_full_of_descending S initial descending, count]
  obtain ⟨path⟩ := exists_projectionPath S m initial time sorted size
  let swap (t : Fin m) := swappedEdge (path.order t.castSucc) (path.gate t)
  have injective := path_swapped_injective S initial path
  have covers : (Finset.univ.image fun t : Fin m => (swap t).val) = edges (n + 1) := by
    apply Finset.eq_of_subset_of_card_le
    · intro e he
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp he
      exact (swap t).property
    · rw [Finset.card_image_of_injective _ injective, count, Finset.card_univ, Fintype.card_fin]
  let trace : AllowableHalfPeriod n m := {
    order := path.order
    gate := path.gate
    adjacent := fun t i => congrArg (fun order : ProjectionOrder n => order i) (path.adjacent t)
    reversal := path_reversal S initial distinctY descending path
    noRepeat := by
      intro t u eq
      apply injective
      exact congrArg Subtype.val (orderedEdge_unique (swap t) (swap u)
        ((swappedEdge_endpoints _ _).trans (eq.trans (swappedEdge_endpoints _ _).symm)))
    eachPair := by
      intro a b hab
      have he : (min a b, max a b) ∈ edges (n + 1) := by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        change min a b < max a b
        rcases lt_or_gt_of_ne hab with h | h
        · rwa [min_eq_left h.le, max_eq_right h.le]
        · rwa [min_eq_right h.le, max_eq_left h.le]
      rw [← covers] at he
      obtain ⟨t, _, ht⟩ := Finset.mem_image.mp he
      refine ⟨t, ?_⟩
      have pair := (swappedEdge_endpoints (path.order t.castSucc) (path.gate t)).symm
      change ({leftLabel (path.order t.castSucc) (path.gate t),
        rightLabel (path.order t.castSucc) (path.gate t)} : Finset (Fin (n + 1))) = {a, b}
      rw [pair, ht]
      rcases le_total a b with h | h
      · rw [min_eq_left h, max_eq_right h]
      · rw [min_eq_right h, max_eq_left h, Finset.pair_comm] }
  exact ⟨⟨trace, distinctY, path.time, path.chronological, path.sorted, path.tie⟩⟩

theorem exists_sweepRepresentation {n m : ℕ} (S : Configuration (n + 1))
    (general : GeneralPosition S) (count : (edges (n + 1)).card = m) :
    Nonempty (SweepRepresentation S m) := by
  obtain ⟨q, distinct⟩ := exists_verticalShear_distinctY S general.1
  have shearedGP := generalPosition_verticalShear S general q
  obtain ⟨projected⟩ := exists_sortedProjectionHalfPeriod (verticalShear q ∘ S) distinct count
  let sweep := sweep_of_sortedProjectionHalfPeriod _ shearedGP projected
  exact ⟨⟨sweep.trace, sweep.edgeAt, sweep.endpoints, fun t =>
    (smallerSide_verticalShear S q (sweep.edgeAt t).val).symm.trans (sweep.rank_agrees t)⟩⟩

theorem projectionRealization30_proved : ProjectionRealization30 := by
  intro S _ distinctY
  exact exists_sortedProjectionHalfPeriod S distinctY edges_card30

end HalvingLines
