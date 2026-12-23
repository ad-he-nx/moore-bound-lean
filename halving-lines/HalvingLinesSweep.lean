module

public import HalvingLinesMiddleGates
public import HalvingLinesRound3
public import Mathlib.Order.Interval.Finset.Fin

@[expose] public section

set_option backward.privateInPublic true


namespace HalvingLines

def gateSmallerSide {n : ℕ} (g : Fin n) : ℕ := min g.val (n - 1 - g.val)

/-- A half-period represents a real configuration when its swaps enumerate the
edges and the smaller gate side agrees with the smaller geometric side. -/
structure SweepRepresentation {n : ℕ} (S : Configuration (n + 1)) (m : ℕ) where
  trace : AllowableHalfPeriod n m
  edgeAt : Fin m ≃ {e : Edge (n + 1) // e ∈ edges (n + 1)}
  endpoints (t : Fin m) :
    ({trace.order t.castSucc (trace.gate t).castSucc,
      trace.order t.castSucc (trace.gate t).succ} : Finset (Fin (n + 1))) =
        {(edgeAt t).val.1, (edgeAt t).val.2}
  rank_agrees (t : Fin m) : smallerSide S (edgeAt t).val = gateSmallerSide (trace.gate t)

abbrev SweepRepresentation30 (S : Configuration 30) := SweepRepresentation S 435
theorem profile_eq_gateCount {n m : ℕ} (S : Configuration (n + 1)) (sweep : SweepRepresentation S m)
    (k : ℕ) : cumulativeEdgeCount S k =
      (Finset.univ.filter fun t : Fin m => gateSmallerSide (sweep.trace.gate t) ≤ k).card := by
  classical
  unfold cumulativeEdgeCount
  symm
  refine Finset.card_bij' (fun t _ => (sweep.edgeAt t).val)
    (fun e h => sweep.edgeAt.symm ⟨e, (Finset.mem_filter.mp h).1⟩) ?_ ?_ ?_ ?_
  · intro t h
    exact Finset.mem_filter.mpr ⟨(sweep.edgeAt t).property,
      by simpa only [sweep.rank_agrees] using (Finset.mem_filter.mp h).2⟩
  · intro e h
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [← sweep.rank_agrees, Equiv.apply_symm_apply]
    exact (Finset.mem_filter.mp h).2
  · intro t _
    exact sweep.edgeAt.symm_apply_apply t
  · intro e h
    exact congrArg Subtype.val (sweep.edgeAt.apply_symm_apply ⟨e, (Finset.mem_filter.mp h).1⟩)

private theorem gate_le13 (g : Fin 29) : gateSmallerSide g ≤ 13 ↔ ¬ g = 14 := by
  revert g
  unfold gateSmallerSide
  decide +kernel

private theorem gate13_not12 (g : Fin 29) :
    gateSmallerSide g ≤ 13 ∧ ¬ gateSmallerSide g ≤ 12 ↔ borderGate g := by
  revert g
  unfold gateSmallerSide borderGate
  decide +kernel

/-- The discrete middle-gate bound transfers to the geometric profile once
an allowable sweep with matching ranks is provided. -/
theorem centerEdgeBalance_of_sweep30 (S : Configuration 30) (sweep : SweepRepresentation30 S) :
    CenterEdgeBalance30 S := by
  classical
  let gates := sweep.trace.gate
  let upto12 := Finset.univ.filter fun t => gateSmallerSide (gates t) ≤ 12
  let upto13 := Finset.univ.filter fun t => gateSmallerSide (gates t) ≤ 13
  have middlePartition : middleGateCount sweep.trace + upto13.card = 435 := by
    have eq : upto13 = (Finset.univ.filter fun t => ¬ gates t = 14) := by
      ext t
      simp [upto13, gate_le13]
    rw [eq, middleGateCount, Finset.card_filter_add_card_filter_not]
    simp
  have borderPartition : upto12.card + borderGateCount sweep.trace = upto13.card := by
    have first : upto13.filter (fun t => gateSmallerSide (gates t) ≤ 12) = upto12 := by
      ext t
      simp only [upto13, upto12, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have second : upto13.filter (fun t => ¬ gateSmallerSide (gates t) ≤ 12) =
        Finset.univ.filter (fun t => borderGate (gates t)) := by
      ext t
      simp only [upto13, Finset.mem_filter, Finset.mem_univ, true_and, gate13_not12]
    rw [borderGateCount, ← second, ← first, Finset.card_filter_add_card_filter_not]
  have h := middleGateCount_le_borderGateCount sweep.trace
  have profile12 : cumulativeEdgeCount S 12 = upto12.card := profile_eq_gateCount S sweep 12
  have profile13 : cumulativeEdgeCount S 13 = upto13.card := profile_eq_gateCount S sweep 13
  unfold CenterEdgeBalance30
  omega

/-- With a rank-matching sweep, the remaining premise for 9,723 is the
published low-index edge bound. -/
theorem crossing_lower_bound_9723_of_sweep30 (S : Configuration 30)
    (general : GeneralPosition S) (low : LowEdgeBounds30 S) (sweep : SweepRepresentation30 S) :
    9723 ≤ crossingCount S :=
  crossing_lower_bound_9723_of_edge_bounds S general low (centerEdgeBalance_of_sweep30 S sweep)

/-- The scalar projection for the sweep by directions `(1,t)`. -/
def sweepProjection (t : ℝ) (p : Point ℝ) : ℝ := p.1 + t * p.2

theorem orientation_eq_projection_difference_at_tie (a b p : Point ℝ) (t : ℝ)
    (tie : sweepProjection t a = sweepProjection t b) :
    orientation a b p = (a.2 - b.2) * (sweepProjection t p - sweepProjection t a) := by
  simp only [orientation, sweepProjection] at tie ⊢
  linear_combination (a.2 - p.2) * tie

/-- At a projection tie, the two strict projection sides are the same two
geometric open sides, possibly in reverse order. -/
theorem smallerSide_eq_projection_sides {n : ℕ} (S : Configuration n) (e : Edge n) (t : ℝ)
    (distinctY : (S e.1).2 ≠ (S e.2).2)
    (tie : sweepProjection t (S e.1) = sweepProjection t (S e.2)) :
    smallerSide S e = min
      ((Finset.univ.filter fun i => sweepProjection t (S i) < sweepProjection t (S e.1)).card)
      ((Finset.univ.filter fun i => sweepProjection t (S e.1) < sweepProjection t (S i)).card) := by
  classical
  let below := Finset.univ.filter fun i => sweepProjection t (S i) < sweepProjection t (S e.1)
  let above := Finset.univ.filter fun i => sweepProjection t (S e.1) < sweepProjection t (S i)
  have det (i : Fin n) := orientation_eq_projection_difference_at_tie (S e.1) (S e.2) (S i) t tie
  have hdy : (S e.1).2 - (S e.2).2 ≠ 0 := sub_ne_zero.mpr distinctY
  rcases lt_or_gt_of_ne hdy with hneg | hpos
  · have hleft : leftSide S e = below := by
      ext i
      simp [leftSide, below, det, mul_pos_iff, hneg, not_lt_of_gt hneg, sub_neg]
    have hright : rightSide S e = above := by
      ext i
      simp [rightSide, above, det, mul_neg_iff, hneg, not_lt_of_gt hneg, sub_pos]
    rw [smallerSide, hleft, hright]
  · have hleft : leftSide S e = above := by
      ext i
      simp [leftSide, above, det, hpos, sub_pos]
    have hright : rightSide S e = below := by
      ext i
      simp [rightSide, below, det, mul_neg_iff, hpos, not_lt_of_gt hpos, sub_neg]
    rw [smallerSide, hleft, hright, min_comm]

/-- A vertical shear preserves all orientation determinants. -/
def verticalShear (q : ℝ) (p : Point ℝ) : Point ℝ := (p.1, p.2 + q * p.1)

theorem orientation_verticalShear (q : ℝ) (a b c : Point ℝ) :
    orientation (verticalShear q a) (verticalShear q b) (verticalShear q c) = orientation a b c := by
  simp only [verticalShear, orientation]
  ring

/-- One can arrange that all projection trajectories have distinct slopes by
a shear, avoiding only finitely many bad parameters. -/
theorem exists_verticalShear_distinctY {n : ℕ} (S : Configuration n) (distinct : Function.Injective S) :
    ∃ q : ℝ, Function.Injective (fun i => (verticalShear q (S i)).2) := by
  classical
  let _ : Infinite ℝ := Infinite.of_injective (fun z : ℤ => (z : ℝ)) Int.cast_injective
  let bad := (Finset.univ : Finset (Fin n × Fin n)).image
    (fun (i, j) => ((S j).2 - (S i).2) / ((S i).1 - (S j).1))
  obtain ⟨q, hq⟩ := Finset.exists_notMem bad
  refine ⟨q, ?_⟩
  intro i j h
  change (S i).2 + q * (S i).1 = (S j).2 + q * (S j).1 at h
  by_cases hx : (S i).1 = (S j).1
  · apply distinct
    exact Prod.ext hx (by rw [hx] at h; linarith only [h])
  · have hquot : q = ((S j).2 - (S i).2) / ((S i).1 - (S j).1) := by
      apply (eq_div_iff (sub_ne_zero.mpr hx)).2
      linear_combination h
    exact (hq (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, hquot.symm⟩)).elim

/-- At a tied projection in sorted order, the smaller geometric side is
exactly the smaller side of the adjacent gate. -/
theorem smallerSide_of_sorted_projection_tie {n : ℕ} (S : Configuration (n + 1))
    (general : GeneralPosition S) (order : Equiv.Perm (Fin (n + 1))) (g : Fin n) (t : ℝ)
    (distinctY : (S (order g.castSucc)).2 ≠ (S (order g.succ)).2)
    (sorted : Monotone (fun i => sweepProjection t (S (order i))))
    (tie : sweepProjection t (S (order g.castSucc)) = sweepProjection t (S (order g.succ))) :
    smallerSide S (order g.castSucc, order g.succ) = gateSmallerSide g := by
  classical
  let f := fun i : Fin (n + 1) => sweepProjection t (S (order i))
  have hgate : g.castSucc < g.succ := by simp [Fin.lt_def]
  have onlyEndpoints (i : Fin (n + 1)) (same : f i = f g.castSucc) :
      i = g.castSucc ∨ i = g.succ := by
    by_contra! h
    apply general.2 (order g.castSucc) (order g.succ) (order i)
      (fun h' => hgate.ne (order.injective h'))
      (fun h' => h.1 (order.injective h').symm)
      (fun h' => h.2 (order.injective h').symm)
    rw [orientation_eq_projection_difference_at_tie _ _ _ _ tie]
    change f i = f g.castSucc at same
    change ((S (order g.castSucc)).2 - (S (order g.succ)).2) * (f i - f g.castSucc) = 0
    simp [same]
  have below (i : Fin (n + 1)) : f i < f g.castSucc ↔ i < g.castSucc := by
    constructor
    · intro hi
      exact lt_of_not_ge (fun h => (not_lt_of_ge (sorted h)) hi)
    · intro hi
      apply lt_of_le_of_ne (sorted hi.le)
      intro eq
      rcases onlyEndpoints i eq with h | h <;> omega
  have above (i : Fin (n + 1)) : f g.castSucc < f i ↔ g.succ < i := by
    have eqTie : f g.castSucc = f g.succ := tie
    constructor
    · intro hi
      rw [eqTie] at hi
      exact lt_of_not_ge (fun h => (not_lt_of_ge (sorted h)) hi)
    · intro hi
      rw [eqTie]
      apply lt_of_le_of_ne (sorted hi.le)
      intro eq
      rcases onlyEndpoints i (eq.symm.trans eqTie.symm) with h | h <;> omega
  have nBelow : ((Finset.univ.filter fun i =>
      sweepProjection t (S i) < sweepProjection t (S (order g.castSucc))).card) = g.val := by
    change _ = g.castSucc.val
    rw [← Fin.card_Iio g.castSucc]
    symm
    apply Finset.card_equiv order
    intro i
    simpa only [Finset.mem_Iio, Finset.mem_filter, Finset.mem_univ, true_and] using (below i).symm
  have nAbove : ((Finset.univ.filter fun i =>
      sweepProjection t (S (order g.castSucc)) < sweepProjection t (S i)).card) = n - 1 - g.val := by
    calc
      _ = (Finset.Ioi g.succ).card := by
        symm
        apply Finset.card_equiv order
        intro i
        simpa only [Finset.mem_Ioi, Finset.mem_filter, Finset.mem_univ, true_and] using (above i).symm
      _ = _ := by rw [Fin.card_Ioi]; simp only [Fin.val_succ]; omega
  rw [smallerSide_eq_projection_sides S (order g.castSucc, order g.succ) t distinctY tie]
  change min ((Finset.univ.filter fun i => _ < sweepProjection t (S (order g.castSucc))).card)
    ((Finset.univ.filter fun i => sweepProjection t (S (order g.castSucc)) < _).card) = _
  rw [nBelow, nAbove, gateSmallerSide]

private theorem smallerSide_swap {n : ℕ} (S : Configuration n) (a b : Fin n) :
    smallerSide S (b, a) = smallerSide S (a, b) := by
  have sign (c : Fin n) : orientation (S b) (S a) (S c) = -orientation (S a) (S b) (S c) := by
    simp only [orientation]
    ring
  have left_eq : leftSide S (b, a) = rightSide S (a, b) := by
    ext c
    simp [leftSide, rightSide, sign]
  have right_eq : rightSide S (b, a) = leftSide S (a, b) := by
    ext c
    simp [leftSide, rightSide, sign]
  simp only [smallerSide, left_eq, right_eq, min_comm]

private def swappedLabels {n m : ℕ} (trace : AllowableHalfPeriod n m) (t : Fin m) : Edge (n + 1) :=
  (trace.order t.castSucc (trace.gate t).castSucc, trace.order t.castSucc (trace.gate t).succ)

private theorem swappedLabels_ne {n m : ℕ} (trace : AllowableHalfPeriod n m) (t : Fin m) :
    (swappedLabels trace t).1 ≠ (swappedLabels trace t).2 := by
  intro h
  have h' := congrArg Fin.val ((trace.order t.castSucc).injective h)
  simp at h'

private def stepEdge {n m : ℕ} (trace : AllowableHalfPeriod n m) (t : Fin m) : {e : Edge (n + 1) // e ∈ edges (n + 1)} := by
  let a := (swappedLabels trace t).1
  let b := (swappedLabels trace t).2
  refine ⟨(min a b, max a b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  change min a b < max a b
  rcases lt_or_gt_of_ne (swappedLabels_ne trace t) with hab | hba
  · rwa [min_eq_left hab.le, max_eq_right hab.le]
  · rwa [min_eq_right hba.le, max_eq_left hba.le]

theorem stepEdge_endpoints {n m : ℕ} (trace : AllowableHalfPeriod n m) (t : Fin m) :
    ({(swappedLabels trace t).1, (swappedLabels trace t).2} : Finset (Fin (n + 1))) =
      {(stepEdge trace t).val.1, (stepEdge trace t).val.2} := by
  let a := (swappedLabels trace t).1
  let b := (swappedLabels trace t).2
  change ({a, b} : Finset (Fin (n + 1))) = {min a b, max a b}
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, max_eq_right hab]
  · rw [min_eq_right hba, max_eq_left hba, Finset.pair_comm]

theorem orderedEdge_unique {n : ℕ} (e f : {e : Edge n // e ∈ edges n})
    (eq : ({e.val.1, e.val.2} : Finset (Fin n)) = {f.val.1, f.val.2}) : e = f := by
  rcases e with ⟨⟨a, b⟩, he⟩
  rcases f with ⟨⟨c, d⟩, hf⟩
  have hab : a < b := (Finset.mem_filter.mp he).2
  have hcd : c < d := (Finset.mem_filter.mp hf).2
  change ({a, b} : Finset (Fin n)) = {c, d} at eq
  have hc : c = a ∨ c = b := by
    have h : c ∈ ({a, b} : Finset (Fin n)) := by rw [eq]; simp
    simpa using h
  have hd : d = a ∨ d = b := by
    have h : d ∈ ({a, b} : Finset (Fin n)) := by rw [eq]; simp
    simpa using h
  rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;> first | rfl | omega

theorem stepEdge_bijective {n m : ℕ} (trace : AllowableHalfPeriod n m) :
    Function.Bijective (stepEdge trace) := by
  constructor
  · intro i j eq
    apply trace.noRepeat
    exact (stepEdge_endpoints trace i).trans (eq ▸ (stepEdge_endpoints trace j).symm)
  · rintro ⟨⟨a, b⟩, he⟩
    have hab : a < b := (Finset.mem_filter.mp he).2
    obtain ⟨t, ht⟩ := trace.eachPair a b hab.ne
    exact ⟨t, orderedEdge_unique _ _ ((stepEdge_endpoints trace t).symm.trans ht)⟩

/-- A projection realization supplies nondecreasing swap times, a sorted order
at that time, and a tie between the two adjacent labels being swapped. -/
structure SortedProjectionHalfPeriod {n : ℕ} (S : Configuration (n + 1)) (m : ℕ) where
  trace : AllowableHalfPeriod n m
  distinctY : Function.Injective (fun i => (S i).2)
  time : Fin m → ℝ
  chronological : Monotone time
  sorted (t : Fin m) : Monotone (fun i => sweepProjection (time t) (S (trace.order t.castSucc i)))
  tie (t : Fin m) :
    sweepProjection (time t) (S (trace.order t.castSucc (trace.gate t).castSucc)) =
      sweepProjection (time t) (S (trace.order t.castSucc (trace.gate t).succ))

abbrev SortedProjectionHalfPeriod30 (S : Configuration 30) := SortedProjectionHalfPeriod S 435

/-- Every sorted projection half-period yields a sweep with matching ranks. -/
noncomputable def sweep_of_sortedProjectionHalfPeriod {n m : ℕ} (S : Configuration (n + 1))
    (general : GeneralPosition S) (sorted : SortedProjectionHalfPeriod S m) : SweepRepresentation S m where
  trace := sorted.trace
  edgeAt := Equiv.ofBijective (stepEdge sorted.trace) (stepEdge_bijective sorted.trace)
  endpoints := stepEdge_endpoints sorted.trace
  rank_agrees t := by
    let a := (swappedLabels sorted.trace t).1
    let b := (swappedLabels sorted.trace t).2
    have h := smallerSide_of_sorted_projection_tie S general (sorted.trace.order t.castSucc)
      (sorted.trace.gate t) (sorted.time t) (fun e => swappedLabels_ne sorted.trace t (sorted.distinctY e))
      (sorted.sorted t) (sorted.tie t)
    change smallerSide S (a, b) = gateSmallerSide (sorted.trace.gate t) at h
    change smallerSide S (min a b, max a b) = gateSmallerSide (sorted.trace.gate t)
    rcases le_total a b with hab | hba
    · rwa [min_eq_left hab, max_eq_right hab]
    · rwa [min_eq_right hba, max_eq_left hba, smallerSide_swap]

theorem generalPosition_verticalShear {n : ℕ} (S : Configuration n)
    (general : GeneralPosition S) (q : ℝ) : GeneralPosition (verticalShear q ∘ S) := by
  constructor
  · intro i j eq
    apply general.1
    have hx := congrArg Prod.fst eq
    have hy := congrArg Prod.snd eq
    change (S i).1 = (S j).1 at hx
    change (S i).2 + q * (S i).1 = (S j).2 + q * (S j).1 at hy
    rw [hx] at hy
    exact Prod.ext hx (by linarith only [hy])
  · intro i j k hij hik hjk
    simpa only [Function.comp_apply, orientation_verticalShear] using general.2 i j k hij hik hjk

theorem smallerSide_verticalShear {n : ℕ} (S : Configuration n) (q : ℝ) (e : Edge n) :
    smallerSide (verticalShear q ∘ S) e = smallerSide S e := by
  have hLeft : leftSide (verticalShear q ∘ S) e = leftSide S e := by
    ext k
    simp [leftSide, orientation_verticalShear]
  have hRight : rightSide (verticalShear q ∘ S) e = rightSide S e := by
    ext k
    simp [rightSide, orientation_verticalShear]
  simp only [smallerSide, hLeft, hRight]

/-- The remaining sweep construction can be restricted to configurations with
pairwise distinct vertical coordinates. -/
def ProjectionRealization30 : Prop :=
  ∀ S : Configuration 30, GeneralPosition S → Function.Injective (fun i => (S i).2) →
    Nonempty (SortedProjectionHalfPeriod30 S)

theorem sweepRepresentation_of_projectionRealization30 (realization : ProjectionRealization30)
    (S : Configuration 30) (general : GeneralPosition S) : Nonempty (SweepRepresentation30 S) := by
  obtain ⟨q, distinct⟩ := exists_verticalShear_distinctY S general.1
  have shearedGP := generalPosition_verticalShear S general q
  obtain ⟨projected⟩ := realization (verticalShear q ∘ S) shearedGP distinct
  let sweep := sweep_of_sortedProjectionHalfPeriod _ shearedGP projected
  exact ⟨⟨sweep.trace, sweep.edgeAt, sweep.endpoints, fun t =>
    (smallerSide_verticalShear S q (sweep.edgeAt t).val).symm.trans (sweep.rank_agrees t)⟩⟩

/-- The baseline 9,723 bound, with precisely the low-edge and projection
realization assumptions exposed as hypotheses. -/
theorem crossing_lower_bound_9723_of_projectionRealization
    (low : ∀ S : Configuration 30, GeneralPosition S → LowEdgeBounds30 S)
    (realization : ProjectionRealization30) (S : Configuration 30) (general : GeneralPosition S) :
    9723 ≤ crossingCount S := by
  obtain ⟨sweep⟩ := sweepRepresentation_of_projectionRealization30 realization S general
  exact crossing_lower_bound_9723_of_sweep30 S general (low S general) sweep

noncomputable def projectionTieTime (a b : Point ℝ) : ℝ := (b.1 - a.1) / (a.2 - b.2)

theorem projection_le_iff_before_tie (a b : Point ℝ) (t : ℝ) (h : b.2 < a.2) :
    sweepProjection t a ≤ sweepProjection t b ↔ t ≤ projectionTieTime a b := by
  simp only [projectionTieTime, sweepProjection, le_div_iff₀ (sub_pos.mpr h)]
  constructor <;> intro hh <;> nlinarith only [hh]

private theorem projection_tie (a b : Point ℝ) (h : b.2 < a.2) :
    sweepProjection (projectionTieTime a b) a = sweepProjection (projectionTieTime a b) b := by
  have hmul := div_mul_cancel₀ (b.1 - a.1) (sub_ne_zero.mpr h.ne.symm)
  simp only [sweepProjection, projectionTieTime]
  nlinarith only [hmul]

/-- If a projection-sorted order still has an adjacent slope inversion, the
least remaining adjacent tie supplies a legal next swap. This also allows
simultaneous ties, since the chosen tied swap preserves the projection order. -/
theorem exists_next_projection_swap {n : ℕ} (S : Configuration (n + 1)) (order : Equiv.Perm (Fin (n + 1)))
    (current : ℝ) (sorted : Monotone (fun i => sweepProjection current (S (order i))))
    (inversion : ∃ g : Fin n, (S (order g.succ)).2 < (S (order g.castSucc)).2) :
    ∃ (g : Fin n) (time : ℝ),
      current ≤ time ∧ (S (order g.succ)).2 < (S (order g.castSucc)).2 ∧
      Monotone (fun i => sweepProjection time (S (order i))) ∧
      sweepProjection time (S (order g.castSucc)) = sweepProjection time (S (order g.succ)) ∧
      Monotone (fun i => sweepProjection time
        (S (order (Equiv.swap g.castSucc g.succ i)))) := by
  classical
  let inv (g : Fin n) := (S (order g.succ)).2 < (S (order g.castSucc)).2
  let event (g : Fin n) := projectionTieTime (S (order g.castSucc)) (S (order g.succ))
  let candidates := (Finset.univ.filter inv).image event
  obtain ⟨i, hi⟩ := inversion
  have nonempty : candidates.Nonempty :=
    ⟨event i, Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩⟩
  obtain ⟨g, hg, minimum⟩ := Finset.mem_image.mp (Finset.min'_mem candidates nonempty)
  have hInv : inv g := (Finset.mem_filter.mp hg).2
  have lo_lt_hi (j : Fin n) : j.castSucc < j.succ := by simp [Fin.lt_def]
  have hcur : current ≤ event g :=
    (projection_le_iff_before_tie _ _ _ hInv).mp (sorted (lo_lt_hi g).le)
  have hsorted : Monotone (fun i => sweepProjection (event g) (S (order i))) := by
    apply Fin.monotone_iff_le_succ.mpr
    intro j
    by_cases hj : inv j
    · apply (projection_le_iff_before_tie _ _ _ hj).mpr
      rw [minimum]
      exact Finset.min'_le _ _
        (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩)
    · have hs := sorted (lo_lt_hi j).le
      have hSlope := le_of_not_gt hj
      have hterm := mul_nonneg (sub_nonneg.mpr hcur) (sub_nonneg.mpr hSlope)
      simp only [sweepProjection] at hs ⊢
      nlinarith only [hs, hterm]
  have htie := projection_tie (S (order g.castSucc)) (S (order g.succ)) hInv
  refine ⟨g, event g, hcur, hInv, hsorted, htie, ?_⟩
  have hfixed (j : Fin (n + 1)) : sweepProjection (event g)
      (S (order (Equiv.swap g.castSucc g.succ j))) = sweepProjection (event g) (S (order j)) := by
    by_cases hlo : j = g.castSucc
    · subst j
      rw [Equiv.swap_apply_left]
      exact htie.symm
    · by_cases hhi : j = g.succ
      · subst j
        rw [Equiv.swap_apply_right]
        exact htie
      · rw [Equiv.swap_apply_of_ne_of_ne hlo hhi]
  simpa only [hfixed] using hsorted

/-- Under the same two premises, P is within three crossings of every
eligible configuration. -/
theorem witnessP_within_three_of_projectionRealization
    (low : ∀ S : Configuration 30, GeneralPosition S → LowEdgeBounds30 S)
    (realization : ProjectionRealization30) (S : Configuration 30) (general : GeneralPosition S) :
    crossingCount witnessP ≤ crossingCount S + 3 := by
  have bound := crossing_lower_bound_9723_of_projectionRealization low realization S general
  rw [witnessP_crossingCount]
  omega

/-- The middle gate in a rank-matching sweep counts precisely the geometric
halving lines of the configuration. -/
theorem halvingCount_eq_middleGateCount (S : Configuration 30) (general : GeneralPosition S)
    (sweep : SweepRepresentation30 S) : halvingCount S = middleGateCount sweep.trace := by
  classical
  have eq : (Finset.univ.filter fun t => gateSmallerSide (sweep.trace.gate t) ≤ 13) =
      (Finset.univ.filter fun t => ¬ sweep.trace.gate t = 14) := by
    ext t
    simp [gate_le13]
  have hgeom := halving_add_cumulative13 S general
  rw [profile_eq_gateCount S sweep 13, eq] at hgeom
  have htrace : middleGateCount sweep.trace +
      (Finset.univ.filter fun t => ¬ sweep.trace.gate t = 14).card = 435 := by
    rw [middleGateCount, Finset.card_filter_add_card_filter_not]
    simp
  omega

end HalvingLines
