module

public import CookBorromean.Iteration
public import CookBorromean.PlacementBasics

@[expose] public section

set_option backward.privateInPublic true
set_option backward.isDefEq.respectTransparency false


/-!
# Clearance and finite-family unlinking

A close relative pose remains close at every subsequent stage. Disjoint
limiting copies therefore have positive clearance at each stage. This
allows a finite sequence of stage homotopies and one straight homotopy
to the limiting placement.
-/

open Filter Set
open scoped Topology

namespace CookBorromean.Iteration

noncomputable section

private theorem disjoint_of_trace_close {A B : Set Space} {f g : Circle → Space} {r : ℝ}
    (hsep : 2 * r < minSeparation A B)
    (hf : ∀ s, ∃ p ∈ A, dist (f s) p ≤ r)
    (hg : ∀ s, ∃ q ∈ B, dist (g s) q ≤ r) : Disjoint (range f) (range g) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨s, hs⟩ ⟨t, ht⟩
  obtain ⟨p, hp, hdp⟩ := hf s
  obtain ⟨q, hq, hdq⟩ := hg t
  rw [hs, dist_comm] at hdp
  rw [ht] at hdq
  linarith [dist_triangle p x q, minSeparation_le_dist hp hq]

private theorem relative_separation (P : EmbeddedCircle) (g h : RigidMotion) :
    minSeparation (g '' P.carrier) (h '' P.carrier) =
      minSeparation P.carrier ((h.trans g.symm) '' P.carrier) := by
  rw [← minSeparation_isometry_image (A := P.carrier) (B := (h.trans g.symm) '' P.carrier) g]
  have he : g '' ((h.trans g.symm) '' P.carrier) = h '' P.carrier := by
    rw [Set.image_image]
    simp
  rw [he]

private theorem placement_disjoint {ι : Type*} (P : EmbeddedCircle) (g : ι → RigidMotion)
    (hD : PairwiseDisjointComponents (rigidPlacement P g)) {i j : ι} (hij : i ≠ j) :
    Disjoint (g i '' P.carrier) (g j '' P.carrier) := by
  rw [← rigidPlacement_range P g i, ← rigidPlacement_range P g j]
  exact hD hij

variable {T : System}

/-- A placement that is close at any stage has intersecting limiting carriers. -/
theorem Result.close_forces_intersection (I : Result T) (n : ℕ) (g : RigidMotion)
    (hnear : minSeparation (I.curve n).carrier (g '' (I.curve n).carrier) ≤ I.scale n) :
    ¬ Disjoint I.limitCurve.carrier (g '' I.limitCurve.carrier) := by
  intro hD
  let gap := minSeparation I.limitCurve.carrier (g '' I.limitCurve.carrier)
  have hgap : 0 < gap := minSeparation_pos_of_disjoint I.limitCurve.compact_carrier
    (I.limitCurve.compact_carrier.image g.continuous) I.limitCurve.nonempty_carrier
    (I.limitCurve.nonempty_carrier.image g) hD
  have hsmall : 0 < gap / 3 := by linarith
  have hprop (m : ℕ) (hm : n ≤ m) :
      minSeparation (I.curve m).carrier (g '' (I.curve m).carrier) ≤ I.scale m := by
    induction m, hm using Nat.le_induction with
    | base => exact hnear
    | succ k hk ih => exact (I.placement k g ih).le
  have hN : ∀ᶠ m in atTop, n ≤ m := eventually_ge_atTop n
  have hScale := I.scale_tendsto.eventually (gt_mem_nhds hsmall)
  have hUniform := Metric.tendstoUniformly_iff.mp I.forward_tendsto (gap / 3) hsmall
  obtain ⟨m, hm, hscale, huniform⟩ := (hN.and (hScale.and hUniform)).exists
  obtain ⟨p, hp, q, hq, hd⟩ := exists_minSeparation_pair (I.curve m).compact_carrier
    ((I.curve m).compact_carrier.image g.continuous) (I.curve m).nonempty_carrier
    ((I.curve m).nonempty_carrier.image g)
  obtain ⟨s, rfl⟩ := hp
  obtain ⟨q', ⟨t, rfl⟩, rfl⟩ := hq
  have ha : dist (I.limitCurve.toLoop s) ((I.curve m).toLoop s) < gap / 3 :=
    huniform (T.initial.toLoop s)
  have hb : dist (g ((I.curve m).toLoop t)) (g (I.limitCurve.toLoop t)) < gap / 3 := by
    rw [g.dist_eq, dist_comm]
    exact huniform (T.initial.toLoop t)
  have hc : dist ((I.curve m).toLoop s) (g ((I.curve m).toLoop t)) ≤ I.scale m :=
    hd.trans_le (hprop m hm)
  have hl : gap ≤ dist (I.limitCurve.toLoop s) (g (I.limitCurve.toLoop t)) :=
    minSeparation_le_dist (mem_range_self s) (mem_image_of_mem _ (mem_range_self t))
  linarith [dist_triangle (I.limitCurve.toLoop s) ((I.curve m).toLoop s) (g (I.limitCurve.toLoop t)),
    dist_triangle ((I.curve m).toLoop s) (g ((I.curve m).toLoop t)) (g (I.limitCurve.toLoop t))]

/-- If two limiting copies are disjoint, the corresponding stage copies
are farther apart than the stage scale, at every stage. -/
theorem Result.stage_pair_clearance (I : Result T) (g h : RigidMotion)
    (hD : Disjoint (g '' I.limitCurve.carrier) (h '' I.limitCurve.carrier)) (n : ℕ) :
    I.scale n < minSeparation (g '' (I.curve n).carrier) (h '' (I.curve n).carrier) := by
  rw [relative_separation]
  by_contra! hnear
  apply I.close_forces_intersection n (h.trans g.symm) hnear
  apply Set.disjoint_left.mpr
  rintro p hp ⟨q, hq, he⟩
  have he' : h q = g p := by
    have e := congrArg g he
    simpa using e
  exact Set.disjoint_left.mp hD (mem_image_of_mem g hp) ⟨q, hq, he'⟩

private theorem stage_disjoint {ι : Type*} (I : Result T) (g : ι → RigidMotion)
    (hD : PairwiseDisjointComponents (rigidPlacement I.limitCurve g)) (n : ℕ) :
    PairwiseDisjointComponents (rigidPlacement (I.curve n) g) := by
  intro i j hij
  have h := placement_disjoint I.limitCurve g hD hij
  change Disjoint (range (rigidPlacement (I.curve n) g i)) (range (rigidPlacement (I.curve n) g j))
  rw [rigidPlacement_range, rigidPlacement_range]
  have hc := I.stage_pair_clearance (g i) (g j) h n
  apply Set.disjoint_left.mpr
  intro x hx hy
  have he := minSeparation_le_dist hx hy
  rw [dist_self] at he
  exact (not_lt_of_ge (he.trans (I.scale_pos n).le)) hc

private def stageLinkHomotopy {ι : Type*} (I : Result T) (g : ι → RigidMotion)
    (hD : PairwiseDisjointComponents (rigidPlacement I.limitCurve g)) (n : ℕ) :
    LinkHomotopy (rigidPlacement (I.curve n) g) (rigidPlacement (I.curve (n + 1)) g) where
  component i := (ContinuousMap.Homotopy.refl (⟨g i, (g i).continuous⟩ : C(Space, Space))).comp
    (I.homotopy n)
  disjointAt t := by
    intro i j hij
    have h := placement_disjoint I.limitCurve g hD hij
    have hc := I.stage_pair_clearance (g i) (g j) h (n + 1)
    have hscale := I.scale_pos (n + 1)
    apply disjoint_of_trace_close (A := g i '' (I.curve (n + 1)).carrier)
      (B := g j '' (I.curve (n + 1)).carrier) (r := I.scale (n + 1) / 3)
    · linarith
    · intro s
      obtain ⟨p, hp, he⟩ := I.trace n t s
      refine ⟨g i p, mem_image_of_mem (g i) hp, ?_⟩
      change dist (g i (I.homotopy n (t, s))) (g i p) ≤ _
      rw [(g i).dist_eq]
      exact he.le
    · intro s
      obtain ⟨p, hp, he⟩ := I.trace n t s
      refine ⟨g j p, mem_image_of_mem (g j) hp, ?_⟩
      change dist (g j (I.homotopy n (t, s))) (g j p) ≤ _
      rw [(g j).dist_eq]
      exact he.le

private def linkToStage {ι : Type*} (I : Result T) (g : ι → RigidMotion)
    (hD : PairwiseDisjointComponents (rigidPlacement I.limitCurve g)) :
    ∀ n, LinkHomotopy (rigidPlacement (I.curve 0) g) (rigidPlacement (I.curve n) g)
  | 0 => LinkHomotopy.refl _ (stage_disjoint I g hD 0)
  | n + 1 => (linkToStage I g hD n).trans (stageLinkHomotopy I g hD n)

private theorem exists_limit_homotopy {ι : Type*} [Finite ι] (I : Result T) (g : ι → RigidMotion)
    (hD : PairwiseDisjointComponents (rigidPlacement I.limitCurve g)) :
    ∃ n, Nonempty (LinkHomotopy (rigidPlacement (I.curve n) g) (rigidPlacement I.limitCurve g)) := by
  let F (n : ℕ) (i : ι) := straightHomotopy (rigidPlacement (I.curve n) g i)
    (rigidPlacement I.limitCurve g i)
  have hEach (i j : ι) : ∀ᶠ n in atTop, i ≠ j → ∀ t : unitInterval,
      Disjoint (range fun s => F n i (t, s)) (range fun s => F n j (t, s)) := by
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h => (h hij).elim
    have h := placement_disjoint I.limitCurve g hD hij
    let A := g i '' I.limitCurve.carrier
    let B := g j '' I.limitCurve.carrier
    let gap := minSeparation A B
    have hgap : 0 < gap := minSeparation_pos_of_disjoint
      (I.limitCurve.compact_carrier.image (g i).continuous)
      (I.limitCurve.compact_carrier.image (g j).continuous)
      (I.limitCurve.nonempty_carrier.image (g i)) (I.limitCurve.nonempty_carrier.image (g j)) h
    have hsmall : 0 < gap / 3 := by linarith
    filter_upwards [Metric.tendstoUniformly_iff.mp I.forward_tendsto (gap / 3) hsmall] with n hn
    intro _ t
    have trace_close (k : ι) (s : Circle) :
        dist (F n k (t, s)) (g k (I.limitCurve.toLoop s)) ≤ gap / 3 := by
      refine (straightHomotopy_dist_target _ _ t s).trans ?_
      rw [rigidPlacement_apply, rigidPlacement_apply, (g k).dist_eq, dist_comm]
      exact (hn (T.initial.toLoop s)).le
    exact disjoint_of_trace_close (A := A) (B := B) (r := gap / 3) (by
      change 2 * (gap / 3) < gap
      linarith)
      (fun s => ⟨_, mem_image_of_mem _ (mem_range_self s), trace_close i s⟩)
      (fun s => ⟨_, mem_image_of_mem _ (mem_range_self s), trace_close j s⟩)
  obtain ⟨n, hn⟩ := (eventually_all.mpr fun i => eventually_all.mpr fun j => hEach i j).exists
  exact ⟨n, ⟨{ component := F n, disjointAt := fun t _ _ hij => hn _ _ hij t }⟩⟩

private theorem initial_homotopic_to_unlink {ι : Type*} (I : Result T) (g : ι → RigidMotion)
    (hlarge : 2 * Metric.diam T.initial.carrier < T.initialScale)
    (hD : PairwiseDisjointComponents (rigidPlacement I.limitCurve g)) :
    LinkHomotopicToUnlink (rigidPlacement T.initial g) := by
  let c (i : ι) := g i (T.initial.toLoop 1)
  let r := T.initialScale / 2
  have hr : 0 < r := half_pos T.initialScale_pos
  let U (i : ι) := roundParam (c i) r
  have hballs : Pairwise fun i j =>
      Disjoint (Metric.closedBall (c i) r) (Metric.closedBall (c j) r) := by
    intro i j hij
    have h := placement_disjoint I.limitCurve g hD hij
    have hsep := I.stage_pair_clearance (g i) (g j) h 0
    rw [I.scale_zero, I.curve_zero] at hsep
    have hc : T.initialScale < dist (c i) (c j) :=
      hsep.trans_le (minSeparation_le_dist
        (mem_image_of_mem _ (mem_range_self (1 : Circle)))
        (mem_image_of_mem _ (mem_range_self (1 : Circle))))
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    have hi : dist (c i) x ≤ r := by rw [dist_comm]; exact hxi
    have hj : dist x (c j) ≤ r := hxj
    have htri := dist_triangle (c i) x (c j)
    dsimp [r] at hi hj
    linarith
  have hinitial (i : ι) (s : Circle) :
      rigidPlacement T.initial g i s ∈ Metric.closedBall (c i) r := by
    change dist (g i (T.initial.toLoop s)) (g i (T.initial.toLoop 1)) ≤ r
    rw [(g i).dist_eq]
    have hdiam := Metric.dist_le_diam_of_mem T.initial.compact_carrier.isBounded
      (mem_range_self s) (mem_range_self (1 : Circle))
    dsimp [r]
    linarith
  refine ⟨U, ⟨c, fun _ => r, fun i =>
    ⟨hr, roundParam_isEmbedding (c i) hr, range_roundParam (c i) hr⟩, hballs⟩, ?_⟩
  refine ⟨{ component := fun i => straightHomotopy _ (U i), disjointAt := ?_ }⟩
  intro t i j hij
  apply Set.disjoint_left.mpr
  rintro x ⟨s, hs⟩ ⟨s', hs'⟩
  have hsi := straightHomotopy_mem_closedBall t s (hinitial i s) (roundParam_mem_closedBall (c i) hr s)
  have hsj := straightHomotopy_mem_closedBall t s' (hinitial j s') (roundParam_mem_closedBall (c j) hr s')
  have hi : x ∈ Metric.closedBall (c i) r := by
    rw [← hs]
    exact hsi
  have hj : x ∈ Metric.closedBall (c j) r := by
    rw [← hs']
    exact hsj
  exact Set.disjoint_left.mp (hballs hij) hi hj

/-- Every finite disjoint rigid placement of the limiting curve is link-homotopic
to an unlink when the initial clearance scale exceeds twice the initial diameter. -/
theorem Result.unlink {ι : Type*} [Finite ι] (I : Result T) (g : ι → RigidMotion)
    (hlarge : 2 * Metric.diam T.initial.carrier < T.initialScale)
    (hD : PairwiseDisjointComponents (rigidPlacement I.limitCurve g)) :
    LinkHomotopicToUnlink (rigidPlacement I.limitCurve g) := by
  obtain ⟨n, ⟨H⟩⟩ := exists_limit_homotopy I g hD
  have H₀ : LinkHomotopy (rigidPlacement T.initial g) (rigidPlacement I.limitCurve g) := by
    simpa only [I.curve_zero] using (linkToStage I g hD n).trans H
  obtain ⟨U, hU, ⟨G⟩⟩ := initial_homotopic_to_unlink I g hlarge hD
  exact ⟨U, hU, ⟨H₀.symm.trans G⟩⟩

/-- Conditional finite-family unlinking, with one ambient limit for all placements. -/
theorem exists_unlinking_limit (T : System)
    (hlarge : 2 * Metric.diam T.initial.carrier < T.initialScale) :
    ∃ I : Result T, ∀ (k : ℕ) (g : Fin k → RigidMotion),
      PairwiseDisjointComponents (rigidPlacement I.limitCurve g) →
        LinkHomotopicToUnlink (rigidPlacement I.limitCurve g) := by
  obtain ⟨I⟩ := build T
  exact ⟨I, fun _ g hD => I.unlink g hlarge hD⟩

end

end CookBorromean.Iteration
