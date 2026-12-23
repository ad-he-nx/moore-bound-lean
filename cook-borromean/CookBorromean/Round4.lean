module

public import CookBorromean.RelativeTower
public import CookBorromean.SimultaneousAttachments
public import CookBorromean.LocalPolygonal

@[expose] public section

set_option backward.privateInPublic true
set_option backward.isDefEq.respectTransparency false


open Set

namespace CookBorromean.Blocking

noncomputable section

namespace BlockingTower

variable {P : EmbeddedCircle} {b : ℝ} {tests : Set (Set Space)} (T : BlockingTower (P := P) (b := b) tests)

private def parent (n : ℕ) (i : ↥(T.raw (n + 1))) : ↥(T.raw n) :=
  Classical.choose (T.nested n i)

private theorem parent_contains (n : ℕ) (i : ↥(T.raw (n + 1))) :
    T.cell (n + 1) i ⊆ interior (T.cell n (T.parent n i)) :=
  Classical.choose_spec (T.nested n i)

private def ancestor : ∀ n, ↥(T.raw n) → ↥(T.raw 0)
  | 0, i => i
  | n + 1, i => ancestor n (T.parent n i)

private theorem cell_subset_ancestor (n : ℕ) (i : ↥(T.raw n)) :
    T.cell n i ⊆ T.cell 0 (T.ancestor n i) := by
  induction n with
  | zero => exact Subset.rfl
  | succ n ih => exact ((T.parent_contains n i).trans interior_subset).trans (ih (T.parent n i))

private def collared (n : ℕ) (i : ↥(T.raw n)) : CollaredCube :=
  ⟨T.expanded n i, (T.chart n).symm, T.inverseAffine n⟩

private def rooted (j : ↥(T.raw 0)) : TowerMatching.RootedCells where
  Index n := {i : ↥(T.raw n) // T.ancestor n i = j}
  finite _ := Fintype.ofFinite _
  uniqueRoot := ⟨fun a b => Subtype.ext (a.property.trans b.property.symm)⟩
  root := T.collared 0 j
  cell n i := T.collared n i.val
  root_eq i := by rw [show i.val = j from i.property]
  parent n i := ⟨T.parent n i.val, i.property⟩
  nested n i := T.parent_contains n i.val
  disjoint n _ _ h := T.disjoint n (fun he => h (Subtype.ext he))
  bound n := 6 * T.mesh * Iteration.budget n
  bound_nonneg n := mul_nonneg (by linarith [T.mesh_pos]) (Iteration.budget_pos n).le
  summable := (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  cell_dist n i _ hx _ hy := T.cell_dist n i.val hx hy

private theorem blocking_piece_subset_rooted (j : ↥(T.raw 0)) :
    T.blockingSet ∩ T.cell 0 j ⊆ ⋂ n, ⋃ i, ((T.rooted j).cell n i).carrier := by
  intro x hx
  have he : x ∈ ⋂ n, ⋃ i, T.cell n i := T.intersection ▸ hx.1
  refine mem_iInter.mpr fun n => ?_
  obtain ⟨i, hi⟩ := mem_iUnion.mp (mem_iInter.mp he n)
  have hancestor : T.ancestor n i = j := by
    by_contra h
    exact disjoint_left.mp (T.disjoint 0 h) (T.cell_subset_ancestor n i hi) hx.2
  exact mem_iUnion.mpr ⟨⟨i, hancestor⟩, hi⟩

/-- The part of the blocking set inside a root cell is the image of a subset
of any prescribed nondegenerate interior segment under a relative matching. -/
theorem exists_match_blocking_piece (i : ↥(T.raw 0)) {p q : Space} (hpq : p ≠ q)
    (hseg : segment ℝ p q ⊆ interior (T.cell 0 i)) :
    ∃ M : CellMatching (T.cell 0 i),
      T.blockingSet ∩ T.cell 0 i ⊆ M.limit '' segment ℝ p q := by
  obtain ⟨M, hM⟩ := (T.rooted i).exists_cellMatching_on_segment hpq hseg
  exact ⟨{
    stage := M.stage
    affine := M.affine
    fixes := fun n x hx => M.fixes n x (fun hi => hx (interior_subset hi))
    limit := M.limit
    forward := M.forward
    inverse := M.inverse
  }, (T.blocking_piece_subset_rooted i).trans hM⟩

/-- The chart family and all of its blocking-set matches are constructed from
the collared blocking tower. -/
theorem exists_detourFamily {Z : Set Space} (hZ : IsClosed Z) (hZP : Z ⊆ P.carrier)
    (hpoly : HasPolygonalRepresentative P)
    (hdense : P.carrier ⊆ closure (attachmentPoints P Z)) :
    ∃ A : DetourAssembly.Family P Z (32 * b),
      ∀ i : ↥(T.raw 0), T.blockingSet ∩ T.cell 0 i ⊆ A.limitSet := by
  obtain ⟨V, hVd, hV⟩ := T.exists_attachmentCharts hZ hZP hpoly hdense
  let R (i : ↥(T.raw 0)) := Classical.choice (hV i).2.2.2.2.2
  have hm (i : ↥(T.raw 0)) : ∃ M : CellMatching (T.cell 0 i),
      T.blockingSet ∩ T.cell 0 i ⊆ M.limit '' segment ℝ (R i).start (R i).finish :=
    T.exists_match_blocking_piece i (R i).distinct (fun _ hx => ((R i).straightPart hx).1)
  choose M hM using hm
  let C (i : ↥(T.raw 0)) := (R i).install (M i) (hV i).1 (hV i).2.1
    (T.cell_disjoint_carrier i) (hV i).2.2.1 (hV i).2.2.2.1 (hV i).2.2.2.2.1
  let A : DetourAssembly.Family P Z (32 * b) :=
    ⟨↥(T.raw 0), inferInstance, C, hVd, by linarith [T.mesh_pos, T.mesh_small]⟩
  refine ⟨A, fun i x hx => ?_⟩
  obtain ⟨y, hy, rfl⟩ := hM i hx
  obtain ⟨z, hz, rfl⟩ := ((R i).straightPart hy).2
  exact Or.inr (mem_iUnion.mpr ⟨i, z, hz, rfl⟩)

include T in
/-- The one-step ambient construction. Pose classification and preservation
of the admissibility invariant are the remaining inputs for the iteration. -/
theorem exists_stepCandidates {Z : Set Space} (hZ : IsClosed Z) (hZP : Z ⊆ P.carrier)
    (hpoly : HasPolygonalRepresentative P)
    (hdense : P.carrier ⊆ closure (attachmentPoints P Z))
    {admissible : EmbeddedCircle → Prop}
    (preserve : ∀ h : Space ≃ₜ Space, AffineCover h → EqOn h id Z → admissible (P.move h))
    (classify : ∀ g : RigidMotion, minSeparation P.carrier (g '' P.carrier) ≤ b →
      (Z ∩ g '' Z).Nonempty ∨ g '' P.carrier ∈ tests) :
    Nonempty (Iteration.StepCandidates P Z admissible 32 b) := by
  obtain ⟨A, hA⟩ := T.exists_detourFamily hZ hZP hpoly hdense
  exact ⟨A.stepCandidatesForTower T hA hZP preserve classify⟩

end BlockingTower
theorem hasPolygonalRepresentative_of_isTame {P : EmbeddedCircle} (hP : IsTame P) :
    HasPolygonalRepresentative P := by
  obtain ⟨Q, H, ⟨n, u, v, hp⟩, hQ⟩ := hP
  refine ⟨H.symm, n, u, v, ?_⟩
  rw [← hQ]
  exact (H.symm_image_image Q.carrier).trans hp

/-- Given a compact test family for the close relative poses, the stage
hypotheses yield iteration candidates with the manuscript's constant 32. -/
theorem exists_stepCandidates_of_stage {P : EmbeddedCircle} {Z : Set Space} {b : ℝ}
    (F : TestFamily P b) (hb : 0 < b) (hTame : IsTame P)
    (hZ : IsClosed Z) (hZP : Z ⊆ P.carrier)
    (hdense : P.carrier ⊆ closure (P.carrier \ Z))
    (hpoly : ∀ p ∈ P.carrier \ Z, LocallyPolygonalAt P p)
    {admissible : EmbeddedCircle → Prop}
    (preserve : ∀ h : Space ≃ₜ Space, AffineCover h → EqOn h id Z → admissible (P.move h))
    (classify : ∀ g : RigidMotion, minSeparation P.carrier (g '' P.carrier) ≤ b →
      (Z ∩ g '' Z).Nonempty ∨ ∃ f ∈ F.poses, range f = g '' P.carrier) :
    Nonempty (Iteration.StepCandidates P Z admissible 32 b) := by
  have hreg := attachmentPoints_dense_of_locallyPolygonal hZ hdense hpoly
  obtain ⟨T⟩ := exists_blocking_tower F (hasLocalSegments_of_dense_attachmentPoints hreg) hb
  exact T.exists_stepCandidates hZ hZP (hasPolygonalRepresentative_of_isTame hTame) hreg preserve (fun g hg => (classify g hg).imp_right id)

end
end CookBorromean.Blocking
