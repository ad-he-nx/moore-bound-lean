module

public import CookBorromean.Blocking
public import CookBorromean.DetourAssembly
public import CookBorromean.DisjointRoutes
public import CookBorromean.TowerStages

@[expose] public section

set_option backward.isDefEq.respectTransparency false


open Filter Set
open scoped Topology

namespace CookBorromean

noncomputable section

/-- Relative PL approximants and their uniform limits inside a first-level cell. -/
structure CellMatching (Q : Set Space) where
  stage : ℕ → Space ≃ₜ Space
  affine : ∀ m, Blocking.AffineCover (stage m)
  fixes : ∀ m x, x ∉ Q → stage m x = x
  limit : Space ≃ₜ Space
  forward : TendstoUniformly (fun m x => stage m x) limit atTop
  inverse : TendstoUniformly (fun m x => (stage m).symm x) limit.symm atTop

/-- The limit of the finite matchings, retaining stabilization on every open
complement of a model level. -/
theorem TowerMatching.Aligned.exists_cellMatching_stabilizes (T : TowerMatching.Aligned) (Q : Set Space)
    (H₀ : T.FiniteStage 0) (localMatch : ∀ n (H : T.FiniteStage n) i, T.ParentMove n H i)
    (hV : ∀ i, interior (T.target 0 i) ⊆ Q)
    (h₀ : ∀ x, x ∉ Q → H₀.homeo x = x) :
    ∃ M : CellMatching Q,
      M.limit '' (⋂ n, ⋃ i, T.model n i) = (⋂ n, ⋃ i, T.target n i) ∧
      ∀ n, EqOn (M.stage n) M.limit (⋃ i, T.model n i)ᶜ := by
  obtain ⟨H, _, _, hf, hi, he, hs⟩ := (T.stages H₀ localMatch).exists_limit
  exact ⟨{
    stage := (T.stages H₀ localMatch).stage
    affine := T.stages_affine H₀ localMatch
    fixes := T.stages_fix_outside H₀ localMatch hV h₀
    limit := H
    forward := hf
    inverse := hi
  }, he, fun n => hs n n le_rfl⟩

/-- Specialize the limit of the tower construction to the common root region. -/
theorem TowerMatching.Aligned.exists_cellMatching (T : TowerMatching.Aligned) (Q : Set Space)
    (H₀ : T.FiniteStage 0) (localMatch : ∀ n (H : T.FiniteStage n) i, T.ParentMove n H i)
    (hV : ∀ i, interior (T.target 0 i) ⊆ Q)
    (h₀ : ∀ x, x ∉ Q → H₀.homeo x = x) :
    ∃ M : CellMatching Q, M.limit '' (⋂ n, ⋃ i, T.model n i) = ⋂ n, ⋃ i, T.target n i := by
  obtain ⟨M, he, _⟩ := T.exists_cellMatching_stabilizes Q H₀ localMatch hV h₀
  exact ⟨M, he⟩

def RoutedChart.install {P : EmbeddedCircle} {V Q Z : Set Space} {r : ℝ}
    (A : RoutedChart P V Q) (M : CellMatching Q)
    (ho : IsOpen V) (hQ : Q ⊆ V) (hQP : Disjoint Q P.carrier) (hZ : Disjoint V Z)
    (hd : ∀ x ∈ V, ∀ y ∈ V, dist x y ≤ r)
    (hn : ∀ x ∈ V, ∃ y ∈ P.carrier, dist x y ≤ r) : AttachmentChart P Z r where
  neighborhood := V
  open_neighborhood := ho
  avoids := hZ
  diameter := hd
  near := hn
  coord := A.homeo
  coordPL := A.affine
  coordUC := A.uniform
  coordSymmUC := A.uniformSymm
  contains_box := A.boxInside
  transverse := A.transverse
  matching := M.stage
  matchingPL := M.affine
  matchingFixesCurve m x hx := M.fixes m x (fun h => disjoint_left.mp hQP h hx)
  matchingFixesOutside m x hx := M.fixes m x (fun h => hx (hQ h))
  limit := M.limit
  forward := M.forward
  inverse := M.inverse

namespace DetourAssembly.Family

open Blocking

variable {P : EmbeddedCircle} {Z : Set Space} {b : ℝ} {tests : Set (Set Space)}

/-- The matched chart axes cover the blocking set if they cover its pieces
in all first-level cells. -/
theorem blocking_subset_limitSet (T : BlockingTower (P := P) (b := b) tests) (A : Family P Z (32 * b))
    (hmatch : ∀ Q : ↥(T.raw 0), T.blockingSet ∩ T.cell 0 Q ⊆ A.limitSet) :
    T.blockingSet ⊆ A.limitSet := by
  intro x hx
  have h : x ∈ ⋂ n, ⋃ Q, T.cell n Q := T.intersection ▸ hx
  obtain ⟨Q, hQ⟩ := mem_iUnion.mp (mem_iInter.mp h 0)
  exact hmatch Q ⟨hx, hQ⟩

theorem limitSet_hits_tests (T : BlockingTower (P := P) (b := b) tests) (A : Family P Z (32 * b))
    (hmatch : ∀ Q : ↥(T.raw 0), T.blockingSet ∩ T.cell 0 Q ⊆ A.limitSet) :
    ∀ f ∈ tests, (A.limitSet ∩ f).Nonempty := by
  intro f hf
  obtain ⟨x, hx, hxf⟩ := T.hits f hf
  exact ⟨x, A.blocking_subset_limitSet T hmatch hx, hxf⟩

/-- The tested curves all come within the same vanishing error of the perturbed carrier. -/
theorem eventually_test_separation (T : BlockingTower (P := P) (b := b) tests) (A : Family P Z (32 * b))
    (hmatch : ∀ Q : ↥(T.raw 0), T.blockingSet ∩ T.cell 0 Q ⊆ A.limitSet)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop, ∀ f ∈ tests,
      minSeparation (P.move (A.move m)).carrier f ≤ ε := by
  filter_upwards [A.eventually_estimates ε hε] with m hm f hf
  obtain ⟨x, hx, hxf⟩ := A.limitSet_hits_tests T hmatch _ hf
  obtain ⟨y, hy, hdist⟩ := hm.2.1 x hx
  exact (minSeparation_le_dist hy hxf).trans (dist_comm x y ▸ hdist)

/-- Assemble the candidate family from the blocking tower. The pose classification
identifies either an intersection of the protected sets or a tested pose. -/
def stepCandidatesForTower (T : BlockingTower (P := P) (b := b) tests) (A : Family P Z (32 * b))
    (hmatch : ∀ Q : ↥(T.raw 0), T.blockingSet ∩ T.cell 0 Q ⊆ A.limitSet)
    (hZ : Z ⊆ P.carrier) {admissible : EmbeddedCircle → Prop}
    (preserve : ∀ h : Space ≃ₜ Space, AffineCover h → EqOn h id Z → admissible (P.move h))
    (classify : ∀ g : RigidMotion, minSeparation P.carrier (g '' P.carrier) ≤ b →
      (Z ∩ g '' Z).Nonempty ∨ g '' P.carrier ∈ tests) :
    Iteration.StepCandidates P Z admissible 32 b :=
  A.stepCandidates hZ preserve fun g hg => by
    rcases classify g hg with hz | hf
    · exact Or.inl hz
    · obtain ⟨x, hx, hxf⟩ := A.limitSet_hits_tests T hmatch _ hf
      exact Or.inr ⟨x, hx, Set.image_mono subset_union_left hxf⟩

end DetourAssembly.Family
end
end CookBorromean
