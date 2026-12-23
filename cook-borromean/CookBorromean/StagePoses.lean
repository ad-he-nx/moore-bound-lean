module

public import CookBorromean.StageInvariant
public import Mathlib.Analysis.Normed.Affine.MazurUlam
public import Mathlib.MeasureTheory.Measure.Regular

@[expose] public section

set_option maxHeartbeats 410000
set_option backward.privateInPublic true
set_option backward.isDefEq.respectTransparency true


open Set MeasureTheory
open scoped BigOperators Topology

namespace CookBorromean

noncomputable section

theorem rigid_measurePreserving (g : RigidMotion) : MeasurePreserving g := by
  have h := (measurePreserving_add_right (volume : Measure Space) (g 0)).comp
    g.toRealLinearIsometryEquiv.measurePreserving
  have he : (fun x => g.toRealLinearIsometryEquiv x + g 0) = (g : Space → Space) := by
    funext x
    rw [IsometryEquiv.toRealLinearIsometryEquiv_apply, sub_add_cancel]
  exact he ▸ h

theorem rigid_volume_image (g : RigidMotion) {E : Set Space} (hE : MeasurableSet E) :
    volume (g '' E) = volume E := by
  have he : g '' E = g.symm ⁻¹' E := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
    · exact fun h => ⟨g.symm x, h, g.apply_symm_apply x⟩
  rw [he]
  exact (rigid_measurePreserving g.symm).measure_preimage hE.nullMeasurableSet

namespace Blocking

abbrev Parameters := (Fin 3 → Space) × Space

private def columnMap (c : Fin 3 → Space) : Space →ₗ[ℝ] Space :=
  ∑ i, (EuclideanSpace.projₗ i).smulRight (c i)

private theorem columnMap_apply (c : Fin 3 → Space) (x : Space) :
    columnMap c x = ∑ i, x i • c i := by simp [columnMap, LinearMap.sum_apply]

private theorem columnMap_basis (c : Fin 3 → Space) (i : Fin 3) :
    columnMap c (EuclideanSpace.single i 1) = c i := by
  rw [columnMap_apply]
  simp [PiLp.single_apply]

def evaluate (θ : Parameters) (x : Space) : Space := columnMap θ.1 x + θ.2

theorem evaluate_zero (θ : Parameters) : evaluate θ 0 = θ.2 := by
  simp [evaluate]

theorem evaluate_continuous : Continuous (fun p : Parameters × Space => evaluate p.1 p.2) := by
  simp only [evaluate, columnMap_apply]
  refine (continuous_finset_sum _ fun i _ => ?_).add continuous_fst.snd
  exact ((continuous_coordinate i).comp continuous_snd).smul ((continuous_apply i).comp continuous_fst.fst)

theorem continuous_evaluation {X : Type} [TopologicalSpace X]
    (a : X → Parameters) (x : X → Space) (ha : Continuous a) (hx : Continuous x) :
    Continuous (fun t => evaluate (a t) (x t)) := by
  simp only [evaluate, columnMap_apply]
  refine (continuous_finsetSum _ fun i _ => ?_).add ha.snd
  exact ((continuous_coordinate i).comp hx).smul ((continuous_apply i).comp ha.fst)

def rigidParameters : Set Parameters := {θ | ∀ x, ‖columnMap θ.1 x‖ = ‖x‖}

theorem rigidParameters_closed : IsClosed rigidParameters := by
  have he : rigidParameters = ⋂ x : Space, {θ | ‖columnMap θ.1 x‖ = ‖x‖} := by
    ext θ
    simp [rigidParameters]
  rw [he]
  refine isClosed_iInter fun x => isClosed_eq ?_ continuous_const
  simp only [columnMap_apply]
  apply Continuous.norm
  apply continuous_finsetSum
  intro i _
  have hi : Continuous (fun t : Parameters => t.1 i) := by fun_prop
  exact hi.const_smul (x i)

def parameterIsometry (θ : Parameters) (hθ : θ ∈ rigidParameters) : RigidMotion := by
  let L : Space →ₗᵢ[ℝ] Space := ⟨columnMap θ.1, hθ⟩
  have hs : Function.Surjective L := LinearMap.injective_iff_surjective.mp L.injective
  exact (LinearIsometryEquiv.ofSurjective L hs).toIsometryEquiv.trans (IsometryEquiv.addRight θ.2)

def parametersOf (g : RigidMotion) : Parameters :=
  (fun i => g.toRealLinearIsometryEquiv (EuclideanSpace.single i 1), g 0)

private theorem columnMap_parametersOf (g : RigidMotion) (x : Space) :
    columnMap (parametersOf g).1 x = g.toRealLinearIsometryEquiv x := by
  rw [columnMap_apply]
  have he : (∑ i : Fin 3, x i • EuclideanSpace.single i (1 : ℝ)) = x := by
    simpa only [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using
      (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr x
  change (∑ i : Fin 3, x i • g.toRealLinearIsometryEquiv (EuclideanSpace.single i 1)) = _
  simpa only [map_sum, LinearIsometryEquiv.map_smul] using congrArg g.toRealLinearIsometryEquiv he

theorem parametersOf_rigid (g : RigidMotion) : parametersOf g ∈ rigidParameters := by
  intro x
  rw [columnMap_parametersOf, LinearIsometryEquiv.norm_map]

theorem evaluate_parametersOf (g : RigidMotion) (x : Space) :
    evaluate (parametersOf g) x = g x := by
  rw [evaluate, columnMap_parametersOf, IsometryEquiv.toRealLinearIsometryEquiv_apply]
  exact sub_add_cancel _ _

private def pose (P : EmbeddedCircle) (θ : Parameters) : Pose P :=
  ContinuousMap.curry
    ⟨fun p : Parameters × P.carrier => evaluate p.1 p.2.val,
      continuous_evaluation (X := Parameters × P.carrier) Prod.fst
        (fun p => p.2.val) continuous_fst (by fun_prop)⟩ θ

private theorem pose_continuous (P : EmbeddedCircle) : Continuous (pose P) :=
  ContinuousMap.continuous _

theorem columns_bounded (θ : Parameters) (hθ : θ ∈ rigidParameters) :
    θ.1 ∈ (univ : Set (Fin 3)).pi (fun _ => Metric.closedBall (0 : Space) 1) := by
  intro i _
  have he := hθ (EuclideanSpace.single i (1 : ℝ))
  rw [columnMap_basis] at he
  rw [Metric.mem_closedBall, dist_zero_right, he]
  simp

/-- A close pose enters the compact test family if it sends some permanent
point outside a small-volume open neighborhood of the stage curve. All
remaining poses intersect the permanent set. -/
theorem exists_testFamily_of_admissible {E : Set Space} (hE : IsCompact E)
    (hpos : 0 < volume E) {P : EmbeddedCircle} (hP : Admissible E P) {b : ℝ} :
    ∃ F : TestFamily P b,
      ∀ g : RigidMotion, minSeparation P.carrier (g '' P.carrier) ≤ b →
        (E ∩ g '' E).Nonempty ∨ ∃ f ∈ F.poses, range f = g '' P.carrier := by
  have hvol : volume P.carrier = volume E := hP.volume_eq hE.measurableSet
  have hstrict : volume P.carrier < volume E + volume E := by
    rw [hvol]
    exact ENNReal.lt_add_right hE.measure_lt_top.ne hpos.ne'
  obtain ⟨O, hPO, hO, hμO⟩ := P.carrier.exists_isOpen_lt_of_lt _ hstrict
  obtain ⟨R, hR⟩ := P.compact_carrier.isBounded.exists_norm_le
  letI : CompactSpace E := isCompact_iff_compactSpace.mp hE
  let Y := Parameters × (P.carrier × (P.carrier × E))
  let B : Set Parameters := ((univ : Set (Fin 3)).pi (fun _ => Metric.closedBall (0 : Space) 1)) ×ˢ
    Metric.closedBall 0 (2 * R + b)
  let W : Set Y := {w | w.1 ∈ rigidParameters ∧
    dist (w.2.1 : Space) (evaluate w.1 w.2.2.1.val) ≤ b ∧ evaluate w.1 w.2.2.2.val ∉ O}
  let K : Set Y := (B ×ˢ univ) ∩ W
  have hK : IsCompact K := by
    have hB : IsCompact B := (isCompact_univ_pi (fun _ => isCompact_closedBall _ _)).prod
      (isCompact_closedBall _ _)
    apply (hB.prod isCompact_univ).inter_right
    have hc (r : Y → Space) (hr : Continuous r) :
        Continuous (fun w : Y => evaluate w.1 (r w)) :=
      continuous_evaluation (X := Y) Prod.fst r continuous_fst hr
    exact (rigidParameters_closed.preimage continuous_fst).inter
      ((isClosed_le ((continuous_subtype_val.comp continuous_snd.fst).dist
        (hc _ (continuous_subtype_val.comp continuous_snd.snd.fst))) continuous_const).inter
      (hO.isClosed_compl.preimage (hc _ (continuous_subtype_val.comp continuous_snd.snd.snd))))
  let ψ : Y → Pose P := fun w => pose P w.1
  let F : TestFamily P b := {
    poses := ψ '' K
    compact := hK.image ((pose_continuous P).comp continuous_fst)
    rigid := by
      rintro _ ⟨w, hw, rfl⟩
      exact ⟨parameterIsometry w.1 hw.2.1, fun _ => rfl⟩
    close := by
      rintro _ ⟨w, hw, rfl⟩
      exact (minSeparation_le_dist w.2.1.property (mem_range_self w.2.2.1)).trans hw.2.2.1
    escapes := by
      rintro _ ⟨w, hw, rfl⟩ h
      have hx : evaluate w.1 w.2.2.2.val ∈ range (pose P w.1) :=
        ⟨⟨w.2.2.2.val, hP.contains w.2.2.2.property⟩, rfl⟩
      exact hw.2.2.2 (hPO (h hx)) }
  refine ⟨F, fun g hg => ?_⟩
  by_cases hbad : ∃ e : E, g e.val ∉ O
  · obtain ⟨e, he⟩ := hbad
    obtain ⟨x, hx, y, ⟨z, hz, rfl⟩, hdist⟩ :=
      exists_minSeparation_pair P.compact_carrier (P.compact_carrier.image g.continuous)
        P.nonempty_carrier (P.nonempty_carrier.image g)
    have hdist' : dist x (g z) ≤ b := hdist ▸ hg
    let θ := parametersOf g
    have hθ : θ ∈ rigidParameters := parametersOf_rigid g
    have hshift : ‖g 0‖ ≤ 2 * R + b := by
      have h₁ := dist_triangle (g 0) (g z) 0
      have h₂ := dist_triangle (g z) x 0
      simp only [g.dist_eq, dist_zero_right, dist_zero_left] at h₁ h₂
      rw [dist_comm (g z) x] at h₂
      linarith [hR x hx, hR z hz]
    let w : Y := (θ, ⟨x, hx⟩, ⟨z, hz⟩, e)
    have hw : w ∈ K := by
      refine ⟨⟨⟨columns_bounded θ hθ, ?_⟩, mem_univ _⟩, hθ, ?_, ?_⟩
      · simpa only [Metric.mem_closedBall, dist_zero_right] using! hshift
      · change dist x (evaluate (parametersOf g) z) ≤ b
        simpa only [evaluate_parametersOf] using hdist'
      · change evaluate (parametersOf g) e.val ∉ O
        simpa only [evaluate_parametersOf] using he
    refine Or.inr ⟨ψ w, ⟨w, hw, rfl⟩, ?_⟩
    have heval (x : P.carrier) : ψ w x = g x.val := evaluate_parametersOf g x.val
    ext y
    exact ⟨fun ⟨x, hx⟩ => ⟨x.val, x.property, (heval x).symm.trans hx⟩,
      fun ⟨x, hx, hxy⟩ => ⟨⟨x, hx⟩, (heval ⟨x, hx⟩).trans hxy⟩⟩
  · refine Or.inl ?_
    by_contra hn
    have hdisj : Disjoint E (g '' E) := disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hn)
    have hsub : E ∪ g '' E ⊆ O := union_subset (hP.contains.trans hPO) (by
      rintro _ ⟨x, hx, rfl⟩
      by_contra h
      exact hbad ⟨⟨x, hx⟩, h⟩)
    have hμ := measure_mono (μ := (volume : Measure Space)) hsub
    rw [measure_union' hdisj hE.measurableSet, rigid_volume_image g hE.measurableSet] at hμ
    exact (not_le_of_gt hμO) hμ

/-- The stage construction supplies the pose family and the stage preservation proof to the
one-step construction. -/
theorem exists_admissible_candidates {E : Set Space} (hE : IsCompact E)
    (hpos : 0 < volume E) {P : EmbeddedCircle} (hP : Admissible E P) {b : ℝ} (hb : 0 < b) :
    Nonempty (Iteration.StepCandidates P E (Admissible E) 32 b) := by
  obtain ⟨F, hf⟩ := exists_testFamily_of_admissible hE hpos hP (b := b)
  exact exists_stepCandidates_of_stage F hb hP.tame hE.isClosed hP.contains hP.dense hP.polygonal
    (fun h C hfix => hP.move h C hfix) hf

end Blocking
end
end CookBorromean
