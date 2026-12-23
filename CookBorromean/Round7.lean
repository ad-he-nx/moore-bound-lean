module

public import CookBorromean.CompanionSamples
public import CookBorromean.StationaryIteration
public import CookBorromean.Round5

@[expose] public section

set_option backward.privateInPublic true
set_option backward.isDefEq.respectTransparency false


/-! Theorem 2, the prescribed-companion construction. -/

open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace CookBorromean

noncomputable section

set_option maxRecDepth 6000
set_option maxHeartbeats 1000000

namespace Blocking

variable {ι : Type*}

private theorem exists_scale_interval [Finite ι] (F : CompanionFamily ι) :
    ∃ a > 0, ∃ A, ∀ j, F.scales j ⊆ Icc a A := by
  let S := insert 1 (⋃ j, F.scales j)
  have hS : IsCompact S := (isCompact_iUnion F.compact_scales).insert 1
  have hne : S.Nonempty := ⟨1, mem_insert _ _⟩
  obtain ⟨a, ha, hmin⟩ := hS.exists_isMinOn hne continuous_id.continuousOn
  obtain ⟨A, _, hmax⟩ := hS.exists_isMaxOn hne continuous_id.continuousOn
  have hapos : 0 < a := by
    rcases mem_insert_iff.mp ha with rfl | ha
    · exact zero_lt_one
    · obtain ⟨j, hj⟩ := mem_iUnion.mp ha
      exact F.pos_scale hj
  exact ⟨a, hapos, A, fun j x hx =>
    ⟨hmin (mem_insert_of_mem _ (mem_iUnion.mpr ⟨j, hx⟩)),
      hmax (mem_insert_of_mem _ (mem_iUnion.mpr ⟨j, hx⟩))⟩⟩

private def nearbyCompanions (F : CompanionFamily ι) (P : EmbeddedCircle) (b : ℝ) :
    Set AngularLoop := ⋃ j, nearby (F.templateAt j) P (F.scales j) b

private theorem nearby_carriers (F : CompanionFamily ι) (P : EmbeddedCircle) (b : ℝ) :
    (fun f : AngularLoop => range f) '' nearbyCompanions F P b =
      {C ∈ F.carriers | minSeparation P.carrier C ≤ b} := by
  ext C
  constructor
  · rintro ⟨f, hf, rfl⟩
    obtain ⟨j, hj⟩ := mem_iUnion.mp hf
    obtain ⟨θ, hθ, r, hr, rfl, hclose⟩ := hj
    exact ⟨⟨j, r, hr, parameterIsometry θ hθ, (angularPose_range _ hθ (F.pos_scale hr)).symm⟩, hclose⟩
  · rintro ⟨⟨j, r, hr, g, rfl⟩, hclose⟩
    let f := angularPose (F.templateAt j) (parametersOf g) r
    have hf : range f = (CompanionFamily.placed g r (F.templateAt j) (F.pos_scale hr)).carrier := by
      rw [CompanionFamily.placed_carrier, image_image, ← range_angleCurve (F.templateAt j), image_image]
      ext x
      constructor
      · rintro ⟨t, rfl⟩
        exact ⟨t.val, t.property, (evaluate_parametersOf _ _).symm⟩
      · rintro ⟨t, ht, rfl⟩
        exact ⟨⟨t, ht⟩, evaluate_parametersOf _ _⟩
    exact ⟨f, mem_iUnion.mpr ⟨j, parametersOf g, parametersOf_rigid g, r, hr, rfl, hf ▸ hclose⟩, hf⟩

private theorem exists_companion_coordinates [Finite ι] (F : CompanionFamily ι) (P : EmbeddedCircle)
    (b : ℝ) (hF : IsCompact (nearbyCompanions F P b)) :
    ∃ D : BoxCoordinates, ∀ f ∈ nearbyCompanions F P b, ∀ i c,
      volume {t : ℝ | ∃ ht : t ∈ AngleInterval, D.chart (f ⟨t, ht⟩) i = c} = 0 := by
  obtain ⟨a, ha, A, hscales⟩ := exists_scale_interval F
  obtain ⟨R, hR, hbound⟩ := angular_bound hF
  obtain ⟨ε, hε, hsmall⟩ := NinePoints.exists_small_coefficients R
  have hQ : ∀ᵐ Q : NinePoints.Coefficients, ∀ (j : Option ι) (i : Fin 3) (g : RigidMotion) (r : ℝ),
      r ∈ Icc a A → ∀ c : ℝ,
        volume {t : ℝ | t ∈ AngleInterval ∧
          let x := g (r • angleCurve (F.templateAt j) t)
          x i + NinePoints.perturb Q x = c} = 0 := by
    simp only [ae_all_iff]
    exact fun j i => ae_levels_null (F.templateAt j) ha i
  let S : Set (Fin 3 → ℝ) := Metric.closedBall 0 R
  let B : Set NinePoints.Coefficients := Metric.ball 0 ε
  have hB : 0 < volume B := Metric.isOpen_ball.measure_pos _
    (Metric.nonempty_ball.mpr hε)
  obtain ⟨Q, hQB, hgood⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hB.ne'
    (hQ.filter_mono (ae_restrict_le (s := B)))
  have hQnorm : ‖Q‖ < ε := by simpa only [B, Metric.mem_ball, dist_zero_right] using hQB
  obtain ⟨D, hD⟩ := exists_boxCoordinates (isCompact_closedBall _ _)
    (Metric.nonempty_closedBall.mpr hR.le) (hsmall Q hQnorm)
  refine ⟨D, fun f hf i c => ?_⟩
  obtain ⟨j, hj⟩ := mem_iUnion.mp hf
  obtain ⟨θ, hθ, r, hr, rfl, _⟩ := hj
  let g := parameterIsometry θ hθ
  apply measure_mono_null _ (hgood j i g r (hscales j hr) c)
  rintro t ⟨ht, he⟩
  let x := g (r • angleCurve (F.templateAt j) t)
  have hx : x = angularPose (F.templateAt j) θ r ⟨t, ht⟩ := rfl
  let e := EuclideanSpace.equiv (Fin 3) ℝ
  have hxS : e x ∈ S := by
    rw [Metric.mem_closedBall, dist_zero_right]
    apply (pi_norm_le_iff_of_nonneg hR.le).mpr
    intro k
    exact (PiLp.norm_apply_le x k).trans (hx ▸ hbound _ hf ⟨t, ht⟩)
  refine ⟨ht, ?_⟩
  have he' : D.chart x i = x i + NinePoints.perturb Q x := by
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using hD x hxS i
  exact he'.symm.trans (hx ▸ he)

theorem exists_companion_tower [Finite ι] (F : CompanionFamily ι) (P : EmbeddedCircle) {b : ℝ} (hb : 0 < b)
    (hEscape : ∀ C ∈ F.carriers, ¬ C ⊆ P.carrier) :
    Nonempty (BlockingTower (P := P) (b := b) {C ∈ F.carriers | minSeparation P.carrier C ≤ b}) := by
  let S := nearbyCompanions F P b
  have hS : IsCompact S := isCompact_iUnion fun j =>
    compact_nearby (F.templateAt j) P (F.compact_scales j) b
  obtain ⟨D, hD⟩ := exists_companion_coordinates F P b hS
  have he (f : AngularLoop) (hf : f ∈ S) :
      range f ∈ {C ∈ F.carriers | minSeparation P.carrier C ≤ b} :=
    nearby_carriers F P b ▸ mem_image_of_mem (fun f : AngularLoop => range f) hf
  obtain ⟨B⟩ := exists_boxSamples_of_angular hb hS
    (fun f hf => (he f hf).2) (fun f hf => hEscape _ (he f hf).1) D hD
  have hT := exists_blocking_tower_of_samples B hb
  rwa [nearby_carriers F P b] at hT

end Blocking

theorem Blocking.AffineCover.polygonal_move {P : EmbeddedCircle} {H : Space ≃ₜ Space}
    (hH : Blocking.AffineCover H) (hP : IsPolygonal P) : IsPolygonal (P.move H) := by
  obtain ⟨n, u, v, he⟩ := hP
  rw [IsPolygonal, EmbeddedCircle.carrier_move, he]
  exact hH.image_polygonal u v

private theorem dense_off_finite {P : EmbeddedCircle} (hP : IsPolygonal P)
    {M : Set Space} (hM : M.Finite) : P.carrier ⊆ closure (P.carrier \ M) := by
  intro x hx
  refine mem_closure_iff.mpr fun U hU hxU => ?_
  obtain ⟨a, b, hab, hsub⟩ := polygonal_segments hP U hU ⟨x, hxU, hx⟩
  have hnot : ¬ segment ℝ a b ⊆ M := by
    intro h
    have hi : (Icc (0 : ℝ) 1).Infinite := Set.Icc_infinite (by norm_num)
    apply hi
    refine (hM.preimage (AffineMap.lineMap_injective ℝ hab).injOn).subset ?_
    intro t ht
    apply h
    rw [segment_eq_image_lineMap]
    exact ⟨t, ht, rfl⟩
  obtain ⟨y, hy, hyM⟩ := not_subset.mp hnot
  exact ⟨y, (hsub hy).1, (hsub hy).2, hyM⟩

/-- Theorem 2. A pair of fixed marked points keeps every stage wider than
every test carrier. The radius band is any compact set of positive radii. -/
theorem theorem2_prescribed_companions {ι : Type*} [Finite ι] (F : CompanionFamily ι)
    (P₀ : EmbeddedCircle) (hpoly : IsPolygonal P₀) (M : Finset Space)
    (hM : (M : Set Space) ⊆ P₀.carrier) {p q : Space} (hp : p ∈ M) (hq : q ∈ M)
    (hwide : ∀ j r, r ∈ F.scales j → r * Metric.diam (F.templateAt j).carrier < dist p q)
    {b₀ : ℝ} (hb : 0 < b₀) :
    ∃ H : Space ≃ₜ Space, (∃ R, FixedOutsideBall H R) ∧
      EqOn H id (M : Set Space) ∧
      (∀ C ∈ F.carriers, minSeparation P₀.carrier C ≤ b₀ → ((P₀.move H).carrier ∩ C).Nonempty) ∧
      (∀ C : Finset (Set Space), (∀ c ∈ C, c ∈ F.carriers) →
        Disjoint (P₀.move H).carrier (⋃ c ∈ C, c) →
        Nonempty (Iteration.AvoidingHomotopy (⋃ c ∈ C, c) P₀.toLoop (P₀.move H).toLoop)) := by
  let admissible (P : EmbeddedCircle) := IsPolygonal P ∧ (M : Set Space) ⊆ P.carrier
  let T : Iteration.System (.stationary F.carriers) := {
    initial := P₀
    fixedSet := M
    admissible := admissible
    initial_admissible := ⟨hpoly, hM⟩
    L := 32
    L_pos := by norm_num
    initialScale := b₀
    initialScale_pos := hb
    candidates := fun P b hP hb => by
      have hescape (C : Set Space) (hC : C ∈ F.carriers) : ¬ C ⊆ P.carrier := by
        obtain ⟨j, r, hr, g, rfl⟩ := hC
        intro hsub
        have he := Blocking.embedded_subset_eq hsub
        exact (not_le_of_gt (hwide j r hr)) (CompanionFamily.dist_le_scaled_diam g r _ _
          (he ▸ hP.2 hp) (he ▸ hP.2 hq))
      obtain ⟨B⟩ := Blocking.exists_companion_tower F P hb hescape
      have hclosed : IsClosed (M : Set Space) := M.finite_toSet.isClosed
      have hdense := attachmentPoints_dense_of_locallyPolygonal hclosed
        (dense_off_finite hP.1 M.finite_toSet) (fun x _ => polygonal_local hP.1 x)
      have hTame : IsTame P := ⟨P, Homeomorph.refl Space, hP.1, image_id _⟩
      obtain ⟨A, hmatch⟩ := B.exists_detourFamily hclosed hP.2
        (Blocking.hasPolygonalRepresentative_of_isTame hTame) hdense
      exact ⟨A.stationaryStepCandidates (fun H hH hfix => ⟨hH.polygonal_move hP.1, fun x hx => by
          rw [EmbeddedCircle.carrier_move]
          exact ⟨x, hP.2 hx, hfix hx⟩⟩)
        (fun c hc hn => A.limitSet_hits_tests B hmatch c ⟨hc, hn⟩)⟩ }
  obtain ⟨I⟩ := Iteration.build T
  refine ⟨I.limit, I.bounded_support, I.fixesProtected, ?_, ?_⟩
  · intro C hC hnear
    apply I.stationary_intersects ⟨C, hC⟩ (CompanionFamily.test_compact hC)
      (CompanionFamily.test_nonempty hC) 0
    simpa only [I.curve_zero, I.scale_zero] using hnear
  · intro C hC hD
    exact I.stationary_homotopy C (fun c hc => ⟨hC c hc, CompanionFamily.test_compact (hC c hc),
      CompanionFamily.test_nonempty (hC c hc)⟩) hD

end
end CookBorromean
