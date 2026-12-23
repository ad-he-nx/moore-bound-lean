module

public import CookBorromean.Round7
public import CookBorromean.CompanionObstruction

@[expose] public section

set_option backward.isDefEq.respectTransparency false


/-! Corollary 3, including the two-unit-circle specialization. -/

open Set
open scoped Topology

namespace CookBorromean

noncomputable section

set_option maxHeartbeats 1000000

/-- A set is nonplanar if every linear functional constant on it vanishes. -/
def Nonplanar (S : Set Space) : Prop :=
  ∀ (f : Space →ₗ[ℝ] ℝ) (c : ℝ), (∀ x ∈ S, f x = c) → f = 0

def companionPlacement (K A B : EmbeddedCircle) (g : Fin 3 → RigidMotion) : Fin 3 → Loop :=
  fun i => (⟨g i, (g i).continuous⟩ : C(Space, Space)).comp (![K, A, B] i).toLoop

private theorem exists_marked_unknot (R : ℝ) (hR : 0 < R) :
    ∃ P : EmbeddedCircle, IsPolygonal P ∧ IsUnknot P ∧
      (↑(insert 0 (Finset.univ.image fun i : Fin 3 => EuclideanSpace.single i R) : Finset Space) : Set Space) ⊆ P.carrier := by
  classical
  obtain ⟨P, hp, hu⟩ := PolygonalUnknot.exists_polygonal_unknot
  obtain ⟨a, b, hab, hseg⟩ := polygonal_segments hp univ isOpen_univ
    (by rw [univ_inter]; exact P.nonempty_carrier)
  let x (i : Fin 4) := AffineMap.lineMap a b ((i.val : ℝ) / 4)
  let y (i : Fin 4) : Space := Fin.cases 0 (fun j : Fin 3 => EuclideanSpace.single j R) i
  have hx (i : Fin 4) : x i ∈ P.carrier := by
    apply fun h => (hseg h).2
    rw [segment_eq_image_lineMap]
    refine ⟨(i.val : ℝ) / 4, ⟨by positivity, ?_⟩, rfl⟩
    have h := i.isLt
    exact div_le_one_of_le₀ (by exact_mod_cast h.le) (by norm_num)
  have hxi : Function.Injective x := by
    intro i j he
    have h := AffineMap.lineMap_injective ℝ hab he
    apply Fin.ext
    exact_mod_cast (show (i.val : ℝ) = j.val by change (i.val : ℝ) / 4 = (j.val : ℝ) / 4 at h; linarith)
  have hyi : Function.Injective y := by
    have hn (j : Fin 3) : (EuclideanSpace.single j R : Space) ≠ 0 := by
      intro h
      have h' := congrArg (fun x : Space => x j) h
      exact hR.ne' (by simpa [PiLp.single_apply] using h')
    intro i j
    refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j <;> intro h
    · rfl
    · exact (hn b h.symm).elim
    · exact (hn a h).elim
    · by_contra! he
      have he' : a ≠ b := fun hh => he (congrArg Fin.succ hh)
      have hv := congrArg (fun x : Space => x a) h
      exact hR.ne' (by simpa [y, PiLp.single_apply, he', Ne.symm he'] using hv)
  obtain ⟨S, hS⟩ := P.compact_carrier.isBounded.exists_norm_le
  let U := Metric.ball (0 : Space) (max S R + 1)
  have hy (i : Fin 4) : y i ∈ U := by
    rw [Metric.mem_ball, dist_zero_right]
    refine Fin.cases ?_ (fun j => ?_) i
    · change ‖(0 : Space)‖ < max S R + 1
      simp only [norm_zero]
      linarith [le_max_right S R]
    · change ‖(EuclideanSpace.single j R : Space)‖ < max S R + 1
      rw [PiLp.norm_single, Real.norm_eq_abs, abs_of_pos hR]
      linarith [le_max_right S R]
  obtain ⟨H, hH⟩ := exists_finite_relocation (U := U) Metric.isOpen_ball
    ((convex_ball _ _).isConnected ⟨0, Metric.mem_ball_self (by linarith [le_max_right S R])⟩)
    x y (fun i => Metric.mem_ball.mpr (by rw [dist_zero_right]; linarith [hS _ (hx i), le_max_left S R]))
    hy hxi hyi
  have hfixed : FixedOutsideBall H.homeo (max S R + 1) := by
    intro z hz
    apply H.fixes z
    intro h
    have hl := Metric.mem_ball.mp h
    rw [dist_zero_right] at hl
    exact hz.not_ge hl.le
  refine ⟨P.move H.homeo, H.affine.polygonal_move hp, hu.move_of_fixedOutside H.homeo hfixed, ?_⟩
  have hmem (i : Fin 4) : y i ∈ (P.move H.homeo).carrier := by
    rw [EmbeddedCircle.carrier_move]
    exact ⟨x i, hx i, (hH i).apply⟩
  intro z hz
  rcases Finset.mem_insert.mp hz with rfl | hz
  · exact hmem 0
  · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz
    exact hmem j.succ

private theorem marked_nonplanar {S : Set Space} {R : ℝ} (hR : R ≠ 0)
    (h₀ : (0 : Space) ∈ S) (h : ∀ i : Fin 3, EuclideanSpace.single i R ∈ S) :
    Nonplanar S := by
  intro f c hf
  have hc : c = 0 := by simpa using (hf 0 h₀).symm
  have hz (i : Fin 3) : f (EuclideanSpace.single i 1) = 0 := by
    have he : R • (EuclideanSpace.single i 1 : Space) = EuclideanSpace.single i R := by
      ext j
      by_cases hji : j = i <;> simp [PiLp.smul_apply, PiLp.single_apply, hji]
    have hh := hf _ (h i)
    rw [hc, ← he, map_smul, smul_eq_mul] at hh
    exact (mul_eq_zero.mp hh).resolve_left hR
  ext x
  have he := (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr x
  conv_lhs => rw [← he]
  rw [map_sum]
  simp [EuclideanSpace.basisFun_apply, hz]

/-- The construction works for any two embedded companions, including tame unknots. -/
theorem corollary3_prescribed_counterexample (A B : EmbeddedCircle) :
    ∃ K : EmbeddedCircle, IsTame K ∧ IsUnknot K ∧ Nonplanar K.carrier ∧
      ∀ g : Fin 3 → RigidMotion, PairwiseDisjointComponents (companionPlacement K A B g) →
        ¬ Borromean.IsModelPlacement (companionPlacement K A B g) := by
  classical
  let R := max (Metric.diam A.carrier) (Metric.diam B.carrier) + 1
  have hR : 0 < R := add_pos_of_nonneg_of_pos
    (Metric.diam_nonneg.trans (le_max_left (Metric.diam A.carrier) (Metric.diam B.carrier))) zero_lt_one
  let M := insert (0 : Space) (Finset.univ.image fun i : Fin 3 => EuclideanSpace.single i R)
  obtain ⟨P, hpoly, hunknot, hM⟩ := exists_marked_unknot R hR
  let F : CompanionFamily (Fin 2) := ⟨![A, B], ∅, isCompact_empty, by simp⟩
  have hp : (0 : Space) ∈ M := Finset.mem_insert_self _ _
  have hq (i : Fin 3) : EuclideanSpace.single i R ∈ M :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have hwide : ∀ j r, r ∈ F.scales j →
      r * Metric.diam (F.templateAt j).carrier < dist (0 : Space) (EuclideanSpace.single 0 R) := by
    intro j r hr
    rw [dist_zero_left, PiLp.norm_single, Real.norm_eq_abs, abs_of_pos hR]
    cases j with
    | none => exact False.elim hr
    | some j =>
      have he : r = 1 := hr
      subst r
      fin_cases j
      · change 1 * Metric.diam A.carrier < R
        dsimp [R]; linarith [le_max_left (Metric.diam A.carrier) (Metric.diam B.carrier)]
      · change 1 * Metric.diam B.carrier < R
        dsimp [R]; linarith [le_max_right (Metric.diam A.carrier) (Metric.diam B.carrier)]
  let b := Metric.diam P.carrier + 1
  have hb : 0 < b := by dsimp [b]; positivity
  obtain ⟨H, ⟨RH, hRH⟩, hfix, hhit, hhom⟩ :=
    theorem2_prescribed_companions F P hpoly M hM hp (hq 0) hwide hb
  let K := P.move H
  have hMK : (M : Set Space) ⊆ K.carrier := by
    intro x hx
    rw [EmbeddedCircle.carrier_move]
    exact ⟨x, hM hx, hfix hx⟩
  have ht : IsTame P := ⟨P, Homeomorph.refl Space, hpoly, image_id _⟩
  refine ⟨K, ht.move H, hunknot.move_of_fixedOutside H hRH,
    marked_nonplanar hR.ne' (hMK hp) (fun i => hMK (hq i)), fun g hD => ?_⟩
  let L := companionPlacement K A B g
  let A' := (g 1).trans (g 0).symm '' A.carrier
  let B' := (g 2).trans (g 0).symm '' B.carrier
  let C : Finset (Set Space) := {A', B'}
  let U := ⋃ c ∈ C, c
  have hU : U = A' ∪ B' := by simp [U, C]
  have hC (c : Set Space) (hc : c ∈ C) : c ∈ F.carriers := by
    rcases Finset.mem_insert.mp hc with rfl | hc
    · exact F.rigid_template_mem 0 _
    · rw [Finset.mem_singleton.mp hc]
      exact F.rigid_template_mem 1 _
  have hD₁ : Disjoint K.carrier U := by
    apply disjoint_left.mpr
    intro x hx hxU
    rw [hU] at hxU
    rcases hxU with ⟨y, hy, he⟩ | ⟨y, hy, he⟩
    · obtain ⟨s, rfl⟩ := hx
      obtain ⟨t, rfl⟩ := hy
      exact disjoint_left.mp (hD (by decide : (0 : Fin 3) ≠ 1))
        (mem_range_self s) ⟨t, by change g 1 _ = g 0 _; simpa using congrArg (g 0) he⟩
    · obtain ⟨s, rfl⟩ := hx
      obtain ⟨t, rfl⟩ := hy
      exact disjoint_left.mp (hD (by decide : (0 : Fin 3) ≠ 2))
        (mem_range_self s) ⟨t, by change g 2 _ = g 0 _; simpa using congrArg (g 0) he⟩
  obtain ⟨G⟩ := hhom C hC hD₁
  have hball : Disjoint (Metric.closedBall (0 : Space) (Metric.diam P.carrier)) U := by
    apply disjoint_left.mpr
    intro y hy hyU
    obtain ⟨c, hc, hyc⟩ := mem_iUnion₂.mp hyU
    have hn : minSeparation P.carrier c ≤ b :=
      (minSeparation_le_dist (hM hp) hyc).trans (by
        rw [dist_comm]; exact (Metric.mem_closedBall.mp hy).trans (by dsimp [b]; linarith))
    obtain ⟨z, hz, hzc⟩ := hhit c (hC c hc) hn
    exact disjoint_left.mp hD₁ hz (mem_iUnion₂.mpr ⟨c, hc, hzc⟩)
  let J : Iteration.AvoidingHomotopy U K.toLoop (constLoop 0) := G.symm.trans
    ⟨straightHomotopy P.toLoop (constLoop 0), fun z => disjoint_left.mp hball
      (straightHomotopy_mem_closedBall z.1 z.2 (Metric.mem_closedBall.mpr
        (Metric.dist_le_diam_of_mem P.compact_carrier.isBounded (mem_range_self _) (hM hp)))
        (Metric.mem_closedBall_self Metric.diam_nonneg))⟩
  let E : C(Space, Space) := ⟨g 0, (g 0).continuous⟩
  let J' := (ContinuousMap.Homotopy.refl E).comp J.homotopy
  let L' (i : Fin 2) := L i.succ
  have hL' : PairwiseDisjointComponents L' := fun i j hij => hD (fun h => hij (Fin.succ_inj.mp h))
  let T := (LinkHomotopy.refl L' hL').withFirst J' (by
    intro i t
    apply disjoint_left.mpr
    rintro _ ⟨s, rfl⟩ ⟨u, he⟩
    apply J.avoids (t, s)
    change L' i u = g 0 (J.homotopy (t, s)) at he
    have he' := congrArg (g 0).symm he
    rw [IsometryEquiv.symm_apply_apply] at he'
    have hm : (g 0).symm (L' i u) ∈ A' ∪ B' := by
      fin_cases i
      · exact Or.inl ⟨A.toLoop u, mem_range_self u, rfl⟩
      · exact Or.inr ⟨B.toLoop u, mem_range_self u, rfl⟩
    have hm' : (g 0).symm (L' i u) ∈ U := hU.symm ▸ hm
    exact he' ▸ hm')
  have hstart : Fin.cases (E.comp K.toLoop) L' = L := by
    funext i
    fin_cases i <;> rfl
  have hend : Fin.cases (E.comp (constLoop 0)) L' = Function.update L 0 (constLoop (g 0 0)) := by
    funext i
    fin_cases i
    · change E.comp (constLoop 0) = Function.update L 0 (constLoop (g 0 0)) 0
      rw [Function.update_self]
      rfl
    · change L 1 = Function.update L 0 (constLoop (g 0 0)) 1
      rw [Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0)]
    · change L 2 = Function.update L 0 (constLoop (g 0 0)) 2
      rw [Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0)]
  exact Borromean.no_model_of_first_contraction (T.changeEnds hstart hend)

/-- The special case with two prescribed unit circles. -/
theorem corollary3_two_unit_circles :
    ∃ K : EmbeddedCircle, IsTame K ∧ IsUnknot K ∧ Nonplanar K.carrier ∧
      ∀ g : Fin 3 → RigidMotion,
        PairwiseDisjointComponents (companionPlacement K unitCircle unitCircle g) →
        ¬ Borromean.IsModelPlacement (companionPlacement K unitCircle unitCircle g) :=
  corollary3_prescribed_counterexample unitCircle unitCircle

end
end CookBorromean
