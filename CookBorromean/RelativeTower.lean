module

public import CookBorromean.CubeTopology
public import CookBorromean.FiniteCubeMatching
public import CookBorromean.BlockingDetour

@[expose] public section

set_option backward.privateInPublic true
set_option backward.isDefEq.respectTransparency false


open Filter Set
open scoped Topology

namespace CookBorromean.TowerMatching

noncomputable section

theorem Aligned.exists_parentMove (T : Aligned)
    (S D : ∀ n, T.Index n → CollaredCube)
    (hS : ∀ n i, (S n i).carrier = T.model n i)
    (hD : ∀ n i, (D n i).carrier = T.target n i)
    (hd : ∀ n, Pairwise fun i j => Disjoint (T.model n i) (T.model n j))
    (n : ℕ) (H : T.FiniteStage n) (i : T.Index n) :
    Nonempty (T.ParentMove n H i) := by
  letI := T.finite (n + 1)
  let J := {j : T.Index (n + 1) // T.parent n j = i}
  letI : Fintype J := Fintype.ofFinite _
  let F (j : J) := (S (n + 1) j.val).transport H.homeo H.affine
  let G (j : J) := D (n + 1) j.val
  have hF (j : J) : (F j).carrier = H.homeo '' T.model (n + 1) j.val := by
    change ((S (n + 1) j.val).transport H.homeo H.affine).carrier = _
    rw [CollaredCube.transport_carrier, hS]
  have hG (j : J) : (G j).carrier = T.target (n + 1) j.val := hD _ _
  have hFi (j : J) : (F j).carrier ⊆ interior (T.target n i) := by
    rw [hF, ← H.mapsCell i, ← H.homeo.image_interior]
    apply image_mono
    simpa only [j.property] using T.modelChild n j.val
  have hGi (j : J) : (G j).carrier ⊆ interior (T.target n i) := by
    rw [hG]
    simpa only [j.property] using T.targetChild n j.val
  have hFD : Pairwise fun j k : J => Disjoint (F j).carrier (F k).carrier := by
    intro j k hjk
    rw [hF, hF]
    exact Set.disjoint_image_of_injective H.homeo.injective
      (hd (n + 1) (fun h => hjk (Subtype.ext h)))
  have hGD : Pairwise fun j k : J => Disjoint (G j).carrier (G k).carrier := by
    intro j k hjk
    rw [hG, hG]
    exact T.targetDisjoint _ (fun h => hjk (Subtype.ext h))
  have ho : IsConnected (interior (T.target n i)) := hD n i ▸ (D n i).interior_connected
  obtain ⟨h, hh⟩ := CollaredCube.exists_finite_match isOpen_interior ho F G hFi hGi hFD hGD
  refine ⟨⟨h.homeo, h.affine, h.fixes, fun j hj => ?_⟩⟩
  have he := hh ⟨j, hj⟩
  rw [hF, hG, image_image] at he
  exact he

/-- A single subtree with all of its top-level indices naming the same root. -/
structure RootedCells where
  Index : ℕ → Type
  finite : ∀ n, Fintype (Index n)
  uniqueRoot : Subsingleton (Index 0)
  root : CollaredCube
  cell : ∀ n, Index n → CollaredCube
  root_eq : ∀ i, (cell 0 i).carrier = root.carrier
  parent : ∀ n, Index (n + 1) → Index n
  nested : ∀ n i, (cell (n + 1) i).carrier ⊆ interior (cell n (parent n i)).carrier
  disjoint : ∀ n, Pairwise fun i j => Disjoint (cell n i).carrier (cell n j).carrier
  bound : ℕ → ℝ
  bound_nonneg : ∀ n, 0 ≤ bound n
  summable : Summable bound
  cell_dist : ∀ n i, ∀ x ∈ (cell n i).carrier, ∀ y ∈ (cell n i).carrier, dist x y ≤ bound n

namespace RootedCells

variable (T : RootedCells)

private instance (n : ℕ) : Fintype (T.Index n) := T.finite n

private def cubeModel (n : ℕ) (i : T.Index n) : Blocking.Cube :=
  modelCubes (fun _ => CollaredCube.reference) T.parent n i

private def model (e : Space ≃ᵃ[ℝ] Space) : ∀ n, T.Index n → CollaredCube
  | 0 => T.cell 0
  | n + 1 => fun i => ⟨T.cubeModel (n + 1) i, e.toHomeomorphOfFiniteDimensional,
      Blocking.AffineCover.ofEquiv e⟩

private theorem model_disjoint (e : Space ≃ᵃ[ℝ] Space) (n : ℕ) :
    Pairwise fun i j => Disjoint (T.model e n i).carrier (T.model e n j).carrier := by
  cases n with
  | zero => exact T.disjoint 0
  | succ n =>
    intro i j hij
    exact Set.disjoint_image_of_injective e.injective
      (modelCubes_disjoint (fun _ => CollaredCube.reference) T.parent
        (fun a b hab => (hab (T.uniqueRoot.allEq a b)).elim) (n + 1) hij)

private theorem model_nested (e : Space ≃ᵃ[ℝ] Space)
    (he : e '' CollaredCube.reference.carrier ⊆ interior T.root.carrier) (n : ℕ) (i : T.Index (n + 1)) :
    (T.model e (n + 1) i).carrier ⊆ interior (T.model e n (T.parent n i)).carrier := by
  have hn := modelCubes_nested (fun _ => CollaredCube.reference) T.parent n i
  cases n with
  | zero =>
    change e '' (T.cubeModel 1 i).carrier ⊆ interior (T.cell 0 (T.parent 0 i)).carrier
    rw [T.root_eq]
    exact (image_mono (hn.trans CollaredCube.reference.core_subset)).trans he
  | succ n =>
    let E := e.toHomeomorphOfFiniteDimensional
    change E '' (T.cubeModel (n + 2) i).carrier ⊆
      interior (E '' (T.cubeModel (n + 1) (T.parent (n + 1) i)).carrier)
    rw [← E.image_interior, Blocking.Cube.interior_carrier]
    exact image_mono hn

private theorem model_intersection (e : Space ≃ᵃ[ℝ] Space) :
    (⋂ n, ⋃ i, (T.model e n i).carrier) ⊆ e '' axis CollaredCube.reference := by
  intro x hx
  have hn (n : ℕ) : e.symm x ∈ ⋃ i, (T.cubeModel n i).carrier := by
    cases n with
    | zero =>
      obtain ⟨i, hi⟩ := mem_iUnion.mp (mem_iInter.mp hx 1)
      obtain ⟨y, hy, he⟩ := hi
      refine mem_iUnion.mpr ⟨T.parent 0 i, ?_⟩
      have hz : y ∈ (T.cubeModel 0 (T.parent 0 i)).carrier :=
        CollaredCube.reference.core_subset (modelCubes_nested _ T.parent 0 i hy)
      have he' : y = e.symm x := e.apply_eq_iff_eq_symm_apply.mp he
      exact he' ▸ hz
    | succ n =>
      obtain ⟨i, hi⟩ := mem_iUnion.mp (mem_iInter.mp hx (n + 1))
      obtain ⟨y, hy, he⟩ := hi
      have he' : y = e.symm x := e.apply_eq_iff_eq_symm_apply.mp he
      exact mem_iUnion.mpr ⟨i, he' ▸ hy⟩
  have ha := modelCubes_intersection_subset (fun _ => CollaredCube.reference) T.parent
    (fun i => CollaredCube.reference.lower i + CollaredCube.reference.width / 2)
    (fun _ _ _ => rfl) (mem_iInter.mpr hn)
  obtain ⟨_, hm⟩ := mem_iUnion.mp ha
  exact ⟨e.symm x, hm, e.apply_symm_apply x⟩

private def modelConstant (e : Space ≃ᵃ[ℝ] Space) : ℝ :=
  max (T.bound 0) (6 * ‖e.linear.toLinearMap.toContinuousLinearMap‖)

private theorem modelConstant_nonneg (e : Space ≃ᵃ[ℝ] Space) : 0 ≤ T.modelConstant e :=
  (T.bound_nonneg 0).trans (le_max_left _ _)

private theorem model_dist (e : Space ≃ᵃ[ℝ] Space) (n : ℕ) (i : T.Index n)
    (x : Space) (hx : x ∈ (T.model e n i).carrier) (y : Space) (hy : y ∈ (T.model e n i).carrier) :
    dist x y ≤ T.modelConstant e * Iteration.budget n := by
  cases n with
  | zero =>
    rw [Iteration.budget_zero, mul_one]
    exact (T.cell_dist 0 i x hx y hy).trans (le_max_left _ _)
  | succ n =>
    obtain ⟨x, hx, rfl⟩ := hx
    obtain ⟨y, hy, rfl⟩ := hy
    let B := e.linear.toLinearMap.toContinuousLinearMap
    have hdist : dist (e x) (e y) ≤ ‖B‖ * dist x y := by
      rw [dist_eq_norm, dist_eq_norm]
      change ‖e x -ᵥ e y‖ ≤ _
      have hmap := e.toAffineMap.linearMap_vsub x y
      change B (x - y) = e x -ᵥ e y at hmap
      rw [← hmap]
      exact B.le_opNorm _
    have hc : dist x y ≤ 3 * Iteration.budget n :=
      ((T.cubeModel (n + 1) i).dist_le hx hy).trans
        (mul_le_mul_of_nonneg_left (modelCubes_width _ T.parent n i) (by norm_num))
    have hd := mul_le_mul_of_nonneg_left hc (norm_nonneg B)
    change dist (e x) (e y) ≤ _
    refine (hdist.trans hd).trans ?_
    rw [Iteration.budget_succ]
    have he : 6 * ‖B‖ ≤ T.modelConstant e := le_max_right _ _
    nlinarith only [mul_le_mul_of_nonneg_right he (Iteration.budget_pos n).le]

private def aligned (e : Space ≃ᵃ[ℝ] Space)
    (he : e '' CollaredCube.reference.carrier ⊆ interior T.root.carrier) : Aligned where
  Index := T.Index
  finite := T.finite
  parent := T.parent
  model n i := (T.model e n i).carrier
  target n i := (T.cell n i).carrier
  modelCompact n i := (T.model e n i).compact
  targetCompact n i := (T.cell n i).compact
  modelChild := T.model_nested e he
  targetChild := T.nested
  targetDisjoint := T.disjoint
  modelBound n := T.modelConstant e * Iteration.budget n
  targetBound := T.bound
  modelSummable := (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  targetSummable := T.summable
  modelNonneg n := mul_nonneg (T.modelConstant_nonneg e) (Iteration.budget_pos n).le
  targetNonneg := T.bound_nonneg
  modelDist := T.model_dist e
  targetDist := T.cell_dist

private theorem connected_subset_cell {ι : Type*} [Finite ι] {C : Set Space} (hc : IsConnected C)
    (A : ι → Set Space) (hA : ∀ i, IsClosed (A i))
    (hd : Pairwise fun i j => Disjoint (A i) (A j)) (hC : C ⊆ ⋃ i, A i) :
    ∃ i, C ⊆ A i := by
  obtain ⟨x, hx⟩ := hc.nonempty
  obtain ⟨i, hxi⟩ := mem_iUnion.mp (hC hx)
  let B := ⋃ j : {j // j ≠ i}, A j.val
  have hB : IsClosed B := isClosed_iUnion_of_finite fun j => hA j.val
  have hxi' : x ∉ B := by
    intro h
    obtain ⟨j, hj⟩ := mem_iUnion.mp h
    exact disjoint_left.mp (hd j.property) hj hxi
  refine ⟨i, fun y hy => ?_⟩
  by_contra h
  have hu : C ⊆ Bᶜ ∪ (A i)ᶜ := by
    intro z hz
    by_cases hz' : z ∈ A i
    · refine Or.inl (fun hb => ?_)
      obtain ⟨j, hj⟩ := mem_iUnion.mp hb
      exact disjoint_left.mp (hd j.property) hj hz'
    · exact Or.inr hz'
  obtain ⟨z, hz, hzB, hzA⟩ := hc.isPreconnected _ _ hB.isOpen_compl (hA i).isOpen_compl hu
    ⟨x, hx, hxi'⟩ ⟨y, hy, h⟩
  obtain ⟨j, hj⟩ := mem_iUnion.mp (hC hz)
  by_cases he : j = i
  · exact hzA (he ▸ hj)
  · exact hzB (mem_iUnion.mpr ⟨⟨j, he⟩, hj⟩)

private theorem model_contains_no_segment (e : Space ≃ᵃ[ℝ] Space) {a b : Space}
    (hs : segment ℝ a b ⊆ ⋂ n, ⋃ i, (T.model e n i).carrier) : a = b := by
  have hconn : IsConnected (segment ℝ a b) :=
    (convex_segment a b).isConnected ⟨a, left_mem_segment ℝ _ _⟩
  have hbound (n : ℕ) : dist a b ≤ T.modelConstant e * Iteration.budget n := by
    obtain ⟨i, hi⟩ := connected_subset_cell hconn (fun i => (T.model e n i).carrier)
      (fun i => (T.model e n i).compact.isClosed) (T.model_disjoint e n) (fun x hx => mem_iInter.mp (hs hx) n)
    exact T.model_dist e n i a (hi (left_mem_segment ℝ _ _)) b (hi (right_mem_segment ℝ _ _))
  have hlim : Tendsto (fun n => T.modelConstant e * Iteration.budget n) atTop (𝓝 0) := by
    simpa only [mul_zero] using Iteration.budget_tendsto.const_mul (T.modelConstant e)
  exact dist_le_zero.mp (ge_of_tendsto hlim (Eventually.of_forall hbound))

/-- The permanent-set match retains the model set and the local stabilization
needed to transfer a polygonal curve through the limiting homeomorphism. -/
theorem exists_cellMatching_on_segment_with_model {p q : Space} (hpq : p ≠ q)
    (hp : segment ℝ p q ⊆ interior T.root.carrier) :
    ∃ (M : CellMatching (interior T.root.carrier)) (S : Set Space),
      S ⊆ segment ℝ p q ∧
      M.limit '' S = (⋂ n, ⋃ i, (T.cell n i).carrier) ∧
      (∀ a b, segment ℝ a b ⊆ S → a = b) ∧
      ∀ x ∉ S, ∃ n U, IsOpen U ∧ x ∈ U ∧ EqOn (M.stage n) M.limit U := by
  obtain ⟨e, he, haxis⟩ := exists_axis_seed isOpen_interior hpq hp
  let A := T.aligned e he
  let H₀ : A.FiniteStage 0 := ⟨Homeomorph.refl Space, Blocking.AffineCover.identity,
    fun i => by change id '' (T.cell 0 i).carrier = _; rw [image_id]; rfl⟩
  let chooseMove (n : ℕ) (H : A.FiniteStage n) (i : A.Index n) : A.ParentMove n H i :=
    Classical.choice (A.exists_parentMove (T.model e) T.cell (fun _ _ => rfl) (fun _ _ => rfl)
      (T.model_disjoint e) n H i)
  obtain ⟨M, hM, hstab⟩ := A.exists_cellMatching_stabilizes (interior T.root.carrier) H₀ chooseMove
    (fun i => by change interior (T.cell 0 i).carrier ⊆ _; rw [T.root_eq])
    (fun _ _ => rfl)
  refine ⟨M, ⋂ n, ⋃ i, (T.model e n i).carrier,
    (T.model_intersection e).trans haxis, hM, fun _ _ => T.model_contains_no_segment e, ?_⟩
  intro x hx
  simp only [mem_iInter, not_forall] at hx
  obtain ⟨n, hn⟩ := hx
  refine ⟨n, (⋃ i, A.model n i)ᶜ, ?_, hn, hstab n⟩
  letI := A.finite n
  exact (isClosed_iUnion_of_finite fun i => (A.modelCompact n i).isClosed).isOpen_compl

/-- Match the defining-sequence intersection inside a collared root to a subset
of any nondegenerate straight segment in its interior. -/
theorem exists_cellMatching_on_segment {p q : Space} (hpq : p ≠ q)
    (hp : segment ℝ p q ⊆ interior T.root.carrier) :
    ∃ M : CellMatching (interior T.root.carrier),
      (⋂ n, ⋃ i, (T.cell n i).carrier) ⊆ M.limit '' segment ℝ p q := by
  obtain ⟨M, S, hS, hM, _, _⟩ := T.exists_cellMatching_on_segment_with_model hpq hp
  refine ⟨M, ?_⟩
  rw [← hM]
  exact image_mono hS

end RootedCells
end
end CookBorromean.TowerMatching
