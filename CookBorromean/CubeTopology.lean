module

public import CookBorromean.CollaredCube
public import CookBorromean.ModelCubes
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Normed.Operator.Banach

@[expose] public section

set_option backward.isDefEq.respectTransparency false


open Set

namespace CookBorromean

noncomputable section

theorem Blocking.Cube.interior_carrier (Q : Blocking.Cube) : interior Q.carrier = Q.core := by
  apply Subset.antisymm _ (interior_maximal Q.core_subset Q.isOpen_core)
  intro x hx i
  let f := (EuclideanSpace.projₗ i : Space →ₗ[ℝ] ℝ).toContinuousLinearMap
  have hsurj : Function.Surjective f := fun y =>
    ⟨AffineClamp.assemble (fun _ => y), rfl⟩
  have hsub : f '' interior Q.carrier ⊆ Icc (Q.lower i) (Q.upper i) := by
    rintro _ ⟨y, hy, rfl⟩
    exact (interior_subset hy : y ∈ Q.carrier) i
  have h := interior_maximal hsub (f.isOpenMap hsurj _ isOpen_interior) (mem_image_of_mem f hx)
  rwa [interior_Icc] at h

theorem CollaredCube.interior_connected (C : CollaredCube) : IsConnected (interior C.carrier) := by
  have hc : Convex ℝ C.cube.core := by
    have he : C.cube.core = ⋂ i : Fin 3, (EuclideanSpace.projₗ i) ⁻¹'
        Ioo (C.cube.lower i) (C.cube.upper i) := by
      ext x
      simp [Blocking.Cube.core]
    rw [he]
    exact convex_iInter fun i => (convex_Ioo _ _).linear_preimage _
  have h := (hc.isConnected C.cube.core_nonempty).image C.coord C.coord.continuous.continuousOn
  simpa only [← C.cube.interior_carrier, C.coord.image_interior, CollaredCube.carrier] using h

/-- A nonzero vector can be prescribed as one vector of a coordinate basis. -/
theorem exists_linear_axis (w : Space) (hw : w ≠ 0) (i : Fin 3) :
    ∃ L : Space ≃ₗ[ℝ] Space, L (EuclideanSpace.single i 1) = w := by
  classical
  have hi : LinearIndepOn ℝ id ({w} : Set Space) := (linearIndepOn_singleton_iff ℝ).mpr hw
  let I := ↥(hi.extend (subset_univ _))
  let b : Module.Basis I ℝ Space := Module.Basis.extend hi
  let j : I := ⟨w, hi.subset_extend (subset_univ _) (mem_singleton w)⟩
  letI : Fintype I := b.fintypeIndexOfRankLtAleph0 (Module.rank_lt_aleph0 ℝ Space)
  have hc : Fintype.card (Fin 3) = Fintype.card I := by
    rw [Fintype.card_fin, ← Module.finrank_eq_card_basis b, finrank_euclideanSpace_fin]
  let f := Fintype.equivOfCardEq hc
  let g := f.trans (Equiv.swap (f i) j)
  refine ⟨(EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.equiv b g, ?_⟩
  have hg : g i = j := by simp [g]
  rw [← EuclideanSpace.basisFun_apply, ← OrthonormalBasis.coe_toBasis,
    Module.Basis.equiv_apply, hg]
  exact Module.Basis.extend_apply_self hi j

/-- Fit a model cube inside an open neighborhood of a straight segment,
with its central axis contained in that segment. -/
theorem exists_axis_seed {U : Set Space} (hU : IsOpen U) {p q : Space} (hpq : p ≠ q)
    (hs : segment ℝ p q ⊆ U) :
    ∃ e : Space ≃ᵃ[ℝ] Space, e '' CollaredCube.reference.carrier ⊆ U ∧
      e '' TowerMatching.axis CollaredCube.reference ⊆ segment ℝ p q := by
  let c := AffineMap.lineMap p q (1 / 2 : ℝ)
  have hc : c ∈ U := hs (by rw [segment_eq_image_lineMap]; exact ⟨1 / 2, by norm_num, rfl⟩)
  obtain ⟨B, hB⟩ := exists_linear_axis (q - p) (sub_ne_zero.mpr hpq.symm) 0
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU c hc
  obtain ⟨K, hK, hnear⟩ := CollaredCube.shape_near c B
  let t := min (1 / 4 : ℝ) (r / (2 * K))
  have ht : 0 < t := lt_min (by norm_num) (div_pos hr (by positivity))
  have ht' : t ≤ 1 / 4 := min_le_left _ _
  let e := (B.trans (realScaleEquiv (E := Space) t ht.ne')).toAffineEquiv.trans
    (AffineEquiv.constVAdd ℝ Space c)
  have he (x : Space) : e x = c + t • B x := rfl
  refine ⟨e, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    have hx' : e x ∈ CollaredCube.shape c B t := ⟨x, hx, (he x).symm⟩
    apply hball
    apply (hnear ht _ hx').trans_lt
    have hle : t ≤ r / (2 * K) := min_le_right _ _
    have hmul := (le_div_iff₀ (show 0 < 2 * K by positivity)).mp hle
    linarith
  · rintro _ ⟨x, hx, rfl⟩
    have he0 : x = x 0 • EuclideanSpace.single 0 1 := by
      apply point_ext
      · simp
      · have h := hx.2 1 (by decide)
        change x 1 = -1 + 2 / 2 at h
        norm_num at h
        simpa using h
      · have h := hx.2 2 (by decide)
        change x 2 = -1 + 2 / 2 at h
        norm_num at h
        simpa using h
    have habs := CollaredCube.reference_abs hx.1 0
    have hθ : (1 / 2 + t * x 0 : ℝ) ∈ Icc 0 1 := by
      obtain ⟨hl, hu⟩ := abs_le.mp habs
      exact ⟨by nlinarith [mul_nonneg ht.le (show 0 ≤ x 0 + 1 by linarith)],
        by nlinarith [mul_nonneg ht.le (show 0 ≤ 1 - x 0 by linarith)]⟩
    rw [segment_eq_image_lineMap]
    refine ⟨_, hθ, ?_⟩
    rw [he, show B x = x 0 • (q - p) from by
      conv_lhs => rw [he0, B.map_smul, hB]]
    simp only [smul_smul, c, AffineMap.lineMap_apply_module']
    module

end
end CookBorromean
