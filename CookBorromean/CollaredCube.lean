module

public import CookBorromean.LinearAdjustment
public import CookBorromean.SupportedTranslation
public import Mathlib.Topology.Baire.Lemmas

@[expose] public section

set_option backward.isDefEq.respectTransparency false


open Set
open scoped BigOperators

namespace CookBorromean

noncomputable section

namespace Blocking.AffineCover

/-- Every nonempty open region contains an open piece on which the map has
one affine formula. -/
theorem exists_open_formula {f : Space → Space} (C : AffineCover f)
    {O : Set Space} (ho : IsOpen O) (hne : O.Nonempty) :
    ∃ e : Space ≃ᵃ[ℝ] Space, ∃ W : Set Space,
      IsOpen W ∧ W.Nonempty ∧ W ⊆ O ∧ EqOn f e W := by
  let D (j : C.Piece) := ⋂ k, {x | C.lower j k x ≤ C.upper j k x}
  have hc (j : C.Piece) : IsClosed (D j) :=
    isClosed_iInter fun k => isClosed_le (C.lower j k).continuous_of_finiteDimensional
      (C.upper j k).continuous_of_finiteDimensional
  by_cases h : ∃ j, (O ∩ interior (D j)).Nonempty
  · obtain ⟨j, hj⟩ := h
    exact ⟨C.formula j, O ∩ interior (D j), ho.inter isOpen_interior, hj, inter_subset_left,
      fun x hx => C.agrees j x (fun k => mem_iInter.mp (interior_subset hx.2) k)⟩
  · exfalso
    let E (j : C.Piece) := D j ∩ closure O
    have he (j : C.Piece) : IsClosed (E j) := (hc j).inter isClosed_closure
    have hD (j : C.Piece) : Dense (E j)ᶜ := by
      apply interior_eq_empty_iff_dense_compl.mp
      apply Set.not_nonempty_iff_eq_empty.mp
      rintro ⟨x, hx⟩
      have hxcl : x ∈ closure O := (interior_subset hx).2
      obtain ⟨y, hy, hyo⟩ := mem_closure_iff.mp hxcl _ isOpen_interior hx
      exact h ⟨j, y, hyo, interior_mono inter_subset_left hy⟩
    letI := C.finitePieces
    letI : Countable C.Piece := Finite.to_countable
    have hd := dense_iInter_of_isOpen (fun j => (he j).isOpen_compl) hD
    obtain ⟨x, hx, hxc⟩ := hd.inter_open_nonempty _ ho hne
    obtain ⟨j, hj⟩ := C.covers x
    exact (mem_iInter.mp hxc j) ⟨mem_iInter.mpr hj, subset_closure hx⟩

end Blocking.AffineCover

/-- A cube with an ambient PL coordinate chart extending across its boundary. -/
structure CollaredCube where
  cube : Blocking.Cube
  coord : Space ≃ₜ Space
  affine : Blocking.AffineCover coord

namespace CollaredCube

def carrier (C : CollaredCube) : Set Space := C.coord '' C.cube.carrier

theorem compact (C : CollaredCube) : IsCompact C.carrier :=
  C.cube.isCompact_carrier.image C.coord.continuous

def transport (C : CollaredCube) (h : Space ≃ₜ Space) (A : Blocking.AffineCover h) : CollaredCube :=
  ⟨C.cube, C.coord.trans h, C.affine.comp A⟩

theorem transport_carrier (C : CollaredCube) (h : Space ≃ₜ Space) (A : Blocking.AffineCover h) :
    (C.transport h A).carrier = h '' C.carrier := by
  change (fun x => h (C.coord x)) '' C.cube.carrier = h '' (C.coord '' C.cube.carrier)
  rw [image_image]

def reference : Blocking.Cube := ⟨fun _ => -1, 2, by norm_num⟩

def shape (c : Space) (A : Space ≃ₗ[ℝ] Space) (t : ℝ) : Set Space :=
  (fun x => c + t • A x) '' reference.carrier

def cubeCenter (Q : Blocking.Cube) : Space :=
  AffineClamp.assemble (fun i => Q.lower i + Q.width / 2)

theorem cubeCenter_mem (Q : Blocking.Cube) : cubeCenter Q ∈ Q.carrier := fun i => by
  change Q.lower i ≤ Q.lower i + Q.width / 2 ∧
    Q.lower i + Q.width / 2 ≤ Q.lower i + Q.width
  constructor <;> linarith [Q.width_pos]

theorem reference_abs {x : Space} (hx : x ∈ reference.carrier) (i : Fin 3) : |x i| ≤ 1 := by
  have h := hx i
  change -1 ≤ x i ∧ x i ≤ -1 + 2 at h
  exact abs_le.mpr ⟨h.1, by linarith [h.2]⟩

theorem cube_param (Q : Blocking.Cube) :
    (fun x : Space => cubeCenter Q + (Q.width / 2) • x) '' reference.carrier = Q.carrier := by
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩ i
    obtain ⟨hl, hu⟩ := abs_le.mp (reference_abs hx i)
    change Q.lower i ≤ Q.lower i + Q.width / 2 + (Q.width / 2) * x i ∧
      Q.lower i + Q.width / 2 + (Q.width / 2) * x i ≤ Q.lower i + Q.width
    have hw := Q.width_pos
    constructor <;> nlinarith [mul_nonneg hw.le (show 0 ≤ x i + 1 by linarith),
      mul_nonneg hw.le (show 0 ≤ 1 - x i by linarith)]
  · intro x hx
    let y : Space := (Q.width / 2)⁻¹ • (x - cubeCenter Q)
    refine ⟨y, fun i => ?_, ?_⟩
    · obtain ⟨hl, hu⟩ := hx i
      change -1 ≤ (Q.width / 2)⁻¹ * (x i - (Q.lower i + Q.width / 2)) ∧
        (Q.width / 2)⁻¹ * (x i - (Q.lower i + Q.width / 2)) ≤ -1 + 2
      rw [mul_comm, ← div_eq_mul_inv]
      have hw := half_pos Q.width_pos
      exact ⟨(le_div_iff₀ hw).mpr (by linarith), (div_le_iff₀ hw).mpr (by
        unfold Blocking.Cube.upper at hu
        linarith)⟩
    · dsimp [y]
      rw [smul_smul, mul_inv_cancel₀ (half_pos Q.width_pos).ne', one_smul]
      abel

theorem reference_norm_le {x : Space} (hx : x ∈ reference.carrier) : ‖x‖ ≤ 3 := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.norm_sq_eq]
  calc
    _ ≤ ∑ _i : Fin 3, (1 : ℝ) ^ 2 := Finset.sum_le_sum fun i _ => by
      rw [Real.norm_eq_abs]
      exact (sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr (reference_abs hx i)
    _ ≤ _ := by norm_num

theorem shape_near (c : Space) (A : Space ≃ₗ[ℝ] Space) :
    ∃ K > 0, ∀ {t : ℝ}, 0 < t → ∀ x ∈ shape c A t, dist x c ≤ K * t := by
  let B := A.toLinearMap.toContinuousLinearMap
  let K := 3 * max 1 ‖B‖
  refine ⟨K, by dsimp [K]; positivity, ?_⟩
  rintro t ht _ ⟨x, hx, rfl⟩
  have hbound := reference_norm_le hx
  have hb : ‖A x‖ ≤ K := (B.le_opNorm x).trans (by
    dsimp [K]
    nlinarith only [mul_le_mul (le_max_right 1 ‖B‖) hbound (norm_nonneg x)
      ((norm_nonneg B).trans (le_max_right 1 ‖B‖)), le_max_right 1 ‖B‖])
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht, mul_comm K]
  exact mul_le_mul_of_nonneg_left hb ht.le

/-- Shrink an arbitrary collared cube inside its collar to a fixed
parallelepiped at any sufficiently small common scale. -/
theorem exists_normalizer (C : CollaredCube) {U : Set Space} (hU : IsOpen U)
    (hCU : C.carrier ⊆ U) :
    ∃ c ∈ C.carrier, ∃ A : Space ≃ₗ[ℝ] Space, ∃ ε > 0, ∀ t, 0 < t → t < ε →
      ∃ h : RelativePL U, h.homeo '' C.carrier = shape c A t := by
  let Q := C.cube
  have hsub : Q.carrier ⊆ C.coord ⁻¹' U := fun x hx => hCU (mem_image_of_mem _ hx)
  obtain ⟨d, hd, hdU⟩ := Q.exists_enlarge_subset (hU.preimage C.coord.continuous) hsub
  obtain ⟨e, W, hW, ⟨v, hv⟩, hWQ, hformula⟩ :=
    C.affine.exists_open_formula Q.isOpen_core Q.core_nonempty
  have hvQ : v ∈ Q.carrier := Q.core_subset (hWQ hv)
  let c := C.coord v
  let z := cubeCenter Q
  let scale := realScaleEquiv (E := Space) (Q.width / 2) (half_pos Q.width_pos).ne'
  have hscale (x : Space) : scale x = (Q.width / 2) • x := rfl
  let A := scale.trans e.linear
  obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.mp hW v hv
  let R := r / 12
  have hR : 0 < R := by dsimp [R]; positivity
  let ε := min 1 (R / (6 * Q.width))
  have hε : 0 < ε := lt_min zero_lt_one (div_pos hR (mul_pos (by norm_num) Q.width_pos))
  refine ⟨c, mem_image_of_mem _ hvQ, A, ε, hε, fun t ht htε => ?_⟩
  have ht₁ : t ≤ 1 := htε.le.trans (min_le_left _ _)
  have hsmall : t * (3 * Q.width) ≤ R / 2 := by
    have hh := (le_div_iff₀ (show 0 < 6 * Q.width from mul_pos (by norm_num) Q.width_pos)).mp
      (htε.le.trans (min_le_right _ _))
    nlinarith only [hh]
  obtain ⟨S, hS⟩ := Blocking.exists_collar_squeeze_scale Q hvQ hd ht ht₁
  let w := t • (v - z)
  have hw : ‖w‖ ≤ R / 2 := by
    have hh : ‖v - z‖ ≤ 3 * Q.width := by rw [← dist_eq_norm]; exact Q.dist_le hvQ (cubeCenter_mem Q)
    rw [show w = t • (v - z) from rfl, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    exact (mul_le_mul_of_nonneg_left hh ht.le).trans hsmall
  let H : RelativePL W := ⟨SupportedTranslation.move v hR hw,
    SupportedTranslation.affineCover v hR hw, fun x hx =>
      SupportedTranslation.apply_of_dist_gt v hR hw (lt_of_not_ge fun h => hx (hrsub (by
        change dist x v < r
        exact h.trans_lt (by dsimp [R]; linarith))))⟩
  let U' := C.coord ⁻¹' U
  let K := (S.mono (show (Q.enlarge d hd.le).core ⊆ U' from (Blocking.Cube.core_subset _).trans hdU)).trans
    (H.mono (hWQ.trans (Q.core_subset.trans hsub)))
  let h := (K.conjugate C.coord C.affine).mono (show C.coord '' U' ⊆ U from image_preimage_subset _ _)
  refine ⟨h, ?_⟩
  have he (x : Space) (hx : x ∈ Q.carrier) :
      h.homeo (C.coord x) = c + t • e.linear (x - z) := by
    have hl : ‖x - v‖ ≤ 3 * Q.width := by rw [← dist_eq_norm]; exact Q.dist_le hx hvQ
    have ht' : dist (AffineMap.homothety v t x) v ≤ R := by
      rw [AffineMap.homothety_apply, vadd_eq_add, vsub_eq_sub, dist_eq_norm, add_sub_cancel_right,
        norm_smul, Real.norm_eq_abs, abs_of_pos ht]
      exact ((mul_le_mul_of_nonneg_left hl ht.le).trans hsmall).trans (by linarith)
    have hh := SupportedTranslation.apply_of_dist_le v hR hw ht'
    have hf : AffineMap.homothety v t x + w = t • (x - z) + v := by
      rw [AffineMap.homothety_apply, vadd_eq_add, vsub_eq_sub]
      dsimp [w]
      module
    have hv' : t • (x - z) + v ∈ W := by
      apply hrsub
      have hcoord := Q.dist_le hx (cubeCenter_mem Q)
      rw [dist_eq_norm] at hcoord
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
      exact ((mul_le_mul_of_nonneg_left hcoord ht.le).trans hsmall).trans_lt (by dsimp [R]; linarith)
    change C.coord (H.homeo (S.homeo (C.coord.symm (C.coord x)))) = _
    rw [C.coord.symm_apply_apply, hS hx]
    change C.coord (SupportedTranslation.move v hR hw (AffineMap.homothety v t x)) = _
    rw [hh, hf, hformula hv']
    have hmap := e.toAffineMap.map_vadd v (t • (x - z))
    change e (t • (x - z) + v) = e.linear (t • (x - z)) + e v at hmap
    rw [hmap, map_smul, add_comm]
    rw [show c = e v from hformula hv]
  rw [carrier, image_image]
  calc
    _ = (fun x => c + t • e.linear (x - z)) '' Q.carrier := image_congr he
    _ = shape c A t := by
      rw [← cube_param Q, image_image]
      apply image_congr
      intro x _
      change c + t • e.linear (z + (Q.width / 2) • x - z) = c + t • e.linear (scale x)
      rw [hscale, add_sub_cancel_left]

/-- Adjust the shape at the destination. A coordinate reflection of the
reference cube absorbs the orientation sign of the required linear map. -/
theorem exists_shape_adjustment {U : Set Space} (hU : IsOpen U) {c : Space} (hc : c ∈ U)
    (A B : Space ≃ₗ[ℝ] Space) :
    ∃ h : RelativePL U, ∃ ε > 0, ∀ t, 0 < t → t < ε →
      shape c A t ⊆ U ∧ h.homeo '' shape c A t = shape c B t := by
  let D := B.trans A.symm
  obtain ⟨s, hs, hlin⟩ := LinearAdjustment.exists_sign_realizable
    (LinearAdjustment.mat D.toLinearMap) (LinearAdjustment.det_mat_ne_zero D)
  let M := LinearAdjustment.lin (Matrix.diagonal s)
  have hreal : LinearAdjustment.Realizable (D.toLinearMap.comp M) := by
    simpa only [LinearAdjustment.lin_mul, LinearAdjustment.lin_mat, M] using hlin
  let E := A.toAffineEquiv.trans (AffineEquiv.constVAdd ℝ Space c)
  let e := E.toHomeomorphOfFiniteDimensional
  have he (x : Space) : e x = c + A x := rfl
  have he₀ : e 0 = c := by rw [he, A.map_zero, add_zero]
  obtain ⟨g, W, hW, hW₀, hg⟩ := hreal (e ⁻¹' U) (hU.preimage e.continuous)
    (by simpa only [mem_preimage, he₀])
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp (hW.inter (hU.preimage e.continuous)) 0
    ⟨hW₀, by simpa only [mem_preimage, he₀]⟩
  let h := (g.conjugate e (Blocking.AffineCover.ofEquiv E)).mono
    (show e '' (e ⁻¹' U) ⊆ U from image_preimage_subset _ _)
  refine ⟨h, r / 4, by positivity, fun t ht htr => ?_⟩
  have htx (x : Space) (hx : x ∈ reference.carrier) : t • x ∈ W ∩ e ⁻¹' U := by
    apply hsub
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    exact (mul_le_mul_of_nonneg_left (reference_norm_le hx) ht.le).trans_lt (by linarith)
  have hs₀ (x : Space) (hx : x ∈ reference.carrier) : M x ∈ reference.carrier := by
    intro i
    have h := reference_abs hx i
    change -1 ≤ M x i ∧ M x i ≤ -1 + 2
    have he' : |M x i| = |x i| := by
      rw [show M x i = s i * x i from LinearAdjustment.lin_diagonal s x i, abs_mul]
      rcases hs i with hi | hi <;> simp [hi]
    rw [he'.symm] at h
    exact ⟨(abs_le.mp h).1, by linarith [(abs_le.mp h).2]⟩
  have hs₁ (x : Space) : M (M x) = x := by
    change (M.comp M) x = x
    rw [show M.comp M = LinearMap.id from by
      dsimp only [M]
      rw [← LinearAdjustment.lin_mul, LinearAdjustment.sign_square hs, LinearAdjustment.lin_one]]
    rfl
  have hparam (x : Space) (hx : x ∈ reference.carrier) :
      h.homeo (c + t • A x) = c + t • B (M x) := by
    have hstart : c + t • A x = e (t • x) := by rw [he, A.map_smul]
    rw [hstart]
    change e (g.homeo (e.symm (e (t • x)))) = _
    rw [e.symm_apply_apply, hg (htx x hx).1, he]
    congr 1
    change A (A.symm (B (M (t • x)))) = _
    rw [A.apply_symm_apply, M.map_smul, B.map_smul]
  constructor
  · rintro _ ⟨x, hx, rfl⟩
    have he' : e (t • x) = c + t • A x := by rw [he, A.map_smul]
    change c + t • A x ∈ U
    rw [← he']
    exact (htx x hx).2
  · apply Subset.antisymm
    · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨M x, hs₀ x hx, (hparam x hx).symm⟩
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨c + t • A (M x), ⟨M x, hs₀ x hx, rfl⟩, ?_⟩
      rw [hparam _ (hs₀ x hx), hs₁]

end CollaredCube
end
end CookBorromean
