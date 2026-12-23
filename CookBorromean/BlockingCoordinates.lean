module

public import CookBorromean.Coordinates
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

set_option backward.privateInPublic true
set_option backward.isDefEq.respectTransparency false


/-!
# Coordinates for the blocking-set construction

A small quadratic perturbation on a bounded region is extended with linear
tails. Finite maxima of its tangents provide piecewise affine approximations
with the same Lipschitz bound.
-/

open Set
open scoped BigOperators NNReal

namespace CookBorromean.Blocking

noncomputable section

theorem nearIdentity_lower {G : Space → Space} (hG : LipschitzWith (1 / 2) G)
    (x y : Space) : dist x y ≤ 2 * dist (x + G x) (y + G y) := by
  have hg := hG.dist_le_mul x y
  norm_num at hg
  have h := dist_sub_sub_le (x + G x) (G x) (y + G y) (G y)
  simp only [add_sub_cancel_right] at h
  linarith

/-- The identity plus a map of Lipschitz constant at most one half is an ambient homeomorphism. -/
def nearIdentity (G : Space → Space) (hG : LipschitzWith (1 / 2) G) : Space ≃ₜ Space := by
  let f (x : Space) := x + G x
  have hf : Function.Bijective f := by
    constructor
    · intro x y hxy
      have h := nearIdentity_lower hG x y
      change f x = f y at hxy
      change dist x y ≤ 2 * dist (f x) (f y) at h
      rw [hxy, dist_self, mul_zero] at h
      exact dist_le_zero.mp h
    · intro y
      have hc : ContractingWith (1 / 2 : ℝ≥0) (fun x => y - G x) :=
        ⟨by norm_num, by simpa using (LipschitzWith.const y).sub hG⟩
      let x := hc.fixedPoint
      have hx : y - G x = x := hc.fixedPoint_isFixedPt
      exact ⟨x, (sub_eq_iff_eq_add.mp hx).symm⟩
  let e := Equiv.ofBijective f hf
  have hinv : LipschitzWith 2 e.symm := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have h := nearIdentity_lower hG (e.symm x) (e.symm y)
    change dist (e.symm x) (e.symm y) ≤ 2 * dist (e (e.symm x)) (e (e.symm y)) at h
    simpa only [Equiv.apply_symm_apply, NNReal.coe_ofNat] using h
  exact ⟨e, continuous_id.add hG.continuous, hinv.continuous⟩

@[simp] theorem nearIdentity_apply (G : Space → Space) (hG : LipschitzWith (1 / 2) G)
    (x : Space) : nearIdentity G hG x = x + G x := rfl

theorem nearIdentity_lip (G : Space → Space) (hG : LipschitzWith (1 / 2) G) :
    LipschitzWith 2 (nearIdentity G hG) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h := dist_add_add_le x (G x) y (G y)
  have hg := hG.dist_le_mul x y
  norm_num at hg ⊢
  linarith [dist_nonneg (x := x) (y := y)]

theorem nearIdentity_symm_lip (G : Space → Space) (hG : LipschitzWith (1 / 2) G) :
    LipschitzWith 2 (nearIdentity G hG).symm := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  let F := nearIdentity G hG
  have h := nearIdentity_lower hG (F.symm x) (F.symm y)
  change dist (F.symm x) (F.symm y) ≤ 2 * dist (F (F.symm x)) (F (F.symm y)) at h
  simpa only [Homeomorph.apply_symm_apply, NNReal.coe_ofNat] using h

private def tangent (a x : ℝ) : ℝ := 2 * a * x - a ^ 2
private def clip (R x : ℝ) : ℝ := max (-R) (min R x)

/-- The quadratic on the bounded coordinate interval, extended by its endpoint tangents. -/
def clippedSquare (R x : ℝ) : ℝ := tangent (clip R x) x

private theorem clip_mem {R : ℝ} (hR : 0 ≤ R) (x : ℝ) : clip R x ∈ Icc (-R) R :=
  ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem clippedSquare_eq_sq {R x : ℝ} (hx : x ∈ Icc (-R) R) : clippedSquare R x = x ^ 2 := by
  rw [clippedSquare, clip, min_eq_right hx.2, max_eq_right hx.1]
  unfold tangent
  ring

private theorem tangent_le_clippedSquare {R a x : ℝ} (ha : a ∈ Icc (-R) R) :
    tangent a x ≤ clippedSquare R x := by
  by_cases hl : x < -R
  · rw [clippedSquare, clip, min_eq_right (by linarith [ha.1, ha.2]), max_eq_left hl.le]
    unfold tangent
    nlinarith only [mul_nonneg (show 0 ≤ a + R by linarith [ha.1])
      (show 0 ≤ a - R - 2 * x by linarith [ha.1])]
  by_cases hr : R < x
  · rw [clippedSquare, clip, min_eq_left hr.le, max_eq_right (ha.1.trans ha.2)]
    unfold tangent
    nlinarith only [mul_nonneg (sub_nonneg.mpr ha.2)
      (show 0 ≤ 2 * x - R - a by linarith [ha.2])]
  · rw [clippedSquare_eq_sq ⟨le_of_not_gt hl, le_of_not_gt hr⟩]
    unfold tangent
    nlinarith [sq_nonneg (x - a)]

private theorem tangent_dist {R a : ℝ} (ha : a ∈ Icc (-R) R) (x y : ℝ) :
    |tangent a x - tangent a y| ≤ 2 * R * |x - y| := by
  rw [show tangent a x - tangent a y = (2 * a) * (x - y) by unfold tangent; ring,
    abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (abs_le.mpr ha) (by norm_num)) (abs_nonneg _)

theorem abs_sub_clippedSquare {R : ℝ} (hR : 0 ≤ R) (x y : ℝ) :
    |clippedSquare R x - clippedSquare R y| ≤ 2 * R * |x - y| := by
  have bound (a b : ℝ) :
      clippedSquare R a - clippedSquare R b ≤ 2 * R * |a - b| := by
    calc
      _ ≤ tangent (clip R a) a - tangent (clip R a) b :=
        sub_le_sub_left (tangent_le_clippedSquare (clip_mem hR a)) _
      _ ≤ |tangent (clip R a) a - tangent (clip R a) b| := le_abs_self _
      _ ≤ _ := tangent_dist (clip_mem hR a) a b
  rw [abs_sub_le_iff]
  exact ⟨bound x y, by simpa only [abs_sub_comm y x] using bound y x⟩

private def maxTangents (A : Finset ℝ) (hA : A.Nonempty) (x : ℝ) : ℝ :=
  A.sup' hA (fun a => tangent a x)

private theorem maxTangents_le {R : ℝ} {A : Finset ℝ} (hA : A.Nonempty)
    (hbound : ∀ a ∈ A, a ∈ Icc (-R) R) (x : ℝ) :
    maxTangents A hA x ≤ clippedSquare R x :=
  Finset.sup'_le hA _ fun a ha => tangent_le_clippedSquare (hbound a ha)

private theorem abs_sub_maxTangents {R : ℝ} {A : Finset ℝ} (hA : A.Nonempty)
    (hbound : ∀ a ∈ A, a ∈ Icc (-R) R) (x y : ℝ) :
    |maxTangents A hA x - maxTangents A hA y| ≤ 2 * R * |x - y| := by
  have bound (a b : ℝ) : maxTangents A hA a - maxTangents A hA b ≤ 2 * R * |a - b| := by
    obtain ⟨c, hc, he⟩ := Finset.exists_mem_eq_sup' hA (fun c => tangent c a)
    change maxTangents A hA a = tangent c a at he
    rw [he]
    calc
      _ ≤ tangent c a - tangent c b := sub_le_sub_left (Finset.le_sup' _ hc) _
      _ ≤ |tangent c a - tangent c b| := le_abs_self _
      _ ≤ _ := tangent_dist (hbound c hc) a b
  rw [abs_sub_le_iff]
  exact ⟨bound x y, by simpa only [abs_sub_comm y x] using bound y x⟩

def diagonal : Space := point 1 1 1

theorem norm_diagonal : ‖diagonal‖ ≤ 3 := by
  rw [EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_three, diagonal, point_x, point_y, point_z]
  norm_num

def coefficient (R : ℝ) : ℝ := 1 / (36 * R)

theorem coefficient_pos {R : ℝ} (hR : 0 < R) : 0 < coefficient R := by
  unfold coefficient
  positivity

private def displacement (R : ℝ) (q : Fin 3 → ℝ → ℝ) (x : Space) : Space :=
  (coefficient R * ∑ i, q i (x i)) • diagonal

theorem coordinate_abs_sub_le (x y : Space) (i : Fin 3) : |x i - y i| ≤ dist x y := by
  rw [← Real.dist_eq]
  exact PiLp.dist_apply_le x y i

theorem displacement_lip {R : ℝ} (hR : 0 < R) {q : Fin 3 → ℝ → ℝ}
    (hq : ∀ i x y, |q i x - q i y| ≤ 2 * R * |x - y|) :
    LipschitzWith (1 / 2) (displacement R q) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hcoef := (coefficient_pos hR).le
  have hsum : |(∑ i, q i (x i)) - ∑ i, q i (y i)| ≤ 6 * R * dist x y := by
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ i, |q i (x i) - q i (y i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin 3, 2 * R * dist x y := Finset.sum_le_sum fun i _ =>
        (hq i _ _).trans (mul_le_mul_of_nonneg_left (coordinate_abs_sub_le x y i) (by positivity))
      _ = _ := by simp; ring
  have hscale : coefficient R * (6 * R * dist x y) * 3 = 1 / 2 * dist x y := by
    unfold coefficient
    field_simp
    ring
  change dist (displacement R q x) (displacement R q y) ≤ _ * dist x y
  rw [dist_eq_norm, displacement, displacement, ← sub_smul, norm_smul,
    ← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg hcoef]
  calc
    _ ≤ coefficient R * (6 * R * dist x y) * 3 := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hsum hcoef) norm_diagonal
        (norm_nonneg _) (by positivity)
    _ = _ := by norm_num; exact hscale

/-- The global coordinates used to define the blocking boxes. -/
def coordinates {R : ℝ} (hR : 0 < R) : Space ≃ₜ Space :=
  nearIdentity (displacement R (fun _ => clippedSquare R))
    (displacement_lip hR (fun _ => abs_sub_clippedSquare hR.le))

theorem coordinates_lip {R : ℝ} (hR : 0 < R) : LipschitzWith 2 (coordinates hR) :=
  nearIdentity_lip _ _

theorem coordinates_symm_lip {R : ℝ} (hR : 0 < R) : LipschitzWith 2 (coordinates hR).symm :=
  nearIdentity_symm_lip _ _

theorem coordinates_apply {R : ℝ} (hR : 0 < R) (x : Space) (i : Fin 3)
    (hx : ∀ j, x j ∈ Icc (-R) R) :
    coordinates hR x i = x i + coefficient R * ∑ j, (x j) ^ 2 := by
  have hd : diagonal i = 1 := by fin_cases i <;> rfl
  simp only [coordinates, nearIdentity_apply, displacement, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, hd, mul_one, clippedSquare_eq_sq (hx _)]

private theorem exists_tangent_net {R η : ℝ} (hR : 0 < R) (hη : 0 < η) :
    ∃ (A : Finset ℝ) (hA : A.Nonempty), (∀ a ∈ A, a ∈ Icc (-R) R) ∧
      ∀ x, |maxTangents A hA x - clippedSquare R x| ≤ η := by
  classical
  let d := min 1 (η / 2)
  have hd : 0 < d := lt_min zero_lt_one (half_pos hη)
  have hd₁ : d ≤ 1 := min_le_left _ _
  have hdη : d ≤ η / 2 := min_le_right _ _
  obtain ⟨S, hS, hfin, hcover⟩ := (isCompact_Icc (a := -R) (b := R)).finite_cover_balls hd
  let A := insert (-R) (insert R hfin.toFinset)
  have hA : A.Nonempty := Finset.insert_nonempty _ _
  have hbound : ∀ a ∈ A, a ∈ Icc (-R) R := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact ⟨le_rfl, by linarith⟩
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact ⟨by linarith, le_rfl⟩
    exact hS (hfin.mem_toFinset.mp ha)
  refine ⟨A, hA, hbound, fun x => ?_⟩
  rw [abs_of_nonpos (sub_nonpos.mpr (maxTangents_le hA hbound x)), neg_sub]
  have hbest : ∀ a ∈ A, tangent a x ≤ maxTangents A hA x := fun a ha => Finset.le_sup' (fun a : ℝ => tangent a x) ha
  by_cases hl : x < -R
  · have h := hbest (-R) (Finset.mem_insert_self _ _)
    rw [clippedSquare, clip, min_eq_right (by linarith), max_eq_left hl.le]
    linarith
  by_cases hr : R < x
  · have h := hbest R (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    rw [clippedSquare, clip, min_eq_left hr.le, max_eq_right (by linarith)]
    linarith
  have hx : x ∈ Icc (-R) R := ⟨le_of_not_gt hl, le_of_not_gt hr⟩
  obtain ⟨a, ha⟩ := mem_iUnion.mp (hcover hx)
  obtain ⟨haS, hdist⟩ := mem_iUnion.mp ha
  have haA : a ∈ A := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin.mem_toFinset.mpr haS))
  have hdist' : |x - a| < d := by simpa only [Metric.mem_ball, Real.dist_eq] using hdist
  have hsquare : (x - a) ^ 2 ≤ η := by
    have hs : |x - a| ^ 2 ≤ d := by
      have h' : |x - a| ≤ 1 := hdist'.le.trans hd₁
      have h'' := mul_le_mul_of_nonneg_left h' (abs_nonneg (x - a))
      nlinarith only [h'', hdist'.le]
    rw [sq_abs] at hs
    linarith
  rw [clippedSquare_eq_sq hx]
  calc
    _ ≤ x ^ 2 - tangent a x := sub_le_sub_left (hbest a haA) _
    _ = (x - a) ^ 2 := by unfold tangent; ring
    _ ≤ η := hsquare

/-- A finite cover by closed polyhedra on which a map agrees with affine equivalences. -/
structure AffineCover (f : Space → Space) where
  Piece : Type
  finitePieces : Finite Piece
  Face : Type
  finiteFaces : Finite Face
  lower : Piece → Face → (Space →ᵃ[ℝ] ℝ)
  upper : Piece → Face → (Space →ᵃ[ℝ] ℝ)
  formula : Piece → (Space ≃ᵃ[ℝ] Space)
  covers : ∀ x, ∃ j, ∀ h, lower j h x ≤ upper j h x
  agrees : ∀ j x, (∀ h, lower j h x ≤ upper j h x) → f x = formula j x

/-- The inverse is affine on the images of the forward pieces. -/
def AffineCover.symm {f : Space ≃ₜ Space} (C : AffineCover f) : AffineCover f.symm where
  Piece := C.Piece
  finitePieces := C.finitePieces
  Face := C.Face
  finiteFaces := C.finiteFaces
  lower j h := (C.lower j h).comp (C.formula j).symm.toAffineMap
  upper j h := (C.upper j h).comp (C.formula j).symm.toAffineMap
  formula j := (C.formula j).symm
  covers y := by
    obtain ⟨j, hj⟩ := C.covers (f.symm y)
    have he : C.formula j (f.symm y) = y := (C.agrees j _ hj).symm.trans (f.apply_symm_apply y)
    have hx : (C.formula j).symm y = f.symm y :=
      (congrArg (C.formula j).symm he.symm).trans ((C.formula j).symm_apply_apply _)
    refine ⟨j, fun h => ?_⟩
    change C.lower j h ((C.formula j).symm y) ≤ C.upper j h ((C.formula j).symm y)
    rw [hx]
    exact hj h
  agrees j y h := by
    apply f.injective
    rw [Homeomorph.apply_symm_apply]
    exact ((C.agrees j ((C.formula j).symm y) h).trans ((C.formula j).apply_symm_apply y)).symm

private def tangentAffine (i : Fin 3) (a : ℝ) : Space →ᵃ[ℝ] ℝ :=
  ((2 * a) • EuclideanSpace.projₗ i).toAffineMap + AffineMap.const ℝ Space (-a ^ 2)

private theorem tangentAffine_apply (i : Fin 3) (a : ℝ) (x : Space) :
    tangentAffine i a x = tangent a (x i) := by
  change 2 * a * x i + -(a ^ 2) = 2 * a * x i - a ^ 2
  ring

private def branchAffine (R : ℝ) (a : Fin 3 → ℝ) : Space →ᵃ[ℝ] Space :=
  AffineMap.id ℝ Space +
    ((∑ i, ((2 * a i) • EuclideanSpace.projₗ i : Space →ₗ[ℝ] ℝ)).smulRight
      ((coefficient R) • diagonal)).toAffineMap +
    AffineMap.const ℝ Space ((-coefficient R * ∑ i, (a i) ^ 2) • diagonal)

private theorem branchAffine_apply (R : ℝ) (a : Fin 3 → ℝ) (x : Space) :
    branchAffine R a x = x + displacement R (fun i => tangent (a i)) x := by
  change x + ((∑ i, ((2 * a i) • EuclideanSpace.projₗ i : Space →ₗ[ℝ] ℝ)).smulRight
      (coefficient R • diagonal)) x + ((-coefficient R * ∑ i, (a i) ^ 2) • diagonal) =
    x + displacement R (fun i => tangent (a i)) x
  simp only [LinearMap.smulRight_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    PiLp.projₗ_apply, displacement, tangent, Finset.sum_sub_distrib, smul_smul, add_assoc, ← add_smul]
  congr 2
  ring

private def branchEquiv {R : ℝ} (hR : 0 < R) (a : Fin 3 → ℝ)
    (ha : ∀ i, a i ∈ Icc (-R) R) : Space ≃ᵃ[ℝ] Space :=
  AffineEquiv.ofBijective (φ := branchAffine R a) (by
    let H := nearIdentity (displacement R (fun i => tangent (a i)))
      (displacement_lip hR fun i => tangent_dist (ha i))
    have he : (branchAffine R a : Space → Space) = H := funext (branchAffine_apply R a)
    rw [he]
    exact H.bijective)

private def tangentCoordinates {R : ℝ} (hR : 0 < R) {A : Finset ℝ} (hA : A.Nonempty)
    (hbound : ∀ a ∈ A, a ∈ Icc (-R) R) : Space ≃ₜ Space :=
  nearIdentity (displacement R (fun _ => maxTangents A hA))
    (displacement_lip hR fun _ => abs_sub_maxTangents hA hbound)

private def tangentCoordinates_cover {R : ℝ} (hR : 0 < R) {A : Finset ℝ} (hA : A.Nonempty)
    (hbound : ∀ a ∈ A, a ∈ Icc (-R) R) :
    AffineCover (tangentCoordinates hR hA hbound) where
  Piece := Fin 3 → ↥A
  finitePieces := inferInstance
  Face := Fin 3 × ↥A
  finiteFaces := inferInstance
  lower _ h := tangentAffine h.1 h.2.val
  upper a h := tangentAffine h.1 (a h.1).val
  formula a := branchEquiv hR (fun i => (a i).val) (fun i => hbound _ (a i).property)
  covers x := by
    have ht (i : Fin 3) : ∃ a : ↥A, maxTangents A hA (x i) = tangent a.val (x i) := by
      obtain ⟨a, ha, he⟩ := Finset.exists_mem_eq_sup' hA (fun t => tangent t (x i))
      exact ⟨⟨a, ha⟩, he⟩
    choose a ha using ht
    refine ⟨a, fun h => ?_⟩
    rw [tangentAffine_apply, tangentAffine_apply, ← ha]
    exact Finset.le_sup' (fun c : ℝ => tangent c (x h.1)) h.2.property
  agrees a x h := by
    change x + displacement R (fun _ => maxTangents A hA) x =
      branchAffine R (fun i => (a i).val) x
    rw [branchAffine_apply]
    have he (i : Fin 3) : maxTangents A hA (x i) = tangent (a i).val (x i) := by
      refine le_antisymm (Finset.sup'_le hA _ fun c hc => ?_) (Finset.le_sup' (fun c : ℝ => tangent c (x i)) (a i).property)
      have h' := h (i, ⟨c, hc⟩)
      change tangentAffine i c x ≤ tangentAffine i (a i).val x at h'
      simpa only [tangentAffine_apply] using h'
    simp only [displacement, he]

/-- The coordinate homeomorphism has arbitrarily close bi-Lipschitz PL approximants,
including a finite affine cover for each inverse. -/
theorem exists_affine_approximation {R η : ℝ} (hR : 0 < R) (hη : 0 < η) :
    ∃ G : Space ≃ₜ Space, LipschitzWith 2 G ∧ LipschitzWith 2 G.symm ∧ Nonempty (AffineCover G) ∧
      Nonempty (AffineCover G.symm) ∧ (∀ x, dist (G x) (coordinates hR x) < η) ∧
      ∀ y, dist (G.symm y) ((coordinates hR).symm y) < 2 * η := by
  let e := η / (18 * coefficient R)
  have hcoef := coefficient_pos hR
  have he : 0 < e := div_pos hη (mul_pos (by norm_num) hcoef)
  obtain ⟨A, hA, hbound, happrox⟩ := exists_tangent_net hR he
  let G := tangentCoordinates hR hA hbound
  have hGlip : LipschitzWith 2 G.symm := nearIdentity_symm_lip _ _
  let C := tangentCoordinates_cover hR hA hbound
  have hdist (x : Space) : dist (G x) (coordinates hR x) < η := by
    have hsum : |(∑ i : Fin 3, maxTangents A hA (x i)) -
        ∑ i : Fin 3, clippedSquare R (x i)| ≤ 3 * e := by
      rw [← Finset.sum_sub_distrib]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (by
        calc
          _ ≤ ∑ _i : Fin 3, e := Finset.sum_le_sum fun i _ => happrox (x i)
          _ = _ := by simp)
    change dist (x + displacement R (fun _ => maxTangents A hA) x)
      (x + displacement R (fun _ => clippedSquare R) x) < η
    rw [dist_add_left, dist_eq_norm, displacement, displacement, ← sub_smul, norm_smul,
      ← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_pos hcoef]
    calc
      _ ≤ coefficient R * (3 * e) * 3 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsum hcoef.le) norm_diagonal
          (norm_nonneg _) (by positivity)
      _ = η / 2 := by dsimp [e]; field_simp; norm_num
      _ < η := half_lt_self hη
  refine ⟨G, nearIdentity_lip _ _, hGlip, ⟨C⟩, ⟨C.symm⟩, hdist, fun y => ?_⟩
  have h := hGlip.dist_le_mul y (G ((coordinates hR).symm y))
  rw [Homeomorph.symm_apply_apply, NNReal.coe_ofNat] at h
  have h' := hdist ((coordinates hR).symm y)
  rw [Homeomorph.apply_symm_apply, dist_comm] at h'
  linarith

end

end CookBorromean.Blocking
