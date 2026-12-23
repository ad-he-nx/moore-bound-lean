module

public import CookBorromean.Coordinates
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option backward.isDefEq.respectTransparency false


/-! Metric separation and link homotopy lemmas used by the clearance argument. -/

open Set

namespace CookBorromean

noncomputable section

theorem minSeparation_le_dist {A B : Set Space} {x y : Space} (hx : x ∈ A) (hy : y ∈ B) :
    minSeparation A B ≤ dist x y :=
  csInf_le ⟨0, by rintro _ ⟨_, _, _, _, rfl⟩; exact dist_nonneg⟩ ⟨x, hx, y, hy, rfl⟩

theorem exists_minSeparation_pair {A B : Set Space} (hA : IsCompact A) (hB : IsCompact B)
    (hneA : A.Nonempty) (hneB : B.Nonempty) :
    ∃ x ∈ A, ∃ y ∈ B, dist x y = minSeparation A B := by
  let d : Space × Space → ℝ := fun p => dist p.1 p.2
  have hd : Continuous d := continuous_fst.dist continuous_snd
  obtain ⟨v, hv⟩ := ((hA.prod hB).image hd).exists_isLeast ((hneA.prod hneB).image d)
  have heq : minSeparation A B = sInf (d '' (A ×ˢ B)) := by
    unfold minSeparation
    congr 1
    ext w
    constructor
    · rintro ⟨x, hx, y, hy, he⟩
      exact ⟨(x, y), ⟨hx, hy⟩, he⟩
    · rintro ⟨⟨x, y⟩, hxy, he⟩
      exact ⟨x, hxy.1, y, hxy.2, he⟩
  obtain ⟨⟨x, y⟩, hxy, he⟩ := hv.1
  rw [heq, hv.csInf_eq]
  exact ⟨x, hxy.1, y, hxy.2, he⟩

theorem minSeparation_pos_of_disjoint {A B : Set Space} (hA : IsCompact A) (hB : IsCompact B)
    (hneA : A.Nonempty) (hneB : B.Nonempty) (hAB : Disjoint A B) : 0 < minSeparation A B := by
  obtain ⟨x, hx, y, hy, he⟩ := exists_minSeparation_pair hA hB hneA hneB
  rw [← he, dist_pos]
  intro h
  exact Set.disjoint_left.mp hAB hx (h ▸ hy)

theorem minSeparation_isometry_image {A B : Set Space} (g : RigidMotion) :
    minSeparation (g '' A) (g '' B) = minSeparation A B := by
  unfold minSeparation
  congr 1
  ext d
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, he⟩
    exact ⟨x, hx, y, hy, (g.dist_eq x y).symm.trans he⟩
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨g x, ⟨x, hx, rfl⟩, g y, ⟨y, hy, rfl⟩, g.dist_eq x y⟩

@[simp] theorem rigidPlacement_apply {ι : Type*} (P : EmbeddedCircle) (g : ι → RigidMotion)
    (i : ι) (s : Circle) : rigidPlacement P g i s = g i (P.toLoop s) := rfl

theorem rigidPlacement_range {ι : Type*} (P : EmbeddedCircle) (g : ι → RigidMotion) (i : ι) :
    Set.range (rigidPlacement P g i) = g i '' P.carrier :=
  Set.range_comp (g i) P.toLoop

namespace LinkHomotopy

def refl {ι : Type*} (L : ι → Loop) (h : PairwiseDisjointComponents L) : LinkHomotopy L L where
  component i := .refl (L i)
  disjointAt _ := h

def symm {ι : Type*} {L₀ L₁ : ι → Loop} (H : LinkHomotopy L₀ L₁) : LinkHomotopy L₁ L₀ where
  component i := (H.component i).symm
  disjointAt t := H.disjointAt (unitInterval.symm t)

noncomputable def trans {ι : Type*} {L₀ L₁ L₂ : ι → Loop} (H : LinkHomotopy L₀ L₁)
    (G : LinkHomotopy L₁ L₂) : LinkHomotopy L₀ L₂ where
  component i := (H.component i).trans (G.component i)
  disjointAt t := by
    intro i j hij
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · simpa only [ContinuousMap.Homotopy.trans_apply, dif_pos ht] using
        H.disjointAt ⟨2 * (t : ℝ), (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1, ht⟩⟩ hij
    · simpa only [ContinuousMap.Homotopy.trans_apply, dif_neg ht] using
        G.disjointAt ⟨2 * (t : ℝ) - 1,
          unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.mp ht).le, t.2.2⟩⟩ hij

end LinkHomotopy

/-- Straight interpolation in ambient Euclidean space. -/
def straightHomotopy (f g : Loop) : ContinuousMap.Homotopy f g where
  toFun ts := (1 - ts.1.val) • (f ts.2 - g ts.2) + g ts.2
  continuous_toFun :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      ((f.continuous.comp continuous_snd).sub (g.continuous.comp continuous_snd))).add
      (g.continuous.comp continuous_snd)
  map_zero_left s := by
    change (1 - (0 : ℝ)) • (f s - g s) + g s = f s
    simp
  map_one_left s := by
    change (1 - (1 : ℝ)) • (f s - g s) + g s = g s
    simp

theorem straightHomotopy_dist_target (f g : Loop) (t : unitInterval) (s : Circle) :
    dist (straightHomotopy f g (t, s)) (g s) ≤ dist (f s) (g s) := by
  have ht : 0 ≤ 1 - t.val := sub_nonneg.mpr t.2.2
  rw [dist_eq_norm, dist_eq_norm]
  change ‖(1 - t.val) • (f s - g s) + g s - g s‖ ≤ ‖f s - g s‖
  rw [add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
  exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ t.2.1)

theorem straightHomotopy_mem_closedBall {f g : Loop} {c : Space} {r : ℝ}
    (t : unitInterval) (s : Circle) (hf : f s ∈ Metric.closedBall c r)
    (hg : g s ∈ Metric.closedBall c r) : straightHomotopy f g (t, s) ∈ Metric.closedBall c r := by
  change (1 - t.val) • (f s - g s) + g s ∈ Metric.closedBall c r
  have he : (1 - t.val) • (f s - g s) + g s = (1 - t.val) • f s + t.val • g s := by
    have hcancel : g s - (1 - t.val) • g s = t.val • g s := by
      rw [sub_smul, one_smul, sub_sub_cancel]
    rw [smul_sub, sub_add_eq_add_sub, add_sub_assoc, hcancel]
  rw [he]
  exact convex_closedBall c r hf hg (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel _ _)

private theorem norm_point_complex (z : ℂ) : ‖point z.re z.im 0‖ = ‖z‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [Fin.sum_univ_three, Real.norm_eq_abs, pow_two]

/-- The standard round parametrization used for the split unlink endpoint. -/
def roundParam (c : Space) (r : ℝ) : Loop :=
  ⟨fun z => c + r • point (z : ℂ).re (z : ℂ).im 0,
    continuous_const.add ((continuous_const (y := r)).smul (continuous_point
      (Complex.continuous_re.comp continuous_subtype_val)
      (Complex.continuous_im.comp continuous_subtype_val) (continuous_const (y := (0 : ℝ)))))⟩

theorem roundParam_isEmbedding (c : Space) {r : ℝ} (hr : 0 < r) :
    Topology.IsEmbedding (roundParam c r) := by
  apply Topology.IsClosedEmbedding.isEmbedding
  apply (roundParam c r).continuous.isClosedEmbedding
  intro z w h
  apply Subtype.ext
  apply Complex.ext
  · have he := congrArg (fun p : Space => p 0) h
    change (c + r • point (z : ℂ).re (z : ℂ).im 0) 0 =
      (c + r • point (w : ℂ).re (w : ℂ).im 0) 0 at he
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, point_x] at he
    exact mul_left_cancel₀ hr.ne' (add_left_cancel he)
  · have he := congrArg (fun p : Space => p 1) h
    change (c + r • point (z : ℂ).re (z : ℂ).im 0) 1 =
      (c + r • point (w : ℂ).re (w : ℂ).im 0) 1 at he
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, point_y] at he
    exact mul_left_cancel₀ hr.ne' (add_left_cancel he)

theorem range_roundParam (c : Space) {r : ℝ} (hr : 0 < r) :
    Set.range (roundParam c r) = roundCircle c r := by
  ext p
  constructor
  · rintro ⟨z, rfl⟩
    change dist (c + r • point (z : ℂ).re (z : ℂ).im 0) c = r ∧
      (c + r • point (z : ℂ).re (z : ℂ).im 0) 2 = c 2
    constructor
    · rw [dist_eq_norm, add_sub_cancel_left, norm_smul, norm_point_complex, Circle.norm_coe,
        mul_one, Real.norm_eq_abs, abs_of_pos hr]
    · simp [PiLp.add_apply, PiLp.smul_apply]
  · rintro ⟨hp, hz⟩
    let v := p - c
    let z : ℂ := ⟨r⁻¹ * v 0, r⁻¹ * v 1⟩
    have hv : point z.re z.im 0 = r⁻¹ • v := by
      apply point_ext
      · rfl
      · rfl
      · change point z.re z.im 0 2 = r⁻¹ * (p 2 - c 2)
        rw [point_z, show p 2 = c 2 from hz, sub_self, mul_zero]
    have hvnorm : ‖v‖ = r := by simpa only [v, dist_eq_norm] using hp
    have hn : ‖z‖ = 1 := by
      rw [← norm_point_complex, hv, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hr,
        hvnorm, inv_mul_cancel₀ hr.ne']
    let w : Circle := ⟨z, mem_sphere_zero_iff_norm.mpr hn⟩
    refine ⟨w, ?_⟩
    change c + r • point z.re z.im 0 = p
    rw [hv, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    change c + (p - c) = p
    rw [add_comm c, sub_add_cancel]

theorem roundParam_mem_closedBall (c : Space) {r : ℝ} (hr : 0 < r) (z : Circle) :
    roundParam c r z ∈ Metric.closedBall c r := by
  have h : roundParam c r z ∈ roundCircle c r := range_roundParam c hr ▸ mem_range_self z
  exact (show dist (roundParam c r z) c = r from h.1).le

end

end CookBorromean
