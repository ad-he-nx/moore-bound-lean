module

public import CookBorromean.Coordinates
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Normed.Affine.MazurUlam

@[expose] public section

set_option backward.privateInPublic true
set_option backward.isDefEq.respectTransparency false


/-! Three angles and two discrete signs cover the orthogonal group in three dimensions. -/

open Set
open scoped ContDiff RealInnerProductSpace

namespace CookBorromean.PoseParameters

noncomputable section

private def sign (b : Bool) : ℝ := if b then -1 else 1

private def axis (i : Fin 3) : Space := EuclideanSpace.single i 1

private def spherePoint (a b : ℝ) : Space :=
  point (Real.cos a) (Real.sin a * Real.cos b) (Real.sin a * Real.sin b)

private theorem exists_angle {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) :
    ∃ θ, Real.cos θ = x ∧ Real.sin θ = y := by
  let z : ℂ := ⟨x, y⟩
  have hz : ‖z‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm]
    simpa [Complex.normSq, z, pow_two] using h
  let w : Circle := ⟨z, mem_sphere_zero_iff_norm.mpr hz⟩
  refine ⟨Complex.arg z, ?_⟩
  have he := congrArg (fun u : Circle => (u : ℂ)) (Circle.exp_arg w)
  change (Circle.exp (Complex.arg z) : ℂ) = z at he
  rw [Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at he
  exact ⟨by simpa [w, z, -Complex.ofReal_cos, -Complex.ofReal_sin] using! congrArg Complex.re he,
    by simpa [w, z, -Complex.ofReal_cos, -Complex.ofReal_sin] using! congrArg Complex.im he⟩

private theorem square_norm (x : Space) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [Real.norm_eq_abs]

private theorem spherePoint_surj (x : Space) (hx : ‖x‖ = 1) : ∃ a b, spherePoint a b = x := by
  have hx' := square_norm x
  rw [hx, one_pow] at hx'
  have hx₀ : x 0 ∈ Icc (-1 : ℝ) 1 := ⟨by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)],
    by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]⟩
  let a := Real.arccos (x 0)
  have ha : Real.cos a = x 0 := Real.cos_arccos hx₀.1 hx₀.2
  have he := Real.sin_sq_add_cos_sq a
  rw [ha] at he
  by_cases h : Real.sin a = 0
  · rw [h] at he
    have h₁ : x 1 = 0 := by nlinarith [sq_nonneg (x 2)]
    have h₂ : x 2 = 0 := by nlinarith [sq_nonneg (x 1)]
    exact ⟨a, 0, point_ext ha (by simp [spherePoint, h, h₁]) (by simp [spherePoint, h, h₂])⟩
  · have hh : (x 1 / Real.sin a) ^ 2 + (x 2 / Real.sin a) ^ 2 = 1 := by
      rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (pow_ne_zero _ h)]
      linarith
    obtain ⟨b, hb₁, hb₂⟩ := exists_angle hh
    refine ⟨a, b, point_ext ha ?_ ?_⟩
    · change Real.sin a * Real.cos b = _
      rw [hb₁]
      field_simp
    · change Real.sin a * Real.sin b = _
      rw [hb₂]
      field_simp

private def planeMap (s e : ℝ) (a : ℝ) (x : Space) : Space :=
  point (s * x 0) (Real.cos a * x 1 - e * Real.sin a * x 2)
    (Real.sin a * x 1 + e * Real.cos a * x 2)

private def mirror (v x : Space) : Space :=
  x - (2 * inner ℝ v x / inner ℝ v v) • v

private theorem mirror_eq (v x : Space) :
    mirror v x = (ℝ ∙ v)ᗮ.reflection x := by
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  simp only [mirror, real_inner_self_eq_norm_sq, neg_sub, two_smul]
  rw [← add_smul]
  congr 1
  congr 1
  change (2 * inner ℝ v x / ‖v‖ ^ 2 : ℝ) = inner ℝ v x / ‖v‖ ^ 2 + inner ℝ v x / ‖v‖ ^ 2
  ring

private theorem inner_coordinates (x y : Space) :
    inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [RCLike.inner_apply, mul_comm]

private theorem orthogonal_plane_form (L : Space ≃ₗᵢ[ℝ] Space) (s : Bool)
    (h₀ : L (axis 0) = sign s • axis 0) :
    ∃ (e : Bool) (θ : ℝ), ∀ x, L x = planeMap (sign s) (sign e) θ x := by
  let u := L (axis 1)
  let v := L (axis 2)
  have hu : u 0 = 0 := by
    have h := L.inner_map_map (axis 0) (axis 1)
    rw [h₀, inner_coordinates, inner_coordinates] at h
    simp [axis, PiLp.single_apply] at h
    cases s <;> simpa [sign] using! h
  have hv : v 0 = 0 := by
    have h := L.inner_map_map (axis 0) (axis 2)
    rw [h₀, inner_coordinates, inner_coordinates] at h
    simp [axis, PiLp.single_apply] at h
    cases s <;> simpa [sign] using! h
  have hu' : u 1 ^ 2 + u 2 ^ 2 = 1 := by
    have h := square_norm u
    rw [show ‖u‖ = 1 by simp [u, axis], hu] at h
    linarith
  have hv' : v 1 ^ 2 + v 2 ^ 2 = 1 := by
    have h := square_norm v
    rw [show ‖v‖ = 1 by simp [v, axis], hv] at h
    linarith
  have huv : u 1 * v 1 + u 2 * v 2 = 0 := by
    have h := L.inner_map_map (axis 1) (axis 2)
    change inner ℝ u v = _ at h
    rw [inner_coordinates, inner_coordinates, hu, hv] at h
    simpa [axis, PiLp.single_apply] using h
  let d := u 1 * v 2 - u 2 * v 1
  have hd : d ^ 2 = 1 := by
    dsimp [d]
    linear_combination (v 1 ^ 2 + v 2 ^ 2) * hu' + hv' -
      (u 1 * v 1 + u 2 * v 2) * huv
  have hv₁ : v 1 = -d * u 2 := by
    dsimp [d]
    linear_combination -v 1 * hu' + u 1 * huv
  have hv₂ : v 2 = d * u 1 := by
    dsimp [d]
    linear_combination -v 2 * hu' + u 2 * huv
  have hsign : ∃ e, d = sign e := by
    have hh : (d - 1) * (d + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hh with hh | hh
    · exact ⟨false, by simp [sign]; linarith⟩
    · exact ⟨true, by simp [sign]; linarith⟩
  obtain ⟨e, he⟩ := hsign
  obtain ⟨θ, hcos, hsin⟩ := exists_angle hu'
  refine ⟨e, θ, fun x => ?_⟩
  have hx : ∑ i : Fin 3, x i • axis i = x := by
    simpa only [axis, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using
      (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr x
  conv_lhs => rw [← hx]
  rw [map_sum, Fin.sum_univ_three]
  simp only [map_smul, h₀]
  change x 0 • (sign s • axis 0) + x 1 • u + x 2 • v = _
  apply point_ext <;>
    simp [axis, planeMap, PiLp.single_apply, PiLp.smul_apply, PiLp.add_apply,
      hcos, hsin, hu, hv, hv₁, hv₂, he] <;> ring

/-- Three angles, a translation, a scale, and a spare coordinate for the level. -/
abbrev Parameters := (ℝ × ℝ × ℝ) × Space × ℝ × ℝ

private def normal (s : Bool) (p : Parameters) : Space :=
  sign s • axis 0 - spherePoint p.1.1 p.1.2.1

def evaluate (s e : Bool) (p : Parameters) (x : Space) : Space :=
  p.2.2.1 • mirror (normal s p) (planeMap (sign s) (sign e) p.1.2.2 x) + p.2.1

def domain (s : Bool) : Set Parameters := {p | normal s p ≠ 0}

theorem isOpen_domain (s : Bool) : IsOpen (domain s) := by
  apply isOpen_ne_fun _ continuous_const
  apply continuous_const.sub
  apply continuous_point
  · exact Real.continuous_cos.comp continuous_fst.fst
  · exact (Real.continuous_sin.comp continuous_fst.fst).mul
      (Real.continuous_cos.comp continuous_fst.snd.fst)
  · exact (Real.continuous_sin.comp continuous_fst.fst).mul
      (Real.continuous_sin.comp continuous_fst.snd.fst)

private theorem smooth_point {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g h : E → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hh : ContDiff ℝ 1 h) :
    ContDiff ℝ 1 (fun x => point (f x) (g x) (h x)) := by
  have H (i : Fin 3) : ContDiff ℝ 1 (fun x => point (f x) (g x) (h x) i) := by
    fin_cases i <;> first | exact hf | exact hg | exact hh
  exact ((EuclideanSpace.equiv (Fin 3) ℝ).symm).contDiff.comp (contDiff_pi.mpr H)

theorem contDiffOn_evaluate (s e : Bool) (x : Space) :
    ContDiffOn ℝ 1 (fun p : Parameters => evaluate s e p x) (domain s) := by
  have ha : ContDiff ℝ 1 (fun p : Parameters => p.1.1) := contDiff_fst.fst
  have hb : ContDiff ℝ 1 (fun p : Parameters => p.1.2.1) := contDiff_fst.snd.fst
  have hc : ContDiff ℝ 1 (fun p : Parameters => p.1.2.2) := contDiff_fst.snd.snd
  have hn : ContDiff ℝ 1 (normal s) := contDiff_const.sub
    (smooth_point (Real.contDiff_cos.comp ha)
      ((Real.contDiff_sin.comp ha).mul (Real.contDiff_cos.comp hb))
      ((Real.contDiff_sin.comp ha).mul (Real.contDiff_sin.comp hb)))
  have hx : ContDiff ℝ 1 (fun p : Parameters => planeMap (sign s) (sign e) p.1.2.2 x) :=
    smooth_point contDiff_const
      (((Real.contDiff_cos.comp hc).mul contDiff_const).sub
        ((contDiff_const.mul (Real.contDiff_sin.comp hc)).mul contDiff_const))
      (((Real.contDiff_sin.comp hc).mul contDiff_const).add
        ((contDiff_const.mul (Real.contDiff_cos.comp hc)).mul contDiff_const))
  have hd : ContDiff ℝ 1 (fun p => inner ℝ (normal s p) (normal s p)) := hn.inner ℝ hn
  have hq : ContDiffOn ℝ 1 (fun p => 2 * inner ℝ (normal s p)
      (planeMap (sign s) (sign e) p.1.2.2 x) / inner ℝ (normal s p) (normal s p)) (domain s) :=
    (contDiff_const.mul (hn.inner ℝ hx)).contDiffOn.div hd.contDiffOn fun p hp => by
      rw [real_inner_self_eq_norm_sq]
      exact pow_ne_zero _ (norm_ne_zero_iff.mpr hp)
  exact (contDiff_snd.snd.fst.contDiffOn.smul (hx.contDiffOn.sub (hq.smul hn.contDiffOn))).add
    contDiff_snd.fst.contDiffOn

theorem exists_parameters (g : RigidMotion) (r c : ℝ) :
    ∃ s e p, p ∈ domain s ∧ p.2.2.2 = c ∧ ∀ x, evaluate s e p x = g (r • x) := by
  let L := g.toRealLinearIsometryEquiv
  let a := L (axis 0)
  have ha : ‖a‖ = 1 := by simp [a, axis]
  obtain ⟨α, β, hab⟩ := spherePoint_surj a ha
  have hs : ∃ s, sign s • axis 0 ≠ a := by
    by_cases he : axis 0 = a
    · refine ⟨true, fun h => ?_⟩
      have h' := congrArg (fun x : Space => x 0) (h.trans he.symm)
      norm_num [sign, axis, PiLp.smul_apply, PiLp.single_apply] at h'
    · exact ⟨false, by simpa [sign] using he⟩
  obtain ⟨s, hs⟩ := hs
  let v := sign s • axis 0 - a
  let R := (ℝ ∙ v)ᗮ.reflection
  have hR : R (sign s • axis 0) = a := by
    apply Submodule.reflection_sub
    cases s <;> simp [sign, axis, ha]
  have hR' : R a = sign s • axis 0 := by rw [← hR, Submodule.reflection_reflection]
  obtain ⟨e, θ, hθ⟩ := orthogonal_plane_form (L.trans R) s hR'
  let p : Parameters := ((α, β, θ), g 0, r, c)
  have hp : normal s p = v := by simp [normal, p, hab, v]
  refine ⟨s, e, p, show normal s p ≠ 0 by rw [hp]; exact sub_ne_zero.mpr hs, rfl, fun x => ?_⟩
  rw [evaluate, hp, mirror_eq]
  change r • R (planeMap (sign s) (sign e) θ x) + g 0 = _
  rw [← hθ, LinearIsometryEquiv.trans_apply, Submodule.reflection_reflection, ← L.map_smul]
  exact sub_add_cancel _ _

end
end CookBorromean.PoseParameters
