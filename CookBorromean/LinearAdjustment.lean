module

public import CookBorromean.CubeShrink
public import Mathlib.LinearAlgebra.Matrix.Transvection
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

set_option backward.privateInPublic true
set_option backward.isDefEq.respectTransparency false


open Set Filter
open scoped Topology BigOperators

namespace CookBorromean

noncomputable section

namespace Blocking.AffineCover

def ofEquiv (e : Space ≃ᵃ[ℝ] Space) : AffineCover (e : Space → Space) :=
  { identity with formula := fun _ => e, agrees := fun _ _ _ => rfl }

end Blocking.AffineCover

namespace LinearAdjustment

/-- A linear map can be realized near zero by a PL homeomorphism supported
in every prescribed open neighborhood of zero. -/
def Realizable (A : Space →ₗ[ℝ] Space) : Prop :=
  ∀ U : Set Space, IsOpen U → 0 ∈ U →
    ∃ h : RelativePL U, ∃ W : Set Space, IsOpen W ∧ 0 ∈ W ∧ EqOn h.homeo A W

theorem realizable_id : Realizable (LinearMap.id : Space →ₗ[ℝ] Space) :=
  fun U _ _ => ⟨RelativePL.refl U, univ, isOpen_univ, mem_univ _, fun _ _ => rfl⟩

theorem Realizable.comp {A B : Space →ₗ[ℝ] Space} (hA : Realizable A) (hB : Realizable B) :
    Realizable (A.comp B) := by
  intro U hU hzero
  obtain ⟨h, W, hW, hw, hh⟩ := hA U hU hzero
  obtain ⟨k, V, hV, hv, hk⟩ := hB U hU hzero
  refine ⟨k.trans h, V ∩ B ⁻¹' W, hV.inter (hW.preimage B.continuous_of_finiteDimensional),
    ⟨hv, by simpa only [mem_preimage, map_zero]⟩, ?_⟩
  intro x hx
  change h.homeo (k.homeo x) = A (B x)
  rw [hk hx.1, hh hx.2]

theorem Realizable.conjugate {A : Space →ₗ[ℝ] Space} (hA : Realizable A)
    (B : Space ≃ₗ[ℝ] Space) :
    Realizable (B.toLinearMap.comp (A.comp B.symm.toLinearMap)) := by
  intro U hU hzero
  let e := B.toAffineEquiv.toHomeomorphOfFiniteDimensional
  have he0 : e 0 = 0 := B.map_zero
  obtain ⟨h, W, hW, hw, hh⟩ := hA (e ⁻¹' U) (hU.preimage e.continuous)
    (by simpa only [mem_preimage, he0])
  refine ⟨(h.conjugate e (Blocking.AffineCover.ofEquiv B.toAffineEquiv)).mono ?_,
    e '' W, e.isOpenMap _ hW, ⟨0, hw, he0⟩, ?_⟩
  · exact image_preimage_subset _ _
  · rintro x ⟨y, hy, rfl⟩
    change e (h.homeo (e.symm (e y))) = e (A (e.symm (e y)))
    rw [e.symm_apply_apply, hh hy]

/-- A sufficiently small linear perturbation can be realized by clipping each
coordinate to the available cube margin. -/
theorem realizable_small (A : Space →ₗ[ℝ] Space)
    (hA : ∀ i x, |A x i - x i| ≤ (1 / 6) * ‖x‖) : Realizable A := by
  intro U hU hzero
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hU 0 hzero
  let d := r / 12
  have hd : 0 < d := by dsimp [d]; positivity
  let Q : Blocking.Cube := ⟨fun _ => -d, 2 * d, by positivity⟩
  have hq0 : (0 : Space) ∈ Q.carrier := fun i => by
    change -d ≤ 0 ∧ 0 ≤ -d + 2 * d
    constructor <;> linarith
  have hQU : Q.carrier ⊆ U := fun x hx => hsub (by
    have he := Q.dist_le hx hq0
    change dist x 0 ≤ 3 * (2 * d) at he
    rw [Metric.mem_ball]
    exact he.trans_lt (by dsimp [d]; linarith))
  let D : Fin 3 → Space →ₗ[ℝ] ℝ :=
    fun i => (EuclideanSpace.projₗ i).comp (A - LinearMap.id)
  let f (i : Fin 3) := (D i).toAffineMap
  have hf (i : Fin 3) (x y : Space) : |f i x - f i y| ≤ (1 / 6) * dist x y := by
    change |D i x - D i y| ≤ _
    rw [← map_sub, dist_eq_norm]
    exact hA i (x - y)
  let W := {x : Space | ∀ i : Fin 3, |x i| < d / 2 ∧ |D i x| < d / 12}
  have hW : IsOpen W := by
    have he : W = ⋂ i : Fin 3, ((fun x : Space => |x i|) ⁻¹' Iio (d / 2) ∩
        (fun x : Space => |D i x|) ⁻¹' Iio (d / 12)) := by ext x; simp [W]
    rw [he]
    exact isOpen_iInter_of_finite fun i =>
      (isOpen_Iio.preimage (continuous_coordinate i).abs).inter
        (isOpen_Iio.preimage (D i).continuous_of_finiteDimensional.abs)
  have hw0 : (0 : Space) ∈ W := by
    intro i
    change |0| < d / 2 ∧ |D i 0| < d / 12
    rw [map_zero, abs_zero]
    constructor <;> positivity
  let h : RelativePL U := ⟨AffineClamp.extend Q f hf, AffineClamp.extendCover Q f hf,
    fun x hx => AffineClamp.extend_fixes Q f hf (fun hx' => hx (hQU (Q.core_subset hx')))⟩
  refine ⟨h, W, hW, hw0, ?_⟩
  intro x hx
  change AffineClamp.extend Q f hf x = A x
  rw [AffineClamp.extend_exact Q f hf]
  · ext i
    change x i + (A x i - x i) = A x i
    ring
  · have hc : (1 / 6) * (d / 2) ≤ AffineClamp.cap Q x := AffineClamp.le_cap Q x (fun i => by
      obtain ⟨hl, hu⟩ := abs_lt.mp (hx i).1
      change -d + d / 2 ≤ x i ∧ x i + d / 2 ≤ -d + 2 * d
      exact ⟨by linarith, by linarith⟩)
    intro i
    change |D i x| ≤ _
    exact (hx i).2.le.trans (by convert hc using 1; ring)

abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ

private def coordinates : Space ≃ₗ[ℝ] (Fin 3 → ℝ) := WithLp.linearEquiv 2 ℝ _

def lin (M : Mat) : Space →ₗ[ℝ] Space :=
  coordinates.symm.toLinearMap.comp ((Matrix.toLin' M).comp coordinates.toLinearMap)

@[simp] theorem lin_apply_coord (M : Mat) (x : Space) (i : Fin 3) :
    lin M x i = ∑ j, M i j * x j := rfl

@[simp] theorem lin_one : lin (1 : Mat) = LinearMap.id := by
  ext x i
  simp [lin_apply_coord, Matrix.one_apply]

theorem lin_mul (A B : Mat) : lin (A * B) = (lin A).comp (lin B) := by
  ext x i
  change ((A * B).mulVec (coordinates x)) i = (A.mulVec (B.mulVec (coordinates x))) i
  rw [Matrix.mulVec_mulVec]

def mat (A : Space →ₗ[ℝ] Space) : Mat :=
  Matrix.toLin'.symm (coordinates.toLinearMap.comp (A.comp coordinates.symm.toLinearMap))

@[simp] theorem lin_mat (A : Space →ₗ[ℝ] Space) : lin (mat A) = A := by
  unfold lin mat
  rw [LinearEquiv.apply_symm_apply]
  ext x i
  change coordinates.symm (coordinates (A (coordinates.symm (coordinates x)))) i = _
  simp

theorem lin_injective : Function.Injective lin := by
  intro M N h
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro x
  funext i
  have he := congrArg (fun L : Space →ₗ[ℝ] Space => coordinates (L (coordinates.symm x)) i) h
  change coordinates (coordinates.symm (Matrix.toLin' M (coordinates (coordinates.symm x)))) i =
    coordinates (coordinates.symm (Matrix.toLin' N (coordinates (coordinates.symm x)))) i at he
  simpa only [LinearEquiv.apply_symm_apply] using he

theorem det_mat_ne_zero (A : Space ≃ₗ[ℝ] Space) : (mat A.toLinearMap).det ≠ 0 := by
  apply Matrix.det_ne_zero_of_right_inverse (B := mat A.symm.toLinearMap)
  apply lin_injective
  rw [lin_mul, lin_mat, lin_mat, lin_one]
  ext x i
  change A (A.symm x) i = x i
  rw [A.apply_symm_apply]

theorem lin_diagonal (d : Fin 3 → ℝ) (x : Space) (i : Fin 3) :
    lin (Matrix.diagonal d) x i = d i * x i := by
  simp [lin_apply_coord, Matrix.diagonal_apply]

private theorem realizable_small_matrix (M : Mat)
    (hM : ∀ i j, |M i j - (1 : Mat) i j| ≤ 1 / 18) : Realizable (lin M) := by
  apply realizable_small
  intro i x
  have he : lin M x i - x i = ∑ j, (M i j - (1 : Mat) i j) * x j := by
    simp only [sub_mul, Finset.sum_sub_distrib, ← lin_apply_coord, lin_one,
      LinearMap.id_apply]
  rw [he]
  have hcoord (j : Fin 3) : |x j| ≤ ‖x‖ := by
    simpa only [PiLp.zero_apply, sub_zero, dist_zero_right] using
      Blocking.coordinate_abs_sub_le x (0 : Space) j
  calc
    _ ≤ ∑ j : Fin 3, |(M i j - (1 : Mat) i j) * x j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin 3, (1 / 18 : ℝ) * ‖x‖ := Finset.sum_le_sum fun j _ => by
      rw [abs_mul]
      exact mul_le_mul (hM i j) (hcoord j) (abs_nonneg _) (by norm_num)
    _ = _ := by simp; ring

private theorem realizable_pow (M : Mat) (hM : Realizable (lin M)) (n : ℕ) :
    Realizable (lin (M ^ n)) := by
  induction n with
  | zero => simpa only [pow_zero, lin_one] using realizable_id
  | succ n ih => simpa only [pow_succ, lin_mul] using ih.comp hM

private theorem realizable_transvection (i j : Fin 3) (hij : i ≠ j) (s : ℝ) :
    Realizable (lin (Matrix.transvection i j s)) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (18 * |s|)
  have hn : 0 < (N : ℝ) := (mul_nonneg (by norm_num) (abs_nonneg _)).trans_lt hN
  let c := s / N
  have hc : |c| ≤ 1 / 18 := by
    dsimp [c]
    rw [abs_div, abs_of_pos hn, div_le_iff₀ hn]
    linarith
  have hm : Realizable (lin (Matrix.transvection i j c)) := realizable_small_matrix _ fun a b => by
    rw [Matrix.transvection, Matrix.add_apply, add_sub_cancel_left]
    by_cases h : i = a ∧ j = b
    · rcases h with ⟨rfl, rfl⟩
      simpa only [Matrix.single_apply_same] using hc
    · rw [Matrix.single_apply_of_ne i j c a b h, abs_zero]
      norm_num
  have hpow (n : ℕ) : (Matrix.transvection i j c) ^ n = Matrix.transvection i j ((n : ℝ) * c) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ih, Matrix.transvection_mul_transvection_same _ _ hij, Nat.cast_succ]
      congr 1
      ring
  have hh := realizable_pow _ hm N
  rw [hpow, mul_comm (N : ℝ), show c * (N : ℝ) = s from div_mul_cancel₀ _ hn.ne'] at hh
  exact hh

private theorem realizable_pos_diag (d : Fin 3 → ℝ) (hd : ∀ i, 0 < d i) :
    Realizable (lin (Matrix.diagonal d)) := by
  let root (n : ℕ) (i : Fin 3) := Real.exp (Real.log (d i) * (1 / ((n : ℝ) + 1)))
  have ht (i : Fin 3) : Tendsto (fun n => root n i) atTop (𝓝 1) := by
    simpa only [mul_zero, Real.exp_zero] using!
      (Real.continuous_exp.tendsto _).comp
        (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (Real.log (d i)))
  have he : ∀ᶠ n in atTop, ∀ i, |root n i - 1| < 1 / 18 :=
    eventually_all.mpr fun i => by
      simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp (ht i) (1 / 18) (by norm_num)
  obtain ⟨n, hn⟩ := he.exists
  have hsmall := realizable_small_matrix (Matrix.diagonal (root n)) fun i j => by
    by_cases h : i = j
    · subst j
      simpa only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq] using (hn i).le
    · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
  have hm := realizable_pow _ hsmall (n + 1)
  have hpow : (Matrix.diagonal (root n)) ^ (n + 1) = Matrix.diagonal d := by
    rw [Matrix.diagonal_pow]
    congr 1
    funext i
    change Real.exp (Real.log (d i) * (1 / ((n : ℝ) + 1))) ^ (n + 1) = d i
    rw [← Real.exp_nat_mul, Nat.cast_add, Nat.cast_one]
    have he : ((n : ℝ) + 1) * (Real.log (d i) * (1 / ((n : ℝ) + 1))) = Real.log (d i) := by
      field_simp
    rw [he, Real.exp_log (hd i)]
  rwa [hpow] at hm

def Sign (d : Fin 3 → ℝ) : Prop := ∀ i, d i = 1 ∨ d i = -1

theorem sign_square {d : Fin 3 → ℝ} (hd : Sign d) :
    Matrix.diagonal d * Matrix.diagonal d = (1 : Mat) := by
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  rcases hd i with hi | hi <;> simp [hi]

private def signEquiv {d : Fin 3 → ℝ} (hd : Sign d) : Space ≃ₗ[ℝ] Space :=
  LinearEquiv.ofInvolutive (lin (Matrix.diagonal d)) fun x => by
    change ((lin (Matrix.diagonal d)).comp (lin (Matrix.diagonal d))) x = x
    rw [← lin_mul, sign_square hd, lin_one, LinearMap.id_apply]

private theorem signEquiv_linear {d : Fin 3 → ℝ} (hd : Sign d) :
    (signEquiv hd).toLinearMap = lin (Matrix.diagonal d) := rfl

private theorem signEquiv_symm_linear {d : Fin 3 → ℝ} (hd : Sign d) :
    (signEquiv hd).symm.toLinearMap = lin (Matrix.diagonal d) := rfl

/-- Every invertible linear matrix can be realized after a reflection in some
of the coordinate axes. The reflections preserve the symmetric cube. -/
theorem exists_sign_realizable (M : Mat) (hM : M.det ≠ 0) :
    ∃ d, Sign d ∧ Realizable (lin (M * Matrix.diagonal d)) := by
  apply Matrix.diagonal_transvection_induction_of_det_ne_zero _ M hM
  · intro d hd
    let s (i : Fin 3) : ℝ := if 0 ≤ d i then 1 else -1
    have hs : Sign s := fun i => by dsimp [s]; split <;> simp
    have hn (i : Fin 3) : d i ≠ 0 := by
      rw [Matrix.det_diagonal] at hd
      exact fun hi => hd (Finset.prod_eq_zero (Finset.mem_univ i) hi)
    have he (i : Fin 3) : d i * s i = |d i| := by
      dsimp [s]
      split_ifs with hi
      · simp [abs_of_nonneg hi]
      · simp [abs_of_neg (lt_of_not_ge hi)]
    refine ⟨s, hs, ?_⟩
    rw [Matrix.diagonal_mul_diagonal]
    change Realizable (lin (Matrix.diagonal (fun i => d i * s i)))
    simp_rw [he]
    exact realizable_pos_diag _ fun i => abs_pos.mpr (hn i)
  · intro t
    refine ⟨fun _ => 1, fun _ => Or.inl rfl, ?_⟩
    rw [Matrix.diagonal_one, mul_one]
    exact realizable_transvection t.i t.j t.hij t.c
  · intro A B _ _ hA hB
    obtain ⟨s, hs, hAs⟩ := hA
    obtain ⟨t, ht, hBt⟩ := hB
    have ht' := hBt.conjugate (signEquiv hs)
    rw [signEquiv_linear, signEquiv_symm_linear, ← lin_mul, ← lin_mul] at ht'
    have h := hAs.comp ht'
    rw [← lin_mul] at h
    refine ⟨fun i => t i * s i, fun i => ?_, ?_⟩
    · rcases ht i with he | he <;> rcases hs i with hh | hh <;> simp [he, hh]
    · have he : (A * Matrix.diagonal s) *
          (Matrix.diagonal s * ((B * Matrix.diagonal t) * Matrix.diagonal s)) =
          A * B * Matrix.diagonal (fun i => t i * s i) := by
        rw [← mul_assoc (A * Matrix.diagonal s), mul_assoc A, sign_square hs, mul_one,
          mul_assoc A, mul_assoc B, Matrix.diagonal_mul_diagonal, ← mul_assoc A]
      rwa [he] at h

end LinearAdjustment
end
end CookBorromean
