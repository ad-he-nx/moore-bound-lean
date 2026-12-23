module

public import CookBorromean.PoseParameters
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Topology.MetricSpace.HausdorffDimension

@[expose] public section

set_option backward.privateInPublic true
set_option backward.isDefEq.respectTransparency false


/-! For fixed distinct sample points the coefficients admitting a common
coordinate level after a similarity form a Lebesgue-null set. -/

open Set MeasureTheory Module
open scoped NNReal ENNReal ContDiff Polynomial Matrix MeasureTheory

namespace CookBorromean.Blocking.NinePoints

noncomputable section

set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

private abbrev Direction := Fin (2 * 9 * 9 + 1)
private abbrev Coeffs (n : ℕ) := (Direction × Fin n) → ℝ
abbrev Coefficients := Coeffs 9

private def projection (k : Direction) (x : Space) : ℝ :=
  x 0 + (k.val : ℝ) * x 1 + (k.val : ℝ) ^ 2 * x 2

def perturb {n : ℕ} (Q : Coeffs n) (x : Space) : ℝ :=
  ∑ k : Direction, ∑ j : Fin n, Q (k, j) * projection k x ^ j.val

private theorem contDiffOn_projection {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E → Space} {D : Set E} (hu : ContDiffOn ℝ 1 u D) (k : Direction) :
    ContDiffOn ℝ 1 (fun x => projection k (u x)) D := by
  have h (i : Fin 3) : ContDiffOn ℝ 1 (fun x => u x i) D :=
    (contDiff_piLp_apply 2 (i := i)).comp_contDiffOn hu
  exact ((h 0).add (contDiffOn_const.mul (h 1))).add (contDiffOn_const.mul (h 2))

theorem continuous_perturb : Continuous (fun p : Coefficients × Space => perturb p.1 p.2) := by
  unfold perturb
  apply continuous_finset_sum _ (fun k _ => continuous_finset_sum _ fun j _ => ?_)
  have h := contDiffOn_projection
    (D := (univ : Set (Coefficients × Space))) contDiff_snd.contDiffOn k
  exact ((continuous_apply _).comp continuous_fst).mul ((continuousOn_univ.mp h.continuousOn).pow _)

private theorem smooth_lip_on_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → ℝ} (hf : ContDiff ℝ 1 f) (R : ℝ) :
    ∃ L : ℝ≥0, LipschitzOnWith L f (Metric.closedBall 0 R) := by
  have hc := hf.continuous_fderiv (by norm_num)
  obtain ⟨L, hL⟩ := ((isCompact_closedBall (0 : E) R).image hc).isBounded.exists_norm_le
  refine ⟨Real.toNNReal L, Convex.lipschitzOnWith_of_nnnorm_fderiv_le
    (fun x _ => hf.differentiable (by norm_num) x) (fun x hx => ?_) (convex_closedBall _ _)⟩
  exact (hL _ (mem_image_of_mem _ hx)).trans (Real.le_coe_toNNReal _)

theorem exists_small_coefficients (R : ℝ) :
    ∃ ε > 0, ∀ Q : Coefficients, ‖Q‖ < ε →
      LipschitzOnWith (1 / 8)
        (fun x : Fin 3 → ℝ => perturb Q ((EuclideanSpace.equiv (Fin 3) ℝ).symm x))
        (Metric.closedBall 0 R) := by
  let W := Fin 3 → ℝ
  let L (k : Direction) (j : Fin 9) (x : W) :=
    projection k ((EuclideanSpace.equiv (Fin 3) ℝ).symm x) ^ j.val
  have hL (k : Direction) (j : Fin 9) : ContDiff ℝ 1 (L k j) := by
    have h := contDiffOn_projection
      (D := (univ : Set W)) ((EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.contDiffOn) k
    exact contDiffOn_univ.mp (h.pow j.val)
  choose K hK using fun k j => smooth_lip_on_ball (hL k j) R
  let M : ℝ := ∑ k : Direction, ∑ j : Fin 9, (K k j : ℝ)
  have hM : 0 ≤ M := by unfold M; positivity
  refine ⟨1 / (8 * (M + 1)), by positivity, fun Q hQ => ?_⟩
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  change dist (∑ k, ∑ j, Q (k, j) * L k j x) (∑ k, ∑ j, Q (k, j) * L k j y) ≤ _
  rw [Real.dist_eq, ← Finset.sum_sub_distrib]
  have hsum (k : Direction) :
      |(∑ j, Q (k, j) * L k j x) - ∑ j, Q (k, j) * L k j y| ≤
      ∑ j, ‖Q‖ * (K k j : ℝ) * dist x y := by
    rw [← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro j _
    rw [← mul_sub, abs_mul, mul_assoc]
    have h := (hK k j).dist_le_mul x hx y hy
    rw [Real.dist_eq] at h
    exact mul_le_mul (norm_le_pi_norm Q (k, j)) h (abs_nonneg _) (norm_nonneg _)
  calc
    _ ≤ ∑ k : Direction, |(∑ j, Q (k, j) * L k j x) - ∑ j, Q (k, j) * L k j y| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Direction, ∑ j : Fin 9, ‖Q‖ * (K k j : ℝ) * dist x y :=
      Finset.sum_le_sum fun k _ => hsum k
    _ = ‖Q‖ * M * dist x y := by simp only [Finset.sum_mul, Finset.mul_sum, M]
    _ ≤ ↑(1 / 8 : ℝ≥0) * dist x y := by
      apply mul_le_mul_of_nonneg_right _ dist_nonneg
      have hQ' := (lt_div_iff₀ (show 0 < 8 * (M + 1) by positivity)).mp hQ
      norm_num
      nlinarith only [hQ', norm_nonneg Q]

private def differencePolynomial (x y : Space) : ℝ[X] :=
  Polynomial.C (x 0 - y 0) + Polynomial.C (x 1 - y 1) * Polynomial.X +
    Polynomial.C (x 2 - y 2) * Polynomial.X ^ 2

private theorem differencePolynomial_ne {x y : Space} (h : x ≠ y) :
    differencePolynomial x y ≠ 0 := by
  intro he
  apply h
  apply point_ext
  · have hc := congrArg (fun p : ℝ[X] => p.coeff 0) he
    simp only [differencePolynomial, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at hc
    norm_num at hc
    exact sub_eq_zero.mp hc
  · have hc := congrArg (fun p : ℝ[X] => p.coeff 1) he
    simp only [differencePolynomial, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at hc
    norm_num at hc
    exact sub_eq_zero.mp hc
  · have hc := congrArg (fun p : ℝ[X] => p.coeff 2) he
    simp only [differencePolynomial, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at hc
    norm_num at hc
    exact sub_eq_zero.mp hc

private theorem degree_bound (x y : Space) : (differencePolynomial x y).natDegree ≤ 2 := by
  unfold differencePolynomial
  apply Polynomial.natDegree_add_le_of_degree_le
  · apply Polynomial.natDegree_add_le_of_degree_le
    · simp
    · exact Polynomial.natDegree_mul_le.trans (by simp)
  · exact Polynomial.natDegree_mul_le.trans (by simp)

private theorem exists_separating_direction {u : Fin 9 → Space} (hu : Function.Injective u) :
    ∃ k : Direction, Function.Injective (fun j => projection k (u j)) := by
  classical
  let R (p : Fin 9 × Fin 9) := (differencePolynomial (u p.1) (u p.2)).roots.toFinset
  let S := Finset.univ.biUnion R
  have hS : S.card ≤ 2 * 9 * 9 := by
    refine (Finset.card_biUnion_le).trans ?_
    calc
      _ ≤ ∑ _p : Fin 9 × Fin 9, 2 := Finset.sum_le_sum fun p _ =>
        (Polynomial.card_le_degree_of_subset_roots (Multiset.dedup_subset _)).trans (degree_bound _ _)
      _ = _ := by norm_num
  let encode (k : Direction) : ℝ := k.val
  have hinj : Function.Injective encode := fun _ _ h => Fin.ext (Nat.cast_injective h)
  obtain ⟨k, hk⟩ : ∃ k : Direction, encode k ∉ S := by
    by_contra! h
    have H := Finset.card_le_card (s := Finset.univ.image encode) (t := S) (by
      rintro x hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
      exact h j)
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at H
    omega
  refine ⟨k, fun i j he => ?_⟩
  by_contra hne
  apply hk
  apply Finset.mem_biUnion.mpr
  refine ⟨(i, j), Finset.mem_univ _, Multiset.mem_toFinset.mpr
    ((Polynomial.mem_roots (differencePolynomial_ne (fun h => hne (hu h)))).mpr ?_)⟩
  simp only [Polynomial.IsRoot, differencePolynomial, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow, encode]
  unfold projection at he
  linear_combination he

variable {n : ℕ}

private abbrev Rest (k : Direction) (n : ℕ) := {j : Direction // j ≠ k} × Fin n

private def otherTerms (k : Direction) (b : Rest k n → ℝ) (x : Space) : ℝ :=
  ∑ j : Rest k n, b j * projection j.1.val x ^ j.2.val

private theorem perturb_split (Q : Coeffs n) (k : Direction) (x : Space) :
    perturb Q x = (∑ j : Fin n, Q (k, j) * projection k x ^ j.val) +
      otherTerms k (fun j => Q (j.1.val, j.2)) x := by
  classical
  unfold perturb otherTerms
  rw [Fintype.sum_prod_type]
  let f (a : Direction) := ∑ j : Fin n, Q (a, j) * projection a x ^ j.val
  change ∑ a, f a = f k + ∑ a : {j : Direction // j ≠ k}, f a.val
  have he : ∑ a ∈ Finset.univ.erase k, f a = ∑ a : {j : Direction // j ≠ k}, f a.val :=
    Finset.sum_subtype _ (fun j => by simp only [Finset.mem_erase, Finset.mem_univ, and_true]) _
  calc
    _ = (∑ a ∈ Finset.univ.erase k, f a) + f k := (Finset.sum_erase_add _ f (Finset.mem_univ k)).symm
    _ = _ := he ▸ add_comm _ _

private abbrev Chart (k : Direction) (n : ℕ) := (Rest k n → ℝ) × PoseParameters.Parameters

private def values (s e : Bool) (k : Direction) (u : Fin n → Space) (z : Chart k n) (j : Fin n) : ℝ :=
  projection k (PoseParameters.evaluate s e z.2 (u j))

private def rhs (s e : Bool) (k : Direction) (u : Fin n → Space) (i : Fin 3)
    (z : Chart k n) (j : Fin n) : ℝ :=
  let x := PoseParameters.evaluate s e z.2 (u j)
  z.2.2.2.2 - x i - otherTerms k z.1 x

private def chartDomain (s e : Bool) (k : Direction) (u : Fin n → Space) : Set (Chart k n) :=
  {z | z.2 ∈ PoseParameters.domain s ∧ Function.Injective (values s e k u z)}

private def solvedCoefficients (s e : Bool) (k : Direction) (u : Fin n → Space) (i : Fin 3)
    (z : Chart k n) : Coeffs n :=
  fun j => if h : j.1 = k then
    Matrix.cramer (Matrix.vandermonde (values s e k u z)) (rhs s e k u i z) j.2 /
      (Matrix.vandermonde (values s e k u z)).det
    else z.1 (⟨j.1, h⟩, j.2)

private theorem contDiffOn_det {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} {A : E → Matrix (Fin n) (Fin n) ℝ}
    (h : ∀ i j, ContDiffOn ℝ 1 (fun z => A z i j) D) :
    ContDiffOn ℝ 1 (fun z => (A z).det) D := by
  simp only [Matrix.det_apply']
  exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul
    (contDiffOn_prod fun j _ => h (σ j) j)

private theorem chart_properties (s e : Bool) (k : Direction) (u : Fin n → Space) (i : Fin 3) :
    IsOpen (chartDomain s e k u) ∧
      ContDiffOn ℝ 1 (solvedCoefficients s e k u i) (chartDomain s e k u) := by
  let D : Set (Chart k n) := Prod.snd ⁻¹' PoseParameters.domain s
  have hD : IsOpen D := (PoseParameters.isOpen_domain s).preimage continuous_snd
  have hx (j : Fin n) : ContDiffOn ℝ 1 (fun z : Chart k n => PoseParameters.evaluate s e z.2 (u j)) D :=
    (PoseParameters.contDiffOn_evaluate s e _).comp contDiff_snd.contDiffOn (fun _ h => h)
  have ha (a b : Fin n) : ContDiffOn ℝ 1 (fun z : Chart k n =>
      Matrix.vandermonde (values s e k u z) a b) D :=
    (contDiffOn_projection (hx a) k).pow _
  have hd := contDiffOn_det ha
  have he : chartDomain s e k u = D ∩
      {z | (Matrix.vandermonde (values s e k u z)).det ≠ 0} := by
    ext z
    exact and_congr_right fun _ => Matrix.det_vandermonde_ne_zero_iff.symm
  constructor
  · rw [he]
    exact hd.continuousOn.isOpen_inter_preimage hD isOpen_ne
  have hsub : chartDomain s e k u ⊆ D := fun _ hz => hz.1
  have hb (j : Fin n) : ContDiffOn ℝ 1 (fun z : Chart k n => rhs s e k u i z j) D := by
    apply ContDiffOn.sub
    · exact contDiff_snd.snd.snd.snd.contDiffOn.sub
        ((contDiff_piLp_apply 2 (i := i)).comp_contDiffOn (hx j))
    unfold otherTerms
    exact ContDiffOn.sum fun a _ =>
      ((contDiff_apply ℝ (fun _ => ℝ) _).comp contDiff_fst).contDiffOn.mul ((contDiffOn_projection (hx j) _).pow _)
  apply contDiffOn_pi.mpr
  intro j
  by_cases hj : j.1 = k
  · simp only [solvedCoefficients, dif_pos hj]
    refine (ContDiffOn.mono ?_ hsub).div (hd.mono hsub)
      (fun z hz => Matrix.det_vandermonde_ne_zero_iff.mpr hz.2)
    unfold Matrix.cramer
    apply contDiffOn_det
    intro a b
    by_cases h : b = j.2
    · simpa [Matrix.updateCol_apply, h] using hb a
    · simpa [Matrix.updateCol_apply, h] using ha a b
  · simp only [solvedCoefficients, dif_neg hj]
    exact ((contDiff_apply ℝ (fun _ => ℝ) _).comp contDiff_fst).contDiffOn

private theorem smooth_image_null {E α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype α] {f : E → (α → ℝ)} {S : Set E}
    (hS : IsOpen S) (hf : ContDiffOn ℝ 1 f S) (h : Module.finrank ℝ E < Fintype.card α) :
    volume (f '' S) = 0 := by
  have hd : dimH (f '' S) < ((Fintype.card α : ℝ≥0) : ℝ≥0∞) := by
    have himage := dimH_image_le_of_locally_lipschitzOn (s := S) (f := f) fun z hz => by
      obtain ⟨C, t, ht, hl⟩ := ((hf z hz).contDiffAt (hS.mem_nhds hz)).exists_lipschitzOnWith
      exact ⟨C, t, mem_nhdsWithin_of_mem_nhds ht, hl⟩
    refine himage.trans_lt ((dimH_mono (subset_univ _)).trans_lt ?_)
    rw [Real.dimH_univ_eq_finrank]
    exact_mod_cast h
  have hm := hausdorffMeasure_of_dimH_lt hd
  simpa only [NNReal.coe_natCast, hausdorffMeasure_pi_real] using hm

private theorem card_except {α : Type*} [Fintype α] [DecidableEq α] (k : α) :
    Fintype.card {j : α // j ≠ k} = Fintype.card α - 1 := by
  rw [Fintype.card_subtype_compl (fun j => j = k)]
  simp

private theorem chart_null (hn : 8 < n) (s e : Bool) (k : Direction) (u : Fin n → Space) (i : Fin 3) :
    volume (solvedCoefficients s e k u i '' chartDomain s e k u) = 0 := by
  obtain ⟨hopen, hsmooth⟩ := chart_properties s e k u i
  apply smooth_image_null hopen hsmooth
  have hr : Module.finrank ℝ (Chart k n) = 2 * 9 * 9 * n + 8 := by
    simp only [Chart, PoseParameters.Parameters, Module.finrank_prod, Module.finrank_self,
      finrank_fintype_fun_eq_card, Fintype.card_prod, card_except, Fintype.card_fin, finrank_euclideanSpace_fin]
  rw [hr, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  omega

private theorem solved_eq {Q : Coeffs n} {s e : Bool} {k : Direction} {u : Fin n → Space} {i : Fin 3}
    {p : PoseParameters.Parameters}
    (h : ∀ j, (PoseParameters.evaluate s e p (u j)) i + perturb Q (PoseParameters.evaluate s e p (u j)) =
      p.2.2.2)
    (hD : (fun j : Rest k n => Q (j.1.val, j.2), p) ∈ chartDomain s e k u) :
    solvedCoefficients s e k u i (fun j : Rest k n => Q (j.1.val, j.2), p) = Q := by
  let z : Chart k n := (fun j => Q (j.1.val, j.2), p)
  let A := Matrix.vandermonde (values s e k u z)
  have hd : A.det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hD.2
  have hlin : A *ᵥ (fun j => Q (k, j)) = rhs s e k u i z := by
    funext j
    have he := h j
    rw [perturb_split Q k] at he
    change (∑ a : Fin n, values s e k u z j ^ a.val * Q (k, a)) = rhs s e k u i z j
    unfold rhs values
    simp_rw [mul_comm (_ ^ _) (Q _)]
    change _ = p.2.2.2 - _ - _
    linarith
  funext j
  unfold solvedCoefficients
  by_cases hj : j.1 = k
  · rw [dif_pos hj]
    change Matrix.cramer A (rhs s e k u i z) j.2 / A.det = Q j
    rw [← hlin, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
      Matrix.smul_mulVec, Matrix.one_mulVec]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [mul_comm, mul_div_cancel_right₀ _ hd]
    exact congrArg (fun a => Q (a, j.2)) hj.symm
  · rw [dif_neg hj]

/-- Nine independent scalar conditions leave a null set even after the
eight real parameters for the pose, radius, and coordinate level are added. -/
theorem fixed_tuple_null {u : Fin 9 → Space} (hu : Function.Injective u) (i : Fin 3) :
    volume {Q : Coefficients | ∃ (g : RigidMotion) (r c : ℝ), 0 < r ∧
      ∀ j, g (r • u j) i + perturb Q (g (r • u j)) = c} = 0 := by
  apply measure_mono_null (t := ⋃ s : Bool, ⋃ e : Bool, ⋃ k : Direction,
    solvedCoefficients s e k u i '' chartDomain s e k u)
  · rintro Q ⟨g, r, c, hr, h⟩
    obtain ⟨s, e, p, hp, hc, hx⟩ := PoseParameters.exists_parameters g r c
    have hinj : Function.Injective (fun j => PoseParameters.evaluate s e p (u j)) := by
      simp only [hx]
      exact g.injective.comp ((smul_right_injective Space hr.ne').comp hu)
    obtain ⟨k, hk⟩ := exists_separating_direction hinj
    have hD : (fun j : Rest k 9 => Q (j.1.val, j.2), p) ∈ chartDomain s e k u := ⟨hp, hk⟩
    refine mem_iUnion.mpr ⟨s, mem_iUnion.mpr ⟨e, mem_iUnion.mpr ⟨k, ⟨_, hD, ?_⟩⟩⟩⟩
    exact solved_eq (by simpa only [hx, hc] using h) hD
  · simp only [measure_iUnion_null_iff, chart_null (n := 9) (by norm_num : 8 < 9), implies_true]

end
end CookBorromean.Blocking.NinePoints
