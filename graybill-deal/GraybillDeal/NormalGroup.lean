module

public import GraybillDeal.GaussianLinear
public import GraybillDeal.Reduction

@[expose] public section

set_option backward.privateInPublic true
set_option backward.isDefEq.respectTransparency false


/-! # Sample mean and residual sum of squares for one normal sample -/

open MeasureTheory ProbabilityTheory Set Filter WithLp
open scoped NNReal ENNReal BigOperators ProbabilityTheory RealInnerProductSpace

namespace GraybillDeal
noncomputable section

def sumSquares {m : ℕ} (s : Fin m → ℝ) : ℝ :=
  ∑ i, (s i - sampleMean s) ^ 2

@[fun_prop] theorem measurable_sumSquares (m : ℕ) :
    Measurable (sumSquares (m := m)) := by
  unfold sumSquares
  fun_prop

private def meanVector (m : ℕ) : EuclideanSpace ℝ (Fin m) :=
  toLp 2 (fun _ => 1 / Real.sqrt m)

private theorem meanVector_norm {m : ℕ} (hm : 0 < m) : ‖meanVector m‖ = 1 := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hS : 0 < Real.sqrt m := Real.sqrt_pos.2 hm'
  rw [EuclideanSpace.norm_eq]
  change Real.sqrt (∑ _ : Fin m, ‖(1 : ℝ) / Real.sqrt m‖ ^ 2) = 1
  simp only [Real.norm_eq_abs, sq_abs, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, div_pow, one_pow, Real.sq_sqrt hm'.le, mul_one_div]
  rw [div_self hm'.ne', Real.sqrt_one]

private theorem basis_with_mean (n : ℕ) :
    ∃ b : OrthonormalBasis (Fin (n + 1)) ℝ (EuclideanSpace ℝ (Fin (n + 1))),
      b 0 = meanVector (n + 1) := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let g : Fin (n + 1) → E := fun _ => meanVector (n + 1)
  let s : Set (Fin (n + 1)) := {0}
  have h : Orthonormal ℝ (s.restrict g) := by
    constructor
    · intro i
      exact meanVector_norm (Nat.succ_pos _)
    · intro i j hne
      have hi : i.val = 0 := i.property
      have hj : j.val = 0 := j.property
      exact (hne (Subtype.ext (hi.trans hj.symm))).elim
  obtain ⟨b, hb⟩ := h.exists_orthonormalBasis_extension_of_card_eq
    (by
      change Module.finrank ℝ (EuclideanSpace ℝ (Fin (n+1))) = _
      exact Module.finrank_eq_card_basis (EuclideanSpace.basisFun (Fin (n+1)) ℝ).toBasis)
  exact ⟨b, hb 0 (by simp [s])⟩

private theorem forms_orthonormal {m : ℕ}
    (b : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m))) (i j : Fin m) :
    (∑ k, b i k * b j k) = if i = j then 1 else 0 := by
  have h := (orthonormal_iff_ite.1 b.orthonormal) i j
  simpa [PiLp.inner_apply, mul_comm] using h

private theorem normal_basis_map {m : ℕ}
    (b : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m))) (v : ℝ≥0) :
    (centeredGaussianPi (fun _ : Fin m => v)).map (fun s i => linearForm (b i) s) =
      centeredGaussianPi (fun _ : Fin m => v) := by
  have h := gaussian_forms_independent (fun _ : Fin m => v) (fun i => ⇑(b i))
    (fun i j hij => by
      simp_rw [← Finset.sum_mul, forms_orthonormal b i j, if_neg hij, zero_mul])
  have hm (i : Fin m) : AEMeasurable (linearForm (b i)) (centeredGaussianPi (fun _ : Fin m => v)) :=
    (measurable_linearForm _).aemeasurable
  rw [(iIndepFun_iff_map_fun_eq_pi_map hm).1 h]
  unfold centeredGaussianPi
  congr 1
  funext i
  change (centeredGaussianPi (fun _ : Fin m => v)).map (linearForm (b i)) = _
  rw [gaussian_form_map]
  have hsum : ∑ k : Fin m, (b i k) ^ 2 = 1 := by
    simpa [pow_two] using forms_orthonormal b i i
  simp_rw [← Finset.sum_mul, hsum, one_mul, Real.toNNReal_coe]

private theorem basis_mean_coord {m : ℕ} {s : Fin m → ℝ}
    (b : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m))) (i : Fin m)
    (hb : b i = meanVector m) :
    linearForm (b i) s / Real.sqrt m = sampleMean s := by
  have hm : 0 < (m : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (fun h => by subst m; exact Fin.elim0 i))
  have hS := Real.sqrt_pos.2 hm
  unfold linearForm sampleMean
  rw [hb]
  change (∑ j : Fin m, (1 / Real.sqrt m) * s j) / Real.sqrt m = _
  rw [← Finset.mul_sum]
  rw [div_mul_eq_mul_div, div_div, one_mul, ← pow_two, Real.sq_sqrt hm.le]

private theorem basis_sumsq {n : ℕ} (s : Fin (n + 1) → ℝ)
    (b : OrthonormalBasis (Fin (n + 1)) ℝ (EuclideanSpace ℝ (Fin (n + 1))))
    (hb : b 0 = meanVector (n + 1)) :
    sumSquares s = ∑ i : Fin n, (linearForm (b i.succ) s) ^ 2 := by
  have hm : 0 < (↑(n + 1) : ℝ) := by positivity
  have hS := Real.sqrt_pos.2 hm
  let v := toLp 2 s
  have H := congrArg (fun x : ℝ => x ^ 2) (b.repr.norm_map v)
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at H
  simp only [Real.norm_eq_abs, sq_abs] at H
  have hr (i : Fin (n + 1)) : b.repr v i = linearForm (b i) s := by
    rw [b.repr_apply_apply]
    simp [PiLp.inner_apply, linearForm, v, mul_comm]
  simp_rw [hr] at H
  rw [Fin.sum_univ_succ] at H
  have h0 : linearForm (b 0) s = Real.sqrt (n+1 : ℕ) * sampleMean s := by
    have h := basis_mean_coord b 0 hb (s := s)
    exact (div_eq_iff hS.ne').mp h |>.trans (mul_comm _ _)
  rw [h0, mul_pow, Real.sq_sqrt hm.le] at H
  unfold sumSquares
  have hsum : (∑ i, s i) = sampleMean s * (↑(n + 1) : ℝ) :=
    (div_eq_iff hm.ne').1 (show (∑ i, s i) / (↑(n + 1) : ℝ) = sampleMean s from rfl)
  calc
    _ = (∑ i, s i ^ 2) - (↑(n + 1) : ℝ) * sampleMean s ^ 2 := by
      calc
        _ = ∑ i : Fin (n+1), (s i ^ 2 - (2 * sampleMean s) * s i + sampleMean s ^ 2) :=
          Finset.sum_congr rfl (fun i _ => by ring)
        _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
    _ = _ := by linarith only [H]

private theorem sampleMean_center (m : ℕ) (hm : 0 < m) (μ : ℝ) (s : Fin m → ℝ) :
    sampleMean (fun i => s i - μ) = sampleMean s - μ := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  simp only [sampleMean, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp [hm'.ne']

private theorem sumSquares_center (m : ℕ) (hm : 0 < m) (μ : ℝ) (s : Fin m → ℝ) :
    sumSquares (fun i => s i - μ) = sumSquares s := by
  unfold sumSquares
  rw [sampleMean_center m hm]
  apply Finset.sum_congr rfl
  intro i _
  ring

def meanVariance (m : ℕ) (v : ℝ≥0) : ℝ≥0 := v / m

theorem coe_meanVariance (m : ℕ) (v : ℝ≥0) : (meanVariance m v : ℝ) = (v : ℝ) / m := by
  simp [meanVariance]

/-- The centered sample mean and the residual sum of squares have their product law. -/
theorem normal_group_summary (n : ℕ) (hn : 0 < n) (μ : ℝ) (v : ℝ≥0) (hv : 0 < v) :
    (Measure.pi fun _ : Fin (n + 1) => gaussianReal μ v).map
      (fun s => (sampleMean s - μ, sumSquares s)) =
    (gaussianReal 0 (meanVariance (n + 1) v)).prod
      (gammaMeasure (n / (2 : ℝ)) (1 / (2 * (v : ℝ)))) := by
  have hm : 0 < (↑(n + 1) : ℝ) := by positivity
  have hS := Real.sqrt_pos.2 hm
  obtain ⟨b, hb⟩ := basis_with_mean n
  let E : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) := fun s i => s i - μ
  let F : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) := fun s i => linearForm (b i) s
  let G := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
  let X : ℝ → ℝ := fun x => x / Real.sqrt (n+1 : ℕ)
  let Y : (Fin n → ℝ) → ℝ := fun s => ∑ i, s i ^ 2
  let P := Measure.pi fun _ : Fin (n + 1) => gaussianReal μ v
  have hE : Measurable E := by unfold E; fun_prop
  have hF : Measurable F := Measurable.of_eval fun _ => measurable_linearForm _
  have hX : Measurable X := by unfold X; fun_prop
  have hY : Measurable Y := by unfold Y; fun_prop
  have he : P.map E = centeredGaussianPi (fun _ : Fin (n + 1) => v) := by
    have (i : Fin (n+1)) : IsProbabilityMeasure
        ((gaussianReal μ v).map (fun x : ℝ => x - μ)) := inferInstance
    unfold P E centeredGaussianPi
    rw [Measure.pi_map_pi (fun _ => (by fun_prop : Measurable fun x : ℝ => x - μ).aemeasurable)]
    simp [gaussianReal_map_sub_const]
  have hg := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => gaussianReal 0 v) 0).map_eq
  have hfun : (fun s : Fin (n + 1) → ℝ => (sampleMean s - μ, sumSquares s)) =
      (Prod.map X Y) ∘ G ∘ F ∘ E := by
    funext s
    apply Prod.ext
    · change sampleMean s - μ = linearForm (b 0) (E s) / Real.sqrt (n + 1 : ℕ)
      rw [basis_mean_coord b 0 hb, sampleMean_center _ (Nat.succ_pos _)]
    · change sumSquares s = ∑ i : Fin n, linearForm (b i.succ) (E s) ^ 2
      rw [← basis_sumsq (E s) b hb, sumSquares_center _ (Nat.succ_pos _)]
  rw [hfun, ← Measure.map_map (hX.prodMap hY) (G.measurable.comp (hF.comp hE)),
    ← Measure.map_map G.measurable (hF.comp hE), ← Measure.map_map hF hE]
  change ((P.map E).map F |>.map G).map (Prod.map X Y) = _
  rw [he, normal_basis_map]
  change (((Measure.pi fun _ : Fin (n + 1) => gaussianReal 0 v).map G).map (Prod.map X Y)) = _
  rw [hg, ← Measure.map_prod_map _ _ hX hY]
  change ((gaussianReal 0 v).map X).prod ((Measure.pi fun _ : Fin n => gaussianReal 0 v).map Y) = _
  congr 1
  · unfold X
    simp_rw [div_eq_inv_mul]
    rw [gaussianReal_map_const_mul, mul_zero]
    congr 1
    apply NNReal.eq
    push_cast
    rw [coe_meanVariance, inv_pow, Real.sq_sqrt (by positivity : 0 ≤ (n : ℝ) + 1)]
    push_cast
    ring
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact centeredGaussian_sum_sq k v hv

end
end GraybillDeal
