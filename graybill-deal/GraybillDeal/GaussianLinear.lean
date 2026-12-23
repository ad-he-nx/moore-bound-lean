module

public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import GraybillDeal.NormalSquares
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

set_option backward.privateInPublic true
set_option backward.isDefEq.respectTransparency false


/-! # Finite linear combinations of independent Gaussian coordinates -/

open MeasureTheory ProbabilityTheory Set Filter WithLp
open scoped NNReal ENNReal BigOperators ProbabilityTheory RealInnerProductSpace

namespace GraybillDeal
noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def centeredGaussianPi (v : ι → ℝ≥0) : Measure (ι → ℝ) :=
  Measure.pi fun i => gaussianReal 0 (v i)

instance (v : ι → ℝ≥0) : IsProbabilityMeasure (centeredGaussianPi v) := by
  unfold centeredGaussianPi
  infer_instance

def linearForm (c : ι → ℝ) (s : ι → ℝ) : ℝ := ∑ i, c i * s i

@[fun_prop] theorem measurable_linearForm (c : ι → ℝ) : Measurable (linearForm c) := by
  unfold linearForm
  fun_prop

theorem gaussian_eval_hasLaw (v : ι → ℝ≥0) (i : ι) :
    HasLaw (Function.eval i) (gaussianReal 0 (v i)) (centeredGaussianPi v) :=
  ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval _ i).map_eq⟩

theorem gaussian_eval_independent (v : ι → ℝ≥0) :
    iIndepFun (fun (i : ι) (s : ι → ℝ) => s i) (centeredGaussianPi v) :=
  iIndepFun_pi (fun _ => measurable_id.aemeasurable)

theorem gaussian_eval_memLp (v : ι → ℝ≥0) (i : ι) :
    MemLp (fun s : ι → ℝ => s i) 2 (centeredGaussianPi v) :=
  (gaussian_eval_hasLaw v i).hasGaussianLaw.memLp_two

private def linearForms (c : κ → ι → ℝ) : (ι → ℝ) →L[ℝ] (κ → ℝ) :=
  ContinuousLinearMap.pi fun j =>
    ∑ i, (c j i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i

theorem gaussian_forms_joint (v : ι → ℝ≥0) (c : κ → ι → ℝ) :
    HasGaussianLaw (fun s j => linearForm (c j) s) (centeredGaussianPi v) := by
  have H := (gaussian_eval_independent v).hasGaussianLaw (fun i =>
    (gaussian_eval_hasLaw v i).hasGaussianLaw)
  convert H.map_fun (linearForms c) using 1
  funext s j
  simp [linearForms, linearForm]

theorem gaussian_form (v : ι → ℝ≥0) (c : ι → ℝ) :
    HasGaussianLaw (linearForm c) (centeredGaussianPi v) :=
  (gaussian_forms_joint v (fun _ : Unit => c)).eval ()

theorem gaussian_forms_covariance (v : ι → ℝ≥0) (c d : ι → ℝ) :
    cov[linearForm c, linearForm d; centeredGaussianPi v] =
      ∑ i, c i * d i * (v i : ℝ) := by
  classical
  rw [show linearForm c = (fun s => ∑ i, c i * s i) from rfl,
      show linearForm d = (fun s => ∑ i, d i * s i) from rfl,
    covariance_fun_sum_fun_sum
      (fun i => (gaussian_eval_memLp v i).const_mul (c i))
      (fun i => (gaussian_eval_memLp v i).const_mul (d i))]
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [covariance_const_mul_left, covariance_const_mul_right]
  rw [Finset.sum_eq_single i]
  · have hm : AEMeasurable (Function.eval i) (centeredGaussianPi v) :=
      (gaussian_eval_hasLaw v i).aemeasurable
    have hv : Var[fun s : ι → ℝ => s i; centeredGaussianPi v] = v i := by
      calc
        _ = Var[id; (centeredGaussianPi v).map (Function.eval i)] :=
          (variance_map (X := id) measurable_id.aemeasurable hm).symm
        _ = _ := by rw [(gaussian_eval_hasLaw v i).map_eq, variance_id_gaussianReal]
    rw [covariance_self hm, hv]
    ring
  · intro j _ hij
    have hz := ((gaussian_eval_independent v).indepFun hij.symm).covariance_eq_zero
      (gaussian_eval_memLp v i) (gaussian_eval_memLp v j)
    rw [hz, mul_zero, mul_zero]
  · simp

theorem gaussian_form_mean (v : ι → ℝ≥0) (c : ι → ℝ) :
    (∫ s, linearForm c s ∂centeredGaussianPi v) = 0 := by
  unfold linearForm
  rw [integral_finset_sum _ (fun i _ =>
    (memLp_one_iff_integrable.1 ((gaussian_eval_hasLaw v i).hasGaussianLaw.memLp
      (by norm_num : (1 : ℝ≥0∞) ≠ ∞))).const_mul (c i))]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hm := (gaussian_eval_hasLaw v i).aemeasurable
  have hi : (∫ s : ι → ℝ, s i ∂centeredGaussianPi v) = 0 := by
    calc
      _ = ∫ x, x ∂(centeredGaussianPi v).map (Function.eval i) :=
        (integral_map (f := fun x : ℝ => x) hm aestronglyMeasurable_id).symm
      _ = _ := by rw [(gaussian_eval_hasLaw v i).map_eq, integral_id_gaussianReal]
  rw [integral_const_mul, hi, mul_zero]

theorem gaussian_form_map (v : ι → ℝ≥0) (c : ι → ℝ) :
    (centeredGaussianPi v).map (linearForm c) =
      gaussianReal 0 (∑ i, c i ^ 2 * (v i : ℝ)).toNNReal := by
  have h := (gaussian_form v c).isGaussian_map
  have hm : AEMeasurable (linearForm c) (centeredGaussianPi v) :=
    (measurable_linearForm c).aemeasurable
  rw [h.eq_gaussianReal]
  congr 1
  · exact (integral_map hm aestronglyMeasurable_id).trans (gaussian_form_mean v c)
  · congr 1
    rw [variance_map (X := id) measurable_id.aemeasurable hm]
    change Var[linearForm c; centeredGaussianPi v] = _
    rw [← covariance_self hm, gaussian_forms_covariance]
    simp_rw [pow_two]

theorem gaussian_forms_independent (v : ι → ℝ≥0) (c : κ → ι → ℝ)
    (h : ∀ i j, i ≠ j → ∑ k, c i k * c j k * (v k : ℝ) = 0) :
    iIndepFun (fun i => linearForm (c i)) (centeredGaussianPi v) :=
  (gaussian_forms_joint v c).iIndepFun_of_covariance_eq_zero
    (fun i j hij => (gaussian_forms_covariance _ _ _).trans (h i j hij))

end
end GraybillDeal
