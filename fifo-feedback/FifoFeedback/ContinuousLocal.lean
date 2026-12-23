module

public import FifoFeedback.ContinuousInversion
public import FifoFeedback.LocalMomentSupport
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

@[expose] public section

set_option backward.privateInPublic true


/-! # Local convolution inversion on nonnegative real time -/

namespace FifoFeedback

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

private noncomputable def expCoordinate (x : ℝ≥0) : ℝ :=
  Real.exp (-(x : ℝ))

private theorem expCoordinate_embedding : MeasurableEmbedding expCoordinate := by
  refine Continuous.measurableEmbedding (by unfold expCoordinate; fun_prop) ?_
  intro x y h
  apply Subtype.ext
  exact neg_injective (Real.exp_injective h)

private theorem expCoordinate_ae (μ : Measure ℝ≥0) :
    ∀ᵐ t ∂(μ.map expCoordinate), t ∈ Icc (0 : ℝ) 1 := by
  apply (ae_map_iff (μ := μ) expCoordinate_embedding.measurable.aemeasurable
    (p := fun t : ℝ => t ∈ Icc 0 1) measurableSet_Icc).mpr
  filter_upwards with x
  exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr x.2)⟩

private theorem expCoordinate_moment (μ : Measure ℝ≥0) [IsFiniteMeasure μ] (n : ℕ) :
    (∫ t : ℝ, t ^ n ∂(μ.map expCoordinate)) = laplace μ (n : ℝ≥0) := by
  rw [expCoordinate_embedding.integral_map]
  change (∫ x, expCoordinate x ^ n ∂μ) = ∫ x, Real.exp (-((n : ℝ≥0) : ℝ) * (x : ℝ)) ∂μ
  congr 1
  funext t
  unfold expCoordinate
  rw [← Real.exp_nat_mul]
  push_cast
  rw [mul_neg, neg_mul, mul_comm (n : ℝ) (t : ℝ)]

/-- A service law with lower support endpoint zero is locally cancellable on
every interval `[0,H)`, including when it has no atom at zero. -/
theorem continuousLocalInversion : ContinuousLocalInversion := by
  intro μ ν F _ _ _ hF H hout
  by_cases hH : H = 0
  · simp [hH]
  have hsmall (s : ℝ≥0) (hs : s < H) : μ.restrict (Iio s) = ν.restrict (Iio s) := by
    let δ := H - s
    have hδ : 0 < δ := tsub_pos_of_lt hs
    have hd : (H : ℝ) - δ = s := by
      rw [NNReal.coe_sub hs.le, sub_sub_cancel]
    by_cases hs0 : s = 0
    · simp [hs0]
    let r := Real.exp (-(s : ℝ))
    have hr : 0 < r := Real.exp_pos _
    have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by exact_mod_cast pos_iff_ne_zero.mpr hs0))
    have hmoment (n : ℕ) :=
      laplace_sub_le_of_conv_restrict_eq μ ν F (hF δ hδ) hout (n : ℝ≥0)
    have hbound (n : ℕ) :
        |(∫ t : ℝ, t ^ n ∂(μ.map expCoordinate)) - (∫ t : ℝ, t ^ n ∂(ν.map expCoordinate))| ≤
          ((μ univ).toReal + (ν univ).toReal) / (F (Iic δ)).toReal * r ^ n := by
      rw [expCoordinate_moment, expCoordinate_moment]
      rw [hd] at hmoment
      convert hmoment n using 1
      dsimp [r]
      rw [← Real.exp_nat_mul]
      push_cast
      rw [mul_neg, neg_mul]
    have hmap := restrict_Ioi_eq_of_moment_bound
      (expCoordinate_ae μ) (expCoordinate_ae ν) hr hr1 hbound
    rw [Measure.restrict_map expCoordinate_embedding.measurable measurableSet_Ioi,
      Measure.restrict_map expCoordinate_embedding.measurable measurableSet_Ioi] at hmap
    have hpre : expCoordinate ⁻¹' Ioi r = Iio s := by
      ext t
      change Real.exp (-(s : ℝ)) < Real.exp (-(t : ℝ)) ↔ t < s
      rw [Real.exp_lt_exp, neg_lt_neg_iff]
      rfl
    rw [hpre] at hmap
    exact expCoordinate_embedding.map_injective hmap
  let s (n : ℕ) : ℝ≥0 := H - H / ((n : ℝ≥0) + 2)
  have hH' : 0 < (H : ℝ) := by exact_mod_cast pos_iff_ne_zero.mpr hH
  have hdiv (n : ℕ) : H / ((n : ℝ≥0) + 2) ≤ H := by
    apply (div_le_iff₀ (by positivity)).mpr
    exact le_mul_of_one_le_right' (by exact_mod_cast
      (show (1 : ℝ) ≤ (n : ℝ) + 2 by linarith [Nat.cast_nonneg (α := ℝ) n]))
  have hs (n : ℕ) : s n < H := by
    dsimp [s]
    exact tsub_lt_self (pos_iff_ne_zero.mpr hH) (by positivity)
  have heq : (⋃ n, Iio (s n)) = Iio H := by
    ext x
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := mem_iUnion.mp hx
      exact hn.trans (hs n)
    · intro hx
      have hgap : 0 < (H : ℝ) - x := sub_pos.mpr (by exact_mod_cast hx)
      obtain ⟨n, hn⟩ := exists_nat_gt ((H : ℝ) / ((H : ℝ) - x))
      refine mem_iUnion.mpr ⟨n, ?_⟩
      change (x : ℝ) < (s n : ℝ)
      rw [show (s n : ℝ) = (H : ℝ) - (H : ℝ) / ((n : ℝ) + 2) by
        dsimp [s]
        rw [NNReal.coe_sub (hdiv n)]
        push_cast
        rfl]
      have hb : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hv := (div_lt_iff₀ hgap).mp hn
      have hd : (H : ℝ) / ((n : ℝ) + 2) < (H : ℝ) - x :=
        (div_lt_iff₀ hb).mpr (by nlinarith)
      linarith
  rw [← heq]
  exact Measure.restrict_iUnion_congr.mpr (fun n => hsmall (s n) (hs n))

end FifoFeedback
