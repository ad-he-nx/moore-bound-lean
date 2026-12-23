module

public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic

@[expose] public section

set_option backward.isDefEq.respectTransparency false


/-! # The raw normal experiment and its normalized risk functionals -/

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal

namespace GraybillDeal

noncomputable section

abbrev Coordinates := Fin 3 → ℝ
abbrev Correction := Coordinates → ℝ

/-- The sample space, with the two groups distinguished. -/
abbrev Samples (m n : ℕ) := (Fin m → ℝ) × (Fin n → ℝ)

def normalSamples (m n : ℕ) (μ : ℝ) (vx vy : ℝ≥0) : Measure (Samples m n) :=
  (Measure.pi fun _ : Fin m => gaussianReal μ vx).prod
    (Measure.pi fun _ : Fin n => gaussianReal μ vy)

def sampleMean {m : ℕ} (s : Fin m → ℝ) : ℝ := (∑ i, s i) / m

def sampleVariance {m : ℕ} (s : Fin m → ℝ) : ℝ :=
  (∑ i, (s i - sampleMean s) ^ 2) / (m - 1 : ℕ)

def rawCoordinates {m n : ℕ} (s : Samples m n) : Coordinates :=
  ![sampleVariance s.1 / m, sampleVariance s.2 / n,
    (sampleMean s.2 - sampleMean s.1) ^ 2]

def positive (t : Coordinates) : Prop := ∀ i, 0 < t i

def positiveOrthant : Set Coordinates := {t | positive t}

theorem measurableSet_positiveOrthant : MeasurableSet positiveOrthant := by
  have heq : positiveOrthant = ⋂ i : Fin 3, {t : Coordinates | 0 < t i} := by
    ext t
    simp [positiveOrthant, positive]
  rw [heq]
  exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply i)

def S (t : Coordinates) : ℝ := t 0 + t 1

def W (t : Coordinates) : ℝ := ∑ i, t i

theorem W_eq (t : Coordinates) : W t = t 0 + t 1 + t 2 := by
  simp [W, Fin.sum_univ_three, add_assoc]

theorem S_pos {t : Coordinates} (ht : positive t) : 0 < S t := add_pos (ht 0) (ht 1)

theorem W_pos {t : Coordinates} (ht : positive t) : 0 < W t := by
  rw [W_eq]
  exact add_pos (S_pos ht) (ht 2)

theorem coordinate_le_W {t : Coordinates} (ht : positive t) (i : Fin 3) : t i ≤ W t := by
  exact Finset.single_le_sum (fun j _ => (ht j).le) (Finset.mem_univ i)

/-- The usual weight on nonnegative variance coordinates. The fallback makes the function
    bounded on the entire ambient space. -/
def h (t : Coordinates) : ℝ :=
  if 0 ≤ t 0 ∧ 0 ≤ t 1 ∧ 0 < S t then t 0 / S t else 1 / 2

@[measurability, fun_prop] theorem measurable_S : Measurable S := by
  exact (measurable_pi_apply 0).add (measurable_pi_apply 1)

@[measurability, fun_prop] theorem measurable_W : Measurable W := by
  unfold W
  fun_prop

@[measurability, fun_prop] theorem measurable_h : Measurable h := by
  unfold h
  exact Measurable.ite
    ((measurableSet_le measurable_const (measurable_pi_apply 0)).inter
      ((measurableSet_le measurable_const (measurable_pi_apply 1)).inter
        (measurableSet_lt measurable_const measurable_S)))
    ((measurable_pi_apply 0).div measurable_S) measurable_const

theorem h_mem (t : Coordinates) : h t ∈ Icc (0 : ℝ) 1 := by
  unfold h
  split_ifs with H
  · exact ⟨div_nonneg H.1 H.2.2.le, (div_le_one H.2.2).2 (le_add_of_nonneg_right H.2.1)⟩
  · norm_num

theorem h_eq {t : Coordinates} (ht : positive t) : h t = t 0 / S t := by
  rw [h, if_pos ⟨(ht 0).le, (ht 1).le, S_pos ht⟩]

/-- Degree zero includes invariance under every positive common scaling. -/
def DegreeZero (a : Correction) : Prop :=
  ∀ (c : ℝ), 0 < c → ∀ t : Coordinates, a (c • t) = a t

theorem h_degreeZero : DegreeZero h := by
  intro c hc t
  have hs : S (c • t) = c * S t := by simp [S, Pi.smul_apply, smul_eq_mul, mul_add]
  unfold h
  simp only [Pi.smul_apply, smul_eq_mul, hs,
    mul_nonneg_iff_of_pos_left hc, mul_pos_iff_of_pos_left hc]
  split_ifs with H
  · rw [mul_div_mul_left _ _ hc.ne']
  · rfl

def estimator {m n : ℕ} (a : Correction) (ε : ℝ) (s : Samples m n) : ℝ :=
  sampleMean s.1 + (sampleMean s.2 - sampleMean s.1) *
    (h (rawCoordinates s) + ε * a (rawCoordinates s))

def graybillDeal {m n : ℕ} (s : Samples m n) : ℝ := estimator (fun _ => 0) 0 s

def risk {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (μ : ℝ) (δ : Ω → ℝ) : ℝ :=
  ∫ s, (δ s - μ) ^ 2 ∂P

/-- An unbiased convex combination with finite squared-error risk and strict domination. -/
def DominatesGraybillDeal {m n : ℕ} (δ : Samples m n → ℝ) : Prop :=
  Measurable δ ∧
    (∀ s, ∃ b ∈ Icc (0 : ℝ) 1,
      δ s = (1 - b) * sampleMean s.1 + b * sampleMean s.2) ∧
    ∀ (μ : ℝ) (vx vy : ℝ≥0), 0 < vx → 0 < vy →
      let P := normalSamples m n μ vx vy
      Integrable δ P ∧ (∫ s, δ s ∂P) = μ ∧
      Integrable (fun s => (δ s - μ) ^ 2) P ∧
      Integrable (fun s => (graybillDeal s - μ) ^ 2) P ∧
      risk P μ δ < risk P μ graybillDeal

/-- The paper's Theorem 1. The witness is chosen before the unknown normal parameters. -/
def DominationClaim : Prop :=
  ∀ m n : ℕ, 2 ≤ m → 2 ≤ n → ∃ δ : Samples m n → ℝ, DominatesGraybillDeal δ

/-- Shapes and rates of the normalized squared statistics, in order x, y, z. -/
def shape (p q : ℝ) : Coordinates := ![p / 2, q / 2, 1 / 2]
def rate (p q w : ℝ) : Coordinates := ![p / (2 * w), q / (2 * (1 - w)), 1 / 2]

def normalizedLaw (p q w : ℝ) : Measure Coordinates :=
  Measure.pi fun i => gammaMeasure (shape p q i) (rate p q w i)

def linear (p q w : ℝ) (a : Correction) : ℝ :=
  ∫ t, t 2 * (h t - w) * a t ∂normalizedLaw p q w

def quadratic (p q w : ℝ) (a : Correction) : ℝ :=
  ∫ t, t 2 * (a t) ^ 2 ∂normalizedLaw p q w

end
end GraybillDeal
