module

public import GraybillDeal

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Tactic

/-! # An explicit improvement on Graybill–Deal -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal Classical
noncomputable section

namespace GraybillPalomar

abbrev Samples (m n : ℕ) := (Fin m → ℝ) × (Fin n → ℝ)

def sampleMean {m : ℕ} (s : Fin m → ℝ) : ℝ := (∑ i, s i) / m

def normalSamples (m n : ℕ) (μ : ℝ) (vx vy : ℝ≥0) : Measure (Samples m n) :=
  (Measure.pi fun _ : Fin m => gaussianReal μ vx).prod
    (Measure.pi fun _ : Fin n => gaussianReal μ vy)

abbrev Coordinates := Fin 3 → ℝ

abbrev Correction := Coordinates → ℝ

def S (t : Coordinates) : ℝ := t 0 + t 1

def h (t : Coordinates) : ℝ :=
  if 0 ≤ t 0 ∧ 0 ≤ t 1 ∧ 0 < S t then t 0 / S t else 1 / 2

def sampleVariance {m : ℕ} (s : Fin m → ℝ) : ℝ :=
  (∑ i, (s i - sampleMean s) ^ 2) / (m - 1 : ℕ)

def rawCoordinates {m n : ℕ} (s : Samples m n) : Coordinates :=
  ![sampleVariance s.1 / m, sampleVariance s.2 / n,
    (sampleMean s.2 - sampleMean s.1) ^ 2]

def estimator {m n : ℕ} (a : Correction) (ε : ℝ) (s : Samples m n) : ℝ :=
  sampleMean s.1 + (sampleMean s.2 - sampleMean s.1) *
    (h (rawCoordinates s) + ε * a (rawCoordinates s))

def graybillDeal {m n : ℕ} (s : Samples m n) : ℝ := estimator (fun _ => 0) 0 s

def risk {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (μ : ℝ) (δ : Ω → ℝ) : ℝ :=
  ∫ s, (δ s - μ) ^ 2 ∂P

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

def DominationClaim : Prop :=
  ∀ m n : ℕ, 2 ≤ m → 2 ≤ n → ∃ δ : Samples m n → ℝ, DominatesGraybillDeal δ

def positive (t : Coordinates) : Prop := ∀ i, 0 < t i

def positiveOrthant : Set Coordinates := {t | positive t}

def W (t : Coordinates) : ℝ := ∑ i, t i

def baseRatio (t : Coordinates) : ℝ := t 0 ^ 2 * t 1 ^ 2 * t 2 ^ 2 / W t ^ 4

def slope (b : Coordinates) (d : ℕ) (i : Fin 3) (t : Coordinates) : ℝ :=
  b i / t i - (d : ℝ) / W t

def mixedFactor (b : Coordinates) (d : ℕ) (i j : Fin 3) (t : Coordinates) : ℝ :=
  slope b d i t * slope b d j t + (d : ℝ) / W t ^ 2

def shape (p q : ℝ) : Coordinates := ![p / 2, q / 2, 1 / 2]

def rhoExponent (p q : ℝ) : Coordinates := fun i => shape p q i - 1

def psiExponent (p q : ℝ) : Coordinates := fun i => rhoExponent p q i + 2

def shiftExponent (b : Coordinates) (k : Fin 3) : Coordinates :=
  fun i => b i + if i = k then 1 else 0

def tiltFactor (p q : ℝ) (i j : Fin 3) (t : Coordinates) : ℝ :=
  2 * (q - p) * mixedFactor (psiExponent p q) 4 i j t -
    4 * q * (t 0 / W t) * mixedFactor (shiftExponent (psiExponent p q) 0) 5 i j t +
    4 * p * (t 1 / W t) * mixedFactor (shiftExponent (psiExponent p q) 1) 5 i j t

def gFactor (p q : ℝ) (t : Coordinates) : ℝ :=
  mixedFactor (psiExponent p q) 4 2 0 t - mixedFactor (psiExponent p q) 4 2 1 t -
    (tiltFactor p q 0 1 t - p * tiltFactor p q 2 1 t -
      q * tiltFactor p q 2 0 t) / (p * q)

def correctionA (p q : ℝ) (t : Coordinates) : ℝ :=
  if t ∈ positiveOrthant then S t / t 2 * baseRatio t * gFactor p q t else 0

def C0 (p q : ℝ) : ℝ := (p + q + 8) ^ 2 + 5

def C (p q : ℝ) : ℝ := C0 p q * (1 + 6 * (p + q) * (1 + p + q) / (p * q))

def avgGamma (k : ℝ) : Measure ℝ := gammaMeasure (k / 2) (k / 2)

def boxProbability (k : ℝ) : ℝ := (avgGamma k (Icc 1 2)).toReal

def boxConstant (p q : ℝ) : ℝ := boxProbability p * boxProbability q * boxProbability 1 / 512

def designMoment (k : ℝ) : ℝ := 1 + 2 / k

def regularCoefficient (p q : ℝ) : ℝ :=
  max (designMoment p * (2 * q / (q - 1))) (designMoment q * (2 * p / (p - 1)))

def uniformRiskRatio (p q : ℝ) : ℝ :=
  4 * C p q ^ 2 / boxConstant p q * regularCoefficient p q

def uniformStep (p q : ℝ) : ℝ := 1 / (1 + C p q + uniformRiskRatio p q)

def endpointB (q : ℝ) : ℝ := boxProbability q / (96 * Real.pi * Real.exp 1)

def endpointTau (q : ℝ) : ℝ :=
  Real.exp (-2*(1+Real.log 24+(designMoment q+1/4)/endpointB q))

def sizeTwoCutoff (p q : ℝ) : ℝ :=
  min (1/4) (min (if p = 1 then endpointTau q else 1/4)
    (if q = 1 then endpointTau p else 1/4))

def regularEndpointBound (k ℓ : ℝ) : ℝ := designMoment ℓ * (2*k/(k-1))

def linearEndpointRatio (c k ℓ : ℝ) : ℝ :=
  if k = 1 then 0 else 4*(1/4 + regularEndpointBound k ℓ)/c

def sizeTwoLinearRatio (p q : ℝ) : ℝ :=
  let c := boxConstant p q
  let τ := sizeTwoCutoff p q
  max (1/(c*τ^2)) (max (linearEndpointRatio c p q) (linearEndpointRatio c q p))

def sizeTwoMix (p q : ℝ) : ℝ := 1/(1 + 2*sizeTwoLinearRatio p q)

def supportRight : Set Coordinates := {t | 3*t 1 ≤ t 0}

def a0 (t : Coordinates) : ℝ := t 0 * t 1 / W t ^ 2

def supportLeft : Set Coordinates := {t | 3*t 0 ≤ t 1}

def correctionB (t : Coordinates) : ℝ :=
  if t ∈ positiveOrthant then
    (if t ∈ supportRight then a0 t else 0) - (if t ∈ supportLeft then a0 t else 0)
  else 0

def sizeTwoCorrection (p q : ℝ) (t : Coordinates) : ℝ :=
  correctionA p q t + sizeTwoMix p q * correctionB t

def quadraticEndpointRatio (c η k ℓ : ℝ) : ℝ :=
  if k = 1 then 4*(4*designMoment ℓ+1)/(η*endpointB ℓ) else 8*regularEndpointBound k ℓ/c

def sizeTwoBaseRatio (p q : ℝ) : ℝ :=
  let c := boxConstant p q
  let τ := sizeTwoCutoff p q
  let η := sizeTwoMix p q
  max (1/(2*c*τ^2)) (max (quadraticEndpointRatio c η p q) (quadraticEndpointRatio c η q p))

def sizeTwoRiskRatio (p q : ℝ) : ℝ := (C p q + sizeTwoMix p q)^2 * sizeTwoBaseRatio p q

def sizeTwoStep (p q : ℝ) : ℝ := 1/(1 + C p q + sizeTwoMix p q + sizeTwoRiskRatio p q)

def improvedEstimator (m n : ℕ) : Samples m n → ℝ :=
  let p : ℝ := (m-1 : ℕ)
  let q : ℝ := (n-1 : ℕ)
  if 3 ≤ m ∧ 3 ≤ n then estimator (correctionA p q) (uniformStep p q)
  else estimator (sizeTwoCorrection p q) (sizeTwoStep p q)

theorem graybillDeal_inadmissible : DominationClaim :=
  GraybillDeal.graybillDeal_inadmissible

theorem improvedEstimator_dominates {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    DominatesGraybillDeal (improvedEstimator m n) :=
  GraybillDeal.improvedEstimator_dominates hm hn

end GraybillPalomar

#print axioms GraybillPalomar.graybillDeal_inadmissible
#print axioms GraybillPalomar.improvedEstimator_dominates
