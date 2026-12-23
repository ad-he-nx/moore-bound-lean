module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! # Feedback and capacity in a FIFO queue -/

@[expose] public section

namespace FifoFeedback

open scoped ENNReal

/-- Each of the finitely many messages has probability one over the alphabet size. -/
noncomputable def uniformMessages (α : Type) [Fintype α] [Nonempty α] : PMF α :=
  PMF.ofFintype (fun _ => (Fintype.card α : ℝ≥0∞)⁻¹) (by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by exact_mod_cast Fintype.card_ne_zero) (by simp))

@[simp] theorem uniformMessages_apply {α : Type} [Fintype α] [Nonempty α] (a : α) :
    uniformMessages α a = (Fintype.card α : ℝ≥0∞)⁻¹ := rfl

end FifoFeedback

namespace FifoFeedback

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

/-! ## Slotted time -/

abbrev Block (n : ℕ) := Fin n → ℕ

def extendBlock {n : ℕ} (a : Block n) (i : ℕ) : ℕ :=
  if hi : i < n then a ⟨i, hi⟩ else 0

inductive Feedback
  | none
  | full

abbrev Encoder (M : ℕ) := (i : ℕ) → Fin (M + 1) → Block i → ℕ

def lastDeparture {n : ℕ} (d : Block n) : ℕ :=
  if hn : 0 < n then d ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ else 0

def run {M : ℕ} (f : Encoder M) (u : Fin (M + 1)) (s : ℕ → ℕ) :
    (n : ℕ) → Block n
  | 0 => Fin.elim0
  | i + 1 =>
    let d := run f u s i
    Fin.snoc d (max (f i u d) (lastDeparture d) + s i)

structure Code (n M : ℕ) where
  encode : Encoder M
  decode : Block n → Fin (M + 1)

noncomputable def iidBlock (p : PMF ℕ) : (n : ℕ) → PMF (Block n)
  | 0 => PMF.pure Fin.elim0
  | n + 1 => (iidBlock p n).bind (fun xs => p.map (fun x => Fin.snoc xs x))

namespace Code

def permitted {n M : ℕ} (c : Code n M) (fb : Feedback) : Prop :=
  match fb with
  | .none => ∀ i < n, ∀ u d d', c.encode i u d = c.encode i u d'
  | .full => True

def outputs {n M : ℕ} (c : Code n M) (u : Fin (M + 1)) (s : Block n) :
    Block n × Block n :=
  let service := extendBlock s
  (fun i => c.encode i u (run c.encode u service i), run c.encode u service n)

noncomputable def outcomeLaw {n M : ℕ} (c : Code n M) (p : PMF ℕ) :
    PMF (Fin (M + 1) × Block n × Block n) :=
  (FifoFeedback.uniformMessages (Fin (M + 1))).bind
    (fun u => (iidBlock p n).map (fun s => (u, c.outputs u s)))

def strictArrivals {n M : ℕ} (c : Code n M) (p : PMF ℕ) : Prop :=
  ∀ x ∈ (c.outcomeLaw p).support, StrictMono x.2.1

noncomputable def expectedTime {n M : ℕ} (c : Code n M) (p : PMF ℕ) : ℝ≥0∞ :=
  ∑' x, c.outcomeLaw p x * (lastDeparture x.2.2 : ℝ≥0∞)

noncomputable def error {n M : ℕ} (c : Code n M) (p : PMF ℕ) : ℝ≥0∞ :=
  ∑' x, if c.decode x.2.2 = x.1 then 0 else c.outcomeLaw p x

structure Meets {n M : ℕ} (c : Code n M) (p : PMF ℕ) (fb : Feedback)
    (T : ℝ) (ε : ℝ≥0∞) : Prop where
  permitted : c.permitted fb
  strictArrivals : c.strictArrivals p
  time : c.expectedTime p ≤ ENNReal.ofReal T
  error : c.error p ≤ ε

end Code

noncomputable def mean (p : PMF ℕ) : ℝ≥0∞ :=
  ∑' k, p k * (k : ℝ≥0∞)

def interior (p : PMF ℕ) (rate : ℝ) : Prop :=
  0 < rate ∧ rate * (mean p).toReal < 1

def AchievableAt (p : PMF ℕ) (fb : Feedback) (rate R : ℝ) : Prop :=
  ∀ γ : ℝ, 0 < γ →
    ∃ ε : ℕ → ℝ≥0∞, Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∃ (M : ℕ) (c : Code n M),
        c.Meets p fb (n / rate) (ε n) ∧
          R - γ < rate * Real.log (M + 1) / n

def Achievable (p : PMF ℕ) (fb : Feedback) (R : ℝ) : Prop :=
  ∀ γ : ℝ, 0 < γ →
    ∃ (T : ℕ → ℝ) (ε : ℕ → ℝ≥0∞), Tendsto T atTop atTop ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ j in atTop, ∃ (n M : ℕ) (c : Code n M),
        0 < n ∧ 0 < T j ∧ c.Meets p fb (T j) (ε j) ∧ R - γ < Real.log (M + 1) / T j

noncomputable def capacityAt (p : PMF ℕ) (fb : Feedback) (rate : ℝ) : ℝ≥0∞ :=
  ⨆ R : {R : ℝ // AchievableAt p fb rate R}, ENNReal.ofReal (R : ℝ)

noncomputable def capacity (p : PMF ℕ) (fb : Feedback) : ℝ≥0∞ :=
  ⨆ R : {R : ℝ // Achievable p fb R}, ENNReal.ofReal (R : ℝ)

def DeterministicService (p : PMF ℕ) : Prop :=
  ∃ b : ℕ, 0 < b ∧ p = PMF.pure b

def ShiftedGeometricService (p : PMF ℕ) : Prop :=
  ∃ (shift : ℕ) (θ : ℝ), 0 < θ ∧ θ < 1 ∧
    ∀ k : ℕ, (p k).toReal =
      if shift < k then θ * (1 - θ) ^ (k - shift - 1) else 0

def SlottedFixedRateClassification : Prop :=
  ∀ (p : PMF ℕ) (rate : ℝ), p 0 = 0 → mean p ≠ ⊤ → interior p rate →
    (capacityAt p .none rate = capacityAt p .full rate ↔
      DeterministicService p ∨ ShiftedGeometricService p)

def SlottedOptimizedClassification : Prop :=
  ∀ p : PMF ℕ, p 0 = 0 → mean p ≠ ⊤ →
    (capacity p .none = capacity p .full ↔
      DeterministicService p ∨ ShiftedGeometricService p)

/-! ## Continuous time -/

noncomputable section

-- In the proof these recursions live in a separate module. Keep their auxiliary
-- matchers distinct from those of the slotted and continuous encoders.
section
set_option bootstrap.genMatcherCode false

abbrev ContinuousBlock : ℕ → Type
  | 0 => Unit
  | n + 1 => ContinuousBlock n × ℝ≥0

@[reducible] def continuousBlockMeasurableSpace : (n : ℕ) → MeasurableSpace (ContinuousBlock n)
  | 0 => ⊤
  | n + 1 =>
    letI := continuousBlockMeasurableSpace n
    Prod.instMeasurableSpace

attribute [instance] continuousBlockMeasurableSpace

def continuousLast : {n : ℕ} → ContinuousBlock n → ℝ≥0
  | 0, _ => 0
  | _ + 1, a => a.2

def continuousOrdered : {n : ℕ} → ContinuousBlock n → Prop
  | 0, _ => True
  | _ + 1, a => continuousOrdered a.1 ∧ continuousLast a.1 ≤ a.2

noncomputable def continuousServices (F : Measure ℝ≥0) : (n : ℕ) → Measure (ContinuousBlock n)
  | 0 => Measure.dirac ()
  | n + 1 => (continuousServices F n).prod F

end

abbrev ContinuousEncoder (M : ℕ) := (i : ℕ) → Fin (M + 1) → ContinuousBlock i → ℝ≥0

def continuousRun {M : ℕ} (f : ContinuousEncoder M) (u : Fin (M + 1)) :
    (n : ℕ) → ContinuousBlock n → ContinuousBlock n
  | 0, _ => ()
  | n + 1, s =>
    let d := continuousRun f u n s.1
    (d, max (f n u d) (continuousLast d) + s.2)

def continuousRunArrivals {M : ℕ} (f : ContinuousEncoder M) (u : Fin (M + 1)) :
    (n : ℕ) → ContinuousBlock n → ContinuousBlock n
  | 0, _ => ()
  | n + 1, s =>
    (continuousRunArrivals f u n s.1, f n u (continuousRun f u n s.1))

structure ContinuousCode (n M : ℕ) where
  encode : ContinuousEncoder M
  measurable_encode : ∀ i u, Measurable (encode i u)
  decode : ContinuousBlock n → Fin (M + 1)
  measurable_decode : Measurable decode

theorem continuousAlphabet_nonempty (M : ℕ) : Nonempty (Fin (M + 1)) :=
  ⟨⟨0, Nat.zero_lt_succ M⟩⟩

noncomputable def continuousMessageLaw (M : ℕ) : Measure (Fin (M + 1)) :=
  (@FifoFeedback.uniformMessages (Fin (M + 1)) _ (continuousAlphabet_nonempty M)).toMeasure

namespace ContinuousCode

variable {n M : ℕ}

def permitted (c : ContinuousCode n M) (fb : Feedback) : Prop :=
  Feedback.rec (motive := fun _ => Prop)
    (∀ i < n, ∀ u d d', c.encode i u d = c.encode i u d') True fb

noncomputable def trialLaw (F : Measure ℝ≥0) (M i : ℕ) :
    Measure (Fin (M + 1) × ContinuousBlock i) :=
  (continuousMessageLaw M).prod (continuousServices F i)

noncomputable def jointLaw (c : ContinuousCode n M) (F : Measure ℝ≥0) (i : ℕ) :
    Measure (Fin (M + 1) × ContinuousBlock i) :=
  (trialLaw F M i).map (fun z => (z.1, continuousRun c.encode z.1 i z.2))

def ordered (c : ContinuousCode n M) (F : Measure ℝ≥0) : Prop :=
  ∀ᵐ z ∂trialLaw F M n, continuousOrdered (continuousRunArrivals c.encode z.1 n z.2)

noncomputable def expectedTime (c : ContinuousCode n M) (F : Measure ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ z, (continuousLast z.2 : ℝ≥0∞) ∂(c.jointLaw F n)

noncomputable def error (c : ContinuousCode n M) (F : Measure ℝ≥0) : ℝ≥0∞ :=
  c.jointLaw F n {z | c.decode z.2 ≠ z.1}

structure Meets (c : ContinuousCode n M) (F : Measure ℝ≥0) (fb : Feedback)
    (T : ℝ) (ε : ℝ≥0∞) : Prop where
  permitted : c.permitted fb
  ordered : c.ordered F
  time : c.expectedTime F ≤ ENNReal.ofReal T
  error : c.error F ≤ ε

end ContinuousCode

noncomputable def continuousMean (F : Measure ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ t, (t : ℝ≥0∞) ∂F

def continuousInterior (F : Measure ℝ≥0) (rate : ℝ) : Prop :=
  0 < rate ∧ rate * (continuousMean F).toReal < 1

def ContinuousAchievableAt (F : Measure ℝ≥0) (fb : Feedback) (rate R : ℝ) : Prop :=
  ∀ γ : ℝ, 0 < γ →
    ∃ ε : ℕ → ℝ≥0∞, Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∃ (M : ℕ) (c : ContinuousCode n M),
        c.Meets F fb (n / rate) (ε n) ∧ R - γ < rate * Real.log (M + 1) / n

def ContinuousAchievable (F : Measure ℝ≥0) (fb : Feedback) (R : ℝ) : Prop :=
  ∀ γ : ℝ, 0 < γ →
    ∃ (T : ℕ → ℝ) (ε : ℕ → ℝ≥0∞), Tendsto T atTop atTop ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ j in atTop, ∃ (n M : ℕ) (c : ContinuousCode n M),
        0 < n ∧ 0 < T j ∧ c.Meets F fb (T j) (ε j) ∧ R - γ < Real.log (M + 1) / T j

noncomputable def continuousCapacityAt (F : Measure ℝ≥0) (fb : Feedback) (rate : ℝ) : ℝ≥0∞ :=
  ⨆ R : {R : ℝ // ContinuousAchievableAt F fb rate R}, ENNReal.ofReal (R : ℝ)

noncomputable def continuousCapacity (F : Measure ℝ≥0) (fb : Feedback) : ℝ≥0∞ :=
  ⨆ R : {R : ℝ // ContinuousAchievable F fb R}, ENNReal.ofReal (R : ℝ)

noncomputable abbrev continuousTimeMeasure : Measure ℝ≥0 := volume.comap NNReal.toReal

noncomputable def continuousLogDensity (P : Measure ℝ≥0) (t : ℝ≥0) : ℝ :=
  Real.log (P.rnDeriv continuousTimeMeasure t).toReal

def ContinuousFiniteEntropy (P : Measure ℝ≥0) : Prop :=
  P ≪ continuousTimeMeasure ∧ Integrable (continuousLogDensity P) P

noncomputable def continuousExponential (r : ℝ) : Measure ℝ≥0 :=
  continuousTimeMeasure.withDensity (fun t => ENNReal.ofReal (r * Real.exp (-(r * t))))

noncomputable def continuousServiceTranslate (F : Measure ℝ≥0) (w : ℝ≥0) : Measure ℝ≥0 :=
  F.map (fun s => w + s)

def ShiftedExponentialService (F : Measure ℝ≥0) : Prop :=
  ∃ (b : ℝ≥0) (r : ℝ), 0 < r ∧ F = continuousServiceTranslate (continuousExponential r) b

def ContinuousNegativeInfiniteEntropy (F : Measure ℝ≥0) : Prop :=
  F ≪ continuousTimeMeasure ∧
    (∫⁻ s, ENNReal.ofReal (max (continuousLogDensity F s) 0) ∂F) = ⊤

end

/-! ## The classification -/

theorem slottedFixedRateClassification : SlottedFixedRateClassification := by sorry

theorem slottedOptimizedClassification : SlottedOptimizedClassification := by sorry

theorem continuousFixedRateClassification (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hm : continuousMean F ≠ ⊤) {rate : ℝ} (hI : continuousInterior F rate) :
    (ContinuousFiniteEntropy F →
      (continuousCapacityAt F .none rate = continuousCapacityAt F .full rate ↔
        ShiftedExponentialService F) ∧
      (¬ ShiftedExponentialService F →
        continuousCapacityAt F .none rate < continuousCapacityAt F .full rate)) ∧
    (F.singularPart continuousTimeMeasure ≠ 0 ∨ ContinuousNegativeInfiniteEntropy F →
      continuousCapacityAt F .none rate = ⊤ ∧ continuousCapacityAt F .full rate = ⊤) := by sorry

theorem continuousOptimizedClassification (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hm : continuousMean F ≠ ⊤) (hs : 0 < (continuousMean F).toReal) :
    (ContinuousFiniteEntropy F →
      (continuousCapacity F .none = continuousCapacity F .full ↔
        ShiftedExponentialService F) ∧
      (¬ ShiftedExponentialService F →
        continuousCapacity F .none < continuousCapacity F .full)) ∧
    (F.singularPart continuousTimeMeasure ≠ 0 ∨ ContinuousNegativeInfiniteEntropy F →
      continuousCapacity F .none = ⊤ ∧ continuousCapacity F .full = ⊤) := by sorry

end FifoFeedback
