module

public import FifoFeedback.UniformMessages

public import FifoFeedback.MapProbability

public import FifoFeedback.ContinuousExtraction
public import FifoFeedback.Operational

@[expose] public section


/-! # Operational codes for the continuous FIFO queue -/

namespace FifoFeedback

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

/-- The encoder sees the message and the departures of earlier packets. -/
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

theorem continuousRun_eq_departure {M : ℕ} (f : ContinuousEncoder M) (u : Fin (M + 1))
    (n : ℕ) (s : ContinuousBlock n) :
    continuousRun f u n s = continuousDeparture (continuousRunArrivals f u n s) s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (continuousRun f u n s.1,
        max (f n u (continuousRun f u n s.1)) (continuousLast (continuousRun f u n s.1)) + s.2) =
      (continuousDeparture (continuousRunArrivals f u n s.1) s.1,
        max (f n u (continuousRun f u n s.1))
          (continuousLast (continuousDeparture (continuousRunArrivals f u n s.1) s.1)) + s.2)
    rw [← ih]

theorem measurable_continuousRun {M : ℕ} {f : ContinuousEncoder M}
    (hf : ∀ i u, Measurable (f i u)) (u : Fin (M + 1)) (n : ℕ) :
    Measurable (continuousRun f u n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    let d := continuousRun f u n
    have hd : Measurable (fun s : ContinuousBlock (n + 1) => d s.1) :=
      ih.comp measurable_fst
    exact hd.prodMk ((((hf n u).comp hd).max ((measurable_continuousLast n).comp hd)).add
      measurable_snd)

theorem measurable_continuousRunArrivals {M : ℕ} {f : ContinuousEncoder M}
    (hf : ∀ i u, Measurable (f i u)) (u : Fin (M + 1)) (n : ℕ) :
    Measurable (continuousRunArrivals f u n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact (ih.comp measurable_fst).prodMk
      ((hf n u).comp ((measurable_continuousRun hf u n).comp measurable_fst))

structure ContinuousCode (n M : ℕ) where
  encode : ContinuousEncoder M
  measurable_encode : ∀ i u, Measurable (encode i u)
  decode : ContinuousBlock n → Fin (M + 1)
  measurable_decode : Measurable decode

theorem continuousAlphabet_nonempty (M : ℕ) : Nonempty (Fin (M + 1)) :=
  ⟨⟨0, Nat.zero_lt_succ M⟩⟩

/-- The uniform law on the code's messages. -/
noncomputable def continuousMessageLaw (M : ℕ) : Measure (Fin (M + 1)) :=
  (@FifoFeedback.uniformMessages (Fin (M + 1)) _ (continuousAlphabet_nonempty M)).toMeasure

instance continuousMessageLaw_isProbabilityMeasure (M : ℕ) :
    IsProbabilityMeasure (continuousMessageLaw M) :=
  inferInstanceAs (IsProbabilityMeasure (PMF.toMeasure _))

namespace ContinuousCode

variable {n M : ℕ}

def permitted (c : ContinuousCode n M) (fb : Feedback) : Prop :=
  Feedback.rec (motive := fun _ => Prop)
    (∀ i < n, ∀ u d d', c.encode i u d = c.encode i u d') True fb

def arrivals (c : ContinuousCode n M) (u : Fin (M + 1)) : (i : ℕ) → ContinuousBlock i
  | 0 => ()
  | i + 1 => (arrivals c u i, c.encode i u (simultaneousArrivals 0 i))

theorem continuousRunArrivals_of_permitted (c : ContinuousCode n M) (hc : c.permitted .none)
    (u : Fin (M + 1)) (i : ℕ) (hi : i ≤ n) (s : ContinuousBlock i) :
    continuousRunArrivals c.encode u i s = c.arrivals u i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change (continuousRunArrivals c.encode u i s.1, c.encode i u (continuousRun c.encode u i s.1)) =
      (c.arrivals u i, c.encode i u (simultaneousArrivals 0 i))
    rw [ih (Nat.le_of_succ_le hi), hc i (Nat.lt_of_succ_le hi)]

theorem continuousRun_of_permitted (c : ContinuousCode n M) (hc : c.permitted .none)
    (u : Fin (M + 1)) (i : ℕ) (hi : i ≤ n) (s : ContinuousBlock i) :
    continuousRun c.encode u i s = continuousDeparture (c.arrivals u i) s := by
  rw [continuousRun_eq_departure, continuousRunArrivals_of_permitted c hc u i hi]

theorem measurable_run (c : ContinuousCode n M) (i : ℕ) :
    Measurable (fun z : Fin (M + 1) × ContinuousBlock i => (z.1, continuousRun c.encode z.1 i z.2)) :=
  by
    intro B hB
    have he : (fun z : Fin (M + 1) × ContinuousBlock i =>
        (z.1, continuousRun c.encode z.1 i z.2)) ⁻¹' B =
        ⋃ u : Fin (M + 1), {u} ×ˢ ((fun s => (u, continuousRun c.encode u i s)) ⁻¹' B) := by
      ext z
      simp
    rw [he]
    exact MeasurableSet.iUnion fun u => (measurableSet_singleton u).prod
      ((measurable_const.prodMk (measurable_continuousRun c.measurable_encode u i)) hB)

noncomputable def trialLaw (F : Measure ℝ≥0) (M i : ℕ) :
    Measure (Fin (M + 1) × ContinuousBlock i) :=
  (continuousMessageLaw M).prod (continuousServices F i)

instance (F : Measure ℝ≥0) [IsProbabilityMeasure F] (M i : ℕ) :
    IsProbabilityMeasure (trialLaw F M i) := by
  unfold trialLaw
  infer_instance

noncomputable def jointLaw (c : ContinuousCode n M) (F : Measure ℝ≥0) (i : ℕ) :
    Measure (Fin (M + 1) × ContinuousBlock i) :=
  (trialLaw F M i).map (fun z => (z.1, continuousRun c.encode z.1 i z.2))

instance (c : ContinuousCode n M) (F : Measure ℝ≥0) [IsProbabilityMeasure F] (i : ℕ) :
    IsProbabilityMeasure (c.jointLaw F i) :=
  FifoFeedback.probability_map (c.measurable_run i).aemeasurable

theorem jointLaw_fst (c : ContinuousCode n M) (F : Measure ℝ≥0) [IsProbabilityMeasure F] (i : ℕ) :
    (c.jointLaw F i).map Prod.fst = continuousMessageLaw M := by
  rw [jointLaw, Measure.map_map measurable_fst (c.measurable_run i)]
  simp [trialLaw, Function.comp_def]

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

theorem Meets.full {c : ContinuousCode n M} {F : Measure ℝ≥0} {fb : Feedback}
    {T : ℝ} {ε : ℝ≥0∞} (h : c.Meets F fb T ε) :
    c.Meets F .full T ε :=
  ⟨trivial, h.ordered, h.time, h.error⟩

noncomputable def arrivalLaw (c : ContinuousCode n M) : Measure (ContinuousBlock n) :=
  (continuousMessageLaw M).map (fun u => c.arrivals u n)

instance (c : ContinuousCode n M) : IsProbabilityMeasure c.arrivalLaw :=
  FifoFeedback.probability_map (measurable_of_countable _).aemeasurable

theorem arrivalLaw_ordered {c : ContinuousCode n M} {F : Measure ℝ≥0}
    [IsProbabilityMeasure F] (hc : c.permitted .none) (hord : c.ordered F) :
    ∀ᵐ a ∂c.arrivalLaw, continuousOrdered a := by
  rw [arrivalLaw, ae_map_iff (measurable_of_countable _).aemeasurable
    (measurableSet_continuousOrdered n)]
  have h := ae_map_iff (μ := trialLaw F M n) measurable_fst.aemeasurable
    ({u | continuousOrdered (c.arrivals u n)} : Set (Fin (M + 1))).to_countable.measurableSet
  have hfst : (trialLaw F M n).map Prod.fst = continuousMessageLaw M :=
    by simp [trialLaw]
  rw [← hfst, h]
  filter_upwards [hord] with z hz
  rwa [continuousRunArrivals_of_permitted c hc z.1 n le_rfl z.2] at hz

theorem jointLaw_snd_of_permitted (c : ContinuousCode n M) (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] (hc : c.permitted .none) :
    (c.jointLaw F n).map Prod.snd = continuousOutput F c.arrivalLaw := by
  unfold jointLaw continuousOutput arrivalLaw
  rw [Measure.map_map measurable_snd (c.measurable_run n)]
  have hm : Measurable (fun u => c.arrivals u n) := measurable_of_countable _
  have hprod := Measure.map_prod_map (continuousMessageLaw M) (continuousServices F n) hm
    (measurable_id (α := ContinuousBlock n))
  rw [Measure.map_id] at hprod
  rw [hprod, Measure.map_map (measurable_continuousDeparture n) (hm.prodMap measurable_id)]
  congr 1
  funext z
  exact c.continuousRun_of_permitted hc z.1 n le_rfl z.2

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

theorem continuousAchievableAt_full {F : Measure ℝ≥0} {fb : Feedback} {rate R : ℝ}
    (h : ContinuousAchievableAt F fb rate R) : ContinuousAchievableAt F .full rate R := by
  intro γ hγ
  obtain ⟨ε, hε, hcode⟩ := h γ hγ
  refine ⟨ε, hε, hcode.mono ?_⟩
  rintro n ⟨M, c, hc, hr⟩
  exact ⟨M, c, hc.full, hr⟩

theorem continuousAchievable_full {F : Measure ℝ≥0} {fb : Feedback} {R : ℝ}
    (h : ContinuousAchievable F fb R) : ContinuousAchievable F .full R := by
  intro γ hγ
  obtain ⟨T, ε, hT, hε, hcode⟩ := h γ hγ
  refine ⟨T, ε, hT, hε, hcode.mono ?_⟩
  rintro j ⟨n, M, c, hn, htime, hc, hr⟩
  exact ⟨n, M, c, hn, htime, hc.full, hr⟩

theorem continuousCapacityAt_le_full (F : Measure ℝ≥0) (fb : Feedback) (rate : ℝ) :
    continuousCapacityAt F fb rate ≤ continuousCapacityAt F .full rate := by
  refine iSup_le fun R => ?_
  exact le_iSup (fun S : {S : ℝ // ContinuousAchievableAt F .full rate S} =>
    ENNReal.ofReal (S : ℝ)) ⟨R, continuousAchievableAt_full R.property⟩

theorem continuousCapacity_le_full (F : Measure ℝ≥0) (fb : Feedback) :
    continuousCapacity F fb ≤ continuousCapacity F .full := by
  refine iSup_le fun R => ?_
  exact le_iSup (fun S : {S : ℝ // ContinuousAchievable F .full S} =>
    ENNReal.ofReal (S : ℝ)) ⟨R, continuousAchievable_full R.property⟩

end FifoFeedback
