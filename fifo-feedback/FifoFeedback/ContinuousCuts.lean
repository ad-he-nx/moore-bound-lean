module

public import FifoFeedback.ContinuousBlocks

@[expose] public section


/-! # Continuous queue laws under finite prefix projections and time cuts -/

namespace FifoFeedback

open MeasureTheory Set
open scoped ENNReal NNReal

/-- Subtract a departure timestamp from the arrivals and clip at zero. -/
def continuousShift : {n : ℕ} → ContinuousBlock n → ℝ≥0 → ContinuousBlock n
  | 0, _, _ => ()
  | _ + 1, a, t => (continuousShift a.1 t, a.2 - t)

@[fun_prop]
theorem measurable_continuousShift (n : ℕ) :
    Measurable (Function.uncurry (@continuousShift n)) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    change Measurable (fun z : (ContinuousBlock n × ℝ≥0) × ℝ≥0 =>
      (continuousShift z.1.1 z.2, z.1.2 - z.2))
    exact (ih.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
      ((measurable_snd.comp measurable_fst).sub measurable_snd)

theorem continuousOrdered_shift {n : ℕ} {a : ContinuousBlock n} (ha : continuousOrdered a)
    (t : ℝ≥0) : continuousOrdered (continuousShift a t) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine ⟨ih ha.1, ?_⟩
    cases n with
    | zero => exact zero_le
    | succ n => exact tsub_le_tsub_right ha.2 _

/-- Departures of a suffix when the clock still includes the preceding
departure time. -/
def continuousDepartureFrom : {n : ℕ} → ℝ≥0 → ContinuousBlock n →
    ContinuousBlock n → ContinuousBlock n
  | 0, _, _, _ => ()
  | 1, t, a, s => ((), max a.2 t + s.2)
  | _ + 2, t, a, s =>
    let d := continuousDepartureFrom t a.1 s.1
    (d, max a.2 (continuousLast d) + s.2)

/-- The FIFO suffix is reproduced from an empty queue by shifting and
clipping the original suffix arrivals. -/
theorem continuousDepartureFrom_shift {n : ℕ} (a s : ContinuousBlock n) (t : ℝ≥0) :
    continuousShift (continuousDepartureFrom t a s) t =
      continuousDeparture (continuousShift a t) s := by
  have h (n : ℕ) (a s : ContinuousBlock n) (hn : 0 < n) :
      t ≤ continuousLast (continuousDepartureFrom t a s) ∧
        continuousShift (continuousDepartureFrom t a s) t =
          continuousDeparture (continuousShift a t) s := by
    induction n with
    | zero => omega
    | succ n ih =>
      cases n with
      | zero =>
        constructor
        · exact (le_max_right _ _).trans le_self_add
        · change ((), (max a.2 t + s.2) - t) =
            ((), max (a.2 - t) 0 + s.2)
          rw [max_eq_left zero_le, ← tsub_add_eq_max, add_right_comm, add_tsub_cancel_right]
      | succ n =>
        obtain ⟨hprior, hp⟩ := ih a.1 s.1 (Nat.succ_pos _)
        let d := continuousDepartureFrom t a.1 s.1
        have hl : t ≤ continuousLast d := hprior
        have hshift : continuousLast (continuousShift d t) = continuousLast d - t := rfl
        have hmax : t ≤ max a.2 (continuousLast d) := hl.trans (le_max_right _ _)
        constructor
        · exact hmax.trans le_self_add
        · apply Prod.ext
          · exact hp
          · change (max a.2 (continuousLast d) + s.2) - t =
              max (a.2 - t) (continuousLast (continuousDeparture (continuousShift a.1 t) s.1)) + s.2
            rw [← hp, hshift]
            have hdiff : max a.2 (continuousLast d) - t =
                max (a.2 - t) (continuousLast d - t) := by
              rcases le_total a.2 (continuousLast d) with h | h
              · rw [max_eq_right h, max_eq_right (tsub_le_tsub_right h _)]
              · rw [max_eq_left h, max_eq_left (tsub_le_tsub_right h _)]
            rw [add_comm _ s.2, add_tsub_assoc_of_le hmax, hdiff, add_comm]
  cases n with
  | zero => rfl
  | succ n => exact (h (n + 1) a s (Nat.succ_pos _)).2

theorem continuousOutput_prefix (F : Measure ℝ≥0) [IsProbabilityMeasure F] {n : ℕ}
    (μ : Measure (ContinuousBlock (n + 1))) [IsFiniteMeasure μ] :
    (continuousOutput F μ).map Prod.fst = continuousOutput F (μ.map Prod.fst) := by
  unfold continuousOutput
  rw [Measure.map_map measurable_fst (measurable_continuousDeparture (n + 1))]
  have hsvc : (continuousServices F (n + 1)).map Prod.fst = continuousServices F n := by
    change ((continuousServices F n).prod F).fst = continuousServices F n
    exact Measure.fst_prod
  rw [← hsvc]
  have hfinite : IsProbabilityMeasure (continuousServices F (n + 1)) :=
    continuousServices_isProbabilityMeasure F (n + 1)
  rw [Measure.map_prod_map μ (continuousServices F (n + 1)) measurable_fst measurable_fst,
    Measure.map_map (measurable_continuousDeparture n) (measurable_fst.prodMap measurable_fst)]
  rfl

theorem continuousOrdered_prefix {n : ℕ} {μ : Measure (ContinuousBlock (n + 1))}
    (hμ : ∀ᵐ a ∂μ, continuousOrdered a) :
    ∀ᵐ a ∂(μ.map Prod.fst), continuousOrdered a := by
  apply (ae_map_iff (p := @continuousOrdered n) measurable_fst.aemeasurable
    (measurableSet_continuousOrdered n)).mpr
  exact hμ.mono fun _ ha => ha.1

/-- Injectivity makes the exactly realizing finite arrival laws consistent
whenever the target departure laws are consistent. -/
theorem continuousExactBlocks_prefix_consistent (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hF : ∀ δ : ℝ≥0, 0 < δ → F (Iic δ) ≠ 0)
    (α Q : (n : ℕ) → Measure (ContinuousBlock n))
    [∀ n, IsFiniteMeasure (α n)]
    (hα : ∀ n, ∀ᵐ a ∂(α n), continuousOrdered a)
    (hout : ∀ n, continuousOutput F (α n) = Q n)
    (hQ : ∀ n, (Q (n + 1)).map Prod.fst = Q n) :
    ∀ n, (α (n + 1)).map Prod.fst = α n := by
  intro n
  apply continuousBlock_injective F hF _ _ (continuousOrdered_prefix (hα (n + 1))) (hα n)
  rw [← continuousOutput_prefix F, hout, hQ, hout]

end FifoFeedback
