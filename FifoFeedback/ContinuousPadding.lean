module

public import FifoFeedback.ContinuousNoFeedbackCoding

@[expose] public section


/-! # Padding a no-feedback schedule at its last arrival -/

namespace FifoFeedback

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal

def continuousPadArrivals {k : ℕ} (a : ContinuousBlock k) : (j : ℕ) → ContinuousBlock (k + j)
  | 0 => a
  | j + 1 => (continuousPadArrivals a j, continuousLast a)

def continuousPadPrefix (k : ℕ) : (j : ℕ) → ContinuousBlock (k + j) → ContinuousBlock k
  | 0, d => d
  | j + 1, d => continuousPadPrefix k j d.1

theorem measurable_continuousPadPrefix (k j : ℕ) :
    Measurable (continuousPadPrefix k j) := by
  induction j with
  | zero => exact measurable_id
  | succ j ih => exact ih.comp measurable_fst

theorem continuousPadArrivals_last {k : ℕ} (a : ContinuousBlock k) (j : ℕ) :
    continuousLast (continuousPadArrivals a j) = continuousLast a := by
  cases j <;> rfl

theorem continuousPadArrivals_ordered {k : ℕ} (a : ContinuousBlock k)
    (ha : continuousOrdered a) (j : ℕ) :
    continuousOrdered (continuousPadArrivals a j) := by
  induction j with
  | zero => exact ha
  | succ j ih => exact ⟨ih, (continuousPadArrivals_last a j).le⟩

theorem continuousPadDeparture_succ {k : ℕ} (a : ContinuousBlock k) (j : ℕ)
    (s : ContinuousBlock (k + (j + 1))) :
    continuousDeparture (continuousPadArrivals a (j + 1)) s =
      (continuousDeparture (continuousPadArrivals a j) s.1,
       continuousLast (continuousDeparture (continuousPadArrivals a j) s.1) + s.2) := by
  let p := continuousPadArrivals a j
  change (continuousDeparture p s.1, max (continuousLast a)
    (continuousLast (continuousDeparture p s.1)) + s.2) = _
  have h := continuousLast_le_departure p s.1
  rw [show continuousLast p = continuousLast a from continuousPadArrivals_last a j] at h
  rw [max_eq_right h]

theorem continuousScheduleMean_pad (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    {k : ℕ} (a : ContinuousBlock k) (j : ℕ) :
    continuousScheduleMean F (continuousPadArrivals a j) =
      continuousScheduleMean F a + (j : ℝ≥0∞) * continuousMean F := by
  induction j with
  | zero => simp [continuousPadArrivals]
  | succ j ih =>
    let u (x : ContinuousBlock (k + j)) :=
      (continuousLast (continuousDeparture (continuousPadArrivals a j) x) : ℝ≥0∞)
    have hu : Measurable u := measurable_coe_nnreal_ennreal.comp
      ((measurable_continuousLast (k + j)).comp
        ((measurable_continuousDeparture (k+j)).comp (measurable_const.prodMk measurable_id)))
    let μ := continuousServices F (k + j)
    have hm : Measurable (fun z : ContinuousBlock (k + j) × ℝ≥0 => u z.1 + (z.2 : ℝ≥0∞)) :=
      (hu.comp measurable_fst).add (measurable_coe_nnreal_ennreal.comp measurable_snd)
    change (∫⁻ s, (continuousLast (continuousDeparture (continuousPadArrivals a (j + 1)) s) : ℝ≥0∞)
      ∂μ.prod F) = _
    have hlast (s : ContinuousBlock (k + (j + 1))) :
        (continuousLast (continuousDeparture (continuousPadArrivals a (j + 1)) s) : ℝ≥0∞) =
          u s.1 + (s.2 : ℝ≥0∞) := by
      rw [continuousPadDeparture_succ]
      exact ENNReal.coe_add _ _
    simp_rw [hlast]
    change (∫⁻ z, u z.1 + (z.2 : ℝ≥0∞) ∂μ.prod F) = _
    rw [lintegral_prod _ hm.aemeasurable]
    have he (x : ContinuousBlock (k + j)) : (∫⁻ y : ℝ≥0, u x + (y : ℝ≥0∞) ∂F) =
        u x + continuousMean F := by
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, continuousMean]
    simp_rw [he]
    rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
    change continuousScheduleMean F (continuousPadArrivals a j) + continuousMean F = _
    rw [ih, Nat.cast_succ, add_mul, one_mul, add_assoc]

theorem continuousScheduleError_pad {Y : Type*} [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] {k : ℕ}
    (a : ContinuousBlock k) {decode : ContinuousBlock k → Y} (hd : Measurable decode) (u : Y) (j : ℕ) :
    continuousServices F (k + j) {s |
      decode (continuousPadPrefix k j (continuousDeparture (continuousPadArrivals a j) s)) ≠ u} =
      continuousServices F k {s | decode (continuousDeparture a s) ≠ u} := by
  induction j with
  | zero => rfl
  | succ j ih =>
    let B : Set (ContinuousBlock (k + j)) := {s |
      decode (continuousPadPrefix k j (continuousDeparture (continuousPadArrivals a j) s)) ≠ u}
    have hB : MeasurableSet B := ((measurableSet_singleton u).preimage
      (hd.comp ((measurable_continuousPadPrefix k j).comp
        ((measurable_continuousDeparture (k + j)).comp (measurable_const.prodMk measurable_id))))).compl
    rw [← ih]
    change ((continuousServices F (k + j)).prod F) {s |
      decode (continuousPadPrefix k (j + 1) (continuousDeparture (continuousPadArrivals a (j + 1)) s)) ≠ u} =
        continuousServices F (k + j) B
    simp_rw [continuousPadDeparture_succ]
    change ((continuousServices F (k + j)).prod F) (Prod.fst ⁻¹' B) = _
    rw [← Measure.map_apply measurable_fst hB, Measure.map_fst_prod, measure_univ, one_smul]

end FifoFeedback
