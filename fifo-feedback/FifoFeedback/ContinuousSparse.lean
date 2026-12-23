module

public import FifoFeedback.ContinuousNoFeedbackCoding
public import FifoFeedback.ContinuousInfiniteInformation
public import FifoFeedback.MeasurableScore

@[expose] public section

set_option backward.privateInPublic true


/-! # Sparse no-feedback schedules with observable usable positions -/

namespace FifoFeedback

open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open scoped ENNReal NNReal Topology

def continuousOffsetsBounded : {n : ℕ} → ContinuousBlock n → Prop
  | 0, _ => True
  | _ + 1, w => continuousOffsetsBounded w.1 ∧ w.2 ≤ 1

theorem measurableSet_continuousOffsetsBounded (n : ℕ) :
    MeasurableSet {w : ContinuousBlock n | continuousOffsetsBounded w} := by
  induction n with
  | zero => exact MeasurableSet.univ
  | succ n ih =>
    have hp : MeasurableSet {w : ContinuousBlock (n + 1) | w.2 ≤ (1 : ℝ≥0)} :=
      measurableSet_le measurable_snd measurable_const
    exact (measurable_fst ih).inter hp

theorem continuousUniform_offsetsBounded (n : ℕ) :
    ∀ᵐ w ∂continuousServices (continuousUniform 1) n, continuousOffsetsBounded w := by
  letI := continuousUniform_isProbabilityMeasure 1 zero_lt_one
  have h1 : ∀ᵐ t ∂continuousUniform 1, t ≤ 1 := by
    rw [continuousUniform, ENNReal.coe_one, inv_one, one_smul]
    exact (ae_restrict_mem measurableSet_Iio).mono (fun _ h => le_of_lt h)
  induction n with
  | zero => exact ae_of_all _ (fun _ => trivial)
  | succ n ih =>
    have hm : MeasurableSet {w : ContinuousBlock (n + 1) | continuousOffsetsBounded w} :=
      measurableSet_continuousOffsetsBounded (n + 1)
    change ∀ᵐ w : ContinuousBlock n × ℝ≥0
      ∂(continuousServices (continuousUniform 1) n).prod (continuousUniform 1),
        @continuousOffsetsBounded (n + 1) w
    exact (Measure.ae_prod_iff_ae_ae hm).mpr (ih.mono (fun _ hw => h1.mono (fun _ ht => ⟨hw, ht⟩)))

def continuousSparseArrivals (L : ℝ≥0) : {n : ℕ} → ContinuousBlock n → ContinuousBlock n
  | 0, _ => ()
  | n + 1, w => (continuousSparseArrivals L w.1, ((n + 1 : ℕ) : ℝ≥0) * L + w.2)

theorem measurable_continuousSparseArrivals (L : ℝ≥0) (n : ℕ) :
    Measurable (@continuousSparseArrivals L n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact (ih.comp measurable_fst).prodMk (measurable_const.add measurable_snd)

theorem continuousSparseArrivals_last (L : ℝ≥0) {n : ℕ} (w : ContinuousBlock n)
    (hw : continuousOffsetsBounded w) :
    continuousLast (continuousSparseArrivals L w) ≤ (n : ℝ≥0) * L + 1 := by
  cases n with
  | zero => exact zero_le
  | succ n => exact add_le_add le_rfl hw.2

theorem continuousSparseArrivals_ordered (L : ℝ≥0) (hL : 1 ≤ L) {n : ℕ}
    (w : ContinuousBlock n) (hw : continuousOffsetsBounded w) :
    continuousOrdered (continuousSparseArrivals L w) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine ⟨ih w.1 hw.1, (continuousSparseArrivals_last L w.1 hw.1).trans ?_⟩
    change (n : ℝ≥0) * L + 1 ≤ ((n + 1 : ℕ) : ℝ≥0) * L + w.2
    rw [Nat.cast_succ, add_mul, one_mul]
    exact (add_le_add le_rfl hL).trans le_self_add

noncomputable def continuousSparseDecodeScore (L : ℝ≥0) (g : ℝ≥0 × ℝ≥0 → ℝ) :
    {n : ℕ} → ContinuousBlock n → ContinuousBlock n → ℝ
  | 0, _, _ => 0
  | n + 1, w, d =>
    let t := ((n + 1 : ℕ) : ℝ≥0) * L
    continuousSparseDecodeScore L g w.1 d.1 +
      if continuousLast d.1 ≤ t then g (w.2, d.2 - t) else 0

noncomputable def continuousSparseUsable (L : ℝ≥0) : {n : ℕ} → ContinuousBlock n → ℝ
  | 0, _ => 0
  | n + 1, d => continuousSparseUsable L d.1 +
      if continuousLast d.1 ≤ ((n + 1 : ℕ) : ℝ≥0) * L then 1 else 0

theorem measurable_continuousSparseDecodeScore (L : ℝ≥0) {g : ℝ≥0 × ℝ≥0 → ℝ}
    (hg : Measurable g) (n : ℕ) :
    Measurable (fun z : ContinuousBlock n × ContinuousBlock n => continuousSparseDecodeScore L g z.1 z.2) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    let t := ((n + 1 : ℕ) : ℝ≥0) * L
    have hd : Measurable (fun z : ContinuousBlock (n + 1) × ContinuousBlock (n + 1) =>
        continuousLast z.2.1) := (measurable_continuousLast n).comp (measurable_fst.comp measurable_snd)
    exact (ih.comp ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))).add
      (Measurable.ite (measurableSet_le hd measurable_const) (hg.comp
        ((measurable_snd.comp measurable_fst).prodMk
          ((measurable_snd.comp measurable_snd).sub measurable_const))) measurable_const)

theorem continuousSparseDecodeScore_center (L : ℝ≥0) (g : ℝ≥0 × ℝ≥0 → ℝ) (M : ℝ)
    {n : ℕ} (w d : ContinuousBlock n) :
    continuousSparseDecodeScore L g w d =
      continuousSparseDecodeScore L (fun z => g z - M) w d + M * continuousSparseUsable L d := by
  induction n with
  | zero => simp [continuousSparseDecodeScore, continuousSparseUsable]
  | succ n ih =>
    simp only [continuousSparseDecodeScore, continuousSparseUsable, ih w.1 d.1]
    split <;> simp_all <;> ring

theorem continuousSparse_observation (L : ℝ≥0) {n : ℕ}
    (w s : ContinuousBlock (n + 1))
    (h : continuousLast (continuousDeparture (continuousSparseArrivals L w.1) s.1) ≤
      ((n + 1 : ℕ) : ℝ≥0) * L) :
    (continuousDeparture (continuousSparseArrivals L w) s).2 - ((n + 1 : ℕ) : ℝ≥0) * L =
      w.2 + s.2 := by
  change max (((n + 1 : ℕ) : ℝ≥0) * L + w.2)
    (continuousLast (continuousDeparture (continuousSparseArrivals L w.1) s.1)) + s.2 - _ = _
  rw [max_eq_left (h.trans le_self_add), add_assoc, add_tsub_cancel_left]

private def continuousSparseWorkload (L : ℝ≥0) {n : ℕ} (d : ContinuousBlock n) : ℝ :=
  max ((continuousLast d : ℝ) - ((n : ℝ) * (L : ℝ) + 1)) 0

/-- Every unusable position consumes at least (L-1) of service time
from the accumulated workload. -/
theorem continuousSparse_workload_bound (L : ℝ≥0) (hL : 1 ≤ L)
    {n : ℕ} (w s : ContinuousBlock n) (hw : continuousOffsetsBounded w) :
    let d := continuousDeparture (continuousSparseArrivals L w) s
    ((L : ℝ) - 1) * ((n : ℝ) - continuousSparseUsable L d) +
      continuousSparseWorkload L d ≤ (continuousServiceSum s : ℝ) := by
  induction n with
  | zero => simp [continuousSparseUsable, continuousSparseWorkload, continuousLast, continuousServiceSum]
  | succ n ih =>
    let d := continuousDeparture (continuousSparseArrivals L w.1) s.1
    let t := ((n : ℝ) + 1) * (L : ℝ)
    let B := continuousSparseWorkload L d
    let v := (continuousLast d : ℝ)
    let u := (w.2 : ℝ)
    let σ := (s.2 : ℝ)
    let d' := continuousDeparture (continuousSparseArrivals L w) s
    have ht : (((n + 1 : ℕ) : ℝ≥0) * L : ℝ≥0) = ⟨t, by positivity⟩ := by
      ext
      push_cast
      rfl
    have hu : u ≤ 1 := by exact_mod_cast hw.2
    have hσ : 0 ≤ σ := NNReal.coe_nonneg _
    have hL0 : 0 ≤ (L : ℝ) - 1 := by
      apply sub_nonneg.mpr
      exact_mod_cast hL
    have hD : (continuousLast d' : ℝ) = max (t + u) v + σ := by
      change ((max ((((n + 1 : ℕ) : ℝ≥0) * L) + w.2) (continuousLast d) + s.2 : ℝ≥0) : ℝ) = _
      simp only [NNReal.coe_add, NNReal.coe_max, NNReal.coe_mul, NNReal.coe_natCast, Nat.cast_succ]
      rfl
    have hB : B = max (v - ((n : ℝ) * (L : ℝ) + 1)) 0 := rfl
    have hB0 : 0 ≤ B := le_max_right _ _
    have hB' : continuousSparseWorkload L d' = max (max (t + u) v + σ - (t + 1)) 0 := by
      change max ((continuousLast d' : ℝ) - (((n + 1 : ℕ) : ℝ) * (L : ℝ) + 1)) 0 = _
      rw [hD, Nat.cast_succ]
    have hstep : continuousSparseWorkload L d' ≤
        B + σ - (if v ≤ t then 0 else (L : ℝ) - 1) := by
      rw [hB']
      by_cases h : v ≤ t
      · rw [if_pos h, sub_zero]
        have hm : max (t + u) v ≤ t + 1 := max_le (by linarith) (by linarith)
        exact max_le (by linarith) (by linarith)
      · rw [if_neg h]
        have hv : t < v := lt_of_not_ge h
        have hBv : v - ((n : ℝ) * (L : ℝ) + 1) ≤ B := le_max_left _ _
        have ht' : t = (n : ℝ) * (L : ℝ) + (L : ℝ) := by dsimp [t]; ring
        have hb : (L : ℝ) - 1 ≤ B := by linarith only [hv, hBv, ht']
        have hm : max (t + u) v ≤ t + 1 + B - ((L : ℝ) - 1) :=
          max_le (by linarith only [hu, hb]) (by linarith only [hBv, ht'])
        exact max_le (by linarith only [hm]) (by linarith only [hb, hσ])
    have hi := ih w.1 s.1 hw.1
    change ((L : ℝ) - 1) * ((n : ℝ) - continuousSparseUsable L d) + B ≤ _ at hi
    change ((L : ℝ) - 1) *
        (((n + 1 : ℕ) : ℝ) - (continuousSparseUsable L d +
          if continuousLast d ≤ ((n + 1 : ℕ) : ℝ≥0) * L then 1 else 0)) +
        continuousSparseWorkload L d' ≤ ((continuousServiceSum s.1 + s.2 : ℝ≥0) : ℝ)
    have hiff : (continuousLast d ≤ ((n + 1 : ℕ) : ℝ≥0) * L) ↔ v ≤ t := by
      rw [ht]
      rfl
    by_cases h : v ≤ t
    · rw [if_pos h, sub_zero] at hstep
      rw [if_pos (hiff.mpr h), Nat.cast_succ, NNReal.coe_add]
      nlinarith only [hi, hstep]
    · rw [if_neg h] at hstep
      rw [if_neg (fun hh => h (hiff.mp hh)), Nat.cast_succ, NNReal.coe_add]
      nlinarith only [hi, hstep]

theorem continuousSparse_unusable_bound (L : ℝ≥0) (hL : 1 ≤ L)
    {n : ℕ} (w s : ContinuousBlock n) (hw : continuousOffsetsBounded w) :
    ((L : ℝ) - 1) * ((n : ℝ) - continuousSparseUsable L
      (continuousDeparture (continuousSparseArrivals L w) s)) ≤ (continuousServiceSum s : ℝ) :=
  (le_add_of_nonneg_right (le_max_right _ _)).trans (continuousSparse_workload_bound L hL w s hw)

theorem continuousLast_departure_le_arrival_add_serviceSum {n : ℕ} (a s : ContinuousBlock n)
    (ha : continuousOrdered a) :
    continuousLast (continuousDeparture a s) ≤ continuousLast a + continuousServiceSum s := by
  induction n with
  | zero => simp [continuousLast, continuousServiceSum]
  | succ n ih =>
    change max a.2 (continuousLast (continuousDeparture a.1 s.1)) + s.2 ≤
      a.2 + (continuousServiceSum s.1 + s.2)
    rw [← add_assoc]
    exact add_le_add (max_le le_self_add ((ih a.1 s.1 ha.1).trans (add_le_add ha.2 le_rfl))) le_rfl

end FifoFeedback
