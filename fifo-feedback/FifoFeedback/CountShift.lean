module

public import FifoFeedback.Operational
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Measure.WithDensity

@[expose] public section


/-!
# Weighted shifts of slotted arrival counts

The count at index zero is the first positive slot. Each shift removes
a finite prefix and weights the remaining sequence by the number of
removed arrivals.
-/

namespace FifoFeedback

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

abbrev CountSchedule := ℕ → ℕ

def countShift (t : ℕ) (g : CountSchedule) : CountSchedule := fun i => g (t + i)

def countThrough (t : ℕ) (g : CountSchedule) : ℕ :=
  ∑ i ∈ Finset.range t, g i

theorem countShift_measurable (t : ℕ) : Measurable (countShift t) :=
  Measurable.of_eval (fun _ => measurable_pi_apply _)

theorem countThrough_measurable (t : ℕ) : Measurable (countThrough t) :=
  Finset.measurable_sum _ (fun _ _ => measurable_pi_apply _)

theorem countThrough_add (t u : ℕ) (g : CountSchedule) :
    countThrough (t + u) g = countThrough t g + countThrough u (countShift t g) := by
  unfold countThrough countShift
  rw [Finset.sum_range_add]

private theorem countThrough_le {t u : ℕ} (h : t ≤ u) (g : CountSchedule) :
    countThrough t g ≤ countThrough u g :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr h) (fun _ _ _ => zero_le)

theorem weight_measurable (p : ℝ≥0∞) (t : ℕ) :
    Measurable (fun g => p⁻¹ ^ countThrough t g) :=
  (measurable_of_countable (fun j : ℕ => p⁻¹ ^ j)).comp (countThrough_measurable t)

noncomputable def weightedShift (p : ℝ≥0∞) (t : ℕ) (μ : Measure CountSchedule) :
    Measure CountSchedule :=
  (μ.withDensity (fun g => p⁻¹ ^ countThrough t g)).map (countShift t)

private theorem lintegral_weightedShift (p : ℝ≥0∞) (t : ℕ) (μ : Measure CountSchedule)
    {f : CountSchedule → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ g, f g ∂(weightedShift p t μ) =
      ∫⁻ g, p⁻¹ ^ countThrough t g * f (countShift t g) ∂μ := by
  rw [weightedShift, lintegral_map hf (countShift_measurable t)]
  exact lintegral_withDensity_eq_lintegral_mul _ (weight_measurable p t)
    (hf.comp (countShift_measurable t))

theorem weightedShift_add (p : ℝ≥0∞) (t u : ℕ) (μ : Measure CountSchedule) :
    weightedShift p u (weightedShift p t μ) = weightedShift p (t + u) μ := by
  apply Measure.ext_of_lintegral
  intro f hf
  have hfun : Measurable (fun g => p⁻¹ ^ countThrough u g * f (countShift u g)) :=
    (weight_measurable p u).mul (hf.comp (countShift_measurable u))
  rw [lintegral_weightedShift p u (weightedShift p t μ) hf,
    lintegral_weightedShift p t μ hfun, lintegral_weightedShift p (t + u) μ hf]
  apply lintegral_congr
  intro g
  rw [countThrough_add, pow_add, mul_assoc]
  have hs : countShift u (countShift t g) = countShift (t + u) g := by
    funext i
    simp only [countShift, Nat.add_assoc]
  rw [hs]

@[simp] theorem weightedShift_zero (p : ℝ≥0∞) (μ : Measure CountSchedule) :
    weightedShift p 0 μ = μ := by
  have h : countShift 0 = id := by
    funext g i
    simp [countShift]
  simp [weightedShift, countThrough, h]

theorem weightedShift_smul (p r : ℝ≥0∞) (t : ℕ) (μ : Measure CountSchedule) :
    weightedShift p t (r • μ) = r • weightedShift p t μ := by
  rw [weightedShift, weightedShift, withDensity_smul_measure, Measure.map_smul]
  exact (countShift_measurable t).aemeasurable

private theorem weightedShift_univ_le {p : ℝ≥0∞} (hp : p ≤ 1)
    (μ : Measure CountSchedule) {t u : ℕ} (htu : t ≤ u) :
    weightedShift p t μ univ ≤ weightedShift p u μ univ := by
  rw [weightedShift, Measure.map_apply (countShift_measurable t) MeasurableSet.univ,
    weightedShift, Measure.map_apply (countShift_measurable u) MeasurableSet.univ]
  simp only [preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  apply lintegral_mono
  intro g
  exact pow_le_pow_right₀ (ENNReal.one_le_inv.mpr hp) (countThrough_le htu g)

def countShiftTerm (μ : Measure CountSchedule) (t k : ℕ) (A : Set CountSchedule) : ℝ≥0∞ :=
  μ ((countThrough t) ⁻¹' {k} ∩ (countShift t) ⁻¹' A)

theorem weightedShift_apply (p : ℝ≥0∞) (μ : Measure CountSchedule) (t : ℕ)
    {A : Set CountSchedule} (hA : MeasurableSet A) :
    weightedShift p t μ A = ∑' k, p⁻¹ ^ k * countShiftTerm μ t k A := by
  let B := (countShift t) ⁻¹' A
  have hB : MeasurableSet B := (countShift_measurable t) hA
  rw [weightedShift, Measure.map_apply (countShift_measurable t) hA, withDensity_apply _ hB]
  have hmap := lintegral_map (μ := μ.restrict B) (measurable_of_countable (fun k : ℕ => p⁻¹ ^ k))
    (countThrough_measurable t)
  rw [← hmap, lintegral_countable']
  apply tsum_congr
  intro k
  rw [Measure.map_apply (countThrough_measurable t) (measurableSet_singleton k),
    Measure.restrict_apply ((countThrough_measurable t) (measurableSet_singleton k))]
  rfl

/-- The balance equation obtained by splitting on the number of initial
zeros. The second term is bounded by the unweighted count slice. -/
structure CountBalance (p : ℝ≥0∞) (μ : Measure CountSchedule) (f q : PMF ℕ) where
  remainder : ℕ → ℕ → Set CountSchedule → ℝ≥0∞
  remainder_le : ∀ t k A, MeasurableSet A → remainder t k A ≤ countShiftTerm μ t k A
  equation : ∀ t k A, MeasurableSet A →
    q t * μ A = (p * f t) * (∑ j ∈ Finset.range (k + 1), p⁻¹ ^ j * countShiftTerm μ t j A) +
      p⁻¹ ^ k * remainder t (k + 1) A

private theorem weightedShift_finite_at_support {p : ℝ≥0∞} {μ : Measure CountSchedule}
    [IsProbabilityMeasure μ] {f q : PMF ℕ} (hb : CountBalance p μ f q)
    (hp : p ≠ 0) (hpTop : p ≠ ⊤) {L : ℕ} (hL : f L ≠ 0) :
    weightedShift p L μ univ ≠ ⊤ := by
  have hprod0 : p * f L ≠ 0 := mul_ne_zero hp hL
  have hprodT : p * f L ≠ ⊤ := ENNReal.mul_ne_top hpTop (f.apply_ne_top L)
  have hle : (p * f L) * weightedShift p L μ univ ≤ q L := by
    rw [weightedShift_apply p μ L MeasurableSet.univ, ← ENNReal.tsum_mul_left,
      ENNReal.tsum_eq_iSup_nat' (tendsto_add_atTop_nat 1)]
    apply iSup_le
    intro k
    rw [← Finset.mul_sum]
    have h := hb.equation L k univ MeasurableSet.univ
    rw [measure_univ, mul_one] at h
    exact le_of_le_of_eq le_self_add h.symm
  have hdiv := mul_le_mul' (le_refl (p * f L)⁻¹) hle
  rw [ENNReal.inv_mul_cancel_left hprod0 hprodT] at hdiv
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simpa using hprod0) (q.apply_ne_top L)) hdiv

private theorem countBalance_limit {p : ℝ≥0∞} {μ : Measure CountSchedule} {f q : PMF ℕ}
    (hb : CountBalance p μ f q) (hp : p ≤ 1) {t : ℕ}
    (ht : weightedShift p t μ univ ≠ ⊤) {A : Set CountSchedule} (hA : MeasurableSet A) :
    q t * μ A = p * f t * weightedShift p t μ A := by
  let w (j : ℕ) := p⁻¹ ^ j * countShiftTerm μ t j A
  have hw : (∑' j, w j) = weightedShift p t μ A := (weightedShift_apply p μ t hA).symm
  have hwfin : (∑' j, w j) ≠ ⊤ := by
    rw [hw]
    exact ne_top_of_le_ne_top ht (measure_mono (subset_univ _))
  have hrem_le (k : ℕ) : p⁻¹ ^ k * hb.remainder t (k + 1) A ≤ w (k + 1) := by
    exact mul_le_mul' (pow_le_pow_right₀ (ENNReal.one_le_inv.mpr hp) (Nat.le_succ _))
      (hb.remainder_le _ _ _ hA)
  have hzero : Tendsto (fun k => p⁻¹ ^ k * hb.remainder t (k + 1) A) atTop (𝓝 0) := by
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((ENNReal.tendsto_atTop_zero_of_tsum_ne_top hwfin).comp (tendsto_add_atTop_nat 1))
      (fun _ => zero_le) hrem_le
  have hsum :
      Tendsto (fun k => (p * f t) * ∑ j ∈ Finset.range (k + 1), w j) atTop
        (𝓝 (p * f t * weightedShift p t μ A)) := by
    simp_rw [Finset.mul_sum, ← hw, ← ENNReal.tsum_mul_left]
    exact (ENNReal.summable.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  have hh := hsum.add hzero
  rw [add_zero] at hh
  have heq (k : ℕ) :
      (p * f t) * (∑ j ∈ Finset.range (k + 1), w j) +
        p⁻¹ ^ k * hb.remainder t (k + 1) A = q t * μ A :=
    (hb.equation t k A hA).symm
  exact tendsto_nhds_unique tendsto_const_nhds (hh.congr heq)

/-- The balance identity forces an exponential tilt of the slotted service
law when the service is nondegenerate and the output has positive mass at 1. -/
theorem countBalance_tilt {p : ℝ≥0∞} {μ : Measure CountSchedule} [IsProbabilityMeasure μ]
    {f q : PMF ℕ} (hb : CountBalance p μ f q) (hp0 : p ≠ 0) (hp1 : p < 1)
    (hL : ∃ L : ℕ, 0 < L ∧ f L ≠ 0) (hq1 : q 1 ≠ 0) :
    ∃ r : ℝ≥0∞, 1 < r ∧ r ≠ ⊤ ∧
      (∀ t, weightedShift p t μ = r ^ t • μ) ∧ (∀ t, q t = p * r ^ t * f t) := by
  obtain ⟨L, hL, hfL⟩ := hL
  have hpT := ne_of_lt (hp1.trans ENNReal.one_lt_top)
  have hfinL := weightedShift_finite_at_support hb hp0 hpT hfL
  have hfin1 : weightedShift p 1 μ univ ≠ ⊤ :=
    ne_top_of_le_ne_top hfinL (weightedShift_univ_le hp1.le μ hL)
  have hfs : f 1 ≠ 0 := by
    have h := countBalance_limit hb hp1.le hfin1 MeasurableSet.univ
    rw [measure_univ, mul_one] at h
    exact fun hz => hq1 (by simpa only [hz, mul_zero, zero_mul] using h)
  let r := q 1 / (p * f 1)
  have hpf0 : p * f 1 ≠ 0 := mul_ne_zero hp0 hfs
  have hpfT : p * f 1 ≠ ⊤ := ENNReal.mul_ne_top hpT (f.apply_ne_top 1)
  have hrfin : r ≠ ⊤ := ENNReal.div_ne_top (q.apply_ne_top 1) hpf0
  have hshift1 : weightedShift p 1 μ = r • μ := by
    ext A hA
    have h := countBalance_limit hb hp1.le hfin1 hA
    rw [Measure.smul_apply, smul_eq_mul]
    calc
      _ = (p * f 1)⁻¹ * (p * f 1 * weightedShift p 1 μ A) :=
        (ENNReal.inv_mul_cancel_left hpf0 hpfT).symm
      _ = _ := by rw [← h]; simp only [r, div_eq_mul_inv]; ac_rfl
  have hshift (t : ℕ) : weightedShift p t μ = r ^ t • μ := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [← weightedShift_add, ih, weightedShift_smul, hshift1, smul_smul, pow_succ]
  have htilt (t : ℕ) : q t = p * r ^ t * f t := by
    have hf : weightedShift p t μ univ ≠ ⊤ := by
      rw [hshift, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
      exact ENNReal.pow_ne_top hrfin
    have h := countBalance_limit hb hp1.le hf MeasurableSet.univ
    rw [measure_univ, mul_one, hshift, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one] at h
    exact h.trans (by ac_rfl)
  refine ⟨r, ?_, hrfin, hshift, htilt⟩
  by_contra! hr
  have h : (∑' t, q t) ≤ ∑' t, p * f t := ENNReal.tsum_le_tsum (fun t => by
    rw [htilt t]
    have hpw : r ^ t ≤ 1 := pow_le_one₀ zero_le hr
    exact mul_le_mul' (by simpa using mul_le_mul' (le_refl p) hpw) le_rfl)
  rw [PMF.tsum_coe, ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one] at h
  exact (not_le_of_gt hp1) h

end FifoFeedback
