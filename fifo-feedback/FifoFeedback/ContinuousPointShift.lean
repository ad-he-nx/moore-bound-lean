module

public import FifoFeedback.ContinuousScheduleLimits
public import FifoFeedback.ContinuousWeightedShift
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

@[expose] public section


/-! # Counting and weighting arrivals on the continuous time axis -/

namespace FifoFeedback

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

/-- Ordered positive sequences with finite multiplicity on bounded intervals. -/
def ContinuousPoints := {a : ContinuousSchedule // Monotone a ∧ 0 < a 0 ∧ ContinuousLocallyFinite a}

instance : MeasurableSpace ContinuousPoints := inferInstanceAs (MeasurableSpace (Subtype _))

noncomputable def continuousCount (t : ℝ≥0) (a : ContinuousPoints) : ℕ :=
  Nat.find (show ∃ i, t < a.val i from ⟨(a.property.2.2 t).choose, (a.property.2.2 t).choose_spec _ le_rfl⟩)

theorem continuousCount_le_iff (t : ℝ≥0) (a : ContinuousPoints) (i : ℕ) :
    continuousCount t a ≤ i ↔ t < a.val i := by
  constructor
  · intro h
    exact (Nat.find_spec (p := fun i => t < a.val i) _).trans_le (a.property.1 h)
  · intro h
    exact Nat.find_min' _ h

theorem continuousCount_mono (a : ContinuousPoints) : Monotone (fun t => continuousCount t a) :=
  fun u v huv => (continuousCount_le_iff u a (continuousCount v a)).mpr
    (huv.trans_lt ((continuousCount_le_iff v a _).mp le_rfl))

@[simp] theorem continuousCount_zero (a : ContinuousPoints) : continuousCount 0 a = 0 :=
  Nat.eq_zero_of_le_zero ((continuousCount_le_iff 0 a 0).mpr a.property.2.1)

theorem measurable_continuousCount : Measurable (fun z : ℝ≥0 × ContinuousPoints => continuousCount z.1 z.2) := by
  apply measurable_to_countable'
  intro i
  have hcoord (j : ℕ) : Measurable (fun z : ℝ≥0 × ContinuousPoints => z.2.val j) :=
    (measurable_pi_apply j).comp (measurable_subtype_coe.comp measurable_snd)
  have hle (j : ℕ) : MeasurableSet {z : ℝ≥0 × ContinuousPoints | continuousCount z.1 z.2 ≤ j} := by
    simp_rw [continuousCount_le_iff]
    exact measurableSet_lt measurable_fst (hcoord j)
  cases i with
  | zero => simpa only [preimage, mem_singleton_iff, Nat.le_zero] using hle 0
  | succ i =>
    convert (hle (i + 1)).diff (hle i) using 1
    ext z
    simp only [mem_preimage, mem_singleton_iff, Set.mem_sdiff, mem_ofPred_eq]
    omega

noncomputable def continuousPointShift (t : ℝ≥0) (a : ContinuousPoints) : ContinuousPoints := by
  let g (i : ℕ) := a.val (continuousCount t a + i) - t
  refine ⟨g, fun i j hij => tsub_le_tsub_right (a.property.1 (Nat.add_le_add_left hij _)) _, ?_, ?_⟩
  · change 0 < a.val (continuousCount t a + 0) - t
    simpa only [Nat.add_zero] using tsub_pos_of_lt ((continuousCount_le_iff t a _).mp le_rfl)
  · intro u
    obtain ⟨N, hN⟩ := a.property.2.2 (t + u)
    refine ⟨N, fun i hi => ?_⟩
    have hh := hN (continuousCount t a + i) (hi.trans (Nat.le_add_left _ _))
    change u < a.val (continuousCount t a + i) - t
    exact lt_tsub_iff_right.mpr (by rwa [add_comm])

theorem measurable_continuousPointShift : Measurable (Function.uncurry continuousPointShift) := by
  apply Measurable.subtype_mk
  apply measurable_pi_lambda
  intro i
  have h (k : ℕ) : Measurable (fun z : ℝ≥0 × ContinuousPoints => z.2.val (k + i)) :=
    (measurable_pi_apply (k + i)).comp (measurable_subtype_coe.comp measurable_snd)
  apply Measurable.sub _ measurable_fst
  have H : Measurable (fun z : (ℝ≥0 × ContinuousPoints) × ℕ => z.1.2.val (z.2 + i)) :=
    measurable_from_prod_countable_left h
  exact H.comp (measurable_id.prodMk measurable_continuousCount)

theorem continuousCount_add (s t : ℝ≥0) (a : ContinuousPoints) :
    continuousCount (s + t) a = continuousCount s a + continuousCount t (continuousPointShift s a) := by
  have hu : continuousCount s a ≤ continuousCount (s + t) a := continuousCount_mono a le_self_add
  have aux (i : ℕ) : continuousCount t (continuousPointShift s a) ≤ i ↔
      continuousCount (s + t) a ≤ continuousCount s a + i := by
    rw [continuousCount_le_iff, continuousCount_le_iff]
    change t < a.val (continuousCount s a + i) - s ↔ _
    rw [lt_tsub_iff_right, add_comm t s]
  apply le_antisymm
  · exact (aux _).mp le_rfl
  · have h := (aux (continuousCount (s + t) a - continuousCount s a)).mpr (by omega)
    omega

theorem continuousPointShift_add (s t : ℝ≥0) (a : ContinuousPoints) :
    continuousPointShift t (continuousPointShift s a) = continuousPointShift (s + t) a := by
  apply Subtype.ext
  funext i
  change a.val (continuousCount s a + (continuousCount t (continuousPointShift s a) + i)) - s - t =
    a.val (continuousCount (s + t) a + i) - (s + t)
  rw [continuousCount_add, Nat.add_assoc, tsub_tsub]

@[simp] theorem continuousPointShift_zero : continuousPointShift 0 = id := by
  funext a
  apply Subtype.ext
  funext i
  change a.val (continuousCount 0 a + i) - 0 = a.val i
  simp

private theorem measurable_weight (p : ℝ≥0∞) (t : ℝ≥0) :
    Measurable (fun a : ContinuousPoints => p⁻¹ ^ continuousCount t a) :=
  (measurable_of_countable (fun i : ℕ => p⁻¹ ^ i)).comp
    (measurable_continuousCount.comp measurable_prodMk_left)

private theorem measurable_shift (t : ℝ≥0) : Measurable (continuousPointShift t) :=
  measurable_continuousPointShift.comp measurable_prodMk_left

noncomputable def continuousWeightedShift (p : ℝ≥0∞) (t : ℝ≥0) (μ : Measure ContinuousPoints) :
    Measure ContinuousPoints :=
  (μ.withDensity (fun a => p⁻¹ ^ continuousCount t a)).map (continuousPointShift t)

theorem lintegral_continuousWeightedShift (p : ℝ≥0∞) (t : ℝ≥0) (μ : Measure ContinuousPoints)
    {f : ContinuousPoints → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ a, f a ∂(continuousWeightedShift p t μ) =
      ∫⁻ a, p⁻¹ ^ continuousCount t a * f (continuousPointShift t a) ∂μ := by
  rw [continuousWeightedShift, lintegral_map hf (measurable_shift t)]
  exact lintegral_withDensity_eq_lintegral_mul _ (measurable_weight p t) (hf.comp (measurable_shift t))

theorem continuousWeightedShift_add (p : ℝ≥0∞) (s t : ℝ≥0) (μ : Measure ContinuousPoints) :
    continuousWeightedShift p (s + t) μ = continuousWeightedShift p t (continuousWeightedShift p s μ) := by
  apply Measure.ext_of_lintegral
  intro f hf
  have hfun : Measurable (fun a => p⁻¹ ^ continuousCount t a * f (continuousPointShift t a)) :=
    (measurable_weight p t).mul (hf.comp (measurable_shift t))
  rw [lintegral_continuousWeightedShift p (s + t) μ hf,
    lintegral_continuousWeightedShift p t _ hf, lintegral_continuousWeightedShift p s μ hfun]
  apply lintegral_congr
  intro a
  rw [continuousCount_add, pow_add, mul_assoc, continuousPointShift_add]

@[simp] theorem continuousWeightedShift_zero (p : ℝ≥0∞) (μ : Measure ContinuousPoints) :
    continuousWeightedShift p 0 μ = μ := by simp [continuousWeightedShift]

theorem continuousWeightedShift_smul (p c : ℝ≥0∞) (t : ℝ≥0) (μ : Measure ContinuousPoints) :
    continuousWeightedShift p t (c • μ) = c • continuousWeightedShift p t μ := by
  rw [continuousWeightedShift, continuousWeightedShift, withDensity_smul_measure, Measure.map_smul _ (measurable_shift t).aemeasurable]

theorem continuousWeightedShift_mass_mono {p : ℝ≥0∞} (hp : p ≤ 1) (μ : Measure ContinuousPoints) :
    Monotone (fun t => continuousWeightedShift p t μ univ) := by
  intro s t hst
  simp only [continuousWeightedShift, Measure.map_apply (measurable_shift _), MeasurableSet.univ,
    preimage_univ, withDensity_apply, Measure.restrict_univ]
  exact lintegral_mono (fun a => pow_le_pow_right₀ (ENNReal.one_le_inv.mpr hp) (continuousCount_mono a hst))

def continuousShiftSlice (μ : Measure ContinuousPoints) (t : ℝ≥0) (k : ℕ) (A : Set ContinuousPoints) : ℝ≥0∞ :=
  μ ((continuousCount t) ⁻¹' {k} ∩ (continuousPointShift t) ⁻¹' A)

theorem continuousWeightedShift_apply (p : ℝ≥0∞) (μ : Measure ContinuousPoints) (t : ℝ≥0)
    {A : Set ContinuousPoints} (hA : MeasurableSet A) :
    continuousWeightedShift p t μ A = ∑' k, p⁻¹ ^ k * continuousShiftSlice μ t k A := by
  let B := (continuousPointShift t) ⁻¹' A
  have hB : MeasurableSet B := (measurable_shift t) hA
  rw [continuousWeightedShift, Measure.map_apply (measurable_shift t) hA, withDensity_apply _ hB]
  have hc : Measurable (continuousCount t) := measurable_continuousCount.comp measurable_prodMk_left
  have hmap := lintegral_map (μ := μ.restrict B) (measurable_of_countable (fun k : ℕ => p⁻¹ ^ k)) hc
  rw [← hmap, lintegral_countable']
  apply tsum_congr
  intro k
  rw [Measure.map_apply hc (measurableSet_singleton k), Measure.restrict_apply (hc (measurableSet_singleton k))]
  rfl

/-- A positive-measure set of eigen-times for the weighted arrival shift
forces an exponential eigenvalue at every nonnegative time. -/
theorem continuousWeightedShift_exponential (p : ℝ≥0∞) (hp : p ≤ 1)
    (μ : Measure ContinuousPoints) [IsProbabilityMeasure μ]
    (A : Set ℝ≥0) (hA : MeasurableSet ((fun x : ℝ≥0 => (x : ℝ)) '' A))
    (hm : 0 < volume ((fun x : ℝ≥0 => (x : ℝ)) '' A))
    (hgood : ∀ t ∈ A, ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ continuousWeightedShift p t μ = c • μ) :
    ∃ γ : ℝ, 0 ≤ γ ∧ ∀ t : ℝ≥0,
      continuousWeightedShift p t μ = ENNReal.ofReal (Real.exp (γ * t)) • μ := by
  obtain ⟨r, h⟩ := Classical.skolem.mp (weightedShift_eigen_all (continuousWeightedShift p) μ
    (continuousWeightedShift_add p) (continuousWeightedShift_zero p μ) (fun t c ρ => continuousWeightedShift_smul p c t ρ)
    A hA hm hgood)
  have hr (t : ℝ≥0) := (h t).1
  have ht (t : ℝ≥0) := (h t).2.1
  have he (t : ℝ≥0) := (h t).2.2
  have hr' (t : ℝ≥0) : continuousWeightedShift p t μ univ = r t := by
    rw [he t, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  have hmon : Monotone (fun t => (r t).toReal) := fun a b hab => ENNReal.toReal_mono (ht b) (by
    rw [← hr' a, ← hr' b]
    exact continuousWeightedShift_mass_mono hp μ hab)
  have hadd (s t : ℝ≥0) : (r (s + t)).toReal = (r s).toReal * (r t).toReal := by
    rw [← ENNReal.toReal_mul, ← hr' (s + t), continuousWeightedShift_add, he s,
      continuousWeightedShift_smul, Measure.smul_apply, hr' t, smul_eq_mul]
  obtain ⟨γ, hγ, hγr⟩ := monotone_time_multiplicative_exp (fun t => (r t).toReal)
    (fun t => ENNReal.toReal_pos (hr t) (ht t)) hmon hadd
  refine ⟨γ, hγ, fun t => ?_⟩
  rw [← hγr, ENNReal.ofReal_toReal (ht t), he t]

end FifoFeedback
