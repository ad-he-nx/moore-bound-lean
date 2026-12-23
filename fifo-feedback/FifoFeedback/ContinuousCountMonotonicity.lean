module

public import FifoFeedback.ContinuousCountBalance
public import FifoFeedback.ContinuousL1Translation
public import FifoFeedback.ContinuousMonotoneRepresentative
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Group.Integral

@[expose] public section

set_option backward.privateInPublic true


/-! # The one-point bound for continuous service densities -/

namespace FifoFeedback

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Classical

private theorem measurable_count_at (t : ℝ≥0) : Measurable (continuousCount t) :=
  measurable_continuousCount.comp measurable_prodMk_left

private theorem measurable_shift_at (t : ℝ≥0) : Measurable (continuousPointShift t) :=
  measurable_continuousPointShift.comp measurable_prodMk_left

private theorem measurable_first_point : Measurable (fun a : ContinuousPoints => (a.val 0 : ℝ)) :=
  NNReal.continuous_coe.measurable.comp ((measurable_pi_apply 0).comp measurable_subtype_coe)

private noncomputable def positiveWeight (p : ℝ≥0∞) (t : ℝ≥0) (a : ContinuousPoints) : ℝ≥0∞ :=
  if continuousCount t a = 0 then 0 else p⁻¹ ^ continuousCount t a

private theorem measurable_positiveWeight (p : ℝ≥0∞) (t : ℝ≥0) :
    Measurable (positiveWeight p t) :=
  measurable_const.ite ((measurable_count_at t) (measurableSet_singleton 0))
    ((measurable_of_countable (fun n : ℕ => p⁻¹ ^ n)).comp (measurable_count_at t))

/-- The weighted mass of configurations with an arrival by time `t`. -/
noncomputable def continuousPositiveMass (p : ℝ≥0∞) (t : ℝ≥0) (μ : Measure ContinuousPoints) : ℝ≥0∞ :=
  ∫⁻ a, positiveWeight p t a ∂μ

private noncomputable def onePointWeight (p : ℝ≥0∞) (f : ℝ → ℝ≥0∞) (t : ℝ≥0)
    (a : ContinuousPoints) : ℝ≥0∞ :=
  if continuousCount t a = 1 then p⁻¹ * f ((t : ℝ) - a.val 0) else 0

private theorem measurable_onePointWeight (p : ℝ≥0∞) (f : ℝ → ℝ≥0∞) (hf : Measurable f)
    (t : ℝ≥0) : Measurable (onePointWeight p f t) :=
  (measurable_const.mul (hf.comp (measurable_const.sub measurable_first_point))).ite
    ((measurable_count_at t) (measurableSet_singleton 1)) measurable_const

private theorem exists_first_point_le {t : ℝ≥0} {a : ContinuousPoints}
    (h : continuousCount t a ≠ 0) : a.val 0 ≤ t := by
  apply le_of_not_gt
  intro ht
  exact h (Nat.eq_zero_of_le_zero ((continuousCount_le_iff t a 0).mpr ht))

private theorem continuousWeightedShift_mass (p : ℝ≥0∞) (t : ℝ≥0) (μ : Measure ContinuousPoints) :
    continuousWeightedShift p t μ univ =
      continuousPositiveMass p t μ + continuousShiftSlice μ t 0 univ := by
  let A := (continuousCount t) ⁻¹' {0}
  have hA : MeasurableSet A := (measurable_count_at t) (measurableSet_singleton 0)
  have hm := lintegral_continuousWeightedShift p t μ
    (f := fun _ => 1) measurable_const
  simp only [lintegral_const, one_mul, mul_one] at hm
  rw [hm, continuousPositiveMass, continuousShiftSlice, preimage_univ, inter_univ,
    ← lintegral_indicator_one hA, ← lintegral_add_left (measurable_positiveWeight p t)]
  apply lintegral_congr
  intro a
  by_cases h : continuousCount t a = 0 <;> simp [A, positiveWeight, Set.indicator, h]

private theorem continuousPositiveMass_finite (p r : ℝ≥0∞) (t : ℝ≥0) (μ : Measure ContinuousPoints)
    [IsProbabilityMeasure μ] (hr : r ≠ ⊤) (he : continuousWeightedShift p t μ = r • μ) :
    continuousPositiveMass p t μ ≠ ⊤ := by
  have h := continuousWeightedShift_mass p t μ
  rw [he, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one] at h
  exact ne_top_of_le_ne_top hr ((le_self_add (b := continuousShiftSlice μ t 0 univ)).trans_eq h.symm)

private theorem continuousPositiveMass_lower (p r : ℝ≥0∞) (t : ℝ≥0) (μ : Measure ContinuousPoints)
    [IsProbabilityMeasure μ] (he : continuousWeightedShift p t μ = r • μ) :
    r ≤ continuousPositiveMass p t μ + 1 := by
  have h := continuousWeightedShift_mass p t μ
  rw [he, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one] at h
  rw [h]
  apply add_le_add_right
  exact (measure_mono (subset_univ _)).trans_eq measure_univ

private theorem onePointWeight_mass (p : ℝ≥0∞) (f : ℝ → ℝ≥0∞) (hf : Measurable f)
    (t : ℝ≥0) (μ : Measure ContinuousPoints) :
    (∫⁻ a, onePointWeight p f t a ∂μ) =
      p⁻¹ * continuousBalanceRemainder p μ f univ 0 t := by
  let g (a : ContinuousPoints) := if continuousCount t a = 1 then f ((t : ℝ) - a.val 0) else 0
  have hg : Measurable g :=
    (hf.comp (measurable_const.sub measurable_first_point)).ite
      ((measurable_count_at t) (measurableSet_singleton 1)) measurable_const
  have hrem : continuousBalanceRemainder p μ f univ 0 t = ∫⁻ a, g a ∂μ := by
    simp only [continuousBalanceRemainder, pow_zero, one_mul, mem_univ, and_true, Nat.zero_add, g]
  rw [hrem, ← lintegral_const_mul _ hg]
  apply lintegral_congr
  intro a
  by_cases h : continuousCount t a = 1 <;> simp [g, onePointWeight, h]

private theorem onePointWeight_mass_eq (p r : ℝ≥0∞) (hp : 0 < p) (hp1 : p < 1)
    (f : ℝ → ℝ≥0∞) (hf : Measurable f)
    (t : ℝ≥0) (hfin : f t ≠ ⊤) (μ : Measure ContinuousPoints) [IsProbabilityMeasure μ]
    (he : continuousWeightedShift p t μ = r • μ)
    (hb : p * r * f t = (p * f t) * continuousShiftSlice μ t 0 univ +
      continuousBalanceRemainder p μ f univ 0 t) :
    (∫⁻ a, onePointWeight p f t a ∂μ) = f t * continuousPositiveMass p t μ := by
  have hmass := continuousWeightedShift_mass p t μ
  rw [he, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one] at hmass
  rw [show p * r * f t = (p * f t) * r by ac_rfl, hmass, mul_add] at hb
  let d := (p * f t) * continuousShiftSlice μ t 0 univ
  have hd : d ≠ ⊤ := by
    have hle : continuousShiftSlice μ t 0 univ ≤ 1 :=
      (measure_mono (subset_univ _)).trans_eq measure_univ
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (hp1.trans ENNReal.one_lt_top).ne hfin)
      (ne_top_of_le_ne_top ENNReal.one_ne_top hle)
  have hrem : (p * f t) * continuousPositiveMass p t μ = continuousBalanceRemainder p μ f univ 0 t :=
    (ENNReal.add_left_inj hd).mp (hb.trans (add_comm _ _))
  rw [onePointWeight_mass p f hf t μ, ← hrem, ← mul_assoc, ← mul_assoc,
    ENNReal.inv_mul_cancel hp.ne' (hp1.trans ENNReal.one_lt_top).ne, one_mul]

private noncomputable def remainingZeroWeight (p : ℝ≥0∞) (s t : ℝ≥0) (a : ContinuousPoints) : ℝ≥0∞ :=
  if continuousCount t (continuousPointShift s a) = 0 then positiveWeight p s a else 0

private theorem measurable_remainingZeroWeight (p : ℝ≥0∞) (s t : ℝ≥0) :
    Measurable (remainingZeroWeight p s t) :=
  (measurable_positiveWeight p s).ite
    (((measurable_count_at t).comp (measurable_shift_at s)) (measurableSet_singleton 0))
    measurable_const

private theorem continuousPositiveMass_add (p r : ℝ≥0∞) (s t : ℝ≥0) (μ : Measure ContinuousPoints)
    (he : continuousWeightedShift p s μ = r • μ) :
    continuousPositiveMass p (s + t) μ = r * continuousPositiveMass p t μ +
      ∫⁻ a, remainingZeroWeight p s t a ∂μ := by
  have h := lintegral_continuousWeightedShift p s μ (measurable_positiveWeight p t)
  rw [he, lintegral_smul_measure] at h
  change r * continuousPositiveMass p t μ = _ at h
  have hm : Measurable (fun a => p⁻¹ ^ continuousCount s a * positiveWeight p t (continuousPointShift s a)) :=
    ((measurable_of_countable (fun n : ℕ => p⁻¹ ^ n)).comp (measurable_count_at s)).mul
      ((measurable_positiveWeight p t).comp (measurable_shift_at s))
  rw [h, ← lintegral_add_left hm]
  apply lintegral_congr
  intro a
  by_cases ht : continuousCount t (continuousPointShift s a) = 0
  · simp [positiveWeight, remainingZeroWeight, continuousCount_add, ht]
  · simp [positiveWeight, remainingZeroWeight, continuousCount_add, ht, pow_add]

noncomputable def onePointErrorWeight (p : ℝ≥0∞) (f : ℝ → ℝ≥0∞) (s t : ℝ≥0)
    (a : ContinuousPoints) : ℝ≥0∞ :=
  if continuousCount s a = 1 then p⁻¹ * ENNReal.ofReal
    |(f ((s : ℝ) + t - a.val 0)).toReal - (f ((s : ℝ) + t)).toReal| else 0

private theorem measurable_onePointErrorWeight (p : ℝ≥0∞) (f : ℝ → ℝ≥0∞) (hf : Measurable f)
    (s t : ℝ≥0) : Measurable (onePointErrorWeight p f s t) := by
  have hm : Measurable (fun a : ContinuousPoints => (f ((s : ℝ) + t - a.val 0)).toReal) :=
    (hf.comp (measurable_const.sub measurable_first_point)).ennreal_toReal
  have hdiff : Measurable (fun a : ContinuousPoints =>
    |(f ((s : ℝ) + t - a.val 0)).toReal - (f ((s : ℝ) + t)).toReal|) :=
    continuous_abs.measurable.comp (hm.sub_const _)
  exact (measurable_const.mul hdiff.ennreal_ofReal).ite
    ((measurable_count_at s) (measurableSet_singleton 1)) measurable_const

private theorem ennreal_le_add_abs_diff {x y : ℝ≥0∞} (hx : x ≠ ⊤) (hy : y ≠ ⊤) :
    x ≤ y + ENNReal.ofReal |x.toReal - y.toReal| := by
  have h : x.toReal ≤ y.toReal + |x.toReal - y.toReal| := by
    have hh := le_abs_self (x.toReal - y.toReal)
    linarith
  have hh := ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_toReal hx, ENNReal.ofReal_add ENNReal.toReal_nonneg (abs_nonneg _),
    ENNReal.ofReal_toReal hy] at hh
  exact hh

private theorem onePointWeight_add_le (p r : ℝ≥0∞) (f : ℝ → ℝ≥0∞) (hf : Measurable f)
    (hfin : ∀ x, f x ≠ ⊤) (s t : ℝ≥0) (μ : Measure ContinuousPoints)
    (he : continuousWeightedShift p s μ = r • μ) :
    (∫⁻ a, onePointWeight p f (s + t) a ∂μ) ≤
      r * (∫⁻ a, onePointWeight p f t a ∂μ) +
        f ((s : ℝ) + t) * (∫⁻ a, remainingZeroWeight p s t a ∂μ) +
        ∫⁻ a, onePointErrorWeight p f s t a ∂μ := by
  have h := lintegral_continuousWeightedShift p s μ (measurable_onePointWeight p f hf t)
  rw [he, lintegral_smul_measure] at h
  change r * (∫⁻ a, onePointWeight p f t a ∂μ) = _ at h
  have hm : Measurable (fun a => p⁻¹ ^ continuousCount s a * onePointWeight p f t (continuousPointShift s a)) :=
    ((measurable_of_countable (fun n : ℕ => p⁻¹ ^ n)).comp (measurable_count_at s)).mul
      ((measurable_onePointWeight p f hf t).comp (measurable_shift_at s))
  have hg : Measurable (fun a => f ((s : ℝ) + t) * remainingZeroWeight p s t a) :=
    measurable_const.mul (measurable_remainingZeroWeight p s t)
  have hu : Measurable (fun a => p⁻¹ ^ continuousCount s a * onePointWeight p f t (continuousPointShift s a) +
      f ((s : ℝ) + t) * remainingZeroWeight p s t a) := hm.add hg
  rw [h, ← lintegral_const_mul _ (measurable_remainingZeroWeight p s t),
    ← lintegral_add_left hm, ← lintegral_add_left hu]
  apply lintegral_mono
  intro a
  by_cases htotal : continuousCount (s + t) a = 1
  · have hc := continuousCount_add s t a
    by_cases hs : continuousCount s a = 0
    · have ht : continuousCount t (continuousPointShift s a) = 1 := by omega
      have hfirst : s < a.val 0 := (continuousCount_le_iff s a 0).mp hs.le
      have ht' : (s : ℝ) + t - a.val 0 = (t : ℝ) - (continuousPointShift s a).val 0 := by
        have hh : (continuousPointShift s a).val 0 = a.val 0 - s := by
          change a.val (continuousCount s a + 0) - s = _
          rw [hs, Nat.zero_add]
        rw [hh, NNReal.coe_sub hfirst.le]
        ring
      simp [onePointWeight, htotal, ht, hs, remainingZeroWeight, onePointErrorWeight, ht']
    · have hs' : continuousCount s a = 1 := by omega
      have ht : continuousCount t (continuousPointShift s a) = 0 := by omega
      have hdiff := mul_le_mul' (le_refl p⁻¹)
        (ennreal_le_add_abs_diff (hfin ((s : ℝ) + t - a.val 0)) (hfin ((s : ℝ) + t)))
      simpa [onePointWeight, htotal, hs', ht, positiveWeight, remainingZeroWeight, onePointErrorWeight,
        mul_add, mul_comm (f ((s : ℝ) + t))] using hdiff
  · simp only [onePointWeight, if_neg htotal, zero_le]

/-- The one-point comparison underlying the continuous service monotonicity
argument. Its error comes only from a sole point in the initial interval. -/
theorem continuousService_onePoint_comparison (p rₛ rₜ rₛₜ : ℝ≥0∞) (hp : 0 < p) (hp1 : p < 1)
    (hrₛ : rₛ ≠ ⊤)
    (f : ℝ → ℝ≥0∞) (hf : Measurable f) (hfin : ∀ x, f x ≠ ⊤)
    (s t : ℝ≥0) (μ : Measure ContinuousPoints) [IsProbabilityMeasure μ]
    (heₛ : continuousWeightedShift p s μ = rₛ • μ)
    (heₜ : continuousWeightedShift p t μ = rₜ • μ)
    (heₛₜ : continuousWeightedShift p (s + t) μ = rₛₜ • μ)
    (hbₜ : p * rₜ * f t = (p * f t) * continuousShiftSlice μ t 0 univ +
      continuousBalanceRemainder p μ f univ 0 t)
    (hbₛₜ : p * rₛₜ * f (s + t : ℝ≥0) = (p * f (s + t : ℝ≥0)) * continuousShiftSlice μ (s + t) 0 univ +
      continuousBalanceRemainder p μ f univ 0 (s + t)) :
    rₛ * f (s + t : ℝ≥0) * continuousPositiveMass p t μ ≤ rₛ * f t * continuousPositiveMass p t μ +
      ∫⁻ a, onePointErrorWeight p f s t a ∂μ := by
  have h := onePointWeight_add_le p rₛ f hf hfin s t μ heₛ
  rw [← NNReal.coe_add, onePointWeight_mass_eq p rₛₜ hp hp1 f hf (s + t) (hfin _) μ heₛₜ hbₛₜ,
    onePointWeight_mass_eq p rₜ hp hp1 f hf t (hfin _) μ heₜ hbₜ,
    continuousPositiveMass_add p rₛ s t μ heₛ, mul_add,
    mul_left_comm (f (s + t : ℝ≥0)), ← mul_assoc rₛ, ← mul_assoc rₛ, add_right_comm] at h
  have hlim : (∫⁻ a, remainingZeroWeight p s t a ∂μ) ≠ ⊤ := by
    apply ne_top_of_le_ne_top (continuousPositiveMass_finite p rₛ s μ hrₛ heₛ)
    exact lintegral_mono fun a => by
      unfold remainingZeroWeight
      split_ifs <;> simp
  exact (ENNReal.add_le_add_iff_right (ENNReal.mul_ne_top (hfin _) hlim)).mp h

private def continuousOnePoint (s : ℝ≥0) : Set ContinuousPoints :=
  (continuousCount s) ⁻¹' {1}

private theorem measurableSet_continuousOnePoint (s : ℝ≥0) : MeasurableSet (continuousOnePoint s) :=
  (measurable_count_at s) (measurableSet_singleton 1)

private theorem continuousOnePoint_mass_bound (p r : ℝ≥0∞) (hp : 0 < p) (hp1 : p < 1)
    (s : ℝ≥0) (μ : Measure ContinuousPoints) [IsProbabilityMeasure μ]
    (he : continuousWeightedShift p s μ = r • μ) (hr : r ≠ ⊤) :
    ((p⁻¹).toReal - 1) * μ.real (continuousOnePoint s) ≤ r.toReal - 1 := by
  have hpI : p⁻¹ ≠ ⊤ := by simp [hp.ne']
  have hI : (1 : ℝ≥0∞) ≤ p⁻¹ := ENNReal.one_le_inv.mpr hp1.le
  have hIT : p⁻¹ - 1 ≠ ⊤ := ne_top_of_le_ne_top hpI tsub_le_self
  have h := lintegral_continuousWeightedShift p s μ (f := fun _ => 1) measurable_const
  rw [he, lintegral_const, Measure.smul_apply, smul_eq_mul, measure_univ, one_mul, mul_one] at h
  simp only [mul_one] at h
  let C := continuousOnePoint s
  have hc : MeasurableSet C := measurableSet_continuousOnePoint s
  have hcm : Measurable (C.indicator (1 : ContinuousPoints → ℝ≥0∞)) :=
    measurable_const.indicator hc
  have hbound : (1 : ℝ≥0∞) + (p⁻¹ - 1) * μ C ≤ r := by
    rw [h, ← lintegral_indicator_one hc, ← lintegral_const_mul _ hcm]
    nth_rw 1 [← show (∫⁻ _ : ContinuousPoints, (1 : ℝ≥0∞) ∂μ) = 1 by simp]
    rw [← lintegral_add_left measurable_const]
    apply lintegral_mono
    intro a
    change 1 + (p⁻¹ - 1) * C.indicator 1 a ≤ p⁻¹ ^ continuousCount s a
    by_cases ha : a ∈ C
    · have hc₁ : continuousCount s a = 1 := ha
      rw [Set.indicator_of_mem ha, Pi.one_apply, mul_one, hc₁, pow_one,
        add_comm, tsub_add_cancel_of_le hI]
    · rw [Set.indicator_of_notMem ha, mul_zero, add_zero]
      exact one_le_pow₀ hI
  have hReal := ENNReal.toReal_mono hr hbound
  rw [ENNReal.toReal_add ENNReal.one_ne_top (ENNReal.mul_ne_top hIT (measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_sub_of_le hI hpI, ENNReal.toReal_one] at hReal
  rw [measureReal_def]
  linarith

private noncomputable def displacementError (f : ℝ → ℝ) (s : ℝ≥0) (t : ℝ)
    (a : ContinuousPoints) : ℝ :=
  |f ((s : ℝ) + t - a.val 0) - f ((s : ℝ) + t)|

private theorem measurable_displacementError (f : ℝ → ℝ) (hf : Measurable f) (s : ℝ≥0) :
    Measurable (Function.uncurry (displacementError f s)) := by
  have hs : Measurable (fun z : ℝ × ContinuousPoints => (s : ℝ) + z.1) :=
    measurable_const.add measurable_fst
  exact continuous_abs.measurable.comp
    ((hf.comp (hs.sub (measurable_first_point.comp measurable_snd))).sub (hf.comp hs))

private theorem integral_displacementError (f : ℝ → ℝ) (s : ℝ≥0) (a : ContinuousPoints) :
    (∫ t, displacementError f s t a) = continuousL1Translation f (a.val 0) :=
  integral_add_left_eq_self (fun t => |f (t - a.val 0) - f t|) (s : ℝ)

private theorem integrable_displacementError (f : ℝ → ℝ) (hf : Measurable f) (hi : Integrable f)
    (s : ℝ≥0) (μ : Measure ContinuousPoints) [IsProbabilityMeasure μ] :
    Integrable (Function.uncurry (displacementError f s))
      ((volume : Measure ℝ).prod (μ.restrict (continuousOnePoint s))) := by
  let V := μ.restrict (continuousOnePoint s)
  have hm := measurable_displacementError f hf s
  have hnn (t : ℝ) (a : ContinuousPoints) : 0 ≤ displacementError f s t a := abs_nonneg _
  apply (integrable_prod_iff' (ν := V) hm.aestronglyMeasurable).mpr
  refine ⟨ae_of_all _ (fun a => ?_), ?_⟩
  · have h (x : ℝ) : Integrable (fun t => f (t + x)) :=
      (measurePreserving_add_right (volume : Measure ℝ) x).integrable_comp_of_integrable hi
    have he : (fun t : ℝ => displacementError f s t a) =
        fun t => |f (t + ((s : ℝ) - a.val 0)) - f (t + s)| := by
      funext t
      simp only [displacementError, add_comm (s : ℝ) t, add_sub_assoc]
    change Integrable (fun t : ℝ => displacementError f s t a)
    rw [he]
    exact ((h ((s : ℝ) - a.val 0)).sub (h s)).abs
  · have hmeas : AEStronglyMeasurable (fun a => ∫ t, ‖displacementError f s t a‖) V :=
      hm.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
    apply (integrable_const (continuousL1Modulus f s)).mono' hmeas
    filter_upwards [ae_restrict_mem (μ := μ) (measurableSet_continuousOnePoint s)] with a ha
    have ha₁ : continuousCount s a = 1 := ha
    have hle := exists_first_point_le (show continuousCount s a ≠ 0 from ha₁ ▸ Nat.one_ne_zero)
    simp_rw [Real.norm_eq_abs, abs_of_nonneg (hnn _ a)]
    rw [abs_of_nonneg (integral_nonneg (fun t => hnn t a)), integral_displacementError]
    exact continuousL1Translation_le_modulus f hi (NNReal.coe_nonneg _) hle

private noncomputable def continuousRealOnePointError (f : ℝ → ℝ) (s : ℝ≥0)
    (μ : Measure ContinuousPoints) (t : ℝ) : ℝ :=
  ∫ a in continuousOnePoint s, displacementError f s t a ∂μ

private theorem continuousRealOnePointError_integrable (f : ℝ → ℝ) (hf : Measurable f)
    (hi : Integrable f) (s : ℝ≥0) (μ : Measure ContinuousPoints) [IsProbabilityMeasure μ] :
    Integrable (continuousRealOnePointError f s μ) :=
  (integrable_displacementError f hf hi s μ).integral_prod_left

private theorem continuousRealOnePointError_integral_le (f : ℝ → ℝ) (hf : Measurable f)
    (hi : Integrable f) (s : ℝ≥0) (μ : Measure ContinuousPoints) [IsProbabilityMeasure μ] :
    (∫ t, continuousRealOnePointError f s μ t) ≤ μ.real (continuousOnePoint s) * continuousL1Modulus f s := by
  let V := μ.restrict (continuousOnePoint s)
  have hh := integrable_displacementError f hf hi s μ
  unfold continuousRealOnePointError
  rw [integral_integral_swap hh]
  have hii : Integrable (fun a => ∫ t, displacementError f s t a) V := hh.swap.integral_prod_left
  calc
    _ ≤ ∫ _ : ContinuousPoints, continuousL1Modulus f s ∂V := by
      apply integral_mono_ae hii (integrable_const _)
      filter_upwards [ae_restrict_mem (μ := μ) (measurableSet_continuousOnePoint s)] with a ha
      have ha₁ : continuousCount s a = 1 := ha
      have hle := exists_first_point_le (show continuousCount s a ≠ 0 from ha₁ ▸ Nat.one_ne_zero)
      change (∫ t, displacementError f s t a) ≤ _
      rw [integral_displacementError]
      exact continuousL1Translation_le_modulus f hi (NNReal.coe_nonneg _) hle
    _ = _ := by rw [integral_const, measureReal_def, Measure.restrict_apply_univ, smul_eq_mul]; rfl

private theorem onePointError_lintegral_eq (p : ℝ≥0∞) (f : ℝ → ℝ≥0∞) (hf : Measurable f)
    (s t : ℝ≥0) (μ : Measure ContinuousPoints)
    (hi : Integrable (displacementError (fun x => (f x).toReal) s t)
      (μ.restrict (continuousOnePoint s))) :
    (∫⁻ a, onePointErrorWeight p f s t a ∂μ) =
      p⁻¹ * ENNReal.ofReal (continuousRealOnePointError (fun x => (f x).toReal) s μ t) := by
  let E (a : ContinuousPoints) := ENNReal.ofReal (displacementError (fun x => (f x).toReal) s t a)
  have hm : Measurable E := ((measurable_displacementError _ hf.ennreal_toReal s).comp
    (measurable_prodMk_left (x := (t : ℝ)))).ennreal_ofReal
  have hweight : onePointErrorWeight p f s t = (continuousOnePoint s).indicator (fun a => p⁻¹ * E a) := by
    funext a
    simp [continuousOnePoint, onePointErrorWeight, Set.indicator, E, displacementError]
  rw [hweight, lintegral_indicator (measurableSet_continuousOnePoint s), lintegral_const_mul _ hm]
  rw [continuousRealOnePointError, ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => abs_nonneg _)]

private theorem ae_positive_axis_of_time {P : ℝ≥0 → Prop}
    (h : ∀ᵐ t ∂continuousTimeMeasure, P t) : ∀ᵐ t : ℝ, 0 ≤ t → P t.toNNReal := by
  apply (ae_restrict_iff' (measurableSet_Ici (a := (0 : ℝ)))).mp
  apply (ae_restrict_iff_subtype measurableSet_Ici).mpr
  change ∀ᵐ t : ℝ≥0 ∂continuousTimeMeasure, P ((t : ℝ).toNNReal)
  simpa only [Real.toNNReal_coe] using h

private theorem exponential_increment_limit (γ : ℝ) :
    Tendsto (fun s : ℝ => (Real.exp (γ * s) - 1) / s) (𝓝[>] (0 : ℝ)) (𝓝 γ) := by
  have hcompose := (Real.hasDerivAt_exp (γ * (0 : ℝ))).comp (0 : ℝ)
    ((hasDerivAt_id (0 : ℝ)).const_mul γ)
  have h : HasDerivAt (fun s : ℝ => Real.exp (γ * s)) γ 0 := by
    simpa only [mul_zero, Real.exp_zero, mul_one, one_mul, id_eq, Function.comp_def] using hcompose
  simpa only [zero_add, mul_zero, Real.exp_zero] using right_differenceQuotient h

/-- The exact one-point balance and the exponential shift law force a
right-continuous nonincreasing service density on positive times. -/
theorem continuousService_monotone_from_balance (p : ℝ≥0∞) (hp : 0 < p) (hp1 : p < 1)
    (μ : Measure ContinuousPoints) [IsProbabilityMeasure μ]
    (f : ℝ → ℝ≥0∞) (hf : Measurable f) (hfin : ∀ x, f x ≠ ⊤)
    (hi : Integrable (fun x => (f x).toReal)) (γ : ℝ) (hγ : 0 < γ)
    (he : ∀ t : ℝ≥0, continuousWeightedShift p t μ = ENNReal.ofReal (Real.exp (γ * t)) • μ)
    (hb : ∀ᵐ t : ℝ≥0 ∂continuousTimeMeasure,
      p * ENNReal.ofReal (Real.exp (γ * t)) * f t =
        (p * f t) * continuousShiftSlice μ t 0 univ + continuousBalanceRemainder p μ f univ 0 t) :
    ∃ u : ℝ → ℝ, AntitoneOn u (Ioi 0) ∧
      (∀ x : ℝ, 0 < x → ContinuousWithinAt u (Ici x) x) ∧
      u =ᵐ[volume.restrict (Ioi 0)] fun x => (f x).toReal := by
  let g (x : ℝ) := (f x).toReal
  let r (t : ℝ≥0) := ENNReal.ofReal (Real.exp (γ * t))
  let C := (p⁻¹).toReal - 1
  let K (a : ℝ) := Real.exp (γ * a) - 1
  let err (a _ s : ℝ) := ((p⁻¹).toReal / K a / C) *
    ((Real.exp (γ * s) - 1) / s) * continuousL1Modulus g s
  have hC : 0 < C := by
    have hpI : p⁻¹ ≠ ⊤ := by simp [hp.ne']
    have hpI' : (1 : ℝ≥0∞) < p⁻¹ := ENNReal.one_lt_inv.mpr hp1
    exact sub_pos.mpr (by simpa only [ENNReal.toReal_one] using
      (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hpI).mpr hpI')
  have hK (a : ℝ) (ha : 0 < a) : 0 < K a := sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hγ ha))
  refine continuousDensity_monotone_of_integrated_forward_bound g hi err ?_ ?_
  · intro a b ha hab
    simpa only [err, mul_zero] using
      ((tendsto_const_nhds (x := (p⁻¹).toReal / K a / C)).mul (exponential_increment_limit γ)).mul
        (continuousL1Modulus_zero_limit g hi)
  · intro a b ha hab
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs0 : 0 < s := hs
    let s₀ : ℝ≥0 := ⟨s, hs0.le⟩
    let E := continuousRealOnePointError g s₀ μ
    let D := continuousL1Modulus g s
    have hD : 0 ≤ D := by
      have h := continuousL1Translation_le_modulus g hi (show (0 : ℝ) ≤ 0 from le_rfl) hs0.le
      rwa [continuousL1Translation_zero] at h
    have hEi : Integrable E := continuousRealOnePointError_integrable g hf.ennreal_toReal hi s₀ μ
    have hE0 (t : ℝ) : 0 ≤ E t := integral_nonneg fun _ => abs_nonneg _
    have hbr := ae_positive_axis_of_time hb
    have hbshift := (measurePreserving_add_left (volume : Measure ℝ) s).quasiMeasurePreserving.tendsto_ae.eventually hbr
    have hsections := (integrable_displacementError g hf.ennreal_toReal hi s₀ μ).prod_right_ae
    have hrT (t : ℝ≥0) : r t ≠ ⊤ := ENNReal.ofReal_ne_top
    have hrR (t : ℝ≥0) : (r t).toReal = Real.exp (γ * t) := ENNReal.toReal_ofReal (Real.exp_nonneg _)
    have hoff : ∀ᵐ t ∂(volume.restrict (Ioc a b)), g (t + s) - g t ≤ (p⁻¹).toReal / K a * E t := by
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := a) (b := b)),
        ae_mono Measure.restrict_le_self hbr, ae_mono Measure.restrict_le_self hbshift,
        ae_mono Measure.restrict_le_self hsections] with t ht htbal htshift hti
      have ht0 : 0 ≤ t := (ha.trans ht.1).le
      let t₀ := t.toNNReal
      have htc : (t₀ : ℝ) = t := Real.coe_toNNReal t ht0
      have hsc : ((s₀ + t₀ : ℝ≥0) : ℝ) = s + t := by
        rw [NNReal.coe_add, htc]
        rfl
      have hsum : Real.toNNReal (s + t) = s₀ + t₀ := by
        apply NNReal.coe_injective
        rw [Real.coe_toNNReal _ (add_nonneg hs0.le ht0), hsc]
      have htshift' := htshift (show 0 ≤ s + t from add_nonneg hs0.le ht0)
      rw [hsum] at htshift'
      have hb₁ := continuousService_onePoint_comparison p (r s₀) (r t₀) (r (s₀ + t₀))
        hp hp1 (hrT _) f hf hfin s₀ t₀ μ (he _) (he _) (he _) (htbal ht0) htshift'
      let M := continuousPositiveMass p t₀ μ
      have hMT : M ≠ ⊤ := continuousPositiveMass_finite p (r t₀) t₀ μ (hrT _) (he _)
      have herror := onePointError_lintegral_eq p f hf s₀ t₀ μ (by rwa [htc])
      rw [herror, hsc, htc] at hb₁
      have hpIT : p⁻¹ ≠ ⊤ := by simp [hp.ne']
      have hfR := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (ENNReal.mul_ne_top (hrT _) (hfin _)) hMT,
          ENNReal.mul_ne_top hpIT ENNReal.ofReal_ne_top⟩) hb₁
      rw [ENNReal.toReal_add (ENNReal.mul_ne_top (ENNReal.mul_ne_top (hrT _) (hfin _)) hMT)
          (ENNReal.mul_ne_top hpIT ENNReal.ofReal_ne_top)] at hfR
      have hE0' : 0 ≤ continuousRealOnePointError (fun x => (f x).toReal) s₀ μ t := hE0 t
      simp only [ENNReal.toReal_mul, hrR, ENNReal.toReal_ofReal hE0'] at hfR
      have hM := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hMT, ENNReal.one_ne_top⟩)
        (continuousPositiveMass_lower p (r t₀) t₀ μ (he _))
      rw [ENNReal.toReal_add hMT ENNReal.one_ne_top, ENNReal.toReal_one, hrR, htc] at hM
      have hKle : K a ≤ M.toReal := by
        have hexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.1.le hγ.le)
        have hM' : Real.exp (γ * t) ≤ M.toReal + 1 := hM
        change Real.exp (γ * a) - 1 ≤ M.toReal
        linarith
      have hRone : 1 ≤ Real.exp (γ * (s₀ : ℝ)) := Real.one_le_exp_iff.mpr (mul_nonneg hγ.le hs0.le)
      have hprod : K a ≤ Real.exp (γ * (s₀ : ℝ)) * M.toReal :=
        hKle.trans (le_mul_of_one_le_left ENNReal.toReal_nonneg hRone)
      have hh : K a * (g (s + t) - g t) ≤ (p⁻¹).toReal * E t := by
        by_cases hd : 0 ≤ g (s + t) - g t
        · have hh := mul_le_mul_of_nonneg_right hprod hd
          change Real.exp (γ * (s₀ : ℝ)) * g (s + t) * M.toReal ≤
            Real.exp (γ * (s₀ : ℝ)) * g t * M.toReal + (p⁻¹).toReal * E t at hfR
          nlinarith
        · exact (mul_nonpos_of_nonneg_of_nonpos (hK a ha).le (le_of_not_ge hd)).trans
            (mul_nonneg ENNReal.toReal_nonneg (hE0 t))
      rw [add_comm t s, div_mul_eq_mul_div]
      exact (le_div_iff₀ (hK a ha)).mpr (by simpa only [mul_comm (K a)] using hh)
    have hgshift : Integrable (fun t => g (t + s)) :=
      (measurePreserving_add_right (volume : Measure ℝ) s).integrable_comp_of_integrable hi
    have hIntegral : (∫ t in a..b, g (t + s) - g t) ≤ (p⁻¹).toReal / K a * (∫ t, E t) := by
      rw [intervalIntegral.integral_of_le hab]
      have hgdiff : Integrable (fun t => g (t + s) - g t) := hgshift.sub hi
      have hc0 : 0 ≤ (p⁻¹).toReal / K a := div_nonneg ENNReal.toReal_nonneg (hK a ha).le
      calc
        _ ≤ ∫ t in Ioc a b, ((p⁻¹).toReal / K a) * E t :=
          integral_mono_ae hgdiff.integrableOn (hEi.const_mul _).integrableOn hoff
        _ = _ * ∫ t in Ioc a b, E t := integral_const_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left (setIntegral_le_integral hEi (ae_of_all _ hE0)) hc0
    have hmass := continuousOnePoint_mass_bound p (r s₀) hp hp1 s₀ μ (he _) (hrT _)
    rw [hrR] at hmass
    have hmass' : μ.real (continuousOnePoint s₀) ≤ (Real.exp (γ * s) - 1) / C := by
      apply (le_div_iff₀ hC).mpr
      rw [mul_comm]
      exact hmass
    have hEbound := continuousRealOnePointError_integral_le g hf.ennreal_toReal hi s₀ μ
    have hEbound' : (∫ t, E t) ≤ ((Real.exp (γ * s) - 1) / C) * D :=
      hEbound.trans (mul_le_mul_of_nonneg_right hmass' hD)
    have hfinal := (div_le_div_of_nonneg_right
      (hIntegral.trans (mul_le_mul_of_nonneg_left hEbound'
        (div_nonneg ENNReal.toReal_nonneg (hK a ha).le))) hs0.le)
    refine hfinal.trans_eq ?_
    dsimp only [err]
    ring

/-- For a continuous invariant schedule with a geometric zero prefix,
the service law has a right-continuous nonincreasing density on positive times. -/
theorem continuousInvariant_monotoneDensity (F Q : Measure ℝ≥0)
    [IsProbabilityMeasure F] [IsProbabilityMeasure Q] (P : Measure ContinuousSchedule)
    [IsProbabilityMeasure P]
    (hinv : (P.prod F).map continuousFirstAndResidual = Q.prod P)
    (μ : Measure ContinuousPoints) [IsProbabilityMeasure μ] (p : ℝ≥0∞) (hp : 0 < p) (hp1 : p < 1)
    (hP : P = Measure.sum (fun n => ((1 - p) * p ^ n) • μ.map (continuousPrependPoints n)))
    (f : ℝ → ℝ≥0∞) (hf : Measurable f) (hfz : ∀ t < 0, f t = 0) (hfin : ∀ x, f x ≠ ⊤)
    (hF : F = continuousTimeMeasure.withDensity (fun t : ℝ≥0 => f t))
    (hsmall : ∀ L : ℝ≥0, 0 < L → F (Iic L) ≠ 0)
    (q : ℝ≥0 → ℝ≥0∞) (hq : Measurable q) (hQ : Q = continuousTimeMeasure.withDensity q) :
    ∃ (γ : ℝ) (u : ℝ → ℝ), 0 < γ ∧
      (∀ t : ℝ≥0, continuousWeightedShift p t μ = ENNReal.ofReal (Real.exp (γ * t)) • μ) ∧
      (∀ᵐ t ∂continuousTimeMeasure, q t = p * ENNReal.ofReal (Real.exp (γ * t)) * ENNReal.ofReal (u t)) ∧
      AntitoneOn u (Ioi 0) ∧ (∀ x : ℝ, 0 < x → ContinuousWithinAt u (Ici x) x) ∧
      F = continuousTimeMeasure.withDensity (fun t : ℝ≥0 => ENNReal.ofReal (u t)) := by
  obtain ⟨γ, hγ, he, ht⟩ := continuousInvariant_exponential_tilt F Q P hinv μ p hp hp1 hP
    f hf hfz hF hsmall q hq hQ
  have hb : ∀ᵐ t : ℝ≥0 ∂continuousTimeMeasure,
      p * ENNReal.ofReal (Real.exp (γ * t)) * f t = (p * f t) *
      continuousShiftSlice μ t 0 univ + continuousBalanceRemainder p μ f univ 0 t := by
    filter_upwards [ht, continuousCountBalance_ae F Q P hinv μ p hp hp1 hP f hf hfz hF q hq hQ
      MeasurableSet.univ] with t ht hh
    simpa only [ht, measure_univ, mul_one, one_mul, pow_zero, Finset.sum_range_one, Nat.zero_add] using hh 0
  have hnf : (∫⁻ x, f x) = 1 := by
    rw [← lintegral_nonneg_time f hfz]
    have hp := congrArg (fun μ : Measure ℝ≥0 => μ univ) hF
    rw [measure_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hp
    exact hp.symm
  have hi := integrable_toReal_of_lintegral_ne_top hf.aemeasurable (hnf.trans_ne ENNReal.one_ne_top)
  obtain ⟨u, hu, huc, hue⟩ := continuousService_monotone_from_balance p hp hp1 μ f hf hfin hi γ hγ he hb
  have hue' : ∀ᵐ t : ℝ ∂((volume : Measure ℝ).restrict (Ici 0)), u t = (f t).toReal := by
    have hh : (volume : Measure ℝ).restrict (Ioi 0) = volume.restrict (Ici 0) :=
      Measure.restrict_congr_set Ioi_ae_eq_Ici
    rwa [hh] at hue
  have he' : (fun t : ℝ≥0 => ENNReal.ofReal (u t)) =ᵐ[continuousTimeMeasure] (fun t => f t) := by
    have hh : ∀ᵐ t : ℝ≥0 ∂continuousTimeMeasure, u t = (f t).toReal :=
      (ae_restrict_iff_subtype (measurableSet_Ici (a := (0 : ℝ)))).mp hue'
    filter_upwards [hh] with t h
    exact (congrArg ENNReal.ofReal h).trans (ENNReal.ofReal_toReal (hfin _))
  refine ⟨γ, u, hγ, he, ?_, hu, huc, hF.trans (withDensity_congr_ae he'.symm)⟩
  filter_upwards [ht, he'] with t ht he'
  rwa [he']

end FifoFeedback
