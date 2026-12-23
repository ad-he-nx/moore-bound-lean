module

public import FifoFeedback.ContinuousEntropy
public import FifoFeedback.ContinuousPointDecomposition

@[expose] public section


/-! # Exponential clocks used in the continuous equality construction -/

namespace FifoFeedback

open MeasureTheory Set ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

theorem continuousExponential_mean (r : ℝ) (hr : 0 < r) :
    continuousMean (continuousExponential r) = ENNReal.ofReal (1 / r) := by
  let E := continuousExponential r
  have hI : (∫ t : ℝ≥0, (t : ℝ) ∂E) = 1 / r := by
    dsimp only [E, continuousExponential]
    rw [integral_withDensity_eq_integral_toReal_smul (continuousExponential_density_measurable r)
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    have he (t : ℝ≥0) : (ENNReal.ofReal (r * Real.exp (-(r * t)))).toReal • (t : ℝ) =
        r * ((t : ℝ) * Real.exp (-(r * t))) := by
      rw [ENNReal.toReal_ofReal (mul_nonneg hr.le (Real.exp_nonneg _)), smul_eq_mul]
      ring
    simp_rw [he]
    rw [integral_const_mul]
    change r * (∫ t : {t : ℝ // t ∈ Ici 0}, t.val * Real.exp (-(r * t.val)) ∂volume.comap Subtype.val) = _
    rw [integral_subtype_comap measurableSet_Ici (fun x : ℝ => x * Real.exp (-(r * x))),
      setIntegral_congr_set (Ioi_ae_eq_Ici (μ := (volume : Measure ℝ))).symm]
    have hi := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := r) (by norm_num) hr
    have hγ : Real.Gamma 2 = 1 := by
      simpa using Real.Gamma_nat_eq_factorial 1
    norm_num [hγ] at hi
    rw [hi]
    field_simp
  have hm : Integrable (fun t : ℝ≥0 => (t : ℝ)) E := by
    by_contra hn
    rw [integral_undef hn] at hI
    exact (one_div_pos.mpr hr).ne' hI.symm
  rw [← hI, ofReal_integral_eq_lintegral_ofReal hm (ae_of_all _ NNReal.coe_nonneg)]
  simp only [continuousMean, ENNReal.ofReal_coe_nnreal, E]

theorem continuousExponential_finiteEntropy (r : ℝ) (hr : 0 < r) :
    ContinuousFiniteEntropy (continuousExponential r) ∧
      continuousEntropy (continuousExponential r) = 1 - Real.log r := by
  let E := continuousExponential r
  letI : IsProbabilityMeasure E := continuousExponential_isProbabilityMeasure r hr
  have hac : E ≪ continuousTimeMeasure := continuousExponential_ac r
  have h := hac.ae_eq (continuousExponential_logDensity r hr)
  have hmean : continuousMean E ≠ ⊤ := (continuousExponential_mean r hr).trans_ne ENNReal.ofReal_ne_top
  have hI := integrable_of_continuousMean_ne_top E hmean
  have hJ := (integrable_const (Real.log r) (μ := E)).sub (hI.const_mul r)
  refine ⟨⟨hac, hJ.congr h.symm⟩, ?_⟩
  rw [continuousEntropy, integral_congr_ae h, integral_sub (integrable_const _) (hI.const_mul _),
    integral_const_mul, integral_const, probReal_univ, one_smul,
    ← continuousMean_toReal E, continuousExponential_mean r hr,
    ENNReal.toReal_ofReal (one_div_nonneg.mpr hr.le)]
  field_simp
  <;> ring

theorem continuousExponential_tail (r : ℝ) (a : ℝ≥0) :
    ((continuousExponential r).restrict (Ici a)).map (fun t => t - a) =
      ENNReal.ofReal (Real.exp (-(r * a))) • continuousExponential r := by
  let p (t : ℝ≥0) := ENNReal.ofReal (r * Real.exp (-(r * t)))
  have hpm : Measurable p := continuousExponential_density_measurable r
  have hsub : Measurable (fun t : ℝ≥0 => t - a) := measurable_id.sub measurable_const
  have hadd : Measurable (fun t : ℝ≥0 => a + t) := measurable_const.add measurable_id
  ext B hB
  rw [Measure.map_apply hsub hB, continuousExponential, restrict_withDensity measurableSet_Ici]
  change ((continuousTimeMeasure.restrict (Ici a)).withDensity p) ((fun t => t - a) ⁻¹' B) =
    (ENNReal.ofReal (Real.exp (-(r * a))) • continuousTimeMeasure.withDensity p) B
  rw [withDensity_apply p (hsub hB), ← lintegral_indicator (hsub hB),
    ← continuousTimeMeasure_map_add, lintegral_map (hpm.indicator (hsub hB)) hadd,
    Measure.smul_apply, withDensity_apply _ hB, smul_eq_mul]
  have he (s : ℝ≥0) : p (a + s) = ENNReal.ofReal (Real.exp (-(r * a))) * p s := by
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    congr 1
    dsimp [p]
    rw [mul_add, neg_add, Real.exp_add]
    ring
  have hh (s : ℝ≥0) : Set.indicator ((fun t => t - a) ⁻¹' B) p (a + s) =
      ENNReal.ofReal (Real.exp (-(r * a))) * B.indicator p s := by
    by_cases hs : s ∈ B
    · have h' : a + s ∈ (fun t : ℝ≥0 => t - a) ⁻¹' B := by simpa only [mem_preimage, add_tsub_cancel_left]
      rw [indicator_of_mem h', indicator_of_mem hs, he]
    · have h' : a + s ∉ (fun t : ℝ≥0 => t - a) ⁻¹' B := by simpa only [mem_preimage, add_tsub_cancel_left]
      rw [indicator_of_notMem h', indicator_of_notMem hs, mul_zero]
  simp_rw [hh]
  rw [lintegral_const_mul _ (hpm.indicator hB), lintegral_indicator hB]

theorem continuousExponential_race_density (r a : ℝ) (hr : 0 < r) (ha : 0 < a) :
    (continuousExponential r).withDensity (fun t : ℝ≥0 => ENNReal.ofReal (Real.exp (-(a * t)))) =
      ENNReal.ofReal (r / (r + a)) • continuousExponential (r + a) := by
  rw [continuousExponential, ← withDensity_mul _ (continuousExponential_density_measurable r) (by fun_prop),
    continuousExponential, ← withDensity_smul _ (continuousExponential_density_measurable (r + a))]
  congr 1
  funext t
  rw [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul (by positivity : 0 ≤ r * Real.exp (-(r * t))),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ r / (r + a))]
  congr 1
  have h : Real.exp (-((r + a) * (t : ℝ))) =
      Real.exp (-(r * t)) * Real.exp (-(a * t)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [h]
  field_simp [show r + a ≠ 0 from (add_pos hr ha).ne']
  <;> ring

theorem continuousExponential_noAtoms (r : ℝ) : NullSingletonClass (continuousExponential r) :=
  ⟨fun t => continuousExponential_ac r (continuousTimeMeasure_singleton t)⟩

/-- When one clock rings before the other, its ring time and the surviving
clock's residual duration have independent exponential laws. -/
theorem continuousExponential_race (r a : ℝ) (hr : 0 < r) (ha : 0 < a) :
    (((continuousExponential r).prod (continuousExponential a)).restrict
      {z : ℝ≥0 × ℝ≥0 | z.1 ≤ z.2}).map (fun z => (z.1, z.2 - z.1)) =
      ENNReal.ofReal (r / (r + a)) •
        ((continuousExponential (r + a)).prod (continuousExponential a)) := by
  let S := continuousExponential r
  let X := continuousExponential a
  let H := continuousExponential (r + a)
  letI : IsProbabilityMeasure S := continuousExponential_isProbabilityMeasure r hr
  letI : IsProbabilityMeasure X := continuousExponential_isProbabilityMeasure a ha
  letI : IsProbabilityMeasure H := continuousExponential_isProbabilityMeasure (r + a) (add_pos hr ha)
  let D : Set (ℝ≥0 × ℝ≥0) := {z | z.1 ≤ z.2}
  let f (z : ℝ≥0 × ℝ≥0) := (z.1, z.2 - z.1)
  have hD : MeasurableSet D := measurableSet_le measurable_fst measurable_snd
  have hf : Measurable f := measurable_fst.prodMk (measurable_snd.sub measurable_fst)
  apply Measure.ext_prod
  intro A B hA hB
  change (((S.prod X).restrict D).map f) (A ×ˢ B) = _
  rw [Measure.map_apply hf (hA.prod hB), Measure.restrict_apply (hf (hA.prod hB)),
    Measure.prod_apply ((hf (hA.prod hB)).inter hD), Measure.smul_apply, Measure.prod_prod, smul_eq_mul]
  have he (s : ℝ≥0) : X ((fun t => (s, t)) ⁻¹' (f ⁻¹' (A ×ˢ B) ∩ D)) =
      A.indicator (fun s => ENNReal.ofReal (Real.exp (-(a * s))) * X B) s := by
    by_cases hs : s ∈ A
    · rw [indicator_of_mem hs]
      have hset : (fun t : ℝ≥0 => (s, t)) ⁻¹' (f ⁻¹' (A ×ˢ B) ∩ D) =
          ((fun t => t - s) ⁻¹' B) ∩ Ici s := by
        ext t
        simp [f, D, hs]
      have hb : Measurable (fun t : ℝ≥0 => t - s) := measurable_id.sub measurable_const
      rw [hset, ← Measure.restrict_apply (hb hB)]
      rw [← Measure.map_apply hb hB, show X = continuousExponential a from rfl,
        continuousExponential_tail, Measure.smul_apply, smul_eq_mul]
    · have hset : (fun t : ℝ≥0 => (s, t)) ⁻¹' (f ⁻¹' (A ×ˢ B) ∩ D) = ∅ := by
        ext t
        simp [f, D, hs]
      rw [hset, measure_empty, indicator_of_notMem hs]
  simp_rw [he]
  rw [lintegral_indicator hA, lintegral_mul_const (X B) (by fun_prop), ← withDensity_apply _ hA,
    show S = continuousExponential r from rfl, continuousExponential_race_density r a hr ha,
    Measure.smul_apply, smul_eq_mul, mul_assoc]

end FifoFeedback
