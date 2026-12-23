module

public import FifoFeedback.ContinuousHarmonicFromTail
public import FifoFeedback.ContinuousCountBalance
public import Mathlib.MeasureTheory.Measure.Stieltjes
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section


/-! # The positive Stieltjes increment law of a decreasing service density -/

namespace FifoFeedback

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

/-- The negative Stieltjes derivative of a positive decreasing function,
normalized by its boundary value, is a probability law on positive increments. -/
theorem continuousStieltjes_increment (f : ℝ≥0 → ℝ) (hpos : ∀ t, 0 < f t)
    (hmono : Antitone f) (hcont : ∀ t, ContinuousWithinAt f (Ici t) t)
    (hlim : Filter.Tendsto f atTop (𝓝 0)) :
    ∃ ν : Measure ℝ≥0, IsProbabilityMeasure ν ∧ (∀ᵐ t ∂ν, 0 < t) ∧
      ∀ t : ℝ≥0, (ν (Ioi t)).toReal = f t / f 0 := by
  let g : StieltjesFunction ℝ :=
    ⟨fun t => -f t.toNNReal,
      fun a b h => neg_le_neg (hmono (Real.toNNReal_le_toNNReal h)),
      fun t => ((hcont t.toNNReal).comp continuous_real_toNNReal.continuousWithinAt
        (fun _ h => Real.toNNReal_le_toNNReal h)).neg⟩
  have htoNNReal : Tendsto Real.toNNReal atTop atTop := by
    apply tendsto_atTop.mpr
    intro t
    exact (eventually_ge_atTop (t : ℝ)).mono (fun x hx => by
      simpa only [Real.toNNReal_coe] using Real.toNNReal_le_toNNReal hx)
  have hg : Tendsto g atTop (𝓝 0) := by
    simpa only [g, neg_zero, Function.comp_def] using (hlim.comp htoNNReal).neg
  let M : Measure ℝ≥0 := (g.measure.restrict (Ioi 0)).comap NNReal.toReal
  let c := ENNReal.ofReal (f 0)
  let ν := c⁻¹ • M
  have hc : c ≠ 0 := (ENNReal.ofReal_pos.mpr (hpos 0)).ne'
  have hct : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hcoe : MeasurableEmbedding NNReal.toReal := MeasurableEmbedding.subtype_coe measurableSet_Ici
  have hMT (t : ℝ≥0) : M (Ioi t) = ENNReal.ofReal (f t) := by
    unfold M
    rw [hcoe.comap_apply, NNReal.image_coe_Ioi, Measure.restrict_apply measurableSet_Ioi]
    have he : Ioi (t : ℝ) ∩ Ioi 0 = Ioi (t : ℝ) :=
      inter_eq_left.mpr (Ioi_subset_Ioi t.property)
    rw [he, g.measure_Ioi hg]
    change ENNReal.ofReal (0 - -f ((t : ℝ).toNNReal)) = ENNReal.ofReal (f t)
    rw [Real.toNNReal_coe, zero_sub, neg_neg]
  have hMu : M univ = c := by
    unfold M
    rw [hcoe.comap_apply, image_univ, NNReal.range_coe, Measure.restrict_apply measurableSet_Ici]
    have he : Ici (0 : ℝ) ∩ Ioi 0 = Ioi 0 := inter_eq_right.mpr Ioi_subset_Ici_self
    rw [he, g.measure_Ioi hg]
    change ENNReal.ofReal (0 - -f ((0 : ℝ).toNNReal)) = c
    rw [Real.toNNReal_zero, zero_sub, neg_neg]
  have hν : IsProbabilityMeasure ν := by
    constructor
    rw [show ν = c⁻¹ • M from rfl, Measure.smul_apply, smul_eq_mul, hMu, ENNReal.inv_mul_cancel hc hct]
  have hz : ν (Ioi 0) = 1 := by
    rw [show ν = c⁻¹ • M from rfl, Measure.smul_apply, smul_eq_mul, hMT]
    exact ENNReal.inv_mul_cancel hc hct
  refine ⟨ν, hν, ?_, ?_⟩
  · have ha : Ioi (0 : ℝ≥0) ∈ ae ν := by
      rw [mem_ae_iff, measure_compl measurableSet_Ioi (measure_ne_top _ _), measure_univ, hz, tsub_self]
    exact ha
  · intro t
    rw [show ν = c⁻¹ • M from rfl, Measure.smul_apply, smul_eq_mul, hMT, ENNReal.toReal_mul,
      ENNReal.toReal_inv, ENNReal.toReal_ofReal (hpos t).le, show c.toReal = f 0 from
      ENNReal.toReal_ofReal (hpos 0).le, div_eq_mul_inv, mul_comm]

private theorem continuousStieltjes_increment_integrable (ν : Measure ℝ≥0) [IsProbabilityMeasure ν]
    (f : ℝ≥0 → ℝ) (hpos : ∀ t, 0 < f t) (hm : Measurable f)
    (hfn : (∫⁻ t, ENNReal.ofReal (f t) ∂continuousTimeMeasure) = 1)
    (htail : ∀ t : ℝ≥0, (ν (Ioi t)).toReal = f t / f 0) :
    Integrable (fun t : ℝ≥0 => (t : ℝ)) ν := by
  let K (t j : ℝ≥0) : ℝ≥0∞ := if t < j then 1 else 0
  have hK : Measurable (Function.uncurry K) := by
    classical
    exact measurable_const.ite (measurableSet_lt measurable_fst measurable_snd) measurable_const
  have hleft (t : ℝ≥0) : (∫⁻ j, K t j ∂ν) = ν (Ioi t) := by
    have he : K t = (Ioi t).indicator 1 := by funext j; simp [K, Set.indicator]
    rw [he, lintegral_indicator_one measurableSet_Ioi]
  have hright (j : ℝ≥0) : (∫⁻ t, K t j ∂continuousTimeMeasure) = j := by
    have he : (fun t => K t j) = (Iio j).indicator 1 := by funext t; simp [K, Set.indicator]
    rw [he, lintegral_indicator_one measurableSet_Iio, continuousTimeMeasure_Iio]
  have hswap := lintegral_lintegral_swap (μ := continuousTimeMeasure) (ν := ν) hK.aemeasurable
  simp only [hleft, hright] at hswap
  have he (t : ℝ≥0) : ν (Ioi t) = (ENNReal.ofReal (f 0))⁻¹ * ENNReal.ofReal (f t) := by
    have h := congrArg ENNReal.ofReal (htail t)
    rwa [ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_div_of_pos (hpos 0),
      div_eq_mul_inv, mul_comm] at h
  have hfin : (∫⁻ t, (t : ℝ≥0∞) ∂ν) ≠ ⊤ := by
    rw [← hswap]
    simp_rw [he]
    rw [lintegral_const_mul _ hm.ennreal_ofReal, hfn, mul_one]
    exact ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (hpos 0)).ne'
  have hint := integrable_toReal_of_lintegral_ne_top (measurable_coe_nnreal_ennreal.aemeasurable) hfin
  simpa only [ENNReal.coe_toReal] using hint

private theorem integral_time_before_increment (h : ℝ≥0 → ℝ) (w j : ℝ≥0) :
    (∫ t in Iio j, h (w + t) ∂continuousTimeMeasure) =
      ∫ x in (w : ℝ)..(w : ℝ) + j, h x.toNNReal := by
  let H (t : ℝ) := h (((w : ℝ) + t).toNNReal)
  have he : (fun t : ℝ≥0 => h (w + t)) = fun (t : ℝ≥0) => H t := by
    funext t
    rw [show H (t : ℝ) = h (((w : ℝ) + t).toNNReal) from rfl, ← NNReal.coe_add, Real.toNNReal_coe]
  rw [he, ← integral_indicator measurableSet_Iio]
  have hI : (Iio j : Set ℝ≥0).indicator (fun (t : ℝ≥0) => H t) =
      fun (t : ℝ≥0) => (Iio (j : ℝ)).indicator H (t : ℝ) := by
    funext t
    rfl
  rw [hI]
  change (∫ t : {t : ℝ // t ∈ Ici 0}, (Iio (j : ℝ)).indicator H t.val ∂volume.comap Subtype.val) = _
  rw [integral_subtype_comap measurableSet_Ici, integral_indicator measurableSet_Iio,
    Measure.restrict_restrict measurableSet_Iio, Iio_inter_Ici]
  rw [setIntegral_congr_set Ico_ae_eq_Ioc]
  calc
    _ = ∫ x in (0 : ℝ)..(j : ℝ), H x :=
      (intervalIntegral.integral_of_le (f := H) (μ := volume) (NNReal.coe_nonneg j)).symm
    _ = _ := by
      simpa only [H, add_zero] using
        intervalIntegral.integral_comp_add_left (fun x : ℝ => h x.toNNReal) (w : ℝ)
          (a := 0) (b := (j : ℝ))

/-- An affine-adjusted entropy average under a decreasing density gives
harmonicity for the normalized negative Stieltjes derivative. -/
theorem continuousStieltjes_harmonic (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (f : ℝ≥0 → ℝ) (hpos : ∀ t, 0 < f t) (hmono : Antitone f)
    (hcont : ∀ t, ContinuousWithinAt f (Ici t) t) (hlim : Tendsto f atTop (𝓝 0))
    (hF : F = continuousTimeMeasure.withDensity (fun t => ENNReal.ofReal (f t)))
    (h : ℝ≥0 → ℝ) (hm : Measurable h) {C : ℝ} (hC : ∀ w, |h w| ≤ C)
    (hright : ∀ w, ContinuousWithinAt h (Ici w) w) (A : ℝ)
    (havg : ∀ w : ℝ≥0, (∫ s, h (w + s) ∂F) = A) :
    ∃ ν : Measure ℝ≥0, IsProbabilityMeasure ν ∧ (∀ᵐ t ∂ν, 0 < t) ∧
      (∀ t : ℝ≥0, (ν (Ioi t)).toReal = f t / f 0) ∧
      ∀ w : ℝ≥0, (∫ j, h (w + j) ∂ν) = h w := by
  obtain ⟨ν, hν, hνpos, ht⟩ := continuousStieltjes_increment f hpos hmono hcont hlim
  have hf : Measurable f := hmono.measurable
  have hnf : (∫⁻ t, ENNReal.ofReal (f t) ∂continuousTimeMeasure) = 1 := by
    have hp := congrArg (fun P : Measure ℝ≥0 => P univ) hF
    rw [measure_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hp
    exact hp.symm
  have hi := continuousStieltjes_increment_integrable ν f hpos hf hnf ht
  refine ⟨ν, hν, hνpos, ht, continuousHarmonic_of_constant_layerAverage ν hi h hm hC hright
    (A / f 0) ?_⟩
  intro w
  let G (t j : ℝ≥0) := (Iio j).indicator (fun t => h (w + t)) t
  have hG : Measurable (Function.uncurry G) := by
    have hh : Measurable (fun z : ℝ≥0 × ℝ≥0 => h (w + z.1)) :=
      hm.comp (measurable_const.add measurable_fst)
    exact hh.indicator (measurableSet_lt measurable_fst measurable_snd)
  have hnn (t j : ℝ≥0) : ‖G t j‖ ≤ C := by
    have hC0 : 0 ≤ C := (abs_nonneg (h 0)).trans (hC 0)
    by_cases h : t ∈ Iio j
    · simpa [G, Set.indicator_of_mem h, Real.norm_eq_abs] using hC (w + t)
    · simpa [G, Set.indicator_of_notMem h] using hC0
  have hGint : Integrable (Function.uncurry G) (continuousTimeMeasure.prod ν) := by
    apply (integrable_prod_iff' hG.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ (fun j => ?_), ?_⟩
    · change Integrable ((Iio j).indicator (fun t => h (w + t))) continuousTimeMeasure
      apply IntegrableOn.integrable_indicator _ measurableSet_Iio
      have hfin : IsFiniteMeasure (continuousTimeMeasure.restrict (Iio j)) := by
        constructor
        rw [Measure.restrict_apply_univ, continuousTimeMeasure_Iio]
        exact ENNReal.coe_lt_top
      exact Integrable.of_bound (hm.comp
        (measurable_const.add measurable_id)).aestronglyMeasurable C
        (ae_of_all _ fun t => hC (w + t))
    · have hmeas : AEStronglyMeasurable (fun j => ∫ t, ‖G t j‖ ∂continuousTimeMeasure) ν :=
        hG.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
      apply (hi.const_mul C).mono' hmeas
      apply ae_of_all
      intro j
      have hGg : (fun t => ‖G t j‖) = (Iio j).indicator (fun t => ‖h (w + t)‖) := by
        funext t
        simp [G, norm_indicator_eq_indicator_norm]
      change ‖∫ t, ‖G t j‖ ∂continuousTimeMeasure‖ ≤ C * (j : ℝ)
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _), hGg,
        integral_indicator measurableSet_Iio]
      have hbound := norm_setIntegral_le_of_norm_le_const
        (μ := continuousTimeMeasure) (s := Iio j) (f := fun t => ‖h (w + t)‖) (C := C)
        (by rw [continuousTimeMeasure_Iio]; exact ENNReal.coe_lt_top)
        (fun t _ => by simpa only [Real.norm_eq_abs, abs_abs] using hC (w + t))
      rw [measureReal_def, continuousTimeMeasure_Iio, ENNReal.coe_toReal] at hbound
      exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs, mul_comm] using hbound)
  have hleft (t : ℝ≥0) :
      (∫ j, G t j ∂ν) = (f t / f 0) * h (w + t) := by
    have he : (fun j => G t j) = (Ioi t).indicator (fun _ => h (w + t)) := by
      funext j
      simp [G, Set.indicator]
    rw [he, integral_indicator measurableSet_Ioi, setIntegral_const, measureReal_def, ht, smul_eq_mul]
  have hright' (j : ℝ≥0) :
      (∫ t, G t j ∂continuousTimeMeasure) = ∫ x in (w : ℝ)..(w : ℝ) + j, h x.toNNReal := by
    rw [show (fun t => G t j) = (Iio j).indicator (fun t => h (w + t)) from rfl,
      integral_indicator measurableSet_Iio, integral_time_before_increment]
  have hswap := integral_integral_swap hGint
  simp only [hleft, hright'] at hswap
  rw [← hswap]
  have hdens : (∫ t, h (w + t) ∂F) =
      ∫ t, f t * h (w + t) ∂continuousTimeMeasure := by
    rw [hF, integral_withDensity_eq_integral_toReal_smul hf.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hpos _).le, smul_eq_mul]
  have he : (fun t => (f t / f 0) * h (w + t)) =
      fun t => (f t * h (w + t)) / f 0 := by
    funext t
    ring
  rw [he, integral_div, ← hdens, havg]

end FifoFeedback
