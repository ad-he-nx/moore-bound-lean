module

public import FifoFeedback.ContinuousCountBalance
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section


/-! # A finite density at the lower endpoint from affine entropy contact -/

namespace FifoFeedback

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

theorem continuousTimeMeasure_map_add (w : ℝ≥0) :
    continuousTimeMeasure.map (fun t => w + t) = continuousTimeMeasure.restrict (Ici w) := by
  have hc : MeasurableEmbedding NNReal.toReal := MeasurableEmbedding.subtype_coe measurableSet_Ici
  have hw : Measurable (fun t : ℝ≥0 => w + t) := measurable_const.add measurable_id
  ext B hB
  rw [Measure.map_apply hw hB, Measure.restrict_apply hB, continuousTimeMeasure,
    hc.comap_apply, hc.comap_apply]
  let A := NNReal.toReal '' (B ∩ Ici w)
  have hA : MeasurableSet A := hc.measurableSet_image.mpr (hB.inter measurableSet_Ici)
  have he : NNReal.toReal '' ((fun t : ℝ≥0 => w + t) ⁻¹' B) =
      (fun t : ℝ => (w : ℝ) + t) ⁻¹' A := by
    ext t
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨w + s, ⟨hs, (show w ≤ w + s from le_self_add)⟩, NNReal.coe_add _ _⟩
    · rintro ⟨v, hv, hveq⟩
      have hwv : (w : ℝ) ≤ v := hv.2
      have ht : 0 ≤ t := by linarith
      let s : ℝ≥0 := ⟨t, ht⟩
      have hvs : v = w + s := by
        apply NNReal.coe_injective
        rw [NNReal.coe_add, hveq]
        rfl
      refine ⟨s, ?_, rfl⟩
      change w + s ∈ B
      rw [← hvs]
      exact hv.1
  rw [he]
  exact (measurePreserving_add_left (volume : Measure ℝ) (w : ℝ)).measure_preimage hA.nullMeasurableSet

private theorem continuousTime_integrable_add {f : ℝ≥0 → ℝ}
    (hf : Integrable f continuousTimeMeasure) (w : ℝ≥0) : Integrable (fun t => f (w + t)) continuousTimeMeasure :=
  (show MeasurePreserving (fun t => w + t) continuousTimeMeasure (continuousTimeMeasure.restrict (Ici w)) from
    ⟨measurable_const.add measurable_id, continuousTimeMeasure_map_add w⟩).integrable_comp_of_integrable
      hf.integrableOn

private theorem continuousTime_integral_add {f : ℝ≥0 → ℝ} (hf : Measurable f) (w : ℝ≥0) :
    (∫ t, f (w + t) ∂continuousTimeMeasure) = ∫ t in Ici w, f t ∂continuousTimeMeasure := by
  have hw : Measurable (fun t : ℝ≥0 => w + t) := measurable_const.add measurable_id
  rw [← continuousTimeMeasure_map_add w, integral_map hw.aemeasurable hf.aestronglyMeasurable]

theorem measurable_continuousDensity_on_pos {f : ℝ≥0 → ℝ} (hf : AntitoneOn f (Ioi 0)) :
    Measurable f := by
  apply measurable_of_restrict_of_restrict_compl (s := Ioi (0 : ℝ≥0)) measurableSet_Ioi
  · exact (show Antitone (fun t : Ioi (0 : ℝ≥0) => f t) from fun a b h => hf a.property b.property h).measurable
  · have he : (Ioi (0 : ℝ≥0))ᶜ = {0} := by ext t; simp
    rw [he]
    exact measurable_of_countable _

/-- The slope of an affine log-density average bounds a decreasing
positive service density at each positive time. -/
theorem continuousDensity_le_affine_slope (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (f : ℝ≥0 → ℝ) (hf : AntitoneOn f (Ioi 0)) (hpos : ∀ t : ℝ≥0, 0 < t → 0 < f t)
    (hF : F = continuousTimeMeasure.withDensity (fun t => ENNReal.ofReal (f t)))
    (hI : ∀ w : ℝ≥0, Integrable (fun s => -Real.log (f (w + s))) F)
    (H κ : ℝ) (hcontact : ∀ w : ℝ≥0, (∫ s, -Real.log (f (w + s)) ∂F) = H + κ * w) :
    ∀ t : ℝ≥0, 0 < t → f t ≤ κ := by
  have hfm := measurable_continuousDensity_on_pos hf
  have hD : Measurable (fun t => ENNReal.ofReal (f t)) := hfm.ennreal_ofReal
  have hnonneg : ∀ᵐ t ∂continuousTimeMeasure, 0 ≤ f t :=
    continuousTimeMeasure_ae_pos.mono (fun t ht => (hpos t ht).le)
  have hdensity : (fun t => (ENNReal.ofReal (f t)).toReal) =ᵐ[continuousTimeMeasure] f :=
    hnonneg.mono fun t ht => ENNReal.toReal_ofReal ht
  have hnorm : (∫⁻ t, ENNReal.ofReal (f t) ∂continuousTimeMeasure) = 1 := by
    have h := congrArg (fun M : Measure ℝ≥0 => M univ) hF
    rw [measure_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
    exact h.symm
  have hfi : Integrable f continuousTimeMeasure :=
    (integrable_toReal_of_lintegral_ne_top hD.aemeasurable (hnorm.trans_ne ENNReal.one_ne_top)).congr hdensity
  intro w hw
  let g (t : ℝ≥0) := -Real.log (f t)
  let L (s : ℝ≥0) := g (w + s) - g s
  have h0 : Integrable g F := by simpa only [g, zero_add] using hI 0
  have hL : Integrable L F := (hI w).sub h0
  have hc0 : (∫ s, g s ∂F) = H := by
    simpa only [zero_add, NNReal.coe_zero, mul_zero, add_zero] using hcontact 0
  have hLc : (∫ s, L s ∂F) = κ * w := by
    rw [show (∫ s, L s ∂F) = ∫ s, g (w + s) - g s ∂F from rfl, integral_sub (hI w) h0,
      show (∫ s, g (w + s) ∂F) = H + κ * w from hcontact w, hc0, add_sub_cancel_left]
  have hLT : ∀ᵐ t ∂continuousTimeMeasure, ENNReal.ofReal (f t) < ⊤ :=
    ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)
  have hconv : (fun t => (ENNReal.ofReal (f t)).toReal • L t) =ᵐ[continuousTimeMeasure]
      fun t => f t * L t := hdensity.mono fun t ht => by
    change (ENNReal.ofReal (f t)).toReal = f t at ht
    change (ENNReal.ofReal (f t)).toReal • L t = f t * L t
    rw [ht, smul_eq_mul]
  have hLf : Integrable (fun t => f t * L t) continuousTimeMeasure := by
    rw [hF, integrable_withDensity_iff_integrable_smul' hD hLT] at hL
    exact hL.congr hconv
  have hEq : (∫ t, f t * L t ∂continuousTimeMeasure) = κ * w := by
    rw [hF, integral_withDensity_eq_integral_toReal_smul hD hLT, integral_congr_ae hconv] at hLc
    exact hLc
  have hlog : ∀ᵐ t : ℝ≥0 ∂continuousTimeMeasure, f t - f (w + t) ≤ f t * L t := by
    filter_upwards [continuousTimeMeasure_ae_pos] with t ht
    have h₁ := hpos t ht
    have h₂ := hpos (w + t) (ht.trans_le le_add_self)
    have h := Real.one_sub_inv_le_log_of_pos (div_pos h₁ h₂)
    rw [inv_div, Real.log_div h₁.ne' h₂.ne'] at h
    calc
      _ = f t * (1 - f (w + t) / f t) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (by simpa only [L, g, neg_sub_neg] using h) h₁.le
  have hcomp := integral_mono_ae (hfi.sub (continuousTime_integrable_add hfi w)) hLf hlog
  change (∫ s, f s - f (w + s) ∂continuousTimeMeasure) ≤ ∫ s, f s * L s ∂continuousTimeMeasure at hcomp
  rw [hEq, integral_sub hfi (continuousTime_integrable_add hfi w), continuousTime_integral_add hfm w] at hcomp
  have hsplit := integral_add_compl measurableSet_Iio hfi (s := Iio w)
  rw [compl_Iio] at hsplit
  have hB : (∫ t in Iio w, f t ∂continuousTimeMeasure) ≤ κ * (w : ℝ) := by linarith
  have hV : IsFiniteMeasure (continuousTimeMeasure.restrict (Iio w)) := by
    constructor
    rw [Measure.restrict_apply_univ, continuousTimeMeasure_Iio]
    exact ENNReal.coe_lt_top
  have hB' : (f w) * (w : ℝ) ≤ ∫ t in Iio w, f t ∂continuousTimeMeasure := by
    have hcomp := integral_mono_ae (μ := continuousTimeMeasure.restrict (Iio w))
      (integrable_const (f w)) hfi.integrableOn (by
        filter_upwards [ae_mono Measure.restrict_le_self continuousTimeMeasure_ae_pos,
          ae_restrict_mem (μ := continuousTimeMeasure) (measurableSet_Iio (a := w))] with t ht htw
        exact hf ht hw htw.le)
    rwa [integral_const, measureReal_def, Measure.restrict_apply_univ, continuousTimeMeasure_Iio,
      ENNReal.coe_toReal, smul_eq_mul, mul_comm] at hcomp
  by_contra! hfκ
  exact (not_le_of_gt (mul_lt_mul_of_pos_right hfκ (show (0 : ℝ) < w from hw))) (hB'.trans hB)

/-- A positive decreasing density bounded on the positive half-line
extends right-continuously across zero. -/
theorem continuousDensity_extend_at_zero (f : ℝ≥0 → ℝ)
    (hf : AntitoneOn f (Ioi 0)) (hpos : ∀ t : ℝ≥0, 0 < t → 0 < f t)
    (hcont : ∀ t : ℝ≥0, 0 < t → ContinuousWithinAt f (Ici t) t)
    (κ : ℝ) (hb : ∀ t : ℝ≥0, 0 < t → f t ≤ κ) :
    ∃ v : ℝ≥0 → ℝ, (∀ t : ℝ≥0, 0 < t → v t = f t) ∧
      (∀ t : ℝ≥0, 0 < v t) ∧ Antitone v ∧
      (∀ t : ℝ≥0, ContinuousWithinAt v (Ici t) t) := by
  let D := f '' Ioi 0
  let L := sSup D
  let v (t : ℝ≥0) := if t = 0 then L else f t
  have hBd : BddAbove D := ⟨κ, by rintro _ ⟨x, hx, rfl⟩; exact hb x hx⟩
  have hne : D.Nonempty := ⟨f 1, ⟨1, (show (0 : ℝ≥0) < 1 from zero_lt_one), rfl⟩⟩
  have hv (t : ℝ≥0) (ht : 0 < t) : v t = f t := if_neg ht.ne'
  have hL (t : ℝ≥0) (ht : 0 < t) : f t ≤ L := le_csSup hBd ⟨t, ht, rfl⟩
  have hLpos : 0 < L := (hpos 1 zero_lt_one).trans_le (hL 1 zero_lt_one)
  have hv0 : v 0 = L := if_pos rfl
  have hm : Antitone v := by
    intro a b hab
    by_cases ha : a = 0
    · subst a
      by_cases hb : b = 0
      · simp [hb]
      · rw [hv0, hv b (pos_iff_ne_zero.mpr hb)]
        exact hL b (pos_iff_ne_zero.mpr hb)
    · have hap : 0 < a := pos_iff_ne_zero.mpr ha
      have hbp : 0 < b := hap.trans_le hab
      rw [hv a hap, hv b hbp]
      exact hf hap hbp hab
  refine ⟨v, hv, ?_, hm, ?_⟩
  · intro t
    by_cases ht : t = 0
    · rw [ht, hv0]; exact hLpos
    · rw [hv t (pos_iff_ne_zero.mpr ht)]
      exact hpos t (pos_iff_ne_zero.mpr ht)
  · intro t
    by_cases ht : t = 0
    · subst t
      apply Metric.continuousWithinAt_iff.mpr
      intro ε hε
      have hlt : L - ε < sSup D := sub_lt_self _ hε
      obtain ⟨_, ⟨b, hb, rfl⟩, hfb⟩ := exists_lt_of_lt_csSup hne hlt
      refine ⟨(b : ℝ), (show 0 < b from hb), ?_⟩
      intro x _ hx
      have hx' : (x : ℝ) < b := by
        change |(x : ℝ) - 0| < b at hx
        simpa only [sub_zero, abs_of_nonneg (NNReal.coe_nonneg x)] using hx
      have hvb : f b ≤ v x := (hv b hb) ▸ hm (show x ≤ b from hx'.le)
      have hvl : v x ≤ L := hv0 ▸ hm (show (0 : ℝ≥0) ≤ x from zero_le)
      rw [hv0]
      change |v x - L| < ε
      rw [abs_of_nonpos (sub_nonpos.mpr hvl)]
      linarith
    · have ht' : 0 < t := pos_iff_ne_zero.mpr ht
      exact (hcont t ht').congr (fun x hx => hv x (ht'.trans_le hx)) (hv t ht')

theorem continuousDensity_tendsto_zero (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (f : ℝ≥0 → ℝ) (hf : Antitone f) (hpos : ∀ t, 0 < f t)
    (hF : F = continuousTimeMeasure.withDensity (fun t => ENNReal.ofReal (f t))) :
    Tendsto f atTop (𝓝 0) := by
  have hb : BddBelow (range f) := ⟨0, by rintro _ ⟨t, rfl⟩; exact (hpos t).le⟩
  have h0 : 0 ≤ ⨅ t, f t := le_ciInf fun t => (hpos t).le
  have hz : (⨅ t, f t) = 0 := by
    refine le_antisymm ?_ h0
    by_contra! hp
    have hn : (∫⁻ t, ENNReal.ofReal (f t) ∂continuousTimeMeasure) = 1 := by
      have h := congrArg (fun M : Measure ℝ≥0 => M univ) hF
      rw [measure_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
      exact h.symm
    have hU : continuousTimeMeasure univ = ⊤ := by
      have hc : MeasurableEmbedding NNReal.toReal := MeasurableEmbedding.subtype_coe measurableSet_Ici
      rw [continuousTimeMeasure, hc.comap_apply, image_univ, NNReal.range_coe, Real.volume_Ici]
    have h := lintegral_mono (μ := continuousTimeMeasure)
      (f := fun _ => ENNReal.ofReal (⨅ t, f t)) (g := fun t => ENNReal.ofReal (f t))
      (fun t => ENNReal.ofReal_le_ofReal (ciInf_le hb t))
    rw [lintegral_const, hU, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hp).ne', hn] at h
    exact (not_le_of_gt ENNReal.one_lt_top) h
  rw [← hz]
  exact tendsto_atTop_ciInf hf hb

end FifoFeedback
