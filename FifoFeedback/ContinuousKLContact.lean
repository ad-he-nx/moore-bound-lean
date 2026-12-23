module

public import FifoFeedback.MapProbability

public import FifoFeedback.ContinuousCountBalance
public import Mathlib.InformationTheory.KullbackLeibler.Basic

@[expose] public section


/-! # Affine log-density contact from the additive supporting KL bound -/

namespace FifoFeedback

open MeasureTheory Set Filter InformationTheory
open scoped NNReal ENNReal

/-- The conditional output law of the additive service channel at idle time `w`. -/
noncomputable def continuousServiceTranslate (F : Measure ℝ≥0) (w : ℝ≥0) : Measure ℝ≥0 :=
  F.map (fun s => w + s)

private theorem measurable_time_add (w : ℝ≥0) : Measurable (fun s : ℝ≥0 => w + s) :=
  measurable_const.add measurable_id

theorem continuousServiceTranslate_withDensity (F : Measure ℝ≥0)
    (f : ℝ → ℝ≥0∞) (hf : Measurable f) (hfz : ∀ t < 0, f t = 0)
    (hF : F = continuousTimeMeasure.withDensity (fun t : ℝ≥0 => f t)) (w : ℝ≥0) :
    continuousServiceTranslate F w =
      continuousTimeMeasure.withDensity (fun t : ℝ≥0 => f ((t : ℝ) - w)) := by
  ext B hB
  let g := B.indicator (1 : ℝ≥0 → ℝ≥0∞)
  have hg : Measurable g := measurable_const.indicator hB
  calc
    continuousServiceTranslate F w B = ∫⁻ t, g t ∂continuousServiceTranslate F w :=
      (lintegral_indicator_one hB).symm
    _ = ∫⁻ s, g (w + s) ∂F := lintegral_map hg (measurable_time_add w)
    _ = ∫⁻ t : ℝ≥0, f ((t : ℝ) - w) * g t ∂continuousTimeMeasure := by
      rw [hF]
      exact lintegral_service_add f hf hfz g hg w
    _ = _ := by
      rw [withDensity_apply _ hB, ← lintegral_indicator hB]
      apply lintegral_congr
      intro t
      by_cases ht : t ∈ B <;> simp [g, ht]

private theorem continuousTranslated_llr_of_tilt (F Q : Measure ℝ≥0)
    [IsProbabilityMeasure F] [IsProbabilityMeasure Q] (w : ℝ≥0)
    (f : ℝ → ℝ≥0∞) (hf : Measurable f) (hfz : ∀ t < 0, f t = 0) (hfin : ∀ t, f t ≠ ⊤)
    (hF : F = continuousTimeMeasure.withDensity (fun t : ℝ≥0 => f t))
    (q : ℝ≥0 → ℝ≥0∞) (hq : Measurable q) (hQ : Q = continuousTimeMeasure.withDensity q)
    (p : ℝ≥0∞) (hp : p ≠ 0) (hpT : p ≠ ⊤) (γ : ℝ)
    (htilt : ∀ᵐ t ∂continuousTimeMeasure, q t = p * ENNReal.ofReal (Real.exp (γ * t)) * f t)
    (hKQ : continuousServiceTranslate F w ≪ Q) :
    ∀ᵐ s ∂F, llr (continuousServiceTranslate F w) Q (w + s) =
      (Real.log (f s).toReal - Real.log p.toReal - γ * (w + s : ℝ≥0)) -
        Real.log (f (w + s : ℝ≥0)).toReal := by
  let K := continuousServiceTranslate F w
  let a (t : ℝ≥0) := f ((t : ℝ) - w)
  have ha : Measurable a := hf.comp (NNReal.continuous_coe.measurable.sub_const _)
  have hKa := continuousServiceTranslate_withDensity F f hf hfz hF w
  have hKprob : IsProbabilityMeasure K := FifoFeedback.probability_map (measurable_time_add w).aemeasurable
  have hKbase : K ≪ continuousTimeMeasure := by
    rw [show K = continuousTimeMeasure.withDensity a from hKa]
    exact withDensity_absolutelyContinuous _ _
  have ha0 : ∀ᵐ t ∂K, a t ≠ 0 := by
    rw [show K = continuousTimeMeasure.withDensity a from hKa]
    exact (ae_withDensity_iff ha).mpr (ae_of_all _ fun _ h => h)
  have hq0 : ∀ᵐ t ∂Q, q t ≠ 0 := by
    rw [hQ]
    exact (ae_withDensity_iff hq).mpr (ae_of_all _ fun _ h => h)
  have hrnK : K.rnDeriv continuousTimeMeasure =ᵐ[continuousTimeMeasure] a := by
    rw [show K = continuousTimeMeasure.withDensity a from hKa]
    exact Measure.rnDeriv_withDensity _ ha
  have hrnQ : Q.rnDeriv continuousTimeMeasure =ᵐ[continuousTimeMeasure] q := by
    rw [hQ]
    exact Measure.rnDeriv_withDensity _ hq
  have hm := hKbase.ae_eq (Measure.rnDeriv_mul_rnDeriv (κ := continuousTimeMeasure) hKQ)
  have hr0 : ∀ᵐ t ∂K, 0 < K.rnDeriv Q t := Measure.rnDeriv_pos hKQ
  have hrT : ∀ᵐ t ∂K, K.rnDeriv Q t ≠ ⊤ := hKQ.ae_le (Measure.rnDeriv_ne_top K Q)
  have hEq : ∀ᵐ t ∂K, llr K Q t =
      (Real.log (a t).toReal - Real.log p.toReal - γ * t) - Real.log (f t).toReal := by
    filter_upwards [hm, hKbase.ae_eq hrnK, hKbase.ae_eq hrnQ, hKQ.ae_le hq0, hKbase.ae_le htilt, ha0,
      hr0, hrT] with t hmul hK hQ' hqt htilt' hat hr0' hrT'
    have hm' : K.rnDeriv Q t * q t = a t := by
      change K.rnDeriv Q t * Q.rnDeriv continuousTimeMeasure t = K.rnDeriv continuousTimeMeasure t at hmul
      rwa [hQ', hK] at hmul
    have hqT : q t ≠ ⊤ := by
      rw [htilt']
      exact ENNReal.mul_ne_top (ENNReal.mul_ne_top hpT ENNReal.ofReal_ne_top) (hfin t)
    have hf0 : f t ≠ 0 := by
      intro hz
      exact hqt (by simp [htilt', hz])
    have hfr := (ENNReal.toReal_pos hf0 (hfin t)).ne'
    have hpr := (ENNReal.toReal_pos hp hpT).ne'
    have hlo := congrArg (fun x : ℝ≥0∞ => Real.log x.toReal) hm'
    change Real.log ((K.rnDeriv Q t * q t).toReal) = Real.log (a t).toReal at hlo
    rw [ENNReal.toReal_mul, Real.log_mul (ENNReal.toReal_pos hr0'.ne' hrT').ne'
      (ENNReal.toReal_pos hqt hqT).ne'] at hlo
    have hlogQ : Real.log (q t).toReal = Real.log p.toReal + γ * t + Real.log (f t).toReal := by
      rw [htilt', ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _),
        Real.log_mul (mul_ne_zero hpr (Real.exp_pos _).ne') hfr, Real.log_mul hpr (Real.exp_pos _).ne',
        Real.log_exp]
    rw [hlogQ] at hlo
    change Real.log (K.rnDeriv Q t).toReal = _
    linarith
  have hPull := ae_of_ae_map (measurable_time_add w).aemeasurable hEq
  filter_upwards [hPull] with s hs
  change llr K Q (w + s) =
    (Real.log (f ((↑(w + s) : ℝ) - w)).toReal - Real.log p.toReal - γ * (w + s : ℝ≥0)) -
      Real.log (f (w + s : ℝ≥0)).toReal at hs
  rw [NNReal.coe_add, add_sub_cancel_left] at hs
  exact hs

/-- The finite supporting divergences and their affine equality cases
give integrable log-density averages and affine entropy contact. -/
theorem continuousEntropyContact_of_KL (F Q W : Measure ℝ≥0)
    [IsProbabilityMeasure F] [IsProbabilityMeasure Q]
    (f : ℝ → ℝ≥0∞) (hf : Measurable f) (hfz : ∀ t < 0, f t = 0) (hfin : ∀ t, f t ≠ ⊤)
    (hF : F = continuousTimeMeasure.withDensity (fun t : ℝ≥0 => f t))
    (q : ℝ≥0 → ℝ≥0∞) (hq : Measurable q) (hQ : Q = continuousTimeMeasure.withDensity q)
    (p : ℝ≥0∞) (hp : p ≠ 0) (hpT : p ≠ ⊤) (γ : ℝ)
    (htilt : ∀ᵐ t ∂continuousTimeMeasure, q t = p * ENNReal.ofReal (Real.exp (γ * t)) * f t)
    (hS : Integrable (fun t : ℝ≥0 => (t : ℝ)) F)
    (hent : Integrable (fun t : ℝ≥0 => Real.log (f t).toReal) F)
    (hKL : ∀ w : ℝ≥0, klDiv (continuousServiceTranslate F w) Q ≠ ⊤)
    (A β : ℝ) (hC : ∀ᵐ w : ℝ≥0 ∂W, (klDiv (continuousServiceTranslate F w) Q).toReal = A + β * w) :
    (∀ w : ℝ≥0, Integrable (fun s : ℝ≥0 => -Real.log (f (w + s : ℝ≥0)).toReal) F) ∧
      ∃ H : ℝ, ∀ᵐ w ∂W, (∫ s : ℝ≥0, -Real.log (f (w + s : ℝ≥0)).toReal ∂F) =
        H + (β + γ) * w := by
  let b (s : ℝ≥0) := Real.log (f s).toReal
  let m := ∫ s : ℝ≥0, (s : ℝ) ∂F
  let L (w s : ℝ≥0) := -Real.log (f (w + s : ℝ≥0)).toReal
  have hi (w : ℝ≥0) : Integrable (L w) F ∧
      (klDiv (continuousServiceTranslate F w) Q).toReal =
        (∫ s, b s ∂F) - Real.log p.toReal - γ * ((w : ℝ) + m) + ∫ s, L w s ∂F := by
    let K := continuousServiceTranslate F w
    have hKprob : IsProbabilityMeasure K := FifoFeedback.probability_map (measurable_time_add w).aemeasurable
    obtain ⟨hKac, hKint⟩ := klDiv_ne_top_iff.mp (hKL w)
    have hExtract := continuousTranslated_llr_of_tilt F Q w f hf hfz hfin hF q hq hQ p hp hpT γ htilt hKac
    let a (s : ℝ≥0) := b s - Real.log p.toReal - γ * ((w : ℝ) + s)
    have hline : Integrable (fun s : ℝ≥0 => (w : ℝ) + s) F := (integrable_const (w : ℝ)).add hS
    have hintA : Integrable a F := (hent.sub (integrable_const _)).sub (hline.const_mul γ)
    have hPres : MeasurePreserving (fun s => w + s) F K := ⟨measurable_time_add w, rfl⟩
    have hKLr : Integrable (fun s => llr K Q (w + s)) F := hPres.integrable_comp_of_integrable hKint
    have hE : (fun s => llr K Q (w + s)) =ᵐ[F] fun s => a s + L w s := by
      filter_upwards [hExtract] with s hs
      simpa only [K, a, b, L, NNReal.coe_add, sub_eq_add_neg] using hs
    have hI : Integrable (L w) F := by
      refine (hKLr.sub hintA).congr ?_
      filter_upwards [hE] with s hs
      change llr K Q (w + s) - a s = L w s
      change llr K Q (w + s) = a s + L w s at hs
      rw [hs, add_sub_cancel_left]
    refine ⟨hI, ?_⟩
    rw [toReal_klDiv_of_measure_eq hKac (by rw [measure_univ, measure_univ]),
      show (∫ s, llr K Q s ∂K) = ∫ s, llr K Q (w + s) ∂F from
        integral_map (measurable_time_add w).aemeasurable (stronglyMeasurable_llr K Q).aestronglyMeasurable,
      integral_congr_ae hE, integral_add hintA hI]
    have hbInt : Integrable b F := hent
    have hsub : Integrable (fun s : ℝ≥0 => b s - Real.log p.toReal) F :=
      hbInt.sub (integrable_const _)
    unfold a
    rw [integral_sub hsub (hline.const_mul γ), integral_sub hbInt (integrable_const _),
      integral_const_mul, integral_add (integrable_const (w : ℝ)) hS,
      integral_const, integral_const, probReal_univ, one_smul, one_smul]
  refine ⟨fun w => (hi w).1, A - (∫ s, b s ∂F) + Real.log p.toReal + γ * m, ?_⟩
  filter_upwards [hC] with w hw
  have h := (hi w).2
  rw [hw] at h
  change (∫ s, L w s ∂F) = _
  linarith

end FifoFeedback
