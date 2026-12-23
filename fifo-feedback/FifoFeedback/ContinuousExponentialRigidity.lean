module

public import FifoFeedback.MapProbability

public import FifoFeedback.ContinuousDensityBoundary
public import FifoFeedback.ContinuousEntropyRigidity
public import FifoFeedback.ContinuousLatticeExclusion
public import FifoFeedback.ContinuousPeriodLattice
public import FifoFeedback.ContinuousServiceSupport
public import FifoFeedback.ContinuousStieltjesLayer
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section


/-! # Exponential rigidity at affine entropy contact -/

namespace FifoFeedback

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

private theorem continuousTime_integral_exponential (κ : ℝ) (hκ : 0 < κ) :
    (∫ t : ℝ≥0, Real.exp (-κ * t) ∂continuousTimeMeasure) = κ⁻¹ := by
  change (∫ t : {t : ℝ // t ∈ Ici 0}, Real.exp (-κ * t.val) ∂volume.comap Subtype.val) = _
  rw [integral_subtype_comap measurableSet_Ici (fun t : ℝ => Real.exp (-κ * t))]
  rw [setIntegral_congr_set (Ioi_ae_eq_Ici (μ := (volume : Measure ℝ))).symm,
    integral_exp_mul_Ioi (neg_lt_zero.mpr hκ)]
  simp [div_eq_mul_inv]

/-- For a positive decreasing density that is right-continuous at zero,
affine entropy contact and the positive exponential tilt force exponential service. -/
theorem continuousService_exponential_of_affine_average (F Q W : Measure ℝ≥0)
    [IsProbabilityMeasure F] [IsProbabilityMeasure Q] [IsProbabilityMeasure W]
    (hconv : (W.prod F).map (fun z : ℝ≥0 × ℝ≥0 => z.1 + z.2) = Q)
    (f : ℝ≥0 → ℝ) (hpos : ∀ t, 0 < f t) (hanti : Antitone f)
    (hcont : ∀ t, ContinuousWithinAt f (Ici t) t)
    (hF : F = continuousTimeMeasure.withDensity (fun t => ENNReal.ofReal (f t)))
    (hS : Integrable (fun t : ℝ≥0 => (t : ℝ)) F) (hsmall : F (Iic 1) ≠ 0)
    (β γ : ℝ) (hβ : 0 < β) (hγ : 0 < γ)
    (hQ : Q = continuousTimeMeasure.withDensity (fun t : ℝ≥0 => ENNReal.ofReal (β * Real.exp (γ * t) * f t)))
    (H κ : ℝ) (hκ : 0 < κ)
    (hI : ∀ w : ℝ≥0, Integrable (fun s => -Real.log (f (w + s))) F)
    (hcontact : ∀ w : ℝ≥0, (∫ s, -Real.log (f (w + s)) ∂F) = H + κ * w) :
    ∀ t : ℝ≥0, f t = κ * Real.exp (-κ * t) := by
  let g (t : ℝ≥0) := -Real.log (f t)
  let h (t : ℝ≥0) := g t - κ * t
  have hg : Monotone g := fun a b hab =>
    neg_le_neg (Real.log_le_log (hpos b) (hanti hab))
  have hgm : Measurable g := hg.measurable
  have hk (t : ℝ≥0) : Continuous (fun t : ℝ≥0 => κ * (t : ℝ)) :=
    continuous_const.mul NNReal.continuous_coe
  have hm : Measurable h := hgm.sub (hk 0).measurable
  have hright (t : ℝ≥0) : ContinuousWithinAt h (Ici t) t :=
    (((Real.continuousAt_log (hpos t).ne').comp_continuousWithinAt (hcont t)).neg).sub
      (hk t).continuousWithinAt
  obtain ⟨C, hC⟩ := continuousAffineContact_bounded F g hg H κ hκ.le hS hsmall hI hcontact
  have havg (w : ℝ≥0) : (∫ s, h (w + s) ∂F) = H - κ * (∫ s : ℝ≥0, (s : ℝ) ∂F) := by
    have hs : Integrable (fun t : ℝ≥0 => (w : ℝ) + t) F := (integrable_const (w : ℝ)).add hS
    simp only [h, NNReal.coe_add]
    rw [integral_sub (hI w) (hs.const_mul κ), hcontact, integral_const_mul,
      integral_add (integrable_const (w : ℝ)) hS, integral_const, probReal_univ, one_smul]
    ring
  have hlim := continuousDensity_tendsto_zero F f hanti hpos hF
  obtain ⟨ν, hν, hνpos, htail, hh⟩ := continuousStieltjes_harmonic F f hpos hanti hcont hlim hF
    h hm hC hright (H - κ * (∫ s : ℝ≥0, (s : ℝ) ∂F)) havg
  have hconst : ∀ t, h t = h 0 := by
    rcases continuousHarmonic_const_or_lattice ν hνpos hm hC hh hright with hc | ⟨d, hd, hperiod, hνd⟩
    · exact hc
    · exact (continuousTilt_excludes_lattice F Q W hconv f hanti.measurable hpos hF
        β γ hβ hγ hQ d hd ν hνd htail).elim
  have hform (t : ℝ≥0) : f t = f 0 * Real.exp (-κ * t) := by
    apply Real.log_injOn_pos (hpos t) (mul_pos (hpos 0) (Real.exp_pos _))
    rw [Real.log_mul (hpos 0).ne' (Real.exp_pos _).ne', Real.log_exp]
    have hc := hconst t
    simp only [h, g, NNReal.coe_zero, mul_zero, sub_zero] at hc
    linarith
  have hmass : (∫⁻ t, ENNReal.ofReal (f t) ∂continuousTimeMeasure) = 1 := by
    have h := congrArg (fun M : Measure ℝ≥0 => M univ) hF
    rw [measure_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
    exact h.symm
  have hnorm : (∫ t, f t ∂continuousTimeMeasure) = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun t => (hpos t).le)
      hanti.measurable.aestronglyMeasurable, hmass, ENNReal.toReal_one]
  have hcoeff : f 0 = κ := by
    rw [show f = (fun t : ℝ≥0 => f 0 * Real.exp (-κ * t)) from funext hform] at hnorm
    rw [integral_const_mul, continuousTime_integral_exponential κ hκ] at hnorm
    exact (div_eq_iff hκ.ne').mp (by simpa only [div_eq_mul_inv] using hnorm) |>.trans (one_mul _)
  intro t
  rw [hform, hcoeff]

private theorem ae_density_translate (F : Measure ℝ≥0) (hF : F ≪ continuousTimeMeasure)
    {f g : ℝ≥0 → ℝ} (he : f =ᵐ[continuousTimeMeasure] g) (w : ℝ≥0) :
    (fun s => f (w + s)) =ᵐ[F] (fun s => g (w + s)) := by
  have hw : Measurable (fun s : ℝ≥0 => w + s) := measurable_const.add measurable_id
  have hh : f =ᵐ[continuousTimeMeasure.map (fun s => w + s)] g := by
    rw [continuousTimeMeasure_map_add w]
    exact ae_mono Measure.restrict_le_self he
  exact hF.ae_eq (ae_of_ae_map hw.aemeasurable hh)

/-- An invariant schedule with a geometric zero prefix and affine
log-density contact under its first-arrival law has exponential service. -/
theorem continuousService_exponential_of_invariant_affine_contact (F Q : Measure ℝ≥0)
    [IsProbabilityMeasure F] [IsProbabilityMeasure Q] (P : Measure ContinuousSchedule)
    [IsProbabilityMeasure P]
    (hinv : (P.prod F).map continuousFirstAndResidual = Q.prod P)
    (hW : ¬ BddAbove (P.map (fun a => a 0)).support)
    (μ : Measure ContinuousPoints) [IsProbabilityMeasure μ] (p : ℝ≥0∞) (hp : 0 < p) (hp1 : p < 1)
    (hP : P = Measure.sum (fun n => ((1 - p) * p ^ n) • μ.map (continuousPrependPoints n)))
    (f : ℝ → ℝ≥0∞) (hf : Measurable f) (hfz : ∀ t < 0, f t = 0) (hfin : ∀ x, f x ≠ ⊤)
    (hF : F = continuousTimeMeasure.withDensity (fun t : ℝ≥0 => f t))
    (hsmall : ∀ L : ℝ≥0, 0 < L → F (Iic L) ≠ 0)
    (hS : Integrable (fun t : ℝ≥0 => (t : ℝ)) F)
    (q : ℝ≥0 → ℝ≥0∞) (hq : Measurable q) (hQ : Q = continuousTimeMeasure.withDensity q)
    (H κ : ℝ)
    (hI : ∀ w : ℝ≥0, Integrable (fun s => -Real.log ((f (w + s : ℝ≥0)).toReal)) F)
    (hcontact : ∀ᵐ w ∂(P.map (fun a => a 0)),
      (∫ s : ℝ≥0, -Real.log ((f (w + s : ℝ≥0)).toReal) ∂F) = H + κ * w) :
    0 < κ ∧ F = continuousTimeMeasure.withDensity
      (fun t : ℝ≥0 => ENNReal.ofReal (κ * Real.exp (-κ * t))) := by
  let W := P.map (fun a => a 0)
  have hWprob : IsProbabilityMeasure W := FifoFeedback.probability_map (measurable_pi_apply 0).aemeasurable
  obtain ⟨γ, u, hγ, _, htilt, hu, huc, hFu⟩ := continuousInvariant_monotoneDensity F Q P hinv
    μ p hp hp1 hP f hf hfz hfin hF hsmall q hq hQ
  let u₀ (t : ℝ≥0) := u t
  have hu₀ : AntitoneOn u₀ (Ioi 0) := fun t ht s hs hts => hu ht hs hts
  have hu₀m : Measurable u₀ := measurable_continuousDensity_on_pos hu₀
  have hQac := continuousTilt_absolutelyContinuous F Q (fun t => ENNReal.ofReal (u₀ t)) q
    hu₀m.ennreal_ofReal hFu hQ p γ htilt
  obtain ⟨hupos, _, hWpos⟩ := continuousService_positiveDensity F Q P hinv hW hQac u hu hFu
  have hup (t : ℝ≥0) (ht : 0 < t) : 0 < u₀ t := hupos t ht
  have huc' (t : ℝ≥0) (ht : 0 < t) : ContinuousWithinAt u₀ (Ici t) t :=
    (huc t ht).comp NNReal.continuous_coe.continuousWithinAt (fun _ h => h)
  have hFabs : F ≪ continuousTimeMeasure := hF ▸ withDensity_absolutelyContinuous _ _
  have hFpos : ∀ᵐ t ∂F, 0 < t := hFabs.ae_le continuousTimeMeasure_ae_pos
  have hf' : Measurable (fun t : ℝ≥0 => f t) := hf.comp NNReal.continuous_coe.measurable
  have hve : (fun t : ℝ≥0 => ENNReal.ofReal (u₀ t)) =ᵐ[continuousTimeMeasure] fun t => f t :=
    (withDensity_eq_iff_of_sigmaFinite hu₀m.ennreal_ofReal.aemeasurable hf'.aemeasurable).mp (hFu.symm.trans hF)
  have huv : u₀ =ᵐ[continuousTimeMeasure] fun t : ℝ≥0 => (f t).toReal := by
    filter_upwards [hve, continuousTimeMeasure_ae_pos] with t hv hp
    have h := congrArg ENNReal.toReal hv
    rwa [ENNReal.toReal_ofReal (hup t hp).le] at h
  let g (t : ℝ≥0) := -Real.log (u₀ t)
  have hg : MonotoneOn g (Ioi 0) := fun t ht s hs hts =>
    neg_le_neg (Real.log_le_log (hup s hs) (hu₀ ht hs hts))
  have hgcont (t : ℝ≥0) (ht : 0 < t) : ContinuousWithinAt g (Ici t) t :=
    ((Real.continuousAt_log (hup _ ht).ne').comp_continuousWithinAt (huc' t ht)).neg
  have hgEq (w : ℝ≥0) : (fun s => g (w + s)) =ᵐ[F]
      fun s => -Real.log ((f (w + s : ℝ≥0)).toReal) :=
    (ae_density_translate F hFabs huv w).mono (fun _ h => congrArg (fun x => -Real.log x) h)
  have hgi (w : ℝ≥0) : Integrable (fun s => g (w + s)) F := (hI w).congr (hgEq w).symm
  have hWg : ∀ᵐ w ∂W, (∫ s, g (w + s) ∂F) = H + κ * w :=
    hcontact.mono (fun w hw => (integral_congr_ae (hgEq w)).trans hw)
  obtain ⟨hgc, _⟩ := continuousAffineContact_of_ae_fullSupport F W hFpos hWpos g hg hgcont hgi H κ hWg
  have hbound := continuousDensity_le_affine_slope F u₀ hu₀ hup hFu hgi H κ hgc
  have hκ : 0 < κ := (hup 1 zero_lt_one).trans_le (hbound 1 zero_lt_one)
  obtain ⟨v, hveq, hvpos, hvmono, hvcont⟩ := continuousDensity_extend_at_zero u₀ hu₀ hup huc' κ hbound
  have hvAE : v =ᵐ[continuousTimeMeasure] u₀ :=
    continuousTimeMeasure_ae_pos.mono hveq
  have hvOfReal : (fun t : ℝ≥0 => ENNReal.ofReal (v t)) =ᵐ[continuousTimeMeasure]
      fun t => ENNReal.ofReal (u₀ t) :=
    hvAE.mono (fun _ h => congrArg ENNReal.ofReal h)
  have hFv : F = continuousTimeMeasure.withDensity (fun t => ENNReal.ofReal (v t)) :=
    hFu.trans (withDensity_congr_ae hvOfReal.symm)
  have hv_eq (w : ℝ≥0) : (fun s : ℝ≥0 => -Real.log (v (w + s))) =ᵐ[F] fun s => g (w + s) :=
    (ae_density_translate F hFabs hvAE w).mono (fun _ h => congrArg (fun x => -Real.log x) h)
  have hvg (w : ℝ≥0) : Integrable (fun s : ℝ≥0 => -Real.log (v (w + s))) F := (hgi w).congr (hv_eq w).symm
  have hvc (w : ℝ≥0) : (∫ s : ℝ≥0, -Real.log (v (w + s)) ∂F) = H + κ * w :=
    (integral_congr_ae (hv_eq w)).trans (hgc w)
  have hpT : p ≠ ⊤ := (hp1.trans ENNReal.one_lt_top).ne
  have hqv : q =ᵐ[continuousTimeMeasure] fun t : ℝ≥0 =>
      ENNReal.ofReal (p.toReal * Real.exp (γ * t) * v t) := by
    filter_upwards [htilt, hvOfReal] with t ht hve'
    change ENNReal.ofReal (v t) = ENNReal.ofReal (u t) at hve'
    rw [ENNReal.ofReal_mul (mul_nonneg ENNReal.toReal_nonneg (Real.exp_nonneg _)),
      ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hpT, hve']
    exact ht
  have hQv := hQ.trans (withDensity_congr_ae hqv)
  have hv := continuousService_exponential_of_affine_average F Q W
    (continuousFirstArrival_add_service_law F Q P hinv) v hvpos hvmono hvcont hFv hS (hsmall 1 zero_lt_one)
    p.toReal γ (ENNReal.toReal_pos hp.ne' hpT) hγ hQv H κ hκ hvg hvc
  exact ⟨hκ, hFv.trans (congrArg _ (funext fun t => congrArg ENNReal.ofReal (hv t)))⟩

end FifoFeedback
