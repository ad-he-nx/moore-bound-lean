module

public import FifoFeedback.ContinuousCountMonotonicity

@[expose] public section


/-! # Full support for the continuous service and idle laws -/

namespace FifoFeedback

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

theorem continuousTimeMeasure_Ioc (a b : ℝ≥0) :
    continuousTimeMeasure (Ioc a b) = ENNReal.ofReal ((b : ℝ) - a) := by
  have hc : MeasurableEmbedding NNReal.toReal := MeasurableEmbedding.subtype_coe measurableSet_Ici
  rw [continuousTimeMeasure, hc.comap_apply, NNReal.image_coe_Ioc, Real.volume_Ioc]

theorem continuousTilt_absolutelyContinuous (F Q : Measure ℝ≥0) (f q : ℝ≥0 → ℝ≥0∞)
    (hf : Measurable f) (hF : F = continuousTimeMeasure.withDensity f)
    (hQ : Q = continuousTimeMeasure.withDensity q) (p : ℝ≥0∞) (γ : ℝ)
    (ht : ∀ᵐ t ∂continuousTimeMeasure, q t = p * ENNReal.ofReal (Real.exp (γ * t)) * f t) :
    Q ≪ F := by
  let r (t : ℝ≥0) := p * ENNReal.ofReal (Real.exp (γ * t))
  have hr : Measurable r := measurable_const.mul (Real.continuous_exp.measurable.comp
    (measurable_const.mul NNReal.continuous_coe.measurable)).ennreal_ofReal
  have hh : q =ᵐ[continuousTimeMeasure] (f * r) := ht.mono fun _ h =>
    h.trans (mul_comm _ _)
  rw [hQ, withDensity_congr_ae hh, withDensity_mul continuousTimeMeasure hf hr, ← hF]
  exact withDensity_absolutelyContinuous _ _

/-- A decreasing service density with an unbounded additive output
that is absolutely continuous with respect to the service law is positive
throughout the positive half-line. -/
theorem continuousService_positiveDensity (F Q : Measure ℝ≥0)
    [IsProbabilityMeasure F] [IsProbabilityMeasure Q] (P : Measure ContinuousSchedule)
    [IsProbabilityMeasure P] (hinv : (P.prod F).map continuousFirstAndResidual = Q.prod P)
    (hW : ¬ BddAbove (P.map (fun a : ContinuousSchedule => a 0)).support)
    (hQ : Q ≪ F) (u : ℝ → ℝ) (hu : AntitoneOn u (Ioi 0))
    (hF : F = continuousTimeMeasure.withDensity (fun t : ℝ≥0 => ENNReal.ofReal (u t))) :
    (∀ t : ℝ, 0 < t → 0 < u t) ∧ (∀ t : ℝ≥0, 0 < t → t ∈ F.support) ∧
      (∀ w : ℝ≥0, 0 < w → w ∈ (P.map (fun a : ContinuousSchedule => a 0)).support) := by
  have hQB := continuousOutput_unbounded_of_first_unbounded F Q P hinv hW
  have htail (L : ℝ≥0) : F (Ioi L) ≠ 0 := by
    intro hzero
    apply hQB
    refine ⟨L, Measure.support_subset_of_isClosed isClosed_Iic ?_⟩
    apply ae_iff.mpr
    have hs : {a : ℝ≥0 | ¬ (a : ℝ) ≤ (L : ℝ)} = Ioi L := by
      ext a
      exact not_le
    exact (congrArg Q hs).trans (hQ hzero)
  have hp (t : ℝ) (ht : 0 < t) : 0 < u t := by
    by_contra! h
    let L : ℝ≥0 := ⟨t, ht.le⟩
    apply htail L
    rw [hF, withDensity_apply _ measurableSet_Ioi]
    have hzero : ∀ᵐ s : ℝ≥0 ∂(continuousTimeMeasure.restrict (Ioi L)), ENNReal.ofReal (u s) = 0 := by
      filter_upwards [ae_restrict_mem (μ := continuousTimeMeasure) (measurableSet_Ioi (a := L))] with s hs
      have hh : t < (s : ℝ) := hs
      exact ENNReal.ofReal_eq_zero.mpr ((hu ht (ht.trans hh) hh.le).trans h)
    rw [lintegral_congr_ae hzero, lintegral_zero]
  have hFs (t : ℝ≥0) (ht : 0 < t) : t ∈ F.support := by
    rw [Measure.mem_support_iff_forall]
    intro U hU
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hU
    let d : ℝ≥0 := ⟨r / 2, (half_pos hr).le⟩
    have hd : 0 < d := half_pos hr
    let I := Ioc t (t + d)
    have hI : I ⊆ U := by
      intro v hv
      apply hball
      change |(v : ℝ) - t| < r
      have hvt : (t : ℝ) < v := hv.1
      have hvb : (v : ℝ) ≤ (t : ℝ) + r / 2 := by exact_mod_cast hv.2
      rw [abs_of_nonneg (sub_nonneg.mpr hvt.le)]
      linarith
    have hIpos : 0 < continuousTimeMeasure I := by
      rw [continuousTimeMeasure_Ioc, NNReal.coe_add, add_sub_cancel_left]
      exact ENNReal.ofReal_pos.mpr hd
    have hfpos : 0 < ENNReal.ofReal (u ((t + d : ℝ≥0) : ℝ)) :=
      ENNReal.ofReal_pos.mpr (hp _ (ht.trans_le le_self_add))
    apply (ENNReal.mul_pos hfpos.ne' hIpos.ne').trans_le
    calc
      _ = ∫⁻ _ in I, ENNReal.ofReal (u ((t + d : ℝ≥0) : ℝ)) ∂continuousTimeMeasure :=
        (setLIntegral_const I _).symm
      _ ≤ ∫⁻ v in I, ENNReal.ofReal (u v) ∂continuousTimeMeasure := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ := continuousTimeMeasure)
          (show MeasurableSet I from measurableSet_Ioc)] with v hv
        exact ENNReal.ofReal_le_ofReal (hu (ht.trans hv.1)
          (ht.trans_le (show t ≤ t + d from le_self_add)) hv.2)
      _ = F I := by rw [hF, withDensity_apply _ (show MeasurableSet I from measurableSet_Ioc)]
      _ ≤ F U := measure_mono hI
  exact ⟨hp, hFs, continuousFirstArrival_positive_support F Q P hinv hFs hW⟩

end FifoFeedback
