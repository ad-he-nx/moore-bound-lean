module

public import FifoFeedback.MapProbability

public import FifoFeedback.ContinuousExponentialRigidity
public import FifoFeedback.ContinuousExtraction
public import FifoFeedback.ContinuousKLContact

@[expose] public section


/-! # Exponential service from exact continuous blocks and supporting KL contact -/

namespace FifoFeedback

open MeasureTheory Set Filter InformationTheory
open scoped NNReal ENNReal Topology

/-- With the additive supporting divergence bound and its equality
cases, realizability of every independent continuous output block forces
the normalized service law to be exponential. -/
theorem continuousExactBlocks_exponential_of_supporting_KL (F Q : Measure ℝ≥0)
    [IsProbabilityMeasure F] [IsProbabilityMeasure Q]
    (f : ℝ → ℝ≥0∞) (hf : Measurable f) (hfz : ∀ t < 0, f t = 0) (hfin : ∀ t, f t ≠ ⊤)
    (hF : F = continuousTimeMeasure.withDensity (fun t : ℝ≥0 => f t))
    (hsmall : ∀ L : ℝ≥0, 0 < L → F (Iic L) ≠ 0)
    (q : ℝ≥0 → ℝ≥0∞) (hq : Measurable q) (hQ : Q = continuousTimeMeasure.withDensity q)
    (hFmean : Integrable (fun t : ℝ≥0 => (t : ℝ)) F) (hQmean : Integrable (fun t : ℝ≥0 => (t : ℝ)) Q)
    (hmean : (∫ t : ℝ≥0, (t : ℝ) ∂F) < ∫ t : ℝ≥0, (t : ℝ) ∂Q)
    (hent : Integrable (fun t : ℝ≥0 => Real.log (f t).toReal) F)
    (α : (n : ℕ) → ProbabilityMeasure (ContinuousBlock n))
    (ha : ∀ n, ∀ᵐ a ∂(α n : Measure (ContinuousBlock n)), continuousOrdered a)
    (hout : ∀ n, continuousOutput F (α n : Measure (ContinuousBlock n)) = continuousIidDepartures Q n)
    (A β : ℝ)
    (hKL : ∀ w : ℝ≥0, klDiv (continuousServiceTranslate F w) Q ≤ ENNReal.ofReal (A + β * w))
    (hC : ∀ᵐ w : ℝ≥0 ∂((α 1 : Measure (ContinuousBlock 1)).map (@continuousLast 1)),
      (klDiv (continuousServiceTranslate F w) Q).toReal = A + β * w) :
    ∃ γ : ℝ, 0 < γ ∧ 0 < β + γ ∧
      F = continuousTimeMeasure.withDensity (fun t : ℝ≥0 =>
        ENNReal.ofReal ((β + γ) * Real.exp (-(β + γ) * t))) := by
  have hFabs : F ≪ continuousTimeMeasure := hF ▸ withDensity_absolutelyContinuous _ _
  have hfS : ∀ᵐ t ∂F, t ∈ F.support := Measure.support_mem_ae
  obtain ⟨b, hbs, hb⟩ := (hfS.and (hFabs.ae_le continuousTimeMeasure_ae_pos)).exists
  obtain ⟨P, μ, hP, hμ, hpre, hinv, hp, hp1, hW, hgeom⟩ :=
    exists_geometric_regenerating_continuousSchedule F Q hsmall ⟨b, hbs, hb⟩
      α ha hout hFmean hQmean hmean
  have hfirst := congrArg (Measure.map (@continuousLast 1)) (hpre 1)
  rw [Measure.map_map (measurable_continuousLast 1) (measurable_continuousPrefix 1)] at hfirst
  change P.map (fun a => a 0) = _ at hfirst
  let p := P (continuousZeros 1)
  obtain ⟨γ, hγ, _, htilt⟩ := continuousInvariant_exponential_tilt F Q P hinv μ p hp hp1 hgeom
    f hf hfz hF hsmall q hq hQ
  have hcontact : ∀ᵐ w : ℝ≥0 ∂(P.map (fun a => a 0)),
      (klDiv (continuousServiceTranslate F w) Q).toReal = A + β * w := by
    rw [hfirst]
    exact hC
  obtain ⟨hI, H, hH⟩ := continuousEntropyContact_of_KL F Q (P.map (fun a => a 0)) f hf hfz hfin hF
    q hq hQ p hp.ne' (hp1.trans ENNReal.one_lt_top).ne γ htilt hFmean hent
    (fun w => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hKL w)) A β hcontact
  exact ⟨γ, hγ, continuousService_exponential_of_invariant_affine_contact F Q P hinv hW μ p hp hp1
    hgeom f hf hfz hfin hF hsmall hFmean q hq hQ H (β + γ) hI hH⟩

private theorem continuousAdditiveOutput_absolutelyContinuous (F Q W : Measure ℝ≥0) [SFinite F]
    (hF : F ≪ continuousTimeMeasure)
    (hQ : (W.prod F).map (fun z : ℝ≥0 × ℝ≥0 => z.1 + z.2) = Q) :
    Q ≪ continuousTimeMeasure := by
  apply Measure.AbsolutelyContinuous.mk
  intro B hB hnull
  have hm : Measurable (fun z : ℝ≥0 × ℝ≥0 => z.1 + z.2) := measurable_fst.add measurable_snd
  rw [← hQ, Measure.map_apply hm hB, Measure.prod_apply (hm hB)]
  suffices h : ∀ w : ℝ≥0, F ((fun s => w + s) ⁻¹' B) = 0 from
    (lintegral_congr h).trans lintegral_zero
  intro w
  have hw : Measurable (fun s : ℝ≥0 => w + s) := measurable_const.add measurable_id
  have hmap : F.map (fun s => w + s) ≪ continuousTimeMeasure := by
    have h := hF.map hw
    rw [continuousTimeMeasure_map_add w] at h
    exact h.trans Measure.restrict_le_self.absolutelyContinuous
  have h := hmap hnull
  rwa [Measure.map_apply hw hB] at h

/-- The exact-block classification stated directly for absolutely
continuous normalized service with finite differential entropy. -/
theorem continuousExactBlocks_exponential (F Q : Measure ℝ≥0)
    [IsProbabilityMeasure F] [IsProbabilityMeasure Q]
    (hF : F ≪ continuousTimeMeasure)
    (hsmall : ∀ L : ℝ≥0, 0 < L → F (Iic L) ≠ 0)
    (hFmean : Integrable (fun t : ℝ≥0 => (t : ℝ)) F) (hQmean : Integrable (fun t : ℝ≥0 => (t : ℝ)) Q)
    (hmean : (∫ t : ℝ≥0, (t : ℝ) ∂F) < ∫ t : ℝ≥0, (t : ℝ) ∂Q)
    (hent : Integrable (fun t : ℝ≥0 => Real.log (F.rnDeriv continuousTimeMeasure t).toReal) F)
    (α : (n : ℕ) → ProbabilityMeasure (ContinuousBlock n))
    (ha : ∀ n, ∀ᵐ a ∂(α n : Measure (ContinuousBlock n)), continuousOrdered a)
    (hout : ∀ n, continuousOutput F (α n : Measure (ContinuousBlock n)) = continuousIidDepartures Q n)
    (A β : ℝ)
    (hKL : ∀ w : ℝ≥0, klDiv (continuousServiceTranslate F w) Q ≤ ENNReal.ofReal (A + β * w))
    (hC : ∀ᵐ w : ℝ≥0 ∂((α 1 : Measure (ContinuousBlock 1)).map (@continuousLast 1)),
      (klDiv (continuousServiceTranslate F w) Q).toReal = A + β * w) :
    ∃ γ : ℝ, 0 < γ ∧ 0 < β + γ ∧
      F = continuousTimeMeasure.withDensity (fun t : ℝ≥0 =>
        ENNReal.ofReal ((β + γ) * Real.exp (-(β + γ) * t))) := by
  let d := F.rnDeriv continuousTimeMeasure
  have hd : Measurable d := Measure.measurable_rnDeriv _ _
  let f (x : ℝ) := if 0 ≤ x ∧ d x.toNNReal ≠ ⊤ then d x.toNNReal else 0
  have hf : Measurable f := by
    have hg : Measurable (fun x : ℝ => d x.toNNReal) := hd.comp continuous_real_toNNReal.measurable
    exact hg.ite ((measurableSet_le measurable_const measurable_id).inter
      (measurableSet_eq_fun hg measurable_const).compl) measurable_const
  have hfz (x : ℝ) (hx : x < 0) : f x = 0 := by simp [f, not_le_of_gt hx]
  have hfin (x : ℝ) : f x ≠ ⊤ := by
    by_cases hx : 0 ≤ x ∧ d x.toNNReal ≠ ⊤
    · simpa only [f, if_pos hx] using hx.2
    · simp [f, hx]
  have he : d =ᵐ[continuousTimeMeasure] fun t : ℝ≥0 => f t := by
    have h := Measure.rnDeriv_ne_top F continuousTimeMeasure
    filter_upwards [h] with t ht
    change d t ≠ ⊤ at ht
    simp [f, ht]
  have hF' : F = continuousTimeMeasure.withDensity (fun t : ℝ≥0 => f t) :=
    (Measure.withDensity_rnDeriv_eq F continuousTimeMeasure hF).symm.trans (withDensity_congr_ae he)
  have hent' : Integrable (fun t : ℝ≥0 => Real.log (f t).toReal) F :=
    hent.congr ((hF.ae_eq he).mono (fun _ h => congrArg (fun x : ℝ≥0∞ => Real.log x.toReal) h))
  obtain ⟨P, hP, _, _, hinv⟩ := exists_regenerating_continuousSchedule F Q hsmall α ha hout
  have hQac := continuousAdditiveOutput_absolutelyContinuous F Q
    (P.map (fun a => a 0)) hF (continuousFirstArrival_add_service_law F Q P hinv)
  exact continuousExactBlocks_exponential_of_supporting_KL F Q f hf hfz hfin hF' hsmall
    (Q.rnDeriv continuousTimeMeasure) (Measure.measurable_rnDeriv _ _)
    (Measure.withDensity_rnDeriv_eq Q continuousTimeMeasure hQac).symm
    hFmean hQmean hmean hent' α ha hout A β hKL hC

private theorem continuousAdditiveInput_injective (F W V : Measure ℝ≥0)
    [IsProbabilityMeasure F] [IsFiniteMeasure W] [IsFiniteMeasure V]
    (hsmall : ∀ L : ℝ≥0, 0 < L → F (Iic L) ≠ 0)
    (he : (W.prod F).map (fun z : ℝ≥0 × ℝ≥0 => z.1 + z.2) =
      (V.prod F).map (fun z : ℝ≥0 × ℝ≥0 => z.1 + z.2)) :
    W = V := by
  have hW (n : ℕ) : W.restrict (Iio (n : ℝ≥0)) = V.restrict (Iio (n : ℝ≥0)) :=
    continuousLocalInversion W V F hsmall n (congrArg (fun μ => μ.restrict (Iio (n : ℝ≥0))) he)
  have hc : (⋃ n : ℕ, Iio (n : ℝ≥0)) = univ := by
    ext x
    simp only [mem_iUnion, mem_Iio, mem_univ, iff_true]
    exact exists_nat_gt x
  have h := (Measure.restrict_iUnion_congr (μ := W) (ν := V)
    (s := fun n : ℕ => Iio (n : ℝ≥0))).mpr hW
  simpa only [hc, Measure.restrict_univ] using h

/-- In the continuous model, vanishing divergence per packet from an
additive output law with the supporting KL contact forces exponential service. -/
theorem continuousService_exponential_of_per_packet_divergence (F Q W : Measure ℝ≥0)
    [IsProbabilityMeasure F] [IsProbabilityMeasure Q] [IsProbabilityMeasure W]
    (hF : F ≪ continuousTimeMeasure)
    (hsmall : ∀ L : ℝ≥0, 0 < L → F (Iic L) ≠ 0)
    (hFmean : Integrable (fun t : ℝ≥0 => (t : ℝ)) F) (hQmean : Integrable (fun t : ℝ≥0 => (t : ℝ)) Q)
    (hmean : (∫ t : ℝ≥0, (t : ℝ) ∂F) < ∫ t : ℝ≥0, (t : ℝ) ∂Q)
    (hent : Integrable (fun t : ℝ≥0 => Real.log (F.rnDeriv continuousTimeMeasure t).toReal) F)
    (hconv : (W.prod F).map (fun z : ℝ≥0 × ℝ≥0 => z.1 + z.2) = Q)
    (A β : ℝ)
    (hKL : ∀ w : ℝ≥0, klDiv (continuousServiceTranslate F w) Q ≤ ENNReal.ofReal (A + β * w))
    (hC : ∀ᵐ w : ℝ≥0 ∂W, (klDiv (continuousServiceTranslate F w) Q).toReal = A + β * w)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (μ : (j : ℕ) → ProbabilityMeasure (ContinuousBlock (N j)))
    (hμ : ∀ j, ∀ᵐ a ∂(μ j : Measure (ContinuousBlock (N j))), continuousOrdered a)
    (hdiv : Tendsto
      (fun j => klDiv (continuousOutput F (μ j : Measure (ContinuousBlock (N j))))
        (continuousIidDepartures Q (N j)) / ((N j : ℕ) : ℝ≥0∞)) atTop (𝓝 0)) :
    ∃ γ : ℝ, 0 < γ ∧ 0 < β + γ ∧
      F = continuousTimeMeasure.withDensity (fun t : ℝ≥0 =>
        ENNReal.ofReal ((β + γ) * Real.exp (-(β + γ) * t))) := by
  obtain ⟨α, ha, hout, _⟩ :=
    continuous_exact_blocks_of_per_packet_divergence F Q hsmall N hN μ hμ hdiv
  obtain ⟨P, hP, _, hpre, hinv⟩ := exists_regenerating_continuousSchedule F Q hsmall α ha hout
  let V := P.map (fun a : ContinuousSchedule => a 0)
  have hV : IsProbabilityMeasure V := FifoFeedback.probability_map (measurable_pi_apply 0).aemeasurable
  have hshape := continuousFirstArrival_add_service_law F Q P hinv
  have hWV : W = V := continuousAdditiveInput_injective F W V hsmall (hconv.trans hshape.symm)
  have hfirst := congrArg (Measure.map (@continuousLast 1)) (hpre 1)
  rw [Measure.map_map (measurable_continuousLast 1) (measurable_continuousPrefix 1)] at hfirst
  change V = _ at hfirst
  exact continuousExactBlocks_exponential F Q hF hsmall hFmean hQmean hmean hent α ha hout A β hKL
    ((hWV.trans hfirst) ▸ hC)

end FifoFeedback
