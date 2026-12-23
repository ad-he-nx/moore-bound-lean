module

public import FifoFeedback.ContinuousChannel

@[expose] public section


/-! # Coding with exactly independent continuous departure gaps -/

namespace FifoFeedback

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

noncomputable def continuousExtendedDensity (F : Measure ℝ≥0) (x : ℝ) : ℝ≥0∞ :=
  if 0 ≤ x then F.rnDeriv continuousTimeMeasure x.toNNReal else 0

theorem measurable_continuousExtendedDensity (F : Measure ℝ≥0) :
    Measurable (continuousExtendedDensity F) :=
  ((Measure.measurable_rnDeriv _ _).comp continuous_real_toNNReal.measurable).piecewise
    (measurableSet_le measurable_const measurable_id) measurable_const

theorem continuousExtendedDensity_neg (F : Measure ℝ≥0) {x : ℝ} (hx : x < 0) :
    continuousExtendedDensity F x = 0 := if_neg hx.not_ge

@[simp]
theorem continuousExtendedDensity_coe (F : Measure ℝ≥0) (x : ℝ≥0) :
    continuousExtendedDensity F x = F.rnDeriv continuousTimeMeasure x := by
  simp [continuousExtendedDensity, x.coe_nonneg]

private theorem continuousProductDensity_log_ae (P : Measure ℝ≥0) [IsProbabilityMeasure P]
    (hP : P ≪ continuousTimeMeasure) (n : ℕ) :
    let f := P.rnDeriv continuousTimeMeasure
    ∀ᵐ s ∂continuousServices P n, 0 < continuousProductDensity f s ∧
      continuousProductDensity f s ≠ ⊤ ∧
      Real.log (continuousProductDensity f s).toReal =
        continuousBlockSumOf (continuousLogDensity P) s := by
  let f := P.rnDeriv continuousTimeMeasure
  have hfm : Measurable f := Measure.measurable_rnDeriv _ _
  have hf : ∀ᵐ s ∂P, 0 < f s ∧ f s ≠ ⊤ :=
    (Measure.rnDeriv_pos hP).and (hP.ae_le (Measure.rnDeriv_ne_top _ _))
  induction n with
  | zero => exact ae_of_all _ (fun _ => by simp [continuousProductDensity, continuousBlockSumOf])
  | succ n ih =>
    change ∀ᵐ s : ContinuousBlock n × ℝ≥0 ∂(continuousServices P n).prod P,
      0 < @continuousProductDensity f (n + 1) s ∧
      @continuousProductDensity f (n + 1) s ≠ ⊤ ∧
      Real.log (@continuousProductDensity f (n + 1) s).toReal =
        @continuousBlockSumOf (continuousLogDensity P) (n + 1) s
    have hm : Measurable (fun s : ContinuousBlock (n + 1) => continuousProductDensity f s) :=
      measurable_continuousProductDensity hfm _
    rw [Measure.ae_prod_iff_ae_ae]
    · filter_upwards [ih] with a ⟨hp, ht, hl⟩
      filter_upwards [hf] with s ⟨hs, hst⟩
      change 0 < continuousProductDensity f a * f s ∧
        continuousProductDensity f a * f s ≠ ⊤ ∧
        Real.log (continuousProductDensity f a * f s).toReal =
          continuousBlockSumOf (continuousLogDensity P) a + continuousLogDensity P s
      refine ⟨ENNReal.mul_pos hp.ne' hs.ne', ENNReal.mul_ne_top ht hst, ?_⟩
      rw [ENNReal.toReal_mul, Real.log_mul (ENNReal.toReal_pos hp.ne' ht).ne'
        (ENNReal.toReal_pos hs.ne' hst).ne', hl]
      rfl
    · exact ((measurableSet_lt measurable_const hm).inter
        ((measurableSet_eq_fun hm measurable_const).compl.inter (measurableSet_eq_fun
          hm.ennreal_toReal.log
          (measurable_continuousBlockSumOf (measurable_continuousLogDensity P) _))))

private theorem real_threshold_of_log_density {p q : ℝ≥0∞} (hp : 0 < p) (hpt : p ≠ ⊤)
    (hq : 0 < q) (hqt : q ≠ ⊤) (u : ℝ)
    (h : Real.log q.toReal ≤ -u + Real.log p.toReal) :
    q ≤ ENNReal.ofReal (Real.exp (-u)) * p := by
  have hpos := ENNReal.toReal_pos hp.ne' hpt
  have hqpos := ENNReal.toReal_pos hq.ne' hqt
  apply (ENNReal.toReal_le_toReal hqt (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hpt)).mp
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  apply (Real.log_le_log_iff hqpos (mul_pos (Real.exp_pos _) hpos)).mp
  rwa [Real.log_mul (Real.exp_pos _).ne' hpos.ne', Real.log_exp]

/-- If the mixture over input words produces independent output gaps, only
the service and output marginal laws are needed for the decoding test. -/
theorem eventual_continuous_iid_output_packing
    {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]
    (F Q : Measure ℝ≥0) [IsProbabilityMeasure F] [IsProbabilityMeasure Q]
    (hF : ContinuousFiniteEntropy F) (hQ : ContinuousFiniteEntropy Q)
    (P : (n : ℕ) → Measure (X n)) [∀ n, IsProbabilityMeasure (P n)]
    (w : (n : ℕ) → X n → (i : ℕ) → ContinuousBlock i → ℝ≥0)
    (hw : ∀ n i, Measurable (fun z : X n × ContinuousBlock i => w n z.1 i z.2))
    (hout : ∀ n, ((P n).prod (continuousServices F n)).map
      (fun z : X n × ContinuousBlock n => continuousPolicyGaps (w n z.1) z.2) =
        continuousServices Q n)
    (G : (n : ℕ) → Set (X n)) (hGm : ∀ n, MeasurableSet (G n))
    {c ε : ℝ≥0∞} (hc : 0 < c) (hε : 0 < ε) (hG : ∀ᶠ n in atTop, c ≤ P n (G n))
    {r : ℝ} (hr : 0 < r) (hR : r < continuousEntropy Q - continuousEntropy F) :
    ∀ᶠ n in atTop, ∃ (M : ℕ) (word : Fin (M + 1) → X n)
      (decode : ContinuousBlock n → Fin (M + 1)), Measurable decode ∧ (∀ i, word i ∈ G n) ∧
      (∀ i, continuousPolicyLaw F (w n (word i)) n {y | decode y ≠ i} ≤ ε) ∧
      (n : ℝ) * r < Real.log ((M + 1 : ℕ) : ℝ) := by
  let f := continuousExtendedDensity F
  let q := Q.rnDeriv continuousTimeMeasure
  have hf : Measurable f := measurable_continuousExtendedDensity F
  have hq : Measurable q := Measure.measurable_rnDeriv _ _
  have hFd : F = continuousTimeMeasure.withDensity (fun t : ℝ≥0 => f t) := by
    simp only [f, continuousExtendedDensity_coe, Measure.withDensity_rnDeriv_eq _ _ hF.1]
  have hQd : ∀ n, continuousServices Q n =
      (continuousBlockVolume n).withDensity (continuousProductDensity q) :=
    continuousServices_withDensity hq (Measure.withDensity_rnDeriv_eq _ _ hQ.1).symm
  let τ := (r + (continuousEntropy Q - continuousEntropy F)) / 2
  have hτ : r < τ := by dsimp [τ]; linarith
  let δ := (continuousEntropy Q - continuousEntropy F - τ) / 3
  have hδ : 0 < δ := by dsimp [δ, τ]; linarith
  let g (n : ℕ) (z : X n × ContinuousBlock n) := continuousPolicyGaps (w n z.1) z.2
  have hgm (n : ℕ) : Measurable (g n) := measurable_continuousPolicyGaps (hw n) n
  let K (n : ℕ) := independentNoiseKernel (continuousServices F n) (hgm n)
  let a (n : ℕ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(n : ℝ) * τ))
  let T (n : ℕ) (x : X n) : Set (ContinuousBlock n) := {y |
    continuousProductDensity q y ≤ a n * continuousPolicyDensity f (w n x) y}
  have hTm (n : ℕ) : MeasurableSet {z : X n × ContinuousBlock n | z.2 ∈ T n z.1} :=
    measurableSet_le ((measurable_continuousProductDensity hq n).comp measurable_snd)
      (measurable_const.mul (measurable_continuousPolicyDensity hf (hw n) n))
  have hKout (n : ℕ) : (K n ∘ₘ P n) = continuousServices Q n :=
    (independentNoiseKernel_output (P n) (continuousServices F n) (hgm n)).trans (hout n)
  have hBd (n : ℕ) (x : X n) : (K n ∘ₘ P n) (T n x) ≤ a n := by
    let μ := continuousBlockVolume n
    let p := @continuousPolicyDensity f (w n x) n
    have hp : Measurable p := (measurable_continuousPolicyDensity hf (hw n) n).comp
      measurable_prodMk_left
    have hT : MeasurableSet (T n x) := measurable_prodMk_left (hTm n)
    have hwx (i : ℕ) : Measurable (w n x i) := (hw n i).comp measurable_prodMk_left
    have hn : (∫⁻ y, p y ∂μ) = 1 := by
      haveI := continuousPolicyLaw_probability F hwx n
      rw [← Measure.restrict_univ (μ := μ), ← withDensity_apply p MeasurableSet.univ,
        ← continuousPolicyLaw_withDensity F hf (fun _ ht => continuousExtendedDensity_neg F ht) hFd hwx n,
        measure_univ]
    rw [hKout, hQd, withDensity_apply _ hT]
    calc
      _ ≤ ∫⁻ y in T n x, a n * p y ∂μ :=
        lintegral_mono_ae ((ae_restrict_mem hT).mono fun _ hy => hy)
      _ ≤ _ := by
        refine (setLIntegral_le_lintegral _ _).trans ?_
        rw [lintegral_const_mul _ hp, hn, mul_one]
  let BF (n : ℕ) : Set (ContinuousBlock n) := {s | δ ≤
    |continuousBlockSumOf (continuousLogDensity F) s / (n : ℝ) + continuousEntropy F|}
  let BQ (n : ℕ) : Set (ContinuousBlock n) := {y | δ ≤
    |continuousBlockSumOf (continuousLogDensity Q) y / (n : ℝ) + continuousEntropy Q|}
  have hBFm (n : ℕ) : MeasurableSet (BF n) := measurableSet_le measurable_const
    (continuous_abs.measurable.comp (((measurable_continuousBlockSumOf
      (measurable_continuousLogDensity F) n).div_const _).add measurable_const))
  have hBQm (n : ℕ) : MeasurableSet (BQ n) := measurableSet_le measurable_const
    (continuous_abs.measurable.comp (((measurable_continuousBlockSumOf
      (measurable_continuousLogDensity Q) n).div_const _).add measurable_const))
  have htF : Tendsto (fun n => continuousServices F n (BF n)) atTop (𝓝 0) := by
    simpa only [BF, continuousEntropy, ← sub_eq_add_neg] using
      continuousServices_obs_bad_tendsto F (measurable_continuousLogDensity F) hF.2 hδ
  have htQ : Tendsto (fun n => continuousServices Q n (BQ n)) atTop (𝓝 0) := by
    simpa only [BQ, continuousEntropy, ← sub_eq_add_neg] using
      continuousServices_obs_bad_tendsto Q (measurable_continuousLogDensity Q) hQ.2 hδ
  have hlimit : Tendsto (fun n => ∫⁻ x, K n x (T n x)ᶜ ∂P n) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [zero_add] using htF.add htQ)
    · exact Eventually.of_forall (fun _ => zero_le)
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    let R := (P n).prod (continuousServices F n)
    let B : Set (X n × ContinuousBlock n) := {z | g n z ∉ T n z.1}
    have hB : MeasurableSet B := (measurable_fst.prodMk (hgm n)) (hTm n).compl
    have hEval : (∫⁻ x, K n x (T n x)ᶜ ∂P n) = R B := by
      rw [Measure.prod_apply hB]
      congr with x
      have hmx : Measurable (fun s : ContinuousBlock n => g n (x, s)) :=
        (hgm n).comp measurable_prodMk_left
      have hTx : MeasurableSet (T n x)ᶜ := measurable_prodMk_left (hTm n).compl
      rw [independentNoiseKernel_apply, Measure.map_apply hmx hTx]
      rfl
    have hFaux : ∀ᵐ z ∂R, let p := continuousProductDensity (fun t : ℝ≥0 => f t) z.2
      0 < p ∧ p ≠ ⊤ ∧ Real.log p.toReal = continuousBlockSumOf (continuousLogDensity F) z.2 := by
      have h := continuousProductDensity_log_ae F hF.1 n
      have hmap : R.map Prod.snd = continuousServices F n :=
        (measurePreserving_snd (μ := P n) (ν := continuousServices F n)).map_eq
      have h' := ae_of_ae_map measurable_snd.aemeasurable (hmap.symm ▸ h)
      simpa only [f, continuousExtendedDensity_coe, Function.comp_def] using h'
    have hy : ∀ᵐ z ∂R, let d := continuousProductDensity q (g n z)
      0 < d ∧ d ≠ ⊤ ∧ Real.log d.toReal = continuousBlockSumOf (continuousLogDensity Q) (g n z) := by
      have hh : ∀ᵐ y ∂R.map (g n), let d := continuousProductDensity q y
          0 < d ∧ d ≠ ⊤ ∧ Real.log d.toReal = continuousBlockSumOf (continuousLogDensity Q) y := by
        rw [show R.map (g n) = continuousServices Q n from hout n]
        exact continuousProductDensity_log_ae Q hQ.1 n
      exact ae_of_ae_map (hgm n).aemeasurable hh
    have hsub : ∀ᵐ z ∂R, z ∈ B → z ∈ Prod.snd ⁻¹' BF n ∪ g n ⁻¹' BQ n := by
      filter_upwards [hFaux, hy] with z hz hy hzB
      obtain ⟨hp, hpt, hlP⟩ := hz
      obtain ⟨hqpos, hqt, hlQ⟩ := hy
      by_contra hc
      have hBF : z.2 ∉ BF n := fun h => hc (Or.inl h)
      have hBQ : g n z ∉ BQ n := fun h => hc (Or.inr h)
      have hsF : |continuousBlockSumOf (continuousLogDensity F) z.2 / (n : ℝ) +
        continuousEntropy F| < δ := lt_of_not_ge hBF
      have hsQ : |continuousBlockSumOf (continuousLogDensity Q) (g n z) / (n : ℝ) +
        continuousEntropy Q| < δ := lt_of_not_ge hBQ
      have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn
      have hL := (abs_lt.mp hsF).1
      have hU := (abs_lt.mp hsQ).2
      have hlog : Real.log (continuousProductDensity q (g n z)).toReal ≤ -(n : ℝ) * τ +
          Real.log (continuousProductDensity (fun t : ℝ≥0 => f t) z.2).toReal := by
        rw [hlP, hlQ]
        have h1 := (lt_div_iff₀ hn0).mp (show -δ - continuousEntropy F <
          continuousBlockSumOf (continuousLogDensity F) z.2 / (n : ℝ) by linarith)
        have h2 := (div_lt_iff₀ hn0).mp (show
          continuousBlockSumOf (continuousLogDensity Q) (g n z) / (n : ℝ) <
            δ - continuousEntropy Q by linarith)
        have h3 : 0 ≤ (n : ℝ) * δ := mul_nonneg hn0.le hδ.le
        dsimp [δ] at h3 h1 h2
        nlinarith only [h1, h2, h3]
      apply hzB
      change continuousProductDensity q (g n z) ≤ a n * continuousPolicyDensity f (w n z.1) (g n z)
      rw [show g n z = continuousPolicyGaps (w n z.1) z.2 from rfl, continuousPolicyDensity_on_path]
      simpa only [g, a, neg_mul] using
        real_threshold_of_log_density hp hpt hqpos hqt ((n : ℝ) * τ) (by simpa only [neg_mul] using hlog)
    rw [hEval]
    refine (measure_mono_ae hsub).trans ((measure_union_le _ _).trans ?_)
    rw [← Measure.map_apply measurable_snd (hBFm n), ← Measure.map_apply (hgm n) (hBQm n),
      show R.map (g n) = continuousServices Q n from hout n]
    simp [R]
  exact eventual_measurable_packing P K G hGm T hTm hc hε hG hr hτ hBd hlimit

end FifoFeedback
