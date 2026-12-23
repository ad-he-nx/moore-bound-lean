module

public import FifoFeedback.ContinuousSparseTests

@[expose] public section


/-! # Operational codes at arbitrarily large rates from infinite additive information -/

namespace FifoFeedback

open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open scoped ENNReal NNReal Topology ProbabilityTheory

theorem continuousSparse_centered_bad_tendsto (U F : Measure ℝ≥0)
    [IsProbabilityMeasure U] [IsProbabilityMeasure F]
    (L : ℝ≥0) {g : ℝ≥0 × ℝ≥0 → ℝ} (hg : Measurable g) {C : ℝ}
    (hC : 0 ≤ C) (hb : ∀ z, |g z| ≤ C)
    (hmean : (∫ z : ℝ≥0 × ℝ≥0, g (z.1, z.1 + z.2) ∂U.prod F) = 0) :
    Tendsto (fun n => continuousSparseJoint U F n {z | (n : ℝ) ≤
      |continuousSparseDecodeScore L g z.1 (continuousSparseProduce L z.1 z.2)|}) atTop (𝓝 0) := by
  have ht := (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp
    (tendsto_const_div_atTop_nhds_zero_nat (C ^ 2))
  simp only [ENNReal.ofReal_zero, Function.comp_def] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · exact Eventually.of_forall (fun _ => zero_le)
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  let J := continuousSparseJoint U F n
  let f (z : ContinuousBlock n × ContinuousBlock n) :=
    continuousSparseDecodeScore L g z.1 (continuousSparseProduce L z.1 z.2)
  have hf : Measurable f := (measurable_continuousSparseDecodeScore L hg n).comp
    (measurable_fst.prodMk (measurable_continuousSparseProduce L n))
  have hs : ∀ z, ‖f z ^ 2‖ ≤ ((n : ℝ) * C) ^ 2 := by
    intro z
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (continuousSparseDecodeScore_abs L g hC hb z.1 (continuousSparseProduce L z.1 z.2)) _
  have hi : Integrable (fun z => f z ^ 2) J :=
    Integrable.of_bound (hf.pow_const (2 : ℕ)).aestronglyMeasurable _ (ae_of_all _ hs)
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn
  let t := ENNReal.ofReal ((n : ℝ) ^ 2)
  have ht0 : 0 < t := ENNReal.ofReal_pos.mpr (pow_pos hn0 _)
  have htest : {z | (n : ℝ) ≤ |f z|} = {z | t ≤ ENNReal.ofReal (f z ^ 2)} := by
    ext z
    simp only [mem_ofPred_eq, t, ENNReal.ofReal_le_ofReal_iff (sq_nonneg _), ← sq_abs (f z)]
    exact (sq_le_sq₀ hn0.le (abs_nonneg _)).symm
  have hm := mul_meas_ge_le_lintegral (μ := J) (hf.pow_const (2 : ℕ)).ennreal_ofReal t
  rw [← htest, ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun _ => sq_nonneg _))] at hm
  apply (ENNReal.mul_le_mul_iff_right ht0.ne' ENNReal.ofReal_ne_top).mp
  refine hm.trans ((ENNReal.ofReal_le_ofReal (continuousSparse_centered_secondMoment U F L hg hC hb hmean n)).trans_eq ?_)
  rw [← ENNReal.ofReal_mul (sq_nonneg _)]
  congr 1
  field_simp [hn0.ne']

theorem eventual_continuous_sparse_codes (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hFm : continuousMean F ≠ ⊤) (hF : ¬ ContinuousFiniteEntropy F)
    (L : ℝ≥0) (hL : 2 * (continuousMean F).toReal + 1 < (L : ℝ))
    {r : ℝ} (hr : 0 < r) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ (M : ℕ) (a : Fin (M + 1) → ContinuousBlock n)
      (decode : ContinuousBlock n → Fin (M + 1)), Measurable decode ∧
      (∀ u, continuousOrdered (a u)) ∧
      (∀ u, continuousScheduleMean F (a u) ≤
        ENNReal.ofReal ((n : ℝ) * ((L : ℝ) + (continuousMean F).toReal) + 1)) ∧
      (∀ u, continuousServices F n {s | decode (continuousDeparture (a u) s) ≠ u} ≤ ε) ∧
      (n : ℝ) * r < Real.log ((M + 1 : ℕ) : ℝ) := by
  let U := continuousUniform 1
  letI : IsProbabilityMeasure U := continuousUniform_isProbabilityMeasure 1 zero_lt_one
  let J := continuousAdditiveJoint U F
  let Q := continuousAdditiveOutput U F
  let τ := r + 1
  have hτ : r < τ := by dsimp [τ]; linarith
  have hR : 0 ≤ 2 * (τ + 1) := by dsimp [τ]; linarith
  have hI : ENNReal.ofReal (2 * (τ + 1)) < klDiv J (U.prod Q) := by
    change _ < continuousAdditiveInformation U F
    rw [continuousUniform_additiveInformation_eq_top F hFm hF]
    exact ENNReal.ofReal_lt_top
  obtain ⟨g, hg, ⟨C, hC⟩, hR', hE⟩ := exists_bounded_channel_score J U Q
    (continuousAdditiveJoint_fst U F) hR hI
  let μ := ∫ z, g z ∂J
  have hμ : 2 * (τ + 1) < μ := hR'
  have hμ0 : 0 < μ := hR.trans_lt hμ
  let g₀ (z : ℝ≥0 × ℝ≥0) := g z - μ
  have hg₀ : Measurable g₀ := hg.sub measurable_const
  have hC0 : 0 ≤ C := (abs_nonneg (g (0, 0))).trans (hC (0, 0))
  have hb₀ : ∀ z, |g₀ z| ≤ C + μ := fun z =>
    (abs_sub _ _).trans (by rw [abs_of_pos hμ0]; exact add_le_add (hC z) le_rfl)
  have hcenter : (∫ z : ℝ≥0 × ℝ≥0, g₀ (z.1, z.1 + z.2) ∂U.prod F) = 0 := by
    let h (z : ℝ≥0 × ℝ≥0) := (z.1, z.1 + z.2)
    have hh : Measurable h := measurable_fst.prodMk (measurable_fst.add measurable_snd)
    have hJ : J = (U.prod F).map h := by
      rw [show J = U ⊗ₘ continuousTranslateKernel F measurable_id from rfl, continuousTranslate_compProd]
      rfl
    change (∫ z, g₀ (h z) ∂U.prod F) = 0
    rw [← integral_map hh.aemeasurable hg₀.aestronglyMeasurable, ← hJ]
    have hi := Integrable.of_bound (μ := J) hg.aestronglyMeasurable C
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hC z)
    rw [show g₀ = (fun z => g z - μ) from rfl, integral_sub hi (integrable_const _),
      integral_const, probReal_univ, one_smul]
    exact sub_self _
  let P (n : ℕ) := continuousServices U n
  let S (n : ℕ) := continuousServices F n
  let y (n : ℕ) (z : ContinuousBlock n × ContinuousBlock n) := continuousSparseProduce L z.1 z.2
  let K (n : ℕ) := independentNoiseKernel (S n) (measurable_continuousSparseProduce L n)
  let G (n : ℕ) : Set (ContinuousBlock n) := {w | continuousOffsetsBounded w}
  let T (n : ℕ) (w : ContinuousBlock n) : Set (ContinuousBlock n) :=
    {d | (n : ℝ) * τ ≤ continuousSparseDecodeScore L g w d}
  have hTm (n : ℕ) : MeasurableSet {z : ContinuousBlock n × ContinuousBlock n | z.2 ∈ T n z.1} :=
    measurableSet_le measurable_const (measurable_continuousSparseDecodeScore L hg n)
  have hBound (n : ℕ) (x : ContinuousBlock n) :
      (K n ∘ₘ P n) (T n x) ≤ ENNReal.ofReal (Real.exp (-(n : ℝ) * τ)) := by
    have ht : Measurable (continuousSparseDecodeScore L g x) :=
      (measurable_continuousSparseDecodeScore L hg n).comp measurable_prodMk_left
    rw [neg_mul]
    refine threshold_measure_le_of_exponential_test (K n ∘ₘ P n) ht ?_
    rw [show (K n ∘ₘ P n) = (continuousSparseJoint U F n).map (y n) from
        independentNoiseKernel_output (P n) (S n) (measurable_continuousSparseProduce L n),
      lintegral_map ht.exp.ennreal_ofReal (measurable_continuousSparseProduce L n)]
    exact (continuousSparse_false_test U F L hg hE n x).le
  let m := (continuousMean F).toReal
  let δ := (((L : ℝ) - 1) / 2 - m) / 2
  have hδ : 0 < δ := by dsimp [δ, m]; linarith only [hL]
  have hL' : 1 ≤ L := by
    have H : (1 : ℝ) ≤ (L : ℝ) := by linarith only [hL, ENNReal.toReal_nonneg (a := continuousMean F)]
    exact_mod_cast H
  let B (n : ℕ) : Set (ContinuousBlock n) := {s | δ ≤ |(continuousServiceSum s : ℝ) / (n : ℝ) - m|}
  let D (n : ℕ) : Set (ContinuousBlock n × ContinuousBlock n) :=
    {z | (n : ℝ) ≤ |continuousSparseDecodeScore L g₀ z.1 (y n z)|}
  have hBm (n : ℕ) : MeasurableSet (B n) := measurableSet_le measurable_const
    (continuous_abs.measurable.comp ((((NNReal.continuous_coe.measurable).comp
      (ContinuousCode.measurable_continuousServiceSum n)).div_const _).sub measurable_const))
  have htB : Tendsto (fun n => S n (B n)) atTop (𝓝 0) := by
    simpa only [S, B, m, continuousMean_toReal, continuousBlockSumOf_time] using
      continuousServices_obs_bad_tendsto F NNReal.continuous_coe.measurable
        (integrable_of_continuousMean_ne_top F hFm) hδ
  have htD : Tendsto (fun n => continuousSparseJoint U F n (D n)) atTop (𝓝 0) :=
    continuousSparse_centered_bad_tendsto U F L hg₀ (add_nonneg hC0 hμ0.le) hb₀ hcenter
  have hlimit : Tendsto (fun n => ∫⁻ w, K n w (T n w)ᶜ ∂P n) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using htB.add htD)
    · exact Eventually.of_forall (fun _ => zero_le)
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    let H := continuousSparseJoint U F n
    let A : Set (ContinuousBlock n × ContinuousBlock n) := {z | y n z ∉ T n z.1}
    have hAm : MeasurableSet A :=
      (measurable_fst.prodMk (measurable_continuousSparseProduce L n)) (hTm n).compl
    have hEval : (∫⁻ w, K n w (T n w)ᶜ ∂P n) = H A := by
      change _ = ((P n).prod (S n)) A
      rw [Measure.prod_apply hAm]
      congr with x
      have hyx : Measurable (fun s : ContinuousBlock n => y n (x, s)) :=
        (measurable_continuousSparseProduce L n).comp measurable_prodMk_left
      have hTx : MeasurableSet (T n x)ᶜ := measurable_prodMk_left (hTm n).compl
      rw [independentNoiseKernel_apply, Measure.map_apply hyx hTx]
      rfl
    have hord : ∀ᵐ z : ContinuousBlock n × ContinuousBlock n ∂H, continuousOffsetsBounded z.1 := by
      have Hm : MeasurableSet {z : ContinuousBlock n × ContinuousBlock n | continuousOffsetsBounded z.1} :=
        measurable_fst (measurableSet_continuousOffsetsBounded n)
      change ∀ᵐ z ∂(P n).prod (S n), continuousOffsetsBounded z.1
      rw [Measure.ae_prod_iff_ae_ae Hm]
      exact (continuousUniform_offsetsBounded n).mono fun _ hz => ae_of_all _ (fun _ => hz)
    have hsub : ∀ᵐ z ∂H, z ∈ A → z ∈ Prod.snd ⁻¹' B n ∪ D n := by
      filter_upwards [hord] with z hz hzA
      by_contra! hout
      have hBn : z.2 ∉ B n := fun h => hout (Or.inl h)
      have hDn : z ∉ D n := fun h => hout (Or.inr h)
      have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn
      have hF' : (continuousServiceSum z.2 : ℝ) < (n : ℝ) * (((L : ℝ) - 1) / 2) := by
        change ¬ δ ≤ |(continuousServiceSum z.2 : ℝ) / (n : ℝ) - m| at hBn
        have h := (abs_lt.mp (lt_of_not_ge hBn)).2
        have hs := (div_lt_iff₀ hn0).mp (show (continuousServiceSum z.2 : ℝ) / n < m + δ by linarith)
        have hd : m + δ < ((L : ℝ) - 1) / 2 := by dsimp [δ] at *; linarith only [hδ]
        exact hs.trans (by simpa only [mul_comm] using mul_lt_mul_of_pos_right hd hn0)
      have hU := continuousSparse_unusable_bound L hL' z.1 z.2 hz
      have hLv : 0 < (L : ℝ) - 1 := by linarith only [hL, ENNReal.toReal_nonneg (a := continuousMean F)]
      have hUs : (n : ℝ) / 2 < continuousSparseUsable L (y n z) := by
        by_contra! hc
        have H' := mul_le_mul_of_nonneg_left (show (n : ℝ) / 2 ≤ n - continuousSparseUsable L (y n z)
          by linarith) hLv.le
        change ((L : ℝ) - 1) * ((n : ℝ) - continuousSparseUsable L (y n z)) ≤ _ at hU
        nlinarith only [H', hF', hU]
      change ¬ (n : ℝ) ≤ |continuousSparseDecodeScore L g₀ z.1 (y n z)| at hDn
      have hctr := (abs_lt.mp (lt_of_not_ge hDn)).1
      have hpos := mul_lt_mul_of_pos_left hUs hμ0
      have htarget := mul_lt_mul_of_pos_right hμ hn0
      apply hzA
      change (n : ℝ) * τ ≤ continuousSparseDecodeScore L g z.1 (y n z)
      rw [continuousSparseDecodeScore_center L g μ]
      change _ ≤ continuousSparseDecodeScore L g₀ z.1 (y n z) + μ * continuousSparseUsable L (y n z)
      nlinarith only [hctr, hpos, htarget]
    rw [hEval]
    refine (measure_mono_ae hsub).trans ((measure_union_le _ _).trans ?_)
    have hproj : H.map Prod.snd = S n := (measurePreserving_snd (μ := P n) (ν := S n)).map_eq
    rw [← Measure.map_apply measurable_snd (hBm n), hproj]
  have hG : ∀ᶠ n in atTop, (1 : ℝ≥0∞) ≤ P n (G n) := by
    apply Eventually.of_forall
    intro n
    have h0 : P n (G n)ᶜ = 0 := ae_iff.mp (continuousUniform_offsetsBounded n)
    have hGm := measurableSet_continuousOffsetsBounded n
    have h := measure_add_measure_compl (μ := P n) hGm
    rw [h0, add_zero, measure_univ] at h
    exact h.ge
  have hp := eventual_measurable_packing P K G measurableSet_continuousOffsetsBounded T hTm
    zero_lt_one hε hG hr hτ hBound hlimit
  filter_upwards [hp] with n hn
  obtain ⟨N, word, decode, hd, hw, he, hrate⟩ := hn
  let a (u : Fin (N + 1)) := continuousSparseArrivals L (word u)
  refine ⟨N, a, decode, hd, fun u => continuousSparseArrivals_ordered L hL' (word u) (hw u), ?_, ?_, hrate⟩
  · intro u
    unfold continuousScheduleMean
    refine (lintegral_mono fun s => ENNReal.coe_le_coe.mpr
      ((continuousLast_departure_le_arrival_add_serviceSum (a u) s
        (continuousSparseArrivals_ordered L hL' (word u) (hw u))).trans
        (add_le_add (continuousSparseArrivals_last L (word u) (hw u)) le_rfl))).trans ?_
    simp only [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_natCast, ENNReal.coe_one]
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      continuousServices_mean_sum F n]
    change (n : ℝ≥0∞) * (L : ℝ≥0∞) + 1 + (n : ℝ≥0∞) * continuousMean F ≤
      ENNReal.ofReal ((n : ℝ) * ((L : ℝ) + m) + 1)
    have hm0 : 0 ≤ m := ENNReal.toReal_nonneg
    rw [show (n : ℝ) * ((L : ℝ) + m) + 1 = ((n : ℝ) * (L : ℝ) + 1) + (n : ℝ) * m by ring,
      ENNReal.ofReal_add (by positivity) (mul_nonneg (Nat.cast_nonneg n) hm0),
      ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_one,
      ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_mul (Nat.cast_nonneg n),
      ENNReal.ofReal_natCast, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_toReal hFm]
  · intro u
    have hh := he u
    have hme : MeasurableSet {d : ContinuousBlock n | decode d ≠ u} :=
      (measurableSet_eq_fun hd measurable_const).compl
    have hy : Measurable (fun s : ContinuousBlock n => continuousSparseProduce L (word u) s) :=
      (measurable_continuousSparseProduce L n).comp measurable_prodMk_left
    rw [independentNoiseKernel_apply, Measure.map_apply hy hme] at hh
    exact hh

end FifoFeedback
