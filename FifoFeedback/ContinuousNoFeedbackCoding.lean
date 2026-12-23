module

public import FifoFeedback.MapProbability

public import FifoFeedback.ContinuousBurke

@[expose] public section


/-! # No-feedback coding from exact independent departure gaps -/

namespace FifoFeedback

open MeasureTheory InformationTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

def continuousScheduleCode {n M : ℕ} (word : Fin (M + 1) → ContinuousBlock n)
    (decode : ContinuousBlock n → Fin (M + 1)) (hd : Measurable decode) :
    ContinuousCode n M where
  encode := fun i u _ => continuousExtendBlock (word u) i
  measurable_encode := fun _ _ => measurable_const
  decode := decode
  measurable_decode := hd

theorem continuousScheduleCode_permitted {n M : ℕ} (word : Fin (M + 1) → ContinuousBlock n)
    (decode : ContinuousBlock n → Fin (M + 1)) (hd : Measurable decode) :
    (continuousScheduleCode word decode hd).permitted .none :=
  fun _ _ _ _ _ => rfl

theorem continuousScheduleCode_arrivals {n M : ℕ} (word : Fin (M + 1) → ContinuousBlock n)
    (decode : ContinuousBlock n → Fin (M + 1)) (hd : Measurable decode)
    (u : Fin (M + 1)) (i : ℕ) :
    (continuousScheduleCode word decode hd).arrivals u i =
      continuousPrefix (continuousExtendBlock (word u)) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change ((continuousScheduleCode word decode hd).arrivals u i, _) =
      (continuousPrefix (continuousExtendBlock (word u)) i, _)
    rw [ih]
    rfl

theorem continuousScheduleCode_runArrivals {n M : ℕ} (word : Fin (M + 1) → ContinuousBlock n)
    (decode : ContinuousBlock n → Fin (M + 1)) (hd : Measurable decode)
    (u : Fin (M + 1)) (s : ContinuousBlock n) :
    continuousRunArrivals (continuousScheduleCode word decode hd).encode u n s = word u := by
  rw [ContinuousCode.continuousRunArrivals_of_permitted _ (continuousScheduleCode_permitted word decode hd)
    u n le_rfl, continuousScheduleCode_arrivals, continuousPrefix_extend]

theorem continuousScheduleCode_run {n M : ℕ} (word : Fin (M + 1) → ContinuousBlock n)
    (decode : ContinuousBlock n → Fin (M + 1)) (hd : Measurable decode)
    (u : Fin (M + 1)) (s : ContinuousBlock n) :
    continuousRun (continuousScheduleCode word decode hd).encode u n s =
      continuousDeparture (word u) s := by
  rw [continuousRun_eq_departure, continuousScheduleCode_runArrivals]

def continuousSchedulePolicy {n : ℕ} (a : ContinuousBlock n) (i : ℕ)
    (y : ContinuousBlock i) : ℝ≥0 :=
  continuousExtendBlock a i - continuousLast (continuousSums y)

theorem measurable_continuousSchedulePolicy (n i : ℕ) :
    Measurable (fun z : ContinuousBlock n × ContinuousBlock i => continuousSchedulePolicy z.1 i z.2) :=
  ((measurable_continuousExtendBlock n i).comp measurable_fst).sub
    ((measurable_continuousLast i).comp ((measurable_continuousSums i).comp measurable_snd))

theorem continuousSchedulePolicy_gaps {n : ℕ} (a s : ContinuousBlock n) :
    continuousPolicyGaps (continuousSchedulePolicy a) s = continuousGaps (continuousDeparture a s) := by
  let word : Fin (0 + 1) → ContinuousBlock n := fun _ => a
  let decode : ContinuousBlock n → Fin (0 + 1) := fun _ => 0
  let c := continuousScheduleCode word decode measurable_const
  have hp := continuousRun_gaps_eq_policy c.encode (0 : Fin (0 + 1)) n s
  rw [continuousScheduleCode_run] at hp
  exact hp.symm

noncomputable def continuousScheduleMean (F : Measure ℝ≥0) {n : ℕ} (a : ContinuousBlock n) : ℝ≥0∞ :=
  ∫⁻ s, (continuousLast (continuousDeparture a s) : ℝ≥0∞) ∂continuousServices F n

theorem measurable_continuousScheduleMean (F : Measure ℝ≥0) [IsProbabilityMeasure F] (n : ℕ) :
    Measurable (continuousScheduleMean F (n := n)) := by
  unfold continuousScheduleMean
  exact Measurable.lintegral_prod_right
    (measurable_coe_nnreal_ennreal.comp ((measurable_continuousLast n).comp (measurable_continuousDeparture n)))

theorem continuousScheduleMean_average (F Q : Measure ℝ≥0) [IsProbabilityMeasure F]
    [IsProbabilityMeasure Q] {n : ℕ} (P : Measure (ContinuousBlock n))
    [IsProbabilityMeasure P] (hP : continuousOutput F P = continuousIidDepartures Q n) :
    (∫⁻ a, continuousScheduleMean F a ∂P) = n * continuousMean Q := by
  have hm : Measurable (fun d : ContinuousBlock n => (continuousLast d : ℝ≥0∞)) :=
    measurable_coe_nnreal_ennreal.comp (measurable_continuousLast n)
  change (∫⁻ a, ∫⁻ s, (continuousLast (continuousDeparture a s) : ℝ≥0∞)
      ∂continuousServices F n ∂P) = _
  have hm' : Measurable (fun z : ContinuousBlock n × ContinuousBlock n =>
      (continuousLast (continuousDeparture z.1 z.2) : ℝ≥0∞)) :=
    hm.comp (measurable_continuousDeparture n)
  rw [← lintegral_prod _ hm'.aemeasurable]
  change (∫⁻ z, (continuousLast (continuousDeparture z.1 z.2) : ℝ≥0∞) ∂P.prod (continuousServices F n)) = _
  change (∫⁻ z, (fun d : ContinuousBlock n => (continuousLast d : ℝ≥0∞))
    (Function.uncurry continuousDeparture z) ∂P.prod (continuousServices F n)) = _
  rw [← lintegral_map hm (measurable_continuousDeparture n)]
  change (∫⁻ d, (continuousLast d : ℝ≥0∞) ∂continuousOutput F P) = _
  rw [hP, continuousIidDepartures, lintegral_map hm (measurable_continuousSums n)]
  simpa only [ContinuousCode.continuousLast_sums] using continuousServices_mean_sum Q n

/-- The mean time bound leaves a positive fraction of schedules admissible,
and the independent departure law supplies the information-density test. -/
theorem eventual_continuous_noFeedback_codes (F Q : Measure ℝ≥0)
    [IsProbabilityMeasure F] [IsProbabilityMeasure Q]
    (hF : ContinuousFiniteEntropy F) (hQ : ContinuousFiniteEntropy Q)
    (hQm : continuousMean Q ≠ ⊤)
    (P : (n : ℕ) → Measure (ContinuousBlock n)) [∀ n, IsProbabilityMeasure (P n)]
    (hord : ∀ n, ∀ᵐ a ∂P n, continuousOrdered a)
    (hout : ∀ n, continuousOutput F (P n) = continuousIidDepartures Q n)
    {rate r : ℝ} (hrate : 0 < rate) (hr : 0 < r)
    (hm : (continuousMean Q).toReal < 1 / rate) (hR : r < continuousEntropy Q - continuousEntropy F)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ (M : ℕ) (c : ContinuousCode n M),
      c.Meets F .none (n / rate) ε ∧ (n : ℝ) * r < Real.log ((M + 1 : ℕ) : ℝ) := by
  let G (n : ℕ) : Set (ContinuousBlock n) :=
    {a | continuousOrdered a ∧ continuousScheduleMean F a ≤ ENNReal.ofReal (n / rate)}
  have hGm (n : ℕ) : MeasurableSet (G n) := (measurableSet_continuousOrdered n).inter
    (measurableSet_le (measurable_continuousScheduleMean F n) measurable_const)
  let p := ENNReal.ofReal (rate * (continuousMean Q).toReal)
  have hp : p < 1 := by
    apply (ENNReal.ofReal_lt_iff_lt_toReal (mul_nonneg hrate.le ENNReal.toReal_nonneg) (by simp)).mpr
    simpa only [ENNReal.toReal_one, mul_comm rate] using (lt_div_iff₀ hrate).mp hm
  have hG : ∀ᶠ n in atTop, 1 - p ≤ P n (G n) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    let t := ENNReal.ofReal (n / rate)
    have ht : 0 < t := ENNReal.ofReal_pos.mpr (div_pos (by exact_mod_cast hn) hrate)
    let B : Set (ContinuousBlock n) := {a | continuousScheduleMean F a ≤ t}
    have hBm : MeasurableSet B := measurableSet_le (measurable_continuousScheduleMean F n) measurable_const
    have he : P n (G n) = P n B := by
      apply measure_congr
      filter_upwards [hord n] with a ha
      exact propext ⟨And.right, fun h => ⟨ha, h⟩⟩
    have hmark := mul_meas_ge_le_lintegral (μ := P n) (measurable_continuousScheduleMean F n) t
    rw [continuousScheduleMean_average F Q (P n) (hout n)] at hmark
    have hsub : Bᶜ ⊆ {a | t ≤ continuousScheduleMean F a} := by
      intro a ha
      exact le_of_lt (lt_of_not_ge (show ¬ continuousScheduleMean F a ≤ t from ha))
    have hb : t * P n Bᶜ ≤ t * p := by
      refine (mul_le_mul' le_rfl (measure_mono hsub)).trans (hmark.trans_eq ?_)
      rw [show t * p = ENNReal.ofReal ((n / rate) * (rate * (continuousMean Q).toReal)) from
        (ENNReal.ofReal_mul (div_nonneg (Nat.cast_nonneg n) hrate.le)).symm]
      rw [show (n / rate : ℝ) * (rate * (continuousMean Q).toReal) =
        n * (continuousMean Q).toReal by field_simp [hrate.ne']]
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast, ENNReal.ofReal_toReal hQm]
    have hb' := (ENNReal.mul_le_mul_iff_right ht.ne' ENNReal.ofReal_ne_top).mp hb
    rw [he]
    have hc := measure_compl (μ := P n) hBm.compl (measure_ne_top _ _)
    rw [compl_compl, measure_univ] at hc
    rw [hc]
    exact tsub_le_tsub_left hb' 1
  have hgap (n : ℕ) : ((P n).prod (continuousServices F n)).map
      (fun z : ContinuousBlock n × ContinuousBlock n => continuousPolicyGaps (continuousSchedulePolicy z.1) z.2) =
        continuousServices Q n := by
    simp_rw [continuousSchedulePolicy_gaps]
    change ((P n).prod (continuousServices F n)).map
      (continuousGaps ∘ Function.uncurry continuousDeparture) = _
    rw [← Measure.map_map (measurable_continuousGaps n) (measurable_continuousDeparture n)]
    change (continuousOutput F (P n)).map continuousGaps = _
    rw [hout, continuousIidDepartures, Measure.map_map (measurable_continuousGaps n)
      (measurable_continuousSums n)]
    simp only [Function.comp_def, continuousGaps_sums, Measure.map_id']
  have h := eventual_continuous_iid_output_packing F Q hF hQ P
    (fun _ => continuousSchedulePolicy) measurable_continuousSchedulePolicy hgap
    G hGm (tsub_pos_of_lt hp) hε hG hr hR
  filter_upwards [h] with n hn
  obtain ⟨M, word, decode, hd, hword, herr, hrate'⟩ := hn
  let c := continuousScheduleCode word (decode ∘ continuousGaps) (hd.comp (measurable_continuousGaps n))
  refine ⟨M, c, ?_, hrate'⟩
  apply c.meets_of_conditional F (fb := .none) (continuousScheduleCode_permitted _ _ _)
  · intro u
    exact ae_of_all _ fun s => (continuousScheduleCode_runArrivals word _ _ u s).symm ▸ (hword u).1
  · intro u
    change (∫⁻ s, (continuousLast (continuousRun c.encode u n s) : ℝ≥0∞) ∂continuousServices F n) ≤ _
    simp_rw [show ∀ s, continuousRun c.encode u n s = continuousDeparture (word u) s from
      continuousScheduleCode_run word _ _ u]
    exact (hword u).2
  · intro u
    have H := herr u
    have hm : MeasurableSet {y : ContinuousBlock n | decode y ≠ u} :=
      (measurableSet_eq_fun hd measurable_const).compl
    have hx (i : ℕ) : Measurable (continuousSchedulePolicy (word u) i) :=
      (measurable_continuousSchedulePolicy n i).comp measurable_prodMk_left
    rw [continuousPolicyLaw, Measure.map_apply (measurable_continuousPolicyGaps_fixed hx n) hm] at H
    change continuousServices F n {s | decode (continuousGaps (continuousRun c.encode u n s)) ≠ u} ≤ _
    simp_rw [show ∀ s, continuousRun c.encode u n s = continuousDeparture (word u) s from
      continuousScheduleCode_run word _ _ u]
    simpa only [Set.preimage, Set.mem_ofPred_eq, continuousSchedulePolicy_gaps] using H

def continuousInflateArrivals (b : ℝ≥0) : {n : ℕ} → ContinuousBlock n → ContinuousBlock n
  | 0, _ => ()
  | n + 1, a => (continuousInflateArrivals b a.1, a.2 + (n : ℝ≥0) * b)

theorem measurable_continuousInflateArrivals (b : ℝ≥0) (n : ℕ) :
    Measurable (@continuousInflateArrivals b n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact (ih.comp measurable_fst).prodMk (measurable_snd.add measurable_const)

theorem continuousInflateArrivals_ordered (b : ℝ≥0) {n : ℕ} (a : ContinuousBlock n)
    (h : continuousOrdered a) : continuousOrdered (continuousInflateArrivals b a) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine ⟨ih a.1 h.1, ?_⟩
    cases n with
    | zero => exact zero_le
    | succ k =>
      exact add_le_add h.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast k.le_succ) zero_le)

theorem continuousNormalizeArrivals_inflate (b : ℝ≥0) {n : ℕ} (a : ContinuousBlock n)
    (ha : continuousOrdered a) : continuousNormalizeArrivals b (continuousInflateArrivals b a) = a := by
  induction n with
  | zero => cases a; rfl
  | succ n ih =>
    change (continuousNormalizeArrivals b (continuousInflateArrivals b a.1),
      max (continuousLast (continuousNormalizeArrivals b (continuousInflateArrivals b a.1)))
        (a.2 + (n : ℝ≥0) * b - (n : ℝ≥0) * b)) = a
    rw [ih a.1 ha.1, add_tsub_cancel_right, max_eq_right ha.2]

theorem continuousOutput_inflate (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (b : ℝ≥0) {n : ℕ} (P : Measure (ContinuousBlock n)) [IsProbabilityMeasure P]
    (hP : ∀ᵐ a ∂P, continuousOrdered a) :
    continuousOutput (continuousServiceTranslate F b) (P.map (continuousInflateArrivals b)) =
      (continuousOutput F P).map (continuousInflateDepartures b) := by
  have ht : Measurable (fun t : ℝ≥0 => b + t) := measurable_const.add measurable_id
  have hm := measurable_continuousMapBlock ht n
  have ha := measurable_continuousInflateArrivals b n
  have hd := measurable_continuousDeparture n
  change ((P.map (continuousInflateArrivals b)).prod
    (continuousServices (F.map (fun t => b + t)) n)).map (Function.uncurry continuousDeparture) = _
  rw [← continuousServices_map F ht n, Measure.map_prod_map P _ ha hm,
    Measure.map_map hd (ha.prodMap hm)]
  unfold continuousOutput
  rw [Measure.map_map (measurable_continuousInflateDepartures b n) hd]
  apply Measure.map_congr
  have h : ∀ᵐ z : ContinuousBlock n × ContinuousBlock n ∂P.prod (continuousServices F n),
      continuousOrdered z.1 := by
    have hme : MeasurableSet {z : ContinuousBlock n × ContinuousBlock n | continuousOrdered z.1} :=
      measurable_fst (measurableSet_continuousOrdered n)
    rw [Measure.ae_prod_iff_ae_ae hme]
    exact hP.mono (fun _ ha => ae_of_all _ (fun _ => ha))
  filter_upwards [h] with z hz
  change continuousDeparture (continuousInflateArrivals b z.1) (continuousMapBlock (fun t => b + t) z.2) =
    continuousInflateDepartures b (continuousDeparture z.1 z.2)
  rw [continuousDeparture_normalize, continuousNormalizeArrivals_inflate b _ hz]

theorem continuousIidDepartures_inflate (Q : Measure ℝ≥0) [IsProbabilityMeasure Q]
    (b : ℝ≥0) (n : ℕ) :
    continuousIidDepartures (continuousServiceTranslate Q b) n =
      (continuousIidDepartures Q n).map (continuousInflateDepartures b) := by
  have ht : Measurable (fun t : ℝ≥0 => b + t) := measurable_const.add measurable_id
  have hs := measurable_continuousSums n
  unfold continuousIidDepartures continuousServiceTranslate
  rw [← continuousServices_map Q ht n, Measure.map_map hs (measurable_continuousMapBlock ht n),
    Measure.map_map (measurable_continuousInflateDepartures b n) hs]
  congr 1
  funext s
  exact continuousSums_translate b s

theorem continuousShiftedExponential_exact_blocks (b : ℝ≥0) (v a : ℝ)
    (ha : 0 < a) (hav : a < v) :
    ∀ n : ℕ, ∃ P : ProbabilityMeasure (ContinuousBlock n),
      (∀ᵐ x ∂(P : Measure (ContinuousBlock n)), continuousOrdered x) ∧
      continuousOutput (continuousServiceTranslate (continuousExponential v) b)
        (P : Measure (ContinuousBlock n)) =
        continuousIidDepartures (continuousServiceTranslate (continuousExponential a) b) n := by
  letI := continuousExponential_isProbabilityMeasure a ha
  letI := continuousExponential_isProbabilityMeasure v (ha.trans hav)
  intro n
  obtain ⟨P, hP, hout⟩ := continuousExponential_exact_blocks v a ha hav n
  have hm := measurable_continuousInflateArrivals b n
  refine ⟨⟨(P : Measure (ContinuousBlock n)).map (continuousInflateArrivals b),
    FifoFeedback.probability_map hm.aemeasurable⟩, ?_, ?_⟩
  · change ∀ᵐ x ∂(P : Measure (ContinuousBlock n)).map (continuousInflateArrivals b), continuousOrdered x
    rw [ae_map_iff hm.aemeasurable (measurableSet_continuousOrdered n)]
    exact hP.mono (continuousInflateArrivals_ordered b)
  · change continuousOutput _ ((P : Measure (ContinuousBlock n)).map (continuousInflateArrivals b)) = _
    rw [continuousOutput_inflate _ b _ hP, hout, continuousIidDepartures_inflate]

end FifoFeedback
