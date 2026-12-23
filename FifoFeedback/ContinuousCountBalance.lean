module

public import FifoFeedback.ContinuousPointDecomposition
public import FifoFeedback.ContinuousShiftBalance
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

@[expose] public section

set_option backward.privateInPublic true


/-! # The count balance of the invariant continuous schedule -/

namespace FifoFeedback

open MeasureTheory Set Filter MeasurableSpace
open scoped NNReal ENNReal Topology BigOperators
open Classical

@[simp] theorem continuousPrependPoints_zero (a : ContinuousPoints) :
    continuousPrependPoints 0 a = a.val := by
  funext i
  simp [continuousPrependPoints, continuousPrependZeros]

@[simp] theorem continuousPrependPoints_first_succ (n : ℕ) (a : ContinuousPoints) :
    continuousPrependPoints (n + 1) a 0 = 0 := by
  simp [continuousPrependPoints, continuousPrependZeros]

theorem continuousAdvance_prependPoints (n : ℕ) (a : ContinuousPoints) (t : ℝ≥0)
    (ht : continuousPrependPoints n a 0 ≤ t) :
    continuousAdvance (continuousPrependPoints n a) t =
      continuousPrependPoints (n + continuousCount t a - 1) (continuousPointShift t a) := by
  have hpos : 1 ≤ n + continuousCount t a := by
    cases n with
    | zero =>
      simp only [Nat.zero_add, continuousPrependPoints_zero] at ht ⊢
      have hne : continuousCount t a ≠ 0 := fun h =>
        (not_lt_of_ge ht) ((continuousCount_le_iff t a 0).mp h.le)
      omega
    | succ n => omega
  funext i
  let m := continuousCount t a
  change (if i + 1 < n then 0 else a.val (i + 1 - n)) - t =
    if i < n + m - 1 then 0 else a.val (m + (i - (n + m - 1))) - t
  split_ifs with hi hj hj
  · exact zero_tsub _
  · omega
  · apply tsub_eq_zero_of_le
    apply le_of_not_gt
    intro hp
    have hm : m ≤ i + 1 - n := (continuousCount_le_iff t a _).mpr hp
    omega
  · have he : i + 1 - n = m + (i - (n + m - 1)) := by
      have hpos' : 1 ≤ n + m := hpos
      have hni : n ≤ i + 1 := Nat.le_of_not_gt hi
      have hmi : n + m - 1 ≤ i := Nat.le_of_not_gt hj
      omega
    rw [he]

private theorem measurable_countShift_event (k : ℕ) {B : Set ContinuousPoints}
    (hB : MeasurableSet B) :
    MeasurableSet {z : ℝ≥0 × ContinuousPoints | continuousCount z.1 z.2 = k ∧
      continuousPointShift z.1 z.2 ∈ B} :=
  (measurableSet_eq_fun measurable_continuousCount measurable_const).inter
    (measurable_continuousPointShift hB)

private noncomputable def countShiftIndicator (k : ℕ) (B : Set ContinuousPoints)
    (t : ℝ≥0) (a : ContinuousPoints) : ℝ≥0∞ :=
  if continuousCount t a = k ∧ continuousPointShift t a ∈ B then 1 else 0

private theorem measurable_countShiftIndicator (k : ℕ) {B : Set ContinuousPoints}
    (hB : MeasurableSet B) :
    Measurable (Function.uncurry (countShiftIndicator k B)) :=
  measurable_const.ite (measurable_countShift_event k hB) measurable_const

private theorem lintegral_countShiftIndicator (μ : Measure ContinuousPoints)
    (k : ℕ) (t : ℝ≥0) (B : Set ContinuousPoints) (hB : MeasurableSet B) :
    (∫⁻ a, countShiftIndicator k B t a ∂μ) = continuousShiftSlice μ t k B := by
  have he : countShiftIndicator k B t =
      ((continuousCount t) ⁻¹' {k} ∩ (continuousPointShift t) ⁻¹' B).indicator 1 := by
    funext a
    simp only [countShiftIndicator, Set.indicator, mem_inter_iff, mem_preimage,
      mem_singleton_iff, Pi.one_apply]
  have hm : MeasurableSet ((continuousCount t) ⁻¹' {k} ∩ (continuousPointShift t) ⁻¹' B) :=
    (measurable_countShift_event k hB).preimage (measurable_prodMk_left (x := t))
  rw [he, lintegral_indicator_one hm]
  rfl

noncomputable abbrev continuousTimeMeasure : Measure ℝ≥0 := volume.comap NNReal.toReal

instance continuousTimeMeasure_sigmaFinite : SigmaFinite continuousTimeMeasure := by
  have he : MeasurableEmbedding NNReal.toReal := MeasurableEmbedding.subtype_coe measurableSet_Ici
  have hm : continuousTimeMeasure.map NNReal.toReal = volume.restrict (range NNReal.toReal) :=
    he.map_comap volume
  have hf : SigmaFinite (continuousTimeMeasure.map NNReal.toReal) := hm ▸ inferInstance
  exact SigmaFinite.of_map continuousTimeMeasure he.measurable.aemeasurable hf

theorem continuousTimeMeasure_Iio (j : ℝ≥0) : continuousTimeMeasure (Iio j) = j := by
  have hc : MeasurableEmbedding NNReal.toReal := MeasurableEmbedding.subtype_coe measurableSet_Ici
  have he : NNReal.toReal '' Iio j = Ico (0 : ℝ) j := by
    ext t
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.property, hx⟩
    · rintro ⟨ht, hj⟩
      exact ⟨⟨t, ht⟩, hj, rfl⟩
  rw [continuousTimeMeasure, hc.comap_apply, he, Real.volume_Ico, sub_zero, ENNReal.ofReal_coe_nnreal]

theorem lintegral_nonneg_time (h : ℝ → ℝ≥0∞) (hz : ∀ t < 0, h t = 0) :
    (∫⁻ t : ℝ≥0, h t ∂continuousTimeMeasure) = ∫⁻ t, h t := by
  change (∫⁻ t : {t : ℝ // t ∈ Ici 0}, h t.val ∂volume.comap Subtype.val) = _
  rw [lintegral_subtype_comap (μ := volume) measurableSet_Ici h, ← lintegral_indicator measurableSet_Ici]
  apply lintegral_congr
  intro t
  by_cases ht : t ∈ Ici (0 : ℝ)
  · exact Set.indicator_of_mem ht h
  · rw [Set.indicator_of_notMem ht, hz t (lt_of_not_ge ht)]

theorem lintegral_service_add (f : ℝ → ℝ≥0∞) (hf : Measurable f)
    (hfz : ∀ t < 0, f t = 0) (g : ℝ≥0 → ℝ≥0∞) (hg : Measurable g) (x : ℝ≥0) :
    (∫⁻ s, g (x + s) ∂(continuousTimeMeasure.withDensity (fun t : ℝ≥0 => f t))) =
      ∫⁻ t : ℝ≥0, f ((t : ℝ) - x) * g t ∂continuousTimeMeasure := by
  let H (t : ℝ) := f (t - x) * g t.toNNReal
  have hf' : Measurable (fun t : ℝ≥0 => f t) := hf.comp NNReal.continuous_coe.measurable
  have hg' : Measurable (fun s => g (x + s)) := hg.comp (measurable_const.add measurable_id)
  rw [lintegral_withDensity_eq_lintegral_mul _ hf' hg']
  calc
    _ = ∫⁻ s : ℝ≥0, H ((s : ℝ) + x) ∂continuousTimeMeasure := by
      apply lintegral_congr
      intro s
      change f (s : ℝ) * g (x + s) =
        f ((s : ℝ) + x - x) * g ((s : ℝ) + x).toNNReal
      rw [add_sub_cancel_right, ← NNReal.coe_add, Real.toNNReal_coe, add_comm s x]
    _ = ∫⁻ s : ℝ, H (s + x) := lintegral_nonneg_time (fun s : ℝ => H (s + x)) (fun s hs => by
      simp only [H, add_sub_cancel_right, hfz s hs, zero_mul])
    _ = ∫⁻ t : ℝ, H t := lintegral_add_right_eq_self H (x : ℝ)
    _ = ∫⁻ t : ℝ≥0, H t ∂continuousTimeMeasure := (lintegral_nonneg_time _ (fun t ht => by
      simp only [H, hfz (t - x) (sub_neg.mpr (ht.trans_le x.property)), zero_mul])).symm
    _ = _ := by simp only [H, Real.toNNReal_coe]

private noncomputable def departureCountIndicator (n k : ℕ) (B : Set ContinuousPoints)
    (t : ℝ≥0) (a : ContinuousPoints) : ℝ≥0∞ :=
  if n + continuousCount t a = k + 1 ∧ continuousPointShift t a ∈ B then 1 else 0

private theorem measurable_departureCountIndicator (n k : ℕ) {B : Set ContinuousPoints}
    (hB : MeasurableSet B) :
    Measurable (Function.uncurry (departureCountIndicator n k B)) :=
  measurable_const.ite
    ((measurableSet_eq_fun (measurable_const.add measurable_continuousCount) measurable_const).inter
      (measurable_continuousPointShift hB)) measurable_const

private theorem departureCountIndicator_succ (n k : ℕ) (B : Set ContinuousPoints)
    (t : ℝ≥0) (a : ContinuousPoints) :
    departureCountIndicator (n + 1) k B t a =
      if n ≤ k then countShiftIndicator (k - n) B t a else 0 := by
  by_cases h : n ≤ k
  · simp only [if_pos h, departureCountIndicator, countShiftIndicator]
    simp only [show n + 1 + continuousCount t a = k + 1 ↔ continuousCount t a = k - n by omega]
  · simp only [if_neg h, departureCountIndicator]
    exact if_neg (fun hh => by omega)

private theorem continuousDeparture_slice_integral (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (μ : Measure ContinuousPoints) [IsFiniteMeasure μ] (f : ℝ → ℝ≥0∞) (hf : Measurable f)
    (hfz : ∀ t < 0, f t = 0) (hF : F = continuousTimeMeasure.withDensity (fun t : ℝ≥0 => f t))
    (n k : ℕ) {T : Set ℝ≥0} (hT : MeasurableSet T)
    {B : Set ContinuousPoints} (hB : MeasurableSet B) :
    (((μ.map (continuousPrependPoints n)).prod F).map continuousFirstAndResidual)
      (T ×ˢ (continuousPrependPoints k '' B)) =
        ∫⁻ t in T, ∫⁻ a, f ((t : ℝ) - continuousPrependPoints n a 0) *
          departureCountIndicator n k B t a ∂μ ∂continuousTimeMeasure := by
  let E := T ×ˢ (continuousPrependPoints k '' B)
  let C := continuousFirstAndResidual ∘ Prod.map (continuousPrependPoints n) id
  let J (t : ℝ≥0) (a : ContinuousPoints) := T.indicator (fun t => departureCountIndicator n k B t a) t
  let G (t : ℝ≥0) (a : ContinuousPoints) := f ((t : ℝ) - continuousPrependPoints n a 0) * J t a
  have hm := (continuousPrependPoints_measurableEmbedding n).measurable
  have hE : MeasurableSet E := hT.prod ((continuousPrependPoints_measurableEmbedding k).measurableSet_image.mpr hB)
  have hC : Measurable C := measurable_continuousFirstAndResidual.comp (hm.prodMap measurable_id)
  have hJ : Measurable (Function.uncurry J) := by
    have he : Function.uncurry J =
        (Prod.fst ⁻¹' T).indicator (Function.uncurry (departureCountIndicator n k B)) := by
      funext z
      simp only [J, Function.uncurry, Set.indicator, mem_preimage]
    rw [he]
    exact (measurable_departureCountIndicator n k hB).indicator (measurable_fst hT)
  have hG : Measurable (Function.uncurry G) := by
    have hfst : Measurable (fun z : ℝ≥0 × ContinuousPoints => (z.1 : ℝ)) :=
      NNReal.continuous_coe.measurable.comp measurable_fst
    have hsnd : Measurable (fun z : ℝ≥0 × ContinuousPoints => (continuousPrependPoints n z.2 0 : ℝ)) :=
      NNReal.continuous_coe.measurable.comp ((measurable_pi_apply 0).comp (hm.comp measurable_snd))
    exact (hf.comp (hfst.sub hsnd)).mul hJ
  have hmap := Measure.map_prod_map μ F hm measurable_id
  rw [Measure.map_id] at hmap
  rw [hmap, Measure.map_map measurable_continuousFirstAndResidual (hm.prodMap measurable_id)]
  change ((μ.prod F).map C) E = _
  rw [Measure.map_apply hC hE, ← lintegral_indicator_one (hC hE), lintegral_prod _]
  · calc
      _ = ∫⁻ a, ∫⁻ s, J (continuousPrependPoints n a 0 + s) a ∂F ∂μ := by
        apply lintegral_congr
        intro a
        apply lintegral_congr
        intro s
        let t := continuousPrependPoints n a 0 + s
        have hl : 1 ≤ n + continuousCount t a := by
          cases n with
          | zero =>
            have ht : a.val 0 ≤ t := by simp [t]
            have hd : continuousCount t a ≠ 0 := fun h =>
              (not_lt_of_ge ht) ((continuousCount_le_iff t a 0).mp h.le)
            omega
          | succ n => omega
        have he : C (a, s) = (t, continuousPrependPoints (n + continuousCount t a - 1)
            (continuousPointShift t a)) := by
          change (t, continuousAdvance (continuousPrependPoints n a) t) = _
          rw [continuousAdvance_prependPoints n a t le_self_add]
        have hpre : (a, s) ∈ C ⁻¹' E ↔
            t ∈ T ∧ n + continuousCount t a = k + 1 ∧ continuousPointShift t a ∈ B := by
          rw [mem_preimage, he, show E = T ×ˢ (continuousPrependPoints k '' B) from rfl, mem_prod,
            continuousPrependPoints_mem_image]
          exact and_congr_right (fun _ => and_congr_left (fun _ => by omega))
        by_cases ht : t ∈ T
        · change _ = T.indicator (fun t => departureCountIndicator n k B t a) t
          rw [Set.indicator_of_mem ht]
          simp only [Set.indicator, hpre, ht, true_and, Pi.one_apply, departureCountIndicator]
        · change _ = T.indicator (fun t => departureCountIndicator n k B t a) t
          rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem (fun h => ht (hpre.mp h).1)]
      _ = ∫⁻ a, ∫⁻ t, G t a ∂continuousTimeMeasure ∂μ := by
        apply lintegral_congr
        intro a
        rw [hF]
        exact lintegral_service_add f hf hfz _ (hJ.comp measurable_prodMk_right) _
      _ = ∫⁻ t, ∫⁻ a, G t a ∂μ ∂continuousTimeMeasure := by
        exact (lintegral_lintegral_swap (μ := continuousTimeMeasure) (ν := μ) hG.aemeasurable).symm
      _ = _ := by
        rw [← lintegral_indicator hT]
        apply lintegral_congr
        intro t
        by_cases ht : t ∈ T
        · simp only [G, J, Set.indicator_of_mem ht]
        · simp only [G, J, Set.indicator_of_notMem ht, mul_zero, lintegral_zero]
  · exact (measurable_const.indicator (hC hE)).aemeasurable

private theorem measurable_continuousShiftSlice (μ : Measure ContinuousPoints) [IsFiniteMeasure μ]
    (j : ℕ) {B : Set ContinuousPoints} (hB : MeasurableSet B) :
    Measurable (fun t => continuousShiftSlice μ t j B) := by
  simp_rw [← lintegral_countShiftIndicator μ j _ B hB]
  exact (measurable_countShiftIndicator j hB).lintegral_prod_right

private noncomputable def continuousUnscaledRemainder (μ : Measure ContinuousPoints)
    (f : ℝ → ℝ≥0∞) (B : Set ContinuousPoints) (k : ℕ) (t : ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ a, f ((t : ℝ) - a.val 0) * countShiftIndicator (k + 1) B t a ∂μ

private theorem measurable_continuousUnscaledRemainder (μ : Measure ContinuousPoints)
    [IsFiniteMeasure μ] (f : ℝ → ℝ≥0∞) (hf : Measurable f)
    {B : Set ContinuousPoints} (hB : MeasurableSet B) (k : ℕ) :
    Measurable (continuousUnscaledRemainder μ f B k) := by
  have hfst : Measurable (fun z : ℝ≥0 × ContinuousPoints => (z.1 : ℝ)) :=
    NNReal.continuous_coe.measurable.comp measurable_fst
  have hsnd : Measurable (fun z : ℝ≥0 × ContinuousPoints => (z.2.val 0 : ℝ)) :=
    NNReal.continuous_coe.measurable.comp ((measurable_pi_apply 0).comp
      (measurable_subtype_coe.comp measurable_snd))
  have hg : Measurable (Function.uncurry (fun (t : ℝ≥0) (a : ContinuousPoints) =>
      f ((t : ℝ) - a.val 0) * countShiftIndicator (k + 1) B t a)) :=
    (hf.comp (hfst.sub hsnd)).mul (measurable_countShiftIndicator (k + 1) hB)
  exact hg.lintegral_prod_right

private theorem continuousBalanceRemainder_eq_unscaled (p : ℝ≥0∞) (μ : Measure ContinuousPoints)
    (f : ℝ → ℝ≥0∞) (B : Set ContinuousPoints) (k : ℕ) (t : ℝ≥0) :
    continuousBalanceRemainder p μ f B k t = p⁻¹ ^ k * continuousUnscaledRemainder μ f B k t := by
  unfold continuousBalanceRemainder continuousUnscaledRemainder
  congr 1
  apply lintegral_congr
  intro a
  by_cases h : continuousCount t a = k + 1 ∧ continuousPointShift t a ∈ B
  · simp [countShiftIndicator, h]
  · simp [countShiftIndicator, h]

private theorem continuousPrependPoints_map_image (μ : Measure ContinuousPoints)
    (n k : ℕ) {B : Set ContinuousPoints} (hB : MeasurableSet B) :
    (μ.map (continuousPrependPoints n)) (continuousPrependPoints k '' B) =
      if n = k then μ B else 0 := by
  rw [Measure.map_apply (continuousPrependPoints_measurableEmbedding n).measurable
    ((continuousPrependPoints_measurableEmbedding k).measurableSet_image.mpr hB)]
  by_cases h : n = k
  · have he : continuousPrependPoints n ⁻¹' (continuousPrependPoints k '' B) = B := by
      ext a
      simp only [mem_preimage, continuousPrependPoints_mem_image, h, true_and]
    rw [he, if_pos h]
  · have he : continuousPrependPoints n ⁻¹' (continuousPrependPoints k '' B) = ∅ := by
      ext a
      simp only [mem_preimage, continuousPrependPoints_mem_image, h, false_and, mem_empty_iff_false]
    rw [he, measure_empty, if_neg h]

private theorem geometricSchedule_measure_image (P : Measure ContinuousSchedule)
    (μ : Measure ContinuousPoints) (p : ℝ≥0∞)
    (hP : P = Measure.sum (fun n => ((1 - p) * p ^ n) • μ.map (continuousPrependPoints n)))
    (k : ℕ) {B : Set ContinuousPoints} (hB : MeasurableSet B) :
    P (continuousPrependPoints k '' B) = ((1 - p) * p ^ k) * μ B := by
  rw [hP, Measure.sum_apply _ ((continuousPrependPoints_measurableEmbedding k).measurableSet_image.mpr hB)]
  rw [tsum_eq_single k]
  · rw [Measure.smul_apply, smul_eq_mul, continuousPrependPoints_map_image μ k k hB, if_pos rfl]
  · intro n hn
    rw [Measure.smul_apply, smul_eq_mul, continuousPrependPoints_map_image μ n k hB, if_neg hn, mul_zero]

private theorem continuousDeparture_zero_slice (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (μ : Measure ContinuousPoints) [IsFiniteMeasure μ] (f : ℝ → ℝ≥0∞) (hf : Measurable f)
    (hfz : ∀ t < 0, f t = 0) (hF : F = continuousTimeMeasure.withDensity (fun t : ℝ≥0 => f t))
    (k : ℕ) {T : Set ℝ≥0} (hT : MeasurableSet T)
    {B : Set ContinuousPoints} (hB : MeasurableSet B) :
    (((μ.map (continuousPrependPoints 0)).prod F).map continuousFirstAndResidual)
      (T ×ˢ (continuousPrependPoints k '' B)) =
        ∫⁻ t in T, continuousUnscaledRemainder μ f B k t ∂continuousTimeMeasure := by
  rw [continuousDeparture_slice_integral F μ f hf hfz hF 0 k hT hB]
  apply lintegral_congr
  intro t
  simp only [continuousUnscaledRemainder, continuousPrependPoints_zero, departureCountIndicator,
    countShiftIndicator, Nat.zero_add]

private theorem continuousDeparture_succ_slice (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (μ : Measure ContinuousPoints) [IsFiniteMeasure μ] (f : ℝ → ℝ≥0∞) (hf : Measurable f)
    (hfz : ∀ t < 0, f t = 0) (hF : F = continuousTimeMeasure.withDensity (fun t : ℝ≥0 => f t))
    (n k : ℕ) {T : Set ℝ≥0} (hT : MeasurableSet T)
    {B : Set ContinuousPoints} (hB : MeasurableSet B) :
    (((μ.map (continuousPrependPoints (n + 1))).prod F).map continuousFirstAndResidual)
      (T ×ˢ (continuousPrependPoints k '' B)) =
        if n ≤ k then ∫⁻ t in T, f t * continuousShiftSlice μ t (k - n) B ∂continuousTimeMeasure else 0 := by
  rw [continuousDeparture_slice_integral F μ f hf hfz hF (n + 1) k hT hB]
  simp only [continuousPrependPoints_first_succ, NNReal.coe_zero, sub_zero, departureCountIndicator_succ]
  by_cases h : n ≤ k
  · rw [if_pos h]
    apply lintegral_congr
    intro t
    have hm : Measurable (countShiftIndicator (k - n) B t) :=
      (measurable_countShiftIndicator (k - n) hB).comp (measurable_prodMk_left (x := t))
    simp only [if_pos h]
    rw [lintegral_const_mul _ hm, lintegral_countShiftIndicator μ _ _ _ hB]
  · simp [h]

set_option maxHeartbeats 250000 in
private theorem continuousCountBalance_integrated (F Q : Measure ℝ≥0)
    [IsProbabilityMeasure F] [IsProbabilityMeasure Q] (P : Measure ContinuousSchedule) [IsProbabilityMeasure P]
    (hinv : (P.prod F).map continuousFirstAndResidual = Q.prod P)
    (μ : Measure ContinuousPoints) [IsProbabilityMeasure μ] (p : ℝ≥0∞)
    (hP : P = Measure.sum (fun n => ((1 - p) * p ^ n) • μ.map (continuousPrependPoints n)))
    (f : ℝ → ℝ≥0∞) (hf : Measurable f) (hfz : ∀ t < 0, f t = 0)
    (hF : F = continuousTimeMeasure.withDensity (fun t : ℝ≥0 => f t))
    (q : ℝ≥0 → ℝ≥0∞) (hq : Measurable q) (hQ : Q = continuousTimeMeasure.withDensity q)
    (k : ℕ) {T : Set ℝ≥0} (hT : MeasurableSet T)
    {B : Set ContinuousPoints} (hB : MeasurableSet B) :
    ((1 - p) * p ^ k) * (∫⁻ t in T, q t * μ B ∂continuousTimeMeasure) =
      (∑ n ∈ Finset.range (k + 1), ((1 - p) * p ^ (n + 1)) *
        (∫⁻ t in T, f t * continuousShiftSlice μ t (k - n) B ∂continuousTimeMeasure)) +
      (1 - p) * (∫⁻ t in T, continuousUnscaledRemainder μ f B k t ∂continuousTimeMeasure) := by
  let E := T ×ˢ (continuousPrependPoints k '' B)
  have hE : MeasurableSet E := hT.prod ((continuousPrependPoints_measurableEmbedding k).measurableSet_image.mpr hB)
  have hr : (Q.prod P) E = ((1 - p) * p ^ k) * (∫⁻ t in T, q t * μ B ∂continuousTimeMeasure) := by
    change (Q.prod P) (T ×ˢ (continuousPrependPoints k '' B)) = _
    rw [Measure.prod_prod,
      geometricSchedule_measure_image P μ p hP k hB, hQ, withDensity_apply _ hT,
      lintegral_mul_const _ hq]
    ac_rfl
  let g (n : ℕ) := (((μ.map (continuousPrependPoints n)).prod F).map continuousFirstAndResidual) E
  let W (n : ℕ) := (1 - p) * p ^ n
  have hsource : ((P.prod F).map continuousFirstAndResidual) E = ∑' n, W n * g n := by
    calc
      _ = ((Measure.sum (fun n => W n • μ.map (continuousPrependPoints n))).prod F
        |>.map continuousFirstAndResidual) E := by rw [hP]
      _ = ∑' n, (((W n • μ.map (continuousPrependPoints n)).prod F).map continuousFirstAndResidual) E := by
        rw [Measure.prod_sum_left, Measure.map_sum measurable_continuousFirstAndResidual.aemeasurable,
          Measure.sum_apply _ hE]
      _ = _ := by
        apply tsum_congr
        intro n
        rw [Measure.prod_smul_left, Measure.map_smul _ measurable_continuousFirstAndResidual.aemeasurable, Measure.smul_apply, smul_eq_mul]
  have hi : (Q.prod P) E = ((P.prod F).map continuousFirstAndResidual) E :=
    congrArg (fun R : Measure (ℝ≥0 × ContinuousSchedule) => R E) hinv.symm
  have hzero : W 0 * g 0 = (1 - p) *
      (∫⁻ t in T, continuousUnscaledRemainder μ f B k t ∂continuousTimeMeasure) := by
    have h := continuousDeparture_zero_slice F μ f hf hfz hF k hT hB
    change g 0 = _ at h
    rw [h, show W 0 = 1 - p by simp [W]]
  have hterm (j : ℕ) : g (j + 1) =
      if j ≤ k then ∫⁻ t in T, f t * continuousShiftSlice μ t (k - j) B ∂continuousTimeMeasure else 0 :=
    continuousDeparture_succ_slice F μ f hf hfz hF j k hT hB
  have hvanish (j : ℕ) (hj : j ∉ Finset.range (k + 1)) : W (j + 1) * g (j + 1) = 0 := by
    have hlt : ¬j ≤ k := fun h => hj (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
    rw [hterm, if_neg hlt, mul_zero]
  have htail : (∑' j, W (j + 1) * g (j + 1)) =
      ∑ j ∈ Finset.range (k + 1), ((1 - p) * p ^ (j + 1)) *
        (∫⁻ t in T, f t * continuousShiftSlice μ t (k - j) B ∂continuousTimeMeasure) := by
    refine (tsum_eq_sum (f := fun j : ℕ => W (j + 1) * g (j + 1)) hvanish).trans ?_
    apply Finset.sum_congr rfl
    intro j hj
    have hle : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    rw [hterm, if_pos hle]
  have hs : Summable (fun n : ℕ => W (n + 1) * g (n + 1)) := ENNReal.summable
  have hsplit : (∑' n, W n * g n) = W 0 * g 0 + (∑' n, W (n + 1) * g (n + 1)) :=
    tsum_eq_zero_add' hs
  refine hr.symm.trans (hi.trans (hsource.trans (hsplit.trans ?_)))
  rw [hzero, htail, add_comm]

set_option maxHeartbeats 800000 in
/-- Invariance of the schedule and independence at the first departure give
the weighted count balance for every measurable residual event. -/
theorem continuousCountBalance_ae (F Q : Measure ℝ≥0)
    [IsProbabilityMeasure F] [IsProbabilityMeasure Q] (P : Measure ContinuousSchedule) [IsProbabilityMeasure P]
    (hinv : (P.prod F).map continuousFirstAndResidual = Q.prod P)
    (μ : Measure ContinuousPoints) [IsProbabilityMeasure μ] (p : ℝ≥0∞) (hp : 0 < p) (hp1 : p < 1)
    (hP : P = Measure.sum (fun n => ((1 - p) * p ^ n) • μ.map (continuousPrependPoints n)))
    (f : ℝ → ℝ≥0∞) (hf : Measurable f) (hfz : ∀ t < 0, f t = 0)
    (hF : F = continuousTimeMeasure.withDensity (fun t : ℝ≥0 => f t))
    (q : ℝ≥0 → ℝ≥0∞) (hq : Measurable q) (hQ : Q = continuousTimeMeasure.withDensity q)
    {B : Set ContinuousPoints} (hB : MeasurableSet B) :
    ∀ᵐ t ∂continuousTimeMeasure, ∀ k, q t * μ B = (p * f t) *
      (∑ j ∈ Finset.range (k + 1), p⁻¹ ^ j * continuousShiftSlice μ t j B) +
        continuousBalanceRemainder p μ f B k t := by
  apply ae_all_iff.mpr
  intro k
  let w := (1 - p) * p ^ k
  let d (n : ℕ) (t : ℝ≥0) := f t * continuousShiftSlice μ t (k - n) B
  let b := continuousUnscaledRemainder μ f B k
  let L (t : ℝ≥0) := w * (q t * μ B)
  let R (t : ℝ≥0) := (∑ n ∈ Finset.range (k + 1), ((1 - p) * p ^ (n + 1)) * d n t) +
    (1 - p) * b t
  have hf' : Measurable (fun t : ℝ≥0 => f t) := hf.comp NNReal.continuous_coe.measurable
  have hd (n : ℕ) : Measurable (d n) := hf'.mul (measurable_continuousShiftSlice μ _ hB)
  have hb : Measurable b := measurable_continuousUnscaledRemainder μ f hf hB k
  have hmL : Measurable L := measurable_const.mul (hq.mul_const _)
  have hmR : Measurable R := by
    have hm (s : Finset ℕ) : Measurable (fun t => ∑ n ∈ s, ((1 - p) * p ^ (n + 1)) * d n t) := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert n s hn ih =>
        simp only [Finset.sum_insert hn]
        exact (measurable_const.mul (hd n)).add ih
    exact (hm _).add (measurable_const.mul hb)
  have he : continuousTimeMeasure.withDensity L = continuousTimeMeasure.withDensity R := by
    ext T hT
    rw [withDensity_apply _ hT, withDensity_apply _ hT]
    change (∫⁻ t in T, w * (q t * μ B) ∂continuousTimeMeasure) =
      ∫⁻ t in T, (∑ n ∈ Finset.range (k + 1), ((1 - p) * p ^ (n + 1)) * d n t) +
        (1 - p) * b t ∂continuousTimeMeasure
    have hbm : Measurable (fun t => (1 - p) * b t) := measurable_const.mul hb
    have hdm (n : ℕ) : Measurable (fun t => ((1 - p) * p ^ (n + 1)) * d n t) :=
      measurable_const.mul (hd n)
    rw [lintegral_const_mul _ (hq.mul_const _), lintegral_add_right _ hbm,
      lintegral_finsetSum _ (fun n _ => hdm n), lintegral_const_mul _ hb]
    simp_rw [lintegral_const_mul _ (hd _)]
    exact continuousCountBalance_integrated F Q P hinv μ p hP f hf hfz hF q hq hQ k hT hB
  have hpT : p ≠ ⊤ := (hp1.trans ENNReal.one_lt_top).ne
  have hw0 : w ≠ 0 := mul_ne_zero (tsub_pos_of_lt hp1).ne' (pow_ne_zero _ hp.ne')
  have hwT : w ≠ ⊤ := ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)
    (ENNReal.pow_ne_top hpT)
  have hcanc (j : ℕ) : p ^ j * p⁻¹ ^ j = 1 := by
    rw [← mul_pow, ENNReal.mul_inv_cancel hp.ne' hpT, one_pow]
  have hr (t : ℝ≥0) : R t = w * ((p * f t) *
      (∑ j ∈ Finset.range (k + 1), p⁻¹ ^ j * continuousShiftSlice μ t j B) +
      continuousBalanceRemainder p μ f B k t) := by
    rw [continuousBalanceRemainder_eq_unscaled, mul_add, ← mul_assoc w (p⁻¹ ^ k)]
    have hb' : w * p⁻¹ ^ k = 1 - p := by
      rw [show w = (1 - p) * p ^ k from rfl, mul_assoc, hcanc, mul_one]
    rw [hb']
    unfold R
    rw [← Finset.sum_range_reflect (fun j => p⁻¹ ^ j * continuousShiftSlice μ t j B) (k + 1),
      ← mul_assoc w, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro n hn
    have hnk : n ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
    have hcoef : ((1 - p) * p ^ (n + 1)) = w * (p * p⁻¹ ^ (k - n)) := by
      calc
        _ = ((1 - p) * p ^ (n + 1)) * (p ^ (k - n) * p⁻¹ ^ (k - n)) := by rw [hcanc, mul_one]
        _ = (1 - p) * (p ^ (n + 1) * p ^ (k - n)) * p⁻¹ ^ (k - n) := by ac_rfl
        _ = _ := by
          rw [← pow_add, show n + 1 + (k - n) = k + 1 by omega, pow_succ]
          simp only [w, mul_assoc]
    simp only [Nat.add_sub_cancel, d]
    rw [hcoef]
    ac_rfl
  filter_upwards [(withDensity_eq_iff_of_sigmaFinite hmL.aemeasurable hmR.aemeasurable).mp he] with t ht
  change w * (q t * μ B) = R t at ht
  rw [hr] at ht
  exact (ENNReal.mul_right_inj hw0 hwT).mp ht

private theorem exists_countable_counting_piSystem (X : Type*) [m : MeasurableSpace X]
    [CountablyGenerated X] :
    ∃ D : Set (Set X), D.Countable ∧ generateFrom D = m ∧ IsPiSystem D ∧ univ ∈ D := by
  let g := natGeneratingSequence X
  let F (s : Finset ℕ) := ⋂ i ∈ s, g i
  let D := range F
  have hg (i : ℕ) : g i ∈ D := ⟨{i}, by simp [F]⟩
  have hm (s : Finset ℕ) : MeasurableSet (F s) :=
    MeasurableSet.iInter (fun i => MeasurableSet.iInter
      (fun _ => measurableSet_natGeneratingSequence (α := X) i))
  refine ⟨D, countable_range F, ?_, ?_, ⟨∅, by simp [F]⟩⟩
  · have hDm (A : Set X) (hA : A ∈ D) : MeasurableSet A := by
      obtain ⟨s, rfl⟩ := hA
      exact hm s
    refine le_antisymm (generateFrom_le hDm) ?_
    calc
      m = generateFrom (range g) := (generateFrom_natGeneratingSequence X).symm
      _ ≤ generateFrom D := generateFrom_mono (range_subset_iff.mpr hg)
  · rintro _ ⟨s, rfl⟩ _ ⟨u, rfl⟩ _
    refine ⟨s ∪ u, ?_⟩
    ext x
    simp only [F, mem_iInter, Finset.mem_union, mem_inter_iff, or_imp, forall_and]

theorem continuousTimeMeasure_singleton (t : ℝ≥0) : continuousTimeMeasure {t} = 0 := by
  have he : MeasurableEmbedding NNReal.toReal := MeasurableEmbedding.subtype_coe measurableSet_Ici
  rw [continuousTimeMeasure, he.comap_apply, image_singleton, measure_singleton]

theorem continuousTimeMeasure_ae_pos : ∀ᵐ t : ℝ≥0 ∂continuousTimeMeasure, 0 < t := by
  apply ae_iff.mpr
  have he : {t : ℝ≥0 | ¬0 < t} = {0} := by
    ext t
    simp [pos_iff_ne_zero]
  rw [he, continuousTimeMeasure_singleton]

/-- For absolutely continuous laws, regeneration and the geometric zero
prefix force the exact weighted eigenmeasure law and density tilt. -/
theorem continuousInvariant_exponential_tilt (F Q : Measure ℝ≥0)
    [IsProbabilityMeasure F] [IsProbabilityMeasure Q] (P : Measure ContinuousSchedule)
    [IsProbabilityMeasure P]
    (hinv : (P.prod F).map continuousFirstAndResidual = Q.prod P)
    (μ : Measure ContinuousPoints) [IsProbabilityMeasure μ] (p : ℝ≥0∞) (hp : 0 < p) (hp1 : p < 1)
    (hP : P = Measure.sum (fun n => ((1 - p) * p ^ n) • μ.map (continuousPrependPoints n)))
    (f : ℝ → ℝ≥0∞) (hf : Measurable f) (hfz : ∀ t < 0, f t = 0)
    (hF : F = continuousTimeMeasure.withDensity (fun t : ℝ≥0 => f t))
    (hsmall : ∀ L : ℝ≥0, 0 < L → F (Iic L) ≠ 0)
    (q : ℝ≥0 → ℝ≥0∞) (hq : Measurable q) (hQ : Q = continuousTimeMeasure.withDensity q) :
    ∃ γ : ℝ, 0 < γ ∧
      (∀ t : ℝ≥0, continuousWeightedShift p t μ = ENNReal.ofReal (Real.exp (γ * t)) • μ) ∧
      ∀ᵐ t ∂continuousTimeMeasure, q t = p * ENNReal.ofReal (Real.exp (γ * t)) * f t := by
  have hcount : CountablyGenerated ContinuousPoints :=
    inferInstanceAs (CountablyGenerated {a : ContinuousSchedule //
      Monotone a ∧ 0 < a 0 ∧ ContinuousLocallyFinite a})
  obtain ⟨D, hD, hgen, hpi, huniv⟩ := exists_countable_counting_piSystem ContinuousPoints
  have hf' : Measurable (fun t : ℝ≥0 => f t) := hf.comp NNReal.continuous_coe.measurable
  have hnf : (∫⁻ t : ℝ≥0, f t ∂continuousTimeMeasure) = 1 := by
    have h := congrArg (fun R : Measure ℝ≥0 => R univ) hF
    rw [measure_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
    exact h.symm
  have hnq : (∫⁻ t, q t ∂continuousTimeMeasure) = 1 := by
    have h := congrArg (fun R : Measure ℝ≥0 => R univ) hQ
    rw [measure_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
    exact h.symm
  have hs (L : ℝ≥0) (hL : 0 < L) :
      0 < continuousTimeMeasure (Ioc 0 L ∩ {t : ℝ≥0 | 0 < f t}) := by
    apply pos_iff_ne_zero.mpr
    intro hnull
    have hzero : ∀ᵐ t : ℝ≥0 ∂(continuousTimeMeasure.restrict (Iic L)), f t = 0 := by
      have hn : ∀ᵐ t ∂continuousTimeMeasure, t ∉ Ioc (0 : ℝ≥0) L ∩ {t : ℝ≥0 | 0 < f t} :=
        ae_iff.mpr (by simpa only [not_not, ofPred_mem_eq] using hnull)
      filter_upwards [ae_mono Measure.restrict_le_self continuousTimeMeasure_ae_pos,
        ae_restrict_mem (μ := continuousTimeMeasure) (measurableSet_Iic (a := L)),
        ae_mono Measure.restrict_le_self hn] with t hp hle hbad
      exact nonpos_iff_eq_zero.mp (not_lt.mp fun h => hbad ⟨⟨hp, hle⟩, h⟩)
    apply hsmall L hL
    rw [hF, withDensity_apply _ measurableSet_Iic, lintegral_congr_ae hzero, lintegral_zero]
  obtain ⟨γ, hγ, hshift, htilt⟩ := continuousBalance_exponential_tilt p hp hp1 μ f hf
    ((lintegral_nonneg_time f hfz).symm.trans hnf) q D hD hgen hpi huniv continuousTimeMeasure rfl
    ((ae_lt_top hf' (hnf.trans_ne ENNReal.one_ne_top)).and
      (ae_lt_top hq (hnq.trans_ne ENNReal.one_ne_top)) |>.mono (fun _ h => ⟨h.1.ne, h.2.ne⟩)) hs
    (fun B hB => continuousCountBalance_ae F Q P hinv μ p hp hp1 hP f hf hfz hF q hq hQ
      (Eq.mp (congrArg (fun m => @MeasurableSet ContinuousPoints m B) hgen)
        (measurableSet_generateFrom hB)))
  refine ⟨γ, lt_of_le_of_ne hγ (Ne.symm ?_), hshift, htilt⟩
  intro hz
  have hz' : q =ᵐ[continuousTimeMeasure] fun t : ℝ≥0 => p * f t := by
    change ∀ᵐ t : ℝ≥0 ∂continuousTimeMeasure, q t = p * f t
    simpa only [hz, zero_mul, Real.exp_zero, ENNReal.ofReal_one, mul_one] using htilt
  have h := lintegral_congr_ae hz'
  rw [hnq, lintegral_const_mul _ hf', hnf, mul_one] at h
  exact hp1.ne h.symm

end FifoFeedback
