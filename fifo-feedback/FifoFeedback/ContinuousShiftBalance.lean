module

public import FifoFeedback.ContinuousPointShift
public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section


/-! # The limit of the weighted continuous count balance -/

namespace FifoFeedback

open MeasureTheory Set Filter MeasurableSpace
open scoped NNReal ENNReal Topology BigOperators
open Classical

private theorem ae_iInf_eq_zero_of_lintegral_tendsto {X : Type*} [MeasurableSpace X]
    (ν : Measure X) (r : ℕ → X → ℝ≥0∞) (hr : ∀ i, Measurable (r i))
    (ht : Tendsto (fun k => ∫⁻ t, r k t ∂ν) atTop (𝓝 0)) :
    ∀ᵐ t ∂ν, (⨅ k, r k t) = 0 := by
  apply (lintegral_eq_zero_iff (Measurable.iInf hr)).mp
  apply nonpos_iff_eq_zero.mp
  apply ge_of_tendsto ht
  exact Eventually.of_forall fun k => lintegral_mono fun t => iInf_le (fun i => r i t) k

private theorem unweighted_eq_weighted_limit (p : ℝ≥0∞) (μ : Measure ContinuousPoints)
    (t : ℝ≥0) (f q : ℝ≥0∞) {A : Set ContinuousPoints} (hA : MeasurableSet A)
    (r : ℕ → ℝ≥0∞) (hr : ⨅ k, r k = 0)
    (h : ∀ k, q * μ A = (p * f) *
      (∑ j ∈ Finset.range (k + 1), p⁻¹ ^ j * continuousShiftSlice μ t j A) + r k) :
    q * μ A = (p * f) * continuousWeightedShift p t μ A := by
  let w (j : ℕ) := p⁻¹ ^ j * continuousShiftSlice μ t j A
  have hs : continuousWeightedShift p t μ A = ⨆ k, ∑ j ∈ Finset.range (k + 1), w j := by
    rw [continuousWeightedShift_apply p μ t hA]
    exact ENNReal.tsum_eq_iSup_nat' (tendsto_add_atTop_nat 1)
  apply le_antisymm
  · rw [← add_zero ((p * f) * continuousWeightedShift p t μ A), ← hr, ENNReal.add_iInf]
    apply le_iInf
    intro k
    calc
      q * μ A = (p * f) * (∑ j ∈ Finset.range (k + 1), w j) + r k := h k
      _ ≤ _ := by gcongr; exact hs ▸ le_iSup (fun k => ∑ j ∈ Finset.range (k + 1), w j) k
  · rw [hs, ENNReal.mul_iSup]
    apply iSup_le
    intro k
    rw [h k]
    exact le_self_add

/-- On a finite time interval the integrated remainder in the count balance
can be removed whenever its integral tends to zero. -/
theorem continuousShiftBalance_limit (p : ℝ≥0∞) (μ : Measure ContinuousPoints)
    (ν : Measure ℝ≥0) (f q : ℝ≥0 → ℝ≥0∞) {A : Set ContinuousPoints} (hA : MeasurableSet A)
    (r : ℕ → ℝ≥0 → ℝ≥0∞) (hr : ∀ k, Measurable (r k))
    (hrem : Tendsto (fun k => ∫⁻ t, r k t ∂ν) atTop (𝓝 0))
    (hb : ∀ᵐ t ∂ν, ∀ k, q t * μ A = (p * f t) *
      (∑ j ∈ Finset.range (k + 1), p⁻¹ ^ j * continuousShiftSlice μ t j A) + r k t) :
    ∀ᵐ t ∂ν, q t * μ A = (p * f t) * continuousWeightedShift p t μ A := by
  filter_upwards [hb, ae_iInf_eq_zero_of_lintegral_tendsto ν r hr hrem] with t ht hzero
  exact unweighted_eq_weighted_limit p μ t (f t) (q t) hA (fun k => r k t) hzero ht

/-- A positive service density at a time with the count balance implies a
finite weighted measure there, even before taking the remainder limit. -/
theorem continuousWeightedShift_finite_of_balance (p : ℝ≥0∞) (μ : Measure ContinuousPoints)
    [IsProbabilityMeasure μ] (t : ℝ≥0) (f q : ℝ≥0∞) (hp : p ≠ 0) (hpt : p ≠ ⊤)
    (hf : f ≠ 0) (hft : f ≠ ⊤) (hqt : q ≠ ⊤) (r : ℕ → ℝ≥0∞)
    (h : ∀ k, q = (p * f) * (∑ j ∈ Finset.range (k + 1),
      p⁻¹ ^ j * continuousShiftSlice μ t j univ) + r k) : continuousWeightedShift p t μ univ ≠ ⊤ := by
  have hm : (p * f) * continuousWeightedShift p t μ univ ≤ q := by
    rw [continuousWeightedShift_apply p μ t MeasurableSet.univ,
      ENNReal.tsum_eq_iSup_nat' (tendsto_add_atTop_nat 1), ENNReal.mul_iSup]
    exact iSup_le fun k => (le_self_add (b := r k)).trans_eq (h k).symm
  have h0 : p * f ≠ 0 := mul_ne_zero hp hf
  have hT : p * f ≠ ⊤ := ENNReal.mul_ne_top hpt hft
  have h := mul_le_mul' (le_refl (p * f)⁻¹) hm
  rw [ENNReal.inv_mul_cancel_left h0 hT] at h
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simpa using h0) hqt) h

/-- The weighted tail probability controlling the integrated remainder
tends to zero when the weighted measure is finite at the horizon. -/
theorem continuousCount_weighted_tail_tendsto (p : ℝ≥0∞) (μ : Measure ContinuousPoints)
    (hp : p ≤ 1) (L : ℝ≥0) (hL : continuousWeightedShift p L μ univ ≠ ⊤) :
    Tendsto (fun k : ℕ => p⁻¹ ^ k * μ {a | k < continuousCount L a}) atTop (𝓝 0) := by
  have hm : Measurable (continuousCount L) := measurable_continuousCount.comp measurable_prodMk_left
  have hg : Measurable (fun a => p⁻¹ ^ continuousCount L a) :=
    (measurable_of_countable (fun k : ℕ => p⁻¹ ^ k)).comp hm
  have hfin : (∫⁻ a, p⁻¹ ^ continuousCount L a ∂μ) ≠ ⊤ := by
    have hmsh : Measurable (continuousPointShift L) := measurable_continuousPointShift.comp measurable_prodMk_left
    rw [continuousWeightedShift, Measure.map_apply hmsh
      MeasurableSet.univ, preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hL
    exact hL
  let g (k : ℕ) (a : ContinuousPoints) := if k < continuousCount L a then p⁻¹ ^ k else 0
  have hgm (k : ℕ) : Measurable (g k) := by
    apply Measurable.ite (measurableSet_lt measurable_const hm) measurable_const measurable_const
  have hb (k : ℕ) : ∀ᵐ a ∂μ, g k a ≤ p⁻¹ ^ continuousCount L a := by
    apply ae_of_all
    intro a
    unfold g
    split_ifs with h
    · exact pow_le_pow_right₀ (ENNReal.one_le_inv.mpr hp) h.le
    · exact zero_le
  have hlim : ∀ᵐ a ∂μ, Tendsto (g · a) atTop (𝓝 0) := by
    apply ae_of_all
    intro a
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (continuousCount L a)] with k hk
    simp [g, not_lt_of_ge hk]
  have hh := tendsto_lintegral_of_dominated_convergence _ hgm hb hfin hlim
  have he (k : ℕ) : (∫⁻ a, g k a ∂μ) = p⁻¹ ^ k * μ {a | k < continuousCount L a} := by
    have he' : g k = Set.indicator {a | k < continuousCount L a} (fun _ => p⁻¹ ^ k) := by
      funext a
      simp [g, Set.indicator]
    rw [he',
      lintegral_indicator (measurableSet_lt measurable_const hm), lintegral_const, Measure.restrict_apply_univ]
  simpa only [he, lintegral_zero] using hh

/-- The residual term from arrivals with no initial zeros. The density is
evaluated at the service duration that produces the specified time. -/
noncomputable def continuousBalanceRemainder (p : ℝ≥0∞) (μ : Measure ContinuousPoints)
    (f : ℝ → ℝ≥0∞) (A : Set ContinuousPoints) (k : ℕ) (t : ℝ≥0) : ℝ≥0∞ :=
  p⁻¹ ^ k * ∫⁻ a, (if continuousCount t a = k + 1 ∧ continuousPointShift t a ∈ A
                    then f ((t : ℝ) - a.val 0) else 0) ∂μ

private theorem measurable_remainderIntegrand (f : ℝ → ℝ≥0∞) (hf : Measurable f)
    {A : Set ContinuousPoints} (hA : MeasurableSet A) (k : ℕ) :
    Measurable (fun z : ℝ≥0 × ContinuousPoints =>
      if continuousCount z.1 z.2 = k + 1 ∧ continuousPointShift z.1 z.2 ∈ A
      then f ((z.1 : ℝ) - z.2.val 0) else 0) := by
  have h₁ : MeasurableSet {z : ℝ≥0 × ContinuousPoints | continuousCount z.1 z.2 = k + 1} :=
    measurableSet_eq_fun measurable_continuousCount measurable_const
  have h₂ : MeasurableSet {z : ℝ≥0 × ContinuousPoints | continuousPointShift z.1 z.2 ∈ A} :=
    measurable_continuousPointShift hA
  have htime : Measurable (fun z : ℝ≥0 × ContinuousPoints => (z.1 : ℝ)) :=
    NNReal.continuous_coe.measurable.comp measurable_fst
  have hfirst : Measurable (fun z : ℝ≥0 × ContinuousPoints => (z.2.val 0 : ℝ)) :=
    NNReal.continuous_coe.measurable.comp ((measurable_pi_apply 0).comp
      (measurable_subtype_coe.comp measurable_snd))
  exact (hf.comp (htime.sub hfirst)).ite (h₁.inter h₂) measurable_const

theorem measurable_continuousBalanceRemainder (p : ℝ≥0∞) (μ : Measure ContinuousPoints)
    [IsFiniteMeasure μ] (f : ℝ → ℝ≥0∞) (hf : Measurable f)
    {A : Set ContinuousPoints} (hA : MeasurableSet A) (k : ℕ) :
    Measurable (continuousBalanceRemainder p μ f A k) :=
  measurable_const.mul (measurable_remainderIntegrand f hf hA k).lintegral_prod_right'

private theorem continuousBalanceRemainder_integral_le (p : ℝ≥0∞) (μ : Measure ContinuousPoints)
    [IsFiniteMeasure μ] (f : ℝ → ℝ≥0∞) (hf : Measurable f) (hprob : ∫⁻ t, f t = 1)
    {A : Set ContinuousPoints} (hA : MeasurableSet A) (k : ℕ) (L : ℝ≥0) :
    (∫⁻ t in Iic L, continuousBalanceRemainder p μ f A k t ∂(volume.comap ((↑) : ℝ≥0 → ℝ))) ≤
       p⁻¹ ^ k * μ {a | k < continuousCount L a} := by
  let ν : Measure ℝ≥0 := (volume.comap ((↑) : ℝ≥0 → ℝ)).restrict (Iic L)
  have hcoe : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) := MeasurableEmbedding.subtype_coe measurableSet_Ici
  have hν : IsFiniteMeasure ν := by
    constructor
    dsimp [ν]
    rw [Measure.restrict_apply_univ, hcoe.comap_apply _ _]
    exact (measure_mono (show ((↑) : ℝ≥0 → ℝ) '' Iic L ⊆ Icc (0 : ℝ) L from
      by rintro _ ⟨x, hx, rfl⟩; exact ⟨x.2, hx⟩)).trans_lt isCompact_Icc.measure_lt_top
  let g (z : ℝ≥0 × ContinuousPoints) :=
    if continuousCount z.1 z.2 = k + 1 ∧ continuousPointShift z.1 z.2 ∈ A
    then f ((z.1 : ℝ) - z.2.val 0) else 0
  have hg : Measurable g := measurable_remainderIntegrand f hf hA k
  change (∫⁻ t, p⁻¹ ^ k * (∫⁻ a, g (t, a) ∂μ) ∂ν) ≤ _
  have hswap := lintegral_lintegral_swap (μ := ν) (ν := μ)
    (f := fun t a => g (t, a)) hg.aemeasurable
  rw [lintegral_const_mul _ hg.lintegral_prod_right', hswap]
  refine mul_le_mul' le_rfl ?_
  have hs : MeasurableSet {a : ContinuousPoints | k < continuousCount L a} :=
    measurableSet_lt measurable_const (measurable_continuousCount.comp measurable_prodMk_left)
  rw [← lintegral_indicator_one hs]
  apply lintegral_mono
  intro a
  by_cases ha : k < continuousCount L a
  · rw [Set.indicator_of_mem (show a ∈ {a : ContinuousPoints | k < continuousCount L a} from ha)]
    calc
      _ ≤ ∫⁻ t, f ((t : ℝ) - a.val 0) ∂ν := lintegral_mono (fun _ => by dsimp [g]; split_ifs <;> simp)
      _ ≤ ∫⁻ t, f (t - a.val 0) := by
        apply (lintegral_mono' Measure.restrict_le_self le_rfl).trans
        let x : ℝ := a.val 0
        change (∫⁻ t : {t : ℝ // t ∈ Ici 0}, f (t.val - x) ∂volume.comap Subtype.val) ≤
          ∫⁻ t, f (t - x)
        rw [lintegral_subtype_comap (μ := volume) measurableSet_Ici (fun t => f (t - x))]
        exact lintegral_mono' Measure.restrict_le_self le_rfl
      _ = 1 := (lintegral_sub_right_eq_self f (a.val 0 : ℝ)).trans hprob
  · rw [Set.indicator_of_notMem (show a ∉ {a : ContinuousPoints | k < continuousCount L a} from ha)]
    apply nonpos_iff_eq_zero.mpr
    apply (lintegral_eq_zero_iff (hg.comp measurable_prodMk_right)).mpr
    filter_upwards [ae_restrict_mem (μ := volume.comap ((↑) : ℝ≥0 → ℝ))
      (measurableSet_Iic (a := L))] with t ht
    have hle : continuousCount t a ≤ continuousCount L a := continuousCount_mono a ht
    have hn : continuousCount t a ≠ k + 1 := by omega
    simp [g, hn]

/-- The remainder contributed by configurations with no initial zeros
vanishes in integrated mass on each horizon with finite weighted mass. -/
theorem continuousBalanceRemainder_tendsto (p : ℝ≥0∞) (μ : Measure ContinuousPoints)
    [IsFiniteMeasure μ] (hp : p ≤ 1) (f : ℝ → ℝ≥0∞) (hf : Measurable f)
    (hprob : ∫⁻ t, f t = 1) (L : ℝ≥0) (hL : continuousWeightedShift p L μ univ ≠ ⊤)
    {A : Set ContinuousPoints} (hA : MeasurableSet A) :
    Tendsto (fun k => ∫⁻ t in Iic L, continuousBalanceRemainder p μ f A k t ∂
      (volume.comap ((↑) : ℝ≥0 → ℝ))) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (continuousCount_weighted_tail_tendsto p μ hp L hL) (fun _ => zero_le)
    (fun k => continuousBalanceRemainder_integral_le p μ f hf hprob hA k L)

private theorem weighted_measure_of_pointwise_balance (p f q : ℝ≥0∞)
    (μ : Measure ContinuousPoints) [IsProbabilityMeasure μ] (t : ℝ≥0)
    (D : Set (Set ContinuousPoints)) (hgen : MeasurableSpace.generateFrom D = inferInstanceAs (MeasurableSpace ContinuousPoints))
    (hpi : IsPiSystem D) (huniv : univ ∈ D)
    (hc0 : p * f ≠ 0) (hcT : p * f ≠ ⊤) (hqT : q ≠ ⊤)
    (hp : p ≤ 1)
    (hfinit : continuousWeightedShift p t μ univ ≠ ⊤)
    (h : ∀ B ∈ D, q * μ B = (p * f) * continuousWeightedShift p t μ B) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ continuousWeightedShift p t μ = c • μ := by
  let c := (p * f)⁻¹ * q
  have he (B : Set ContinuousPoints) (hB : B ∈ D) :
      continuousWeightedShift p t μ B = (c • μ) B := by
    have hh := congrArg (fun x : ℝ≥0∞ => (p * f)⁻¹ * x) (h B hB)
    rw [ENNReal.inv_mul_cancel_left hc0 hcT] at hh
    rw [← hh, Measure.smul_apply, smul_eq_mul, mul_assoc]
  have hW : IsFiniteMeasure (continuousWeightedShift p t μ) := ⟨hfinit.lt_top⟩
  have hEq := ext_of_generate_finite D hgen.symm hpi he (he univ huniv)
  have hcT' : c ≠ ⊤ := ENNReal.mul_ne_top (by simp [hc0]) hqT
  have hc0' : c ≠ 0 := by
    intro hz
    have hj := continuousWeightedShift_mass_mono hp μ (show 0 ≤ t from zero_le)
    change continuousWeightedShift p 0 μ univ ≤ continuousWeightedShift p t μ univ at hj
    rw [continuousWeightedShift_zero, measure_univ, hEq, hz, zero_smul, Measure.coe_zero, Pi.zero_apply] at hj
    exact (not_le_of_gt zero_lt_one) hj
  exact ⟨c, hc0', hcT', hEq⟩

/-- The count balance on finite horizons gives an exponential weighted
time-shift law and an almost-everywhere density tilt. -/
theorem continuousBalance_exponential_tilt (p : ℝ≥0∞) (hp : 0 < p) (hp1 : p < 1)
    (μ : Measure ContinuousPoints) [IsProbabilityMeasure μ]
    (f : ℝ → ℝ≥0∞) (hf : Measurable f) (hprob : ∫⁻ t, f t = 1)
    (q : ℝ≥0 → ℝ≥0∞)
    (D : Set (Set ContinuousPoints)) (hD : D.Countable)
    (hgen : MeasurableSpace.generateFrom D = inferInstanceAs (MeasurableSpace ContinuousPoints))
    (hpi : IsPiSystem D) (hu : univ ∈ D)
    (ν : Measure ℝ≥0) (hν : ν = volume.comap ((↑) : ℝ≥0 → ℝ))
    (hfinite : ∀ᵐ t : ℝ≥0 ∂ν, f t ≠ ⊤ ∧ q t ≠ ⊤)
    (hsupport : ∀ L : ℝ≥0, 0 < L → 0 < ν (Ioc 0 L ∩ {t : ℝ≥0 | 0 < f t}))
    (hb : ∀ B ∈ D, ∀ᵐ t ∂ν, ∀ k, q t * μ B = (p * f t) *
      (∑ j ∈ Finset.range (k + 1), p⁻¹ ^ j * continuousShiftSlice μ t j B) +
        continuousBalanceRemainder p μ f B k t) :
    ∃ γ : ℝ, 0 ≤ γ ∧
      (∀ t : ℝ≥0, continuousWeightedShift p t μ = ENNReal.ofReal (Real.exp (γ * t)) • μ) ∧
      ∀ᵐ t ∂ν, q t = p * ENNReal.ofReal (Real.exp (γ * t)) * f t := by
  have hB (B : Set ContinuousPoints) (hB : B ∈ D) : MeasurableSet B := by
    exact Eq.mp (congrArg (fun m => @MeasurableSet ContinuousPoints m B) hgen)
      (MeasurableSpace.measurableSet_generateFrom hB)
  have hqGood : ∀ᵐ t ∂ν, ∀ k, q t = (p * f t) * (∑ j ∈ Finset.range (k + 1),
      p⁻¹ ^ j * continuousShiftSlice μ t j univ) + continuousBalanceRemainder p μ f univ k t := by
    simpa only [measure_univ, mul_one] using hb univ hu
  have hfiniteAt : ∀ᵐ t : ℝ≥0 ∂ν, 0 < f t → continuousWeightedShift p t μ univ ≠ ⊤ := by
    filter_upwards [hfinite, hqGood] with t ht hbal hft
    exact continuousWeightedShift_finite_of_balance p μ t (f t) (q t) hp.ne'
      (hp1.trans ENNReal.one_lt_top).ne hft.ne' ht.1 ht.2 _ hbal
  have hsome : ∃ L : ℝ≥0, 0 < L ∧ continuousWeightedShift p L μ univ ≠ ⊤ := by
    have hh : ∀ᶠ t : ℝ≥0 in ae ν, 0 < f t → continuousWeightedShift p t μ univ ≠ ⊤ := hfiniteAt
    obtain ⟨L, hL, hfin⟩ := (frequently_ae_iff.mpr (hsupport 1 zero_lt_one).ne').and_eventually hh |>.exists
    exact ⟨L, hL.1.1, hfin hL.2⟩
  obtain ⟨L, hLp, hL⟩ := hsome
  have hlimit (T : ℝ≥0) (hT : continuousWeightedShift p T μ univ ≠ ⊤)
      (B : Set ContinuousPoints) (hB' : B ∈ D) :
      ∀ᵐ t ∂(ν.restrict (Iic T)), q t * μ B = (p * f t) * continuousWeightedShift p t μ B := by
    apply continuousShiftBalance_limit p μ _ (fun t => f t) q (hB B hB')
      (continuousBalanceRemainder p μ f B)
    · exact measurable_continuousBalanceRemainder p μ f hf (hB B hB')
    · rw [hν]
      exact continuousBalanceRemainder_tendsto p μ hp1.le f hf hprob T hT (hB B hB')
    · exact ae_mono Measure.restrict_le_self (hb B hB')
  have hlocal : ∀ᵐ t : ℝ≥0 ∂(ν.restrict (Iic L)), f t ≠ ⊤ ∧ q t ≠ ⊤ ∧
      (∀ B ∈ D, q t * μ B = (p * f t) * continuousWeightedShift p t μ B) := by
    have ha := (ae_ball_iff hD).mpr (fun B h => hlimit L hL B h)
    have hf' : ∀ᵐ t : ℝ≥0 ∂(ν.restrict (Iic L)), f t ≠ ⊤ ∧ q t ≠ ⊤ :=
      ae_mono Measure.restrict_le_self hfinite
    exact (hf'.and ha).mono (fun _ h => ⟨h.1.1, h.1.2, h.2⟩)
  let Bad : Set ℝ≥0 := {t | ¬ (f t ≠ ⊤ ∧ q t ≠ ⊤ ∧
    (∀ B ∈ D, q t * μ B = (p * f t) * continuousWeightedShift p t μ B))}
  let V := ν.restrict (Iic L)
  obtain ⟨N, hBN, hNm, hN0⟩ := exists_measurable_superset_of_null (show V Bad = 0 from ae_iff.mp hlocal)
  let A : Set ℝ≥0 := (Ioc 0 L ∩ {t | 0 < f t}) \ N
  have hmA : MeasurableSet A := (measurableSet_Ioc.inter
    (measurableSet_lt measurable_const (hf.comp NNReal.continuous_coe.measurable))).diff hNm
  have hApos : 0 < ν A := by
    have hNA : ν (N ∩ Iic L) = 0 := by rwa [Measure.restrict_apply hNm] at hN0
    have he : A = (Ioc 0 L ∩ {t | 0 < f t}) \ (N ∩ Iic L) := by
      ext t; change (_ ∧ t ∉ N) ↔ (_ ∧ ¬ (t ∈ N ∧ t ≤ L)); simp only [mem_inter_iff, mem_Ioc, mem_ofPred_eq]; tauto
    rw [he, measure_sdiff_null hNA]
    exact hsupport L hLp
  have hcoe : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) := MeasurableEmbedding.subtype_coe measurableSet_Ici
  have hmReal : 0 < volume (((↑) : ℝ≥0 → ℝ) '' A) := by rwa [hν, hcoe.comap_apply _ _] at hApos
  obtain ⟨γ, hγ, heigen⟩ := continuousWeightedShift_exponential p hp1.le μ A
    (hcoe.measurableSet_image.mpr hmA) hmReal (by
      intro t ht
      have hg : t ∉ Bad := fun h => ht.2 (hBN h)
      have hh : f t ≠ ⊤ ∧ q t ≠ ⊤ ∧ (∀ B ∈ D, q t * μ B = (p * f t) * continuousWeightedShift p t μ B) :=
        not_not.mp hg
      exact weighted_measure_of_pointwise_balance p (f t) (q t) μ t D hgen hpi hu
        (mul_ne_zero hp.ne' ht.1.2.ne') (ENNReal.mul_ne_top (hp1.trans ENNReal.one_lt_top).ne hh.1)
        hh.2.1 hp1.le (ne_top_of_le_ne_top hL (continuousWeightedShift_mass_mono hp1.le μ ht.1.1.2)) hh.2.2)
  refine ⟨γ, hγ, heigen, ?_⟩
  have hall (n : ℕ) : ∀ᵐ t ∂(ν.restrict (Iic (n : ℝ≥0))), q t =
      p * ENNReal.ofReal (Real.exp (γ * t)) * f t := by
    have hfin : continuousWeightedShift p (n : ℝ≥0) μ univ ≠ ⊤ := by
      rw [heigen, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
      exact ENNReal.ofReal_ne_top
    filter_upwards [hlimit (n : ℝ≥0) hfin univ hu] with t ht
    rw [heigen, measure_univ, mul_one, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one] at ht
    simpa only [mul_right_comm] using ht
  have hcover : (⋃ n : ℕ, Iic (n : ℝ≥0)) = univ := by
    ext t
    simp only [mem_iUnion, mem_Iic, mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_gt t
    exact ⟨n, hn.le⟩
  have h := (ae_restrict_iUnion_iff (μ := ν) (fun n : ℕ => Iic (n : ℝ≥0))
    (fun t => q t = p * ENNReal.ofReal (Real.exp (γ * t)) * f t)).mpr hall
  rwa [hcover, Measure.restrict_univ] at h

end FifoFeedback
