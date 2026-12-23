module

public import FifoFeedback.ContinuousMixture
public import FifoFeedback.RelativeEntropyVariational
public import FifoFeedback.ContinuousUniform
public import FifoFeedback.Optimizer
public import Mathlib.Topology.Semicontinuity.Basic

@[expose] public section


/-! # Existence, concavity, and support of the continuous additive optimum -/

namespace FifoFeedback

open MeasureTheory InformationTheory Filter Set
open scoped ENNReal NNReal Topology BoundedContinuousFunction

def continuousIdleBudget (m : ℝ) : Set (ProbabilityMeasure ℝ≥0) :=
  {P | continuousMean (P : Measure ℝ≥0) ≤ ENNReal.ofReal m}

noncomputable def truncatedTime (N : ℕ) : ℝ≥0 →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun t => min (t : ℝ) N, NNReal.continuous_coe.min continuous_const⟩ N (fun x y => by
      rw [Real.dist_eq]
      change |min (x : ℝ) N - min (y : ℝ) N| ≤ N
      have hx0 : 0 ≤ min (x : ℝ) N := le_min x.coe_nonneg (Nat.cast_nonneg N)
      have hy0 : 0 ≤ min (y : ℝ) N := le_min y.coe_nonneg (Nat.cast_nonneg N)
      have hx1 := min_le_right (x : ℝ) (N : ℝ)
      have hy1 := min_le_right (y : ℝ) (N : ℝ)
      exact abs_le.mpr ⟨by linarith, by linarith⟩)

theorem continuousMean_eq_iSup (P : Measure ℝ≥0) [IsFiniteMeasure P] :
    continuousMean P = ⨆ N : ℕ, ENNReal.ofReal (∫ t, truncatedTime N t ∂P) := by
  let f (N : ℕ) (t : ℝ≥0) := ENNReal.ofReal (truncatedTime N t)
  have hfm (N : ℕ) : Measurable (f N) := (truncatedTime N).continuous.measurable.ennreal_ofReal
  have hmono : Monotone f := fun a b hab t =>
    ENNReal.ofReal_le_ofReal (min_le_min le_rfl (by exact_mod_cast hab))
  have hsup (t : ℝ≥0) : (⨆ N, f N t) = (t : ℝ≥0∞) := by
    apply le_antisymm
    · exact iSup_le fun N => by
        rw [← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal (min_le_left _ _)
    · obtain ⟨N, hN⟩ := exists_nat_gt (t : ℝ)
      have h : f N t = (t : ℝ≥0∞) := by
        change ENNReal.ofReal (min (t : ℝ) N) = _
        rw [min_eq_left hN.le, ENNReal.ofReal_coe_nnreal]
      exact h ▸ le_iSup (fun N => f N t) N
  have htr (N : ℕ) : Integrable (truncatedTime N) P := (truncatedTime N).integrable P
  unfold continuousMean
  simp_rw [← hsup]
  rw [lintegral_iSup hfm hmono]
  congr 1
  funext N
  symm
  exact ofReal_integral_eq_lintegral_ofReal (htr N)
    (ae_of_all _ fun t => le_min t.coe_nonneg (Nat.cast_nonneg N))

theorem isClosed_continuousIdleBudget (m : ℝ) : IsClosed (continuousIdleBudget m) := by
  have he : continuousIdleBudget m =
      ⋂ N : ℕ, {P : ProbabilityMeasure ℝ≥0 |
        ENNReal.ofReal (∫ t, truncatedTime N t ∂(P : Measure ℝ≥0)) ≤ ENNReal.ofReal m} := by
    ext P
    simp only [continuousIdleBudget, Set.mem_ofPred_eq, mem_iInter, continuousMean_eq_iSup,
      iSup_le_iff]
  rw [he]
  exact isClosed_iInter fun N => isClosed_le
    (ENNReal.continuous_ofReal.comp
      (ProbabilityMeasure.continuous_integral_boundedContinuousFunction (truncatedTime N)))
    continuous_const

theorem isCompact_continuousIdleBudget (m : ℝ) : IsCompact (continuousIdleBudget m) := by
  let B := ENNReal.ofReal m
  have ht : IsTightMeasureSet {((P : ProbabilityMeasure ℝ≥0) : Measure ℝ≥0) |
      P ∈ continuousIdleBudget m} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    have hpos : ε ≠ 0 := hε.ne'
    by_cases htop : ε = ⊤
    · exact ⟨∅, isCompact_empty, fun _ _ => htop ▸ le_top⟩
    let b : ℝ≥0 := B.toNNReal / ε.toNNReal + 1
    have hb : 0 < b := by dsimp [b]; positivity
    have hIc : Iic b = Icc 0 b := by ext t; simp
    refine ⟨Iic b, hIc ▸ isCompact_Icc, ?_⟩
    rintro _ ⟨P, hP, rfl⟩
    have hmark := mul_meas_ge_le_lintegral (μ := (P : Measure ℝ≥0))
      measurable_coe_nnreal_ennreal (b : ℝ≥0∞)
    change (b : ℝ≥0∞) * (P : Measure ℝ≥0) {t | (b : ℝ≥0∞) ≤ (t : ℝ≥0∞)} ≤
      continuousMean (P : Measure ℝ≥0) at hmark
    have hs : (Iic b)ᶜ ⊆ {t : ℝ≥0 | (b : ℝ≥0∞) ≤ (t : ℝ≥0∞)} := by
      intro t ht
      exact ENNReal.coe_le_coe.mpr (lt_of_not_ge (show ¬ t ≤ b from ht)).le
    have hbound : (b : ℝ≥0∞) * (P : Measure ℝ≥0) (Iic b)ᶜ ≤
        continuousMean (P : Measure ℝ≥0) := by
      refine le_trans ?_ hmark
      exact mul_le_mul' le_rfl (measure_mono hs)
    have hbud : continuousMean (P : Measure ℝ≥0) ≤ B := hP
    have hB : B ≤ (b : ℝ≥0∞) * ε := by
      rw [← ENNReal.coe_toNNReal (show B ≠ ⊤ from ENNReal.ofReal_ne_top),
        ← ENNReal.coe_toNNReal htop, ← ENNReal.coe_mul, ENNReal.coe_le_coe]
      have hepos : ε.toNNReal ≠ 0 := fun h => hpos (by rw [← ENNReal.coe_toNNReal htop, h, ENNReal.coe_zero])
      dsimp [b]
      rw [add_mul, div_mul_cancel₀ _ hepos, one_mul]
      exact le_self_add
    exact (ENNReal.mul_le_mul_iff_right (by exact_mod_cast hb.ne') ENNReal.coe_ne_top).mp
      ((hbound.trans hbud).trans hB)
  exact (isClosed_continuousIdleBudget m).closure_eq ▸ isCompact_closure_of_isTightMeasureSet ht

noncomputable def continuousAdditiveOutputLaw (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : ProbabilityMeasure ℝ≥0) : ProbabilityMeasure ℝ≥0 :=
  (P.prod ⟨F, inferInstance⟩).map (fun p => p.1 + p.2)

@[simp]
theorem continuousAdditiveOutputLaw_val (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : ProbabilityMeasure ℝ≥0) :
    ((continuousAdditiveOutputLaw F P : ProbabilityMeasure ℝ≥0) : Measure ℝ≥0) =
      continuousAdditiveOutput (P : Measure ℝ≥0) F := rfl

theorem continuous_continuousAdditiveOutputLaw (F : Measure ℝ≥0) [IsProbabilityMeasure F] :
    Continuous (continuousAdditiveOutputLaw F) := by
  exact (ProbabilityMeasure.continuous_map (f := fun p : ℝ≥0 × ℝ≥0 => p.1 + p.2) (continuous_fst.add continuous_snd)).comp
    (ProbabilityMeasure.continuous_prod.comp (continuous_id.prodMk continuous_const))

theorem continuousEntropy_usc_mean_bound (B : ℝ) :
    UpperSemicontinuousOn (fun P : ProbabilityMeasure ℝ≥0 =>
      continuousEntropy (P : Measure ℝ≥0))
      {P | continuousMean (P : Measure ℝ≥0) ≤ ENNReal.ofReal B ∧
        ContinuousFiniteEntropy (P : Measure ℝ≥0)} := by
  apply UpperSemicontinuousOn.of_frequently
  intro P hP y hy
  let S := {Q : ProbabilityMeasure ℝ≥0 | continuousMean (Q : Measure ℝ≥0) ≤
    ENNReal.ofReal B ∧ ContinuousFiniteEntropy (Q : Measure ℝ≥0)}
  let l := 𝓝[S] P ⊓ 𝓟 {Q | y ≤ continuousEntropy (Q : Measure ℝ≥0)}
  haveI : NeBot l := frequently_iff_neBot.mp hy
  have hlim : Tendsto (fun Q : ProbabilityMeasure ℝ≥0 => Q) l (𝓝 P) :=
    inf_le_left.trans nhdsWithin_le_nhds
  have hS : ∀ᶠ Q in l, Q ∈ S := (eventually_mem_nhdsWithin : ∀ᶠ Q in 𝓝[S] P, Q ∈ S).filter_mono inf_le_left
  have hy' : ∀ᶠ Q : ProbabilityMeasure ℝ≥0 in l, y ≤ continuousEntropy (Q : Measure ℝ≥0) :=
    (eventually_principal.mpr (fun _ h => h)).filter_mono inf_le_right
  have hB : 0 ≤ max B 0 := le_max_right _ _
  have hPf := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hP.1
  have hbound (η : ℝ) (hη : 0 < η) :
      y ≤ continuousEntropy (P : Measure ℝ≥0) +
        η * (max B 0 - (continuousMean (P : Measure ℝ≥0)).toReal) := by
    let E : ProbabilityMeasure ℝ≥0 := ⟨continuousExponential η,
      continuousExponential_isProbabilityMeasure η hη⟩
    have hQ : ∀ᶠ Q : ProbabilityMeasure ℝ≥0 in l,
        klDiv (Q : Measure ℝ≥0) (E : Measure ℝ≥0) ≤
          ENNReal.ofReal (-y - Real.log η + η * max B 0) := by
      filter_upwards [hS, hy'] with Q hq hyq
      have hQf := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hq.1
      obtain ⟨hfin, h⟩ := klDiv_exponential_finite (Q : Measure ℝ≥0) hq.2 hQf η hη
      change klDiv (Q : Measure ℝ≥0) (continuousExponential η) ≤ _
      rw [← ENNReal.ofReal_toReal hfin, h]
      apply ENNReal.ofReal_le_ofReal
      have hqm := ENNReal.toReal_mono ENNReal.ofReal_ne_top hq.1
      rw [ENNReal.toReal_ofReal'] at hqm
      linarith only [hyq, mul_le_mul_of_nonneg_left hqm hη.le]
    have hr : ((P : Measure ℝ≥0) + (E : Measure ℝ≥0)).WeaklyRegular :=
      Measure.WeaklyRegular.of_pseudoMetrizableSpace_of_isFiniteMeasure _
    have h := klDiv_le_of_weak_tendsto hlim (tendsto_const_nhds (x := E)) hQ
    obtain ⟨_, he⟩ := klDiv_exponential_finite (P : Measure ℝ≥0) hP.2 hPf η hη
    have hnon : 0 ≤ -y - Real.log η + η * max B 0 := by
      obtain ⟨Q, hq, hyq⟩ := (hS.and hy').exists
      have hQf := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hq.1
      have hz := continuousEntropy_le_exponential_bound (Q : Measure ℝ≥0) hq.2 hQf η hη
      have hqm := ENNReal.toReal_mono ENNReal.ofReal_ne_top hq.1
      rw [ENNReal.toReal_ofReal'] at hqm
      linarith only [hz, hyq, mul_le_mul_of_nonneg_left hqm hη.le]
    have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    change (klDiv (P : Measure ℝ≥0) (continuousExponential η)).toReal ≤ _ at ht
    rw [he, ENNReal.toReal_ofReal hnon] at ht
    linarith
  by_contra! hp
  let d := max B 0 - (continuousMean (P : Measure ℝ≥0)).toReal
  have hd : 0 ≤ d := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hP.1
    rw [ENNReal.toReal_ofReal'] at h
    linarith
  have hδ : 0 < y - continuousEntropy (P : Measure ℝ≥0) := sub_pos.mpr hp
  let η := (y - continuousEntropy (P : Measure ℝ≥0)) / (d + 1)
  have hη : 0 < η := by dsimp [η]; positivity
  have ht := hbound η hη
  have he : η * (d + 1) = y - continuousEntropy (P : Measure ℝ≥0) := by
    dsimp [η]; field_simp
  change y ≤ continuousEntropy (P : Measure ℝ≥0) + η * d at ht
  nlinarith only [he, ht, hη]

theorem continuousMean_dirac (t : ℝ≥0) : continuousMean (Measure.dirac t) = t := by
  rw [continuousMean, lintegral_dirac' _ measurable_coe_nnreal_ennreal]

theorem continuousAdditiveOutput_dirac (F : Measure ℝ≥0) [IsProbabilityMeasure F] (t : ℝ≥0) :
    continuousAdditiveOutput (Measure.dirac t) F = continuousServiceTranslate F t := by
  ext B hB
  have hm : Measurable (fun z : ℝ≥0 × ℝ≥0 => z.1 + z.2) := measurable_fst.add measurable_snd
  have ht : Measurable (fun s : ℝ≥0 => t + s) := measurable_const.add measurable_id
  rw [continuousAdditiveOutput, continuousServiceTranslate, Measure.map_apply hm hB,
    Measure.prod_apply (hm hB), lintegral_dirac' _ (measurable_measure_prodMk_left (hm hB)),
    Measure.map_apply ht hB]
  rfl

private theorem continuousAdditiveOutput_zero (F : Measure ℝ≥0) [IsProbabilityMeasure F] :
    continuousAdditiveOutput (Measure.dirac 0) F = F := by
  rw [continuousAdditiveOutput_dirac, continuousServiceTranslate]
  exact (Measure.map_congr (ae_of_all F (fun t => zero_add t))).trans Measure.map_id

noncomputable def continuousOptimum (F : Measure ℝ≥0) [IsProbabilityMeasure F] (m : ℝ) : ℝ :=
  sSup ((fun P : ProbabilityMeasure ℝ≥0 => continuousEntropy (continuousAdditiveOutput
    (P : Measure ℝ≥0) F) - continuousEntropy F) '' continuousIdleBudget m)

theorem continuousOptimum_attained (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hF : ContinuousFiniteEntropy F) (hFm : continuousMean F ≠ ⊤) (m : ℝ) :
    ∃ W : ProbabilityMeasure ℝ≥0, W ∈ continuousIdleBudget m ∧
      continuousOptimum F m =
        continuousEntropy (continuousAdditiveOutput (W : Measure ℝ≥0) F) - continuousEntropy F ∧
      ∀ V ∈ continuousIdleBudget m, continuousEntropy (continuousAdditiveOutput
        (V : Measure ℝ≥0) F) - continuousEntropy F ≤ continuousOptimum F m := by
  let S := continuousIdleBudget m
  let f := fun P : ProbabilityMeasure ℝ≥0 => continuousEntropy (continuousAdditiveOutput
    (P : Measure ℝ≥0) F) - continuousEntropy F
  have hS : S.Nonempty := by
    refine ⟨⟨Measure.dirac 0, inferInstance⟩, ?_⟩
    change continuousMean (Measure.dirac (0 : ℝ≥0)) ≤ ENNReal.ofReal m
    simp [continuousMean_dirac]
  have hC := continuous_continuousAdditiveOutputLaw F
  have hmap : MapsTo (continuousAdditiveOutputLaw F) S
      {P : ProbabilityMeasure ℝ≥0 | continuousMean (P : Measure ℝ≥0) ≤
          ENNReal.ofReal (max m 0 + (continuousMean F).toReal) ∧
        ContinuousFiniteEntropy (P : Measure ℝ≥0)} := by
    intro W hW
    have hW' : continuousMean (W : Measure ℝ≥0) ≤ ENNReal.ofReal m := hW
    have hWm := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hW'
    change continuousMean (continuousAdditiveOutput (W : Measure ℝ≥0) F) ≤ _ ∧ _
    refine ⟨?_, (continuousAdditiveOutput_finiteEntropy _ F hF hWm hFm).1⟩
    rw [continuousMean_additiveOutput,
      ENNReal.ofReal_add (le_max_right m 0) ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hFm]
    exact add_le_add (hW'.trans (ENNReal.ofReal_le_ofReal (le_max_left m 0))) le_rfl
  have hUSC := (continuousEntropy_usc_mean_bound (max m 0 + (continuousMean F).toReal)).comp
    hC.continuousOn hmap
  have h := hUSC.add (continuous_const.continuousOn.upperSemicontinuousOn : UpperSemicontinuousOn
    (fun _ : ProbabilityMeasure ℝ≥0 => -continuousEntropy F) S)
  have hf : UpperSemicontinuousOn f S := by
    simpa only [f, sub_eq_add_neg, Function.comp_def, continuousAdditiveOutputLaw_val] using h
  obtain ⟨W, hW, hmax⟩ := hf.exists_isMaxOn hS (isCompact_continuousIdleBudget m)
  have hbound : BddAbove (f '' S) := ⟨f W, by
    rintro _ ⟨V, hV, rfl⟩
    exact hmax hV⟩
  have hEq : continuousOptimum F m = f W :=
    le_antisymm (csSup_le (hS.image f) (by rintro _ ⟨V, hV, rfl⟩; exact hmax hV))
      (le_csSup hbound (mem_image_of_mem f hW))
  exact ⟨W, hW, hEq, fun V hV => hEq ▸ hmax hV⟩


theorem continuousOptimum_le_score_bound (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hF : ContinuousFiniteEntropy F) (hFm : continuousMean F ≠ ⊤)
    {m η : ℝ} (hm : 0 ≤ m) (hη : 0 < η) :
    continuousOptimum F m ≤ η * (m + (continuousMean F).toReal) -
      Real.log η - continuousEntropy F := by
  obtain ⟨W, hW, hval, _⟩ := continuousOptimum_attained F hF hFm m
  have hWm := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hW
  have hw := ENNReal.toReal_mono ENNReal.ofReal_ne_top hW
  rw [ENNReal.toReal_ofReal hm] at hw
  let Q := continuousAdditiveOutput (W : Measure ℝ≥0) F
  have hmQ : continuousMean Q ≠ ⊤ := by
    rw [continuousMean_additiveOutput]
    exact ENNReal.add_ne_top.mpr ⟨hWm, hFm⟩
  have hb := continuousEntropy_le_exponential_bound Q
    (continuousAdditiveOutput_finiteEntropy _ _ hF hWm hFm).1 hmQ η hη
  rw [continuousMean_additiveOutput, ENNReal.toReal_add hWm hFm] at hb
  rw [hval]
  linarith only [hb, mul_le_mul_of_nonneg_left hw hη.le]

theorem continuousOptimum_mono (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hF : ContinuousFiniteEntropy F) (hFm : continuousMean F ≠ ⊤) :
    Monotone (continuousOptimum F) := by
  intro m b hmb
  obtain ⟨W, hW, hopt, _⟩ := continuousOptimum_attained F hF hFm m
  obtain ⟨_, _, _, hb⟩ := continuousOptimum_attained F hF hFm b
  rw [hopt]
  exact hb W (hW.trans (ENNReal.ofReal_le_ofReal hmb))

theorem continuousOptimum_concave (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hF : ContinuousFiniteEntropy F) (hFm : continuousMean F ≠ ⊤) :
    ConcaveOn ℝ (Ici 0) (continuousOptimum F) := by
  refine ⟨convex_Ici _, ?_⟩
  intro x hx y hy a b ha hb hab
  obtain ⟨W, hW, hxV, _⟩ := continuousOptimum_attained F hF hFm x
  obtain ⟨V, hV, hyV, _⟩ := continuousOptimum_attained F hF hFm y
  have hx0 : 0 ≤ x := hx
  have hy0 : 0 ≤ y := hy
  let t : unitInterval := ⟨b, hb, by linarith⟩
  let P := probabilityMixtureLaw t W V
  have ha' : 1 - (t : ℝ) = a := by dsimp [t]; linarith
  have hWm := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hW
  have hVm := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hV
  have hP : P ∈ continuousIdleBudget (a * x + b * y) := by
    change continuousMean (probabilityMixture t (W : Measure ℝ≥0) (V : Measure ℝ≥0)) ≤ _
    rw [continuousMean_mixture, ha', ENNReal.ofReal_add (mul_nonneg ha hx0) (mul_nonneg hb hy0),
      ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hb]
    exact add_le_add (mul_le_mul' le_rfl hW) (mul_le_mul' le_rfl hV)
  obtain ⟨_, _, _, hOP⟩ := continuousOptimum_attained F hF hFm (a * x + b * y)
  have hopt := hOP P hP
  let Q := continuousAdditiveOutput (W : Measure ℝ≥0) F
  let R := continuousAdditiveOutput (V : Measure ℝ≥0) F
  have hQm : continuousMean Q ≠ ⊤ := by
    rw [continuousMean_additiveOutput]
    exact ENNReal.add_ne_top.mpr ⟨hWm, hFm⟩
  have hRm : continuousMean R ≠ ⊤ := by
    rw [continuousMean_additiveOutput]
    exact ENNReal.add_ne_top.mpr ⟨hVm, hFm⟩
  have he := continuousEntropy_mixture_concave t Q R
    (continuousAdditiveOutput_finiteEntropy _ _ hF hWm hFm).1
    (continuousAdditiveOutput_finiteEntropy _ _ hF hVm hFm).1 hQm hRm
  change continuousEntropy (continuousAdditiveOutput
    (probabilityMixture t (W : Measure ℝ≥0) (V : Measure ℝ≥0)) F) - continuousEntropy F ≤ _ at hopt
  rw [continuousAdditiveOutput_mixture] at hopt
  rw [ha'] at he
  change a * continuousOptimum F x + b * continuousOptimum F y ≤ continuousOptimum F (a * x + b * y)
  change continuousOptimum F x = continuousEntropy Q - continuousEntropy F at hxV
  change continuousOptimum F y = continuousEntropy R - continuousEntropy F at hyV
  rw [hxV, hyV]
  change a * continuousEntropy Q + b * continuousEntropy R ≤ _ at he
  nlinarith only [he, hopt, congrArg (fun z : ℝ => z * continuousEntropy F) hab]

theorem continuousOptimum_unbounded (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hF : ContinuousFiniteEntropy F) (hFm : continuousMean F ≠ ⊤) :
    ∀ K : ℝ, ∃ x, 0 ≤ x ∧ K < continuousOptimum F x := by
  intro K
  let L : ℝ≥0 := ⟨Real.exp (K + continuousEntropy F + 1), Real.exp_nonneg _⟩
  have hL : 0 < L := Real.exp_pos _
  let U := continuousUniform L
  letI : IsProbabilityMeasure U := continuousUniform_isProbabilityMeasure L hL
  have hU := continuousUniform_finiteEntropy L hL
  have hUm := ne_top_of_le_ne_top ENNReal.coe_ne_top (continuousUniform_mean_le L hL)
  have hq := (continuousAdditiveOutput_finiteEntropy F U hU.1 hFm hUm).2.2
  have hentropy : continuousEntropy U ≤ continuousEntropy (continuousAdditiveOutput U F) := by
    rw [continuousAdditiveOutput_comm F U] at hq
    linarith [ENNReal.toReal_nonneg (a := continuousAdditiveInformation F U)]
  obtain ⟨_, _, _, hmax⟩ := continuousOptimum_attained F hF hFm (L : ℝ)
  have h := hmax ⟨U, inferInstance⟩ (show continuousMean U ≤ ENNReal.ofReal (L : ℝ) from
    by rw [ENNReal.ofReal_coe_nnreal]; exact continuousUniform_mean_le L hL)
  change continuousEntropy (continuousAdditiveOutput U F) - continuousEntropy F ≤ _ at h
  have hl : continuousEntropy U = K + continuousEntropy F + 1 := by
    rw [show continuousEntropy U = Real.log (L : ℝ) from hU.2]
    exact Real.log_exp _
  exact ⟨L, L.coe_nonneg, by linarith [h]⟩

theorem continuousOptimum_supporting_slope (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hF : ContinuousFiniteEntropy F) (hFm : continuousMean F ≠ ⊤) {m : ℝ} (hm : 0 < m) :
    ∃ β : ℝ, 0 < β ∧ ∀ x, 0 ≤ x → continuousOptimum F x ≤ continuousOptimum F m + β * (x - m) :=
  positive_supporting_slope (continuousOptimum_concave F hF hFm)
    (continuousOptimum_unbounded F hF hFm) hm

theorem continuousMean_eq_zero_iff (P : Measure ℝ≥0) [IsProbabilityMeasure P] :
    continuousMean P = 0 ↔ P = Measure.dirac 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, continuousMean_dirac]; rfl⟩
  have he : ∀ᵐ t : ℝ≥0 ∂P, t = 0 := by
    have h' := (lintegral_eq_zero_iff measurable_coe_nnreal_ennreal).mp h
    exact h'.mono (fun t ht => ENNReal.coe_eq_zero.mp ht)
  ext B hB
  by_cases h0 : 0 ∈ B
  · rw [Measure.dirac_apply' _ hB, indicator_of_mem h0]
    exact (mem_ae_iff_prob_eq_one hB).mp (he.mono (fun t ht => ht ▸ h0))
  · rw [Measure.dirac_apply' _ hB, indicator_of_notMem h0]
    have hm : Bᶜ ∈ ae P := he.mono (fun t ht hh => h0 (ht ▸ hh))
    simpa only [compl_compl] using (mem_ae_iff.mp hm)

theorem continuousOptimum_zero (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hF : ContinuousFiniteEntropy F) (hFm : continuousMean F ≠ ⊤) :
    continuousOptimum F 0 = 0 := by
  obtain ⟨W, hW, hval, _⟩ := continuousOptimum_attained F hF hFm 0
  change continuousMean (W : Measure ℝ≥0) ≤ ENNReal.ofReal 0 at hW
  have hz : continuousMean (W : Measure ℝ≥0) = 0 :=
    nonpos_iff_eq_zero.mp (by simpa only [ENNReal.ofReal_zero] using hW)
  rw [hval, (continuousMean_eq_zero_iff _).mp hz, continuousAdditiveOutput_zero, sub_self]

end FifoFeedback
