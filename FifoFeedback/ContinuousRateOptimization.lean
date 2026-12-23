module

public import FifoFeedback.ContinuousCapacityRigidity

@[expose] public section


/-! # A maximizing time-normalized budget in continuous time -/

namespace FifoFeedback

open MeasureTheory InformationTheory Filter Set
open scoped ENNReal NNReal Topology

theorem isClosed_continuousIdleBudget_graph :
    IsClosed {p : ℝ × ProbabilityMeasure ℝ≥0 | p.2 ∈ continuousIdleBudget p.1} := by
  have he : {p : ℝ × ProbabilityMeasure ℝ≥0 | p.2 ∈ continuousIdleBudget p.1} =
      ⋂ N : ℕ, {p : ℝ × ProbabilityMeasure ℝ≥0 |
        ENNReal.ofReal (∫ t, truncatedTime N t ∂(p.2 : Measure ℝ≥0)) ≤ ENNReal.ofReal p.1} := by
    ext p
    simp only [Set.mem_ofPred_eq, continuousIdleBudget, mem_iInter, continuousMean_eq_iSup, iSup_le_iff]
  rw [he]
  exact isClosed_iInter fun N => isClosed_le
    (ENNReal.continuous_ofReal.comp
      ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction (truncatedTime N)).comp continuous_snd))
    (ENNReal.continuous_ofReal.comp continuous_fst)

theorem continuousOptimum_rate_attains (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hF : ContinuousFiniteEntropy F) (hFm : continuousMean F ≠ ⊤)
    (hs : 0 < (continuousMean F).toReal) :
    ∃ m β : ℝ, 0 < m ∧ 0 < β ∧
      continuousOptimum F m = β * (m + (continuousMean F).toReal) ∧
      (∀ x, 0 ≤ x → continuousOptimum F x ≤ continuousOptimum F m + β * (x - m)) := by
  let s := (continuousMean F).toReal
  let c := continuousOptimum F
  let g (x : ℝ) := c x / (x + s)
  have hg1 : 0 < g 1 := div_pos (continuousOptimum_positive F hF hFm zero_lt_one) (by positivity)
  let η := g 1 / 2
  have hη : 0 < η := by dsimp [η]; positivity
  let C := max (-Real.log η - continuousEntropy F) 0
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (C / η))
  let B : ℝ := N
  have hB1 : 1 < B := (le_max_left _ _).trans_lt hN
  have hB : 0 ≤ B := by linarith
  have ht (x : ℝ) (hx : B ≤ x) : g x ≤ g 1 := by
    have hx0 : 0 ≤ x := hB.trans hx
    have hd : 0 < x + s := add_pos_of_nonneg_of_pos hx0 hs
    have h := continuousOptimum_le_score_bound F hF hFm hx0 hη
    have hCB : C / η < B := (le_max_right _ _).trans_lt hN
    have hCB' := (div_lt_iff₀ hη).mp hCB
    have hh := mul_le_mul_of_nonneg_right hx hη.le
    have hc := le_max_left (-Real.log η - continuousEntropy F) 0
    change c x / (x + s) ≤ g 1
    apply (div_le_iff₀ hd).mpr
    change c x ≤ _ at h
    dsimp [η] at hCB' hh h
    nlinarith only [h, hCB', hh, hc, mul_pos hg1 hs]
  let S : Set (ℝ × ProbabilityMeasure ℝ≥0) :=
    {p | p.1 ∈ Icc 0 B ∧ p.2 ∈ continuousIdleBudget p.1}
  have hSc : IsClosed S := by
    exact (isClosed_Icc.preimage continuous_fst).inter isClosed_continuousIdleBudget_graph
  have hSk : IsCompact S := by
    refine ((isCompact_Icc : IsCompact (Icc (0 : ℝ) B)).prod
      (isCompact_continuousIdleBudget B)).of_isClosed_subset hSc ?_
    intro p hp
    exact ⟨hp.1, hp.2.trans (ENNReal.ofReal_le_ofReal hp.1.2)⟩
  obtain ⟨W₁, hW₁, hvalue₁, _⟩ := continuousOptimum_attained F hF hFm 1
  have hp₁ : (1, W₁) ∈ S := ⟨⟨zero_le_one, hB1.le⟩, hW₁⟩
  let J (p : ℝ × ProbabilityMeasure ℝ≥0) : ℝ :=
    continuousEntropy (continuousAdditiveOutput (p.2 : Measure ℝ≥0) F) - continuousEntropy F
  let H (p : ℝ × ProbabilityMeasure ℝ≥0) : ℝ := J p / (p.1 + s)
  have hJusc : UpperSemicontinuousOn J S := by
    let L := B + s
    have hmap : MapsTo (fun p : ℝ × ProbabilityMeasure ℝ≥0 => continuousAdditiveOutputLaw F p.2) S
        {Q : ProbabilityMeasure ℝ≥0 | continuousMean (Q : Measure ℝ≥0) ≤ ENNReal.ofReal L ∧
          ContinuousFiniteEntropy (Q : Measure ℝ≥0)} := by
      intro p hp
      have hwm := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hp.2
      rw [Set.mem_ofPred_eq, continuousAdditiveOutputLaw_val]
      refine ⟨?_, (continuousAdditiveOutput_finiteEntropy _ F hF hwm hFm).1⟩
      rw [continuousMean_additiveOutput, ENNReal.ofReal_add hB hs.le, ENNReal.ofReal_toReal hFm]
      exact add_le_add (hp.2.trans (ENNReal.ofReal_le_ofReal hp.1.2)) le_rfl
    have hcon := (continuous_continuousAdditiveOutputLaw F).comp
      (continuous_snd : Continuous (Prod.snd : ℝ × ProbabilityMeasure ℝ≥0 → ProbabilityMeasure ℝ≥0))
    have h := ((continuousEntropy_usc_mean_bound L).comp hcon.continuousOn hmap).add
      (continuous_const.continuousOn.upperSemicontinuousOn : UpperSemicontinuousOn
        (fun _ : ℝ × ProbabilityMeasure ℝ≥0 => -continuousEntropy F) S)
    simpa only [J, sub_eq_add_neg, Function.comp_def, continuousAdditiveOutputLaw_val] using h
  have hHusc : UpperSemicontinuousOn H S := by
    rw [upperSemicontinuousOn_iff_isClosed_hypograph hSc]
    have hj := (upperSemicontinuousOn_iff_isClosed_hypograph hSc).mp hJusc
    let f (p : (ℝ × ProbabilityMeasure ℝ≥0) × ℝ) := (p.1, p.2 * (p.1.1 + s))
    have hf : Continuous f := continuous_fst.prodMk
      (continuous_snd.mul ((continuous_fst.comp continuous_fst).add continuous_const))
    have he : {p : (ℝ × ProbabilityMeasure ℝ≥0) × ℝ | p.1 ∈ S ∧ p.2 ≤ H p.1} =
        f ⁻¹' {p : (ℝ × ProbabilityMeasure ℝ≥0) × ℝ | p.1 ∈ S ∧ p.2 ≤ J p.1} := by
      ext p
      constructor
      · rintro ⟨hp, hle⟩
        exact ⟨hp, (le_div_iff₀ (add_pos_of_nonneg_of_pos hp.1.1 hs)).mp hle⟩
      · rintro ⟨hp, hle⟩
        exact ⟨hp, (le_div_iff₀ (add_pos_of_nonneg_of_pos hp.1.1 hs)).mpr hle⟩
    rw [he]
    exact hj.preimage hf
  obtain ⟨p, hp, hmax⟩ := hHusc.exists_isMaxOn ⟨_, hp₁⟩ hSk
  let m := p.1
  let β := H p
  have hβ1 : g 1 ≤ β := by
    have h := hmax hp₁
    change (continuousEntropy (continuousAdditiveOutput (W₁ : Measure ℝ≥0) F) - continuousEntropy F) /
      (1 + s) ≤ β at h
    rwa [← hvalue₁] at h
  have hβ : 0 < β := hg1.trans_le hβ1
  have hm0 : 0 ≤ m := hp.1.1
  have hmB : m ≤ B := hp.1.2
  have hd : 0 < m + s := add_pos_of_nonneg_of_pos hm0 hs
  have hrate (x : ℝ) (hx : 0 ≤ x) : g x ≤ β := by
    by_cases hxb : x ≤ B
    · obtain ⟨W, hW, hval, _⟩ := continuousOptimum_attained F hF hFm x
      have h := hmax (show (x, W) ∈ S from ⟨⟨hx, hxb⟩, hW⟩)
      change (continuousEntropy (continuousAdditiveOutput (W : Measure ℝ≥0) F) - continuousEntropy F) /
        (x + s) ≤ β at h
      rwa [← hval] at h
    · exact (ht x (le_of_not_ge hxb)).trans hβ1
  have hm : 0 < m := by
    by_contra! h
    have he : m = 0 := le_antisymm h hm0
    have hg := hrate m hm0
    obtain ⟨_, _, _, hopt⟩ := continuousOptimum_attained F hF hFm m
    have hJ := hopt p.2 hp.2
    change J p ≤ c m at hJ
    rw [he, show c 0 = 0 from continuousOptimum_zero F hF hFm] at hJ
    exact (not_le_of_gt hβ) (div_nonpos_of_nonpos_of_nonneg hJ hd.le)
  have hval : c m = β * (m + s) := by
    apply le_antisymm ((div_le_iff₀ hd).mp (hrate m hm0))
    obtain ⟨_, _, _, hcrit⟩ := continuousOptimum_attained F hF hFm m
    have h := hcrit p.2 hp.2
    change J p ≤ c m at h
    have hEq : β * (m + s) = J p := div_mul_cancel₀ _ hd.ne'
    rwa [hEq]
  refine ⟨m, β, hm, hβ, hval, ?_⟩
  intro x hx
  have h := (div_le_iff₀ (add_pos_of_nonneg_of_pos hx hs)).mp (hrate x hx)
  change c x ≤ c m + β * (x - m)
  rw [hval]
  linarith only [h]

end FifoFeedback
