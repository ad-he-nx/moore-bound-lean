module

public import FifoFeedback.ContinuousNoFeedbackCoding
public import FifoFeedback.ContinuousArbitraryBudget

@[expose] public section


/-! # Operational classification with finite differential entropy -/

namespace FifoFeedback

open MeasureTheory InformationTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

theorem continuousMean_shiftedExponential (b : ℝ≥0) (v : ℝ) (hv : 0 < v) :
    continuousMean (continuousServiceTranslate (continuousExponential v) b) ≠ ⊤ ∧
      (continuousMean (continuousServiceTranslate (continuousExponential v) b)).toReal =
        (b : ℝ) + 1 / v := by
  letI := continuousExponential_isProbabilityMeasure v hv
  rw [continuousMean_translate, continuousExponential_mean v hv]
  exact ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.coe_ne_top, ENNReal.ofReal_ne_top⟩,
    by rw [ENNReal.toReal_add ENNReal.coe_ne_top ENNReal.ofReal_ne_top,
      ENNReal.coe_toReal, ENNReal.toReal_ofReal (one_div_nonneg.mpr hv.le)]⟩

theorem continuousShiftedExponential_entropy (b : ℝ≥0) (v : ℝ) (hv : 0 < v) :
    ContinuousFiniteEntropy (continuousServiceTranslate (continuousExponential v) b) ∧
      continuousEntropy (continuousServiceTranslate (continuousExponential v) b) = 1 - Real.log v := by
  letI := continuousExponential_isProbabilityMeasure v hv
  obtain ⟨he, h⟩ := continuousExponential_finiteEntropy v hv
  exact ⟨(continuousTranslate_finiteEntropy _ he.1 b).mpr he,
    (continuousTranslate_entropy _ he.1 b).trans h⟩

theorem continuousCapacityAt_shiftedExponential
    (b : ℝ≥0) (v : ℝ) (hv : 0 < v) {rate : ℝ}
    (hI : continuousInterior (continuousServiceTranslate (continuousExponential v) b) rate) :
    continuousCapacityAt (continuousServiceTranslate (continuousExponential v) b) .none rate =
      continuousCapacityAt (continuousServiceTranslate (continuousExponential v) b) .full rate := by
  let V := continuousExponential v
  let F := continuousServiceTranslate V b
  letI : IsProbabilityMeasure V := continuousExponential_isProbabilityMeasure v hv
  let s := (continuousMean F).toReal
  have hvmean : (continuousMean V).toReal = 1 / v := by
    rw [continuousExponential_mean v hv, ENNReal.toReal_ofReal (one_div_nonneg.mpr hv.le)]
  have hmean : s = (b : ℝ) + 1 / v := (continuousMean_shiftedExponential b v hv).2
  have hsl : s < 1 / rate := (lt_div_iff₀ hI.1).mpr (by simpa only [mul_comm] using hI.2)
  let a := 1 / (1 / rate - (b : ℝ))
  have hd : 1 / v < 1 / rate - (b : ℝ) := by linarith
  have hd0 := (one_div_pos.mpr hv).trans hd
  have ha : 0 < a := one_div_pos.mpr hd0
  have hav : a < v := by
    refine (div_lt_iff₀ hd0).mpr ?_
    have h := mul_lt_mul_of_pos_right hd hv
    rwa [one_div_mul_cancel hv.ne', mul_comm] at h
  have haeq : 1 / a = 1 / rate - (b : ℝ) := one_div_one_div _
  let E := continuousExponential a
  let Q := continuousServiceTranslate E b
  letI : IsProbabilityMeasure E := continuousExponential_isProbabilityMeasure a ha
  let A := Real.log v - Real.log a - 1 + a / v
  have hKL (w : ℝ≥0) : klDiv (continuousServiceTranslate F w) Q =
      ENNReal.ofReal (A + a * w) := by
    rw [show continuousServiceTranslate F w =
      continuousServiceTranslate (continuousServiceTranslate V w) b from continuousTranslate_comm V b w,
      klDiv_translate_same]
    have h := continuousTranslate_klDiv_exponential V (continuousExponential_finiteEntropy v hv).1
      ((continuousExponential_mean v hv).trans_ne ENNReal.ofReal_ne_top) ha w
    rw [h, (continuousExponential_finiteEntropy v hv).2, hvmean]
    congr 1
    dsimp [A]
    ring
  have hA : 0 ≤ A := by
    obtain ⟨_, h⟩ := klDiv_exponential_finite V (continuousExponential_finiteEntropy v hv).1
      ((continuousExponential_mean v hv).trans_ne ENNReal.ofReal_ne_top) a ha
    rw [(continuousExponential_finiteEntropy v hv).2, hvmean] at h
    change (klDiv V E).toReal = _ at h
    dsimp only [A]
    simp only [div_eq_mul_inv, one_mul] at h ⊢
    linarith only [h, ENNReal.toReal_nonneg (a := klDiv V E)]
  have hvalue : A + a * (1 / rate - s) = Real.log v - Real.log a := by
    rw [hmean, show 1 / rate - ((b : ℝ) + 1 / v) = 1 / a - 1 / v by linarith only [haeq],
      mul_sub, mul_one_div_cancel ha.ne']
    dsimp [A]
    ring
  have hupper : continuousCapacityAt F .full rate ≤
      ENNReal.ofReal (rate * (Real.log v - Real.log a)) := by
    rw [← hvalue]
    exact continuousCapacityAt_upper_of_support F Q .full hI.1 hA ha.le
      (continuousMean_shiftedExponential b v hv).1 hI.2.le (fun w => (hKL w).le)
  refine le_antisymm (continuousCapacityAt_le_full F .none rate) (hupper.trans ?_)
  refine le_iSup (fun R : {R : ℝ // ContinuousAchievableAt F .none rate R} =>
    ENNReal.ofReal (R : ℝ)) ⟨rate * (Real.log v - Real.log a), ?_⟩
  apply continuousAchievableAt_of_all_fixed_errors
  intro γ hγ j
  let D := Real.log v - Real.log a
  have hD : 0 < D := sub_pos.mpr (Real.log_lt_log ha hav)
  let r := max (D / 2) (D - γ / (2 * rate))
  have hr : 0 < r := (by linarith : 0 < D / 2).trans_le (le_max_left _ _)
  have hrD : r < D := max_lt (by linarith) (sub_lt_self _ (div_pos hγ (mul_pos zero_lt_two hI.1)))
  have hrate : rate * D - γ < rate * r := by
    have H := mul_le_mul_of_nonneg_left (le_max_right (D / 2) (D - γ / (2 * rate))) hI.1.le
    rw [mul_sub, show rate * (γ / (2 * rate)) = γ / 2 by field_simp [hI.1.ne']] at H
    linarith
  have hcont : ContinuousAt (fun t : ℝ => Real.log v - Real.log t) a :=
    continuousAt_const.sub (Real.continuousAt_log ha.ne')
  have hnear : ∀ᶠ t in 𝓝[Ioo a v] a, r < Real.log v - Real.log t :=
    (hcont.eventually (eventually_gt_nhds hrD)).filter_mono nhdsWithin_le_nhds
  haveI : NeBot (𝓝[Ioo a v] a) := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hav.ne]
    exact ⟨le_rfl, hav.le⟩
  obtain ⟨t, ht, htR⟩ := (eventually_mem_nhdsWithin.and hnear).exists
  have ht0 : 0 < t := ha.trans ht.1
  let Qt := continuousServiceTranslate (continuousExponential t) b
  letI := continuousExponential_isProbabilityMeasure t ht0
  choose P hord hout using continuousShiftedExponential_exact_blocks b v t ht0 ht.2
  have hQm := continuousMean_shiftedExponential b t ht0
  have hQt : (continuousMean Qt).toReal < 1 / rate := by
    rw [hQm.2]
    linarith only [one_div_lt_one_div_of_lt ha ht.1, haeq]
  have hR : r < continuousEntropy Qt - continuousEntropy F := by
    rw [(continuousShiftedExponential_entropy b t ht0).2, (continuousShiftedExponential_entropy b v hv).2]
    linarith only [htR]
  have H := eventual_continuous_noFeedback_codes F Qt
    (continuousShiftedExponential_entropy b v hv).1 (continuousShiftedExponential_entropy b t ht0).1
    hQm.1 (fun n => (P n : Measure (ContinuousBlock n))) hord hout hI.1 hr hQt hR
    (ENNReal.ofReal_pos.mpr (by positivity : 0 < 1 / ((j : ℝ) + 1)))
  filter_upwards [H, eventually_gt_atTop (0 : ℕ)] with n hn hn0
  obtain ⟨M, c, hc, htL⟩ := hn
  refine ⟨M, c, hc, hrate.trans ?_⟩
  apply (lt_div_iff₀ (show 0 < (n : ℝ) by exact_mod_cast hn0)).mpr
  rw [mul_assoc, mul_comm r (n : ℝ)]
  exact mul_lt_mul_of_pos_left (by exact_mod_cast htL) hI.1

/-- Equality at any strictly interior packet rate characterizes shifted exponential service. -/
theorem continuousCapacityAt_eq_iff_shiftedExponential
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hF : ContinuousFiniteEntropy F)
    (hFm : continuousMean F ≠ ⊤) {rate : ℝ} (hI : continuousInterior F rate) :
    continuousCapacityAt F .none rate = continuousCapacityAt F .full rate ↔
      ShiftedExponentialService F := by
  constructor
  · intro h
    apply continuousCapacityAt_rigidity_at_optimum F hF hFm hI
    rw [h, continuousCapacityAt_full_eq_variational F hF hFm hI]
  · rintro ⟨b, v, hv, rfl⟩
    exact continuousCapacityAt_shiftedExponential b v hv hI

theorem continuousCapacity_full_attained (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hF : ContinuousFiniteEntropy F) (hFm : continuousMean F ≠ ⊤)
    (hs : 0 < (continuousMean F).toReal) :
    ∃ rate : ℝ, continuousInterior F rate ∧
      continuousCapacity F .full = continuousCapacityAt F .full rate := by
  let s := (continuousMean F).toReal
  obtain ⟨m, β, hm, hβ, hvalue, hline⟩ := continuousOptimum_rate_attains F hF hFm hs
  obtain ⟨W, hW, hopt, _⟩ := continuousOptimum_attained F hF hFm m
  obtain ⟨_, _, hKL, _⟩ := continuousOptimum_supporting_KL F hF hFm hm.le hβ hline W hW hopt
  change continuousOptimum F m = β * (m + s) at hvalue
  let rate := 1 / (m + s)
  have hd : 0 < m + s := add_pos hm hs
  have hrate : 0 < rate := one_div_pos.mpr hd
  have hri : 1 / rate = m + s := one_div_one_div _
  have hI : continuousInterior F rate := ⟨hrate,
    by rw [mul_comm, ← lt_div_iff₀ hrate, hri]; exact lt_add_of_pos_left s hm⟩
  have hfixed : continuousCapacityAt F .full rate = ENNReal.ofReal β := by
    rw [continuousCapacityAt_full_eq_variational F hF hFm hI, hri, add_sub_cancel_right, hvalue]
    congr 1
    change 1 / (m + s) * (β * (m + s)) = β
    rw [mul_comm β, ← mul_assoc, one_div_mul_cancel hd.ne', one_mul]
  have hKL' (w : ℝ≥0) : klDiv (continuousServiceTranslate F w)
      (continuousAdditiveOutput (W : Measure ℝ≥0) F) ≤ ENNReal.ofReal (β * s + β * w) := by
    refine (hKL w).trans_eq ?_
    rw [hvalue]
    congr 1
    ring
  exact ⟨rate, hI, le_antisymm (hfixed ▸ continuousCapacity_upper_of_support F _ .full hβ.le hFm hKL')
    (continuousCapacityAt_le_capacity F .full hrate)⟩

/-- Equality of the capacities optimized over packet rate has the same rigidity. -/
theorem continuousCapacity_eq_iff_shiftedExponential
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hF : ContinuousFiniteEntropy F)
    (hFm : continuousMean F ≠ ⊤) (hs : 0 < (continuousMean F).toReal) :
    continuousCapacity F .none = continuousCapacity F .full ↔ ShiftedExponentialService F := by
  constructor
  · intro hcap
    let s := (continuousMean F).toReal
    obtain ⟨m, β, hm, hβ, hvalue, hline⟩ := continuousOptimum_rate_attains F hF hFm hs
    obtain ⟨W, hW, hopt, _⟩ := continuousOptimum_attained F hF hFm m
    obtain ⟨hWmean, _, hKL, hEq⟩ := continuousOptimum_supporting_KL F hF hFm hm.le hβ hline W hW hopt
    change continuousOptimum F m = β * (m + s) at hvalue
    have hA : continuousOptimum F m - β * m = β * s := by rw [hvalue]; ring
    let Q := continuousAdditiveOutput (W : Measure ℝ≥0) F
    let F₀ := continuousNormalizeService F
    let Q₀ := continuousAdditiveOutput (W : Measure ℝ≥0) F₀
    let b := continuousServiceFloor F
    have hF' : continuousServiceTranslate F₀ b = F := continuousNormalizeService_translate F
    have hQ' : continuousServiceTranslate Q₀ b = Q := by rw [← continuousAdditiveOutput_translate, hF']
    have hKL' (w : ℝ≥0) : klDiv (continuousServiceTranslate F w) Q ≤ ENNReal.ofReal (β * s + β * w) := by
      simpa only [hA] using hKL w
    let rate := 1 / (m + s)
    have hr : 0 < rate := one_div_pos.mpr (add_pos hm hs)
    have hri : 1 / rate = m + s := one_div_one_div _
    have hI : continuousInterior F rate := ⟨hr,
      by rw [mul_comm, ← lt_div_iff₀ hr, hri]; exact lt_add_of_pos_left s hm⟩
    have hf : continuousCapacity F .full = ENNReal.ofReal β := by
      refine le_antisymm (continuousCapacity_upper_of_support F Q .full hβ.le hFm hKL') ?_
      refine le_trans ?_ (continuousCapacityAt_le_capacity F .full hr)
      rw [continuousCapacityAt_full_eq_variational F hF hFm hI, hri, add_sub_cancel_right, hvalue]
      apply ENNReal.ofReal_le_ofReal
      change β ≤ 1 / (m + s) * (β * (m + s))
      rw [mul_comm β, ← mul_assoc, one_div_mul_cancel (add_pos hm hs).ne', one_mul]
    obtain ⟨N, P, hN, hP, hD⟩ := continuous_per_packet_divergence_of_capacity_eq F₀ Q₀ b
      (hF' ▸ hF) (hF' ▸ hFm) hβ (fun w => by simpa only [hF', hQ'] using hKL' w)
      (by rw [hF', hcap, hf])
    exact shiftedExponentialService_of_normalized_divergence F hF hFm W hm hWmean hKL hEq N P hN hP hD
  · intro h
    obtain ⟨rate, hI, hfull⟩ := continuousCapacity_full_attained F hF hFm hs
    apply le_antisymm (continuousCapacity_le_full F .none)
    rw [hfull, ← (continuousCapacityAt_eq_iff_shiftedExponential F hF hFm hI).mpr h]
    exact continuousCapacityAt_le_capacity F .none hI.1

end FifoFeedback
