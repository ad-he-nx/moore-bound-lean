module

public import FifoFeedback.MapProbability

public import FifoFeedback.ContinuousFloor
public import FifoFeedback.ContinuousExactRigidity

@[expose] public section


/-! # Reduction of operational continuous capacity equality to exponential rigidity -/

namespace FifoFeedback

open Filter MeasureTheory InformationTheory Set
open scoped ENNReal NNReal Topology

theorem continuousAchievable_of_achievableAt (F : Measure ℝ≥0) (fb : Feedback)
    {rate R : ℝ} (hrate : 0 < rate) (h : ContinuousAchievableAt F fb rate R) :
    ContinuousAchievable F fb R := by
  intro γ hγ
  obtain ⟨ε, hε, hcode⟩ := h γ hγ
  let T (n : ℕ) : ℝ := n / rate
  have hT : Tendsto T atTop atTop := by
    apply tendsto_atTop.2
    intro x
    obtain ⟨N, hN⟩ := exists_nat_gt (x * rate)
    filter_upwards [eventually_ge_atTop N] with n hn
    exact (le_div_iff₀ hrate).mpr (hN.le.trans (by exact_mod_cast hn))
  refine ⟨T, ε, hT, hε, ?_⟩
  filter_upwards [hcode, eventually_gt_atTop (0 : ℕ)] with n hcn hn
  obtain ⟨M, c, hc, hcr⟩ := hcn
  refine ⟨n, M, c, hn, div_pos (by exact_mod_cast hn) hrate, hc, ?_⟩
  simpa only [T, div_div_eq_mul_div, mul_comm] using hcr

theorem continuousCapacityAt_le_capacity (F : Measure ℝ≥0) (fb : Feedback) {rate : ℝ}
    (hrate : 0 < rate) : continuousCapacityAt F fb rate ≤ continuousCapacity F fb := by
  refine iSup_le fun R => ?_
  exact le_iSup (fun S : {S : ℝ // ContinuousAchievable F fb S} =>
    ENNReal.ofReal (S : ℝ)) ⟨R, continuousAchievable_of_achievableAt F fb hrate R.property⟩

theorem ContinuousCode.output_divergence_le_of_information_bound {n M : ℕ}
    (c : ContinuousCode n M) (F Q : Measure ℝ≥0) [IsProbabilityMeasure F]
    [IsProbabilityMeasure Q] {B L e : ℝ} (hB : 0 ≤ B) (hL : 0 ≤ L)
    (he : e ≤ 1) (herr : (c.error F).toReal ≤ e)
    (hlog : L ≤ Real.log ((M + 1 : ℕ) : ℝ))
    (hD : c.messageInformation F + klDiv (c.outputLaw F) (continuousIidDepartures Q n) ≤
      ENNReal.ofReal B) :
    klDiv (c.outputLaw F) (continuousIidDepartures Q n) ≤
      ENNReal.ofReal (B - (1 - e) * L + 2) := by
  let D := klDiv (c.outputLaw F) (continuousIidDepartures Q n)
  have hfin : D ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_add_self.trans hD)
  have hifin : c.messageInformation F ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_self_add.trans hD)
  have hDr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hD
  rw [ENNReal.toReal_add hifin hfin, ENNReal.toReal_ofReal hB] at hDr
  have hscale := mul_le_mul_of_nonneg_left hlog (sub_nonneg.mpr he)
  have hscale' := mul_le_mul_of_nonneg_right
    (show 1 - e ≤ 1 - (c.error F).toReal by linarith) (hL.trans hlog)
  have hweak := ENNReal.toReal_mono hifin (c.weak_fano F)
  rw [ENNReal.toReal_ofReal'] at hweak
  have hw := (le_max_left _ _).trans hweak
  have hreal : D.toReal ≤ B - (1 - e) * L + 2 := by
    change (c.messageInformation F).toReal + D.toReal ≤ B at hDr
    linarith only [hDr, hscale, hscale', hw]
  change D ≤ _
  rw [← ENNReal.ofReal_toReal hfin]
  exact ENNReal.ofReal_le_ofReal hreal

theorem continuousCapacityAt_upper_of_support
    (F Q : Measure ℝ≥0) [IsProbabilityMeasure F] [IsProbabilityMeasure Q] (fb : Feedback)
    {rate A β : ℝ} (hr : 0 < rate) (hA : 0 ≤ A) (hβ : 0 ≤ β)
    (hF : continuousMean F ≠ ⊤)
    (hI : rate * (continuousMean F).toReal ≤ 1)
    (hKL : ∀ w : ℝ≥0, klDiv (continuousServiceTranslate F w) Q ≤ ENNReal.ofReal (A + β * w)) :
    continuousCapacityAt F fb rate ≤
      ENNReal.ofReal (rate * (A + β * (1 / rate - (continuousMean F).toReal))) := by
  let C := A + β * (1 / rate - (continuousMean F).toReal)
  have hC : 0 ≤ C := by
    have hm : 0 ≤ 1 / rate - (continuousMean F).toReal :=
      sub_nonneg.mpr ((le_div_iff₀ hr).mpr (by simpa [mul_comm] using hI))
    exact add_nonneg hA (mul_nonneg hβ hm)
  apply iSup_le
  intro R
  apply ENNReal.ofReal_le_ofReal
  by_contra! hR
  change rate * C < (R : ℝ) at hR
  let u := ((R : ℝ) / rate - C) / 2
  have hu : 0 < u := by dsimp [u]; apply div_pos ?_ (by norm_num)
                        exact sub_pos.mpr ((lt_div_iff₀ hr).mpr (by simpa [mul_comm] using hR))
  have hgamma : 0 < (R : ℝ) - rate * (C + u) := by
    have he : rate * ((R : ℝ) / rate) = (R : ℝ) := by field_simp
    have hu' : (R : ℝ) / rate = C + 2 * u := by dsimp [u]; ring
    rw [hu', mul_add] at he
    nlinarith only [he, mul_pos hr hu]
  obtain ⟨ε, hε, hc⟩ := R.property _ hgamma
  let e := u / (4 * (C + u + 1))
  have he : 0 < e := by dsimp [e]; positivity
  have heSmall : e * (C + u) < u / 2 := by
    dsimp [e]
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ (by positivity : 0 < 4 * (C + u + 1))).mpr
    have hp := mul_pos hu (show 0 < C + u + 2 by positivity)
    nlinarith
  have he1 : e ≤ 1 := by
    dsimp [e]
    exact (div_le_one (by positivity)).mpr (by linarith)
  obtain ⟨k, hek, hnk, M, c, hcode, hlog⟩ :=
    ((hε.eventually_lt_const (ENNReal.ofReal_pos.mpr he)).and
      ((eventually_gt_atTop (⌈4 / u⌉₊)).and hc)).exists
  have hk : (4 : ℝ) / u < k := (Nat.le_ceil _).trans_lt (by exact_mod_cast hnk)
  have hk0 : 0 < (k : ℝ) := (by positivity : 0 < 4 / u).trans hk
  have herr := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hcode.error.trans hek.le)
  rw [ENNReal.toReal_ofReal he.le] at herr
  have hlog' : (k : ℝ) * (C + u) ≤ Real.log ((M + 1 : ℕ) : ℝ) := by
    have h := (lt_div_iff₀ hk0).mp
      (show rate * (C + u) < rate * Real.log (M + 1) / k by linarith)
    have heq : rate * (C + u) * (k : ℝ) = rate * (k * (C + u)) := by ring
    rw [heq] at h
    exact_mod_cast (lt_of_mul_lt_mul_left h hr.le).le
  have hD := c.information_deficit_bound F Q hA hβ (by positivity) hF hKL hcode.time
  have heq : (k : ℝ) * A + β * ((k : ℝ) / rate - (k : ℝ) * (continuousMean F).toReal) =
      (k : ℝ) * C := by dsimp [C]; ring
  rw [heq] at hD
  have hupper := (c.weak_fano F).trans (le_self_add.trans hD)
  have hf := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hk0.le hC)).mp hupper
  have hs₁ := mul_le_mul_of_nonneg_left hlog' (sub_nonneg.mpr he1)
  have hs₂ := mul_le_mul_of_nonneg_right
    (show 1 - e ≤ 1 - (c.error F).toReal by linarith)
    (show 0 ≤ Real.log ((M + 1 : ℕ) : ℝ) from (by positivity : 0 ≤ (k : ℝ) * (C + u)).trans hlog')
  have hku := (div_lt_iff₀ hu).mp hk
  have hescale := mul_lt_mul_of_pos_left heSmall hk0
  nlinarith only [hf, hs₁.trans hs₂, hku, hescale]

/-- If the no-feedback fixed-rate capacity attains the supporting line,
the normalized code blocks approach independent outputs in divergence per packet. -/
theorem continuous_per_packet_divergence_of_capacityAt_eq
    (F Q : Measure ℝ≥0) [IsProbabilityMeasure F] [IsProbabilityMeasure Q]
    (b : ℝ≥0) {rate A β : ℝ} (hr : 0 < rate) (hA : 0 ≤ A) (hβ : 0 ≤ β)
    (hF : continuousMean (continuousServiceTranslate F b) ≠ ⊤)
    (hKL : ∀ w : ℝ≥0, klDiv (continuousServiceTranslate (continuousServiceTranslate F b) w)
      (continuousServiceTranslate Q b) ≤ ENNReal.ofReal (A + β * w))
    (hC : 0 < A + β * (1 / rate - (continuousMean (continuousServiceTranslate F b)).toReal))
    (hcap : continuousCapacityAt (continuousServiceTranslate F b) .none rate =
      ENNReal.ofReal (rate * (A + β * (1 / rate -
        (continuousMean (continuousServiceTranslate F b)).toReal)))) :
    ∃ (N : ℕ → ℕ) (P : (j : ℕ) → ProbabilityMeasure (ContinuousBlock (N j))),
      Tendsto N atTop atTop ∧ (∀ j, ∀ᵐ a ∂(P j : Measure (ContinuousBlock (N j))),
        continuousOrdered a) ∧ Tendsto
      (fun j => klDiv (continuousOutput F (P j : Measure (ContinuousBlock (N j))))
        (continuousIidDepartures Q (N j)) / ((N j : ℕ) : ℝ≥0∞)) atTop (𝓝 0) := by
  let F' := continuousServiceTranslate F b
  let Q' := continuousServiceTranslate Q b
  have ht : Measurable (fun t : ℝ≥0 => b + t) := measurable_const.add measurable_id
  letI : IsProbabilityMeasure F' := FifoFeedback.probability_map ht.aemeasurable
  letI : IsProbabilityMeasure Q' := FifoFeedback.probability_map ht.aemeasurable
  let C := A + β * (1 / rate - (continuousMean F').toReal)
  have hnear (j : ℕ) (δ : ℝ) (hδ : 0 < δ) :
      ∃ (n : ℕ) (P : ProbabilityMeasure (ContinuousBlock n)), j ≤ n ∧
        (∀ᵐ a ∂(P : Measure (ContinuousBlock n)), continuousOrdered a) ∧
        klDiv (continuousOutput F (P : Measure (ContinuousBlock n)))
          (continuousIidDepartures Q n) / (n : ℝ≥0∞) ≤ ENNReal.ofReal δ := by
    let e := min (min (1 / 2 : ℝ) (C / 2)) (δ / (2 * (C + 1)))
    have he : 0 < e := by dsimp [e]; exact lt_min (lt_min (by norm_num) (by positivity)) (by positivity)
    have he1 : e ≤ 1 := (min_le_left _ _).trans ((min_le_left _ _).trans (by norm_num))
    have heC : e ≤ C / 2 := (min_le_left _ _).trans (min_le_right _ _)
    have heδ : e * (C + 1) ≤ δ / 2 := by
      have hp : 0 < C + 1 := by positivity
      have h := (le_div_iff₀ (show 0 < 2 * (C + 1) by positivity)).mp
        (min_le_right (min (1 / 2 : ℝ) (C / 2)) (δ / (2 * (C + 1))))
      nlinarith only [h]
    let r := rate * (C - e)
    have hrC : r < rate * C := by dsimp [r]; nlinarith [mul_pos hr he]
    have hcap' : ENNReal.ofReal r < continuousCapacityAt F' .none rate := by
      rw [hcap]
      exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos hr hC)).mpr hrC
    obtain ⟨R, hR⟩ := lt_iSup_iff.mp hcap'
    have hrr : r < (R : ℝ) := by
      by_contra! hn
      exact (not_le_of_gt hR) (ENNReal.ofReal_le_ofReal hn)
    obtain ⟨ε, hε, hc⟩ := R.property _ (sub_pos.mpr hrr)
    obtain ⟨n, hnε, hj, hn, M, c, hcode, hlog⟩ :=
      ((hε.eventually_lt_const (ENNReal.ofReal_pos.mpr he)).and
        ((eventually_ge_atTop j).and ((eventually_gt_atTop (⌈4 / δ⌉₊)).and hc))).exists
    have hnδ : (4 : ℝ) / δ < n := (Nat.le_ceil _).trans_lt (by exact_mod_cast hn)
    have hnpos : 0 < (n : ℝ) := (by positivity : 0 < 4 / δ).trans hnδ
    have herr := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hcode.error.trans hnε.le)
    rw [ENNReal.toReal_ofReal he.le] at herr
    have hlog' : (n : ℝ) * (C - e) ≤ Real.log ((M + 1 : ℕ) : ℝ) := by
      have h := (lt_div_iff₀ hnpos).mp (show r < rate * Real.log (M + 1) / n by linarith)
      have heq : r * (n : ℝ) = rate * (n * (C - e)) := by dsimp [r]; ring
      rw [heq] at h
      exact_mod_cast (lt_of_mul_lt_mul_left h hr.le).le
    have hD := c.information_deficit_bound F' Q' hA hβ (by positivity) hF hKL hcode.time
    have heq : (n : ℝ) * A + β * ((n : ℝ) / rate - (n : ℝ) * (continuousMean F').toReal) =
        (n : ℝ) * C := by dsimp [C]; ring
    rw [heq] at hD
    have hbound := c.output_divergence_le_of_information_bound F' Q'
      (mul_nonneg hnpos.le hC.le) (mul_nonneg hnpos.le (by linarith)) he1 herr hlog' hD
    have hnum : (n : ℝ) * C - (1 - e) * (n * (C - e)) + 2 ≤ n * δ := by
      have hz : C - (1 - e) * (C - e) ≤ δ / 2 := by
        nlinarith only [heδ, sq_nonneg e]
      have hh := mul_le_mul_of_nonneg_left hz hnpos.le
      nlinarith only [hh, (div_lt_iff₀ hδ).mp hnδ]
    let P : Measure (ContinuousBlock n) := c.arrivalLaw.map (continuousNormalizeArrivals b)
    have hPm : IsProbabilityMeasure P := FifoFeedback.probability_map
      (measurable_continuousNormalizeArrivals b n).aemeasurable
    refine ⟨n, ⟨P, hPm⟩, hj, ?_, ?_⟩
    · change ∀ᵐ a ∂(c.arrivalLaw.map (continuousNormalizeArrivals b)), continuousOrdered a
      rw [ae_map_iff (measurable_continuousNormalizeArrivals b n).aemeasurable
          (measurableSet_continuousOrdered n)]
      exact ae_of_all _ (continuousNormalizeArrivals_ordered b)
    · apply ENNReal.div_le_of_le_mul
      rw [mul_comm, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hnpos.le]
      exact (continuousCode_normalized_divergence c F Q b hcode.permitted).trans
        (hbound.trans (ENNReal.ofReal_le_ofReal hnum))
  choose N P hj hP hsmall using fun j : ℕ => hnear j (1 / ((j : ℝ) + 1)) (by positivity)
  refine ⟨N, P, tendsto_atTop_mono hj tendsto_id, hP, ?_⟩
  have hδ : Tendsto (fun j : ℕ => ENNReal.ofReal (1 / ((j : ℝ) + 1))) atTop (𝓝 0) := by
    have h := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 1)
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hδ (fun _ => zero_le) hsmall

end FifoFeedback
