module

public import FifoFeedback.MapProbability

public import FifoFeedback.ContinuousRateOptimization

@[expose] public section


/-! # The continuous converse for arbitrary expected completion-time budgets -/

namespace FifoFeedback

open Filter MeasureTheory InformationTheory
open scoped ENNReal NNReal Topology

theorem continuousCapacity_upper_of_support (F Q : Measure ℝ≥0)
    [IsProbabilityMeasure F] [IsProbabilityMeasure Q] (fb : Feedback) {β : ℝ}
    (hβ : 0 ≤ β) (hFm : continuousMean F ≠ ⊤)
    (hKL : ∀ w : ℝ≥0, klDiv (continuousServiceTranslate F w) Q ≤
      ENNReal.ofReal (β * (continuousMean F).toReal + β * w)) :
    continuousCapacity F fb ≤ ENNReal.ofReal β := by
  apply iSup_le
  intro R
  apply ENNReal.ofReal_le_ofReal
  by_contra! hR
  let r := ((R : ℝ) + β) / 2
  have hrβ : β < r := by dsimp [r]; linarith
  have hr : 0 < r := hβ.trans_lt hrβ
  let e := (r - β) / (2 * r)
  have he : 0 < e := div_pos (sub_pos.mpr hrβ) (by positivity)
  have he1 : e ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  obtain ⟨T, ε, hT, hε, hc⟩ := R.property ((R : ℝ) - r) (by dsimp [r]; linarith)
  let U := 4 / (r - β)
  obtain ⟨j, hj, he' , n, M, c, hn, htime, hcode, hlog⟩ :=
    ((hT.eventually_gt_atTop U).and
      ((hε.eventually_lt_const (ENNReal.ofReal_pos.mpr he)).and hc)).exists
  have herr := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hcode.error.trans he'.le)
  rw [ENNReal.toReal_ofReal he.le] at herr
  have hL : r * T j ≤ Real.log ((M + 1 : ℕ) : ℝ) := by
    have h := (lt_div_iff₀ htime).mp (show r < Real.log (M + 1) / T j by linarith)
    exact_mod_cast h.le
  have hD := c.information_deficit_bound F Q (mul_nonneg hβ ENNReal.toReal_nonneg) hβ
    htime.le hFm hKL hcode.time
  rw [show (n : ℝ) * (β * (continuousMean F).toReal) +
    β * (T j - (n : ℝ) * (continuousMean F).toReal) = β * T j by ring] at hD
  have hw := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hβ htime.le)).mp
    ((c.weak_fano F).trans (le_self_add.trans hD))
  have ha := mul_le_mul_of_nonneg_left hL (sub_nonneg.mpr he1)
  have hb := mul_le_mul_of_nonneg_right
    (show 1 - e ≤ 1 - (c.error F).toReal by linarith)
    ((mul_nonneg hr.le htime.le).trans hL)
  have hEq : e * r = (r - β) / 2 := by dsimp [e]; field_simp
  have hj' := (div_lt_iff₀ (sub_pos.mpr hrβ)).mp hj
  have h := congrArg (fun t : ℝ => t * T j) hEq
  nlinarith only [hw, ha.trans hb, h, hj']

theorem continuousTranslate_klDiv_exponential (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hF : ContinuousFiniteEntropy F) (hFm : continuousMean F ≠ ⊤) {r : ℝ} (hr : 0 < r)
    (w : ℝ≥0) :
    klDiv (continuousServiceTranslate F w) (continuousExponential r) =
      ENNReal.ofReal (-continuousEntropy F - Real.log r + r * ((continuousMean F).toReal + w)) := by
  have hm : continuousMean (continuousServiceTranslate F w) ≠ ⊤ := by
    rw [continuousMean_translate]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.coe_ne_top, hFm⟩
  obtain ⟨hfin, he⟩ := klDiv_exponential_finite (continuousServiceTranslate F w)
    ((continuousTranslate_finiteEntropy F hF.1 w).mpr hF) hm r hr
  rw [← ENNReal.ofReal_toReal hfin, he, continuousTranslate_entropy F hF.1 w,
    continuousMean_translate, ENNReal.toReal_add ENNReal.coe_ne_top hFm, ENNReal.coe_toReal,
    add_comm (w : ℝ)]

private theorem continuous_packet_rate_lower_bound (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] (hF : ContinuousFiniteEntropy F) (hFm : continuousMean F ≠ ⊤)
    {β : ℝ} (hβ : 0 < β) :
    ∃ η > 0, ∀ {n M : ℕ} (c : ContinuousCode n M) {T : ℝ}, 0 < T →
      c.expectedTime F ≤ ENNReal.ofReal T →
      (c.error F).toReal ≤ 1 / 4 →
      (3 * β / 4) * T ≤ Real.log ((M + 1 : ℕ) : ℝ) →
      16 / β ≤ T → η * T ≤ (n : ℝ) := by
  let b := β / 4
  have hb : 0 < b := by dsimp [b]; positivity
  let Q := continuousExponential b
  letI : IsProbabilityMeasure Q := continuousExponential_isProbabilityMeasure b hb
  let A := -continuousEntropy F - Real.log b + b * (continuousMean F).toReal
  have hA : 0 ≤ A := by
    have h := continuousEntropy_le_exponential_bound F hF hFm b hb
    dsimp [A]
    linarith
  have hKL (w : ℝ≥0) : klDiv (continuousServiceTranslate F w) Q ≤ ENNReal.ofReal (A + b * w) := by
    rw [show Q = continuousExponential b from rfl, continuousTranslate_klDiv_exponential F hF hFm hb w]
    dsimp [A]
    rw [mul_add, ← add_assoc]
  let B := A + 1
  have hB : 0 < B := by dsimp [B]; linarith
  refine ⟨β / (8 * B), by positivity, ?_⟩
  intro n M c T hT htime herr hlog hlarge
  have hD := c.information_deficit_bound F Q hA hb.le hT.le hFm hKL htime
  have hinfo : c.messageInformation F ≤ ENNReal.ofReal ((n : ℝ) * B + b * T) := by
    apply le_self_add.trans (hD.trans (ENNReal.ofReal_le_ofReal ?_))
    have hnon : 0 ≤ b * ((n : ℝ) * (continuousMean F).toReal) := by positivity
    dsimp [B]
    nlinarith only [hnon, Nat.cast_nonneg (α := ℝ) n]
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ (n : ℝ) * B + b * T)).mp
    ((c.weak_fano F).trans hinfo)
  have hL0 : 0 ≤ Real.log ((M + 1 : ℕ) : ℝ) :=
    (by positivity : 0 ≤ (3 * β / 4) * T).trans hlog
  have ha := mul_le_mul_of_nonneg_left hlog (by norm_num : (0 : ℝ) ≤ 3 / 4)
  have hc := mul_le_mul_of_nonneg_right (show 3 / 4 ≤ 1 - (c.error F).toReal by linarith) hL0
  have hlarge' := (div_le_iff₀ hβ).mp hlarge
  have hres : (β / 8) * T ≤ (n : ℝ) * B := by
    dsimp [b] at hreal
    nlinarith only [hreal, ha.trans hc, hlarge']
  rw [show β / (8 * B) * T = (β / 8 * T) / B by ring]
  exact (div_le_iff₀ hB).mpr hres

theorem continuous_per_packet_divergence_of_capacity_eq
    (F Q : Measure ℝ≥0) [IsProbabilityMeasure F] [IsProbabilityMeasure Q] (b : ℝ≥0)
    (hFe : ContinuousFiniteEntropy (continuousServiceTranslate F b))
    (hFm : continuousMean (continuousServiceTranslate F b) ≠ ⊤) {β : ℝ} (hβ : 0 < β)
    (hKL : ∀ w : ℝ≥0, klDiv (continuousServiceTranslate (continuousServiceTranslate F b) w)
      (continuousServiceTranslate Q b) ≤
      ENNReal.ofReal (β * (continuousMean (continuousServiceTranslate F b)).toReal + β * w))
    (hcap : continuousCapacity (continuousServiceTranslate F b) .none = ENNReal.ofReal β) :
    ∃ (N : ℕ → ℕ) (P : (j : ℕ) → ProbabilityMeasure (ContinuousBlock (N j))),
      Tendsto N atTop atTop ∧ (∀ j, ∀ᵐ a ∂(P j : Measure (ContinuousBlock (N j))),
        continuousOrdered a) ∧ Tendsto
      (fun j => klDiv (continuousOutput F (P j : Measure (ContinuousBlock (N j))))
        (continuousIidDepartures Q (N j)) / ((N j : ℕ) : ℝ≥0∞)) atTop (𝓝 0) := by
  let F' := continuousServiceTranslate F b
  let Q' := continuousServiceTranslate Q b
  obtain ⟨η, hη, hpacket⟩ := continuous_packet_rate_lower_bound F' hFe hFm hβ
  have hnear (k : ℕ) (δ : ℝ) (hδ : 0 < δ) :
      ∃ (n : ℕ) (P : ProbabilityMeasure (ContinuousBlock n)), k ≤ n ∧
        (∀ᵐ a ∂(P : Measure (ContinuousBlock n)), continuousOrdered a) ∧
        klDiv (continuousOutput F (P : Measure (ContinuousBlock n)))
          (continuousIidDepartures Q n) / (n : ℝ≥0∞) ≤ ENNReal.ofReal δ := by
    let e := min (1 / 8 : ℝ) (δ * η / (4 * β))
    have he : 0 < e := lt_min (by norm_num) (by positivity)
    have he1 : e ≤ 1 / 8 := min_le_left _ _
    have hscale : 2 * e * β ≤ δ * η / 2 := by
      have h := (le_div_iff₀ (show 0 < 4 * β by positivity)).mp
        (min_le_right (1 / 8 : ℝ) (δ * η / (4 * β)))
      dsimp [e]
      linarith only [h]
    let r := (1 - e) * β
    have hr : 0 < r := mul_pos (by linarith) hβ
    have hrβ : r < β := by dsimp [r]; nlinarith only [mul_pos he hβ]
    have hr₀ : 3 * β / 4 ≤ r := by
      dsimp [r]
      nlinarith only [mul_le_mul_of_nonneg_right he1 hβ.le, hβ]
    obtain ⟨R, hR⟩ := lt_iSup_iff.mp (show ENNReal.ofReal r < continuousCapacity F' .none by
      rw [hcap]
      exact (ENNReal.ofReal_lt_ofReal_iff hβ).mpr hrβ)
    have hrr : r < (R : ℝ) := by
      by_contra! h
      exact (not_le_of_gt hR) (ENNReal.ofReal_le_ofReal h)
    obtain ⟨T, ε, hT, hε, hc⟩ := R.property _ (sub_pos.mpr hrr)
    let L := max (16 / β) (max ((k : ℝ) / η) (4 / (δ * η)))
    obtain ⟨j, hE, hL, n, M, c, hn, hT0, hcode, hlog⟩ :=
      ((hε.eventually_lt_const (ENNReal.ofReal_pos.mpr he)).and
        ((hT.eventually_gt_atTop L).and hc)).exists
    have herr := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hcode.error.trans hE.le)
    rw [ENNReal.toReal_ofReal he.le] at herr
    have hlog' : r * T j ≤ Real.log ((M + 1 : ℕ) : ℝ) := by
      have hh := (lt_div_iff₀ hT0).mp (show r < Real.log (M + 1) / T j by linarith)
      exact_mod_cast hh.le
    have hnr : η * T j ≤ (n : ℝ) := hpacket c hT0 hcode.time (herr.trans (he1.trans (by norm_num)))
      ((mul_le_mul_of_nonneg_right hr₀ hT0.le).trans hlog')
      ((le_max_left _ _).trans hL.le)
    have hkn : k ≤ n := by
      have hsmall : (k : ℝ) / η ≤ T j :=
        ((le_max_left _ _).trans (le_max_right _ _)).trans hL.le
      have h' : (k : ℝ) ≤ η * T j := by simpa only [mul_comm] using (div_le_iff₀ hη).mp hsmall
      have : (k : ℝ) ≤ n := h'.trans hnr
      exact_mod_cast this
    have hD := c.information_deficit_bound F' Q' (mul_nonneg hβ.le ENNReal.toReal_nonneg)
      hβ.le hT0.le hFm hKL hcode.time
    rw [show (n : ℝ) * (β * (continuousMean F').toReal) +
      β * (T j - (n : ℝ) * (continuousMean F').toReal) = β * T j by ring] at hD
    have hd := c.output_divergence_le_of_information_bound F' Q' (mul_nonneg hβ.le hT0.le)
      (mul_nonneg hr.le hT0.le) (he1.trans (by norm_num)) herr hlog' hD
    have htm : 4 < δ * (η * T j) := by
      have hh := (div_lt_iff₀ (mul_pos hδ hη)).mp
        ((((le_max_right _ _).trans (le_max_right _ _)) : 4 / (δ * η) ≤ L).trans_lt hL)
      nlinarith only [hh]
    have heq : β - (1 - e) * r ≤ 2 * e * β := by
      dsimp [r]
      nlinarith only [mul_nonneg (sq_nonneg e) hβ.le]
    have hsum : β * T j - (1 - e) * (r * T j) + 2 ≤ n * δ := by
      have hterm := mul_le_mul_of_nonneg_right (heq.trans hscale) hT0.le
      have hl := mul_le_mul_of_nonneg_left hnr hδ.le
      nlinarith only [hterm, htm, hl]
    let P : Measure (ContinuousBlock n) := c.arrivalLaw.map (continuousNormalizeArrivals b)
    have hPm : IsProbabilityMeasure P := FifoFeedback.probability_map
      (measurable_continuousNormalizeArrivals b n).aemeasurable
    refine ⟨n, ⟨P, hPm⟩, hkn, ?_, ?_⟩
    · change ∀ᵐ a ∂(c.arrivalLaw.map (continuousNormalizeArrivals b)), continuousOrdered a
      rw [ae_map_iff (measurable_continuousNormalizeArrivals b n).aemeasurable
        (measurableSet_continuousOrdered n)]
      exact ae_of_all _ (continuousNormalizeArrivals_ordered b)
    · apply ENNReal.div_le_of_le_mul
      rw [mul_comm, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
      exact (continuousCode_normalized_divergence c F Q b hcode.permitted).trans
        (hd.trans (ENNReal.ofReal_le_ofReal hsum))
  choose N P hj hP hsmall using fun j : ℕ => hnear j (1 / ((j : ℝ) + 1)) (by positivity)
  refine ⟨N, P, tendsto_atTop_mono hj tendsto_id, hP, ?_⟩
  have hδ : Tendsto (fun j : ℕ => ENNReal.ofReal (1 / ((j : ℝ) + 1))) atTop (𝓝 0) := by
    have ht := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 1)
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hδ (fun _ => zero_le) hsmall

end FifoFeedback
