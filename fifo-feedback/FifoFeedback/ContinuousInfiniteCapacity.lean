module

public import FifoFeedback.ContinuousPadding
public import FifoFeedback.ContinuousSparseCoding

@[expose] public section


/-! # Infinite operational capacity for continuous service with non-finite entropy -/

namespace FifoFeedback

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

theorem continuousAchievableAt_of_not_finiteEntropy
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hFm : continuousMean F ≠ ⊤)
    (hF : ¬ ContinuousFiniteEntropy F) {rate : ℝ} (hI : continuousInterior F rate) (R : ℝ) :
    ContinuousAchievableAt F .none rate R := by
  let m := (continuousMean F).toReal
  let L : ℝ≥0 := ⟨2 * m + 2, by dsimp [m]; positivity⟩
  have hL : 2 * m + 1 < (L : ℝ) := by change 2 * m + 1 < 2 * m + 2; linarith
  have hs : m < 1 / rate := (lt_div_iff₀ hI.1).mpr (by simpa only [mul_comm] using hI.2)
  obtain ⟨K, hK⟩ := exists_nat_gt (max 1 ((L : ℝ) / (1 / rate - m)))
  have hK0 : (0 : ℝ) < K := zero_lt_one.trans ((le_max_left _ _).trans_lt hK)
  have hKnat : 0 < K := by exact_mod_cast hK0
  have hslack : (L : ℝ) / K < 1 / rate - m := by
    apply (div_lt_iff₀ hK0).mpr
    have H := (div_lt_iff₀ (sub_pos.mpr hs)).mp ((le_max_right _ _).trans_lt hK)
    simpa only [mul_comm] using H
  let b := 1 / rate - (m + (L : ℝ) / K)
  have hb : 0 < b := by dsimp [b]; linarith
  let r := (2 * (K : ℝ)) * (|R| + 1) / rate
  have hr : 0 < r := div_pos (mul_pos (mul_pos zero_lt_two hK0)
    (add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one)) hI.1
  have hdiv : Tendsto (fun n : ℕ => n / K) atTop atTop := le_of_eq (map_div_atTop_eq_nat K hKnat)
  apply continuousAchievableAt_of_all_fixed_errors
  intro γ hγ e
  let ε := ENNReal.ofReal (1 / ((e : ℝ) + 1))
  have hε : 0 < ε := ENNReal.ofReal_pos.mpr (by positivity)
  have hcodes := hdiv.eventually (eventual_continuous_sparse_codes F hFm hF L hL hr hε)
  have hlarge : ∀ᶠ n : ℕ in atTop, 1 / b ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [hcodes, hdiv.eventually (eventually_ge_atTop (1 : ℕ)), hlarge,
    eventually_gt_atTop (0 : ℕ)] with n hn hk hnlarge hn0
  let k := n / K
  let j := n - k
  have hkn : k ≤ n := Nat.div_le_self _ _
  have heq : k + j = n := Nat.add_sub_of_le hkn
  have hk1 : 1 ≤ k := hk
  have hkK : k * K ≤ n := Nat.div_mul_le_self n K
  have hnK : n ≤ 2 * K * k := by
    calc
      n = n % K + K * k := (Nat.mod_add_div n K).symm
      _ ≤ K * k + K * k := Nat.add_le_add
        ((Nat.mod_lt n hKnat).le.trans (by simpa only [mul_one] using Nat.mul_le_mul_left K hk1))
        le_rfl
      _ = _ := by ring
  obtain ⟨M, a, de, hde, hoa, hta, hea, hlog⟩ := hn
  have h : ∃ c : ContinuousCode (k + j) M,
      c.Meets F .none ((n : ℝ) / rate) ε := by
    let w (u : Fin (M + 1)) := continuousPadArrivals (a u) j
    let decode := de ∘ continuousPadPrefix k j
    have hdec : Measurable decode := hde.comp (measurable_continuousPadPrefix k j)
    let c := continuousScheduleCode w decode hdec
    refine ⟨c, ?_⟩
    apply c.meets_of_conditional F (fb := .none) (continuousScheduleCode_permitted _ _ _)
    · intro u
      exact ae_of_all _ fun s => (continuousScheduleCode_runArrivals w _ _ u s).symm ▸
        continuousPadArrivals_ordered (a u) (hoa u) j
    · intro u
      change (∫⁻ s, (continuousLast (continuousRun c.encode u (k + j) s) : ℝ≥0∞)
        ∂continuousServices F (k + j)) ≤ _
      simp_rw [show ∀ s, continuousRun c.encode u (k + j) s = continuousDeparture (w u) s from
        continuousScheduleCode_run w _ _ u]
      change continuousScheduleMean F (continuousPadArrivals (a u) j) ≤ _
      rw [continuousScheduleMean_pad]
      refine (add_le_add (hta u) le_rfl).trans ?_
      have hjcost : (j : ℝ≥0∞) * continuousMean F = ENNReal.ofReal ((j : ℝ) * m) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg j), ENNReal.ofReal_natCast, ENNReal.ofReal_toReal hFm]
      rw [hjcost, ← ENNReal.ofReal_add (by positivity)
        (mul_nonneg (Nat.cast_nonneg j) ENNReal.toReal_nonneg)]
      apply ENNReal.ofReal_le_ofReal
      have hcast : (k : ℝ) + (j : ℝ) = n := by exact_mod_cast heq
      have hnk : (k : ℝ) ≤ (n : ℝ) / (K : ℝ) :=
        (le_div_iff₀ hK0).mpr (by exact_mod_cast hkK)
      have hwork := mul_le_mul_of_nonneg_right hnk L.coe_nonneg
      have hmarg := (div_le_iff₀ hb).mp hnlarge
      have heq' : (n : ℝ) / (K : ℝ) * (L : ℝ) = (n : ℝ) * ((L : ℝ) / K) := by ring
      rw [heq'] at hwork
      dsimp [b] at hmarg
      change (k : ℝ) * ((L : ℝ) + m) + 1 + (j : ℝ) * m ≤ _
      have hmcast := congrArg (fun t : ℝ => t * m) hcast
      change ((k : ℝ) + (j : ℝ)) * m = (n : ℝ) * m at hmcast
      have hb' : 1 ≤ (n : ℝ) / rate - (n : ℝ) * m - (n : ℝ) * ((L : ℝ) / K) := by
        refine hmarg.trans_eq ?_
        simp only [div_eq_mul_inv, one_mul]
        ring
      calc
        _ = (k : ℝ) * (L : ℝ) + ((k : ℝ) + (j : ℝ)) * m + 1 := by ring
        _ ≤ (n : ℝ) * ((L : ℝ) / K) + (n : ℝ) * m + 1 :=
          add_le_add (add_le_add hwork hmcast.le) le_rfl
        _ ≤ _ := by linarith only [hb']
    · intro u
      change continuousServices F (k + j) {s |
        de (continuousPadPrefix k j (continuousRun c.encode u (k + j) s)) ≠ u} ≤ ε
      simp_rw [show ∀ s, continuousRun c.encode u (k + j) s = continuousDeparture (w u) s from
        continuousScheduleCode_run w _ _ u]
      rw [show w u = continuousPadArrivals (a u) j from rfl, continuousScheduleError_pad F (a u) hde u j]
      exact hea u
  obtain ⟨c, hc⟩ := h
  have htransport {i j : ℕ} (h : i = j) (d : ContinuousCode i M)
      (hd : d.Meets F .none ((n : ℝ) / rate) ε) :
      (h ▸ d).Meets F .none ((n : ℝ) / rate) ε := by
    subst j
    exact hd
  refine ⟨M, heq ▸ c, htransport heq c hc, ?_⟩
  · have hn0' : 0 < (n : ℝ) := by exact_mod_cast hn0
    have ht := mul_lt_mul_of_pos_left hlog hI.1
    have hnK' : (n : ℝ) ≤ 2 * (K : ℝ) * (k : ℝ) := by exact_mod_cast hnK
    have hrr : rate * ((k : ℝ) * r) = (2 * (K : ℝ) * (k : ℝ)) * (|R| + 1) := by
      dsimp [r]
      field_simp [hI.1.ne']
      <;> ring
    rw [hrr, Nat.cast_add, Nat.cast_one] at ht
    have hprod := mul_le_mul_of_nonneg_right hnK' (by positivity : 0 ≤ |R| + 1)
    have hgt : R - γ < |R| + 1 := by linarith only [le_abs_self R, hγ]
    apply (lt_div_iff₀ hn0').mpr
    refine lt_of_le_of_lt ?_ (hprod.trans_lt ht)
    simpa only [mul_comm (n : ℝ) (|R| + 1)] using mul_le_mul_of_nonneg_right hgt.le hn0'.le

theorem continuousCapacityAt_eq_top_of_not_finiteEntropy
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hFm : continuousMean F ≠ ⊤)
    (hF : ¬ ContinuousFiniteEntropy F) {rate : ℝ} (hI : continuousInterior F rate) (fb : Feedback) :
    continuousCapacityAt F fb rate = ⊤ := by
  have hnone : continuousCapacityAt F .none rate = ⊤ := by
    by_contra h
    let x := continuousCapacityAt F .none rate
    let R := x.toReal + 1
    have hle : ENNReal.ofReal R ≤ x := le_iSup
      (fun t : {t : ℝ // ContinuousAchievableAt F .none rate t} => ENNReal.ofReal (t : ℝ))
      ⟨R, continuousAchievableAt_of_not_finiteEntropy F hFm hF hI R⟩
    have hr : 0 ≤ R := by dsimp [R]; positivity
    have H := (ENNReal.ofReal_le_iff_le_toReal (show x ≠ ⊤ from h)).mp hle
    dsimp [R] at H
    linarith
  cases fb with
  | none => exact hnone
  | full => exact top_unique (hnone ▸ continuousCapacityAt_le_full F .none rate)

theorem continuousCapacity_eq_top_of_not_finiteEntropy
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hFm : continuousMean F ≠ ⊤)
    (hF : ¬ ContinuousFiniteEntropy F) (fb : Feedback) :
    continuousCapacity F fb = ⊤ := by
  let m := (continuousMean F).toReal
  have hm : 0 ≤ m := ENNReal.toReal_nonneg
  let rate := 1 / (m + 1)
  have hrate : 0 < rate := one_div_pos.mpr (by positivity)
  have hI : continuousInterior F rate := ⟨hrate, by
    change (1 / (m + 1)) * m < 1
    rw [one_div_mul_eq_div]
    exact (div_lt_one (by positivity)).mpr (by linarith)⟩
  have hl := continuousCapacityAt_le_capacity F fb hrate
  rw [continuousCapacityAt_eq_top_of_not_finiteEntropy F hFm hF hI fb] at hl
  exact top_unique hl

end FifoFeedback
