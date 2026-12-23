module

public import FifoFeedback.IdleCode
public import FifoFeedback.CapacityUpper
public import Mathlib.Algebra.Order.Floor.Semiring

@[expose] public section


/-! # Achievable rates for the slotted full-feedback additive channel -/

namespace FifoFeedback

open Filter MeasureTheory Set
open scoped ENNReal Topology BigOperators

/-- When the output block is iid and each conditional transmission is a
one-to-one relabeling of the service block, information density concentrates. -/
theorem iid_cutoff_test_failure_tendsto (F Q : PMF ℕ)
    (hF : mean F ≠ ⊤) (hQ : mean Q ≠ ⊤)
    (A : (n : ℕ) → PMF (Block n))
    (f : (n : ℕ) → Block n → Block n → Block n)
    (hf : ∀ n w, Function.Injective (f n w))
    (hout : ∀ n, (A n).bind (fun w => (iidBlock F n).map (f n w)) = iidBlock Q n)
    {τ : ℝ} (hτ : τ < entropy Q - entropy F) :
    Tendsto (fun n : ℕ => ∑' w : Block n, A n w *
      ((iidBlock F n).map (f n w)).toMeasure
        {y | ¬ iidBlock Q n y ≤
          ENNReal.ofReal (Real.exp (-(n : ℝ) * τ)) * ((iidBlock F n).map (f n w)) y}) atTop (𝓝 0) := by
  let δ := (entropy Q - entropy F - τ) / 3
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let BF (n : ℕ) : Set (Block n) := {s |
    δ ≤ |(∑ i : Fin n, -Real.log (F (s i)).toReal) / (n : ℝ) - entropy F|}
  let BQ (n : ℕ) : Set (Block n) := {y |
    δ ≤ |(∑ i : Fin n, -Real.log (Q (y i)).toReal) / (n : ℝ) - entropy Q|}
  have ht := (iid_information_bad_tendsto F hF hδ).add (iid_information_bad_tendsto Q hQ hδ)
  rw [zero_add] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · exact Eventually.of_forall (fun _ => zero_le)
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    let S := iidBlock F n
    let Y := iidBlock Q n
    let a := ENNReal.ofReal (Real.exp (-(n : ℝ) * τ))
    let J := productLaw (A n) S
    let g (x : Block n × Block n) := f n x.1 x.2
    let K (w : Block n) := S.map (f n w)
    let Bad (x : Block n × Block n) : Prop := ¬ Y (g x) ≤ a * K x.1 (g x)
    have hmap : J.map g = Y := by
      change J.map g = iidBlock Q n
      rw [← hout n]
      simp only [J, productLaw, PMF.map_bind, PMF.map_comp, Function.comp_def, g, S]
    have happ (w s : Block n) : K w (f n w s) = S s := by
      classical
      dsimp only [K]
      rw [PMF.map_apply, tsum_eq_single s]
      · simp
      · intro t ht
        rw [if_neg (fun h => ht (hf n w h.symm))]
    have htest :
        (∑' w : Block n, A n w * (K w).toMeasure
          {y | ¬Y y ≤ a * K w y}) = J.toMeasure {x | Bad x} := by
      rw [show J = productLaw (A n) S from rfl, productLaw, PMF.toMeasure_bind_apply _ _ _ (Set.to_countable _).measurableSet]
      apply tsum_congr
      intro w
      congr 1
      dsimp only [K]
      rw [pmf_toMeasure_map _ (measurable_of_countable _),
        pmf_toMeasure_map _ (measurable_of_countable _),
        Measure.map_apply (measurable_of_countable _) (Set.to_countable _).measurableSet,
        Measure.map_apply (measurable_of_countable _) (Set.to_countable _).measurableSet]
      rfl
    change _ ≤ S.toMeasure (BF n) + Y.toMeasure (BQ n)
    rw [htest]
    have hsub : {x | Bad x} ∩ J.support ⊆
        Prod.snd ⁻¹' BF n ∪ g ⁻¹' BQ n := by
      rintro ⟨w, s⟩ ⟨hbad, hs⟩
      by_contra! hnot
      have hFbad : s ∉ BF n := fun h => hnot (Or.inl h)
      have hQbad : f n w s ∉ BQ n := fun h => hnot (Or.inr h)
      have hS : s ∈ S.support := by
        intro hz
        exact hs (by rw [productLaw_apply, hz, mul_zero])
      have hY : f n w s ∈ Y.support := by
        rw [← hmap]
        exact (PMF.mem_support_map_iff _ _ _).mpr ⟨(w, s), hs, rfl⟩
      have hFsum := iidBlock_toReal_log F hS
      have hQsum := iidBlock_toReal_log Q hY
      have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
      have hFr : -δ < (∑ i : Fin n, -Real.log (F (s i)).toReal) / (n : ℝ) - entropy F ∧
          (∑ i : Fin n, -Real.log (F (s i)).toReal) / (n : ℝ) - entropy F < δ :=
        abs_lt.mp (lt_of_not_ge hFbad)
      have hQr : -δ < (∑ i : Fin n, -Real.log (Q (f n w s i)).toReal) / (n : ℝ) - entropy Q ∧
          (∑ i : Fin n, -Real.log (Q (f n w s i)).toReal) / (n : ℝ) - entropy Q < δ :=
        abs_lt.mp (lt_of_not_ge hQbad)
      have hFlt := (div_lt_iff₀ hn').mp (show (∑ i : Fin n, -Real.log (F (s i)).toReal) / (n : ℝ) <
        entropy F + δ by linarith [hFr.2])
      have hQgt := (lt_div_iff₀ hn').mp (show entropy Q - δ <
        (∑ i : Fin n, -Real.log (Q (f n w s i)).toReal) / (n : ℝ) by linarith [hQr.1])
      rw [Finset.sum_neg_distrib, ← hFsum] at hFlt
      rw [Finset.sum_neg_distrib, ← hQsum] at hQgt
      have hSpos : 0 < (S s).toReal := ENNReal.toReal_pos hS (S.apply_ne_top s)
      have hYpos : 0 < (Y (f n w s)).toReal :=
        ENNReal.toReal_pos hY (Y.apply_ne_top _)
      have hlog : Real.log (Y (f n w s)).toReal ≤
          -(n : ℝ) * τ + Real.log (S s).toReal := by
        change -(Real.log (S s).toReal) < _ at hFlt
        change _ < -(Real.log (Y (f n w s)).toReal) at hQgt
        have hδ' : τ ≤ entropy Q - entropy F - 2 * δ := by dsimp [δ]; linarith
        have hm := mul_le_mul_of_nonneg_right hδ' hn'.le
        nlinarith
      have hr := Real.exp_le_exp.mpr hlog
      rw [Real.exp_log hYpos, Real.exp_add, Real.exp_log hSpos] at hr
      apply hbad
      change Y (f n w s) ≤ a * K w (f n w s)
      rw [happ, ← ENNReal.ofReal_toReal (Y.apply_ne_top _), show a = _ from rfl,
        ← ENNReal.ofReal_toReal (S.apply_ne_top s), ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
      exact ENNReal.ofReal_le_ofReal hr
    have hB : MeasurableSet {x | Bad x} := (Set.to_countable _).measurableSet
    rw [← J.toMeasure_apply_inter_support hB]
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    rw [← Measure.map_apply measurable_snd ((BF n).to_countable.measurableSet),
      ← Measure.map_apply (measurable_of_countable g) ((BQ n).to_countable.measurableSet),
      ← pmf_toMeasure_map _ (measurable_of_countable g), hmap, productLaw_toMeasure]
    change ((A n).toMeasure.prod S.toMeasure).snd (BF n) + _ ≤ _
    rw [Measure.snd_prod]

private theorem cutoff_test_failure_tendsto (W F : PMF ℕ)
    (hW : mean W ≠ ⊤) (hF : mean F ≠ ⊤) {τ : ℝ}
    (hτ : τ < entropy (additiveOutput W F) - entropy F) :
    Tendsto (fun n : ℕ => ∑' w : Block n, iidBlock W n w *
      (additiveBlock F w).toMeasure
        {y | ¬ iidBlock (additiveOutput W F) n y ≤
          ENNReal.ofReal (Real.exp (-(n : ℝ) * τ)) * additiveBlock F w y}) atTop (𝓝 0) := by
  refine iid_cutoff_test_failure_tendsto F (additiveOutput W F) hF ?_
    (iidBlock W) (fun _ => blockAdd) ?_ (additiveBlock_output W F) hτ
  · rw [mean_additiveOutput]
    exact ENNReal.add_ne_top.mpr ⟨hW, hF⟩
  · intro n w s t h
    funext i
    exact Nat.add_left_cancel (congrFun h i)

/-- The information-density test and a good set of uniformly positive input
mass give a code at every sufficiently large block length. -/
theorem eventual_threshold_packing
    (A Q : (n : ℕ) → PMF (Block n)) (K : (n : ℕ) → Block n → PMF (Block n))
    (g : (n : ℕ) → Set (Block n)) {c η : ℝ≥0∞}
    (hc : 0 < c) (hη : 0 < η)
    (hG : ∀ᶠ n : ℕ in atTop, c ≤ (A n).toMeasure (g n))
    (hout : ∀ n, (A n).bind (K n) = Q n)
    {r τ : ℝ} (hr : 0 < r) (hτr : r < τ)
    (hlimit : Tendsto (fun n : ℕ => ∑' w : Block n, A n w * (K n w).toMeasure
      {y | ¬ Q n y ≤ ENNReal.ofReal (Real.exp (-(n : ℝ) * τ)) * K n w y}) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, ∃ (M : ℕ) (word : Fin (M + 1) → Block n)
      (decode : Block n → Fin (M + 1)), (∀ i, word i ∈ g n) ∧
      (∀ i, (K n (word i)).toMeasure {y | decode y ≠ i} ≤ η) ∧
      (n : ℝ) * r < Real.log (M + 1) := by
  let η' := η * c * ENNReal.ofReal (1 / 4)
  have hη' : 0 < η' := ENNReal.mul_pos (ENNReal.mul_pos hη.ne' hc.ne').ne'
    ((ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 1 / 4))).ne'
  have hfail := hlimit.eventually_lt_const hη'
  let e (n : ℕ) := Real.exp (-(n : ℝ) * τ)
  let M (n : ℕ) := ⌊Real.exp ((n : ℝ) * r)⌋₊
  have hpackrate : ∀ᶠ n : ℕ in atTop, ((M n + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (e n) < η' := by
    have hratio : 0 ≤ Real.exp (r - τ) ∧ Real.exp (r - τ) < 1 := ⟨Real.exp_nonneg _, by
      rw [← Real.exp_zero, Real.exp_lt_exp]
      linarith⟩
    have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one hratio.1 hratio.2).const_mul (2 : ℝ)
    rw [mul_zero] at hl
    have hreal := ((ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp hl).eventually_lt_const
      (show ENNReal.ofReal 0 < η' by simpa using hη')
    filter_upwards [hreal] with n hn
    change ENNReal.ofReal (2 * Real.exp (r - τ) ^ n) < η' at hn
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    apply lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ?_) hn
    have hp : 0 ≤ (n : ℝ) * r := mul_nonneg (Nat.cast_nonneg n) hr.le
    have he : 1 ≤ Real.exp ((n : ℝ) * r) := by simpa using Real.exp_le_exp.mpr hp
    have hM := Nat.floor_le (Real.exp_nonneg ((n : ℝ) * r))
    have heq : 2 * Real.exp ((n : ℝ) * r) * e n = 2 * Real.exp (r - τ) ^ n := by
      dsimp only [e]
      rw [mul_assoc, ← Real.exp_add, ← Real.exp_nat_mul]
      congr 2
      ring
    rw [← heq]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
    push_cast
    dsimp [M]
    linarith
  filter_upwards [hG, hfail, hpackrate, eventually_gt_atTop (0 : ℕ)] with n hgn hfn hpn hn
  let a := ENNReal.ofReal (e n)
  let test (w : Block n) : Set (Block n) := {y | Q n y ≤ a * K n w y}
  have hq : (A n).bind (K n) = Q n := hout n
  have hsmall (w : Block n) : ((A n).bind (K n)).toMeasure (test w) ≤ a := by
    rw [hq]
    exact threshold_test_mass _ _ _
  have hval : (∑' w, A n w * (K n w).toMeasure (test w)ᶜ) +
      ((M n + 1 : ℕ) : ℝ≥0∞) * a < η * (A n).toMeasure (g n) := by
    refine (ENNReal.add_lt_add hfn hpn).trans_le ?_
    have h := mul_le_mul' (le_refl η) hgn
    have h' : η' + η' ≤ η * c := by
      dsimp [η']
      rw [← mul_add, ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)]
      calc
        _ ≤ (η * c) * ENNReal.ofReal 1 :=
          mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (by norm_num))
        _ = _ := by simp
    exact h'.trans h
  obtain ⟨word, decode, hw, he⟩ := one_shot_packing (A n) (K n) test (g n)
    (Nat.succ_pos (M n)) hsmall hval
  refine ⟨M n, word, decode, hw, he, ?_⟩
  have h := Nat.lt_floor_add_one (Real.exp ((n : ℝ) * r))
  have hl := Real.log_lt_log (Real.exp_pos _) h
  rwa [Real.log_exp] at hl

/-- A fixed positive error tolerance is attainable at every sufficiently
large length whenever the idle mean has slack and the packet rate is below
the additive mutual information. -/
theorem eventual_idle_codes (W F : PMF ℕ) (hW : mean W ≠ ⊤) (hF : mean F ≠ ⊤)
    (hf0 : F 0 = 0) {m r : ℝ} (hm : (mean W).toReal < m)
    (hr : 0 < r) (hrI : r < entropy (additiveOutput W F) - entropy F)
    {η : ℝ≥0∞} (hη : 0 < η) (_hη1 : η ≤ 1) :
    ∀ᶠ n : ℕ in atTop, ∃ (M : ℕ) (c : Code n M),
      c.Meets F .full ((n : ℝ) * (m + (mean F).toReal)) η ∧ (n : ℝ) * r < Real.log (M + 1) := by
  let τ := (r + (entropy (additiveOutput W F) - entropy F)) / 2
  have hτr : r < τ := by dsimp [τ]; linarith
  have hτI : τ < entropy (additiveOutput W F) - entropy F := by dsimp [τ]; linarith
  let g (n : ℕ) : Set (Block n) := {w | (∑ i : Fin n, (w i : ℝ)) ≤ (n : ℝ) * m}
  let A (n : ℕ) := iidBlock W n
  let d := m - (mean W).toReal
  have hd : 0 < d := sub_pos.mpr hm
  have hcost := iid_cost_bad_tendsto W hW hd
  have hG : ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ≥0∞) ≤ (A n).toMeasure (g n) := by
    have hh := hcost.eventually_lt_const (show (0 : ℝ≥0∞) < 1 / 2 by norm_num)
    filter_upwards [hh, eventually_gt_atTop (0 : ℕ)] with n hn hn0
    have hsub : (g n)ᶜ ⊆ {w | d ≤ |(∑ i : Fin n, (w i : ℝ)) / (n : ℝ) - (mean W).toReal|} := by
      intro w hw
      have hn' : 0 < (n : ℝ) := by exact_mod_cast hn0
      have hlt : (n : ℝ) * m < ∑ i : Fin n, (w i : ℝ) := lt_of_not_ge hw
      have h := (lt_div_iff₀ hn').mpr (by rwa [mul_comm])
      have hdiff : d ≤ (∑ i : Fin n, (w i : ℝ)) / (n : ℝ) - (mean W).toReal :=
        sub_le_sub_right h.le _
      exact hdiff.trans (le_abs_self _)
    have hl := (measure_mono hsub).trans_lt hn
    have he := measure_add_measure_compl (μ := (A n).toMeasure) ((g n).to_countable.measurableSet)
    rw [measure_univ] at he
    have hr := congrArg ENNReal.toReal he
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at hr
    have hl' := ENNReal.toReal_mono (by simp : (1 / 2 : ℝ≥0∞) ≠ ⊤) hl.le
    have hf : (1 / 2 : ℝ) ≤ ((A n).toMeasure (g n)).toReal := by
      norm_num at hl'
      linarith
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    simpa using ENNReal.ofReal_le_ofReal hf
  have hpack := eventual_threshold_packing A (fun n => iidBlock (additiveOutput W F) n)
    (fun _ => additiveBlock F) g (by norm_num : (0 : ℝ≥0∞) < 1 / 2) hη
    hG (additiveBlock_output W F) hr hτr (cutoff_test_failure_tendsto W F hW hF hτI)
  filter_upwards [hpack] with n hn
  obtain ⟨M, word, decode, hw, he, hrate⟩ := hn
  refine ⟨M, idleCode word decode, idleCode_meets word decode F hf0 ?_ he, hrate⟩
  · intro u
    have hw' : (∑ i : Fin n, (word u i : ℝ)) ≤ (n : ℝ) * m := hw u
    have hm0 : 0 ≤ m := ENNReal.toReal_nonneg.trans hm.le
    have hsum : (∑ i : Fin n, (word u i : ℝ≥0∞)) =
        ENNReal.ofReal (∑ i : Fin n, (word u i : ℝ)) := by
      rw [← Nat.cast_sum, ← ENNReal.ofReal_natCast, Nat.cast_sum]
    have hservice : (n : ℝ≥0∞) * mean F = ENNReal.ofReal ((n : ℝ) * (mean F).toReal) := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast, ENNReal.ofReal_toReal hF]
    rw [hsum, hservice, ← ENNReal.ofReal_add
      (Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _))
      (mul_nonneg (Nat.cast_nonneg n) ENNReal.toReal_nonneg)]
    exact ENNReal.ofReal_le_ofReal (by linarith)


theorem achievableAt_of_all_fixed_errors (F : PMF ℕ) (fb : Feedback) {rate R : ℝ}
    (h : ∀ γ : ℝ, 0 < γ → ∀ j : ℕ, ∀ᶠ n in atTop, ∃ (M : ℕ) (c : Code n M),
      c.Meets F fb (n / rate) (ENNReal.ofReal (1 / ((j : ℝ) + 1))) ∧
        R - γ < rate * Real.log (M + 1) / n) :
    AchievableAt F fb rate R := by
  intro γ hγ
  have he (j : ℕ) := Filter.eventually_atTop.mp (h γ hγ j)
  choose N hN using he
  let level (n : ℕ) := if hn : N 0 ≤ n then
    ((Finset.range (n + 1)).filter (fun j => N j ≤ n)).max' ⟨0, by simp [hn]⟩ else 0
  have hLevel : Tendsto level atTop atTop := by
    apply tendsto_atTop.2
    intro j
    filter_upwards [eventually_ge_atTop (max (N 0) (max (N j) j))] with n hn
    have h0 := (le_max_left (N 0) (max (N j) j)).trans hn
    have hj := (le_max_right (N 0) (max (N j) j)).trans hn
    dsimp only [level]
    rw [dif_pos h0]
    apply Finset.le_max'
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le ((le_max_right _ _).trans hj), (le_max_left _ _).trans hj⟩
  let err (j : ℕ) : ℝ≥0∞ := ENNReal.ofReal (1 / ((j : ℝ) + 1))
  have herr : Tendsto err atTop (𝓝 0) := by
    have hr := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 1)
    simpa only [err, Function.comp_def, Nat.cast_add, Nat.cast_one, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp hr
  refine ⟨err ∘ level, herr.comp hLevel, ?_⟩
  filter_upwards [eventually_ge_atTop (N 0)] with n hn
  have hmem := Finset.max'_mem ((Finset.range (n + 1)).filter (fun j => N j ≤ n))
    (show ((Finset.range (n + 1)).filter (fun j => N j ≤ n)).Nonempty from ⟨0, by simp [hn]⟩)
  have h : N (level n) ≤ n := by
    dsimp only [level]
    rw [dif_pos hn]
    exact (Finset.mem_filter.mp hmem).2
  exact hN (level n) n h

theorem capacityAt_full_eq_variational (F : PMF ℕ) (hF : mean F ≠ ⊤) (hf0 : F 0 = 0)
    {m rate : ℝ} (hm : 0 < m) (hrate : 0 < rate)
    (hbudget : m + (mean F).toReal = 1 / rate) :
    capacityAt F .full rate = ENNReal.ofReal (rate * (optimalOutputEntropy F m - entropy F)) := by
  apply le_antisymm (capacityAt_full_le_variational F hF hm hrate hbudget)
  let U := optimalOutputEntropy F m - entropy F
  by_cases hU : 0 < U
  · have hAch : AchievableAt F .full rate (rate * U) := by
      apply achievableAt_of_all_fixed_errors
      intro γ hγ j
      let r := (max 0 (U - γ / rate) + U) / 2
      have hru : r < U := by
        have h : max 0 (U - γ / rate) < U := max_lt_iff.mpr ⟨hU, by linarith [div_pos hγ hrate]⟩
        dsimp [r]
        linarith
      have hr0 : 0 < r := by
        have h : 0 ≤ max 0 (U - γ / rate) := le_max_left _ _
        dsimp [r]
        linarith
      have hrγ : U - γ / rate < r := by
        have h := le_max_right (0 : ℝ) (U - γ / rate)
        dsimp [r] at *
        linarith
      obtain ⟨W, hW, hopt⟩ := optimalOutputEntropy_attained F hF hm.le
      have hWfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hW
      let b := (U - r) / (2 * U)
      have hb : 0 < b := div_pos (sub_pos.mpr hru) (by positivity)
      have hb1 : b < 1 := by
        dsimp [b]
        exact (div_lt_one (by positivity)).mpr (by linarith)
      let W' := mixLaw W (PMF.pure 0) (sub_nonneg.mpr hb1.le) hb.le (sub_add_cancel 1 b)
      have hmean : mean W' ≠ ⊤ := by
        rw [mean_mixLaw, mean_pure, Nat.cast_zero, mul_zero, add_zero]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hWfin
      have hW' : (mean W').toReal < m := by
        rw [mean_mixLaw, mean_pure, Nat.cast_zero, mul_zero, add_zero,
          ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hb1.le)]
        have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hW
        rw [ENNReal.toReal_ofReal hm.le] at hh
        have h := mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hb1.le)
        nlinarith [mul_pos hb hm]
      have hI : r < entropy (additiveOutput W' F) - entropy F := by
        have hs : mean (additiveOutput W F) ≠ ⊤ := by
          rw [mean_additiveOutput]
          exact ENNReal.add_ne_top.mpr ⟨hWfin, hF⟩
        have h0 : additiveOutput (PMF.pure 0) F = F := by
          rw [additiveOutput, PMF.pure_bind, shiftLaw]
          simp only [Nat.zero_add]
          exact PMF.map_id _
        have h := entropy_mixLaw_ge hs hF (sub_nonneg.mpr hb1.le) hb.le (sub_add_cancel 1 b)
        rw [additiveOutput_mixLaw, h0]
        rw [hopt] at h
        have heq : (1 - b) * U = (U + r) / 2 := by
          dsimp [b]
          field_simp [hU.ne']
          ring
        dsimp [U] at heq
        nlinarith
      let η := ENNReal.ofReal (1 / ((j : ℝ) + 1))
      have hη : 0 < η := ENNReal.ofReal_pos.mpr (by positivity)
      have hη1 : η ≤ 1 := by
        rw [← ENNReal.ofReal_one]
        change ENNReal.ofReal (1 / ((j : ℝ) + 1)) ≤ ENNReal.ofReal 1
        exact ENNReal.ofReal_le_ofReal ((div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) j]))
      have he := eventual_idle_codes W' F hmean hF hf0 hW' hr0 hI hη hη1
      filter_upwards [he, eventually_gt_atTop (0 : ℕ)] with n hn hn0
      obtain ⟨M, c, hc, hcr⟩ := hn
      refine ⟨M, c, ?_, ?_⟩
      · rw [hbudget, show (n : ℝ) * (1 / rate) = n / rate by ring] at hc
        exact hc
      · have hn' : 0 < (n : ℝ) := by exact_mod_cast hn0
        have h₁ : rate * U - γ < rate * r := by
          have h := mul_lt_mul_of_pos_left hrγ hrate
          field_simp [hrate.ne'] at h
          nlinarith
        apply h₁.trans
        apply (lt_div_iff₀ hn').mpr
        have h := mul_lt_mul_of_pos_left hcr hrate
        nlinarith
    exact le_iSup (fun R : {R : ℝ // AchievableAt F .full rate R} =>
      ENNReal.ofReal (R : ℝ)) ⟨rate * U, hAch⟩
  · rw [show ENNReal.ofReal (rate * U) = 0 from ENNReal.ofReal_eq_zero.mpr
      (mul_nonpos_of_nonneg_of_nonpos hrate.le (le_of_not_gt hU))]
    exact zero_le

end FifoFeedback
