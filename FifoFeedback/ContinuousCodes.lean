module

public import FifoFeedback.ContinuousExactCoding

@[expose] public section


/-! # Realizing a packed continuous channel code in the FIFO model -/

namespace FifoFeedback

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

def continuousExtendBlock : {n : ℕ} → ContinuousBlock n → ContinuousSchedule
  | 0, _ => fun _ => 0
  | n + 1, a => fun i => if i = n then a.2 else continuousExtendBlock a.1 i

theorem measurable_continuousExtendBlock (n i : ℕ) :
    Measurable (fun a : ContinuousBlock n => continuousExtendBlock a i) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    by_cases h : i = n
    · simpa only [continuousExtendBlock, if_pos h] using
        (measurable_snd : Measurable (Prod.snd : ContinuousBlock n × ℝ≥0 → _))
    · simpa only [continuousExtendBlock, if_neg h, Function.comp_def] using
        ih.comp (measurable_fst : Measurable (Prod.fst : ContinuousBlock n × ℝ≥0 → _))

theorem continuousPrefix_congr {a b : ContinuousSchedule} (n : ℕ)
    (h : ∀ i < n, a i = b i) : continuousPrefix a n = continuousPrefix b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact Prod.ext (ih (fun i hi => h i (hi.trans n.lt_succ_self))) (h n n.lt_succ_self)

theorem continuousPrefix_extend {n : ℕ} (a : ContinuousBlock n) :
    continuousPrefix (continuousExtendBlock a) n = a := by
  induction n with
  | zero => cases a; rfl
  | succ n ih =>
    have h := continuousPrefix_congr n (a := continuousExtendBlock a) (b := continuousExtendBlock a.1)
      (fun i hi => if_neg hi.ne)
    change (continuousPrefix (continuousExtendBlock a) n, continuousExtendBlock a n) = a
    rw [h, ih]
    exact Prod.ext rfl (if_pos rfl)

theorem continuousRun_gaps_eq_policy {M : ℕ} (f : ContinuousEncoder M) (u : Fin (M + 1))
    (n : ℕ) (s : ContinuousBlock n) :
    continuousGaps (continuousRun f u n s) =
      continuousPolicyGaps (fun i y => f i u (continuousSums y) - continuousLast (continuousSums y)) s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let d := continuousRun f u n s.1
    let w := fun i (y : ContinuousBlock i) => f i u (continuousSums y) - continuousLast (continuousSums y)
    change (continuousGaps d, max (f n u d) (continuousLast d) + s.2 - continuousLast d) =
      (continuousPolicyGaps w s.1, w n (continuousPolicyGaps w s.1) + s.2)
    rw [← ih]
    have h : w n (continuousGaps d) = f n u d - continuousLast d := by
      dsimp [w]
      rw [continuousSums_gaps d (continuousRun_ordered f u n s.1)]
    rw [h]
    congr 1
    by_cases hx : f n u d ≤ continuousLast d
    · rw [max_eq_right hx, add_tsub_cancel_left, tsub_eq_zero_of_le hx, zero_add]
    · rw [max_eq_left (le_of_not_ge hx), add_comm _ s.2,
        add_tsub_assoc_of_le (le_of_not_ge hx), add_comm]

theorem continuousBlockSum_gaps_of_run {M : ℕ} (f : ContinuousEncoder M)
    (u : Fin (M + 1)) (n : ℕ) (s : ContinuousBlock n) :
    continuousServiceSum (continuousGaps (continuousRun f u n s)) =
      continuousLast (continuousRun f u n s) := by
  rw [← ContinuousCode.continuousLast_sums, continuousSums_gaps _ (continuousRun_ordered f u n s)]

theorem ContinuousCode.meets_of_conditional {n M : ℕ} (c : ContinuousCode n M)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] {fb : Feedback} {T : ℝ} {ε : ℝ≥0∞}
    (hp : c.permitted fb)
    (hord : ∀ u, ∀ᵐ s ∂continuousServices F n, continuousOrdered (continuousRunArrivals c.encode u n s))
    (ht : ∀ u, (∫⁻ s, (continuousLast (continuousRun c.encode u n s) : ℝ≥0∞) ∂continuousServices F n)
      ≤ ENNReal.ofReal T)
    (he : ∀ u, continuousServices F n {s | c.decode (continuousRun c.encode u n s) ≠ u} ≤ ε) :
    c.Meets F fb T ε := by
  refine ⟨hp, ?_, ?_, ?_⟩
  · unfold ordered trialLaw
    have H : Measurable (fun z : Fin (M + 1) × ContinuousBlock n =>
        continuousRunArrivals c.encode z.1 n z.2) := by
      intro B hB
      have he : (fun z : Fin (M + 1) × ContinuousBlock n =>
          continuousRunArrivals c.encode z.1 n z.2) ⁻¹' B =
            ⋃ u : Fin (M + 1), {u} ×ˢ ((continuousRunArrivals c.encode u n) ⁻¹' B) := by
        ext z
        simp
      rw [he]
      exact MeasurableSet.iUnion fun u => (measurableSet_singleton u).prod
        (measurable_continuousRunArrivals c.measurable_encode u n hB)
    have hA : MeasurableSet {z : Fin (M + 1) × ContinuousBlock n |
        continuousOrdered (continuousRunArrivals c.encode z.1 n z.2)} :=
      H (measurableSet_continuousOrdered n)
    rw [Measure.ae_prod_iff_ae_ae hA]
    exact ae_of_all _ hord
  · unfold expectedTime jointLaw trialLaw
    have hm : Measurable (fun z : Fin (M + 1) × ContinuousBlock n =>
        (continuousLast z.2 : ℝ≥0∞)) :=
      measurable_coe_nnreal_ennreal.comp ((measurable_continuousLast n).comp measurable_snd)
    have hmr : Measurable (fun z : Fin (M + 1) × ContinuousBlock n =>
        (continuousLast (continuousRun c.encode z.1 n z.2) : ℝ≥0∞)) := hm.comp (c.measurable_run n)
    rw [lintegral_map hm (c.measurable_run n), lintegral_prod _ hmr.aemeasurable]
    refine (lintegral_mono ht).trans ?_
    simp
  · unfold error jointLaw trialLaw
    have hm : MeasurableSet {z : Fin (M + 1) × ContinuousBlock n | c.decode z.2 ≠ z.1} :=
      (measurableSet_eq_fun (c.measurable_decode.comp measurable_snd) measurable_fst).compl
    rw [Measure.map_apply (c.measurable_run n) hm, Measure.prod_apply ((c.measurable_run n) hm)]
    refine (lintegral_mono he).trans ?_
    simp

theorem continuousAchievableAt_of_all_fixed_errors (F : Measure ℝ≥0) (fb : Feedback) {rate R : ℝ}
    (h : ∀ γ : ℝ, 0 < γ → ∀ j : ℕ, ∀ᶠ n in atTop,
      ∃ (M : ℕ) (c : ContinuousCode n M),
        c.Meets F fb (n / rate) (ENNReal.ofReal (1 / ((j : ℝ) + 1))) ∧
        R - γ < rate * Real.log (M + 1) / n) :
    ContinuousAchievableAt F fb rate R := by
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

end FifoFeedback
