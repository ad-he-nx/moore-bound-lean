module

public import FifoFeedback.AdditiveCoding
public import FifoFeedback.OptimizeRate
public import FifoFeedback.RoundTwo
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

@[expose] public section

set_option backward.privateInPublic true


/-! # No-feedback coding from exact iid departure gaps -/

namespace FifoFeedback

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

private def queueGaps {n : ℕ} (a s : Block n) : Block n :=
  departureGaps (departureBlock a s)

private theorem queueGaps_injective {n : ℕ} (a : Block n) :
    Function.Injective (queueGaps a) := by
  intro s t h
  have hd := congrArg (departureBlock (fun _ => 0)) h
  simp only [queueGaps, departures_of_gaps (departureBlock_mono a _)] at hd
  have h' := (departureBlock_eq_iff.mp hd).2
  exact h'.trans (departureBlock_eq_iff.mp (rfl : departureBlock a t = _)).2.symm

private noncomputable def gapTransition (p : PMF ℕ) {n : ℕ} (a : Block n) : PMF (Block n) :=
  (iidBlock p n).map (queueGaps a)

private theorem gapOutput_bind (p : PMF ℕ) {n : ℕ} (A : PMF (Block n)) :
    A.bind (gapTransition p) = gapOutput p A := by
  simp only [gapOutput, blockOutput, serviceTransition, PMF.map_bind, PMF.map_comp,
    Function.comp_def]
  rfl

private noncomputable def completionCost (p : PMF ℕ) {n : ℕ} (a : Block n) : ℝ≥0∞ :=
  ∑' y, gapTransition p a y * (∑ i : Fin n, (y i : ℝ≥0∞))

private theorem completionCost_departure (p : PMF ℕ) {n : ℕ} (a : Block n) :
    completionCost p a =
      ∑' s, iidBlock p n s * (lastDeparture (departureBlock a s) : ℝ≥0∞) := by
  rw [completionCost, gapTransition, expect_map]
  apply tsum_congr
  intro s
  rw [← Nat.cast_sum, ← lastDeparture_cumulative, queueGaps,
    departures_of_gaps (departureBlock_mono a s)]

private theorem good_schedule_mass (p q : PMF ℕ) {n : ℕ} (hn : 0 < n)
    (A : PMF (Block n)) (hout : A.bind (gapTransition p) = iidBlock q n)
    (hq : mean q ≠ ⊤) {B : ℝ} (hB : 0 < B) :
    ENNReal.ofReal (1 - (mean q).toReal / B) ≤
      A.toMeasure {a | a ∈ A.support ∧ completionCost p a ≤ ENNReal.ofReal ((n : ℝ) * B)} := by
  let bound := ENNReal.ofReal ((n : ℝ) * B)
  let admissible : Set (Block n) := {a | completionCost p a ≤ bound}
  have hnB : 0 < (n : ℝ) * B := mul_pos (by exact_mod_cast hn) hB
  have hexpect : (∫⁻ a, completionCost p a ∂A.toMeasure) = n * mean q := by
    rw [lintegral_countable']
    simp_rw [A.toMeasure_apply_singleton _ (measurableSet_singleton _), mul_comm (completionCost p _)]
    simp only [completionCost]
    rw [← expect_bind, hout, iidBlock_expected_sum]
  have hmarkov := mul_meas_ge_le_lintegral (μ := A.toMeasure)
    (measurable_of_countable (completionCost p)) bound
  rw [hexpect] at hmarkov
  have hsub : admissibleᶜ ⊆ {a | bound ≤ completionCost p a} := by
    intro a ha
    change ¬ completionCost p a ≤ bound at ha
    exact le_of_not_ge ha
  have hbad : bound * A.toMeasure admissibleᶜ ≤ (n : ℝ≥0∞) * mean q :=
    (mul_le_mul' le_rfl (measure_mono hsub)).trans hmarkov
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) hq) hbad
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hnB.le, ENNReal.toReal_mul,
    ENNReal.toReal_natCast] at hreal
  have hratio : (A.toMeasure admissibleᶜ).toReal ≤ (mean q).toReal / B := by
    apply (le_div_iff₀ hB).mpr
    apply le_of_mul_le_mul_left _ (show 0 < (n : ℝ) by exact_mod_cast hn)
    nlinarith
  have heq := measure_add_measure_compl (μ := A.toMeasure) admissible.to_countable.measurableSet
  rw [measure_univ] at heq
  have hcomp := congrArg ENNReal.toReal heq
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at hcomp
  rw [show {a | a ∈ A.support ∧ completionCost p a ≤ ENNReal.ofReal ((n : ℝ) * B)} =
    admissible ∩ A.support by ext a; exact and_comm]
  rw [A.toMeasure_apply_inter_support admissible.to_countable.measurableSet,
    ← ENNReal.ofReal_toReal (measure_ne_top A.toMeasure admissible)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

private def arrivalCode {n M : ℕ} (word : Fin (M + 1) → Block n)
    (decode : Block n → Fin (M + 1)) : Code n M :=
  ⟨fun i u _ => extendBlock (word u) i, decode ∘ departureGaps⟩

private theorem arrivalCode_meets {n M : ℕ} (p : PMF ℕ) (word : Fin (M + 1) → Block n)
    (decode : Block n → Fin (M + 1)) {T : ℝ} {η : ℝ≥0∞}
    (ha : ∀ u, StrictMono (word u))
    (ht : ∀ u, completionCost p (word u) ≤ ENNReal.ofReal T)
    (he : ∀ u, (gapTransition p (word u)).toMeasure {y | decode y ≠ u} ≤ η) :
    (arrivalCode word decode).Meets p .none T η := by
  let c := arrivalCode word decode
  have hc : c.permitted .none := fun _ _ _ _ _ => rfl
  have ha' (u : Fin (M + 1)) : c.arrivals u = word u :=
    funext fun i => extendBlock_apply _ i
  have hout (u : Fin (M + 1)) (s : Block n) :
      c.outputs u s = (word u, departureBlock (word u) s) := by
    rw [c.outputs_none hc, ha']
  refine ⟨hc, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨u, -, hu⟩ := (PMF.mem_support_bind_iff _ _ _).mp hx
    obtain ⟨s, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hu
    rw [hout]
    exact ha u
  · change c.expectedTime p ≤ _
    unfold Code.expectedTime Code.outcomeLaw
    rw [expect_bind]
    simp_rw [expect_map, hout, ← completionCost_departure]
    exact (ENNReal.tsum_le_tsum (fun u => mul_le_mul' le_rfl (ht u))).trans_eq
      (by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul])
  · change c.error p ≤ η
    rw [error_as_measure, Code.outcomeLaw, PMF.toMeasure_bind_apply _ _ _
      (Set.to_countable _).measurableSet]
    have h (u : Fin (M + 1)) :
        ((iidBlock p n).map (fun s => (u, c.outputs u s))).toMeasure
          {x | c.decode x.2.2 ≠ x.1} =
        (gapTransition p (word u)).toMeasure {y | decode y ≠ u} := by
      rw [gapTransition, pmf_toMeasure_map _ (measurable_of_countable _),
        pmf_toMeasure_map _ (measurable_of_countable _), Measure.map_apply (measurable_of_countable _)
          (Set.to_countable _).measurableSet,
        Measure.map_apply (measurable_of_countable _) (Set.to_countable _).measurableSet]
      congr 1
      ext s
      simp only [mem_preimage, mem_ofPred_eq, hout]
      rfl
    simp_rw [h]
    exact (ENNReal.tsum_le_tsum (fun u => mul_le_mul' le_rfl (he u))).trans_eq
      (by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul])

/-- Exact iid gaps at a smaller cost budget allow no-feedback codes at every
large block length, by selecting words with bounded conditional mean cost. -/
theorem eventual_exact_gap_codes (p q : PMF ℕ) (hp : mean p ≠ ⊤) (hq : mean q ≠ ⊤)
    (A : (n : ℕ) → PMF (Block n))
    (hstrict : ∀ n a, a ∈ (A n).support → StrictMono a)
    (hout : ∀ n, gapOutput p (A n) = iidBlock q n)
    {B r : ℝ} (hB : (mean q).toReal < B) (hr : 0 < r) (hrI : r < entropy q - entropy p)
    {η : ℝ≥0∞} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∃ (M : ℕ) (c : Code n M),
      c.Meets p .none ((n : ℝ) * B) η ∧ (n : ℝ) * r < Real.log (M + 1) := by
  let g (n : ℕ) := {a | a ∈ (A n).support ∧
    completionCost p a ≤ ENNReal.ofReal ((n : ℝ) * B)}
  let c := ENNReal.ofReal (1 - (mean q).toReal / B)
  let τ := (r + (entropy q - entropy p)) / 2
  have hB0 : 0 < B := ENNReal.toReal_nonneg.trans_lt hB
  have hc : 0 < c := ENNReal.ofReal_pos.mpr (sub_pos.mpr ((div_lt_one hB0).mpr hB))
  have hout' (n : ℕ) : (A n).bind (gapTransition p) = iidBlock q n := by
    rw [gapOutput_bind, hout]
  have hG : ∀ᶠ n : ℕ in atTop, c ≤ (A n).toMeasure (g n) :=
    (eventually_gt_atTop 0).mono (fun n hn => good_schedule_mass p q hn (A n) (hout' n) hq hB0)
  have hcut := iid_cutoff_test_failure_tendsto p q hp hq A (fun _ => queueGaps)
    (fun _ => queueGaps_injective) hout' (τ := τ) (by dsimp [τ]; linarith)
  filter_upwards [eventual_threshold_packing A (iidBlock q) (fun _ => gapTransition p)
    g hc hη hG hout' hr (show r < τ by dsimp [τ]; linarith) hcut] with n hn
  obtain ⟨M, word, decode, hw, he, hcr⟩ := hn
  exact ⟨M, arrivalCode word decode, arrivalCode_meets p word decode
    (fun i => hstrict n (word i) (hw i).1) (fun i => (hw i).2) he, hcr⟩

theorem capacityAt_none_eq_variational_of_memoryless (p : PMF ℕ) (hp0 : p 0 = 0)
    (hp : mean p ≠ ⊤) (hmem : DeterministicService p ∨ ShiftedGeometricService p)
    {m rate : ℝ} (hm : 0 < m) (hrate : 0 < rate)
    (hbudget : m + (mean p).toReal = 1 / rate) :
    capacityAt p .none rate = ENNReal.ofReal (rate * (optimalOutputEntropy p m - entropy p)) := by
  apply le_antisymm ((capacityAt_le_full _ _ _).trans (capacityAt_full_le_variational p hp hm hrate hbudget))
  let U := optimalOutputEntropy p m - entropy p
  have hU : 0 < U := optimalOutputEntropy_gain_pos p hp hm
  have hAch : AchievableAt p .none rate (rate * U) := by
    apply achievableAt_of_all_fixed_errors
    intro γ hγ j
    let r := (max 0 (U - γ / rate) + U) / 2
    have hrU : r < U := by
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
    let t := (U - r) / (2 * U)
    have ht : 0 < t := div_pos (sub_pos.mpr hrU) (by positivity)
    have ht1 : t < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    let m' := (1 - t) * m
    have hm' : 0 < m' := mul_pos (sub_pos.mpr ht1) hm
    have hslack : m' < m := by dsimp [m']; nlinarith [mul_pos ht hm]
    have hI : r < optimalOutputEntropy p m' - entropy p := by
      have hc := show ∀ ⦃x⦄, x ∈ Ici (0 : ℝ) → ∀ ⦃y⦄, y ∈ Ici (0 : ℝ) →
          ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
            a • optimalOutputEntropy p x + b • optimalOutputEntropy p y ≤
              optimalOutputEntropy p (a • x + b • y)
        from (optimalOutputEntropy_concave p hp).2
      have hc := hc (x := m) (y := 0) (show m ∈ Ici 0 from hm.le) (self_mem_Ici)
        (a := 1 - t) (b := t) (sub_nonneg.mpr ht1.le) ht.le (sub_add_cancel 1 t)
      simp only [smul_eq_mul, mul_zero, add_zero, optimalOutputEntropy_zero p hp] at hc
      have hv : (1 - t) * U = (U + r) / 2 := by
        dsimp [t]
        field_simp [hU.ne']
        ring
      change _ ≤ optimalOutputEntropy p m' at hc
      dsimp [U] at hv hrU
      linarith
    obtain ⟨W, hW, hopt, hblocks⟩ :=
      (slotted_strict_optimalProductBlocks_iff p hp0 hp hm').mpr hmem
    choose A hstrict hout using hblocks
    let q := additiveOutput W p
    have hq : mean q ≠ ⊤ := by
      rw [show q = additiveOutput W p from rfl, mean_additiveOutput]
      exact ENNReal.add_ne_top.mpr ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top hW, hp⟩
    have htime : (mean q).toReal < 1 / rate := by
      rw [show q = additiveOutput W p from rfl, mean_additiveOutput,
        ENNReal.toReal_add (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hW) hp, ← hbudget]
      have hw' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hW
      rw [ENNReal.toReal_ofReal hm'.le] at hw'
      linarith
    have hcodes := eventual_exact_gap_codes p q hp hq A hstrict hout htime hr0
      (show r < entropy q - entropy p by rw [show entropy q = _ from hopt]; exact hI)
      (ENNReal.ofReal_pos.mpr (by positivity : 0 < 1 / ((j : ℝ) + 1)))
    filter_upwards [hcodes, eventually_gt_atTop 0] with n hn hn0
    obtain ⟨M, code, hmeets, hlog⟩ := hn
    refine ⟨M, code, by simpa [div_eq_mul_inv] using hmeets, ?_⟩
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn0
    have h₁ : rate * U - γ < rate * r := by
      have h := mul_lt_mul_of_pos_left hrγ hrate
      field_simp [hrate.ne'] at h
      nlinarith
    exact h₁.trans ((lt_div_iff₀ hn').mpr (by nlinarith [mul_lt_mul_of_pos_left hlog hrate]))
  exact le_iSup (fun R : {R : ℝ // AchievableAt p .none rate R} =>
    ENNReal.ofReal (R : ℝ)) ⟨rate * U, hAch⟩

end FifoFeedback
