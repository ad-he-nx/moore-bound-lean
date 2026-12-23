module

public import FifoFeedback.ArrivalCounts

@[expose] public section

set_option backward.privateInPublic true


/-! # The weighted count balance for a stationary residual schedule -/

namespace FifoFeedback

open MeasureTheory Set
open scoped ENNReal BigOperators

private theorem zeroCount_eq_zero {a : Schedule} (hm : Monotone a) (hl : LocallyFinite a) :
    arrivalsThrough 0 a = 0 ↔ a 0 ≠ 0 := by
  rw [← Nat.le_zero, ← arrivalsThrough_spec hm hl]
  exact Nat.pos_iff_ne_zero

private theorem zeros_iff {a : Schedule} (hm : Monotone a) (hl : LocallyFinite a) (n : ℕ) :
    a ∈ leadingZeros n ↔ n ≤ arrivalsThrough 0 a := by
  change (∀ i < n, a i = 0) ↔ n ≤ arrivalsThrough 0 a
  constructor
  · intro h
    by_contra! hn
    have ht := (arrivalsThrough_spec hm hl 0 _).mpr le_rfl
    rw [h _ hn] at ht
    exact (lt_irrefl _ ht)
  · intro h i hi
    by_contra h0
    have ht := (arrivalsThrough_spec hm hl 0 i).mp (Nat.pos_of_ne_zero h0)
    omega

private theorem slice_mass {F W : PMF ℕ} (E : ExactSchedule F (additiveOutput W F))
    (hf0 : F 0 ≠ 0) (hlocal : ∀ᵐ a ∂E.law, LocallyFinite a) (n : ℕ)
    (B : Set CountSchedule) (hB : MeasurableSet B) :
    E.law ({a | arrivalsThrough 0 a = n} ∩ scheduleCounts ⁻¹' B) =
      W 0 ^ n * E.law ({a | arrivalsThrough 0 a = 0} ∩ scheduleCounts ⁻¹' B) := by
  let C := {a | arrivalsThrough 0 a = 0} ∩ scheduleCounts ⁻¹' B
  have hC : MeasurableSet C := ((arrivalsThrough_measurable 0) (measurableSet_singleton 0)).inter
    (scheduleCounts_measurable hB)
  have h := congrArg (fun μ : Measure Schedule => μ C)
    (leadingZeros_drop (E.regenerate_at_zero hf0) n)
  rw [Measure.map_apply (dropSchedule_measurable _) hC,
    Measure.restrict_apply ((dropSchedule_measurable _) hC), Measure.smul_apply, smul_eq_mul] at h
  rw [← h]
  apply measure_congr
  filter_upwards [E.ordered, hlocal] with a ha hl
  have hzero := zeros_iff ha hl n
  change (a ∈ ({a | arrivalsThrough 0 a = n} ∩ scheduleCounts ⁻¹' B : Set Schedule)) =
    (a ∈ dropSchedule n ⁻¹' C ∩ leadingZeros n)
  apply propext
  constructor
  · rintro ⟨he, hBa⟩
    have hn : n ≤ arrivalsThrough 0 a := he.ge
    refine ⟨⟨?_, ?_⟩, hzero.mpr hn⟩
    · change arrivalsThrough 0 (dropSchedule n a) = 0
      rw [arrivalsThrough_drop ha hl, he, Nat.sub_self]
    · change scheduleCounts (dropSchedule n a) ∈ B
      rwa [scheduleCounts_drop ha hl hn]
  · rintro ⟨⟨he, hBa⟩, hn⟩
    have hn' := hzero.mp hn
    change arrivalsThrough 0 (dropSchedule n a) = 0 at he
    rw [arrivalsThrough_drop ha hl, Nat.sub_eq_zero_iff_le] at he
    change scheduleCounts (dropSchedule n a) ∈ B at hBa
    rw [scheduleCounts_drop ha hl hn'] at hBa
    exact ⟨le_antisymm he hn', hBa⟩

private noncomputable def positiveCountsLaw {F Q : PMF ℕ} (E : ExactSchedule F Q) :
    Measure CountSchedule :=
  (E.law.restrict {a | arrivalsThrough 0 a = 0}).map scheduleCounts

private theorem positiveCountsLaw_apply {F Q : PMF ℕ} (E : ExactSchedule F Q)
    {B : Set CountSchedule} (hB : MeasurableSet B) :
    positiveCountsLaw E B = E.law ({a | arrivalsThrough 0 a = 0} ∩ scheduleCounts ⁻¹' B) := by
  rw [positiveCountsLaw, Measure.map_apply scheduleCounts_measurable hB,
    Measure.restrict_apply (scheduleCounts_measurable hB), inter_comm]

private theorem slice_counts {F W : PMF ℕ} (E : ExactSchedule F (additiveOutput W F))
    (hf0 : F 0 ≠ 0) (hlocal : ∀ᵐ a ∂E.law, LocallyFinite a) (n : ℕ) :
    (E.law.restrict {a | arrivalsThrough 0 a = n}).map scheduleCounts =
      W 0 ^ n • positiveCountsLaw E := by
  ext B hB
  rw [Measure.map_apply scheduleCounts_measurable hB, Measure.restrict_apply (scheduleCounts_measurable hB),
    inter_comm, Measure.smul_apply, smul_eq_mul, positiveCountsLaw_apply _ hB]
  exact slice_mass E hf0 hlocal n B hB

private theorem schedule_balance_uncancelled {F W : PMF ℕ} (E : ExactSchedule F (additiveOutput W F))
    (hf0 : F 0 ≠ 0) (hlocal : ∀ᵐ a ∂E.law, LocallyFinite a) (t k : ℕ)
    (B : Set CountSchedule) (hB : MeasurableSet B) :
    additiveOutput W F t * (W 0 ^ k * positiveCountsLaw E B) =
      F t * (∑ j ∈ Finset.range (k + 1), W 0 ^ (k + 1 - j) *
        countShiftTerm (positiveCountsLaw E) t j B) +
      serviceRemainder (positiveCountsLaw E) F t (k + 1) B := by
  classical
  let _ : IsProbabilityMeasure E.law := E.prob
  let V := {a : Schedule | arrivalsThrough 0 a = k} ∩ scheduleCounts ⁻¹' B
  have hV : MeasurableSet V := ((arrivalsThrough_measurable 0) (measurableSet_singleton k)).inter
    (scheduleCounts_measurable hB)
  have hP : MeasurableSet (({t} : Set ℕ) ×ˢ V) := (measurableSet_singleton t).prod hV
  let K := firstGapAndResidual ⁻¹' (({t} : Set ℕ) ×ˢ V)
  have hK : MeasurableSet K := measurable_firstGapAndResidual hP
  have h := congrArg (fun μ : Measure (ℕ × Schedule) => μ (({t} : Set ℕ) ×ˢ V)) E.invariant
  rw [Measure.map_apply measurable_firstGapAndResidual hP, Measure.prod_prod,
    (additiveOutput W F).toMeasure_apply_singleton _ (measurableSet_singleton _)] at h
  change (E.law.prod F.toMeasure) K = _ at h
  rw [show E.law V = W 0 ^ k * positiveCountsLaw E B by
    rw [positiveCountsLaw_apply _ hB]
    exact slice_mass E hf0 hlocal k B hB] at h
  rw [← h, Measure.prod_apply hK]
  let N := arrivalsThrough 0
  let g := scheduleCounts
  let A (j : ℕ) := countThrough t ⁻¹' {j} ∩ countShift t ⁻¹' B
  have hA (j : ℕ) : MeasurableSet (A j) := ((countThrough_measurable t) (measurableSet_singleton j)).inter
    ((countShift_measurable t) hB)
  have hN (n : ℕ) : MeasurableSet {a : Schedule | N a = n} :=
    (arrivalsThrough_measurable 0) (measurableSet_singleton n)
  let u (j : ℕ) := ({a : Schedule | N a = k + 1 - j} ∩ g ⁻¹' A j).indicator
    (fun _ => F t)
  let v := ({a : Schedule | N a = 0} ∩ g ⁻¹' A (k + 1)).indicator
    (fun a => pointWeight F t (g a))
  have hm (j : ℕ) : Measurable (u j) :=
    measurable_const.indicator ((hN _).inter (scheduleCounts_measurable (hA j)))
  have hv : Measurable v := ((measurable_pointWeight F t).comp scheduleCounts_measurable).indicator
    ((hN 0).inter (scheduleCounts_measurable (hA _)))
  have hsections : ∀ᵐ a ∂E.law, F.toMeasure (Prod.mk a ⁻¹' K) =
      (∑ j ∈ Finset.range (k + 1), u j a) + v a := by
    filter_upwards [E.ordered, hlocal] with a ha hl
    let j := countThrough t (g a)
    have hja : j = arrivalsThrough t a - N a := countThrough_scheduleCounts ha hl t
    have hna : N a ≤ arrivalsThrough t a := arrivalsThrough_mono ha hl (Nat.zero_le t)
    have h0 : a 0 = 0 ↔ N a ≠ 0 := by
      rw [ne_eq, zeroCount_eq_zero ha hl, not_not]
    have hpre : Prod.mk a ⁻¹' K =
        if a 0 ≤ t ∧ N a + j = k + 1 ∧ countShift t (g a) ∈ B
          then {t - a 0} else ∅ := by
      ext s
      change (a 0 + s = t ∧ arrivalsThrough 0 (advanceSchedule a (a 0 + s)) = k ∧
        scheduleCounts (advanceSchedule a (a 0 + s)) ∈ B) ↔ _
      by_cases hs : a 0 + s = t
      · have hat : a 0 ≤ t := by omega
        rw [hs, advanceSchedule_arrivalsThrough ha hl, advanceSchedule_counts ha hl t hat, Nat.zero_add]
        have hnt : 0 < arrivalsThrough t a := by
          by_contra! hh
          exact (not_lt_of_ge hat) ((arrivalsThrough_spec ha hl t 0).mpr hh)
        have hsub : t - a 0 = s := by omega
        have heq : arrivalsThrough t a - 1 = k ↔ N a + j = k + 1 := by omega
        rw [heq]
        change (t = t ∧ N a + j = k + 1 ∧ countShift t (g a) ∈ B) ↔ _
        simp only [true_and, eq_self, hat, hsub]
        split <;> simp_all
      · split
        · rename_i hh
          have ht : s ≠ t - a 0 := by have := hh.1; omega
          simp [hs, ht]
        · simp [hs]
    have hu_eval (i : ℕ) :
        u i a = if N a = k + 1 - i ∧ j = i ∧ countShift t (g a) ∈ B then F t else 0 := by
      simp [u, A, j, Set.indicator]
    have hv_eval :
        v a = if N a = 0 ∧ j = k + 1 ∧ countShift t (g a) ∈ B
          then pointWeight F t (g a) else 0 := by
      simp [v, A, j, Set.indicator]
    rw [hpre]
    by_cases hB' : countShift t (g a) ∈ B
    · by_cases hNj : N a + j = k + 1
      · have hnt : 0 < arrivalsThrough t a := by omega
        have hat : a 0 ≤ t := le_of_not_gt (fun ht => by
          have := (arrivalsThrough_spec ha hl t 0).mp ht
          omega)
        rw [if_pos ⟨hat, hNj, hB'⟩, F.toMeasure_apply_singleton _ (measurableSet_singleton _)]
        by_cases hn0 : N a = 0
        · have hj : j = k + 1 := by omega
          have hu : ∑ i ∈ Finset.range (k + 1), u i a = 0 := by
            apply Finset.sum_eq_zero
            intro i hi
            have hii : j ≠ i := by have := Finset.mem_range.mp hi; omega
            simp [hu_eval, hii]
          rw [hu, zero_add, hv_eval, if_pos ⟨hn0, hj, hB'⟩, pointWeight]
          change F (t - a 0) = F (t - firstWithin t (scheduleCounts a))
          rw [firstWithin_scheduleCounts ha hl 0 t hn0.symm hat]
        · have hj : j < k + 1 := by omega
          have ha0 := h0.mpr hn0
          rw [hv_eval, if_neg (fun h => hn0 h.1), add_zero, Finset.sum_eq_single j]
          · rw [hu_eval, if_pos ⟨by omega, rfl, hB'⟩]
            simp [ha0]
          · intro i _ hi
            rw [hu_eval, if_neg (fun h => hi h.2.1.symm)]
          · exact fun hj' => (hj' (Finset.mem_range.mpr hj)).elim
      · rw [if_neg (fun h => hNj h.2.1), measure_empty]
        have hu : ∑ i ∈ Finset.range (k + 1), u i a = 0 := by
          apply Finset.sum_eq_zero
          intro i hi
          rw [hu_eval, if_neg]
          rintro ⟨hni, hij, -⟩
          have hii := Finset.mem_range.mp hi
          omega
        rw [hu, hv_eval, if_neg (fun h => hNj (by have := h.1; have := h.2.1; omega)), add_zero]
    · rw [if_neg (fun h => hB' h.2.2), measure_empty]
      simp [hu_eval, hv_eval, hB']
  rw [lintegral_congr_ae hsections, lintegral_add_left (Finset.measurable_sum _ (fun j _ => hm j)),
    lintegral_finsetSum _ (fun j _ => hm j)]
  have hu (j : ℕ) : ∫⁻ a, u j a ∂E.law = F t * (W 0 ^ (k + 1 - j) *
      countShiftTerm (positiveCountsLaw E) t j B) := by
    rw [show u j = _ from rfl, lintegral_indicator_const ((hN _).inter (scheduleCounts_measurable (hA j)))]
    rw [slice_mass E hf0 hlocal _ _ (hA j), ← positiveCountsLaw_apply E (hA j)]
    rfl
  have hve : ∫⁻ a, v a ∂E.law = serviceRemainder (positiveCountsLaw E) F t (k + 1) B := by
    change (∫⁻ a, ({a : Schedule | N a = 0} ∩ g ⁻¹' A (k + 1)).indicator
      (fun a => pointWeight F t (g a)) a ∂E.law) = _
    rw [inter_comm, lintegral_indicator
      ((scheduleCounts_measurable (hA _)).inter (hN 0)), ← Measure.restrict_restrict
      (scheduleCounts_measurable (hA _)), serviceRemainder, positiveCountsLaw,
      Measure.restrict_map scheduleCounts_measurable (hA _), lintegral_map
      (measurable_pointWeight F t) scheduleCounts_measurable]
  simp_rw [hu, hve, Finset.mul_sum]

end FifoFeedback

namespace FifoFeedback

open MeasureTheory Set
open scoped ENNReal BigOperators

theorem exact_schedule_countBalance {F W : PMF ℕ} (E : ExactSchedule F (additiveOutput W F))
    (hf0 : F 0 ≠ 0) (hlocal : ∀ᵐ a ∂E.law, LocallyFinite a)
    (hp0 : W 0 ≠ 0) (_hp1 : W 0 < 1) :
    ∃ (μ : Measure CountSchedule) (_ : IsProbabilityMeasure μ)
      (hb : CountBalance (W 0) μ F (additiveOutput W F)),
      ∀ t k A, MeasurableSet A → hb.remainder t k A = serviceRemainder μ F t k A := by
  let _ : IsProbabilityMeasure E.law := E.prob
  let ρ := positiveCountsLaw E
  have hρT : ρ univ ≠ ⊤ := by
    rw [positiveCountsLaw_apply E MeasurableSet.univ]
    exact measure_ne_top _ _
  have hρ0 : ρ univ ≠ 0 := by
    intro hz
    have hm (n : ℕ) : E.law {a | arrivalsThrough 0 a = n} = 0 := by
      simpa using (slice_mass E hf0 hlocal n univ MeasurableSet.univ).trans
        (by rw [← positiveCountsLaw_apply E MeasurableSet.univ, show positiveCountsLaw E univ = 0 from hz, mul_zero])
    have hu : (⋃ n : ℕ, {a : Schedule | arrivalsThrough 0 a = n}) = univ := by
      ext a
      simp
    have h := measure_iUnion_le (μ := E.law) (fun n : ℕ => {a : Schedule | arrivalsThrough 0 a = n})
    simp only [hu, measure_univ, hm, tsum_zero] at h
    exact (not_le_of_gt zero_lt_one) h
  let b := (ρ univ)⁻¹
  let μ := b • ρ
  have hμ : IsProbabilityMeasure μ := ⟨by
    change (b • ρ) univ = 1
    rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hρ0 hρT]⟩
  let _ := hμ
  have hscale (t j : ℕ) (A : Set CountSchedule) :
      countShiftTerm μ t j A = b * countShiftTerm ρ t j A := by
    rw [countShiftTerm, countShiftTerm, Measure.smul_apply, smul_eq_mul]
  have hrem (t j : ℕ) (A : Set CountSchedule) :
      serviceRemainder μ F t j A = b * serviceRemainder ρ F t j A := by
    rw [serviceRemainder, serviceRemainder, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]
  refine ⟨μ, hμ, ⟨serviceRemainder μ F, ?_, ?_⟩, fun _ _ _ _ => rfl⟩
  · intro t j A hA
    unfold serviceRemainder countShiftTerm
    calc
      _ ≤ ∫⁻ _ in (countThrough t) ⁻¹' {j} ∩ (countShift t) ⁻¹' A, 1 ∂μ :=
        lintegral_mono (fun g => F.coe_le_one _)
      _ = _ := by rw [lintegral_const, one_mul, Measure.restrict_apply_univ]
  · intro t k A hA
    let p := W 0
    have hpT : p ≠ ⊤ := W.apply_ne_top 0
    have h := congrArg (fun x : ℝ≥0∞ => (p ^ k)⁻¹ * (b * x))
      (schedule_balance_uncancelled E hf0 hlocal t k A hA)
    change (p ^ k)⁻¹ * (b * (additiveOutput W F t * (p ^ k * ρ A))) =
      (p ^ k)⁻¹ * (b * (F t * (∑ j ∈ Finset.range (k + 1),
        p ^ (k + 1 - j) * countShiftTerm ρ t j A) +
        serviceRemainder ρ F t (k + 1) A)) at h
    have hleft : (p ^ k)⁻¹ * (b * (additiveOutput W F t * (p ^ k * ρ A))) =
        additiveOutput W F t * μ A := by
      change _ = additiveOutput W F t * (b * ρ A)
      calc
        _ = ((p ^ k)⁻¹ * p ^ k) * (additiveOutput W F t * (b * ρ A)) := by ac_rfl
        _ = _ := by rw [ENNReal.inv_mul_cancel (pow_ne_zero _ hp0) (ENNReal.pow_ne_top hpT), one_mul]
    have hpow (j : ℕ) (hj : j < k + 1) :
        (p ^ k)⁻¹ * p ^ (k + 1 - j) = p * p⁻¹ ^ j := by
      have hjk : j ≤ k := by omega
      rw [show k = j + (k - j) from (Nat.add_sub_of_le hjk).symm,
        pow_add, ENNReal.mul_inv (Or.inl (pow_ne_zero _ hp0)) (Or.inl (ENNReal.pow_ne_top hpT)),
        show j + (k - j) + 1 - j = (k - j) + 1 by omega, pow_succ]
      calc
        _ = (p ^ j)⁻¹ * ((p ^ (k - j))⁻¹ * p ^ (k - j)) * p := by ac_rfl
        _ = _ := by
          rw [ENNReal.inv_mul_cancel (pow_ne_zero _ hp0) (ENNReal.pow_ne_top hpT),
            mul_one, ENNReal.inv_pow, mul_comm]
    rw [hleft, mul_add, mul_add] at h
    rw [h, hrem, ← ENNReal.inv_pow]
    congr 1
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hscale]
    have h₁ := hpow j (Finset.mem_range.mp hj)
    calc
      _ = ((p ^ k)⁻¹ * p ^ (k + 1 - j)) * (F t * (b * countShiftTerm ρ t j A)) := by ac_rfl
      _ = _ := by rw [h₁]; dsimp [p]; ac_rfl

end FifoFeedback
