module

public import FifoFeedback.MapProbability

public import FifoFeedback.GeometricLaw
public import FifoFeedback.InitialZeros

@[expose] public section


/-! # A geometric service step on arrival counts -/

namespace FifoFeedback

open MeasureTheory Set
open scoped ENNReal BigOperators

/-- Each coordinate is the number of arrivals at that slot, starting at zero. -/
abbrev SlotCounts := Schedule

def pushCount (k : ℕ) (g : SlotCounts) : SlotCounts :=
  fun i => if i = 0 then k else g (i - 1)

theorem pushCount_zero (k : ℕ) (g : SlotCounts) : pushCount k g 0 = k := rfl

theorem pushCount_succ (k : ℕ) (g : SlotCounts) (i : ℕ) :
    pushCount k g (i + 1) = g i := by simp [pushCount]

theorem pushCount_measurable : Measurable (fun x : ℕ × SlotCounts => pushCount x.1 x.2) := by
  apply measurable_pi_lambda
  intro i
  cases i with
  | zero => exact measurable_fst
  | succ i =>
    simpa only [pushCount_succ, Function.comp_def] using
      (measurable_pi_apply i).comp (measurable_snd : Measurable (Prod.snd : ℕ × SlotCounts → SlotCounts))

/-- Queue sizes at the start of the next slot when a slot has no departure. -/
def carryCount (g : SlotCounts) : SlotCounts :=
  pushCount (g 0 + g 1) (dropSchedule 2 g)

theorem carryCount_measurable : Measurable carryCount :=
  pushCount_measurable.comp (((measurable_pi_apply 0).add (measurable_pi_apply 1)).prodMk
    (dropSchedule_measurable 2))

/-- Arrival counts left after a departure at the current slot. -/
def removeCount (g : SlotCounts) : SlotCounts :=
  pushCount (g 0 - 1) (tailSchedule g)

theorem removeCount_measurable : Measurable removeCount :=
  pushCount_measurable.comp (((measurable_pi_apply 0).sub_const 1).prodMk tailSchedule_measurable)

private theorem iidBlock_pushCount (p : PMF ℕ) (n : ℕ) :
    (productLaw p (iidBlock p n)).map (fun x => (Fin.cons x.1 x.2 : Block (n + 1))) =
      iidBlock p (n + 1) := by
  simp only [iidBlock_cons, productLaw, PMF.map_bind, PMF.map_comp, Function.comp_def]

theorem iidSchedule_pushCount (p : PMF ℕ) :
    (p.toMeasure.prod (iidSchedule p)).map (fun x => pushCount x.1 x.2) = iidSchedule p := by
  let f : ℕ × SlotCounts → SlotCounts := fun x => pushCount x.1 x.2
  let _ : IsProbabilityMeasure ((p.toMeasure.prod (iidSchedule p)).map f) :=
    FifoFeedback.probability_map pushCount_measurable.aemeasurable
  apply measure_schedule_ext
  intro n
  cases n with
  | zero =>
    apply Measure.ext_of_singleton
    intro a
    have he : ({a} : Set (Block 0)) = univ := by
      ext b
      simp [Subsingleton.elim a b]
    let _ : IsProbabilityMeasure (((p.toMeasure.prod (iidSchedule p)).map f).map (takePrefix 0)) :=
      FifoFeedback.probability_map (takePrefix_measurable 0).aemeasurable
    let _ : IsProbabilityMeasure ((iidSchedule p).map (takePrefix 0)) :=
      FifoFeedback.probability_map (takePrefix_measurable 0).aemeasurable
    change (((p.toMeasure.prod (iidSchedule p)).map f).map (takePrefix 0)) {a} =
      ((iidSchedule p).map (takePrefix 0)) {a}
    rw [he, measure_univ, measure_univ]
  | succ n =>
    let h (x : ℕ × Block n) := (Fin.cons x.1 x.2 : Block (n + 1))
    have hh : Measurable h := measurable_of_countable _
    have hg : Measurable (Prod.map (id : ℕ → ℕ) (takePrefix n)) :=
      measurable_id.prodMap (takePrefix_measurable n)
    have he : takePrefix (n + 1) ∘ f = h ∘ Prod.map id (takePrefix n) := by
      funext x i
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · simp [f, h, takePrefix, pushCount_succ]
    rw [Measure.map_map (takePrefix_measurable _) pushCount_measurable, he, ← Measure.map_map hh hg,
      ← Measure.map_prod_map _ _ measurable_id (takePrefix_measurable n), Measure.map_id,
      iidSchedule_prefix, iidSchedule_prefix, ← productLaw_toMeasure, ← pmf_toMeasure_map _ hh]
    exact congrArg PMF.toMeasure (iidBlock_pushCount p n)

noncomputable def countLaw (P B : PMF ℕ) : Measure SlotCounts :=
    (P.toMeasure.prod (iidSchedule B)).map (fun x => pushCount x.1 x.2)

instance (P B : PMF ℕ) : IsProbabilityMeasure (countLaw P B) :=
  FifoFeedback.probability_map pushCount_measurable.aemeasurable

theorem lintegral_countLaw (P B : PMF ℕ) {f : SlotCounts → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ g, f g ∂countLaw P B = ∑' j, P j * ∫⁻ g, f (pushCount j g) ∂iidSchedule B := by
  rw [countLaw, lintegral_map hf pushCount_measurable]
  have h : Measurable (fun z : ℕ × SlotCounts => f (pushCount z.1 z.2)) :=
    hf.comp pushCount_measurable
  rw [lintegral_prod _ h.aemeasurable, lintegral_countable']
  apply tsum_congr
  intro j
  rw [P.toMeasure_apply_singleton _ (measurableSet_singleton _), mul_comm]

private theorem tail_pushCount (k : ℕ) (g : SlotCounts) : tailSchedule (pushCount k g) = g :=
  funext (pushCount_succ k g)

private theorem carry_pushCount (k j : ℕ) (g : SlotCounts) :
    carryCount (pushCount k (pushCount j g)) = pushCount (k + j) g := by
  unfold carryCount
  rw [pushCount_zero, pushCount_succ, pushCount_zero]
  congr 1
  funext i
  change pushCount k (pushCount j g) (2 + i) = g i
  rw [show 2 + i = (i + 1) + 1 by omega, pushCount_succ, pushCount_succ]

private theorem remove_pushCount (k : ℕ) (g : SlotCounts) :
    removeCount (pushCount k g) = pushCount (k - 1) g := by
  rw [removeCount, pushCount_zero, tail_pushCount]

noncomputable def failMass (s : ℝ) (g : SlotCounts) : ℝ≥0∞ :=
    if g 0 = 0 then 1 else ENNReal.ofReal (1 - s)

noncomputable def successMass (s : ℝ) (g : SlotCounts) : ℝ≥0∞ :=
    if g 0 = 0 then 0 else ENNReal.ofReal s

theorem failMass_measurable (s : ℝ) : Measurable (failMass s) :=
    measurable_const.ite ((measurable_pi_apply 0) (measurableSet_singleton 0)) measurable_const

theorem successMass_measurable (s : ℝ) : Measurable (successMass s) :=
    measurable_const.ite ((measurable_pi_apply 0) (measurableSet_singleton 0)) measurable_const

theorem lintegral_geometric_success {p s : ℝ} (hp : 0 ≤ p) (hp1 : p < 1)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) {f : SlotCounts → ℝ≥0∞} (hf : Measurable f) :
    let P := geometricLaw p hp hp1
    let B := geometricLaw (p * s) (mul_nonneg hp hs) ((mul_le_of_le_one_right hp hs1).trans_lt hp1)
    (∫⁻ g, successMass s g * f (removeCount g) ∂countLaw P B) =
      ENNReal.ofReal (p * s) * ∫⁻ g, f g ∂countLaw P B := by
  dsimp only
  have hm : Measurable (fun g : SlotCounts => successMass s g * f (removeCount g)) :=
    (successMass_measurable _).mul (hf.comp removeCount_measurable)
  rw [lintegral_countLaw _ _ hm, lintegral_countLaw _ _ hf, tsum_eq_zero_add' ENNReal.summable]
  have h0 (g : SlotCounts) : successMass s (pushCount 0 g) = 0 := rfl
  have h1 (k : ℕ) (g : SlotCounts) : successMass s (pushCount (k + 1) g) = ENNReal.ofReal s := by
    unfold successMass
    rw [pushCount_zero, if_neg (Nat.succ_ne_zero k)]
  simp only [h0, zero_mul, lintegral_zero, mul_zero, zero_add, h1, remove_pushCount, Nat.succ_sub_one]
  rw [← ENNReal.tsum_mul_left, ENNReal.ofReal_mul hp]
  apply tsum_congr
  intro k
  have hk : Measurable (fun g : SlotCounts => f (pushCount k g)) :=
    (hf.comp pushCount_measurable).comp (measurable_const.prodMk measurable_id)
  rw [lintegral_const_mul _ hk, geometricLaw_succ hp hp1]
  ac_rfl

theorem lintegral_geometric_failure {p s : ℝ} (hp : 0 ≤ p) (hp1 : p < 1)
    (hs : 0 ≤ s) (hs1 : s ≤ 1) {f : SlotCounts → ℝ≥0∞} (hf : Measurable f) :
    let P := geometricLaw p hp hp1
    let B := geometricLaw (p * s) (mul_nonneg hp hs) ((mul_le_of_le_one_right hp hs1).trans_lt hp1)
    (∫⁻ g, failMass s g * f (carryCount g) ∂countLaw P B) =
      ENNReal.ofReal (1 - p * s) * ∫⁻ g, f g ∂countLaw P B := by
  dsimp only
  let P := geometricLaw p hp hp1
  let B := geometricLaw (p * s) (mul_nonneg hp hs) ((mul_le_of_le_one_right hp hs1).trans_lt hp1)
  let a (j : ℕ) := if j = 0 then 1 else ENNReal.ofReal (1 - s)
  let J (j : ℕ) := ∫⁻ g, f (pushCount j g) ∂iidSchedule B
  have h (k : ℕ) : (∫⁻ g, failMass s (pushCount k g) * f (carryCount (pushCount k g))
      ∂iidSchedule B) = a k * ∑' j, B j * J (k + j) := by
    have hm : Measurable (fun g : SlotCounts => f (carryCount (pushCount k g))) :=
      hf.comp (carryCount_measurable.comp (pushCount_measurable.comp (measurable_const.prodMk measurable_id)))
    have ha (g : SlotCounts) : failMass s (pushCount k g) = a k := rfl
    simp_rw [ha]
    rw [lintegral_const_mul _ hm]
    congr 1
    calc
      _ = ∫⁻ g, f (carryCount (pushCount k g)) ∂countLaw B B := by
        rw [show countLaw B B = iidSchedule B from iidSchedule_pushCount B]
      _ = _ := by rw [lintegral_countLaw _ _ hm]; simp only [carry_pushCount]; rfl
  have hm : Measurable (fun g : SlotCounts => failMass s g * f (carryCount g)) :=
    (failMass_measurable _).mul (hf.comp carryCount_measurable)
  rw [lintegral_countLaw _ _ hm, lintegral_countLaw _ _ hf]
  change (∑' k, P k * ∫⁻ g, failMass s (pushCount k g) * f (carryCount (pushCount k g))
      ∂iidSchedule B) = ENNReal.ofReal (1 - p * s) * ∑' k, P k * J k
  simp_rw [h, ← mul_assoc, ← ENNReal.tsum_mul_left]
  let K (k : ℕ) := ∑ j ∈ Finset.range (k + 1), a j * P j * B (k - j)
  have hK (k : ℕ) : K k = ENNReal.ofReal (1 - p * s) * P k :=
    geometric_failed_slot_mass hp hp1 hs hs1 k
  calc
    _ = ∑' z : ℕ × ℕ, a z.1 * P z.1 * B z.2 * J (z.1 + z.2) := by
      rw [ENNReal.tsum_prod']
      apply tsum_congr
      intro j
      apply tsum_congr
      intro k
      ac_rfl
    _ = ∑' k : ℕ, K k * J k := by
      let e : (ℕ × ℕ) ≃ (Σ k : ℕ, Fin (k + 1)) :=
        ⟨fun x => ⟨x.1 + x.2, ⟨x.1, by omega⟩⟩,
          fun x => (x.2.val, x.1 - x.2.val),
          fun x => by simp, fun x => by
            rcases x with ⟨k, j⟩
            have hj := j.isLt
            have hsum : j.val + (k - j.val) = k := by omega
            apply Sigma.ext hsum
            exact (Fin.heq_ext_iff (congrArg (· + 1) hsum)).mpr rfl⟩
      rw [← e.symm.tsum_eq, ENNReal.tsum_sigma']
      apply tsum_congr
      intro k
      rw [tsum_fintype]
      change (∑ j : Fin (k + 1), a j.val * P j.val * B (k - j.val) * J (j.val + (k - j.val))) = _
      unfold K
      rw [Finset.sum_mul]
      exact (Fin.sum_univ_eq_sum_range
        (fun j : ℕ => a j * P j * B (k - j) * J (j + (k - j))) (k + 1)).trans (by
        apply Finset.sum_congr rfl
        intro j hj
        have hj' := Finset.mem_range.mp hj
        rw [show j + (k - j) = k by omega])
    _ = _ := by simp_rw [hK, mul_assoc]

end FifoFeedback
