module

public import FifoFeedback.MapProbability

public import FifoFeedback.GeometricDeparture
public import FifoFeedback.NormalizeEntropy

@[expose] public section


/-! # Exact ordered blocks for normalized geometric service -/

namespace FifoFeedback

open MeasureTheory Set
open scoped ENNReal

local instance prefixProbability (P : Measure Schedule) [IsProbabilityMeasure P] (n : ℕ) :
    IsProbabilityMeasure (P.map (takePrefix n)) :=
  FifoFeedback.probability_map (takePrefix_measurable n).aemeasurable

private theorem ordered_prefix_measure {P : Measure Schedule} [IsProbabilityMeasure P]
    (h : ∀ᵐ a ∂P, Monotone a) (n : ℕ) :
    Ordered ((P.map (takePrefix n)).toPMF) := by
  let μ := P.map (takePrefix n)
  let _ : IsProbabilityMeasure μ := prefixProbability P n
  let A : Set (Block n) := {a | Monotone a}
  have hA : MeasurableSet A := A.to_countable.measurableSet
  have hM : μ A = 1 := by
    rw [Measure.map_apply (takePrefix_measurable _) hA]
    apply (mem_ae_iff_prob_eq_one ((takePrefix_measurable _) hA)).mp
    filter_upwards [h] with a ha
    exact fun _ _ hij => ha hij
  have hh : μ.toPMF.toMeasure A = 1 := by rw [Measure.toPMF_toMeasure, hM]
  exact ((μ.toPMF).toMeasure_apply_eq_one_iff hA).mp hh

set_option maxHeartbeats 800000 in
private theorem residualLaw_of_invariant {F Q : PMF ℕ}
    (P : Measure Schedule) [IsProbabilityMeasure P]
    (hinv : (P.prod F.toMeasure).map firstGapAndResidual = Q.toMeasure.prod P)
    (n : ℕ) :
    residualLaw F ((P.map (takePrefix (n + 1))).toPMF) =
      productLaw Q ((P.map (takePrefix n)).toPMF) := by
  let α (j : ℕ) := (P.map (takePrefix j)).toPMF
  let f (x : Block (n + 1) × ℕ) := (x.1 0 + x.2, clipAfterFirst x.1 (x.1 0 + x.2))
  let g : ℕ × Schedule → ℕ × Block n := Prod.map id (takePrefix n)
  let h : Schedule × ℕ → Block (n + 1) × ℕ := Prod.map (takePrefix (n + 1)) id
  have hf : Measurable f := measurable_of_countable _
  have hg : Measurable g := measurable_id.prodMap (takePrefix_measurable _)
  have hh : Measurable h := (takePrefix_measurable _).prodMap measurable_id
  have hcomp : g ∘ firstGapAndResidual = f ∘ h := rfl
  have H := congrArg (Measure.map g) hinv
  rw [Measure.map_map hg measurable_firstGapAndResidual, hcomp, ← Measure.map_map hf hh] at H
  change ((P.prod F.toMeasure).map h).map f = (Q.toMeasure.prod P).map g at H
  have hL : (P.prod F.toMeasure).map h = (α (n + 1)).toMeasure.prod F.toMeasure := by
    change (P.prod F.toMeasure).map (Prod.map (takePrefix (n + 1)) id) = _
    rw [← Measure.map_prod_map _ _ (takePrefix_measurable _) measurable_id, Measure.map_id]
    rw [show (α (n + 1)).toMeasure = P.map (takePrefix (n + 1)) from Measure.toPMF_toMeasure _]
  have hR : (Q.toMeasure.prod P).map g = Q.toMeasure.prod (α n).toMeasure := by
    change (Q.toMeasure.prod P).map (Prod.map id (takePrefix n)) = _
    rw [← Measure.map_prod_map _ _ measurable_id (takePrefix_measurable _), Measure.map_id]
    rw [show (α n).toMeasure = P.map (takePrefix n) from Measure.toPMF_toMeasure _]
  rw [hL, hR, ← productLaw_toMeasure, ← pmf_toMeasure_map _ hf, ← productLaw_toMeasure] at H
  apply PMF.toMeasure_inj.mp
  convert H using 1
  congr 1
  simp only [f, productLaw, residualLaw, PMF.map_bind, PMF.map_comp, Function.comp_def]
  rfl

/-- A stationary residual schedule with an independent next gap gives
exact independent departures at every finite block length. -/
theorem exact_blocks_of_schedule_invariant {F Q : PMF ℕ}
    (P : Measure Schedule) [IsProbabilityMeasure P]
    (hord : ∀ᵐ a ∂P, Monotone a)
    (hinv : (P.prod F.toMeasure).map firstGapAndResidual = Q.toMeasure.prod P) :
    ∀ n, ∃ α : PMF (Block n), Ordered α ∧ gapOutput F α = iidBlock Q n := by
  let α (n : ℕ) := (P.map (takePrefix n)).toPMF
  intro n
  refine ⟨α n, ordered_prefix_measure hord n, ?_⟩
  induction n with
  | zero =>
    ext v
    have he (p : PMF (Block 0)) : p v = 1 := by
      rw [← p.tsum_coe, tsum_eq_single v]
      exact fun w hw => (hw (Subsingleton.elim _ _)).elim
    rw [he, he]
  | succ n ih =>
    exact gapOutput_of_residualLaw_product (residualLaw_of_invariant P hinv n) ih

/-- Every normalized geometric service law realizes all product departure
blocks at each strictly lower success probability. The arrivals are
ordered and independent of the services. -/
theorem geometric_exact_blocks {a s : ℝ} (ha : 0 < a) (has : a < s) (hs1 : s < 1) :
    let F := geometricLaw (1 - s) (sub_nonneg.mpr hs1.le) (by linarith)
    let Q := geometricLaw (1 - a) (by linarith) (by linarith)
    ∀ n, ∃ α : PMF (Block n), Ordered α ∧ gapOutput F α = iidBlock Q n := by
  dsimp only
  have hs : 0 < s := ha.trans has
  let p := a / s
  have hp : 0 < p := div_pos ha hs
  have hp1 : p < 1 := (div_lt_one hs).mpr has
  have hps : p * s = a := div_mul_cancel₀ _ hs.ne'
  let P := geometricLaw p hp.le hp1
  let B := geometricLaw (p * s) (mul_nonneg hp.le hs.le) ((mul_le_of_le_one_right hp.le hs1.le).trans_lt hp1)
  let A := (countLaw P B).map countsToArrivals
  have hbfin : mean B ≠ ⊤ := by rw [geometricLaw_mean]; exact ENNReal.ofReal_ne_top
  have hbpos : 0 < (mean B).toReal := by
    have ha1 : a < 1 := has.trans hs1
    have hb : 0 < a / (1 - a) := div_pos ha (sub_pos.mpr ha1)
    rw [geometricLaw_mean, hps, ENNReal.toReal_ofReal hb.le]
    exact hb
  let _ : IsProbabilityMeasure A :=
    FifoFeedback.probability_map countsToArrivals_measurable.aemeasurable
  have hord : ∀ᵐ a ∂A, Monotone a := by
    rw [show A = _ from rfl, ae_map_iff countsToArrivals_measurable.aemeasurable]
    · exact (countLaw_unbounded P B hbfin hbpos).mono (fun _ h => countsToArrivals_ordered h)
    · have he : {a : Schedule | Monotone a} =
          ⋂ i : ℕ, ⋂ j : ℕ, {a | i ≤ j → a i ≤ a j} := by ext a; simp [Monotone]
      rw [he]
      exact MeasurableSet.iInter (fun i => MeasurableSet.iInter (fun j =>
        (((measurable_pi_apply i).prodMk (measurable_pi_apply j)) :
          Measurable (fun a : Schedule => (a i, a j)))
          (({x : ℕ × ℕ | i ≤ j → x.1 ≤ x.2}).to_countable.measurableSet)))
  have hinv := geometric_residual_invariant hp hp1 hs hs1
  dsimp only at hinv
  have he : (geometricLaw (1 - p * s)
      (sub_nonneg.mpr ((mul_le_of_le_one_right hp.le hs1.le).trans hp1.le))
      (sub_lt_self _ (mul_pos hp hs))) =
      geometricLaw (1 - a) (by linarith) (by linarith) := by
    ext k
    simp only [geometricLaw_apply, hps]
  rw [he] at hinv
  exact exact_blocks_of_schedule_invariant A hord hinv

end FifoFeedback
