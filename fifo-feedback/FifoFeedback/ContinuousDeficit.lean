module

public import FifoFeedback.UniformMessages

public import FifoFeedback.ContinuousCausal
public import FifoFeedback.Entropy
public import FifoFeedback.Support

@[expose] public section

set_option backward.privateInPublic true


/-! # Operational Fano and information-deficit bounds in continuous time -/

namespace FifoFeedback

open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped NNReal ENNReal BigOperators

theorem klDiv_restrict_le {X : Type*} [MeasurableSpace X]
    (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q] {B : Set X} (hB : MeasurableSet B) :
    klDiv (P.restrict B) (Q.restrict B) ≤ klDiv P Q := by
  by_cases h : P ≪ Q
  · have ha : P.restrict B ≪ Q.restrict B := h.restrict B
    have he : P.restrict B = (Q.restrict B).withDensity (P.rnDeriv Q) := by
      rw [← restrict_withDensity hB, Measure.withDensity_rnDeriv_eq _ _ h]
    have hr : (P.restrict B).rnDeriv (Q.restrict B) =ᵐ[Q.restrict B] P.rnDeriv Q := by
      conv_lhs => rw [he]
      exact Measure.rnDeriv_withDensity _ (Measure.measurable_rnDeriv _ _)
    rw [klDiv_eq_lintegral_klFun_of_ac h, klDiv_eq_lintegral_klFun_of_ac ha]
    calc
      _ = ∫⁻ x in B, ENNReal.ofReal (klFun (P.rnDeriv Q x).toReal) ∂Q :=
        lintegral_congr_ae (hr.mono fun _ hx => by rw [hx])
      _ ≤ _ := setLIntegral_le_lintegral _ _
  · simp [klDiv_of_not_ac h]

namespace ContinuousCode

variable {n M : ℕ}

noncomputable def outputLaw (c : ContinuousCode n M) (F : Measure ℝ≥0) :
    Measure (ContinuousBlock n) :=
  (c.jointLaw F n).snd

instance (c : ContinuousCode n M) (F : Measure ℝ≥0) [IsProbabilityMeasure F] :
    IsProbabilityMeasure (c.outputLaw F) := inferInstanceAs (IsProbabilityMeasure (c.jointLaw F n).snd)

noncomputable def messageInformation (c : ContinuousCode n M) (F : Measure ℝ≥0) : ℝ≥0∞ :=
  klDiv (c.jointLaw F n) ((continuousMessageLaw M).prod (c.outputLaw F))

private theorem continuousMessageLaw_singleton (u : Fin (M + 1)) :
    continuousMessageLaw M {u} = ((M + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [continuousMessageLaw, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    FifoFeedback.uniformMessages_apply, Fintype.card_fin]

theorem weak_fano (c : ContinuousCode n M) (F : Measure ℝ≥0) [IsProbabilityMeasure F] :
    ENNReal.ofReal ((1 - (c.error F).toReal) * Real.log ((M + 1 : ℕ) : ℝ) - 2) ≤
      c.messageInformation F := by
  let P := c.jointLaw F n
  let Q := (continuousMessageLaw M).prod (c.outputLaw F)
  let B : Set (Fin (M + 1) × ContinuousBlock n) := {z | c.decode z.2 = z.1}
  have hB : MeasurableSet B := measurableSet_eq_fun (c.measurable_decode.comp measurable_snd)
    measurable_fst
  have hcomp : P Bᶜ = c.error F := rfl
  have hp : P.real B = 1 - (c.error F).toReal := by
    have h := congrArg ENNReal.toReal (prob_add_prob_compl (μ := P) hB)
    rw [ENNReal.toReal_add (measure_ne_top P B) (measure_ne_top P Bᶜ),
      hcomp, ENNReal.toReal_one] at h
    change (P B).toReal = _
    linarith
  have hQ : Q B = ((M + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    show ((continuousMessageLaw M).prod (c.outputLaw F)) B = _
    rw [Measure.prod_apply_symm hB]
    have he (d : ContinuousBlock n) : (fun u => (u, d)) ⁻¹' B = {c.decode d} := by
      ext u
      simp [B, eq_comm]
    simp_rw [he, continuousMessageLaw_singleton]
    simp
  have hq : Q.real B = (((M + 1 : ℕ) : ℝ))⁻¹ := by
    rw [measureReal_def, hQ, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  have hqpos : 0 < Q.real B := by rw [hq]; positivity
  have hqlog : Real.log (Q.real B) = -Real.log ((M + 1 : ℕ) : ℝ) := by rw [hq, Real.log_inv]
  have hple : P.real B ≤ 1 := by
    simpa only [measureReal_def, ENNReal.toReal_one] using
      ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := P) (s := B))
  have hpent : -(P.real B) * Real.log (P.real B) ≤ 1 := by
    have h := entropyTerm_le 0 (show 0 ≤ P.real B from ENNReal.toReal_nonneg)
    have he : Real.exp (-(0 : ℝ) - 1) ≤ 1 := by
      rw [← Real.exp_zero, Real.exp_le_exp]
      norm_num
    unfold entropyTerm at h
    linarith
  have hbound := mul_log_le_klDiv (P.restrict B) (Q.restrict B)
  simp only [measureReal_def, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter] at hbound
  change ENNReal.ofReal (P.real B * Real.log (P.real B / Q.real B) + Q.real B - P.real B) ≤ _ at hbound
  refine le_trans ?_ (hbound.trans (klDiv_restrict_le P Q hB))
  apply ENNReal.ofReal_le_ofReal
  have hp0 : 0 ≤ P.real B := ENNReal.toReal_nonneg
  rw [real_log_term hp0 hqpos, hqlog, ← hp]
  linarith only [hple, hpent, hqpos]

theorem continuousLast_sums {i : ℕ} (g : ContinuousBlock i) :
    continuousLast (continuousSums g) = continuousServiceSum g := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change continuousLast (continuousSums g.1) + g.2 = continuousServiceSum g.1 + g.2
    rw [ih]

noncomputable def expectedIdle (c : ContinuousCode n M) (F : Measure ℝ≥0) (i : ℕ) :
    ℝ≥0∞ :=
  ∫⁻ z, (c.idle i z : ℝ≥0∞) ∂c.jointGapLaw F i

private noncomputable def expectedLast (c : ContinuousCode n M) (F : Measure ℝ≥0) (i : ℕ) :
    ℝ≥0∞ :=
  ∫⁻ z, (continuousServiceSum z.2 : ℝ≥0∞) ∂c.jointGapLaw F i

theorem measurable_continuousServiceSum (i : ℕ) : Measurable (@continuousServiceSum i) := by
  simpa only [continuousLast_sums, Function.comp_def] using
    ((measurable_continuousLast i).comp (measurable_continuousSums i))

private theorem expectedLast_succ (c : ContinuousCode n M) (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] (i : ℕ) :
    c.expectedLast F (i + 1) = c.expectedLast F i + c.expectedIdle F i + continuousMean F := by
  unfold expectedLast expectedIdle continuousMean
  have hprod : Measurable (fun z : Fin (M + 1) × ContinuousBlock (i + 1) =>
      (continuousServiceSum z.2 : ℝ≥0∞)) :=
    measurable_coe_nnreal_ennreal.comp ((measurable_continuousServiceSum (i + 1)).comp measurable_snd)
  have hsum : Measurable (fun z : Fin (M + 1) × ContinuousBlock i =>
      (continuousServiceSum z.2 : ℝ≥0∞)) :=
    measurable_coe_nnreal_ennreal.comp ((measurable_continuousServiceSum i).comp measurable_snd)
  have hi : Measurable (fun z => (c.idle i z : ℝ≥0∞)) :=
    measurable_coe_nnreal_ennreal.comp (c.measurable_idle i)
  have ha : Measurable (fun z : (Fin (M + 1) × ContinuousBlock i) × ℝ≥0 =>
      (z.1, c.idle i z.1 + z.2)) :=
    measurable_fst.prodMk (((c.measurable_idle i).comp measurable_fst).add measurable_snd)
  rw [c.jointGapLaw_succ, continuousTranslate_compProd,
    Measure.map_map (historyAssoc M i).measurable ha,
    lintegral_map hprod ((historyAssoc M i).measurable.comp ha)]
  have hm : Measurable (fun z : (Fin (M + 1) × ContinuousBlock i) × ℝ≥0 =>
      (continuousServiceSum z.1.2 : ℝ≥0∞) + (c.idle i z.1 : ℝ≥0∞) + (z.2 : ℝ≥0∞)) :=
    ((hsum.comp measurable_fst).add (hi.comp measurable_fst)).add
      (measurable_coe_nnreal_ennreal.comp measurable_snd)
  change (∫⁻ z : (Fin (M + 1) × ContinuousBlock i) × ℝ≥0,
      ((continuousServiceSum z.1.2 + (c.idle i z.1 + z.2) : ℝ≥0) : ℝ≥0∞)
      ∂(c.jointGapLaw F i).prod F) = _
  simp only [ENNReal.coe_add, ← add_assoc]
  rw [lintegral_prod _ hm.aemeasurable]
  simp only [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
  rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_add_left hsum]

private theorem expectedLast_eq (c : ContinuousCode n M) (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] (i : ℕ) :
    c.expectedLast F i = (∑ j ∈ Finset.range i, c.expectedIdle F j) + i * continuousMean F := by
  induction i with
  | zero => simp [expectedLast, continuousServiceSum]
  | succ i ih =>
    rw [expectedLast_succ, ih, Finset.sum_range_succ, Nat.cast_succ, add_mul, one_mul]
    ac_rfl

theorem expectedTime_eq (c : ContinuousCode n M) (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] :
    c.expectedTime F = (∑ j ∈ Finset.range n, c.expectedIdle F j) + n * continuousMean F := by
  rw [← expectedLast_eq c F n, expectedTime, expectedLast, ← c.jointGapLaw_to_jointLaw F n]
  have hm : Measurable (fun z : Fin (M + 1) × ContinuousBlock n =>
      (continuousLast z.2 : ℝ≥0∞)) := measurable_coe_nnreal_ennreal.comp
    ((measurable_continuousLast n).comp measurable_snd)
  rw [lintegral_map hm (measurable_id.prodMap (measurable_continuousSums n))]
  simp only [Prod.map_snd, continuousLast_sums]

private theorem jointGap_divergence_bound (c : ContinuousCode n M) (F Q : Measure ℝ≥0)
    [IsProbabilityMeasure F] [IsProbabilityMeasure Q] (A β : ℝ≥0∞)
    (hKL : ∀ w : ℝ≥0, klDiv (continuousServiceTranslate F w) Q ≤ A + β * w) (i : ℕ) :
    klDiv (c.jointGapLaw F i) ((continuousMessageLaw M).prod (continuousServices Q i)) ≤
      i * A + β * (∑ j ∈ Finset.range i, c.expectedIdle F j) := by
  induction i with
  | zero =>
    rw [c.jointGapLaw_zero F Q]
    let P := (continuousMessageLaw M).prod (continuousServices Q 0)
    letI : IsProbabilityMeasure P := ⟨by simp [P, continuousServices]⟩
    have hzero : klDiv P P = 0 := klDiv_self P
    change klDiv P P ≤ _
    simp [hzero]
  | succ i ih =>
    rw [klDiv_jointGapLaw_succ, Nat.cast_succ, add_mul, one_mul, Finset.sum_range_succ, mul_add]
    apply (add_le_add ih (lintegral_mono (fun z => hKL (c.idle i z)))).trans
    have hm : Measurable (fun z => (c.idle i z : ℝ≥0∞)) :=
      measurable_coe_nnreal_ennreal.comp (c.measurable_idle i)
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      lintegral_const_mul _ hm, ← expectedIdle]
    exact le_of_eq (by ac_rfl)

theorem information_deficit_bound (c : ContinuousCode n M) (F Q : Measure ℝ≥0)
    [IsProbabilityMeasure F] [IsProbabilityMeasure Q] {A β T : ℝ}
    (hA : 0 ≤ A) (hβ : 0 ≤ β) (hT0 : 0 ≤ T)
    (hF : continuousMean F ≠ ⊤)
    (hKL : ∀ w : ℝ≥0, klDiv (continuousServiceTranslate F w) Q ≤ ENNReal.ofReal (A + β * w))
    (hT : c.expectedTime F ≤ ENNReal.ofReal T) :
    c.messageInformation F + klDiv (c.outputLaw F) (continuousIidDepartures Q n) ≤
      ENNReal.ofReal ((n : ℝ) * A + β * (T - (n : ℝ) * (continuousMean F).toReal)) := by
  have h := klDiv_information_deficit (c.jointLaw F n) (continuousIidDepartures Q n)
  change klDiv (c.jointLaw F n) (((c.jointLaw F n).map Prod.fst).prod (continuousIidDepartures Q n)) =
    klDiv (c.jointLaw F n) (((c.jointLaw F n).map Prod.fst).prod (c.outputLaw F)) +
      klDiv (c.outputLaw F) (continuousIidDepartures Q n) at h
  rw [c.jointLaw_fst] at h
  rw [messageInformation, ← h, ← c.jointGapLaw_to_jointLaw F n]
  have hm : Measurable (Prod.map id (@continuousSums n) :
      Fin (M + 1) × ContinuousBlock n → Fin (M + 1) × ContinuousBlock n) :=
    measurable_id.prodMap (measurable_continuousSums n)
  have hr : (continuousMessageLaw M).prod (continuousIidDepartures Q n) =
      ((continuousMessageLaw M).prod (continuousServices Q n)).map
        (Prod.map id continuousSums) := by
    simpa only [continuousIidDepartures, Measure.map_id] using
      (Measure.map_prod_map (continuousMessageLaw M) (continuousServices Q n) measurable_id
        (measurable_continuousSums n))
  rw [hr]
  refine (klDiv_map_le _ _ hm).trans ((jointGap_divergence_bound c F Q
    (ENNReal.ofReal A) (ENNReal.ofReal β) ?_ n).trans ?_)
  · intro w
    simpa only [ENNReal.ofReal_add hA (mul_nonneg hβ w.coe_nonneg),
      ENNReal.ofReal_mul hβ, ENNReal.ofReal_coe_nnreal] using hKL w
  let I := ∑ j ∈ Finset.range n, c.expectedIdle F j
  rw [expectedTime_eq] at hT
  have hIfin : I ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_self_add.trans hT)
  have hcast := ENNReal.toReal_mono ENNReal.ofReal_ne_top hT
  rw [ENNReal.toReal_add hIfin (ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) hF),
    ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hT0] at hcast
  change n * ENNReal.ofReal A + ENNReal.ofReal β * I ≤ _
  rw [← ENNReal.ofReal_toReal hIfin, ← ENNReal.ofReal_mul hβ,
    ← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul (Nat.cast_nonneg n),
    ← ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg n) hA) (mul_nonneg hβ ENNReal.toReal_nonneg)]
  apply ENNReal.ofReal_le_ofReal
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ hβ
  linarith only [hcast]

end ContinuousCode

end FifoFeedback
