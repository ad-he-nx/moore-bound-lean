module

public import FifoFeedback.MapProbability

public import FifoFeedback.ContinuousOperational
public import FifoFeedback.ContinuousKLContact
public import FifoFeedback.KernelInformation

@[expose] public section


/-! # The information deficit for a finite continuous FIFO code -/

namespace FifoFeedback

open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped NNReal ENNReal

instance continuousServiceTranslate_finite (F : Measure ℝ≥0) [IsFiniteMeasure F] (w : ℝ≥0) :
    IsFiniteMeasure (continuousServiceTranslate F w) :=
  Measure.isFiniteMeasure_map F _

instance continuousServiceTranslate_probability (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (w : ℝ≥0) : IsProbabilityMeasure (continuousServiceTranslate F w) := by
  have hw : Measurable (fun t : ℝ≥0 => w + t) := measurable_const.add measurable_id
  exact FifoFeedback.probability_map hw.aemeasurable

noncomputable def continuousTranslateKernel {X : Type*} [MeasurableSpace X]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] {w : X → ℝ≥0} (hw : Measurable w) :
    Kernel X ℝ≥0 where
  toFun x := continuousServiceTranslate F (w x)
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro B hB
    have hm : Measurable (fun z : X × ℝ≥0 => w z.1 + z.2) :=
      (hw.comp measurable_fst).add measurable_snd
    have he (x : X) : continuousServiceTranslate F (w x) B =
        F ((fun y => (x, y)) ⁻¹' ((fun z : X × ℝ≥0 => w z.1 + z.2) ⁻¹' B)) := by
      have hmap : Measurable (fun s : ℝ≥0 => w x + s) := measurable_const.add measurable_id
      rw [continuousServiceTranslate, Measure.map_apply hmap hB]
      rfl
    simpa only [he] using (measurable_measure_prodMk_left (ν := F) (hm hB))

instance {X : Type*} [MeasurableSpace X] (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    {w : X → ℝ≥0} (hw : Measurable w) : IsMarkovKernel (continuousTranslateKernel F hw) :=
  ⟨fun _ => FifoFeedback.probability_map (measurable_const.add measurable_id).aemeasurable⟩

theorem continuousTranslateKernel_apply {X : Type*} [MeasurableSpace X]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] {w : X → ℝ≥0} (hw : Measurable w) (x : X) :
    continuousTranslateKernel F hw x = continuousServiceTranslate F (w x) := rfl

theorem continuousTranslate_compProd {X : Type*} [MeasurableSpace X]
    (P : Measure X) [IsFiniteMeasure P] (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    {w : X → ℝ≥0} (hw : Measurable w) :
    P ⊗ₘ continuousTranslateKernel F hw =
      (P.prod F).map (fun z => (z.1, w z.1 + z.2)) := by
  have hm : Measurable (fun z : X × ℝ≥0 => (z.1, w z.1 + z.2)) :=
    measurable_fst.prodMk ((hw.comp measurable_fst).add measurable_snd)
  ext B hB
  rw [Measure.compProd_apply hB, Measure.map_apply hm hB, Measure.prod_apply (hm hB)]
  congr with x
  have hmap : Measurable (fun s : ℝ≥0 => w x + s) := measurable_const.add measurable_id
  rw [continuousTranslateKernel_apply, continuousServiceTranslate,
    Measure.map_apply hmap (measurable_prodMk_left hB)]
  rfl

def continuousGaps : {n : ℕ} → ContinuousBlock n → ContinuousBlock n
  | 0, _ => ()
  | _ + 1, d => (continuousGaps d.1, d.2 - continuousLast d.1)

@[fun_prop]
theorem measurable_continuousGaps (n : ℕ) : Measurable (@continuousGaps n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact (ih.comp measurable_fst).prodMk
      (measurable_snd.sub ((measurable_continuousLast n).comp measurable_fst))

theorem continuousSums_gaps {n : ℕ} (d : ContinuousBlock n) (hd : continuousOrdered d) :
    continuousSums (continuousGaps d) = d := by
  induction n with
  | zero => cases d; rfl
  | succ n ih =>
    change continuousOrdered d.1 ∧ continuousLast d.1 ≤ d.2 at hd
    change (continuousSums (continuousGaps d.1),
        continuousLast (continuousSums (continuousGaps d.1)) + (d.2 - continuousLast d.1)) = d
    rw [ih d.1 hd.1, add_comm, tsub_add_cancel_of_le hd.2]

theorem continuousRun_ordered {M : ℕ} (f : ContinuousEncoder M) (u : Fin (M + 1))
    (i : ℕ) (s : ContinuousBlock i) : continuousOrdered (continuousRun f u i s) := by
  induction i with
  | zero => trivial
  | succ i ih =>
    refine ⟨ih s.1, ?_⟩
    exact (le_max_right _ _).trans le_self_add

namespace ContinuousCode

variable {n M : ℕ}

def idle (c : ContinuousCode n M) (i : ℕ) (z : Fin (M + 1) × ContinuousBlock i) : ℝ≥0 :=
  c.encode i z.1 (continuousSums z.2) - continuousLast (continuousSums z.2)

theorem measurable_idle (c : ContinuousCode n M) (i : ℕ) : Measurable (c.idle i) := by
  intro B hB
  have he : c.idle i ⁻¹' B = ⋃ u : Fin (M + 1), {u} ×ˢ
      ((fun g => c.encode i u (continuousSums g) - continuousLast (continuousSums g)) ⁻¹' B) := by
    ext z
    simp [idle]
  rw [he]
  exact MeasurableSet.iUnion fun u => (measurableSet_singleton u).prod
    ((((c.measurable_encode i u).comp (measurable_continuousSums i)).sub
      ((measurable_continuousLast i).comp (measurable_continuousSums i))) hB)

noncomputable def jointGapLaw (c : ContinuousCode n M) (F : Measure ℝ≥0) (i : ℕ) :
    Measure (Fin (M + 1) × ContinuousBlock i) :=
  (c.jointLaw F i).map (Prod.map id continuousGaps)

theorem jointGapLaw_trial (c : ContinuousCode n M) (F : Measure ℝ≥0) (i : ℕ) :
    c.jointGapLaw F i =
      (trialLaw F M i).map (fun z => (z.1, continuousGaps (continuousRun c.encode z.1 i z.2))) := by
  rw [jointGapLaw, jointLaw, Measure.map_map (measurable_id.prodMap (measurable_continuousGaps i))
    (c.measurable_run i)]
  rfl

instance (c : ContinuousCode n M) (F : Measure ℝ≥0) [IsProbabilityMeasure F] (i : ℕ) :
    IsProbabilityMeasure (c.jointGapLaw F i) :=
  FifoFeedback.probability_map (measurable_id.prodMap (measurable_continuousGaps i)).aemeasurable

theorem jointGapLaw_to_jointLaw (c : ContinuousCode n M) (F : Measure ℝ≥0) (i : ℕ) :
    (c.jointGapLaw F i).map (Prod.map id continuousSums) = c.jointLaw F i := by
  have hm : Measurable (fun z : Fin (M + 1) × ContinuousBlock i =>
      (z.1, continuousGaps (continuousRun c.encode z.1 i z.2))) :=
    (measurable_id.prodMap (measurable_continuousGaps i)).comp (c.measurable_run i)
  rw [jointGapLaw_trial, jointLaw, Measure.map_map
    (measurable_id.prodMap (measurable_continuousSums i)) hm]
  congr 1
  funext z
  exact Prod.ext rfl (continuousSums_gaps _ (continuousRun_ordered c.encode z.1 i z.2))

abbrev historyAssoc (M i : ℕ) :
    ((Fin (M + 1) × ContinuousBlock i) × ℝ≥0) ≃ᵐ (Fin (M + 1) × ContinuousBlock (i + 1)) :=
  MeasurableEquiv.prodAssoc

theorem jointGapLaw_succ (c : ContinuousCode n M) (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (i : ℕ) :
    c.jointGapLaw F (i + 1) = ((c.jointGapLaw F i) ⊗ₘ
      continuousTranslateKernel F (c.measurable_idle i)).map (historyAssoc M i) := by
  have hm : Measurable (fun z : Fin (M + 1) × ContinuousBlock i =>
      (z.1, continuousGaps (continuousRun c.encode z.1 i z.2))) :=
    (measurable_id.prodMap (measurable_continuousGaps i)).comp (c.measurable_run i)
  have ha : Measurable (fun z : (Fin (M + 1) × ContinuousBlock i) × ℝ≥0 =>
      (z.1, c.idle i z.1 + z.2)) :=
    measurable_fst.prodMk (((c.measurable_idle i).comp measurable_fst).add measurable_snd)
  have hs := Measure.map_prod_map (trialLaw F M i) F hm (measurable_id (α := ℝ≥0))
  rw [Measure.map_id] at hs
  rw [continuousTranslate_compProd, Measure.map_map (historyAssoc M i).measurable ha,
    c.jointGapLaw_trial F i, hs,
    Measure.map_map ((historyAssoc M i).measurable.comp ha) (hm.prodMap measurable_id),
    c.jointGapLaw_trial F (i + 1)]
  change ((continuousMessageLaw M).prod ((continuousServices F i).prod F)).map _ = _
  have hm' : Measurable (fun z : Fin (M + 1) × ContinuousBlock (i + 1) =>
      (z.1, continuousGaps (continuousRun c.encode z.1 (i + 1) z.2))) :=
    (measurable_id.prodMap (measurable_continuousGaps (i + 1))).comp (c.measurable_run (i + 1))
  rw [← Measure.prodAssoc_prod, Measure.map_map hm' MeasurableEquiv.prodAssoc.measurable]
  congr 1
  funext z
  rcases z with ⟨⟨u, s⟩, t⟩
  let d := continuousRun c.encode u i s
  change (u, (continuousGaps d, max (c.encode i u d) (continuousLast d) + t - continuousLast d)) =
    (u, (continuousGaps d, c.idle i (u, continuousGaps d) + t))
  rw [idle, continuousSums_gaps d (continuousRun_ordered c.encode u i s)]
  by_cases h : c.encode i u d ≤ continuousLast d
  · rw [max_eq_right h, add_tsub_cancel_left, tsub_eq_zero_of_le h, zero_add]
  · have h' := le_of_not_ge h
    rw [max_eq_left h', add_comm _ t, add_tsub_assoc_of_le h']
    exact Prod.ext rfl (Prod.ext rfl (add_comm _ _))

theorem referenceGapLaw_succ (Q : Measure ℝ≥0) [IsProbabilityMeasure Q] (M i : ℕ) :
    (continuousMessageLaw M).prod (continuousServices Q (i + 1)) =
      (((continuousMessageLaw M).prod (continuousServices Q i)) ⊗ₘ
        Kernel.const (Fin (M + 1) × ContinuousBlock i) Q).map (historyAssoc M i) := by
  rw [Measure.compProd_const]
  exact Measure.prodAssoc_prod.symm

theorem jointGapLaw_zero (c : ContinuousCode n M) (F Q : Measure ℝ≥0) :
    c.jointGapLaw F 0 = (continuousMessageLaw M).prod (continuousServices Q 0) := by
  rw [jointGapLaw_trial]
  exact Measure.map_id

theorem klDiv_jointGapLaw_succ (c : ContinuousCode n M) (F Q : Measure ℝ≥0)
    [IsProbabilityMeasure F] [IsProbabilityMeasure Q] (i : ℕ) :
    klDiv (c.jointGapLaw F (i + 1)) ((continuousMessageLaw M).prod (continuousServices Q (i + 1))) =
      klDiv (c.jointGapLaw F i) ((continuousMessageLaw M).prod (continuousServices Q i)) +
      ∫⁻ z, klDiv (continuousServiceTranslate F (c.idle i z)) Q ∂c.jointGapLaw F i := by
  rw [jointGapLaw_succ, referenceGapLaw_succ]
  have hm (P R : Measure ((Fin (M + 1) × ContinuousBlock i) × ℝ≥0))
      [IsFiniteMeasure P] [IsFiniteMeasure R] :
      klDiv (P.map (historyAssoc M i)) (R.map (historyAssoc M i)) = klDiv P R := by
    apply le_antisymm (klDiv_map_le _ _ (historyAssoc M i).measurable)
    simpa only [MeasurableEquiv.map_symm_map] using
      (klDiv_map_le (P.map (historyAssoc M i)) (R.map (historyAssoc M i))
        (historyAssoc M i).symm.measurable)
  rw [hm, klDiv_compProd_integral]
  rfl

end ContinuousCode

end FifoFeedback
