module

public import FifoFeedback.ContinuousCuts
public import FifoFeedback.DivergenceConvergence
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.Prokhorov

@[expose] public section

set_option backward.privateInPublic true


/-! # Weak closure of continuous ordered FIFO output laws -/

namespace FifoFeedback

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

@[reducible] def continuousBlockTopology : (n : ℕ) → TopologicalSpace (ContinuousBlock n)
  | 0 => inferInstanceAs (TopologicalSpace Unit)
  | n + 1 =>
    letI := continuousBlockTopology n
    instTopologicalSpaceProd

attribute [instance] continuousBlockTopology

instance continuousBlock_borel (n : ℕ) : BorelSpace (ContinuousBlock n) := by
  induction n with
  | zero =>
    constructor
    symm
    apply top_unique
    intro A _
    exact @Subsingleton.measurableSet Unit (borel Unit) inferInstance A
  | succ n ih =>
    change BorelSpace (ContinuousBlock n × ℝ≥0)
    infer_instance

instance continuousBlock_polish (n : ℕ) : PolishSpace (ContinuousBlock n) := by
  induction n with
  | zero =>
    change PolishSpace Unit
    infer_instance
  | succ n ih =>
    have : PolishSpace ℝ≥0 :=
      (isClosed_Ici : IsClosed (Ici (0 : ℝ))).polishSpace
    change PolishSpace (ContinuousBlock n × ℝ≥0)
    infer_instance

@[fun_prop]
theorem continuous_continuousLast (n : ℕ) : Continuous (@continuousLast n) := by
  cases n with
  | zero => exact continuous_const
  | succ => exact continuous_snd

theorem isClosed_continuousOrdered (n : ℕ) : IsClosed {a : ContinuousBlock n | continuousOrdered a} := by
  induction n with
  | zero => simp [continuousOrdered]
  | succ n ih =>
    change IsClosed (Prod.fst ⁻¹' {a : ContinuousBlock n | continuousOrdered a} ∩
      {a : ContinuousBlock n × ℝ≥0 | continuousLast a.1 ≤ a.2})
    exact (ih.preimage continuous_fst).inter
      (isClosed_le ((continuous_continuousLast n).comp continuous_fst) continuous_snd)

@[fun_prop]
theorem continuous_continuousDeparture (n : ℕ) :
    Continuous (Function.uncurry (@continuousDeparture n)) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    change Continuous (fun z : (ContinuousBlock n × ℝ≥0) × (ContinuousBlock n × ℝ≥0) =>
      (continuousDeparture z.1.1 z.2.1,
        max z.1.2 (continuousLast (continuousDeparture z.1.1 z.2.1)) + z.2.2))
    have hd : Continuous (fun z : (ContinuousBlock n × ℝ≥0) × (ContinuousBlock n × ℝ≥0) =>
        continuousDeparture z.1.1 z.2.1) :=
      ih.comp ((continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd))
    exact hd.prodMk
      (((continuous_snd.comp continuous_fst).max ((continuous_continuousLast n).comp hd)).add
        (continuous_snd.comp continuous_snd))

/-- The departure pushforward of a probability law for the arrival block. -/
noncomputable def continuousOutputLaw (F : Measure ℝ≥0) [IsProbabilityMeasure F] {n : ℕ}
    (μ : ProbabilityMeasure (ContinuousBlock n)) : ProbabilityMeasure (ContinuousBlock n) :=
  (μ.prod ⟨continuousServices F n, inferInstance⟩).map
    (Function.uncurry continuousDeparture)

theorem continuous_continuousOutputLaw (F : Measure ℝ≥0) [IsProbabilityMeasure F] (n : ℕ) :
    Continuous (@continuousOutputLaw F _ n) := by
  unfold continuousOutputLaw
  exact (ProbabilityMeasure.continuous_map (continuous_continuousDeparture n)).comp
    (ProbabilityMeasure.continuous_prod.comp (continuous_id.prodMk continuous_const))

private def continuousBox (B : ℝ≥0) : (n : ℕ) → Set (ContinuousBlock n)
  | 0 => univ
  | n + 1 => continuousBox B n ×ˢ Iic B

private theorem isCompact_continuousBox (B : ℝ≥0) (n : ℕ) :
    IsCompact (continuousBox B n) := by
  induction n with
  | zero => exact isCompact_univ
  | succ n ih =>
    change IsCompact (continuousBox B n ×ˢ Iic B)
    rw [show Iic B = Icc 0 B from (Icc_bot (α := ℝ≥0)).symm]
    exact ih.prod isCompact_Icc

private theorem mem_continuousBox_of_ordered {n : ℕ} {a : ContinuousBlock n}
    (ha : continuousOrdered a) {B : ℝ≥0} (hB : continuousLast a ≤ B) :
    a ∈ continuousBox B n := by
  induction n with
  | zero => exact mem_univ _
  | succ n ih => exact ⟨ih ha.1 (ha.2.trans hB), hB⟩

private theorem arrival_box_tail_le (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    {n : ℕ} (μ : ProbabilityMeasure (ContinuousBlock n))
    (hμ : ∀ᵐ a ∂(μ : Measure (ContinuousBlock n)), continuousOrdered a) (B : ℝ≥0) :
    (μ : Measure (ContinuousBlock n)) (continuousBox B n)ᶜ ≤
      (continuousOutputLaw F μ : Measure (ContinuousBlock n)) (continuousLast ⁻¹' Ioi B) := by
  change (μ : Measure (ContinuousBlock n)) (continuousBox B n)ᶜ ≤
    (continuousOutput F (μ : Measure (ContinuousBlock n))) (continuousLast ⁻¹' Ioi B)
  have hμbox : (μ : Measure (ContinuousBlock n)) (continuousBox B n)ᶜ ≤
      (μ : Measure (ContinuousBlock n)) (continuousLast ⁻¹' Ioi B) := by
    have hz : (μ : Measure (ContinuousBlock n)) {a | continuousOrdered a}ᶜ = 0 := by
      simpa only [compl_ofPred] using ae_iff.mp hμ
    calc
      _ = (μ : Measure (ContinuousBlock n)) ((continuousBox B n)ᶜ ∩ {a | continuousOrdered a}) :=
        (measure_inter_conull hz).symm
      _ ≤ _ := ?_
    apply measure_mono
    rintro a ⟨hab, ha⟩
    exact lt_of_not_ge (fun h => hab (mem_continuousBox_of_ordered ha h))
  apply hμbox.trans
  rw [continuousOutput, Measure.map_apply (measurable_continuousDeparture n)
    (measurable_continuousLast n measurableSet_Ioi)]
  have hprod := Measure.prod_prod (μ := (μ : Measure (ContinuousBlock n)))
    (ν := continuousServices F n) (continuousLast ⁻¹' Ioi B)
    (univ : Set (ContinuousBlock n))
  rw [measure_univ, mul_one] at hprod
  rw [← hprod]
  apply measure_mono
  rintro ⟨a, s⟩ ⟨ha, -⟩
  exact ha.trans_le (continuousLast_le_departure a s)

set_option maxHeartbeats 1000000 in
/-- A weak limit of departure laws of ordered independent arrival blocks
itself has an ordered independent realization. -/
theorem continuousOutputLaw_realizable_of_tendsto (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    {n : ℕ} {μ : ℕ → ProbabilityMeasure (ContinuousBlock n)}
    (hμ : ∀ j, ∀ᵐ a ∂(μ j : Measure (ContinuousBlock n)), continuousOrdered a)
    {Q : ProbabilityMeasure (ContinuousBlock n)}
    (hQ : Tendsto (fun j => continuousOutputLaw F (μ j)) atTop (𝓝 Q)) :
    ∃ α : ProbabilityMeasure (ContinuousBlock n),
      (∀ᵐ a ∂(α : Measure (ContinuousBlock n)), continuousOrdered a) ∧
        continuousOutputLaw F α = Q := by
  let := TopologicalSpace.upgradeIsCompletelyPseudoMetrizable (ContinuousBlock n)
  let outputs := Set.range (fun j => continuousOutputLaw F (μ j))
  have hcomp : IsCompact (closure outputs) := by
    have h := hQ.isCompact_insert_range
    have hc : IsClosed (insert Q outputs) := h.isClosed
    exact h.of_isClosed_subset isClosed_closure (closure_minimal (subset_insert _ _) hc)
  have ht := isTightMeasureSet_of_isCompact_closure (𝓧 := ContinuousBlock n) hcomp
  have htt : IsTightMeasureSet {((α : ProbabilityMeasure (ContinuousBlock n)) :
      Measure (ContinuousBlock n)) | α ∈ Set.range μ} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at ht ⊢
    intro ε hε
    obtain ⟨K, hK, hKb⟩ := ht ε hε
    obtain ⟨r, hr⟩ := (hK.image (continuous_continuousLast n)).bddAbove
    refine ⟨continuousBox r n, isCompact_continuousBox r n, ?_⟩
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    have hsub : (continuousLast ⁻¹' Ioi r : Set (ContinuousBlock n)) ⊆ Kᶜ := by
      intro a ha hk
      exact (not_le_of_gt ha) (hr ⟨a, hk, rfl⟩)
    exact (arrival_box_tail_le F (μ j) (hμ j) r).trans
      ((measure_mono hsub).trans (hKb _ ⟨_, ⟨j, rfl⟩, rfl⟩))
  obtain ⟨α, -, ψ, hψ, hconv⟩ := (isCompact_closure_of_isTightMeasureSet htt).isSeqCompact
    (fun j => subset_closure (mem_range_self j))
  refine ⟨α, ?_, ?_⟩
  · have hc := isClosed_continuousOrdered n
    have hport := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hconv hc.isOpen_compl
    have hz (j : ℕ) : ((μ (ψ j) : ProbabilityMeasure (ContinuousBlock n)) :
        Measure (ContinuousBlock n)) {a | ¬ continuousOrdered a} = 0 :=
      ae_iff.mp (hμ (ψ j))
    simp only [Function.comp_apply, compl_ofPred, hz, liminf_const] at hport
    exact ae_iff.mpr (nonpos_iff_eq_zero.mp hport)
  · exact tendsto_nhds_unique
      (((continuous_continuousOutputLaw F n).tendsto α).comp hconv)
      (hQ.comp hψ.tendsto_atTop)

/-- A continuous output block approached by realizable laws in relative
entropy is exactly realizable. -/
theorem continuousOutputLaw_realizable_of_klDiv_tendsto
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] {n : ℕ}
    {μ : ℕ → ProbabilityMeasure (ContinuousBlock n)}
    (hμ : ∀ j, ∀ᵐ a ∂(μ j : Measure (ContinuousBlock n)), continuousOrdered a)
    {Q : ProbabilityMeasure (ContinuousBlock n)}
    (hQ : Tendsto (fun j => InformationTheory.klDiv
      (continuousOutputLaw F (μ j) : Measure (ContinuousBlock n)) (Q : Measure (ContinuousBlock n)))
      atTop (𝓝 0)) :
    ∃ α : ProbabilityMeasure (ContinuousBlock n),
      (∀ᵐ a ∂(α : Measure (ContinuousBlock n)), continuousOrdered a) ∧
        continuousOutputLaw F α = Q :=
  continuousOutputLaw_realizable_of_tendsto F hμ (probabilityMeasure_tendsto_of_klDiv_tendsto hQ)

/-- Prefix-consistent target laws approached at each length in relative entropy
have exact, prefix-consistent arrival realizations. -/
theorem continuousExactBlocks_of_klDiv_tendsto (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hF : ∀ δ : ℝ≥0, 0 < δ → F (Iic δ) ≠ 0)
    (Q : (n : ℕ) → ProbabilityMeasure (ContinuousBlock n))
    (hQ : ∀ n, (Q (n + 1) : Measure (ContinuousBlock (n + 1))).map Prod.fst =
      (Q n : Measure (ContinuousBlock n)))
    (μ : (n : ℕ) → ℕ → ProbabilityMeasure (ContinuousBlock n))
    (hμ : ∀ n j, ∀ᵐ a ∂(μ n j : Measure (ContinuousBlock n)), continuousOrdered a)
    (hconv : ∀ n, Tendsto (fun j => InformationTheory.klDiv
      (continuousOutputLaw F (μ n j) : Measure (ContinuousBlock n)) (Q n : Measure (ContinuousBlock n)))
      atTop (𝓝 0)) :
    ∃ α : (n : ℕ) → ProbabilityMeasure (ContinuousBlock n),
      (∀ n, ∀ᵐ a ∂(α n : Measure (ContinuousBlock n)), continuousOrdered a) ∧
      (∀ n, continuousOutputLaw F (α n) = Q n) ∧
      (∀ n, (α (n + 1) : Measure (ContinuousBlock (n + 1))).map Prod.fst =
        (α n : Measure (ContinuousBlock n))) := by
  choose α hα he using fun n => continuousOutputLaw_realizable_of_klDiv_tendsto F (hμ n) (hconv n)
  refine ⟨α, hα, he, ?_⟩
  apply continuousExactBlocks_prefix_consistent F hF
    (fun n => (α n : Measure (ContinuousBlock n)))
    (fun n => (Q n : Measure (ContinuousBlock n))) hα _ hQ
  intro n
  exact congrArg (fun P : ProbabilityMeasure (ContinuousBlock n) => (P : Measure (ContinuousBlock n)))
    (he n)

end FifoFeedback
