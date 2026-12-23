module

public import FifoFeedback.ContinuousLocal
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

set_option backward.privateInPublic true


/-! # Continuous FIFO local inversion on finite ordered blocks -/

namespace FifoFeedback

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

/-- A finite vector of real timestamps, with the last timestamp paired with
the prefix. -/
abbrev ContinuousBlock : ℕ → Type
  | 0 => Unit
  | n + 1 => ContinuousBlock n × ℝ≥0

@[reducible] def continuousBlockMeasurableSpace : (n : ℕ) → MeasurableSpace (ContinuousBlock n)
  | 0 => ⊤
  | n + 1 =>
    letI := continuousBlockMeasurableSpace n
    Prod.instMeasurableSpace

attribute [instance] continuousBlockMeasurableSpace

def continuousLast : {n : ℕ} → ContinuousBlock n → ℝ≥0
  | 0, _ => 0
  | _ + 1, a => a.2

@[fun_prop]
theorem measurable_continuousLast (n : ℕ) : Measurable (@continuousLast n) := by
  cases n with
  | zero => exact measurable_const
  | succ => exact measurable_snd

def continuousOrdered : {n : ℕ} → ContinuousBlock n → Prop
  | 0, _ => True
  | _ + 1, a => continuousOrdered a.1 ∧ continuousLast a.1 ≤ a.2

theorem measurableSet_continuousOrdered (n : ℕ) :
    MeasurableSet {a : ContinuousBlock n | continuousOrdered a} := by
  induction n with
  | zero => simp [continuousOrdered]
  | succ n ih =>
    change MeasurableSet (Prod.fst ⁻¹' {a : ContinuousBlock n | continuousOrdered a} ∩
      {a : ContinuousBlock n × ℝ≥0 | continuousLast a.1 ≤ a.2})
    exact (measurable_fst ih).inter
      (measurableSet_le ((measurable_continuousLast n).comp measurable_fst) measurable_snd)

def continuousDeparture : {n : ℕ} → ContinuousBlock n → ContinuousBlock n → ContinuousBlock n
  | 0, _, _ => ()
  | _ + 1, a, s =>
    let d := continuousDeparture a.1 s.1
    (d, max a.2 (continuousLast d) + s.2)

@[fun_prop]
theorem measurable_continuousDeparture (n : ℕ) :
    Measurable (Function.uncurry (@continuousDeparture n)) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    change Measurable (fun z : (ContinuousBlock n × ℝ≥0) × (ContinuousBlock n × ℝ≥0) =>
      (continuousDeparture z.1.1 z.2.1,
        max z.1.2 (continuousLast (continuousDeparture z.1.1 z.2.1)) + z.2.2))
    have hd : Measurable (fun z : (ContinuousBlock n × ℝ≥0) × (ContinuousBlock n × ℝ≥0) =>
        continuousDeparture z.1.1 z.2.1) :=
      ih.comp ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))
    exact hd.prodMk
      (((measurable_snd.comp measurable_fst).max ((measurable_continuousLast n).comp hd)).add
        (measurable_snd.comp measurable_snd))

theorem continuousLast_le_departure {n : ℕ} (a s : ContinuousBlock n) :
    continuousLast a ≤ continuousLast (continuousDeparture a s) := by
  cases n with
  | zero => exact le_rfl
  | succ n =>
    change a.2 ≤ max a.2 (continuousLast (continuousDeparture a.1 s.1)) + s.2
    exact (le_max_left _ _).trans le_self_add

/-- With every packet arriving at the same timestamp, the last departure is
that timestamp plus the sum of the service durations. -/
def simultaneousArrivals (t : ℝ≥0) : (n : ℕ) → ContinuousBlock n
  | 0 => ()
  | n + 1 => (simultaneousArrivals t n, t)

def continuousServiceSum : {n : ℕ} → ContinuousBlock n → ℝ≥0
  | 0, _ => 0
  | _ + 1, a => continuousServiceSum a.1 + a.2

theorem simultaneousArrivals_ordered (t : ℝ≥0) (n : ℕ) :
    continuousOrdered (simultaneousArrivals t n) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine ⟨ih, ?_⟩
    cases n <;> simp [continuousLast, simultaneousArrivals]

theorem continuousLast_simultaneous {n : ℕ} (hn : 0 < n) (t : ℝ≥0)
    (s : ContinuousBlock n) :
    continuousLast (continuousDeparture (simultaneousArrivals t n) s) =
      t + continuousServiceSum s := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => simp [continuousLast, simultaneousArrivals, continuousDeparture, continuousServiceSum]
    | succ n =>
      rw [show continuousLast (continuousDeparture (simultaneousArrivals t (n + 2)) s) =
        max t (continuousLast (continuousDeparture (simultaneousArrivals t (n + 1)) s.1)) +
          s.2 from rfl, ih (Nat.succ_pos _), max_eq_right le_self_add]
      simp [continuousServiceSum, add_assoc]

noncomputable def continuousServices (F : Measure ℝ≥0) : (n : ℕ) → Measure (ContinuousBlock n)
  | 0 => Measure.dirac ()
  | n + 1 => (continuousServices F n).prod F

instance continuousServices_isProbabilityMeasure (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] (n : ℕ) :
    IsProbabilityMeasure (continuousServices F n) := by
  induction n with
  | zero => exact Measure.dirac.isProbabilityMeasure
  | succ n ih =>
    change IsProbabilityMeasure ((continuousServices F n).prod F)
    infer_instance

noncomputable def continuousOutput (F : Measure ℝ≥0) {n : ℕ}
    (μ : Measure (ContinuousBlock n)) : Measure (ContinuousBlock n) :=
  (μ.prod (continuousServices F n)).map (Function.uncurry continuousDeparture)

private noncomputable def continuousStarts (F : Measure ℝ≥0) {n : ℕ}
    (μ : Measure (ContinuousBlock (n + 1))) : Measure (ContinuousBlock n × ℝ≥0) :=
  (μ.prod (continuousServices F n)).map
    (fun z => (continuousDeparture z.1.1 z.2,
      max z.1.2 (continuousLast (continuousDeparture z.1.1 z.2))))

private theorem measurable_startMap (n : ℕ) :
    Measurable (fun z : ContinuousBlock (n + 1) × ContinuousBlock n =>
      (continuousDeparture z.1.1 z.2, max z.1.2 (continuousLast (continuousDeparture z.1.1 z.2)))) := by
  have hd : Measurable (fun z : ContinuousBlock (n + 1) × ContinuousBlock n =>
      continuousDeparture z.1.1 z.2) :=
    (measurable_continuousDeparture n).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  exact hd.prodMk ((measurable_snd.comp measurable_fst).max ((measurable_continuousLast n).comp hd))

private def addSecond {X : Type*} (z : (X × ℝ≥0) × ℝ≥0) : X × ℝ≥0 :=
  (z.1.1, z.1.2 + z.2)

private theorem measurable_addSecond (X : Type*) [MeasurableSpace X] :
    Measurable (@addSecond X) :=
  (measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).add measurable_snd)

private theorem continuousOutput_succ (F : Measure ℝ≥0) [IsProbabilityMeasure F] {n : ℕ}
    (μ : Measure (ContinuousBlock (n + 1))) [IsFiniteMeasure μ] :
    continuousOutput F μ = ((continuousStarts F μ).prod F).map addSecond := by
  unfold continuousOutput continuousStarts
  have hprod : (((μ.prod (continuousServices F n)).map
      (fun z => (continuousDeparture z.1.1 z.2,
        max z.1.2 (continuousLast (continuousDeparture z.1.1 z.2))))).prod F) =
      (((μ.prod (continuousServices F n)).prod F).map
        (Prod.map (fun z => (continuousDeparture z.1.1 z.2,
          max z.1.2 (continuousLast (continuousDeparture z.1.1 z.2)))) id)) := by
    simpa only [Measure.map_id] using Measure.map_prod_map (μ.prod (continuousServices F n)) F
      (measurable_startMap n) measurable_id
  rw [hprod,
    Measure.map_map (measurable_addSecond _) ((measurable_startMap n).prodMap measurable_id)]
  change ((μ.prod ((continuousServices F n).prod F)).map
    (Function.uncurry (@continuousDeparture (n + 1)))) = _
  rw [← Measure.prodAssoc_prod]
  rw [Measure.map_map (measurable_continuousDeparture (n + 1))
    (MeasurableEquiv.prodAssoc (α := ContinuousBlock (n + 1)) (β := ContinuousBlock n)
      (γ := ℝ≥0)).measurable]
  rfl

private instance continuousStarts_finite (F : Measure ℝ≥0) [IsProbabilityMeasure F] {n : ℕ}
    (μ : Measure (ContinuousBlock (n + 1))) [IsFiniteMeasure μ] :
    IsFiniteMeasure (continuousStarts F μ) := by
  unfold continuousStarts
  infer_instance

private noncomputable def sectionMeasure {X : Type*} [MeasurableSpace X]
    (μ : Measure (X × ℝ≥0)) (A : Set X) : Measure ℝ≥0 :=
  (μ.restrict (A ×ˢ univ)).map Prod.snd

private instance sectionMeasure_finite {X : Type*} [MeasurableSpace X]
    (μ : Measure (X × ℝ≥0)) [IsFiniteMeasure μ] (A : Set X) :
    IsFiniteMeasure (sectionMeasure μ A) := by
  unfold sectionMeasure
  infer_instance

private theorem sectionMeasure_apply {X : Type*} [MeasurableSpace X]
    (μ : Measure (X × ℝ≥0)) (A : Set X) {B : Set ℝ≥0} (hB : MeasurableSet B) :
    sectionMeasure μ A B = μ (A ×ˢ B) := by
  rw [sectionMeasure, Measure.map_apply measurable_snd hB, Measure.restrict_apply (measurable_snd hB)]
  congr 1
  ext x
  simp [and_comm]

private theorem sectionMeasure_convolve {X : Type*} [MeasurableSpace X]
    (μ : Measure (X × ℝ≥0)) [IsFiniteMeasure μ] (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    {A : Set X} (hA : MeasurableSet A) :
    sectionMeasure ((μ.prod F).map addSecond) A = sectionMeasure μ A ∗ F := by
  have hs : MeasurableSet (A ×ˢ (univ : Set ℝ≥0)) := hA.prod MeasurableSet.univ
  have hpre : addSecond ⁻¹' (A ×ˢ (univ : Set ℝ≥0)) = (A ×ˢ univ) ×ˢ (univ : Set ℝ≥0) := by
    ext x
    simp [addSecond]
  unfold sectionMeasure
  rw [Measure.restrict_map (measurable_addSecond X) hs, hpre, ← Measure.restrict_prod_eq_prod_univ,
    Measure.map_map measurable_snd (measurable_addSecond X), Measure.conv]
  have heq : (((μ.restrict (A ×ˢ univ)).map Prod.snd).prod F) =
      (((μ.restrict (A ×ˢ univ)).prod F).map (Prod.map Prod.snd id)) := by
    simpa only [Measure.map_id] using
      Measure.map_prod_map (μ.restrict (A ×ˢ univ)) F measurable_snd measurable_id
  rw [heq, Measure.map_map (by fun_prop) (measurable_snd.prodMap measurable_id)]
  rfl

private theorem recover_starts (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hF : ∀ δ : ℝ≥0, 0 < δ → F (Iic δ) ≠ 0) {X : Type*} [MeasurableSpace X]
    (μ ν : Measure (X × ℝ≥0)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (H : ℝ≥0) (h : ((μ.prod F).map addSecond).restrict (univ ×ˢ Iio H) =
      ((ν.prod F).map addSecond).restrict (univ ×ˢ Iio H)) :
    μ.restrict (univ ×ˢ Iio H) = ν.restrict (univ ×ˢ Iio H) := by
  apply Measure.ext_prod
  intro A B hA hB
  have hconv : (sectionMeasure μ A ∗ F).restrict (Iio H) =
      (sectionMeasure ν A ∗ F).restrict (Iio H) := by
    rw [← sectionMeasure_convolve μ F hA, ← sectionMeasure_convolve ν F hA]
    ext1 C hC
    simp only [Measure.restrict_apply hC, sectionMeasure_apply _ _ (hC.inter measurableSet_Iio)]
    have hx := congrArg (fun ξ : Measure (X × ℝ≥0) => ξ (A ×ˢ C)) h
    simpa only [Measure.restrict_apply (hA.prod hC), prod_inter_prod, inter_univ] using hx
  have hrec := continuousLocalInversion (sectionMeasure μ A) (sectionMeasure ν A) F hF H hconv
  have hh := congrArg (fun ξ : Measure ℝ≥0 => ξ B) hrec
  simpa only [Measure.restrict_apply hB, sectionMeasure_apply _ _ (hB.inter measurableSet_Iio),
    Measure.restrict_apply (hA.prod hB), prod_inter_prod, inter_univ] using hh

private theorem prefix_output_of_cut (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    {n : ℕ} (μ : Measure (ContinuousBlock (n + 1))) [IsFiniteMeasure μ] (x : ℝ≥0) :
    let ξ := (μ.restrict (univ ×ˢ Iio x)).map Prod.fst
    (continuousOutput F ξ).restrict (continuousLast ⁻¹' Iio x) =
      ((continuousStarts F μ).restrict (univ ×ˢ Iio x)).map Prod.fst := by
  dsimp only
  unfold continuousOutput continuousStarts
  have hl : MeasurableSet (continuousLast ⁻¹' Iio x : Set (ContinuousBlock n)) :=
    measurable_continuousLast n measurableSet_Iio
  have houter : Measurable (fun v : ContinuousBlock (n + 1) × ContinuousBlock n =>
      continuousDeparture v.1.1 v.2) :=
    (measurable_continuousDeparture n).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hprod : (((μ.restrict (univ ×ˢ Iio x)).map Prod.fst).prod (continuousServices F n)) =
      (((μ.restrict (univ ×ˢ Iio x)).prod (continuousServices F n)).map (Prod.map Prod.fst id)) := by
    simpa only [Measure.map_id] using Measure.map_prod_map
      (μ.restrict (univ ×ˢ Iio x)) (continuousServices F n) measurable_fst measurable_id
  rw [hprod, Measure.map_map (measurable_continuousDeparture n) (measurable_fst.prodMap measurable_id)]
  have hcomp : Function.uncurry (@continuousDeparture n) ∘
      Prod.map (Prod.fst : ContinuousBlock (n + 1) → ContinuousBlock n) id =
      (fun v : ContinuousBlock (n + 1) × ContinuousBlock n => continuousDeparture v.1.1 v.2) := rfl
  rw [hcomp, Measure.restrict_map houter hl, Measure.restrict_prod_eq_prod_univ,
    Measure.restrict_restrict (houter hl),
    Measure.restrict_map (measurable_startMap n) (MeasurableSet.univ.prod measurableSet_Iio),
    Measure.map_map measurable_fst (measurable_startMap n)]
  congr 2
  ext v
  simp only [mem_inter_iff, mem_preimage, mem_prod, mem_univ, true_and, and_true, mem_Iio,
    max_lt_iff]
  exact and_comm

private theorem ordered_prefix_of_cut {n : ℕ} {μ : Measure (ContinuousBlock (n + 1))}
    (hμ : ∀ᵐ a ∂μ, continuousOrdered a) (x : ℝ≥0) :
    let ξ := (μ.restrict (univ ×ˢ Iio x)).map Prod.fst
    (∀ᵐ a ∂ξ, continuousOrdered a) ∧ ξ.restrict (continuousLast ⁻¹' Iio x) = ξ := by
  dsimp only
  have hμ' : ∀ᵐ a ∂(μ.restrict (univ ×ˢ Iio x)), continuousOrdered a :=
    ae_mono Measure.restrict_le_self hμ
  constructor
  · apply (ae_map_iff (p := @continuousOrdered n) measurable_fst.aemeasurable
      (measurableSet_continuousOrdered n)).mpr
    filter_upwards [hμ'] with a ha
    exact ha.1
  · apply Measure.restrict_eq_self_of_ae_mem
    apply (ae_map_iff (p := fun y : ContinuousBlock n => y ∈ continuousLast ⁻¹' Iio x)
      measurable_fst.aemeasurable (by
        simp only [ofPred_mem_eq]
        exact measurable_continuousLast n measurableSet_Iio)).mpr
    filter_upwards [hμ', ae_restrict_mem (MeasurableSet.univ.prod (measurableSet_Iio (a := x)))]
      with a ha hax
    exact ha.2.trans_lt hax.2

private theorem measure_eq_of_Iio {μ ν : Measure ℝ≥0} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ x, μ (Iio x) = ν (Iio x)) : μ = ν := by
  apply Measure.ext_of_Iic
  intro x
  let e (n : ℕ) : ℝ≥0 := x + 1 / ((n : ℝ≥0) + 1)
  have heq : (⋂ n, Iio (e n)) = Iic x := by
    ext t
    constructor
    · intro ht
      by_contra htx
      have htx' : x < t := lt_of_not_ge htx
      have hgap : 0 < (t : ℝ) - x := sub_pos.mpr (by exact_mod_cast htx')
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / ((t : ℝ) - x))
      have hv := mem_iInter.mp ht n
      change (t : ℝ) < (e n : ℝ) at hv
      have hd : (1 : ℝ) / ((n : ℝ) + 1) < (t : ℝ) - x := by
        apply (div_lt_iff₀ (by positivity : 0 < (n : ℝ) + 1)).mpr
        have hh := (div_lt_iff₀ hgap).mp hn
        nlinarith
      have hecoe : (e n : ℝ) = (x : ℝ) + 1 / ((n : ℝ) + 1) := by
        dsimp [e]
        push_cast
        rfl
      rw [hecoe] at hv
      linarith
    · intro ht
      apply mem_iInter.mpr
      intro n
      have ht' : t ≤ x := ht
      exact ht'.trans_lt (lt_add_of_pos_right x
        (by positivity : (0 : ℝ≥0) < 1 / ((n : ℝ≥0) + 1)))
  have ha : Antitone (fun n => Iio (e n)) := by
    intro i j hij
    apply Iio_subset_Iio
    apply add_le_add le_rfl
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
  have hμ := tendsto_measure_iInter_atTop (μ := μ) (fun _ => measurableSet_Iio.nullMeasurableSet) ha
    ⟨0, measure_ne_top _ _⟩
  have hν := tendsto_measure_iInter_atTop (μ := ν) (fun _ => measurableSet_Iio.nullMeasurableSet) ha
    ⟨0, measure_ne_top _ _⟩
  rw [← heq]
  exact tendsto_nhds_unique (hμ.congr (fun n => h (e n))) hν

private theorem recover_arrivals_of_all_cuts {X : Type*} [MeasurableSpace X]
    {μ ν : Measure (X × ℝ≥0)} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (H : ℝ≥0)
    (h : ∀ x ≤ H,
      (μ.restrict (univ ×ˢ Iio x)).map Prod.fst = (ν.restrict (univ ×ˢ Iio x)).map Prod.fst) :
    μ.restrict (univ ×ˢ Iio H) = ν.restrict (univ ×ˢ Iio H) := by
  apply Measure.ext_prod
  intro A B hA hB
  let μ' := μ.restrict (univ ×ˢ Iio H)
  let ν' := ν.restrict (univ ×ˢ Iio H)
  have hsect : sectionMeasure μ' A = sectionMeasure ν' A := by
    apply measure_eq_of_Iio
    intro x
    let y := min x H
    have hy : Iio x ∩ Iio H = Iio y := Iio_inter_Iio
    have he := congrArg (fun ξ : Measure X => ξ A) (h y (min_le_right _ _))
    rw [Measure.map_apply measurable_fst hA, Measure.map_apply measurable_fst hA,
      Measure.restrict_apply (measurable_fst hA), Measure.restrict_apply (measurable_fst hA)] at he
    have hpre (z : ℝ≥0) : Prod.fst ⁻¹' A ∩ (univ ×ˢ Iio z) = A ×ˢ Iio z := by
      ext a
      simp
    rw [hpre] at he
    simp only [sectionMeasure_apply _ _ measurableSet_Iio, μ', ν',
      Measure.restrict_apply (hA.prod measurableSet_Iio), prod_inter_prod, inter_univ, hy]
    exact he
  have hB' := congrArg (fun ξ : Measure ℝ≥0 => ξ B) hsect
  simpa only [sectionMeasure_apply _ _ hB] using hB'

/-- Below any last-departure cutoff the law of the ordered arrival block is
uniquely determined below the corresponding last-arrival cutoff. -/
theorem continuousBlock_local_inversion (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hF : ∀ δ : ℝ≥0, 0 < δ → F (Iic δ) ≠ 0) {n : ℕ}
    (μ ν : Measure (ContinuousBlock n)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ᵐ a ∂μ, continuousOrdered a) (hν : ∀ᵐ a ∂ν, continuousOrdered a)
    (H : ℝ≥0) (h : (continuousOutput F μ).restrict (continuousLast ⁻¹' Iio H) =
      (continuousOutput F ν).restrict (continuousLast ⁻¹' Iio H)) :
    μ.restrict (continuousLast ⁻¹' Iio H) = ν.restrict (continuousLast ⁻¹' Iio H) := by
  induction n generalizing H with
  | zero =>
    have hident (ξ : Measure (ContinuousBlock 0)) : continuousOutput F ξ = ξ := by
      ext1 A hA
      rw [continuousOutput, Measure.map_apply (measurable_continuousDeparture 0) hA]
      have hpre : Function.uncurry (@continuousDeparture 0) ⁻¹' A =
          A ×ˢ (univ : Set (ContinuousBlock 0)) := by
        ext ⟨⟨⟩, ⟨⟩⟩
        simp [continuousDeparture, Function.uncurry]
      rw [hpre, Measure.prod_prod, show continuousServices F 0 univ = 1 from
        measure_univ (μ := Measure.dirac ()), mul_one]
    simpa only [hident] using h
  | succ n ih =>
    have hset : (@continuousLast (n + 1)) ⁻¹' Iio H =
        (univ : Set (ContinuousBlock n)) ×ˢ Iio H := by
      ext v
      simp [continuousLast, Set.mem_prod]
    rw [hset, continuousOutput_succ, continuousOutput_succ] at h
    have hstarts := recover_starts F hF (continuousStarts F μ) (continuousStarts F ν) H h
    rw [hset]
    apply recover_arrivals_of_all_cuts H
    intro x hx
    let μ' := (μ.restrict (univ ×ˢ Iio x)).map Prod.fst
    let ν' := (ν.restrict (univ ×ˢ Iio x)).map Prod.fst
    obtain ⟨hμ', hcutμ⟩ := ordered_prefix_of_cut hμ x
    obtain ⟨hν', hcutν⟩ := ordered_prefix_of_cut hν x
    have htruncated : (continuousStarts F μ).restrict (univ ×ˢ Iio x) =
        (continuousStarts F ν).restrict (univ ×ˢ Iio x) :=
      Measure.restrict_congr_mono (prod_mono_right (Iio_subset_Iio hx)) hstarts
    have he := ih μ' ν' hμ' hν' x (by
      rw [prefix_output_of_cut F μ x, prefix_output_of_cut F ν x, htruncated])
    rw [hcutμ, hcutν] at he
    exact he

/-- The entire ordered arrival law is identified by its departure law. -/
theorem continuousBlock_injective (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hF : ∀ δ : ℝ≥0, 0 < δ → F (Iic δ) ≠ 0) {n : ℕ}
    (μ ν : Measure (ContinuousBlock n)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ᵐ a ∂μ, continuousOrdered a) (hν : ∀ᵐ a ∂ν, continuousOrdered a)
    (h : continuousOutput F μ = continuousOutput F ν) : μ = ν := by
  have hall : (⋃ k : ℕ, continuousLast ⁻¹' Iio (k : ℝ≥0)) = (univ : Set (ContinuousBlock n)) := by
    ext a
    simp only [mem_iUnion, mem_preimage, mem_Iio, mem_univ, iff_true]
    exact exists_nat_gt (continuousLast a)
  have hcut := (Measure.restrict_iUnion_congr (μ := μ) (ν := ν) (s := fun k : ℕ =>
    continuousLast ⁻¹' Iio (k : ℝ≥0))).mpr (fun k =>
      continuousBlock_local_inversion F hF μ ν hμ hν k (by rw [h]))
  simpa only [hall, Measure.restrict_univ] using hcut

end FifoFeedback
