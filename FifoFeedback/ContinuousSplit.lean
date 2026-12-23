module

public import FifoFeedback.MapProbability

public import FifoFeedback.ContinuousCuts

@[expose] public section


/-! # Splitting continuous FIFO blocks at a packet boundary -/

namespace FifoFeedback

open MeasureTheory Set
open scoped NNReal

/-- Split a timestamp vector into its first `k` and last `n` coordinates. -/
def continuousSplit (k : ℕ) : (n : ℕ) → ContinuousBlock (k + n) →
    ContinuousBlock k × ContinuousBlock n
  | 0, a => (a, ())
  | n + 1, a => ((continuousSplit k n a.1).1, (continuousSplit k n a.1).2, a.2)

@[fun_prop]
theorem measurable_continuousSplit (k n : ℕ) : Measurable (continuousSplit k n) := by
  induction n with
  | zero => exact measurable_id.prodMk measurable_const
  | succ n ih =>
    have hm := ih.comp (measurable_fst :
      Measurable (Prod.fst : ContinuousBlock (k + n) × ℝ≥0 → ContinuousBlock (k + n)))
    exact (measurable_fst.comp hm).prodMk ((measurable_snd.comp hm).prodMk measurable_snd)

theorem continuousOrdered_split {k n : ℕ} {a : ContinuousBlock (k + n)}
    (ha : continuousOrdered a) :
    continuousOrdered (continuousSplit k n a).1 ∧
      continuousOrdered (continuousSplit k n a).2 := by
  induction n with
  | zero => exact ⟨ha, trivial⟩
  | succ n ih =>
    obtain ⟨hp, hs⟩ := ih ha.1
    refine ⟨hp, hs, ?_⟩
    cases n with
    | zero => exact zero_le
    | succ n => exact ha.2

theorem continuousServices_split (F : Measure ℝ≥0) [IsProbabilityMeasure F] (k n : ℕ) :
    (continuousServices F (k + n)).map (continuousSplit k n) =
      (continuousServices F k).prod (continuousServices F n) := by
  induction n with
  | zero =>
    change (continuousServices F k).map (fun a => (a, ())) =
      (continuousServices F k).prod (Measure.dirac ())
    rw [Measure.prod_dirac]
  | succ n ih =>
    have h₁ := continuousServices_isProbabilityMeasure F k
    have h₂ := continuousServices_isProbabilityMeasure F n
    have h₃ := continuousServices_isProbabilityMeasure F (k + n)
    change ((continuousServices F (k + n)).prod F).map (continuousSplit k (n + 1)) =
      (continuousServices F k).prod ((continuousServices F n).prod F)
    rw [← Measure.prodAssoc_prod, ← ih]
    have hm := measurable_continuousSplit k n
    have h := Measure.map_prod_map (continuousServices F (k + n)) F hm measurable_id
    rw [Measure.map_id] at h
    rw [h, Measure.map_map (MeasurableEquiv.prodAssoc (α := ContinuousBlock k)
          (β := ContinuousBlock n) (γ := ℝ≥0)).measurable (hm.prodMap measurable_id)]
    rfl

theorem continuousDeparture_split {k n : ℕ} (a s : ContinuousBlock (k + n)) :
    let z := continuousSplit k n a
    let w := continuousSplit k n s
    let d := continuousDeparture z.1 w.1
    continuousSplit k n (continuousDeparture a s) =
      (d, continuousDepartureFrom (continuousLast d) z.2 w.2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let d := continuousDeparture (continuousSplit k n a.1).1 (continuousSplit k n s.1).1
    have h : continuousSplit k n (continuousDeparture a.1 s.1) =
        (d, continuousDepartureFrom (continuousLast d)
          (continuousSplit k n a.1).2 (continuousSplit k n s.1).2) := ih a.1 s.1
    simp only [continuousSplit, continuousDeparture]
    rw [h]
    cases n with
    | zero => rfl
    | succ n =>
      have he : continuousLast (continuousDeparture a.1 s.1) =
          continuousLast (continuousSplit k (n + 1) (continuousDeparture a.1 s.1)).2 := rfl
      rw [he, h]
      rfl

/-- Reset the suffix clock to the last departure of the prefix. -/
def continuousCut (k n : ℕ) (d : ContinuousBlock (k + n)) :
    ContinuousBlock k × ContinuousBlock n :=
  let z := continuousSplit k n d
  (z.1, continuousShift z.2 (continuousLast z.1))

@[fun_prop]
theorem measurable_continuousCut (k n : ℕ) : Measurable (continuousCut k n) := by
  have hm := measurable_continuousSplit k n
  have hp := measurable_fst.comp hm
  exact hp.prodMk ((measurable_continuousShift n).comp
    ((measurable_snd.comp hm).prodMk ((measurable_continuousLast k).comp hp)))

theorem continuousOutput_split_prefix (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (k n : ℕ) (μ : Measure (ContinuousBlock (k + n))) [IsFiniteMeasure μ] :
    (continuousOutput F μ).map (Prod.fst ∘ continuousSplit k n) =
      continuousOutput F (μ.map (Prod.fst ∘ continuousSplit k n)) := by
  induction n with
  | zero => simp [continuousSplit, Function.comp_def, Measure.map_id']
  | succ n ih =>
    have hm : Measurable (Prod.fst ∘ continuousSplit k n) :=
      measurable_fst.comp (measurable_continuousSplit k n)
    have h : Prod.fst ∘ continuousSplit k (n + 1) =
        (Prod.fst ∘ continuousSplit k n) ∘ Prod.fst := rfl
    rw [h, ← Measure.map_map hm measurable_fst, continuousOutput_prefix F,
      ih (μ.map Prod.fst), Measure.map_map hm measurable_fst]

theorem continuousOrdered_split_prefix (k n : ℕ) {μ : Measure (ContinuousBlock (k + n))}
    (hμ : ∀ᵐ a ∂μ, continuousOrdered a) :
    ∀ᵐ a ∂(μ.map (Prod.fst ∘ continuousSplit k n)), continuousOrdered a := by
  have hm := measurable_fst.comp (measurable_continuousSplit k n)
  apply (ae_map_iff (p := @continuousOrdered k) hm.aemeasurable
    (measurableSet_continuousOrdered k)).mpr
  exact hμ.mono fun _ ha => (continuousOrdered_split ha).1

theorem continuousOutput_isProbabilityMeasure (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    {n : ℕ} (μ : Measure (ContinuousBlock n)) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (continuousOutput F μ) :=
  FifoFeedback.probability_map (measurable_continuousDeparture n).aemeasurable

def cutArrival (k n : ℕ) (z : (ContinuousBlock k × ContinuousBlock n) × ContinuousBlock k) :
    ContinuousBlock n :=
  continuousShift z.1.2 (continuousLast (continuousDeparture z.1.1 z.2))

private theorem measurable_cutArrival (k n : ℕ) : Measurable (cutArrival k n) := by
  have hd : Measurable (fun z : (ContinuousBlock k × ContinuousBlock n) × ContinuousBlock k =>
      continuousDeparture z.1.1 z.2) := (measurable_continuousDeparture k).comp
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  exact (measurable_continuousShift n).comp
    ((measurable_snd.comp measurable_fst).prodMk ((measurable_continuousLast k).comp hd))

/-- The joint law of the prefix departures and shifted suffix arrivals. -/
noncomputable def continuousCutArrivalLaw (F : Measure ℝ≥0) (k n : ℕ)
    (μ : Measure (ContinuousBlock (k + n))) : Measure (ContinuousBlock k × ContinuousBlock n) :=
  ((μ.map (continuousSplit k n)).prod (continuousServices F k)).map fun z =>
    (continuousDeparture z.1.1 z.2, cutArrival k n z)

theorem measurable_markedCut (k n : ℕ) :
    Measurable (fun z : (ContinuousBlock k × ContinuousBlock n) × ContinuousBlock k =>
      (continuousDeparture z.1.1 z.2, cutArrival k n z)) :=
  ((measurable_continuousDeparture k).comp
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
    (measurable_cutArrival k n)

theorem continuousCutArrivalLaw_ordered (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (k n : ℕ) {μ : Measure (ContinuousBlock (k + n))}
    (hμ : ∀ᵐ a ∂μ, continuousOrdered a) :
    ∀ᵐ z ∂(continuousCutArrivalLaw F k n μ), continuousOrdered z.2 := by
  have hs : ∀ᵐ z ∂(μ.map (continuousSplit k n)), continuousOrdered z.2 := by
    rw [ae_map_iff (p := fun z : ContinuousBlock k × ContinuousBlock n => continuousOrdered z.2)
      (measurable_continuousSplit k n).aemeasurable
      (measurable_snd (measurableSet_continuousOrdered n))]
    exact hμ.mono fun _ ha => (continuousOrdered_split ha).2
  unfold continuousCutArrivalLaw
  have hq := continuousServices_isProbabilityMeasure F k
  rw [ae_map_iff (p := fun z : ContinuousBlock k × ContinuousBlock n => continuousOrdered z.2)
    (measurable_markedCut k n).aemeasurable (measurable_snd (measurableSet_continuousOrdered n))]
  apply (Measure.ae_prod_iff_ae_ae
    ((measurable_cutArrival k n) (measurableSet_continuousOrdered n))).mpr
  exact hs.mono fun _ hz => ae_of_all _ fun _ => continuousOrdered_shift hz _

theorem continuousCutArrivalLaw_isProbabilityMeasure (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (k n : ℕ) (μ : Measure (ContinuousBlock (k + n))) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (continuousCutArrivalLaw F k n μ) := by
  have hp : IsProbabilityMeasure (μ.map (continuousSplit k n)) :=
    FifoFeedback.probability_map (measurable_continuousSplit k n).aemeasurable
  have hFk := continuousServices_isProbabilityMeasure F k
  unfold continuousCutArrivalLaw
  exact FifoFeedback.probability_map (measurable_markedCut k n).aemeasurable

/-- Preserve a mark independent of the future services when running a block. -/
noncomputable def continuousMarkedOutput {X : Type*} [MeasurableSpace X] (F : Measure ℝ≥0)
    {n : ℕ} (J : Measure (X × ContinuousBlock n)) : Measure (X × ContinuousBlock n) :=
  (J.prod (continuousServices F n)).map fun x => (x.1.1, continuousDeparture x.1.2 x.2)

private theorem measurable_markedDeparture (X : Type*) [MeasurableSpace X] (n : ℕ) :
    Measurable (fun x : (X × ContinuousBlock n) × ContinuousBlock n =>
      (x.1.1, continuousDeparture x.1.2 x.2)) :=
  (measurable_fst.comp measurable_fst).prodMk
    ((measurable_continuousDeparture n).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))

theorem continuousOutput_cut_marked (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (k n : ℕ) (μ : Measure (ContinuousBlock (k + n))) [IsFiniteMeasure μ] :
    (continuousOutput F μ).map (continuousCut k n) =
      continuousMarkedOutput F (continuousCutArrivalLaw F k n μ) := by
  let μsplit := μ.map (continuousSplit k n)
  have hFk := continuousServices_isProbabilityMeasure F k
  have hFn := continuousServices_isProbabilityMeasure F n
  have hFkn := continuousServices_isProbabilityMeasure F (k + n)
  rw [continuousOutput, Measure.map_map (measurable_continuousCut k n)
    (measurable_continuousDeparture (k + n)), continuousMarkedOutput, continuousCutArrivalLaw]
  have hprod := Measure.map_prod_map (μsplit.prod (continuousServices F k))
    (continuousServices F n) (measurable_markedCut k n) measurable_id
  rw [Measure.map_id] at hprod
  change _ = (((μsplit.prod (continuousServices F k)).map _).prod _).map _
  rw [hprod, Measure.map_map (measurable_markedDeparture _ n)
    ((measurable_markedCut k n).prodMap measurable_id)]
  let assoc := MeasurableEquiv.prodAssoc (α := ContinuousBlock k × ContinuousBlock n)
    (β := ContinuousBlock k) (γ := ContinuousBlock n)
  have hsplit : (((μsplit.prod (continuousServices F k)).prod (continuousServices F n)).map assoc) =
      (μ.prod (continuousServices F (k + n))).map
        (Prod.map (continuousSplit k n) (continuousSplit k n)) := by
    rw [Measure.prodAssoc_prod, ← continuousServices_split F k n]
    exact Measure.map_prod_map μ (continuousServices F (k + n))
      (measurable_continuousSplit k n) (measurable_continuousSplit k n)
  let finish (z : (ContinuousBlock k × ContinuousBlock n) × (ContinuousBlock k × ContinuousBlock n)) :=
    (continuousDeparture z.1.1 z.2.1, continuousDeparture (cutArrival k n (z.1, z.2.1)) z.2.2)
  have hfinish : Measurable finish := (measurable_markedDeparture _ n).comp
    (((measurable_markedCut k n).prodMap measurable_id).comp assoc.symm.measurable)
  have hh := congrArg (Measure.map finish) hsplit
  rw [Measure.map_map hfinish assoc.measurable,
    Measure.map_map hfinish ((measurable_continuousSplit k n).prodMap (measurable_continuousSplit k n))] at hh
  have hleft : finish ∘ assoc = (fun x : (ContinuousBlock k × ContinuousBlock n) × ContinuousBlock n =>
      (x.1.1, continuousDeparture x.1.2 x.2)) ∘
        Prod.map (fun z => (continuousDeparture z.1.1 z.2, cutArrival k n z)) id := rfl
  rw [hleft] at hh
  rw [hh]
  congr 1
  funext z
  change continuousCut k n (continuousDeparture z.1 z.2) =
    finish (continuousSplit k n z.1, continuousSplit k n z.2)
  unfold continuousCut finish cutArrival
  rw [continuousDeparture_split]
  exact Prod.ext rfl (continuousDepartureFrom_shift _ _ _)

theorem continuousMarkedOutput_snd {X : Type*} [MeasurableSpace X] (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] {n : ℕ} (J : Measure (X × ContinuousBlock n)) [IsFiniteMeasure J] :
    (continuousMarkedOutput F J).map Prod.snd = continuousOutput F (J.map Prod.snd) := by
  unfold continuousMarkedOutput continuousOutput
  rw [Measure.map_map measurable_snd (measurable_markedDeparture X n)]
  have hp := Measure.map_prod_map J (continuousServices F n) measurable_snd measurable_id
  rw [Measure.map_id] at hp
  rw [hp, Measure.map_map (measurable_continuousDeparture n) (measurable_snd.prodMap measurable_id)]
  rfl

theorem continuousMarkedOutput_prod {X : Type*} [MeasurableSpace X]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] {n : ℕ}
    (ω : Measure X) [IsFiniteMeasure ω] (μ : Measure (ContinuousBlock n)) [IsFiniteMeasure μ] :
    continuousMarkedOutput F (ω.prod μ) = ω.prod (continuousOutput F μ) := by
  unfold continuousMarkedOutput continuousOutput
  have h := Measure.map_prod_map ω (μ.prod (continuousServices F n)) measurable_id
    (measurable_continuousDeparture n)
  rw [Measure.map_id] at h
  rw [h, ← Measure.prodAssoc_prod, Measure.map_map
    (measurable_id.prodMap (measurable_continuousDeparture n)) MeasurableEquiv.prodAssoc.measurable]
  rfl

/-- A finite measure of ordered inputs can be recovered together with any
measurable mark carried through the queue. -/
theorem continuousMarkedOutput_injective {X : Type*} [MeasurableSpace X]
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hF : ∀ δ : ℝ≥0, 0 < δ → F (Iic δ) ≠ 0)
    {n : ℕ} (J K : Measure (X × ContinuousBlock n)) [IsFiniteMeasure J] [IsFiniteMeasure K]
    (hJ : ∀ᵐ x ∂J, continuousOrdered x.2) (hK : ∀ᵐ x ∂K, continuousOrdered x.2)
    (h : continuousMarkedOutput F J = continuousMarkedOutput F K) : J = K := by
  have section_out (L : Measure (X × ContinuousBlock n)) [IsFiniteMeasure L]
      (A : Set X) (hA : MeasurableSet A) :
      ((continuousMarkedOutput F L).restrict (A ×ˢ univ)).map Prod.snd =
        continuousOutput F ((L.restrict (A ×ˢ univ)).map Prod.snd) := by
    unfold continuousMarkedOutput continuousOutput
    rw [Measure.restrict_map (measurable_markedDeparture X n) (hA.prod MeasurableSet.univ)]
    have he : (fun x : (X × ContinuousBlock n) × ContinuousBlock n =>
        (x.1.1, continuousDeparture x.1.2 x.2)) ⁻¹' (A ×ˢ univ) = (A ×ˢ univ) ×ˢ univ := by
      ext x
      simp
    rw [he, ← Measure.restrict_prod_eq_prod_univ,
      Measure.map_map measurable_snd (measurable_markedDeparture X n)]
    have hp := Measure.map_prod_map (L.restrict (A ×ˢ univ)) (continuousServices F n)
      measurable_snd measurable_id
    rw [Measure.map_id] at hp
    rw [hp, Measure.map_map (measurable_continuousDeparture n) (measurable_snd.prodMap measurable_id)]
    rfl
  have ordered_section (L : Measure (X × ContinuousBlock n))
      (hL : ∀ᵐ x ∂L, @continuousOrdered n x.2) (A : Set X) :
      ∀ᵐ a ∂((L.restrict (A ×ˢ univ)).map Prod.snd), continuousOrdered a := by
    apply (ae_map_iff (p := @continuousOrdered n) measurable_snd.aemeasurable
      (measurableSet_continuousOrdered n)).mpr
    exact ae_mono Measure.restrict_le_self hL
  apply Measure.ext_prod
  intro A B hA hB
  have heq := continuousBlock_injective F hF ((J.restrict (A ×ˢ univ)).map Prod.snd)
    ((K.restrict (A ×ˢ univ)).map Prod.snd) (ordered_section J hJ A) (ordered_section K hK A)
    (by rw [← section_out J A hA, h, section_out K A hA])
  have happ (L : Measure (X × ContinuousBlock n)) :
      ((L.restrict (A ×ˢ univ)).map Prod.snd) B = L (A ×ˢ B) := by
    rw [Measure.map_apply measurable_snd hB, Measure.restrict_apply (measurable_snd hB)]
    congr 1
    ext x
    simp [and_comm]
  simpa only [happ] using congrArg (fun ξ : Measure (ContinuousBlock n) => ξ B) heq

/-- The suffix observed from a departure boundary has an empty-start
realization. Its shifted arrivals depend only on the arrivals and past services. -/
theorem continuousOutput_cut_realizable (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (k n : ℕ) (μ : Measure (ContinuousBlock (k + n))) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ a ∂μ, continuousOrdered a) :
    ∃ α : Measure (ContinuousBlock n), IsProbabilityMeasure α ∧
      (∀ᵐ a ∂α, continuousOrdered a) ∧
      (continuousOutput F μ).map (Prod.snd ∘ continuousCut k n) = continuousOutput F α := by
  let J := continuousCutArrivalLaw F k n μ
  have hJ : IsProbabilityMeasure J := continuousCutArrivalLaw_isProbabilityMeasure F k n μ
  refine ⟨J.map Prod.snd, FifoFeedback.probability_map measurable_snd.aemeasurable, ?_, ?_⟩
  · exact (ae_map_iff (p := @continuousOrdered n) measurable_snd.aemeasurable
      (measurableSet_continuousOrdered n)).mpr (continuousCutArrivalLaw_ordered F k n hμ)
  · rw [← Measure.map_map measurable_snd (measurable_continuousCut k n),
      continuousOutput_cut_marked, continuousMarkedOutput_snd]

end FifoFeedback
