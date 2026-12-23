module

public import FifoFeedback.MapProbability

public import FifoFeedback.ContinuousFullCoding
public import FifoFeedback.ContinuousExponentialQueue

@[expose] public section


/-! # A product-preserving exponential queue update -/

namespace FifoFeedback

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

/-- From an interarrival duration, the previous sojourn, and a fresh service,
return the next interdeparture duration and sojourn. -/
def continuousQueueUpdate (z : (ℝ≥0 × ℝ≥0) × ℝ≥0) : ℝ≥0 × ℝ≥0 :=
  (z.2 + (z.1.1 - z.1.2), z.2 + (z.1.2 - z.1.1))

theorem measurable_continuousQueueUpdate : Measurable continuousQueueUpdate :=
  (measurable_snd.add
    ((measurable_fst.comp measurable_fst).sub (measurable_snd.comp measurable_fst))).prodMk
    (measurable_snd.add
      ((measurable_snd.comp measurable_fst).sub (measurable_fst.comp measurable_fst)))

private theorem continuousQueueUpdate_preserves_le (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    let P := ((continuousExponential a).prod (continuousExponential b)).restrict
      {z : ℝ≥0 × ℝ≥0 | z.1 ≤ z.2}
    ((P.prod (continuousExponential (a + b))).map continuousQueueUpdate) = P := by
  let X := continuousExponential a
  let Y := continuousExponential b
  let F := continuousExponential (a + b)
  letI : IsProbabilityMeasure X := continuousExponential_isProbabilityMeasure a ha
  letI : IsProbabilityMeasure Y := continuousExponential_isProbabilityMeasure b hb
  letI : IsProbabilityMeasure F := continuousExponential_isProbabilityMeasure (a + b) (add_pos ha hb)
  let A : Set (ℝ≥0 × ℝ≥0) := {z | z.1 ≤ z.2}
  let P := (X.prod Y).restrict A
  let c := ENNReal.ofReal (a / (a + b))
  let g (z : ℝ≥0 × ℝ≥0) := z.2 - z.1
  let f (z : ℝ≥0 × ℝ≥0) := (z.1, g z)
  let h (z : ℝ≥0 × ℝ≥0) := (z.1, z.1 + z.2)
  have hA : MeasurableSet A := measurableSet_le measurable_fst measurable_snd
  have hg : Measurable g := measurable_snd.sub measurable_fst
  have hf : Measurable f := measurable_fst.prodMk hg
  have hh : Measurable h := measurable_fst.prodMk (measurable_fst.add measurable_snd)
  have he : P.map f = c • F.prod Y := continuousExponential_race a b ha hb
  have hP : (c • F.prod Y).map h = P := by
    rw [← he, Measure.map_map hh hf]
    have hcon : h ∘ f =ᵐ[P] id := by
      filter_upwards [ae_restrict_mem (μ := X.prod Y) hA] with z hz
      exact Prod.ext rfl (add_tsub_cancel_of_le (show z.1 ≤ z.2 from hz))
    exact (Measure.map_congr hcon).trans Measure.map_id
  have hrem : P.map g = c • Y := by
    have hEq := congrArg (fun M : Measure (ℝ≥0 × ℝ≥0) => M.map Prod.snd) he
    rw [Measure.map_map measurable_snd hf, Measure.map_smul _ measurable_snd.aemeasurable, Measure.map_snd_prod,
      measure_univ, one_smul] at hEq
    exact hEq
  have hm : (P.prod F).map continuousQueueUpdate =
      (P.prod F).map (fun z => (z.2, z.2 + g z.1)) := by
    apply Measure.map_congr
    have h' : ∀ᵐ z ∂P, z ∈ A := ae_restrict_mem hA
    rw [← (measurePreserving_fst (μ := P) (ν := F)).map_eq] at h'
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h'] with z hz
    unfold continuousQueueUpdate
    rw [tsub_eq_zero_of_le (show z.1.1 ≤ z.1.2 from hz), add_zero]
  have hprod := Measure.map_prod_map P F hg (measurable_id (α := ℝ≥0))
  rw [Measure.map_id, hrem, Measure.prod_smul_left] at hprod
  change (P.prod F).map continuousQueueUpdate = P
  rw [hm]
  conv_rhs => rw [← hP]
  calc
    _ = ((P.prod F).map (Prod.map g id)).map (h ∘ Prod.swap) := by
      rw [Measure.map_map (hh.comp measurable_swap) (hg.prodMap measurable_id)]
      rfl
    _ = _ := by
      rw [← Measure.map_map hh measurable_swap, ← hprod, Measure.map_smul _ measurable_swap.aemeasurable, Measure.prod_swap]

private theorem restrict_order_le_eq_lt (P Q : Measure ℝ≥0)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [NullSingletonClass Q] :
    (P.prod Q).restrict {z : ℝ≥0 × ℝ≥0 | z.1 ≤ z.2} =
      (P.prod Q).restrict {z : ℝ≥0 × ℝ≥0 | z.1 < z.2} := by
  have hd : (P.prod Q) {z : ℝ≥0 × ℝ≥0 | z.1 = z.2} = 0 := by
    rw [Measure.prod_apply (measurableSet_eq_fun measurable_fst measurable_snd)]
    have he (x : ℝ≥0) : (Prod.mk x) ⁻¹' {z : ℝ≥0 × ℝ≥0 | z.1 = z.2} = {x} := by
      ext t
      simp [eq_comm]
    simp_rw [he, measure_singleton, lintegral_zero]
  apply Measure.restrict_congr_set
  have he : ∀ᵐ z ∂P.prod Q, z.1 ≠ z.2 := by
    simpa only [ae_iff, not_not] using hd
  filter_upwards [he] with z hz
  exact propext ⟨fun h => lt_of_le_of_ne h hz, le_of_lt⟩

theorem continuousQueueUpdate_exponential (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    let P := (continuousExponential a).prod (continuousExponential b)
    (P.prod (continuousExponential (a + b))).map continuousQueueUpdate = P := by
  let X := continuousExponential a
  let Y := continuousExponential b
  let F := continuousExponential (a + b)
  letI : IsProbabilityMeasure X := continuousExponential_isProbabilityMeasure a ha
  letI : IsProbabilityMeasure Y := continuousExponential_isProbabilityMeasure b hb
  letI : IsProbabilityMeasure F := continuousExponential_isProbabilityMeasure (a + b) (add_pos ha hb)
  letI : NullSingletonClass X := continuousExponential_noAtoms a
  let A : Set (ℝ≥0 × ℝ≥0) := {z | z.1 ≤ z.2}
  let P := X.prod Y
  let D := (Y.prod X).restrict A
  have hA : MeasurableSet A := measurableSet_le measurable_fst measurable_snd
  have hleft := continuousQueueUpdate_preserves_le a b ha hb
  have hright := continuousQueueUpdate_preserves_le b a hb ha
  rw [add_comm b a] at hright
  have hswap : D.map Prod.swap = P.restrict Aᶜ := by
    have hre := restrict_order_le_eq_lt Y X
    change (Y.prod X).restrict A = _ at hre
    dsimp only [D]
    rw [hre]
    have hpre : Prod.swap ⁻¹' Aᶜ = {z : ℝ≥0 × ℝ≥0 | z.1 < z.2} := by
      ext z
      simp [A, not_le]
    rw [← hpre, ← Measure.restrict_map measurable_swap hA.compl, Measure.prod_swap]
  have hP : P = P.restrict A + P.restrict Aᶜ := (Measure.restrict_add_restrict_compl hA).symm
  change (P.prod F).map continuousQueueUpdate = P
  conv_lhs => rw [hP, Measure.add_prod, Measure.map_add _ _ measurable_continuousQueueUpdate]
  rw [show ((P.restrict A).prod F).map continuousQueueUpdate = P.restrict A from hleft, ← hswap]
  have hprod := Measure.map_prod_map D F (measurable_swap :
    Measurable (Prod.swap : ℝ≥0 × ℝ≥0 → ℝ≥0 × ℝ≥0)) (measurable_id (α := ℝ≥0))
  rw [Measure.map_id] at hprod
  rw [hprod, Measure.map_map measurable_continuousQueueUpdate (measurable_swap.prodMap measurable_id)]
  have he : continuousQueueUpdate ∘ Prod.map Prod.swap id = Prod.swap ∘ continuousQueueUpdate := rfl
  rw [he, ← Measure.map_map measurable_swap measurable_continuousQueueUpdate,
    show (D.prod F).map continuousQueueUpdate = D from hright, hswap, ← hP]


def continuousBurkeBlock (b : ℝ≥0) :
    {n : ℕ} → ContinuousBlock n → ContinuousBlock n → ContinuousBlock n × ℝ≥0
  | 0, _, _ => ((), b)
  | _ + 1, x, s =>
    let p := continuousBurkeBlock b x.1 s.1
    let u := continuousQueueUpdate ((x.2, p.2), s.2)
    ((p.1, u.1), u.2)

theorem measurable_continuousBurkeBlock (n : ℕ) :
    Measurable (fun z : (ℝ≥0 × ContinuousBlock n) × ContinuousBlock n =>
      continuousBurkeBlock z.1.1 z.1.2 z.2) := by
  induction n with
  | zero => exact measurable_const.prodMk (measurable_fst.comp measurable_fst)
  | succ n ih =>
    have hm : Measurable (fun z : (ℝ≥0 × ContinuousBlock (n + 1)) × ContinuousBlock (n + 1) =>
        continuousBurkeBlock z.1.1 z.1.2.1 z.2.1) := ih.comp
      (((measurable_fst.comp measurable_fst).prodMk
        (measurable_fst.comp (measurable_snd.comp measurable_fst))).prodMk
          (measurable_fst.comp measurable_snd))
    have hu : Measurable (fun z : (ℝ≥0 × ContinuousBlock (n + 1)) × ContinuousBlock (n + 1) =>
        continuousQueueUpdate ((z.1.2.2, (continuousBurkeBlock z.1.1 z.1.2.1 z.2.1).2), z.2.2)) :=
      measurable_continuousQueueUpdate.comp
        (((measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk
          (measurable_snd.comp hm)).prodMk (measurable_snd.comp measurable_snd))
    exact ((measurable_fst.comp hm).prodMk (measurable_fst.comp hu)).prodMk (measurable_snd.comp hu)

theorem continuousBurkeBlock_path {n : ℕ} (b : ℝ≥0) (x s : ContinuousBlock n) :
    let d := continuousDeparture (continuousShift (continuousSums x) b) s
    let p := continuousBurkeBlock b x s
    d = continuousSums p.1 ∧
      b + continuousLast d = continuousLast (continuousSums x) + p.2 := by
  induction n with
  | zero => simp [continuousBurkeBlock, continuousLast]
  | succ n ih =>
    let A := continuousLast (continuousSums x.1)
    let d := continuousDeparture (continuousShift (continuousSums x.1) b) s.1
    let p := continuousBurkeBlock b x.1 s.1
    obtain ⟨hd, hp⟩ := ih x.1 s.1
    change d = _ at hd
    change b + continuousLast d = A + p.2 at hp
    let t := max (A + x.2 - b) (continuousLast d) + s.2
    let u := continuousQueueUpdate ((x.2, p.2), s.2)
    have ht : b + t = A + max x.2 p.2 + s.2 := by
      dsimp only [t]
      rw [show b + (max (A + x.2 - b) (continuousLast d) + s.2) =
        (max (A + x.2 - b) (continuousLast d) + b) + s.2 by ac_rfl,
        max_tsub_add_of_le, add_comm (continuousLast d) b, hp, ← max_add_add_left]
    have hu₁ : p.2 + u.1 = max x.2 p.2 + s.2 := by
      change p.2 + (s.2 + (x.2 - p.2)) = _
      rw [show p.2 + (s.2 + (x.2 - p.2)) = (x.2 - p.2) + p.2 + s.2 by ac_rfl,
        tsub_add_eq_max]
    have hu₂ : x.2 + u.2 = max x.2 p.2 + s.2 := by
      change x.2 + (s.2 + (p.2 - x.2)) = _
      rw [show x.2 + (s.2 + (p.2 - x.2)) = (p.2 - x.2) + x.2 + s.2 by ac_rfl,
        tsub_add_eq_max, max_comm]
    have hY : t = continuousLast d + u.1 := by
      apply add_left_cancel (a := b)
      rw [ht, ← add_assoc, hp, add_assoc A p.2, hu₁, add_assoc]
    change (d, t) = (continuousSums p.1, continuousLast (continuousSums p.1) + u.1) ∧
      b + t = (A + x.2) + u.2
    exact ⟨Prod.ext hd (by rw [hY, hd]), by rw [ht, add_assoc A x.2, hu₂, add_assoc]⟩

theorem continuousOrdered_sums {n : ℕ} (x : ContinuousBlock n) :
    continuousOrdered (continuousSums x) := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨ih x.1, le_self_add⟩

theorem continuousGaps_sums {n : ℕ} (x : ContinuousBlock n) :
    continuousGaps (continuousSums x) = x := by
  induction n with
  | zero => cases x; rfl
  | succ n ih =>
    change (continuousGaps (continuousSums x.1),
      continuousLast (continuousSums x.1) + x.2 - continuousLast (continuousSums x.1)) = x
    rw [ih, add_tsub_cancel_left]

private theorem continuousBurkeBlock_succ_law
    (U X S : Measure ℝ≥0) [IsProbabilityMeasure U] [IsProbabilityMeasure X] [IsProbabilityMeasure S]
    (n : ℕ) :
    let J (k : ℕ) := (U.prod (continuousServices X k)).prod (continuousServices S k)
    let φ (z : (ℝ≥0 × ContinuousBlock n) × ContinuousBlock n) := continuousBurkeBlock z.1.1 z.1.2 z.2
    let ψ (z : (ContinuousBlock n × ℝ≥0) × (ℝ≥0 × ℝ≥0)) :=
      let p := continuousQueueUpdate ((z.2.1, z.1.2), z.2.2)
      ((z.1.1, p.1), p.2)
    (J (n + 1)).map (fun z => continuousBurkeBlock z.1.1 z.1.2 z.2) =
      (((J n).map φ).prod (X.prod S)).map ψ := by
  let A := continuousServices X n
  let B := continuousServices S n
  let J := (U.prod A).prod B
  let i : ((ℝ≥0 × ContinuousBlock n) × ℝ≥0) × (ContinuousBlock n × ℝ≥0) ≃ᵐ
      (ℝ≥0 × ContinuousBlock (n + 1)) × ContinuousBlock (n + 1) :=
    MeasurableEquiv.prodCongr MeasurableEquiv.prodAssoc (MeasurableEquiv.refl _)
  have hpre := (measurePreserving_prodAssoc U A X).prod (MeasurePreserving.id (B.prod S))
  have hpre' : (((U.prod A).prod X).prod (B.prod S)).map i = (U.prod (A.prod X)).prod (B.prod S) :=
    hpre.map_eq
  let σ (z : ((ℝ≥0 × ContinuousBlock n) × ℝ≥0) × (ContinuousBlock n × ℝ≥0)) :=
    ((z.1.1, z.2.1), (z.1.2, z.2.2))
  have hσ := measurePreserving_shuffle (U.prod A) X B S
  let φ (z : (ℝ≥0 × ContinuousBlock n) × ContinuousBlock n) := continuousBurkeBlock z.1.1 z.1.2 z.2
  let ψ (z : (ContinuousBlock n × ℝ≥0) × (ℝ≥0 × ℝ≥0)) :=
    let p := continuousQueueUpdate ((z.2.1, z.1.2), z.2.2)
    ((z.1.1, p.1), p.2)
  have hφ : Measurable φ := measurable_continuousBurkeBlock n
  have hψ : Measurable ψ := by
    have hm : Measurable (fun z : (ContinuousBlock n × ℝ≥0) × (ℝ≥0 × ℝ≥0) =>
        continuousQueueUpdate ((z.2.1, z.1.2), z.2.2)) :=
      measurable_continuousQueueUpdate.comp
        (((measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp measurable_fst)).prodMk
          (measurable_snd.comp measurable_snd))
    exact (((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp hm)).prodMk
      (measurable_snd.comp hm))
  have hmap := Measure.map_prod_map J (X.prod S) hφ (measurable_id (α := ℝ≥0 × ℝ≥0))
  rw [Measure.map_id] at hmap
  change ((U.prod (A.prod X)).prod (B.prod S)).map _ = (((J.map φ).prod (X.prod S))).map ψ
  rw [← hpre', Measure.map_map (measurable_continuousBurkeBlock (n + 1)) i.measurable,
    hmap, ← hσ.map_eq, Measure.map_map (hφ.prodMap measurable_id) hσ.measurable,
    Measure.map_map hψ ((hφ.prodMap measurable_id).comp hσ.measurable)]
  rfl

private theorem continuousBurkeBlock_push_update
    {Y : Type*} [MeasurableSpace Y] (P : Measure Y) [IsProbabilityMeasure P]
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    let X := continuousExponential a
    let W := continuousExponential b
    let F := continuousExponential (a + b)
    (((P.prod W).prod (X.prod F)).map (fun z : (Y × ℝ≥0) × (ℝ≥0 × ℝ≥0) =>
      let t := continuousQueueUpdate ((z.2.1, z.1.2), z.2.2)
      ((z.1.1, t.1), t.2))) =
      (P.prod X).prod W := by
  let X := continuousExponential a
  let W := continuousExponential b
  let F := continuousExponential (a + b)
  letI : IsProbabilityMeasure X := continuousExponential_isProbabilityMeasure a ha
  letI : IsProbabilityMeasure W := continuousExponential_isProbabilityMeasure b hb
  letI : IsProbabilityMeasure F := continuousExponential_isProbabilityMeasure (a + b) (add_pos ha hb)
  let e : (Y × ℝ≥0) × (ℝ≥0 × ℝ≥0) → Y × ((ℝ≥0 × ℝ≥0) × ℝ≥0) :=
    fun z => (z.1.1, ((z.2.1, z.1.2), z.2.2))
  have h1 := measurePreserving_prodAssoc P W (X.prod F)
  have h2 := (MeasurePreserving.id P).prod (measurePreserving_inverse_equiv _
    (measurePreserving_prodAssoc W X F))
  have h3 := (MeasurePreserving.id P).prod
    ((Measure.measurePreserving_swap (μ := W) (ν := X)).prod (MeasurePreserving.id F))
  have hE : MeasurePreserving e ((P.prod W).prod (X.prod F)) (P.prod ((X.prod W).prod F)) :=
    h3.comp (h2.comp h1)
  let H := Prod.map (id : Y → Y) continuousQueueUpdate
  have hH : Measurable H := measurable_id.prodMap measurable_continuousQueueUpdate
  let f : Y × ℝ≥0 × ℝ≥0 ≃ᵐ (Y × ℝ≥0) × ℝ≥0 := MeasurableEquiv.prodAssoc.symm
  change (((P.prod W).prod (X.prod F)).map (f ∘ H ∘ e)) = _
  rw [← Measure.map_map f.measurable (hH.comp hE.measurable), ← Measure.map_map hH hE.measurable,
    hE.map_eq, ← Measure.map_prod_map _ _ (measurable_id (α := Y)) measurable_continuousQueueUpdate,
    Measure.map_id, continuousQueueUpdate_exponential a b ha hb]
  exact (measurePreserving_inverse_equiv _ (measurePreserving_prodAssoc P X W)).map_eq

theorem continuousBurkeBlock_law (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    let X := continuousExponential a
    let W := continuousExponential b
    let F := continuousExponential (a + b)
    ((W.prod (continuousServices X n)).prod (continuousServices F n)).map
      (fun z => continuousBurkeBlock z.1.1 z.1.2 z.2) =
      (continuousServices X n).prod W := by
  let X := continuousExponential a
  let W := continuousExponential b
  let F := continuousExponential (a + b)
  letI : IsProbabilityMeasure X := continuousExponential_isProbabilityMeasure a ha
  letI : IsProbabilityMeasure W := continuousExponential_isProbabilityMeasure b hb
  letI : IsProbabilityMeasure F := continuousExponential_isProbabilityMeasure (a + b) (add_pos ha hb)
  induction n with
  | zero =>
    have hmw : Measurable (fun b : ℝ≥0 => ((), b)) := measurable_const.prodMk measurable_id
    have h2 : ((W.prod (Measure.dirac ())).prod (Measure.dirac ())).map
        (fun z : (ℝ≥0 × Unit) × Unit => z.1.1) = W := by
      change ((W.prod (Measure.dirac ())).prod (Measure.dirac ())).map (Prod.fst ∘ Prod.fst) = _
      rw [← Measure.map_map measurable_fst measurable_fst]
      simp
    change ((W.prod (Measure.dirac ())).prod (Measure.dirac ())).map
      (fun z : (ℝ≥0 × Unit) × Unit => ((), z.1.1)) = (Measure.dirac ()).prod W
    have hm2 : Measurable (fun z : (ℝ≥0 × Unit) × Unit => z.1.1) :=
      measurable_fst.comp measurable_fst
    change ((W.prod (Measure.dirac ())).prod (Measure.dirac ())).map
      ((fun b : ℝ≥0 => ((), b)) ∘ (fun z : (ℝ≥0 × Unit) × Unit => z.1.1)) = _
    rw [← Measure.map_map hmw hm2, h2]
    ext A hA
    rw [Measure.map_apply hmw hA, Measure.prod_apply hA, lintegral_dirac' _ (measurable_measure_prodMk_left hA)]
  | succ n ih =>
    have hstep := continuousBurkeBlock_succ_law W X F n
    dsimp only at hstep ih ⊢
    rw [hstep, ih]
    exact continuousBurkeBlock_push_update (continuousServices X n) a b ha hb

/-- Exact product blocks in an empty exponential queue, obtained by
clipping the stationary interarrival sequence at the initial departure. -/
theorem continuousExponential_exact_blocks (r a : ℝ) (ha : 0 < a) (har : a < r) :
    ∀ n : ℕ, ∃ P : ProbabilityMeasure (ContinuousBlock n),
      (∀ᵐ x ∂(P : Measure (ContinuousBlock n)), continuousOrdered x) ∧
      continuousOutput (continuousExponential r) (P : Measure (ContinuousBlock n)) =
        continuousIidDepartures (continuousExponential a) n := by
  let b := r - a
  have hb : 0 < b := sub_pos.mpr har
  have hR : a + b = r := by dsimp [b]; ring
  let X := continuousExponential a
  let W := continuousExponential b
  let F := continuousExponential r
  letI : IsProbabilityMeasure X := continuousExponential_isProbabilityMeasure a ha
  letI : IsProbabilityMeasure W := continuousExponential_isProbabilityMeasure b hb
  letI : IsProbabilityMeasure F := continuousExponential_isProbabilityMeasure r (ha.trans har)
  intro n
  let φ (z : ℝ≥0 × ContinuousBlock n) := continuousShift (continuousSums z.2) z.1
  have hφ : Measurable φ := (measurable_continuousShift n).comp
    (((measurable_continuousSums n).comp measurable_snd).prodMk measurable_fst)
  let P := (W.prod (continuousServices X n)).map φ
  refine ⟨⟨P, FifoFeedback.probability_map hφ.aemeasurable⟩, ?_, ?_⟩
  · change ∀ᵐ x ∂P, continuousOrdered x
    rw [ae_map_iff hφ.aemeasurable (measurableSet_continuousOrdered n)]
    exact ae_of_all _ fun z => continuousOrdered_shift (continuousOrdered_sums z.2) z.1
  · change continuousOutput F P = continuousIidDepartures X n
    unfold continuousOutput continuousIidDepartures
    have hm := Measure.map_prod_map (W.prod (continuousServices X n)) (continuousServices F n) hφ
      (measurable_id (α := ContinuousBlock n))
    rw [Measure.map_id] at hm
    rw [show P = _ from rfl, hm, Measure.map_map (measurable_continuousDeparture n) (hφ.prodMap measurable_id)]
    have H := continuousBurkeBlock_law a b ha hb n
    rw [hR] at H
    have he (z : (ℝ≥0 × ContinuousBlock n) × ContinuousBlock n) :
        (Function.uncurry continuousDeparture ∘ Prod.map φ id) z =
          continuousSums (continuousBurkeBlock z.1.1 z.1.2 z.2).1 :=
      (continuousBurkeBlock_path z.1.1 z.1.2 z.2).1
    rw [funext he]
    have hpost : Measurable (fun p : ContinuousBlock n × ℝ≥0 => continuousSums p.1) :=
      (measurable_continuousSums n).comp measurable_fst
    have hpre : Measurable (fun z : (ℝ≥0 × ContinuousBlock n) × ContinuousBlock n =>
      continuousBurkeBlock z.1.1 z.1.2 z.2) := measurable_continuousBurkeBlock n
    change ((W.prod (continuousServices X n)).prod (continuousServices F n)).map
      ((fun p : ContinuousBlock n × ℝ≥0 => continuousSums p.1) ∘
       (fun z => continuousBurkeBlock z.1.1 z.1.2 z.2)) = _
    rw [← Measure.map_map hpost hpre, H]
    change ((continuousServices X n).prod W).map (continuousSums ∘ Prod.fst) = _
    rw [← Measure.map_map (measurable_continuousSums n) measurable_fst]
    simp

end FifoFeedback
