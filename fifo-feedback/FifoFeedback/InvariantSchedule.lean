module

public import FifoFeedback.MapProbability

public import FifoFeedback.IidLimits
public import FifoFeedback.AdditiveOutput

@[expose] public section

set_option backward.privateInPublic true


/-! # Invariance and local finiteness of exactly realizing schedules -/

namespace FifoFeedback

open MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology

def streamGaps (a s : Schedule) : Schedule :=
  fun i => departure a s (i + 1) - departure a s i

def advanceSchedule (a : Schedule) (y : ℕ) : Schedule :=
  fun j => a (j + 1) - y

def firstGapAndResidual (x : Schedule × ℕ) : ℕ × Schedule :=
  (x.1 0 + x.2, advanceSchedule x.1 (x.1 0 + x.2))

theorem measurable_firstGapAndResidual : Measurable firstGapAndResidual := by
  unfold firstGapAndResidual advanceSchedule
  exact ((measurable_pi_apply 0).comp measurable_fst |>.add measurable_snd).prodMk
    (Measurable.of_eval (fun i => ((measurable_pi_apply (i + 1)).comp measurable_fst).sub
      (((measurable_pi_apply 0).comp measurable_fst).add measurable_snd)))

private theorem measurable_departure_stream (i : ℕ) :
    Measurable (fun x : Schedule × Schedule => departure x.1 x.2 i) := by
  induction i with
  | zero => exact measurable_const
  | succ i ih =>
    simp only [departure_succ]
    exact (((measurable_pi_apply i).comp measurable_fst).max ih).add
      ((measurable_pi_apply i).comp measurable_snd)

private theorem measurable_streamGaps : Measurable (fun x : Schedule × Schedule => streamGaps x.1 x.2) :=
  Measurable.of_eval (fun i => (measurable_departure_stream (i + 1)).sub (measurable_departure_stream i))

theorem streamGaps_prefix (n : ℕ) (a s : Schedule) :
    takePrefix n (streamGaps a s) = departureGaps (departureBlock (takePrefix n a) (takePrefix n s)) := by
  funext i
  rw [departureGaps_departureBlock]
  have h (k : ℕ) (hk : k ≤ n) :
      departure a s k = departure (extendBlock (takePrefix n a)) (extendBlock (takePrefix n s)) k := by
    apply departure_congr_prefix
    · intro j hj
      exact (extendBlock_apply (takePrefix n a) ⟨j, hj.trans_le hk⟩).symm
    · intro j hj
      exact (extendBlock_apply (takePrefix n s) ⟨j, hj.trans_le hk⟩).symm
  change departure a s (i.val + 1) - departure a s i.val = _
  rw [h (i.val + 1) (Nat.succ_le_of_lt i.isLt), h i.val i.isLt.le]

theorem measure_schedule_ext {P Q : Measure Schedule} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (h : ∀ n, P.map (takePrefix n) = Q.map (takePrefix n)) : P = Q := by
  let M (I : Finset ℕ) := P.map I.restrict
  have hP : IsProjectiveLimit P M := fun _ => rfl
  have hQ : IsProjectiveLimit Q M := by
    intro I
    let n := I.sup Nat.succ
    let r (a : Block n) (i : I) := a ⟨i, Finset.le_sup (f := Nat.succ) i.property⟩
    have hr : Measurable r := Measurable.of_eval (fun _ => measurable_pi_apply _)
    have he : r ∘ takePrefix n = I.restrict := rfl
    unfold M
    rw [← he, ← Measure.map_map hr (takePrefix_measurable _), ← Measure.map_map hr (takePrefix_measurable _), h]
  let _ (I : Finset ℕ) : IsFiniteMeasure (M I) := inferInstanceAs (IsFiniteMeasure (P.map I.restrict))
  exact hP.unique hQ

private def prepend (x : ℕ × Schedule) : Schedule :=
  fun i => if i = 0 then x.1 else x.2 (i - 1)

private def unprepend (a : Schedule) : ℕ × Schedule :=
  (a 0, fun i => a (i + 1))

private theorem prepend_measurable : Measurable prepend := by
  apply measurable_pi_lambda
  intro i
  by_cases h : i = 0
  · simpa [prepend, h] using (measurable_fst : Measurable (Prod.fst : ℕ × Schedule → ℕ))
  · simpa [prepend, h, Function.comp_def] using (measurable_pi_apply (i - 1)).comp
      (measurable_snd : Measurable (Prod.snd : ℕ × Schedule → Schedule))

private theorem unprepend_measurable : Measurable unprepend :=
  (measurable_pi_apply 0).prodMk (Measurable.of_eval (fun i => measurable_pi_apply (i + 1)))

private theorem pair_schedule_ext {P Q : Measure (ℕ × Schedule)} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q]
    (h : ∀ n, P.map (fun x => (x.1, takePrefix n x.2)) =
      Q.map (fun x => (x.1, takePrefix n x.2))) : P = Q := by
  let _ : IsProbabilityMeasure (P.map prepend) := FifoFeedback.probability_map prepend_measurable.aemeasurable
  let _ : IsProbabilityMeasure (Q.map prepend) := FifoFeedback.probability_map prepend_measurable.aemeasurable
  have hp : P.map prepend = Q.map prepend := by
    apply measure_schedule_ext
    intro n
    let f (x : ℕ × Block n) : Block n := fun i =>
      if hi : i.val = 0 then x.1 else x.2 ⟨i.val - 1, by have := i.isLt; omega⟩
    have hf : Measurable f := measurable_of_countable _
    have hm : Measurable (fun x : ℕ × Schedule => (x.1, takePrefix n x.2)) :=
      measurable_fst.prodMk ((takePrefix_measurable n).comp measurable_snd)
    have he : takePrefix n ∘ prepend = f ∘ (fun x : ℕ × Schedule => (x.1, takePrefix n x.2)) := by
      funext x i
      rfl
    rw [Measure.map_map (takePrefix_measurable n) prepend_measurable,
      Measure.map_map (takePrefix_measurable n) prepend_measurable, he,
      ← Measure.map_map hf hm, ← Measure.map_map hf hm, h]
  have hleft : unprepend ∘ prepend = id := by
    funext x
    rcases x with ⟨y, a⟩
    simp [unprepend, prepend]
  have he := congrArg (Measure.map unprepend) hp
  simpa only [Measure.map_map unprepend_measurable prepend_measurable, hleft, Measure.map_id] using he

structure ExactSchedule (F Q : PMF ℕ) where
  law : Measure Schedule
  prob : IsProbabilityMeasure law
  ordered : ∀ᵐ a ∂law, Monotone a
  output : (law.prod (iidSchedule F)).map (fun x => streamGaps x.1 x.2) = iidSchedule Q
  invariant : (law.prod F.toMeasure).map firstGapAndResidual = Q.toMeasure.prod law

def LocallyFinite (a : Schedule) : Prop :=
  ∀ T : ℕ, ∃ N : ℕ, ∀ i ≥ N, T < a i

private theorem measurable_locallyFinite : MeasurableSet {a : Schedule | LocallyFinite a} := by
  have he : {a : Schedule | LocallyFinite a} =
      ⋂ T : ℕ, ⋃ N : ℕ, ⋂ i : ℕ, {a : Schedule | N ≤ i → T < a i} := by
    ext a
    simp [LocallyFinite]
  rw [he]
  refine MeasurableSet.iInter (fun T => MeasurableSet.iUnion (fun N =>
    MeasurableSet.iInter (fun i => ?_)))
  exact (measurable_pi_apply i : Measurable (fun a : Schedule => a i))
    (({v : ℕ | N ≤ i → T < v}).to_countable.measurableSet)

private theorem sum_streamGaps (a s : Schedule) (n : ℕ) :
    (∑ i ∈ Finset.range n, streamGaps a s i) = departure a s n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, streamGaps, Nat.add_sub_of_le (departure_mono a s (Nat.le_succ n))]

theorem ExactSchedule.locallyFinite {F Q : PMF ℕ} (E : ExactSchedule F Q)
    (hF : mean F ≠ ⊤) (hQ : mean Q ≠ ⊤) (hm : (mean F).toReal < (mean Q).toReal) :
    ∀ᵐ a ∂E.law, LocallyFinite a := by
  let _ : IsProbabilityMeasure E.law := E.prob
  let P := E.law.prod (iidSchedule F)
  have hmapF : P.map Prod.snd = iidSchedule F := Measure.snd_prod
  have hmapA : P.map Prod.fst = E.law := Measure.fst_prod
  have hmaps : P.map (fun x => streamGaps x.1 x.2) = iidSchedule Q := E.output
  have hS := iidSchedule_slln F (mean_integral hF).1
  have hY := iidSchedule_slln Q (mean_integral hQ).1
  rw [(mean_integral hF).2, ← hmapF] at hS
  rw [(mean_integral hQ).2, ← hmaps] at hY
  have hmon := E.ordered
  rw [← hmapA] at hmon
  have hs := ae_of_ae_map measurable_snd.aemeasurable hS
  have hy := ae_of_ae_map measurable_streamGaps.aemeasurable hY
  have ha := ae_of_ae_map measurable_fst.aemeasurable hmon
  have hlocal : ∀ᵐ x ∂P, LocallyFinite x.1 := by
    filter_upwards [hs, hy, ha] with x hxS hxY hxA
    let δ := ((mean Q).toReal - (mean F).toReal) / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    have hconv : Tendsto (fun n : ℕ =>
        (∑ i ∈ Finset.range n, (streamGaps x.1 x.2 i : ℝ)) / n -
          (∑ i ∈ Finset.range n, (x.2 i : ℝ)) / n) atTop
          (𝓝 ((mean Q).toReal - (mean F).toReal)) := hxY.sub hxS
    have hbig : ∀ᶠ n : ℕ in atTop, δ <
        (∑ i ∈ Finset.range n, (streamGaps x.1 x.2 i : ℝ)) / n -
          (∑ i ∈ Finset.range n, (x.2 i : ℝ)) / n := hconv
      (Ioi_mem_nhds (show δ < (mean Q).toReal - (mean F).toReal by dsimp [δ]; linarith))
    intro T
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hbig
    obtain ⟨M, hM⟩ := exists_nat_gt ((T : ℝ) / δ)
    refine ⟨max K M, fun i hi => ?_⟩
    have hiK : K ≤ i + 1 := by have := (le_max_left K M).trans hi; omega
    have hiM : (M : ℝ) ≤ (i + 1 : ℕ) := by exact_mod_cast
      (show M ≤ i + 1 from (le_max_right K M).trans (hi.trans (Nat.le_succ i)))
    have hδi := hK (i + 1) hiK
    rw [← Nat.cast_sum, sum_streamGaps, ← Nat.cast_sum, ← sub_div] at hδi
    have hmult := (lt_div_iff₀ (show (0 : ℝ) < ((i + 1 : ℕ) : ℝ) by positivity)).mp hδi
    have hbound := departure_le_arrival_add_sum (s := x.2) hxA i
    have hbound' : (departure x.1 x.2 (i + 1) : ℝ) ≤ (x.1 i : ℝ) +
        ((∑ j ∈ Finset.range (i + 1), x.2 j : ℕ) : ℝ) := by exact_mod_cast hbound
    have hM' := (div_lt_iff₀ hδ).mp hM
    have hscale := mul_le_mul_of_nonneg_left hiM hδ.le
    exact_mod_cast (show (T : ℝ) < x.1 i by nlinarith)
  have hmass := (mem_ae_iff_prob_eq_one (measurable_fst measurable_locallyFinite)).mp hlocal
  have hmass' : E.law {a | LocallyFinite a} = 1 := by
    rw [← hmapA, Measure.map_apply measurable_fst measurable_locallyFinite]
    exact hmass
  exact (mem_ae_iff_prob_eq_one measurable_locallyFinite).mpr hmass'

theorem exact_schedule_exists (F Q : PMF ℕ) (hf0 : F 0 ≠ 0)
    (h : ∀ n, ∃ α : PMF (Block n), Ordered α ∧ gapOutput F α = iidBlock Q n) :
    Nonempty (ExactSchedule F Q) := by
  choose α hα hαout using h
  have hcons (n : ℕ) : (α (n + 1)).map (fun a : Block (n + 1) => Fin.init a) = α n :=
    exact_prefix_init hf0 (hα _) (hα _) (hαout _) (hαout _)
  obtain ⟨P, hP, hp⟩ := exists_schedule_measure α hcons
  let _ : IsProbabilityMeasure P := hP
  refine ⟨⟨P, hP, ?_, ?_, ?_⟩⟩
  · rw [show (fun a : Schedule => Monotone a) = (fun a => ∀ i j : ℕ, i ≤ j → a i ≤ a j) from rfl,
      ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro j
    by_cases hij : i ≤ j
    · let A := {a : Block (j + 1) | Monotone a}
      have hA : MeasurableSet A := A.to_countable.measurableSet
      have hmass : (α (j + 1)).toMeasure A = 1 :=
        ((α (j + 1)).toMeasure_apply_eq_one_iff hA).mpr (fun a ha => hα _ a ha)
      have hmap := congrArg (fun μ : Measure (Block (j + 1)) => μ A) (hp (j + 1))
      rw [Measure.map_apply (takePrefix_measurable _) hA, hmass] at hmap
      have hae := (mem_ae_iff_prob_eq_one ((takePrefix_measurable _) hA)).mpr hmap
      filter_upwards [hae] with a ha _
      have hh : Monotone (takePrefix (j + 1) a) := ha
      exact hh (show (⟨i, by omega⟩ : Fin (j + 1)) ≤ ⟨j, by omega⟩ from hij)
    · exact Eventually.of_forall (fun _ hh => (hij hh).elim)
  · let _ : IsProbabilityMeasure ((P.prod (iidSchedule F)).map
      (fun x => streamGaps x.1 x.2)) :=
        FifoFeedback.probability_map measurable_streamGaps.aemeasurable
    apply measure_schedule_ext
    intro n
    let f (x : Block n × Block n) := departureGaps (departureBlock x.1 x.2)
    have hmap : ((P.prod (iidSchedule F)).map (fun x => (takePrefix n x.1, takePrefix n x.2))) =
        (α n).toMeasure.prod (iidBlock F n).toMeasure := by
      change ((P.prod (iidSchedule F)).map (Prod.map (takePrefix n) (takePrefix n))) = _
      rw [← Measure.map_prod_map _ _ (takePrefix_measurable n) (takePrefix_measurable n), hp,
        iidSchedule_prefix]
    have hf : Measurable f := measurable_of_countable _
    rw [Measure.map_map (takePrefix_measurable n) measurable_streamGaps, iidSchedule_prefix]
    have he : takePrefix n ∘ (fun x => streamGaps x.1 x.2) =
        f ∘ (fun x : Schedule × Schedule => (takePrefix n x.1, takePrefix n x.2)) :=
      funext (fun x => streamGaps_prefix n x.1 x.2)
    have hp2 : Measurable (fun x : Schedule × Schedule => (takePrefix n x.1, takePrefix n x.2)) :=
      ((takePrefix_measurable n).comp measurable_fst).prodMk
        ((takePrefix_measurable n).comp measurable_snd)
    rw [he, ← Measure.map_map hf hp2, hmap, ← productLaw_toMeasure,
      ← pmf_toMeasure_map _ hf, ← hαout n]
    congr 1
    simp only [f, productLaw, PMF.map_bind, PMF.map_comp, Function.comp_def,
      gapOutput, blockOutput, serviceTransition]
  · let _ : IsProbabilityMeasure ((P.prod F.toMeasure).map firstGapAndResidual) :=
      FifoFeedback.probability_map measurable_firstGapAndResidual.aemeasurable
    apply pair_schedule_ext
    intro n
    let f (x : Block (n + 1) × ℕ) := (x.1 0 + x.2, clipAfterFirst x.1 (x.1 0 + x.2))
    have hf : Measurable f := measurable_of_countable _
    have hm : Measurable (fun x : ℕ × Schedule => (x.1, takePrefix n x.2)) :=
      measurable_fst.prodMk ((takePrefix_measurable n).comp measurable_snd)
    have hp1 : Measurable (fun x : Schedule × ℕ => (takePrefix (n + 1) x.1, x.2)) :=
      ((takePrefix_measurable (n + 1)).comp measurable_fst).prodMk measurable_snd
    rw [Measure.map_map hm measurable_firstGapAndResidual]
    have he : (fun x : ℕ × Schedule => (x.1, takePrefix n x.2)) ∘ firstGapAndResidual =
        f ∘ (fun x : Schedule × ℕ => (takePrefix (n + 1) x.1, x.2)) := by
      funext x
      rfl
    rw [he, ← Measure.map_map hf hp1]
    have hl : (P.prod F.toMeasure).map (fun x => (takePrefix (n + 1) x.1, x.2)) =
        (α (n + 1)).toMeasure.prod F.toMeasure := by
      change (P.prod F.toMeasure).map (Prod.map (takePrefix (n + 1)) id) = _
      rw [← Measure.map_prod_map _ _ (takePrefix_measurable _) measurable_id, Measure.map_id, hp]
    have hr : (Q.toMeasure.prod P).map (fun x => (x.1, takePrefix n x.2)) =
        Q.toMeasure.prod (α n).toMeasure := by
      change (Q.toMeasure.prod P).map (Prod.map id (takePrefix n)) = _
      rw [← Measure.map_prod_map _ _ measurable_id (takePrefix_measurable _), Measure.map_id, hp]
    rw [hl, hr, ← productLaw_toMeasure, ← pmf_toMeasure_map _ hf, ← productLaw_toMeasure,
      ← residualLaw_eq_product hf0 (hα _) (hα _) (hαout _) (hαout _)]
    congr 1
    simp only [f, productLaw, residualLaw, PMF.map_bind, PMF.map_comp, Function.comp_def]

end FifoFeedback
