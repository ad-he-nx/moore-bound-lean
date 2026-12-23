module

public import FifoFeedback.MapProbability

public import FifoFeedback.ContinuousStream
public import Mathlib.Probability.StrongLaw

@[expose] public section

set_option backward.privateInPublic true


/-! # Infinite output gaps and local finiteness of continuous arrival schedules -/

namespace FifoFeedback

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators

/-- Departure after servicing the first `n` packets of two infinite streams. -/
def continuousStreamDeparture (a s : ContinuousSchedule) : ℕ → ℝ≥0
  | 0 => 0
  | n + 1 => max (a n) (continuousStreamDeparture a s n) + s n

def continuousStreamGaps (a s : ContinuousSchedule) : ContinuousSchedule :=
  fun n => continuousStreamDeparture a s (n + 1) - continuousStreamDeparture a s n

private theorem measurable_streamDeparture (n : ℕ) :
    Measurable (fun z : ContinuousSchedule × ContinuousSchedule => continuousStreamDeparture z.1 z.2 n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact (((measurable_pi_apply n).comp measurable_fst).max ih).add
      ((measurable_pi_apply n).comp measurable_snd)

theorem measurable_continuousStreamGaps :
    Measurable (fun z : ContinuousSchedule × ContinuousSchedule => continuousStreamGaps z.1 z.2) :=
  Measurable.of_eval (fun n => (measurable_streamDeparture (n + 1)).sub (measurable_streamDeparture n))

private theorem streamDeparture_mono (a s : ContinuousSchedule) (n : ℕ) :
    continuousStreamDeparture a s n ≤ continuousStreamDeparture a s (n + 1) :=
  (le_max_right _ _).trans le_self_add

private def continuousDifferences : {n : ℕ} → ContinuousBlock n → ContinuousBlock n
  | 0, _ => ()
  | _ + 1, d => (continuousDifferences d.1, d.2 - continuousLast d.1)

private theorem measurable_continuousDifferences (n : ℕ) : Measurable (@continuousDifferences n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    change Measurable (fun a : ContinuousBlock n × ℝ≥0 => (continuousDifferences a.1, a.2 - continuousLast a.1))
    exact (ih.comp measurable_fst).prodMk
      (measurable_snd.sub ((measurable_continuousLast n).comp measurable_fst))

private theorem continuousDifferences_sums {n : ℕ} (a : ContinuousBlock n) :
    continuousDifferences (continuousSums a) = a := by
  induction n with
  | zero => cases a; rfl
  | succ n ih =>
    change (continuousDifferences (continuousSums a.1),
      continuousLast (continuousSums a.1) + a.2 - continuousLast (continuousSums a.1)) = a
    rw [ih, add_tsub_cancel_left]

private theorem continuousDeparture_prefix (a s : ContinuousSchedule) (n : ℕ) :
    continuousDeparture (continuousPrefix a n) (continuousPrefix s n) =
      continuousPrefix (fun i => continuousStreamDeparture a s (i + 1)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (continuousDeparture (continuousPrefix a n) (continuousPrefix s n),
      max (a n) (continuousLast (continuousDeparture (continuousPrefix a n) (continuousPrefix s n))) + s n) = _
    rw [ih]
    cases n <;> rfl

private theorem continuousGaps_prefix (a s : ContinuousSchedule) (n : ℕ) :
    continuousDifferences (continuousPrefix (fun i => continuousStreamDeparture a s (i + 1)) n) =
      continuousPrefix (continuousStreamGaps a s) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    apply Prod.ext
    · exact ih
    · cases n <;> rfl

theorem continuousStreamGaps_law (F Q : Measure ℝ≥0) [IsProbabilityMeasure F] [IsProbabilityMeasure Q]
    (P : Measure ContinuousSchedule) [IsProbabilityMeasure P]
    (hout : ∀ n, continuousOutput F (P.map (fun a => continuousPrefix a n)) = continuousIidDepartures Q n) :
    (P.prod (Measure.infinitePi (fun _ : ℕ => F))).map (fun z => continuousStreamGaps z.1 z.2) =
      Measure.infinitePi (fun _ : ℕ => Q) := by
  have hp : IsProbabilityMeasure ((P.prod (Measure.infinitePi (fun _ : ℕ => F))).map
      (fun z => continuousStreamGaps z.1 z.2)) :=
    FifoFeedback.probability_map measurable_continuousStreamGaps.aemeasurable
  apply measure_continuousSchedule_ext
  intro n
  rw [Measure.map_map (measurable_continuousPrefix n) measurable_continuousStreamGaps,
    continuousServices_prefix_infinitePi Q n]
  have hp' := Measure.map_prod_map P (Measure.infinitePi (fun _ : ℕ => F))
    (measurable_continuousPrefix n) (measurable_continuousPrefix n)
  rw [continuousServices_prefix_infinitePi F n] at hp'
  have hfun : (fun a => continuousPrefix a n) ∘ (fun z : ContinuousSchedule × ContinuousSchedule =>
      continuousStreamGaps z.1 z.2) = (@continuousDifferences n ∘ Function.uncurry continuousDeparture) ∘
        Prod.map (fun a => continuousPrefix a n) (fun s => continuousPrefix s n) := by
    funext z
    change continuousPrefix (continuousStreamGaps z.1 z.2) n =
      continuousDifferences (continuousDeparture (continuousPrefix z.1 n) (continuousPrefix z.2 n))
    rw [continuousDeparture_prefix, continuousGaps_prefix]
  rw [hfun, ← Measure.map_map ((measurable_continuousDifferences n).comp (measurable_continuousDeparture n))
    ((measurable_continuousPrefix n).prodMap (measurable_continuousPrefix n)), ← hp',
    ← Measure.map_map (measurable_continuousDifferences n) (measurable_continuousDeparture n)]
  change (continuousOutput F (P.map (fun a => continuousPrefix a n))).map continuousDifferences = _
  rw [hout, continuousIidDepartures, Measure.map_map (measurable_continuousDifferences n)
    (measurable_continuousSums n), show @continuousDifferences n ∘ continuousSums = id from
      funext continuousDifferences_sums, Measure.map_id]

private theorem continuous_slln (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hF : Integrable (fun t : ℝ≥0 => (t : ℝ)) F) :
    ∀ᵐ a ∂(Measure.infinitePi (fun _ : ℕ => F)),
      Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, (a i : ℝ)) / n) atTop
        (𝓝 (∫ t : ℝ≥0, (t : ℝ) ∂F)) := by
  let P : Measure ContinuousSchedule := Measure.infinitePi (fun _ : ℕ => F)
  let X (i : ℕ) (a : ContinuousSchedule) : ℝ := a i
  have hcoe : Measurable (fun x : ℝ≥0 => (x : ℝ)) := NNReal.continuous_coe.measurable
  have hm (i : ℕ) : Measurable (X i) := hcoe.comp (measurable_pi_apply i)
  have hmap (i : ℕ) : P.map (X i) = F.map (fun t : ℝ≥0 => (t : ℝ)) := by
    let f (a : ContinuousSchedule) := a i
    have hf : Measurable f := measurable_pi_apply i
    change P.map ((fun x : ℝ≥0 => (x : ℝ)) ∘ f) = _
    rw [← Measure.map_map hcoe hf]
    change (P.map (fun a : ContinuousSchedule => a i)).map (fun x : ℝ≥0 => (x : ℝ)) = _
    rw [show P.map (fun a : ContinuousSchedule => a i) = F from Measure.infinitePi_map_eval _ i]
  have hind : iIndepFun X P := iIndepFun_infinitePi (P := fun _ : ℕ => F)
    (X := fun _ t => (t : ℝ)) (fun _ => hcoe)
  have hpres : MeasurePreserving (fun a : ContinuousSchedule => a 0) P F :=
    ⟨measurable_pi_apply _, Measure.infinitePi_map_eval (fun _ : ℕ => F) 0⟩
  have hi : Integrable (X 0) P := hpres.integrable_comp_of_integrable hF
  have hid (i : ℕ) : IdentDistrib (X i) (X 0) P P :=
    ⟨(hm i).aemeasurable, (hm 0).aemeasurable, (hmap i).trans (hmap 0).symm⟩
  have hh := strong_law_ae_real X hi (fun i j hij => hind.indepFun hij) hid
  have he : (∫ a, X 0 a ∂P) = ∫ t : ℝ≥0, (t : ℝ) ∂F := by
    change (∫ a, (a 0 : ℝ) ∂P) = _
    rw [← integral_map (measurable_pi_apply 0).aemeasurable hcoe.aestronglyMeasurable,
      hpres.map_eq]
  rwa [he] at hh

private theorem continuous_departure_sub_service_le (a s : ContinuousSchedule) (ha : Monotone a)
    (n : ℕ) : (continuousStreamDeparture a s (n + 1) : ℝ) ≤
      (a n : ℝ) + ∑ i ∈ Finset.range (n + 1), (s i : ℝ) := by
  induction n with
  | zero => simp [continuousStreamDeparture]
  | succ n ih =>
    rw [continuousStreamDeparture, NNReal.coe_add, NNReal.coe_max, Finset.sum_range_succ, ← add_assoc]
    apply add_le_add_left
    apply max_le (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => NNReal.coe_nonneg _))
    exact ih.trans (add_le_add_left (by exact_mod_cast ha (Nat.le_succ n)) _)

private theorem continuous_sum_gaps (a s : ContinuousSchedule) (n : ℕ) :
    (∑ i ∈ Finset.range n, ((continuousStreamGaps a s i : ℝ≥0) : ℝ)) = continuousStreamDeparture a s n := by
  induction n with
  | zero => simp [continuousStreamDeparture]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, continuousStreamGaps, NNReal.coe_sub (streamDeparture_mono a s n)]
    ring

def ContinuousLocallyFinite (a : ContinuousSchedule) : Prop :=
  ∀ t : ℝ≥0, ∃ N : ℕ, ∀ i ≥ N, t < a i

theorem measurableSet_continuousLocallyFinite :
    MeasurableSet {a : ContinuousSchedule | ContinuousLocallyFinite a} := by
  have he : {a : ContinuousSchedule | ContinuousLocallyFinite a} =
      ⋂ t : ℕ, ⋃ N : ℕ, ⋂ i : ℕ, {a | N ≤ i → (t : ℝ≥0) < a i} := by
    ext a
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion, ContinuousLocallyFinite]
    refine ⟨fun h t => h t, fun h t => ?_⟩
    obtain ⟨m, hm⟩ := exists_nat_gt t
    obtain ⟨N, hN⟩ := h m
    exact ⟨N, fun i hi => hm.trans (hN i hi)⟩
  rw [he]
  refine MeasurableSet.iInter fun t => MeasurableSet.iUnion fun N => MeasurableSet.iInter fun i => ?_
  by_cases hi : N ≤ i
  · simp only [hi, true_implies]
    change MeasurableSet ((fun a : ContinuousSchedule => a i) ⁻¹' Ioi (t : ℝ≥0))
    exact measurable_pi_apply i measurableSet_Ioi
  · simp [hi]

theorem continuousSchedule_locallyFinite (F Q : Measure ℝ≥0) [IsProbabilityMeasure F] [IsProbabilityMeasure Q]
    (P : Measure ContinuousSchedule) [IsProbabilityMeasure P]
    (hordered : ∀ᵐ a ∂P, Monotone a)
    (hout : ∀ n, continuousOutput F (P.map (fun a => continuousPrefix a n)) = continuousIidDepartures Q n)
    (hF : Integrable (fun t : ℝ≥0 => (t : ℝ)) F) (hQ : Integrable (fun t : ℝ≥0 => (t : ℝ)) Q)
    (hm : (∫ t : ℝ≥0, (t : ℝ) ∂F) < (∫ t : ℝ≥0, (t : ℝ) ∂Q)) :
    ∀ᵐ a ∂P, ContinuousLocallyFinite a := by
  let S : Measure ContinuousSchedule := Measure.infinitePi (fun _ : ℕ => F)
  let U := P.prod S
  let g (z : ContinuousSchedule × ContinuousSchedule) := continuousStreamGaps z.1 z.2
  have hg := measurable_continuousStreamGaps
  have hgs : U.map g = Measure.infinitePi (fun _ : ℕ => Q) := continuousStreamGaps_law F Q P hout
  have hs : U.map Prod.snd = S := Measure.snd_prod
  have ha : U.map Prod.fst = P := Measure.fst_prod
  rw [← ha]
  apply (ae_map_iff measurable_fst.aemeasurable measurableSet_continuousLocallyFinite).mpr
  have ho' : ∀ᵐ a ∂U.map Prod.fst, Monotone a := by rw [ha]; exact hordered
  have hmon := ae_of_ae_map measurable_fst.aemeasurable ho'
  have hfirst := ae_of_ae_map (μ := U) measurable_snd.aemeasurable (by
    rw [hs]; exact continuous_slln F hF)
  have hsecond := ae_of_ae_map (μ := U) hg.aemeasurable (by rw [hgs]; exact continuous_slln Q hQ)
  filter_upwards [hmon, hfirst, hsecond] with z hz ho hy
  intro t
  let gap := (∫ t : ℝ≥0, (t : ℝ) ∂Q) - (∫ t : ℝ≥0, (t : ℝ) ∂F)
  have hgap : 0 < gap := sub_pos.mpr hm
  have hlim := hy.sub ho
  have hev := hlim.eventually_const_lt (show gap / 2 < gap by linarith)
  have hlarge : ∀ᶠ n : ℕ in atTop, (t : ℝ) / (gap / 2) < (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_gt_atTop _
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((hev.and hlarge).and (eventually_gt_atTop (0 : ℕ)))
  refine ⟨N, fun i hi => ?_⟩
  obtain ⟨⟨hlt, hbig⟩, hn⟩ := hN (i + 1) (hi.trans (Nat.le_succ i))
  have hn' : 0 < (i + 1 : ℕ) := hn
  have hnR : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) := by exact_mod_cast hn'
  rw [← sub_div, continuous_sum_gaps] at hlt
  have hbd := continuous_departure_sub_service_le z.1 z.2 hz i
  have h1 := (lt_div_iff₀ hnR).mp hlt
  have h2 := (div_lt_iff₀ (half_pos hgap)).mp hbig
  exact_mod_cast (show (t : ℝ) < (z.1 i : ℝ) from by linarith)

end FifoFeedback
