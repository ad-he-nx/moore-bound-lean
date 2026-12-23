module

public import FifoFeedback.MapProbability

public import FifoFeedback.ContinuousStream
public import Mathlib.MeasureTheory.Measure.Support

@[expose] public section


/-! # Boundary behavior of the invariant continuous schedule -/

namespace FifoFeedback

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology BoundedContinuousFunction

private theorem support_prod_point {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [OpensMeasurableSpace X] [OpensMeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite ν] {x : X} {y : Y}
    (hx : x ∈ μ.support) (hy : y ∈ ν.support) : (x, y) ∈ (μ.prod ν).support := by
  rw [Measure.mem_support_iff_forall] at hx hy ⊢
  intro U hU
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hU
  obtain ⟨A, hA, B, hB, hAB⟩ := hU
  obtain ⟨A', hA', hAo, hxA⟩ := mem_nhds_iff.mp hA
  obtain ⟨B', hB', hBo, hyB⟩ := mem_nhds_iff.mp hB
  apply lt_of_lt_of_le _ (measure_mono (Subset.trans (Set.prod_mono hA' hB') hAB))
  rw [Measure.prod_prod]
  exact ENNReal.mul_pos (hx A' (hAo.mem_nhds hxA)).ne' (hy B' (hBo.mem_nhds hyB)).ne'

private theorem support_map_point {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [OpensMeasurableSpace X] [BorelSpace Y]
    {μ : Measure X} {f : X → Y} (hf : Continuous f) {x : X} (hx : x ∈ μ.support) :
    f x ∈ (μ.map f).support := by
  rw [Measure.support_eq_forall_isOpen]
  intro U hxU hU
  rw [Measure.map_apply hf.measurable hU.measurableSet]
  exact (Measure.mem_support_iff_forall x).mp hx _ ((hU.preimage hf).mem_nhds hxU)

def continuousTail (a : ContinuousSchedule) : ContinuousSchedule := fun i => a (i + 1)

theorem measurable_continuousTail : Measurable continuousTail :=
  Measurable.of_eval (fun i => measurable_pi_apply (i + 1))

theorem continuous_continuousPrefix (n : ℕ) : Continuous (fun a => continuousPrefix a n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih => exact ih.prodMk (continuous_apply n)

theorem continuous_continuousShift (n : ℕ) : Continuous (Function.uncurry (@continuousShift n)) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    change Continuous (fun z : (ContinuousBlock n × ℝ≥0) × ℝ≥0 =>
      (continuousShift z.1.1 z.2, z.1.2 - z.2))
    exact (ih.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).prodMk
      ((continuous_snd.comp continuous_fst).sub continuous_snd)

private theorem support_zero_of_lower_endpoint (F : Measure ℝ≥0)
    (hF : ∀ δ : ℝ≥0, 0 < δ → F (Iic δ) ≠ 0) : (0 : ℝ≥0) ∈ F.support := by
  rw [Measure.mem_support_iff_forall]
  intro U hU
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp hU
  let δ : ℝ≥0 := ⟨r / 2, (half_pos hr).le⟩
  have hd : 0 < δ := half_pos hr
  apply (pos_iff_ne_zero.mpr (hF δ hd)).trans_le
  apply measure_mono
  intro t ht
  apply hrU
  change |(t : ℝ) - (0 : ℝ)| < r
  rw [sub_zero, abs_of_nonneg (NNReal.coe_nonneg t)]
  exact (show (t : ℝ) ≤ r / 2 from ht).trans_lt (half_lt_self hr)

private theorem marginal_support_of_product {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    [SecondCountableTopology X] {μ : Measure X} {ν : Measure Y} [SFinite ν]
    {z : X × Y} (hz : z ∈ (μ.prod ν).support) : z.1 ∈ μ.support := by
  apply Measure.support_subset_of_isClosed (μ.isClosed_support.preimage continuous_fst) _ hz
  apply (Measure.ae_prod_iff_ae_ae (measurable_fst μ.isClosed_support.measurableSet)).mpr
  have h : ∀ᵐ x ∂μ, x ∈ μ.support := Measure.support_mem_ae
  exact h.mono (fun _ h => ae_of_all _ (fun _ => h))

private theorem continuousTwoArrival_law (F Q : Measure ℝ≥0)
    [IsProbabilityMeasure F] [IsProbabilityMeasure Q] (P : Measure ContinuousSchedule)
    [IsProbabilityMeasure P] (hinv : (P.prod F).map continuousFirstAndResidual = Q.prod P) :
    let ν := P.map (fun a : ContinuousSchedule => (a 0, a 1))
    let W := P.map (fun a : ContinuousSchedule => a 0)
    (ν.prod F).map (fun z : (ℝ≥0 × ℝ≥0) × ℝ≥0 =>
      (z.1.1 + z.2, z.1.2 - (z.1.1 + z.2))) = Q.prod W := by
  let ν := P.map (fun a : ContinuousSchedule => (a 0, a 1))
  let W := P.map (fun a : ContinuousSchedule => a 0)
  let T (z : (ℝ≥0 × ℝ≥0) × ℝ≥0) := (z.1.1 + z.2, z.1.2 - (z.1.1 + z.2))
  have hm : Measurable (fun a : ContinuousSchedule => (a 0, a 1)) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  have ht : Measurable T := (measurable_fst.comp measurable_fst |>.add measurable_snd).prodMk
    ((measurable_snd.comp measurable_fst).sub (measurable_fst.comp measurable_fst |>.add measurable_snd))
  change (ν.prod F).map T = Q.prod W
  have hv := congrArg (Measure.map (fun z : ℝ≥0 × ContinuousSchedule => (z.1, z.2 0))) hinv
  have hproj : Measurable (fun z : ℝ≥0 × ContinuousSchedule => (z.1, z.2 0)) :=
    measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd)
  rw [Measure.map_map hproj measurable_continuousFirstAndResidual] at hv
  have hh := Measure.map_prod_map Q P measurable_id (measurable_pi_apply 0)
  rw [Measure.map_id] at hh
  change Q.prod W = (Q.prod P).map (fun z : ℝ≥0 × ContinuousSchedule => (z.1, z.2 0)) at hh
  rw [← hh] at hv
  have he := Measure.map_prod_map P F hm measurable_id
  rw [Measure.map_id] at he
  change ν.prod F = _ at he
  rw [he, Measure.map_map ht (hm.prodMap measurable_id)]
  exact hv

theorem continuousFirstArrival_add_service_law (F Q : Measure ℝ≥0)
    [IsProbabilityMeasure F] [IsProbabilityMeasure Q] (P : Measure ContinuousSchedule)
    [IsProbabilityMeasure P] (hinv : (P.prod F).map continuousFirstAndResidual = Q.prod P) :
    ((P.map (fun a : ContinuousSchedule => a 0)).prod F).map
      (fun z : ℝ≥0 × ℝ≥0 => z.1 + z.2) = Q := by
  have hY := congrArg (Measure.map Prod.fst) hinv
  rw [Measure.map_map measurable_fst measurable_continuousFirstAndResidual,
    show (Q.prod P).map Prod.fst = Q from Measure.fst_prod] at hY
  have hmap := Measure.map_prod_map P F (measurable_pi_apply 0) measurable_id
  rw [Measure.map_id] at hmap
  have ht : Measurable (fun z : ℝ≥0 × ℝ≥0 => z.1 + z.2) := measurable_fst.add measurable_snd
  have h0 : Measurable (fun a : ContinuousSchedule => a 0) := measurable_pi_apply 0
  rw [hmap, Measure.map_map ht (h0.prodMap measurable_id)]
  exact hY

theorem continuousFirstGap_sub_service_law (F Q : Measure ℝ≥0)
    [IsProbabilityMeasure F] [IsProbabilityMeasure Q] (P : Measure ContinuousSchedule)
    [IsProbabilityMeasure P] (hinv : (P.prod F).map continuousFirstAndResidual = Q.prod P) :
    ((P.map (fun a : ContinuousSchedule => a 1 - a 0)).prod F).map
      (fun z : ℝ≥0 × ℝ≥0 => z.1 - z.2) = P.map (fun a : ContinuousSchedule => a 0) := by
  let ν := P.map (fun a : ContinuousSchedule => (a 0, a 1))
  let X := P.map (fun a : ContinuousSchedule => a 1 - a 0)
  let W := P.map (fun a : ContinuousSchedule => a 0)
  let T (z : (ℝ≥0 × ℝ≥0) × ℝ≥0) := (z.1.1 + z.2, z.1.2 - (z.1.1 + z.2))
  have hm : Measurable (fun a : ContinuousSchedule => (a 0, a 1)) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  have ht : Measurable T := (measurable_fst.comp measurable_fst |>.add measurable_snd).prodMk
    ((measurable_snd.comp measurable_fst).sub (measurable_fst.comp measurable_fst |>.add measurable_snd))
  have hprod : (ν.prod F).map T = Q.prod W := continuousTwoArrival_law F Q P hinv
  have hW : IsProbabilityMeasure W := FifoFeedback.probability_map (measurable_pi_apply 0).aemeasurable
  let x (z : ℝ≥0 × ℝ≥0) := z.2 - z.1
  have hx : Measurable x := measurable_snd.sub measurable_fst
  have hX : ν.map x = X := by
    change (P.map (fun a : ContinuousSchedule => (a 0, a 1))).map x = X
    rw [Measure.map_map hx hm]
    rfl
  have hp := Measure.map_prod_map ν F hx measurable_id
  rw [hX, Measure.map_id] at hp
  have hg : Measurable (fun z : ℝ≥0 × ℝ≥0 => z.1 - z.2) := measurable_fst.sub measurable_snd
  have he := congrArg (Measure.map Prod.snd) hprod
  rw [Measure.map_map measurable_snd ht, show (Q.prod W).map Prod.snd = W from Measure.snd_prod] at he
  change (X.prod F).map _ = W
  rw [hp, Measure.map_map hg (hx.prodMap measurable_id)]
  have hfun : (fun z : ℝ≥0 × ℝ≥0 => z.1 - z.2) ∘ Prod.map x id = Prod.snd ∘ T := by
    funext z
    change (z.1.2 - z.1.1) - z.2 = z.1.2 - (z.1.1 + z.2)
    rw [tsub_tsub]
  rwa [hfun]

/-- If service has full positive support, regeneration gives full positive
support for an unbounded invariant first-arrival law. -/
theorem continuousFirstArrival_positive_support (F Q : Measure ℝ≥0)
    [IsProbabilityMeasure F] [IsProbabilityMeasure Q] (P : Measure ContinuousSchedule)
    [IsProbabilityMeasure P] (hinv : (P.prod F).map continuousFirstAndResidual = Q.prod P)
    (hF : ∀ s : ℝ≥0, 0 < s → s ∈ F.support)
    (hW : ¬BddAbove (P.map (fun a : ContinuousSchedule => a 0)).support) :
    ∀ w : ℝ≥0, 0 < w → w ∈ (P.map (fun a : ContinuousSchedule => a 0)).support := by
  let X := P.map (fun a : ContinuousSchedule => a 1 - a 0)
  let W := P.map (fun a : ContinuousSchedule => a 0)
  let T (z : ℝ≥0 × ℝ≥0) := z.1 - z.2
  have hT : Continuous T := continuous_fst.sub continuous_snd
  have hX : IsProbabilityMeasure X :=
    FifoFeedback.probability_map ((measurable_pi_apply 1).sub (measurable_pi_apply 0)).aemeasurable
  have hdist : (X.prod F).map T = W := continuousFirstGap_sub_service_law F Q P hinv
  have hBX : ¬ BddAbove X.support := by
    rintro ⟨L, hL⟩
    apply hW
    refine ⟨L, Measure.support_subset_of_isClosed isClosed_Iic ?_⟩
    change ∀ᵐ w ∂W, w ∈ Iic L
    rw [← hdist]
    apply (ae_map_iff hT.measurable.aemeasurable measurableSet_Iic).mpr
    apply (Measure.ae_prod_iff_ae_ae (hT.measurable (measurableSet_Iic (a := L)))).mpr
    have hS : ∀ᵐ x ∂X, x ∈ X.support := Measure.support_mem_ae
    exact hS.mono (fun x hx => ae_of_all _ (fun s =>
      (tsub_le_self : x - s ≤ x).trans (hL hx)))
  intro w hw
  have hchoose : ∃ x ∈ X.support, w < x := by
    by_contra! hnone
    exact hBX ⟨w, hnone⟩
  obtain ⟨x, hx, hwx⟩ := hchoose
  have h := support_map_point hT (support_prod_point hx (hF (x - w) (tsub_pos_of_lt hwx)))
  rw [hdist] at h
  change x - (x - w) ∈ W.support at h
  rwa [tsub_tsub_cancel_of_le hwx.le] at h

theorem continuousOutput_unbounded_of_first_unbounded (F Q : Measure ℝ≥0)
    [IsProbabilityMeasure F] [IsProbabilityMeasure Q] (P : Measure ContinuousSchedule)
    [IsProbabilityMeasure P] (hinv : (P.prod F).map continuousFirstAndResidual = Q.prod P)
    (hW : ¬ BddAbove (P.map (fun a : ContinuousSchedule => a 0)).support) :
    ¬ BddAbove Q.support := by
  rintro ⟨L, hL⟩
  have h : ∃ w ∈ (P.map (fun a : ContinuousSchedule => a 0)).support, L < w := by
    by_contra! hn
    exact hW ⟨L, hn⟩
  obtain ⟨w, hw, hwL⟩ := h
  have hf : ∀ᵐ b ∂F, b ∈ F.support := Measure.support_mem_ae
  obtain ⟨b, hb⟩ := hf.exists
  have hm : Continuous (fun z : ℝ≥0 × ℝ≥0 => z.1 + z.2) := continuous_fst.add continuous_snd
  have hy := support_map_point hm (support_prod_point hw hb)
  rw [continuousFirstArrival_add_service_law F Q P hinv] at hy
  exact (not_le_of_gt (hwL.trans_le le_self_add)) (hL hy)

/-- An invariant first arrival has an atom at zero whenever the service
support contains zero and a positive point. -/
theorem continuousSchedule_atom_zero_of_invariant (F Q : Measure ℝ≥0)
    [IsProbabilityMeasure F] [IsProbabilityMeasure Q]
    (P : Measure ContinuousSchedule) [IsProbabilityMeasure P]
    (hinv : (P.prod F).map continuousFirstAndResidual = Q.prod P)
    (hF : ∀ δ : ℝ≥0, 0 < δ → F (Iic δ) ≠ 0)
    (hpositive : ∃ b ∈ F.support, (0 : ℝ≥0) < b) :
    0 < P {a | a 0 = 0} := by
  let ν := P.map (fun a : ContinuousSchedule => (a 0, a 1))
  let W := P.map (fun a : ContinuousSchedule => a 0)
  let T (z : (ℝ≥0 × ℝ≥0) × ℝ≥0) := (z.1.1 + z.2, z.1.2 - (z.1.1 + z.2))
  have hm : Measurable (fun a : ContinuousSchedule => (a 0, a 1)) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  have ht : Continuous T := (continuous_fst.comp continuous_fst |>.add continuous_snd).prodMk
    ((continuous_snd.comp continuous_fst).sub (continuous_fst.comp continuous_fst |>.add continuous_snd))
  have hν : IsProbabilityMeasure ν := FifoFeedback.probability_map hm.aemeasurable
  have hWprob : IsProbabilityMeasure W := FifoFeedback.probability_map (measurable_pi_apply 0).aemeasurable
  have hprod : (ν.prod F).map T = Q.prod W := continuousTwoArrival_law F Q P hinv
  let L := sInf W.support
  have hbd : BddBelow W.support := ⟨0, fun _ _ => zero_le⟩
  have hWae : ∀ᵐ x ∂W, x ∈ W.support := Measure.support_mem_ae
  have hWne : W.support.Nonempty := hWae.exists
  have hL : L ∈ W.support := W.isClosed_support.csInf_mem hWne hbd
  have hLQ : L ∈ Q.support := by
    have he : (W.prod F).map (fun z => z.1 + z.2) = Q := by
      exact continuousFirstArrival_add_service_law F Q P hinv
    rw [← he]
    have hc : Continuous (fun z : ℝ≥0 × ℝ≥0 => z.1 + z.2) := continuous_fst.add continuous_snd
    simpa only [add_zero] using support_map_point hc
      (support_prod_point hL (support_zero_of_lower_endpoint F hF))
  by_contra! hzero
  have hwz : W {0} = 0 := by
    rw [show W = P.map (fun a : ContinuousSchedule => a 0) from rfl,
      Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton 0)]
    exact nonpos_iff_eq_zero.mp hzero
  obtain ⟨b, hb, hbpos⟩ := hpositive
  have hnonatom : (ν.prod F) {z | (T z).2 = 0} = 0 := by
    calc
      _ = ((ν.prod F).map T) (univ ×ˢ {0}) := by
        rw [Measure.map_apply ht.measurable (MeasurableSet.univ.prod (measurableSet_singleton 0))]
        congr 1
        ext z
        simp
      _ = 0 := by rw [hprod, Measure.prod_prod, hwz, mul_zero]
  have hclosed : IsClosed {z : (ℝ≥0 × ℝ≥0) × ℝ≥0 | z.1.1 + z.2 ≤ z.1.2} :=
    isClosed_le ((continuous_fst.comp continuous_fst).add continuous_snd) (continuous_snd.comp continuous_fst)
  have hsuch : ∀ᵐ z ∂(ν.prod F), z.1.1 + z.2 ≤ z.1.2 := by
    apply ae_iff.mpr
    have hh : {z : (ℝ≥0 × ℝ≥0) × ℝ≥0 | ¬z.1.1 + z.2 ≤ z.1.2} ⊆ {z | (T z).2 = 0} := by
      intro z hz
      exact tsub_eq_zero_of_le (le_of_lt (lt_of_not_ge hz))
    exact nonpos_iff_eq_zero.mp ((measure_mono hh).trans_eq hnonatom)
  have hsupp := Measure.support_subset_of_isClosed hclosed hsuch
  have hfst : ν.map Prod.fst = W := by
    unfold ν W
    rw [Measure.map_map measurable_fst hm]
    rfl
  have hres {z : (ℝ≥0 × ℝ≥0) × ℝ≥0} (hz : z ∈ (ν.prod F).support) : (T z).2 ∈ W.support := by
    have hv := support_map_point ht hz
    rw [hprod] at hv
    have hh := support_map_point continuous_snd hv
    change _ ∈ (Q.prod W).snd.support at hh
    rwa [Measure.snd_prod] at hh
  have hpair := support_prod_point hLQ hL
  rw [← hprod] at hpair
  have hbad : ¬ L + L < L + L + b := by
    have hU : IsOpen {v : ℝ≥0 × ℝ≥0 | v.1 + v.2 < L + L + b} :=
      isOpen_lt (continuous_fst.add continuous_snd) continuous_const
    have hU0 : (L, L) ∈ {v : ℝ≥0 × ℝ≥0 | v.1 + v.2 < L + L + b} := lt_add_of_pos_right _ hbpos
    have hmU := (Measure.mem_support_iff_forall (L, L)).mp hpair _ (hU.mem_nhds hU0)
    rw [Measure.map_apply ht.measurable hU.measurableSet] at hmU
    obtain ⟨z, hz, hzs⟩ := Measure.nonempty_inter_support_of_pos hmU
    have ha : z.1 ∈ ν.support := marginal_support_of_product hzs
    have hzb := support_prod_point ha hb
    have hle := hsupp hzb
    have hle' := hsupp hzs
    have ha0 : z.1.1 ∈ W.support := by rw [← hfst]; exact support_map_point continuous_fst ha
    have hbase : L + L + b ≤ z.1.2 := by
      calc
        L + L + b = L + b + L := by ac_rfl
        _ ≤ z.1.1 + b + (T (z.1, b)).2 := add_le_add (add_le_add_left (csInf_le hbd ha0) b)
          (csInf_le hbd (hres hzb))
        _ = z.1.2 := add_tsub_cancel_of_le hle
    have hsum : (T z).1 + (T z).2 = z.1.2 := add_tsub_cancel_of_le hle'
    change (T z).1 + (T z).2 < L + L + b at hz
    rw [hsum] at hz
    exact fun _ => (not_lt_of_ge hbase) hz
  exact hbad (lt_add_of_pos_right _ hbpos)

theorem continuousSchedule_atom_zero (F Q : Measure ℝ≥0)
    [IsProbabilityMeasure F] [IsProbabilityMeasure Q]
    (P : Measure ContinuousSchedule) [IsProbabilityMeasure P]
    (hinv : (P.prod F).map continuousFirstAndResidual = Q.prod P)
    (hF : ∀ δ : ℝ≥0, 0 < δ → F (Iic δ) ≠ 0)
    (hpositive : ∃ b ∈ F.support, (0 : ℝ≥0) < b)
    (_hW : (0 : ℝ≥0) ∈ (P.map (fun a : ContinuousSchedule => a 0)).support) :
    0 < P {a | a 0 = 0} :=
  continuousSchedule_atom_zero_of_invariant F Q P hinv hF hpositive

/-- A nontrivial invariant first-arrival law has unbounded support. -/
theorem continuousSchedule_first_unbounded (F Q : Measure ℝ≥0)
    [IsProbabilityMeasure F] [IsProbabilityMeasure Q] (P : Measure ContinuousSchedule)
    [IsProbabilityMeasure P] (hinv : (P.prod F).map continuousFirstAndResidual = Q.prod P)
    (hF : ∀ δ : ℝ≥0, 0 < δ → F (Iic δ) ≠ 0)
    (hpositive : ∃ b ∈ F.support, (0 : ℝ≥0) < b)
    (hW : ∃ w ∈ (P.map (fun a : ContinuousSchedule => a 0)).support, (0 : ℝ≥0) < w) :
    ¬ BddAbove (P.map (fun a : ContinuousSchedule => a 0)).support := by
  intro hbd
  let W := P.map (fun a : ContinuousSchedule => a 0)
  let ν := P.map (fun a : ContinuousSchedule => (a 0, a 1))
  let T (z : (ℝ≥0 × ℝ≥0) × ℝ≥0) := (z.1.1 + z.2, z.1.2 - (z.1.1 + z.2))
  have ht : Continuous T := (continuous_fst.comp continuous_fst |>.add continuous_snd).prodMk
    ((continuous_snd.comp continuous_fst).sub (continuous_fst.comp continuous_fst |>.add continuous_snd))
  have hprod : (ν.prod F).map T = Q.prod W := continuousTwoArrival_law F Q P hinv
  have hq : (W.prod F).map (fun z => z.1 + z.2) = Q := continuousFirstArrival_add_service_law F Q P hinv
  have hWprob : IsProbabilityMeasure W := FifoFeedback.probability_map (measurable_pi_apply 0).aemeasurable
  obtain ⟨w, hw, hw0⟩ := hW
  obtain ⟨b, hb, hb0⟩ := hpositive
  let L := sSup W.support
  have hL : L ∈ W.support := W.isClosed_support.csSup_mem ⟨w, hw⟩ hbd
  have hL0 : 0 < L := hw0.trans_le (le_csSup hbd hw)
  have hLq : L + b ∈ Q.support := by
    rw [← hq]
    have hc : Continuous (fun z : ℝ≥0 × ℝ≥0 => z.1 + z.2) := continuous_fst.add continuous_snd
    exact support_map_point hc (support_prod_point hL hb)
  have hfst : ν.map Prod.fst = W := by
    have hm : Measurable (fun a : ContinuousSchedule => (a 0, a 1)) :=
      (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
    unfold ν W
    rw [Measure.map_map measurable_fst hm]
    rfl
  have hcap {a : ℝ≥0 × ℝ≥0} (ha : a ∈ ν.support) : a.2 ≤ L + L := by
    have ha0 : a.1 ∈ W.support := by
      rw [← hfst]
      exact support_map_point continuous_fst ha
    have hres : a.2 - a.1 ∈ W.support := by
      have hp := support_map_point ht (support_prod_point ha (support_zero_of_lower_endpoint F hF))
      rw [hprod] at hp
      have hv := support_map_point continuous_snd hp
      change _ ∈ (Q.prod W).snd.support at hv
      rw [Measure.snd_prod] at hv
      simpa [T] using hv
    apply le_trans le_tsub_add
    exact add_le_add (le_csSup hbd hres) (le_csSup hbd ha0)
  let C : Set (ℝ≥0 × ℝ≥0) := {v | v.2 = 0 ∨ v.1 + v.2 ≤ L + L}
  have hC : IsClosed C := by
    have hc : Continuous (fun v : ℝ≥0 × ℝ≥0 => v.1 + v.2) := continuous_fst.add continuous_snd
    have hz : IsClosed {v : ℝ≥0 × ℝ≥0 | v.2 = 0} := isClosed_eq continuous_snd continuous_const
    have hbnd : IsClosed {v : ℝ≥0 × ℝ≥0 | v.1 + v.2 ≤ (L + L : ℝ≥0)} :=
      isClosed_le hc continuous_const
    exact hz.union hbnd
  have hCae : ∀ᵐ v ∂(Q.prod W), v ∈ C := by
    rw [← hprod]
    apply (ae_map_iff ht.measurable.aemeasurable hC.measurableSet).mpr
    have hνae : ∀ᵐ a ∂ν, a ∈ ν.support := Measure.support_mem_ae
    apply (Measure.ae_prod_iff_ae_ae (ht.measurable hC.measurableSet)).mpr
    refine hνae.mono fun a ha => ae_of_all _ fun s => ?_
    change a.2 - (a.1 + s) = 0 ∨ a.1 + s + (a.2 - (a.1 + s)) ≤ L + L
    by_cases ha' : a.2 ≤ a.1 + s
    · exact Or.inl (tsub_eq_zero_of_le ha')
    · exact Or.inr (by rw [add_tsub_cancel_of_le (le_of_not_ge ha')]; exact hcap ha)
  have hm := Measure.support_subset_of_isClosed hC hCae (support_prod_point hLq hL)
  rcases hm with h | h
  · exact hL0.ne' h
  · have hgt : L + L < (L + b) + L := by
      rw [add_right_comm]
      exact lt_add_of_pos_right _ hb0
    exact (not_le_of_gt hgt) h

/-- The schedule regenerated at a departure equals the tail of the arrival
law conditioned on the first timestamp being zero. -/
theorem continuousSchedule_regenerates_at_zero (F Q : Measure ℝ≥0)
    [IsProbabilityMeasure F] [IsProbabilityMeasure Q]
    (P : Measure ContinuousSchedule) [IsProbabilityMeasure P]
    (hinv : (P.prod F).map continuousFirstAndResidual = Q.prod P)
    (hF : ∀ δ : ℝ≥0, 0 < δ → F (Iic δ) ≠ 0) :
    (P.restrict {a | a 0 = 0}).map continuousTail = P {a | a 0 = 0} • P := by
  let A : Set ContinuousSchedule := {a | a 0 = 0}
  have hA : MeasurableSet A := measurableSet_eq_fun (measurable_pi_apply 0) measurable_const
  let p := P A
  let P₀ := P.restrict A
  let R := P₀.map continuousTail
  let y (a : ContinuousSchedule × ℝ≥0) := a.1 0 + a.2
  let r (a : ContinuousSchedule × ℝ≥0) := continuousAdvance a.1 (y a)
  have hy : Measurable y := measurable_fst.comp measurable_continuousFirstAndResidual
  have hr : Measurable r := measurable_snd.comp measurable_continuousFirstAndResidual
  have hpfin : p ≠ ⊤ := measure_ne_top P A
  have hprobR : IsFiniteMeasure R := inferInstanceAs (IsFiniteMeasure ((P.restrict A).map continuousTail))
  apply measure_continuousSchedule_ext
  intro n
  let take (a : ContinuousSchedule) := continuousPrefix a n
  let M := R.map take
  let U := P.map take
  have ht : Measurable take := measurable_continuousPrefix n
  have hM : IsFiniteMeasure M := inferInstanceAs (IsFiniteMeasure (R.map take))
  have hU : IsProbabilityMeasure U := FifoFeedback.probability_map ht.aemeasurable
  change M = (p • P).map take
  rw [Measure.map_smul _ ht.aemeasurable]
  have hfin : IsFiniteMeasure (p • U) := ⟨by
    rw [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    exact hpfin.lt_top⟩
  let := TopologicalSpace.upgradeIsCompletelyPseudoMetrizable (ContinuousBlock n)
  -- Compare the two weak limits through bounded continuous test functions.
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  let I (a : ContinuousSchedule) : ℝ := f (take a)
  have hI : Measurable I := f.continuous.measurable.comp ht
  have hIbound (a : ContinuousSchedule) : ‖I a‖ ≤ ‖f‖ := f.norm_coe_le_norm _
  have hRf : (∫ x, f x ∂M) = ∫ a, I (continuousTail a) ∂P₀ := by
    rw [show M = R.map take from rfl, integral_map ht.aemeasurable f.continuous.aestronglyMeasurable,
      show R = P₀.map continuousTail from rfl,
      integral_map measurable_continuousTail.aemeasurable hI.aestronglyMeasurable]
  have hPf : (∫ x, f x ∂(p • U)) = p.toReal * ∫ a, I a ∂P := by
    rw [integral_smul_measure, show U = P.map take from rfl,
      integral_map ht.aemeasurable f.continuous.aestronglyMeasurable, smul_eq_mul]
  rw [hRf, hPf]
  let δ (j : ℕ) : ℝ≥0 := 1 / (j + 1)
  have hδ (j : ℕ) : 0 < δ j := by dsimp [δ]; positivity
  have hδt : Tendsto δ atTop (𝓝 0) := by
    have h := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 1)
    apply (NNReal.isEmbedding_coe.tendsto_nhds_iff).mpr
    simpa only [δ, Function.comp_def, NNReal.coe_div, NNReal.coe_one, NNReal.coe_add,
      NNReal.coe_natCast, NNReal.coe_zero, Nat.cast_add, Nat.cast_one] using h
  let L (j : ℕ) := (P.prod F).restrict (y ⁻¹' Iic (δ j))
  let E (j : ℕ) := (P.restrict ((fun a : ContinuousSchedule => a 0) ⁻¹' Ioc 0 (δ j))).prod
    (F.restrict (Iic (δ j)))
  let B (j : ℕ) := P₀.prod (F.restrict (Iic (δ j)))
  have hsplit (j : ℕ) : ∃ C : Measure (ContinuousSchedule × ℝ≥0), L j = B j + C ∧ C ≤ E j := by
    let T : Set (ContinuousSchedule × ℝ≥0) := Prod.fst ⁻¹' A
    have hT : MeasurableSet T := measurable_fst hA
    let C := (L j).restrict Tᶜ
    refine ⟨C, ?_, ?_⟩
    · have hL : (L j).restrict T = B j := by
        rw [show L j = (P.prod F).restrict (y ⁻¹' Iic (δ j)) from rfl,
          Measure.restrict_restrict hT, show B j = P₀.prod (F.restrict (Iic (δ j))) from rfl,
          show P₀ = P.restrict A from rfl, Measure.prod_restrict]
        congr 1
        ext z
        change (z.1 0 = 0 ∧ z.1 0 + z.2 ≤ δ j) ↔ z.1 0 = 0 ∧ z.2 ≤ δ j
        constructor <;> rintro ⟨hz, hs⟩ <;> exact ⟨hz, by simpa [hz] using hs⟩
      rw [← hL, Measure.restrict_add_restrict_compl hT]
    · rw [show C = ((P.prod F).restrict (y ⁻¹' Iic (δ j))).restrict Tᶜ from rfl,
        Measure.restrict_restrict hT.compl]
      dsimp only [E]
      rw [Measure.prod_restrict]
      apply Measure.restrict_mono _ le_rfl
      rintro ⟨a, s⟩ ⟨ha, hs⟩
      change a 0 ≠ 0 at ha
      change a 0 + s ≤ δ j at hs
      exact ⟨⟨pos_iff_ne_zero.mpr ha, (show a 0 ≤ a 0 + s from le_self_add).trans hs⟩, (show s ≤ a 0 + s from le_add_self).trans hs⟩
  have hY (j : ℕ) : ((L j).map r) = Q (Iic (δ j)) • P := by
    have hrestrict : ((P.prod F).map continuousFirstAndResidual).restrict (Iic (δ j) ×ˢ univ) =
        (L j).map continuousFirstAndResidual := by
      rw [Measure.restrict_map measurable_continuousFirstAndResidual (measurableSet_Iic.prod MeasurableSet.univ)]
      congr 2
      ext x
      simp [continuousFirstAndResidual, y]
    have h := congrArg (Measure.map Prod.snd) (hrestrict.symm.trans
      (congrArg (fun ρ => ρ.restrict (Iic (δ j) ×ˢ univ)) hinv))
    rw [Measure.map_map measurable_snd measurable_continuousFirstAndResidual,
      ← Measure.restrict_prod_eq_prod_univ] at h
    change (L j).map r = ((Q.restrict (Iic (δ j))).prod P).snd at h
    rw [h]
    ext C hC
    rw [Measure.snd_apply hC, ← univ_prod, Measure.prod_prod,
      Measure.restrict_apply_univ, Measure.smul_apply, smul_eq_mul]
  -- The contribution from a strictly positive first arrival tends to zero
  -- after division by the small-interval service probability.
  have hE (j : ℕ) : (E j) univ = P ((fun a : ContinuousSchedule => a 0) ⁻¹' Ioc 0 (δ j)) * F (Iic (δ j)) := by
    simp only [E, ← univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ]
  have hB (j : ℕ) : (B j) univ = p * F (Iic (δ j)) := by
    simp only [B, P₀, p, ← univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ]
  have hratio (j : ℕ) : ∃ e : ℝ, 0 ≤ e ∧
      e ≤ (P ((fun a : ContinuousSchedule => a 0) ⁻¹' Ioc 0 (δ j))).toReal ∧
      (Q (Iic (δ j))).toReal / (F (Iic (δ j))).toReal = p.toReal + e := by
    obtain ⟨C, hc, hCe⟩ := hsplit j
    have hcfin : IsFiniteMeasure C := ⟨(lt_of_le_of_lt (hCe univ) (measure_lt_top (E j) univ))⟩
    have he := congrArg (fun ξ : Measure ContinuousSchedule => ξ univ) (hY j)
    rw [Measure.map_apply hr MeasurableSet.univ, preimage_univ, Measure.smul_apply,
      smul_eq_mul, hc, Measure.add_apply, hB] at he
    rw [show P univ = 1 from measure_univ, mul_one] at he
    have hq := congrArg ENNReal.toReal he
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top hpfin (measure_ne_top F _)) (measure_ne_top C _),
      ENNReal.toReal_mul] at hq
    let d := (F (Iic (δ j))).toReal
    have hd : 0 < d := ENNReal.toReal_pos (hF _ (hδ j)) (measure_ne_top _ _)
    refine ⟨(C univ).toReal / d, by positivity, ?_, ?_⟩
    · have hbound := ENNReal.toReal_mono (measure_ne_top (E j) _) (hCe univ)
      rw [hE, ENNReal.toReal_mul] at hbound
      exact (div_le_iff₀ hd).mpr hbound
    · change _ / d = _
      rw [← hq]
      exact add_div _ _ _ |>.trans (by rw [mul_div_cancel_right₀ _ hd.ne'])

  let K (j : ℕ) := (fun a : ContinuousSchedule => a 0) ⁻¹' Ioc 0 (δ j)
  have hK (j : ℕ) : MeasurableSet (K j) := measurable_pi_apply 0 measurableSet_Ioc
  have hδanti : Antitone δ := by
    intro a b hab
    apply one_div_le_one_div_of_le (by positivity : 0 < (a : ℝ≥0) + 1)
    exact add_le_add_left (by exact_mod_cast hab) _
  have hKanti : Antitone K := fun _ _ h a ha => ⟨ha.1, ha.2.trans (hδanti h)⟩
  have hKempty : (⋂ j, K j) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro a ha
    have hh : ∀ j, 0 < a 0 ∧ a 0 ≤ δ j := fun j => mem_iInter.mp ha j
    have hev := hδt.eventually_lt_const (hh 0).1
    obtain ⟨j, hj⟩ := hev.exists
    exact (not_lt_of_ge (hh j).2) hj
  have hKt : Tendsto (fun j => (P (K j)).toReal) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (μ := P) (fun j => (hK j).nullMeasurableSet)
      hKanti ⟨0, measure_ne_top P _⟩
    rw [hKempty, measure_empty] at h
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  choose e he0 heP heq using hratio
  have he : Tendsto e atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hKt he0 heP
  have hratioLim : Tendsto (fun j => (Q (Iic (δ j))).toReal / (F (Iic (δ j))).toReal)
      atTop (𝓝 p.toReal) := by
    simpa only [heq, add_zero] using tendsto_const_nhds.add he
  let g (z : ContinuousSchedule × ℝ≥0) : ℝ := I (r z)
  have hg : Measurable g := hI.comp hr
  have hgb (z : ContinuousSchedule × ℝ≥0) : ‖g z‖ ≤ ‖f‖ := hIbound _
  have hgi (V : Measure (ContinuousSchedule × ℝ≥0)) [IsFiniteMeasure V] : Integrable g V :=
    Integrable.of_bound hg.aestronglyMeasurable ‖f‖ (ae_of_all _ hgb)
  have hnorm (j : ℕ) :
      (∫ z, g z ∂L j) / (F (Iic (δ j))).toReal =
        ((Q (Iic (δ j))).toReal / (F (Iic (δ j))).toReal) * (∫ a, I a ∂P) := by
    have hi := congrArg (fun ξ : Measure ContinuousSchedule => ∫ a, I a ∂ξ) (hY j)
    rw [integral_map hr.aemeasurable hI.aestronglyMeasurable, integral_smul_measure, smul_eq_mul] at hi
    change (∫ z, g z ∂L j) = _ at hi
    rw [hi, mul_div_right_comm]
  let cutService (j : ℕ) := (F (Iic (δ j)))⁻¹ • F.restrict (Iic (δ j))
  have hcut (j : ℕ) : IsProbabilityMeasure (cutService j) := by
    constructor
    change ((F (Iic (δ j)))⁻¹ • F.restrict (Iic (δ j))) univ = 1
    rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
      ENNReal.inv_mul_cancel (hF _ (hδ j)) (measure_ne_top _ _)]
  let v (a : ContinuousSchedule × ℝ≥0) :=
    I (continuousAdvance a.1 a.2) - I (continuousTail a.1)
  have hv : Measurable v := by
    have ha : Measurable (fun z : ContinuousSchedule × ℝ≥0 => continuousAdvance z.1 z.2) :=
      Measurable.of_eval fun i => ((measurable_pi_apply (i + 1)).comp measurable_fst).sub measurable_snd
    exact (hI.comp ha).sub (hI.comp (measurable_continuousTail.comp measurable_fst))
  have hvb (z : ContinuousSchedule × ℝ≥0) : ‖v z‖ ≤ 2 * ‖f‖ :=
    (norm_sub_le _ _).trans (by linarith [hIbound (continuousAdvance z.1 z.2), hIbound (continuousTail z.1)])
  let avg (j : ℕ) (a : ContinuousSchedule) := ∫ t, v (a, t) ∂cutService j
  have havgm (j : ℕ) : AEStronglyMeasurable (avg j) P₀ := by
    have hc := hcut j
    exact hv.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  have havgb (j : ℕ) (a : ContinuousSchedule) : ‖avg j a‖ ≤ 2 * ‖f‖ := by
    have hc := hcut j
    simpa [avg] using norm_integral_le_of_norm_le_const (μ := cutService j)
      (ae_of_all _ fun t => hvb (a, t))
  have havg0 (a : ContinuousSchedule) : Tendsto (avg · a) atTop (𝓝 0) := by
    have hcont : Continuous (fun t : ℝ≥0 => v (a, t)) := by
      have hs : Continuous (fun t : ℝ≥0 => continuousAdvance a t) :=
        continuous_pi fun i => continuous_const.sub continuous_id
      change Continuous (fun t => f (continuousPrefix (continuousAdvance a t) n) - I (continuousTail a))
      exact (f.continuous.comp ((continuous_continuousPrefix n).comp hs)).sub continuous_const
    have hzero : v (a, 0) = 0 := by
      have ht : continuousAdvance a 0 = continuousTail a := by funext i; simp [continuousAdvance, continuousTail]
      simp [v, ht]
    have hlim := hcont.tendsto 0
    rw [hzero] at hlim
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    have hsmall := Metric.tendsto_nhds.mp hlim (ε / 2) (half_pos hε)
    obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.mp hsmall
    let η' : ℝ≥0 := ⟨η, hη.le⟩
    have hη' : 0 < η' := hη
    have hδn := hδt.eventually_lt_const hη'
    filter_upwards [hδn] with j hj
    have hcs := hcut j
    rw [dist_zero_right]
    apply lt_of_le_of_lt _ (half_lt_self hε)
    have hAE : ∀ᵐ t ∂cutService j, t ∈ Iic (δ j) :=
      Measure.ae_mono' (Measure.smul_absolutelyContinuous (c := (F (Iic (δ j)))⁻¹))
        (ae_restrict_mem measurableSet_Iic)
    have hlt : ∀ᵐ t ∂cutService j, ‖v (a, t)‖ ≤ ε / 2 := hAE.mono fun t ht => by
      have hmem : t ∈ Metric.ball (0 : ℝ≥0) η := by
        change |(t : ℝ) - (0 : ℝ)| < η
        rw [sub_zero, abs_of_nonneg (NNReal.coe_nonneg t)]
        exact (show t ≤ δ j from ht).trans_lt hj
      have hh := hball hmem
      change dist (v (a, t)) 0 < ε / 2 at hh
      simpa only [dist_zero_right] using hh.le
    simpa [avg] using norm_integral_le_of_norm_le_const (μ := cutService j) hlt
  have hlimitB : Tendsto (fun j => ∫ a, avg j a ∂P₀) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence (μ := P₀) (fun _ => 2 * ‖f‖)
      havgm (integrable_const _) (fun j => ae_of_all _ (havgb j)) (ae_of_all _ havg0)
  have hnormB (j : ℕ) : (∫ z, g z ∂B j) / (F (Iic (δ j))).toReal =
        (∫ a, I (continuousTail a) ∂P₀) + ∫ a, avg j a ∂P₀ := by
    have hcs := hcut j
    have hBf : IsFiniteMeasure (B j) := inferInstanceAs (IsFiniteMeasure (P₀.prod (F.restrict _)))
    have hm : P₀.prod (cutService j) = (F (Iic (δ j)))⁻¹ • B j := by
      unfold cutService B
      rw [Measure.prod_smul_right]
    have hgi' : Integrable v (P₀.prod (cutService j)) :=
      Integrable.of_bound hv.aestronglyMeasurable (2 * ‖f‖) (ae_of_all _ hvb)
    have htail : Integrable (fun z : ContinuousSchedule × ℝ≥0 => I (continuousTail z.1))
        (P₀.prod (cutService j)) := Integrable.of_bound
          ((hI.comp (measurable_continuousTail.comp measurable_fst))).aestronglyMeasurable
          ‖f‖ (ae_of_all _ fun z => hIbound (continuousTail z.1))
    have hAE : ∀ᵐ z ∂(P₀.prod (cutService j)), z.1 0 = 0 := by
      apply (Measure.ae_prod_iff_ae_ae (measurable_fst hA)).mpr
      exact (ae_restrict_mem hA).mono (fun a ha => ae_of_all _ fun _ => ha)
    have hcong : (∫ z, g z ∂(P₀.prod (cutService j))) =
        ∫ z, I (continuousTail z.1) + v z ∂(P₀.prod (cutService j)) := by
      apply integral_congr_ae
      filter_upwards [hAE] with z hz
      change I (continuousAdvance z.1 (z.1 0 + z.2)) = I (continuousTail z.1) + v z
      rw [hz, zero_add]
      dsimp [v]; ring
    rw [integral_add htail hgi'] at hcong
    have htail' := integral_fun_fst (μ := P₀) (ν := cutService j) (I ∘ continuousTail)
    simp only [Function.comp_apply, probReal_univ, one_smul] at htail'
    rw [htail', integral_prod _ hgi', hm, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul] at hcong
    simpa only [div_eq_mul_inv, mul_comm] using hcong
  have hlimitB' : Tendsto (fun j => (∫ z, g z ∂B j) / (F (Iic (δ j))).toReal) atTop
      (𝓝 (∫ a, I (continuousTail a) ∂P₀)) := by
    simpa only [hnormB, add_zero] using
      (tendsto_const_nhds (x := ∫ a, I (continuousTail a) ∂P₀)).add hlimitB
  choose C hCeq hCle using hsplit
  have hCfin (j : ℕ) : IsFiniteMeasure (C j) :=
    ⟨lt_of_le_of_lt (hCle j univ) (measure_lt_top (E j) univ)⟩
  have herror (j : ℕ) : |(∫ z, g z ∂(C j)) / (F (Iic (δ j))).toReal| ≤ ‖f‖ * (P (K j)).toReal := by
    have hC' := hCfin j
    have hb := norm_integral_le_of_norm_le_const (μ := C j) (ae_of_all _ hgb)
    rw [Real.norm_eq_abs, measureReal_def] at hb
    have hle := ENNReal.toReal_mono (measure_ne_top (E j) _) (hCle j univ)
    rw [hE, ENNReal.toReal_mul] at hle
    have hd := ENNReal.toReal_pos (hF _ (hδ j)) (measure_ne_top F (Iic (δ j)))
    rw [abs_div, abs_of_pos hd]
    apply (div_le_iff₀ hd).mpr
    exact hb.trans ((mul_le_mul_of_nonneg_left hle (norm_nonneg f)).trans_eq (by unfold K; ring))
  have hlimitC : Tendsto (fun j => (∫ z, g z ∂C j) / (F (Iic (δ j))).toReal) atTop (𝓝 0) := by
    have hh := (tendsto_const_nhds (x := ‖f‖)).mul hKt
    rw [mul_zero] at hh
    refine Metric.tendsto_nhds.mpr fun ε hε => (hh.eventually_lt_const hε).mono ?_
    intro j hj
    rw [Real.dist_eq, sub_zero]
    exact (herror j).trans_lt hj
  have hlimit₁ := hratioLim.mul (tendsto_const_nhds (x := ∫ a, I a ∂P))
  have hlimit₂ : Tendsto (fun j => (∫ z, g z ∂L j) / (F (Iic (δ j))).toReal) atTop
      (𝓝 (∫ a, I (continuousTail a) ∂P₀)) := by
    refine (by simpa only [add_zero] using hlimitB'.add hlimitC : Tendsto _ atTop _).congr ?_
    intro j
    have hC' := hCfin j
    have hBf : IsFiniteMeasure (B j) := inferInstanceAs (IsFiniteMeasure (P₀.prod (F.restrict _)))
    rw [hCeq j, integral_add_measure (hgi _) (hgi _), add_div]
  exact tendsto_nhds_unique hlimit₂ (hlimit₁.congr (fun j => (hnorm j).symm))

def continuousDrop (k : ℕ) (a : ContinuousSchedule) : ContinuousSchedule := fun i => a (k + i)

theorem measurable_continuousDrop (k : ℕ) : Measurable (continuousDrop k) :=
  Measurable.of_eval (fun i => measurable_pi_apply (k + i))

def continuousZeros (k : ℕ) : Set ContinuousSchedule := {a | ∀ i < k, a i = 0}

theorem measurableSet_continuousZeros (k : ℕ) : MeasurableSet (continuousZeros k) := by
  have he : continuousZeros k = ⋂ i : Fin k, {a : ContinuousSchedule | a i = 0} := by
    ext a
    simp only [continuousZeros, mem_ofPred_eq, mem_iInter, Fin.forall_iff]
  rw [he]
  exact MeasurableSet.iInter fun i => measurableSet_eq_fun
    (measurable_pi_apply (i.val : ℕ)) measurable_const

/-- Deleting a specified prefix of zeros leaves the original law, scaled
by the probability of that prefix. -/
theorem continuousZeros_drop (P : Measure ContinuousSchedule)
    (h : (P.restrict (continuousZeros 1)).map continuousTail = P (continuousZeros 1) • P)
    (k : ℕ) : (P.restrict (continuousZeros k)).map (continuousDrop k) = (P (continuousZeros 1)) ^ k • P := by
  induction k with
  | zero =>
    have hzero : continuousZeros 0 = univ := by ext a; simp [continuousZeros]
    have hdrop : continuousDrop 0 = id := by funext a i; simp [continuousDrop]
    simp [hzero, hdrop, Measure.map_id]
  | succ k ih =>
    have hc : continuousZeros (k + 1) = (continuousDrop k) ⁻¹' continuousZeros 1 ∩ continuousZeros k := by
      ext a
      simp only [continuousZeros, mem_ofPred_eq, mem_inter_iff, mem_preimage, continuousDrop]
      constructor
      · intro ha
        exact ⟨fun i hi => ha (k + i) (by omega), fun i hi => ha i (by omega)⟩
      · rintro ⟨h₁, hk⟩ i hi
        by_cases hlt : i < k
        · exact hk i hlt
        · have hi' : i = k := by omega
          simpa [hi'] using h₁ 0 (by omega)
    have hmap : continuousDrop (k + 1) = continuousTail ∘ continuousDrop k := by
      funext a i
      simp [continuousDrop, continuousTail, Nat.add_assoc, Nat.add_comm 1 i]
    rw [hmap, hc, ← Measure.restrict_restrict ((measurable_continuousDrop k) (measurableSet_continuousZeros 1)),
      ← Measure.map_map measurable_continuousTail (measurable_continuousDrop k),
      ← Measure.restrict_map (measurable_continuousDrop k) (measurableSet_continuousZeros 1), ih,
      Measure.restrict_smul, Measure.map_smul _ measurable_continuousTail.aemeasurable, h, smul_smul, pow_succ]

/-- The law of the tail on the event of exactly `k` leading zeros factors
into a geometric weight and the law conditioned on a positive first time. -/
theorem continuous_exact_zeros_drop (P : Measure ContinuousSchedule)
    (h : (P.restrict (continuousZeros 1)).map continuousTail = P (continuousZeros 1) • P)
    (k : ℕ) :
    (P.restrict (continuousZeros k \ continuousZeros (k + 1))).map (continuousDrop k) =
      (P (continuousZeros 1)) ^ k • P.restrict (continuousZeros 1)ᶜ := by
  have hc : continuousZeros k \ continuousZeros (k + 1) =
      ((continuousDrop k) ⁻¹' (continuousZeros 1)ᶜ) ∩ continuousZeros k := by
    ext a
    simp only [continuousZeros, mem_ofPred_eq, Set.mem_sdiff, mem_inter_iff, mem_preimage,
      mem_compl_iff, continuousDrop]
    constructor
    · rintro ⟨h, hk⟩
      refine ⟨fun h₁ => hk (fun i hi => ?_), h⟩
      by_cases hlt : i < k
      · exact h i hlt
      · have hi' : i = k := by omega
        simpa [hi'] using h₁ 0 (by omega)
    · rintro ⟨h₁, hk⟩
      exact ⟨hk, fun h => h₁ (fun i hi => h (k + i) (by omega))⟩
  rw [hc, ← Measure.restrict_restrict ((measurable_continuousDrop k) (measurableSet_continuousZeros 1).compl),
    ← Measure.restrict_map (measurable_continuousDrop k) (measurableSet_continuousZeros 1).compl,
    continuousZeros_drop P h, Measure.restrict_smul]

theorem continuousZeros_one : continuousZeros 1 = {a : ContinuousSchedule | a 0 = 0} := by
  ext a
  constructor
  · intro ha
    exact ha 0 (by omega)
  · intro ha i hi
    rw [show i = 0 by omega]
    exact ha

/-- Leading-zero counts are geometric, including the count zero. -/
theorem continuous_exact_zeros_mass (P : Measure ContinuousSchedule) [IsProbabilityMeasure P]
    (h : (P.restrict (continuousZeros 1)).map continuousTail = P (continuousZeros 1) • P)
    (k : ℕ) : P (continuousZeros k \ continuousZeros (k + 1)) =
      (P (continuousZeros 1)) ^ k * (1 - P (continuousZeros 1)) := by
  have hh := congrArg (fun R : Measure ContinuousSchedule => R univ) (continuous_exact_zeros_drop P h k)
  rw [Measure.map_apply (measurable_continuousDrop k) MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply_univ, Measure.smul_apply, Measure.restrict_apply_univ,
    measure_compl (measurableSet_continuousZeros 1) (measure_ne_top _ _), measure_univ,
    smul_eq_mul] at hh
  exact hh

end FifoFeedback
