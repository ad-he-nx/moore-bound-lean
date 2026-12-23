module

public import FifoFeedback.MapProbability

public import FifoFeedback.ContinuousDeficit
public import FifoFeedback.ContinuousKLContact

@[expose] public section


/-! # Service-floor normalization of continuous FIFO blocks -/

namespace FifoFeedback

open MeasureTheory InformationTheory Filter Set
open scoped NNReal ENNReal

/-- Essential lower endpoint of the service law. -/
noncomputable def continuousServiceFloor (F : Measure ℝ≥0) : ℝ≥0 :=
  sInf F.support

theorem continuousServiceFloor_le_ae (F : Measure ℝ≥0) :
    ∀ᵐ s ∂F, continuousServiceFloor F ≤ s := by
  have h : ∀ᵐ s ∂F, s ∈ F.support := Measure.support_mem_ae
  exact h.mono fun _ hs => csInf_le (OrderBot.bddBelow _) hs

noncomputable def continuousNormalizeService (F : Measure ℝ≥0) : Measure ℝ≥0 :=
  F.map (fun s => s - continuousServiceFloor F)

instance (F : Measure ℝ≥0) [IsProbabilityMeasure F] :
    IsProbabilityMeasure (continuousNormalizeService F) :=
  FifoFeedback.probability_map (measurable_id.sub measurable_const).aemeasurable

theorem continuousNormalizeService_ne_zero_Iic (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    {δ : ℝ≥0} (hδ : 0 < δ) :
    continuousNormalizeService F (Iic δ) ≠ 0 := by
  let b := continuousServiceFloor F
  have hne : F.support.Nonempty := by
    have h : ∀ᵐ s ∂F, s ∈ F.support := Measure.support_mem_ae
    obtain ⟨s, hs⟩ := h.exists
    exact ⟨s, hs⟩
  have hb : b < b + δ := lt_add_of_pos_right b hδ
  obtain ⟨s, hs, hsmall⟩ := exists_lt_of_csInf_lt hne hb
  rw [Measure.support_eq_forall_isOpen] at hs
  have hpos : F (Iio (b + δ)) ≠ 0 := (hs _ hsmall isOpen_Iio).ne'
  have hm : Measurable (fun s : ℝ≥0 => s - b) := measurable_id.sub measurable_const
  rw [continuousNormalizeService, Measure.map_apply hm measurableSet_Iic]
  refine ne_zero_of_lt ((pos_iff_ne_zero.mpr hpos).trans_le (measure_mono ?_))
  intro t ht
  change t < b + δ at ht
  exact tsub_le_iff_right.mpr (by simpa only [add_comm] using ht.le)

theorem continuousNormalizeService_translate (F : Measure ℝ≥0) :
    continuousServiceTranslate (continuousNormalizeService F) (continuousServiceFloor F) = F := by
  let b := continuousServiceFloor F
  have hadd : Measurable (fun s : ℝ≥0 => b + s) := measurable_const.add measurable_id
  have hsub : Measurable (fun s : ℝ≥0 => s - b) := measurable_id.sub measurable_const
  unfold continuousServiceTranslate continuousNormalizeService
  rw [Measure.map_map hadd hsub]
  have h : (fun s : ℝ≥0 => b + (s - b)) =ᵐ[F] id := by
    filter_upwards [continuousServiceFloor_le_ae F] with s hs
    rw [add_comm, tsub_add_cancel_of_le hs]
    rfl
  simpa only [Measure.map_id, Function.comp_def] using Measure.map_congr h

/-- The maximum over earlier normalized arrivals restores order after removing
the service floor from the timestamps. -/
def continuousNormalizeArrivals (b : ℝ≥0) : {n : ℕ} → ContinuousBlock n → ContinuousBlock n
  | 0, _ => ()
  | n + 1, a =>
    let p := continuousNormalizeArrivals b a.1
    (p, max (continuousLast p) (a.2 - (n : ℝ≥0) * b))

@[fun_prop]
theorem measurable_continuousNormalizeArrivals (b : ℝ≥0) (n : ℕ) :
    Measurable (@continuousNormalizeArrivals b n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have h := ih.comp (measurable_fst : Measurable (Prod.fst : ContinuousBlock n × ℝ≥0 → _))
    exact h.prodMk (((measurable_continuousLast n).comp h).max
      (measurable_snd.sub measurable_const))

theorem continuousNormalizeArrivals_ordered (b : ℝ≥0) {n : ℕ} (a : ContinuousBlock n) :
    continuousOrdered (continuousNormalizeArrivals b a) := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨ih a.1, le_max_left _ _⟩

def continuousInflateDepartures (b : ℝ≥0) : {n : ℕ} → ContinuousBlock n → ContinuousBlock n
  | 0, _ => ()
  | n + 1, d => (continuousInflateDepartures b d.1, d.2 + ((n + 1 : ℕ) : ℝ≥0) * b)

def continuousNormalizeDepartures (b : ℝ≥0) : {n : ℕ} → ContinuousBlock n → ContinuousBlock n
  | 0, _ => ()
  | n + 1, d => (continuousNormalizeDepartures b d.1, d.2 - ((n + 1 : ℕ) : ℝ≥0) * b)

@[fun_prop]
theorem measurable_continuousInflateDepartures (b : ℝ≥0) (n : ℕ) :
    Measurable (@continuousInflateDepartures b n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact (ih.comp measurable_fst).prodMk (measurable_snd.add measurable_const)

@[fun_prop]
theorem measurable_continuousNormalizeDepartures (b : ℝ≥0) (n : ℕ) :
    Measurable (@continuousNormalizeDepartures b n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact (ih.comp measurable_fst).prodMk (measurable_snd.sub measurable_const)

theorem continuousNormalizeDepartures_inflate (b : ℝ≥0) {n : ℕ} (d : ContinuousBlock n) :
    continuousNormalizeDepartures b (continuousInflateDepartures b d) = d := by
  induction n with
  | zero => cases d; rfl
  | succ n ih =>
    change (continuousNormalizeDepartures b (continuousInflateDepartures b d.1),
      d.2 + ((n + 1 : ℕ) : ℝ≥0) * b - ((n + 1 : ℕ) : ℝ≥0) * b) = d
    rw [ih, add_tsub_cancel_right]

def continuousMapBlock (f : ℝ≥0 → ℝ≥0) : {n : ℕ} → ContinuousBlock n → ContinuousBlock n
  | 0, _ => ()
  | _ + 1, a => (continuousMapBlock f a.1, f a.2)

@[fun_prop]
theorem measurable_continuousMapBlock {f : ℝ≥0 → ℝ≥0} (hf : Measurable f) (n : ℕ) :
    Measurable (@continuousMapBlock f n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact (ih.comp measurable_fst).prodMk (hf.comp measurable_snd)

theorem continuousServices_map (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    {f : ℝ≥0 → ℝ≥0} (hf : Measurable f) (n : ℕ) :
    (continuousServices F n).map (continuousMapBlock f) = continuousServices (F.map f) n := by
  induction n with
  | zero =>
    change (Measure.dirac ()).map (fun _ : Unit => ()) = Measure.dirac ()
    exact Measure.map_dirac' measurable_const ()
  | succ n ih =>
    change ((continuousServices F n).prod F).map
      (Prod.map (continuousMapBlock f) f) = (continuousServices (F.map f) n).prod (F.map f)
    rw [← Measure.map_prod_map _ _ (measurable_continuousMapBlock hf n) hf, ih]

private theorem continuousLast_inflate (b : ℝ≥0) {n : ℕ} (d : ContinuousBlock n) :
    continuousLast (continuousInflateDepartures b d) = continuousLast d + (n : ℝ≥0) * b := by
  cases n with
  | zero => simp [continuousLast]
  | succ n => rfl

theorem max_tsub_add_of_le (a t c : ℝ≥0) :
    max (a - t) c + t = max a (c + t) := by
  by_cases h : a ≤ t
  · rw [tsub_eq_zero_of_le h, max_eq_right zero_le, max_eq_right (h.trans le_add_self)]
  · have ht := le_of_not_ge h
    rw [← max_add_add_right, tsub_add_cancel_of_le ht]

theorem continuousDeparture_normalize (b : ℝ≥0) {n : ℕ} (a s : ContinuousBlock n) :
    continuousDeparture a (continuousMapBlock (fun t => b + t) s) =
      continuousInflateDepartures b (continuousDeparture (continuousNormalizeArrivals b a) s) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [continuousDeparture, continuousNormalizeArrivals, continuousMapBlock,
      continuousInflateDepartures]
    rw [ih, continuousLast_inflate]
    congr 1
    let p := continuousNormalizeArrivals b a.1
    let d := continuousDeparture p s.1
    change max a.2 (continuousLast d + (n : ℝ≥0) * b) + (b + s.2) =
      max (max (continuousLast p) (a.2 - (n : ℝ≥0) * b)) (continuousLast d) + s.2 +
        ((n + 1 : ℕ) : ℝ≥0) * b
    rw [max_comm (continuousLast p), max_assoc,
      max_eq_right (continuousLast_le_departure p s.1), ← max_tsub_add_of_le, Nat.cast_succ,
      add_mul, one_mul]
    ac_rfl

theorem continuousOutput_normalize (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (b : ℝ≥0) {n : ℕ} (P : Measure (ContinuousBlock n)) [IsFiniteMeasure P] :
    (continuousOutput (continuousServiceTranslate F b) P).map (continuousNormalizeDepartures b) =
      continuousOutput F (P.map (continuousNormalizeArrivals b)) := by
  have ht : Measurable (fun s : ℝ≥0 => b + s) := measurable_const.add measurable_id
  have hm := measurable_continuousMapBlock ht n
  have ha := measurable_continuousNormalizeArrivals b n
  unfold continuousOutput continuousServiceTranslate
  have hs := Measure.map_prod_map P (continuousServices F n) (measurable_id (α := ContinuousBlock n)) hm
  rw [Measure.map_id] at hs
  rw [← continuousServices_map F ht n, hs]
  rw [Measure.map_map (measurable_continuousDeparture n) (measurable_id.prodMap hm),
    Measure.map_map (measurable_continuousNormalizeDepartures b n)
      ((measurable_continuousDeparture n).comp (measurable_id.prodMap hm))]
  have hp := Measure.map_prod_map P (continuousServices F n) ha (measurable_id (α := ContinuousBlock n))
  rw [Measure.map_id] at hp
  rw [hp, Measure.map_map (measurable_continuousDeparture n) (ha.prodMap measurable_id)]
  congr 1
  funext z
  change continuousNormalizeDepartures b
    (continuousDeparture z.1 (continuousMapBlock (fun t => b + t) z.2)) =
    continuousDeparture (continuousNormalizeArrivals b z.1) z.2
  rw [continuousDeparture_normalize, continuousNormalizeDepartures_inflate]

theorem continuousSums_translate (b : ℝ≥0) {n : ℕ} (g : ContinuousBlock n) :
    continuousSums (continuousMapBlock (fun t => b + t) g) =
      continuousInflateDepartures b (continuousSums g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [continuousSums, continuousMapBlock, continuousInflateDepartures]
    rw [ih, continuousLast_inflate]
    congr 1
    rw [Nat.cast_succ, add_mul, one_mul]
    ac_rfl

theorem continuousIidDepartures_normalize (Q : Measure ℝ≥0) [IsProbabilityMeasure Q]
    (b : ℝ≥0) (n : ℕ) :
    (continuousIidDepartures (continuousServiceTranslate Q b) n).map
      (continuousNormalizeDepartures b) = continuousIidDepartures Q n := by
  have ht : Measurable (fun s : ℝ≥0 => b + s) := measurable_const.add measurable_id
  have hm := measurable_continuousMapBlock ht n
  unfold continuousIidDepartures continuousServiceTranslate
  rw [← continuousServices_map Q ht n,
    Measure.map_map (measurable_continuousSums n) hm,
    Measure.map_map (measurable_continuousNormalizeDepartures b n)
      ((measurable_continuousSums n).comp hm)]
  congr 1
  funext z
  change continuousNormalizeDepartures b (continuousSums (continuousMapBlock (fun t => b + t) z)) =
    continuousSums z
  rw [continuousSums_translate, continuousNormalizeDepartures_inflate]

theorem continuousCode_normalized_divergence {n M : ℕ} (c : ContinuousCode n M)
    (F Q : Measure ℝ≥0) [IsProbabilityMeasure F] [IsProbabilityMeasure Q]
    (b : ℝ≥0) (hc : c.permitted .none) :
    klDiv (continuousOutput F (c.arrivalLaw.map (continuousNormalizeArrivals b)))
      (continuousIidDepartures Q n) ≤
    klDiv (ContinuousCode.outputLaw c (continuousServiceTranslate F b))
      (continuousIidDepartures (continuousServiceTranslate Q b) n) := by
  letI : IsProbabilityMeasure (continuousServiceTranslate F b) := FifoFeedback.probability_map
    (measurable_const.add measurable_id : Measurable (fun s : ℝ≥0 => b + s)).aemeasurable
  letI : IsProbabilityMeasure (continuousServiceTranslate Q b) := FifoFeedback.probability_map
    (measurable_const.add measurable_id : Measurable (fun s : ℝ≥0 => b + s)).aemeasurable
  have hd := klDiv_map_le (c.outputLaw (continuousServiceTranslate F b))
    (continuousIidDepartures (continuousServiceTranslate Q b) n)
    (measurable_continuousNormalizeDepartures b n)
  unfold ContinuousCode.outputLaw Measure.snd at hd
  rw [c.jointLaw_snd_of_permitted (continuousServiceTranslate F b) hc,
    continuousOutput_normalize, continuousIidDepartures_normalize] at hd
  simpa only [ContinuousCode.outputLaw, Measure.snd,
    c.jointLaw_snd_of_permitted (continuousServiceTranslate F b) hc] using hd

end FifoFeedback
