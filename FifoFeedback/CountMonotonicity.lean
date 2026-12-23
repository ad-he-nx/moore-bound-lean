module

public import FifoFeedback.CountShift

@[expose] public section

set_option backward.privateInPublic true


/-! # Service monotonicity from the one-point shift relation -/

namespace FifoFeedback

open MeasureTheory Set
open scoped ENNReal

/-- First positive slot within a finite window. The value on a window with
no points is immaterial to any one-point contribution. -/
def firstWithin : ℕ → CountSchedule → ℕ
  | 0, _ => 0
  | t + 1, g => if g 0 = 0 then firstWithin t (countShift 1 g) + 1 else 1

private theorem measurable_firstWithin (t : ℕ) : Measurable (firstWithin t) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    have h0 : MeasurableSet {g : CountSchedule | g 0 = 0} :=
      (measurable_pi_apply 0) (measurableSet_singleton 0)
    exact (Measurable.ite h0 ((ih.comp (countShift_measurable 1)).add_const 1) measurable_const)

private noncomputable def transport (t : ℕ) (μ : Measure CountSchedule)
    (v : CountSchedule → ℝ≥0∞) : Measure CountSchedule :=
  (μ.withDensity v).map (countShift t)

private theorem lintegral_transport (t : ℕ) (μ : Measure CountSchedule)
    {v f : CountSchedule → ℝ≥0∞} (hv : Measurable v) (hf : Measurable f) :
    ∫⁻ g, f g ∂(transport t μ v) = ∫⁻ g, v g * f (countShift t g) ∂μ := by
  rw [transport, lintegral_map hf (countShift_measurable t)]
  exact lintegral_withDensity_eq_lintegral_mul _ hv (hf.comp (countShift_measurable t))

private theorem transport_comp (t u : ℕ) (μ : Measure CountSchedule)
    {v w : CountSchedule → ℝ≥0∞} (hv : Measurable v) (hw : Measurable w) :
    transport u (transport t μ v) w =
      transport (t + u) μ (fun g => v g * w (countShift t g)) := by
  apply Measure.ext_of_lintegral
  intro f hf
  have hm : Measurable (fun g => w g * f (countShift u g)) :=
    hw.mul (hf.comp (countShift_measurable u))
  have hvw : Measurable (fun g => v g * w (countShift t g)) :=
    hv.mul (hw.comp (countShift_measurable t))
  rw [lintegral_transport u (transport t μ v) hw hf, lintegral_transport t μ hv hm,
    lintegral_transport (t + u) μ hvw hf]
  apply lintegral_congr
  intro g
  have hs : countShift u (countShift t g) = countShift (t + u) g := by
    funext i
    simp only [countShift, Nat.add_assoc]
  rw [← hs, mul_assoc]

private theorem transport_add (t : ℕ) (μ : Measure CountSchedule)
    {v w : CountSchedule → ℝ≥0∞} (hv : Measurable v) (hw : Measurable w) :
    transport t μ (fun g => v g + w g) = transport t μ v + transport t μ w := by
  apply Measure.ext_of_lintegral
  intro f hf
  have hsum : Measurable (fun g => v g + w g) := hv.add hw
  rw [lintegral_transport _ _ hsum hf, lintegral_add_measure,
    lintegral_transport _ _ hv hf, lintegral_transport _ _ hw hf]
  simp_rw [add_mul]
  have hprod : Measurable (fun g => v g * f (countShift t g)) :=
    hv.mul (hf.comp (countShift_measurable t))
  exact lintegral_add_left hprod _

private theorem transport_smul (t : ℕ) (μ : Measure CountSchedule) (r : ℝ≥0∞)
    {v : CountSchedule → ℝ≥0∞} (hv : Measurable v) :
    transport t μ (fun g => r * v g) = r • transport t μ v := by
  unfold transport
  rw [show (fun g => r * v g) = r • v from rfl, withDensity_smul _ hv, Measure.map_smul]
  exact (countShift_measurable t).aemeasurable

private theorem transport_smul_measure (t : ℕ) (μ : Measure CountSchedule) (r : ℝ≥0∞)
    (v : CountSchedule → ℝ≥0∞) :
    transport t (r • μ) v = r • transport t μ v := by
  unfold transport
  rw [withDensity_smul_measure, Measure.map_smul]
  exact (countShift_measurable t).aemeasurable

private theorem transport_mono (t : ℕ) (μ : Measure CountSchedule)
    {v w : CountSchedule → ℝ≥0∞} (h : ∀ g, v g ≤ w g) :
    transport t μ v ≤ transport t μ w :=
  Measure.map_mono (withDensity_mono (ae_of_all _ h)) (countShift_measurable t)

private noncomputable def fullWeight (p : ℝ≥0∞) (t : ℕ) (g : CountSchedule) : ℝ≥0∞ :=
  p⁻¹ ^ countThrough t g

private theorem measurable_fullWeight (p : ℝ≥0∞) (t : ℕ) :
    Measurable (fullWeight p t) :=
  weight_measurable p t

private noncomputable def zeroWeight (t : ℕ) (g : CountSchedule) : ℝ≥0∞ :=
  if countThrough t g = 0 then 1 else 0

private noncomputable def posWeight (p : ℝ≥0∞) (t : ℕ) (g : CountSchedule) : ℝ≥0∞ :=
  if countThrough t g = 0 then 0 else fullWeight p t g

noncomputable def pointWeight (f : PMF ℕ) (t : ℕ) (g : CountSchedule) : ℝ≥0∞ :=
  f (t - firstWithin t g)

private noncomputable def oneWeight (f : PMF ℕ) (p : ℝ≥0∞) (t : ℕ)
    (g : CountSchedule) : ℝ≥0∞ :=
  if countThrough t g = 1 then p⁻¹ * pointWeight f t g else 0

private theorem measurable_zeroWeight (t : ℕ) : Measurable (zeroWeight t) :=
  Measurable.ite ((countThrough_measurable t) (measurableSet_singleton 0)) measurable_const measurable_const

private theorem measurable_posWeight (p : ℝ≥0∞) (t : ℕ) : Measurable (posWeight p t) :=
  Measurable.ite ((countThrough_measurable t) (measurableSet_singleton 0)) measurable_const
    (weight_measurable p t)

theorem measurable_pointWeight (f : PMF ℕ) (t : ℕ) : Measurable (pointWeight f t) :=
  (measurable_of_countable (fun j : ℕ => f (t - j))).comp (measurable_firstWithin t)

private theorem measurable_oneWeight (f : PMF ℕ) (p : ℝ≥0∞) (t : ℕ) :
    Measurable (oneWeight f p t) :=
  Measurable.ite ((countThrough_measurable t) (measurableSet_singleton 1))
    (measurable_const.mul (measurable_pointWeight f t)) measurable_const

private noncomputable def zeroShift (t : ℕ) (μ : Measure CountSchedule) : Measure CountSchedule :=
  transport t μ (zeroWeight t)

private noncomputable def posShift (p : ℝ≥0∞) (t : ℕ) (μ : Measure CountSchedule) :
    Measure CountSchedule :=
  transport t μ (posWeight p t)

private noncomputable def oneShift (f : PMF ℕ) (p : ℝ≥0∞) (t : ℕ) (μ : Measure CountSchedule) :
    Measure CountSchedule :=
  transport t μ (oneWeight f p t)

private theorem weightedShift_split (p : ℝ≥0∞) (t : ℕ) (μ : Measure CountSchedule) :
    weightedShift p t μ = zeroShift t μ + posShift p t μ := by
  rw [zeroShift, posShift, ← transport_add _ _ (measurable_zeroWeight t) (measurable_posWeight p t)]
  change transport t μ (fullWeight p t) = _
  congr 1
  funext g
  by_cases hg : countThrough t g = 0 <;> simp [zeroWeight, posWeight, fullWeight, hg]

private theorem countThrough_one (g : CountSchedule) : countThrough 1 g = g 0 := by
  simp [countThrough]

private theorem posShift_succ (p : ℝ≥0∞) (t : ℕ) (μ : Measure CountSchedule) :
    posShift p (1 + t) μ =
      posShift p t (weightedShift p 1 μ) + zeroShift t (posShift p 1 μ) := by
  unfold posShift zeroShift
  change transport (1 + t) μ (posWeight p (1 + t)) =
    transport t (transport 1 μ (fullWeight p 1)) (posWeight p t) +
      transport t (transport 1 μ (posWeight p 1)) (zeroWeight t)
  have h₁ : Measurable (fun g => fullWeight p 1 g * posWeight p t (countShift 1 g)) :=
    (measurable_fullWeight p 1).mul ((measurable_posWeight p t).comp (countShift_measurable 1))
  have h₂ : Measurable (fun g => posWeight p 1 g * zeroWeight t (countShift 1 g)) :=
    (measurable_posWeight p 1).mul ((measurable_zeroWeight t).comp (countShift_measurable 1))
  rw [transport_comp _ _ _ (measurable_fullWeight p 1) (measurable_posWeight p t),
    transport_comp _ _ _ (measurable_posWeight p 1) (measurable_zeroWeight t),
    ← transport_add _ _ h₁ h₂]
  congr 1
  funext g
  have hs := countThrough_add 1 t g
  by_cases hx : countThrough t (countShift 1 g) = 0
  · by_cases hy : countThrough 1 g = 0 <;>
      simp [posWeight, zeroWeight, fullWeight, hs, hx, hy]
  · simp [posWeight, zeroWeight, fullWeight, hs, hx, pow_add]

private theorem oneShift_succ_le (f : PMF ℕ) (p : ℝ≥0∞) (t : ℕ) (μ : Measure CountSchedule) :
    oneShift f p (1 + t) μ ≤
      oneShift f p t (weightedShift p 1 μ) + f t • zeroShift t (posShift p 1 μ) := by
  unfold oneShift zeroShift posShift
  change transport (1 + t) μ (oneWeight f p (1 + t)) ≤
    transport t (transport 1 μ (fullWeight p 1)) (oneWeight f p t) +
      f t • transport t (transport 1 μ (posWeight p 1)) (zeroWeight t)
  rw [transport_comp _ _ _ (measurable_fullWeight p 1) (measurable_oneWeight f p t),
    transport_comp _ _ _ (measurable_posWeight p 1) (measurable_zeroWeight t)]
  let u (g : CountSchedule) := fullWeight p 1 g * oneWeight f p t (countShift 1 g)
  let v (g : CountSchedule) := posWeight p 1 g * zeroWeight t (countShift 1 g)
  have hu : Measurable u :=
    (weight_measurable p 1).mul ((measurable_oneWeight f p t).comp (countShift_measurable 1))
  have hv : Measurable v :=
    (measurable_posWeight p 1).mul ((measurable_zeroWeight t).comp (countShift_measurable 1))
  have hfv : Measurable (fun g => f t * v g) := measurable_const.mul hv
  change transport (1 + t) μ (oneWeight f p (1 + t)) ≤
    transport (1 + t) μ u + f t • transport (1 + t) μ v
  rw [← transport_smul _ _ _ hv, ← transport_add _ _ hu hfv]
  apply transport_mono
  intro g
  by_cases hM : countThrough (1 + t) g = 1
  · have hs := countThrough_add 1 t g
    by_cases h0 : countThrough 1 g = 0
    · have htail : countThrough t (countShift 1 g) = 1 := by omega
      have hfirst : firstWithin (1 + t) g = firstWithin t (countShift 1 g) + 1 := by
        rw [countThrough_one] at h0
        simp only [Nat.add_comm 1 t, firstWithin, h0, if_true]
      have htime : 1 + t - firstWithin (1 + t) g = t - firstWithin t (countShift 1 g) := by omega
      simp [oneWeight, pointWeight, fullWeight, posWeight, hM, h0, htail, htime, u, v]
    · have h1 : countThrough 1 g = 1 := by omega
      have htail : countThrough t (countShift 1 g) = 0 := by omega
      have hfirst : firstWithin (1 + t) g = 1 := by
        rw [countThrough_one] at h0
        simp only [Nat.add_comm 1 t, firstWithin, if_neg h0]
      have htime : 1 + t - firstWithin (1 + t) g = t := by omega
      simp [oneWeight, pointWeight, fullWeight, posWeight, zeroWeight, hM, h1, htail,
        htime, u, v, mul_comm]
  · simp [oneWeight, hM]

/-- The actual service weight in the remainder of the balance equation. -/
noncomputable def serviceRemainder (μ : Measure CountSchedule) (f : PMF ℕ)
    (t k : ℕ) (A : Set CountSchedule) : ℝ≥0∞ :=
  ∫⁻ g in (countThrough t) ⁻¹' {k} ∩ (countShift t) ⁻¹' A, pointWeight f t g ∂μ

private theorem zeroShift_apply (t : ℕ) (μ : Measure CountSchedule) {A : Set CountSchedule}
    (hA : MeasurableSet A) :
    zeroShift t μ A = countShiftTerm μ t 0 A := by
  have hB := (countShift_measurable t) hA
  have hc := (countThrough_measurable t) (measurableSet_singleton (0 : ℕ))
  rw [zeroShift, transport, Measure.map_apply (countShift_measurable t) hA, withDensity_apply _ hB,
    countShiftTerm]
  have heq : zeroWeight t = ((countThrough t) ⁻¹' {0}).indicator (1 : CountSchedule → ℝ≥0∞) := by
    funext g
    simp [zeroWeight, Set.indicator]
  rw [heq, lintegral_indicator_one hc, Measure.restrict_apply hc]

private theorem oneShift_apply (f : PMF ℕ) (p : ℝ≥0∞) (t : ℕ) (μ : Measure CountSchedule)
    {A : Set CountSchedule} (hA : MeasurableSet A) :
    oneShift f p t μ A = p⁻¹ * serviceRemainder μ f t 1 A := by
  have hB := (countShift_measurable t) hA
  have hc := (countThrough_measurable t) (measurableSet_singleton (1 : ℕ))
  rw [oneShift, transport, Measure.map_apply (countShift_measurable t) hA, withDensity_apply _ hB,
    serviceRemainder]
  have heq : oneWeight f p t = ((countThrough t) ⁻¹' {1}).indicator (fun g => p⁻¹ * pointWeight f t g) := by
    funext g
    simp [oneWeight, Set.indicator]
  rw [heq, lintegral_indicator hc, Measure.restrict_restrict hc, lintegral_const_mul _
    (measurable_pointWeight f t)]

private theorem posShift_pos {p r : ℝ≥0∞} {μ : Measure CountSchedule} [IsProbabilityMeasure μ]
    (hr : 1 < r) (heig : ∀ t, weightedShift p t μ = r ^ t • μ)
    {t : ℕ} (ht : 0 < t) : posShift p t μ univ ≠ 0 := by
  intro hz
  have h := congrArg (fun M : Measure CountSchedule => M univ) (weightedShift_split p t μ)
  rw [heig, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one, Measure.add_apply, hz, add_zero] at h
  have hle : zeroShift t μ univ ≤ 1 := by
    rw [zeroShift_apply _ _ MeasurableSet.univ, countShiftTerm, ← measure_univ (μ := μ)]
    exact measure_mono (subset_univ _)
  exact (not_le_of_gt (one_lt_pow₀ hr (Nat.ne_of_gt ht))) (h.trans_le hle)

private theorem posShift_ne_top {p r : ℝ≥0∞} {μ : Measure CountSchedule} [IsProbabilityMeasure μ]
    (hr : r ≠ ⊤) (heig : ∀ t, weightedShift p t μ = r ^ t • μ) (t : ℕ) :
    posShift p t μ univ ≠ ⊤ := by
  have h := congrArg (fun M : Measure CountSchedule => M univ) (weightedShift_split p t μ)
  rw [heig, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one, Measure.add_apply] at h
  have hfin : zeroShift t μ univ + posShift p t μ univ ≠ ⊤ := h ▸ ENNReal.pow_ne_top hr
  exact (ENNReal.add_ne_top.mp hfin).2

/-- Under the balance identity with the actual service remainder, normalized
slotted service mass is nonincreasing. -/
theorem countBalance_antitone {p : ℝ≥0∞} {μ : Measure CountSchedule} [IsProbabilityMeasure μ]
    {f q : PMF ℕ} (hb : CountBalance p μ f q)
    (hrem : ∀ t k A, MeasurableSet A → hb.remainder t k A = serviceRemainder μ f t k A)
    (hp0 : p ≠ 0) (hp1 : p < 1)
    (hL : ∃ L : ℕ, 0 < L ∧ f L ≠ 0) (hq1 : q 1 ≠ 0) :
    Antitone f := by
  obtain ⟨r, hr, hrf, heig, htilt⟩ := countBalance_tilt hb hp0 hp1 hL hq1
  have hpT : p ≠ ⊤ := ne_of_lt (hp1.trans ENNReal.one_lt_top)
  have hone (t : ℕ) : oneShift f p t μ = f t • posShift p t μ := by
    ext A hA
    rw [oneShift_apply _ _ _ _ hA, Measure.smul_apply, smul_eq_mul]
    have h := hb.equation t 0 A hA
    simp only [htilt, Finset.sum_range_one, pow_zero, one_mul, Nat.zero_add, hrem _ _ _ hA] at h
    have hsplit := congrArg (fun M : Measure CountSchedule => M A) (weightedShift_split p t μ)
    rw [heig, Measure.smul_apply, smul_eq_mul, Measure.add_apply, zeroShift_apply _ _ hA] at hsplit
    have heq : (p * f t) * countShiftTerm μ t 0 A + (p * f t) * posShift p t μ A =
        (p * f t) * countShiftTerm μ t 0 A + serviceRemainder μ f t 1 A := by
      calc
        _ = (p * f t) * (countShiftTerm μ t 0 A + posShift p t μ A) := (mul_add ..).symm
        _ = (p * f t) * (r ^ t * μ A) := congrArg ((p * f t) * ·) hsplit.symm
        _ = p * r ^ t * f t * μ A := by ac_rfl
        _ = _ := h
    have hfin : (p * f t) * countShiftTerm μ t 0 A ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top hpT (f.apply_ne_top t)) (measure_ne_top _ _)
    have hcancel := (ENNReal.add_right_inj hfin).mp heq
    rw [← hcancel, mul_assoc, ENNReal.inv_mul_cancel_left hp0 hpT]
  apply antitone_nat_of_succ_le
  intro t
  have h := oneShift_succ_le f p t μ
  rw [hone, heig 1, pow_one] at h
  rw [show oneShift f p t (r • μ) = r • oneShift f p t μ from transport_smul_measure _ _ _ _,
    hone] at h
  have hsplit := posShift_succ p t μ
  rw [heig 1, pow_one,
    show posShift p t (r • μ) = r • posShift p t μ from transport_smul_measure _ _ _ _] at hsplit
  have hright :
      r • (f t • posShift p t μ) + f t • zeroShift t (posShift p 1 μ) =
        f t • posShift p (1 + t) μ := by
    rw [hsplit, smul_add, smul_smul, smul_smul, mul_comm r]
  rw [hright] at h
  have hu := Measure.le_iff'.mp h univ
  rw [Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul] at hu
  have hn := posShift_pos hr heig (t := 1 + t) (by omega)
  have hf := posShift_ne_top hrf heig (1 + t)
  have hm := mul_le_mul' hu (le_refl ((posShift p (1 + t) μ univ)⁻¹))
  simp only [mul_assoc, ENNReal.mul_inv_cancel hn hf, mul_one] at hm
  simpa only [Nat.add_comm 1 t] using hm

end FifoFeedback
