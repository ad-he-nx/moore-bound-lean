module

public import FifoFeedback.ContinuousCountBalance
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

set_option backward.privateInPublic true


/-! # The Fourier obstruction to a staircase continuous service density -/

namespace FifoFeedback

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators

private def serviceCell (d : ℝ≥0) (n : ℕ) : Set ℝ≥0 :=
  Ico ((n : ℝ≥0) * d) (((n + 1 : ℕ) : ℝ≥0) * d)

private theorem serviceCell_iUnion (d : ℝ≥0) (hd : 0 < d) : (⋃ n, serviceCell d n) = univ := by
  ext x
  simp only [mem_iUnion, mem_univ, iff_true, serviceCell, mem_Ico]
  let n := ⌊x / d⌋₊
  have h₀ : (n : ℝ≥0) ≤ x / d := Nat.floor_le (show 0 ≤ x / d from zero_le)
  have h₁ : x / d < ((n + 1 : ℕ) : ℝ≥0) := by
    rw [Nat.cast_succ]
    exact Nat.lt_floor_add_one (x / d)
  exact ⟨n, (le_div_iff₀ hd).mp h₀, (div_lt_iff₀ hd).mp h₁⟩

private theorem serviceCell_disjoint (d : ℝ≥0) :
    Pairwise (fun n m => Disjoint (serviceCell d n) (serviceCell d m)) := by
  intro n m hn
  apply Set.disjoint_left.mpr
  intro x hx hy
  rcases lt_or_gt_of_ne hn with h | h
  · have he : (((n + 1 : ℕ) : ℝ≥0) * d) ≤ (m : ℝ≥0) * d :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt h) zero_le
    exact (not_lt_of_ge (he.trans hy.1)) hx.2
  · have he : (((m + 1 : ℕ) : ℝ≥0) * d) ≤ (n : ℝ≥0) * d :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt h) zero_le
    exact (not_lt_of_ge (he.trans hx.1)) hy.2

private theorem serviceCell_constant_of_lattice (d : ℝ≥0)
    (ν : Measure ℝ≥0) (hν : ∀ᵐ j ∂ν, ∃ n : ℕ, j = (n : ℝ≥0) * d)
    (f : ℝ≥0 → ℝ) (h0 : 0 < f 0)
    (ht : ∀ t : ℝ≥0, (ν (Ioi t)).toReal = f t / f 0) :
    ∀ n : ℕ, ∀ t ∈ serviceCell d n, f t = f ((n : ℝ≥0) * d) := by
  intro n t htn
  have he : Ioi t =ᵐ[ν] Ioi ((n : ℝ≥0) * d) := by
    filter_upwards [hν] with j hj
    obtain ⟨m, rfl⟩ := hj
    apply propext
    change t < (m : ℝ≥0) * d ↔ (n : ℝ≥0) * d < (m : ℝ≥0) * d
    refine ⟨fun h => htn.1.trans_lt h, fun h => ?_⟩
    have hnm : n < m := by
      by_contra! hnm
      have hc : (m : ℝ≥0) ≤ n := by exact_mod_cast hnm
      exact (not_le_of_gt h) (mul_le_mul_of_nonneg_right hc zero_le)
    have hle : (((n + 1 : ℕ) : ℝ≥0) * d) ≤ (m : ℝ≥0) * d :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hnm) zero_le
    exact htn.2.trans_le hle
  have h := congrArg ENNReal.toReal (measure_congr he)
  rw [ht, ht] at h
  exact (div_left_inj' h0.ne').mp h

private noncomputable def phase (ω : ℝ) (t : ℝ≥0) : ℂ :=
  Complex.exp ((t : ℝ) * (ω * Complex.I))

private theorem phase_continuous (ω : ℝ) : Continuous (phase ω) := by
  unfold phase
  fun_prop

private theorem phase_norm (ω : ℝ) (t : ℝ≥0) : ‖phase ω t‖ = 1 := by
  unfold phase
  rw [← mul_assoc, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]

private theorem phase_add (ω : ℝ) (s t : ℝ≥0) : phase ω (s + t) = phase ω s * phase ω t := by
  simp [phase, NNReal.coe_add, Complex.ofReal_add, add_mul, Complex.exp_add]

private theorem phase_integral_add (F Q W : Measure ℝ≥0)
    [IsFiniteMeasure F] [IsFiniteMeasure W]
    (hconv : (W.prod F).map (fun z : ℝ≥0 × ℝ≥0 => z.1 + z.2) = Q) (ω : ℝ) :
    (∫ t, phase ω t ∂Q) = (∫ t, phase ω t ∂W) * (∫ t, phase ω t ∂F) := by
  have hm : Measurable (fun z : ℝ≥0 × ℝ≥0 => z.1 + z.2) := measurable_fst.add measurable_snd
  rw [← hconv, integral_map hm.aemeasurable (phase_continuous ω).measurable.aestronglyMeasurable]
  simp only [phase_add]
  exact integral_prod_mul (phase ω) (phase ω)

private theorem integral_time_Ico_complex (ϕ : ℝ → ℂ) (a b : ℝ≥0) (hab : a ≤ b) :
    (∫ t in Ico a b, ϕ t ∂continuousTimeMeasure) = ∫ t in (a : ℝ)..(b : ℝ), ϕ t := by
  have hc : MeasurableEmbedding NNReal.toReal := MeasurableEmbedding.subtype_coe measurableSet_Ici
  have hm : continuousTimeMeasure.map NNReal.toReal = volume.restrict (Ici 0) := by
    rw [continuousTimeMeasure, hc.map_comap, NNReal.range_coe]
  have hh := hc.setIntegral_map (μ := continuousTimeMeasure) ϕ (Ico (a : ℝ) (b : ℝ))
  have hsub : Ico (a : ℝ) (b : ℝ) ∩ Ici 0 = Ico (a : ℝ) (b : ℝ) :=
    inter_eq_left.mpr fun _ hx => a.property.trans hx.1
  rw [hm, Measure.restrict_restrict measurableSet_Ico, hsub,
    setIntegral_congr_set Ico_ae_eq_Ioc, ← intervalIntegral.integral_of_le (show (a : ℝ) ≤ b from hab)] at hh
  exact hh.symm

private theorem cell_phase_factor (d : ℝ≥0) (γ : ℝ) (ω : ℝ)
    (hω : ω * (d : ℝ) = 2 * Real.pi) (n : ℕ) :
    let z : ℂ := (γ : ℂ) + (ω : ℂ) * Complex.I
    (∫ t in serviceCell d n, Complex.exp (z * (t : ℝ)) ∂continuousTimeMeasure) =
      (Real.exp (γ * (n * (d : ℝ))) : ℂ) * (∫ t in (0 : ℝ)..(d : ℝ), Complex.exp (z * t)) := by
  intro z
  let a : ℝ≥0 := (n : ℝ≥0) * d
  have ha : (((n + 1 : ℕ) : ℝ≥0) * d) = a + d := by simp [a, Nat.cast_succ, add_mul]
  rw [serviceCell, ha]
  change (∫ t in Ico a (a + d), Complex.exp (z * (t : ℝ)) ∂continuousTimeMeasure) = _
  rw [integral_time_Ico_complex (fun t : ℝ => Complex.exp (z * t)) a (a + d) le_self_add, NNReal.coe_add]
  have hshift : (∫ t in (a : ℝ)..(a : ℝ) + d, Complex.exp (z * t)) =
      ∫ t in (0 : ℝ)..(d : ℝ), Complex.exp (z * ((t + (a : ℝ) : ℝ) : ℂ)) := by
    simpa only [zero_add, add_comm (d : ℝ) (a : ℝ)] using
      (intervalIntegral.integral_comp_add_right (fun t : ℝ => Complex.exp (z * t)) (a : ℝ)
        (a := 0) (b := (d : ℝ))).symm
  rw [hshift]
  have hz (t : ℝ) : Complex.exp (z * ((t + (a : ℝ) : ℝ) : ℂ)) =
      Complex.exp (z * (a : ℝ)) * Complex.exp (z * t) := by
    rw [Complex.ofReal_add, mul_add, Complex.exp_add, mul_comm]
  simp_rw [hz]
  rw [intervalIntegral.integral_const_mul]
  have hphase : Complex.exp (((ω : ℂ) * Complex.I) * (a : ℝ)) = 1 := by
    have he : ((ω : ℂ) * Complex.I) * (a : ℝ) =
        (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      have hω' : (ω : ℂ) * (d : ℝ) = 2 * (Real.pi : ℂ) := by exact_mod_cast hω
      simp only [a, NNReal.coe_mul, NNReal.coe_natCast, Complex.ofReal_mul, Complex.ofReal_natCast]
      calc
        _ = (n : ℂ) * (((ω : ℂ) * (d : ℝ)) * Complex.I) := by ring
        _ = _ := by rw [hω']
    rw [he, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
  have hco : (a : ℝ) = n * (d : ℝ) := by simp [a]
  unfold z
  rw [add_mul, Complex.exp_add, hphase, mul_one, ← Complex.ofReal_mul, ← Complex.ofReal_exp, hco]

private theorem cell_phase_zero (d : ℝ≥0) (ω : ℝ)
    (hω : ω * (d : ℝ) = 2 * Real.pi) (hω0 : ω ≠ 0) :
    (∫ t in (0 : ℝ)..(d : ℝ), Complex.exp (((ω : ℂ) * Complex.I) * t)) = 0 := by
  have hz : ω * Complex.I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hω0) Complex.I_ne_zero
  rw [integral_exp_mul_complex hz]
  have hh : ((ω : ℂ) * Complex.I) * (d : ℝ) = 2 * (Real.pi : ℂ) * Complex.I := by
    have h := congrArg Complex.ofReal hω
    push_cast at h
    calc
      _ = ((ω : ℂ) * (d : ℝ)) * Complex.I := by ring
      _ = _ := by rw [h]
  simp [hh, Complex.exp_two_pi_mul_I]

private theorem cell_phase_nonzero (d : ℝ≥0) (hd : 0 < d) (γ : ℝ) (hγ : 0 < γ) (ω : ℝ) :
    (∫ t in (0 : ℝ)..(d : ℝ), Complex.exp (((γ : ℂ) + (ω : ℂ) * Complex.I) * t)) ≠ 0 := by
  let z : ℂ := ↑γ + ↑ω * Complex.I
  have hz : z ≠ 0 := by
    intro he
    have h := congrArg Complex.re he
    simp [z] at h
    exact hγ.ne' h
  change (∫ t in (0 : ℝ)..(d : ℝ), Complex.exp (z * t)) ≠ 0
  rw [integral_exp_mul_complex hz]
  apply div_ne_zero _ hz
  have hx : (z * (d : ℝ)).re = γ * (d : ℝ) := by simp [z, add_mul, mul_assoc]
  intro h
  have hm := congrArg (fun x : ℂ => ‖x‖) (sub_eq_zero.mp h)
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, norm_one, Complex.norm_exp, hx] at hm
  exact (Real.one_lt_exp_iff.mpr (mul_pos hγ hd)).ne' hm

private theorem phase_density_integrable (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (f : ℝ≥0 → ℝ) (hf : Measurable f) (hfn : ∀ t, 0 ≤ f t)
    (hF : F = continuousTimeMeasure.withDensity (fun t => ENNReal.ofReal (f t))) (ω : ℝ) :
    Integrable (fun t => (f t : ℂ) * phase ω t) continuousTimeMeasure := by
  have h := congrArg (fun M : Measure ℝ≥0 => M univ) hF
  rw [measure_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
  have hi : Integrable f continuousTimeMeasure := by
    have hh := integrable_toReal_of_lintegral_ne_top hf.ennreal_ofReal.aemeasurable
      (h.symm.trans_ne ENNReal.one_ne_top)
    simpa only [ENNReal.toReal_ofReal (hfn _)] using hh
  apply hi.mono' ((Complex.continuous_ofReal.measurable.comp hf).mul
    (phase_continuous ω).measurable).aestronglyMeasurable
  exact ae_of_all _ (fun t => by
    change ‖(f t : ℂ) * phase ω t‖ ≤ f t
    rw [norm_mul, phase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hfn t)])

private theorem phase_density_eq (F : Measure ℝ≥0) (f : ℝ≥0 → ℝ)
    (hf : Measurable f) (hfn : ∀ t, 0 ≤ f t)
    (hF : F = continuousTimeMeasure.withDensity (fun t => ENNReal.ofReal (f t))) (ω : ℝ) :
    (∫ t, phase ω t ∂F) = ∫ t, (f t : ℂ) * phase ω t ∂continuousTimeMeasure := by
  rw [hF, integral_withDensity_eq_integral_toReal_smul hf.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hfn _), Complex.real_smul]

private theorem phase_integral_on_cell (d : ℝ≥0)
    (f : ℝ≥0 → ℝ) (β γ ω : ℝ) (hω : ω * (d : ℝ) = 2 * Real.pi)
    (n : ℕ) (hn : ∀ t ∈ serviceCell d n, f t = f ((n : ℝ≥0) * d)) :
    (∫ t in serviceCell d n, (((β * Real.exp (γ * t) * f t : ℝ)) : ℂ) * phase ω t ∂continuousTimeMeasure) =
      (((β * f ((n : ℝ≥0) * d) * Real.exp (γ * (n * (d : ℝ)))) : ℝ) : ℂ) *
        ∫ t in (0 : ℝ)..(d : ℝ), Complex.exp (((γ : ℂ) + (ω : ℂ) * Complex.I) * t) := by
  let a : ℝ≥0 := (n : ℝ≥0) * d
  let ζ : ℂ := ↑γ + ↑ω * Complex.I
  have hm : MeasurableSet (serviceCell d n) := measurableSet_Ico
  calc
    _ = ∫ t in serviceCell d n, ((β * f a : ℝ) : ℂ) * Complex.exp (ζ * (t : ℝ)) ∂continuousTimeMeasure := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := continuousTimeMeasure) hm] with t ht
      rw [hn t ht]
      unfold phase ζ
      push_cast
      rw [add_mul, Complex.exp_add, ← Complex.ofReal_mul, ← Complex.ofReal_exp]
      dsimp only [a]
      ac_rfl
    _ = _ := by
      rw [integral_const_mul, cell_phase_factor d γ ω hω n]
      push_cast
      simp only [a]
      ac_rfl

/-- A staircase service density cannot have a strictly positive
exponential tilt that is also the output of an additive service channel. -/
theorem continuousTilt_excludes_lattice (F Q W : Measure ℝ≥0)
    [IsProbabilityMeasure F] [IsProbabilityMeasure Q] [IsProbabilityMeasure W]
    (hconv : (W.prod F).map (fun z : ℝ≥0 × ℝ≥0 => z.1 + z.2) = Q)
    (f : ℝ≥0 → ℝ) (hf : Measurable f) (hfpos : ∀ t, 0 < f t)
    (hF : F = continuousTimeMeasure.withDensity (fun t => ENNReal.ofReal (f t)))
    (β γ : ℝ) (hβ : 0 < β) (hγ : 0 < γ)
    (hQ : Q = continuousTimeMeasure.withDensity (fun t : ℝ≥0 => ENNReal.ofReal (β * Real.exp (γ * t) * f t)))
    (d : ℝ≥0) (hd : 0 < d) (ν : Measure ℝ≥0)
    (hν : ∀ᵐ j ∂ν, ∃ n : ℕ, j = (n : ℝ≥0) * d)
    (ht : ∀ t : ℝ≥0, (ν (Ioi t)).toReal = f t / f 0) : False := by
  let ω := 2 * Real.pi / (d : ℝ)
  have hdR : (0 : ℝ) < d := hd
  have hω0 : ω ≠ 0 := (div_pos (mul_pos two_pos Real.pi_pos) hdR).ne'
  have hω : ω * (d : ℝ) = 2 * Real.pi := div_mul_cancel₀ _ hdR.ne'
  have ha (n : ℕ) : MeasurableSet (serviceCell d n) := measurableSet_Ico
  have hcell := serviceCell_constant_of_lattice d ν hν f (hfpos 0) ht
  have hFin := phase_density_integrable F f hf (fun _ => (hfpos _).le) hF ω
  let g (t : ℝ≥0) := β * Real.exp (γ * t) * f t
  have hg : Measurable g :=
    (measurable_const.mul (Real.continuous_exp.measurable.comp
      (measurable_const.mul NNReal.continuous_coe.measurable))).mul hf
  have hg0 (t : ℝ≥0) : 0 ≤ g t :=
    mul_nonneg (mul_nonneg hβ.le (Real.exp_nonneg _)) (hfpos t).le
  have hQin := phase_density_integrable Q g hg hg0 hQ ω
  have hsum (u : ℝ≥0 → ℂ) (hi : Integrable u continuousTimeMeasure) :
      HasSum (fun n => ∫ t in serviceCell d n, u t ∂continuousTimeMeasure)
        (∫ t, u t ∂continuousTimeMeasure) := by
    have hu := hasSum_integral_iUnion ha (serviceCell_disjoint d) hi.integrableOn
    simpa only [serviceCell_iUnion d hd, Measure.restrict_univ] using hu
  have hFzero : (∫ t, phase ω t ∂F) = 0 := by
    rw [phase_density_eq F f hf (fun _ => (hfpos _).le) hF ω, ← (hsum _ hFin).tsum_eq]
    have hz := cell_phase_zero d ω hω hω0
    have he (n : ℕ) : (∫ t in serviceCell d n, (f t : ℂ) * phase ω t ∂continuousTimeMeasure) = 0 := by
      simpa only [one_mul, zero_mul, Real.exp_zero, add_zero, zero_add,
        Complex.ofReal_zero, Complex.ofReal_one, hz, mul_zero] using
        phase_integral_on_cell d f 1 0 ω hω n (hcell n)
    simp only [he, tsum_zero]
  have hQzero : (∫ t, phase ω t ∂Q) = 0 := by
    rw [phase_integral_add F Q W hconv, hFzero, mul_zero]
  let Z : ℂ := ∫ t in (0 : ℝ)..(d : ℝ), Complex.exp (((γ : ℂ) + (ω : ℂ) * Complex.I) * t)
  have hZ : Z ≠ 0 := cell_phase_nonzero d hd γ hγ ω
  let a (n : ℕ) : ℝ := β * f ((n : ℝ≥0) * d) * Real.exp (γ * (n * (d : ℝ)))
  have ha_pos (n : ℕ) : 0 < a n := mul_pos (mul_pos hβ (hfpos _)) (Real.exp_pos _)
  have hsumQ := hsum _ hQin
  have hsForm (n : ℕ) : (∫ t in serviceCell d n, (g t : ℂ) * phase ω t ∂continuousTimeMeasure) =
      (a n : ℂ) * Z := phase_integral_on_cell d f β γ ω hω n (hcell n)
  have hsumQ' : HasSum (fun n => (a n : ℂ) * Z) 0 := by
    rw [phase_density_eq Q g hg hg0 hQ ω] at hQzero
    simpa only [hsForm, hQzero] using hsumQ
  have hdSum := hsumQ'.mul_right Z⁻¹
  have hsumCast : HasSum (fun n => (a n : ℂ)) 0 := by
    simpa only [mul_assoc, mul_inv_cancel₀ hZ, mul_one, zero_mul] using hdSum
  have hsumS : HasSum a 0 := by
    simpa using hsumCast.mapL Complex.reCLM
  have hpos := hsumS.summable.le_tsum 0 (fun n _ => (ha_pos n).le)
  rw [hsumS.tsum_eq] at hpos
  exact (not_lt_of_ge hpos) (ha_pos 0)

end FifoFeedback
