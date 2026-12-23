module

public import CookBorromean.TripleCalculus

@[expose] public section

set_option backward.privateInPublic true
set_option backward.isDefEq.respectTransparency false


/-! Smoothed currents of a parametrized loop and of the surface swept by it. -/

open Set MeasureTheory
open scoped ContDiff Matrix

namespace CookBorromean.Borromean

noncomputable section

def period : ℝ := 2 * Real.pi

theorem period_pos : 0 < period := mul_pos (by norm_num) Real.pi_pos

def angleD (F : ℝ × ℝ → V) (p : ℝ × ℝ) : V := spaceD F p 1

theorem contDiff_angleD {F : ℝ × ℝ → V} (hF : ContDiff ℝ 2 F) :
    ContDiff ℝ 1 (angleD F) := (contDiff_spaceD (n := 1) hF).clm_apply contDiff_const

theorem hasDerivAt_angleD {F : ℝ × ℝ → V} {t s : ℝ}
    (hF : DifferentiableAt ℝ F (t, s)) : HasDerivAt (fun u => F (t, u)) (angleD F (t, s)) s :=
  (hasFDerivAt_spaceD hF).hasDerivAt

theorem mixedDerivatives {F : ℝ × ℝ → V} (hF : ContDiff ℝ 2 F) (p : ℝ × ℝ) :
    timeD (angleD F) p = angleD (timeD F) p := by
  have hD : DifferentiableAt ℝ (fderiv ℝ F) p :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) p
  let a : ℝ × ℝ := (1, 0)
  let b : ℝ × ℝ := (0, 1)
  let L (v : ℝ × ℝ) := ContinuousLinearMap.apply ℝ V v
  have he (v : ℝ × ℝ) : fderiv ℝ (fun q => fderiv ℝ F q v) p =
      (L v).comp (fderiv ℝ (fderiv ℝ F) p) :=
    ((L v).hasFDerivAt.comp p hD.hasFDerivAt).fderiv
  change fderiv ℝ (fun q => fderiv ℝ F q b) p a = fderiv ℝ (fun q => fderiv ℝ F q a) p b
  rw [he, he]
  exact (hF.contDiffAt.isSymmSndFDerivAt (by simp)) a b

/-- A twice differentiable parametrized family of loops. -/
structure LoopMotion where
  curve : ℝ × ℝ → V
  smooth : ContDiff ℝ 2 curve
  seam : ∀ t, curve (t, period) = curve (t, 0)

namespace LoopMotion

variable (H : LoopMotion) (ρ : V → ℝ)

theorem seam_timeD (t : ℝ) : timeD H.curve (t, period) = timeD H.curve (t, 0) := by
  have h₁ := hasDerivAt_timeD (H.smooth.differentiable (by norm_num) (t, period))
  have h₂ := hasDerivAt_timeD (H.smooth.differentiable (by norm_num) (t, (0 : ℝ)))
  rw [show (fun u => H.curve (u, period)) = (fun u => H.curve (u, 0)) from funext H.seam] at h₁
  exact h₁.unique h₂

def fluxIntegrand (p : (ℝ × V) × ℝ) : V :=
  ρ (p.1.2 - H.curve (p.1.1, p.2)) • angleD H.curve (p.1.1, p.2)

def sweepIntegrand (p : (ℝ × V) × ℝ) : V :=
  ρ (p.1.2 - H.curve (p.1.1, p.2)) •
    (timeD H.curve (p.1.1, p.2) ⨯₃ angleD H.curve (p.1.1, p.2))

def flux (p : ℝ × V) : V := ∫ s in (0 : ℝ)..period, H.fluxIntegrand ρ (p, s)

def sweep (p : ℝ × V) : V := ∫ s in (0 : ℝ)..period, H.sweepIntegrand ρ (p, s)

theorem flux_zero {t : ℝ} {x : V} (h : ∀ s ∈ Icc 0 period, ρ (x - H.curve (t, s)) = 0) :
    H.flux ρ (t, x) = 0 := by
  unfold flux
  rw [show (0 : V) = (∫ _s in (0 : ℝ)..period, (0 : V)) by simp]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le period_pos.le] at hs
  simp only [fluxIntegrand, h s hs, zero_smul]

theorem sweep_zero {t : ℝ} {x : V} (h : ∀ s ∈ Icc 0 period, ρ (x - H.curve (t, s)) = 0) :
    H.sweep ρ (t, x) = 0 := by
  unfold sweep
  rw [show (0 : V) = (∫ _s in (0 : ℝ)..period, (0 : V)) by simp]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le period_pos.le] at hs
  simp only [sweepIntegrand, h s hs, zero_smul]

theorem fluxIntegrand_smooth (hρ : ContDiff ℝ 1 ρ) : ContDiff ℝ 1 (H.fluxIntegrand ρ) := by
  let f (p : (ℝ × V) × ℝ) := (p.1.1, p.2)
  have hf : ContDiff ℝ 1 f := contDiff_fst.fst.prodMk contDiff_snd
  exact (hρ.comp (contDiff_fst.snd.sub (H.smooth.of_le (by norm_num) |>.comp hf))).smul
    ((contDiff_angleD H.smooth).comp hf)

theorem sweepIntegrand_smooth (hρ : ContDiff ℝ 1 ρ) : ContDiff ℝ 1 (H.sweepIntegrand ρ) := by
  let f (p : (ℝ × V) × ℝ) := (p.1.1, p.2)
  have hf : ContDiff ℝ 1 f := contDiff_fst.fst.prodMk contDiff_snd
  exact (hρ.comp (contDiff_fst.snd.sub (H.smooth.of_le (by norm_num) |>.comp hf))).smul
    (contDiff_cross ((contDiff_timeD (n := 1) H.smooth).comp hf) ((contDiff_angleD H.smooth).comp hf))

theorem flux_smooth (hρ : ContDiff ℝ 1 ρ) : ContDiff ℝ 1 (H.flux ρ) :=
  contDiff_intervalParameter (H.fluxIntegrand_smooth ρ hρ) period_pos.le

theorem sweep_smooth (hρ : ContDiff ℝ 1 ρ) : ContDiff ℝ 1 (H.sweep ρ) :=
  contDiff_intervalParameter (H.sweepIntegrand_smooth ρ hρ) period_pos.le

private def companionIntegrand (p : (ℝ × V) × ℝ) : V :=
  ρ (p.1.2 - H.curve (p.1.1, p.2)) • timeD H.curve (p.1.1, p.2)

private theorem companionIntegrand_smooth (hρ : ContDiff ℝ 1 ρ) :
    ContDiff ℝ 1 (H.companionIntegrand ρ) := by
  let f (p : (ℝ × V) × ℝ) := (p.1.1, p.2)
  have hf : ContDiff ℝ 1 f := contDiff_fst.fst.prodMk contDiff_snd
  exact (hρ.comp (contDiff_fst.snd.sub (H.smooth.of_le (by norm_num) |>.comp hf))).smul
    ((contDiff_timeD (n := 1) H.smooth).comp hf)

private theorem transport_integrand (hρ : ContDiff ℝ 1 ρ) (t s : ℝ) (x : V) :
    fderiv ℝ (H.fluxIntegrand ρ) ((t, x), s) ((1, 0), 0) =
      curl ((fderiv ℝ (H.sweepIntegrand ρ) ((t, x), s)).comp
        ((ContinuousLinearMap.inl ℝ (ℝ × V) ℝ).comp (ContinuousLinearMap.inr ℝ ℝ V))) +
      fderiv ℝ (H.companionIntegrand ρ) ((t, x), s) (0, 1) := by
  let u := timeD H.curve (t, s)
  let v := angleD H.curve (t, s)
  let w := x - H.curve (t, s)
  let D := fderiv ℝ ρ w
  have hρ' := (hρ.differentiable (by norm_num) w).hasFDerivAt
  have hH := H.smooth.differentiable (by norm_num) (t, s)
  have htime : HasDerivAt (fun q => ρ (x - H.curve (q, s))) (-D u) t := by
    have h := hρ'.comp_hasDerivAt t ((hasDerivAt_const t x).sub (hasDerivAt_timeD hH))
    simpa only [zero_sub, map_neg] using! h
  have hangle : HasDerivAt (fun q => ρ (x - H.curve (t, q))) (-D v) s := by
    have h := hρ'.comp_hasDerivAt s ((hasDerivAt_const s x).sub (hasDerivAt_angleD hH))
    simpa only [zero_sub, map_neg] using! h
  have ht' := htime.smul (hasDerivAt_timeD ((contDiff_angleD H.smooth).differentiable (by norm_num) (t, s)))
  have hs' := hangle.smul (hasDerivAt_angleD
    ((contDiff_timeD (n := 1) H.smooth).differentiable (by norm_num) (t, s)))
  have h₁ := (((H.fluxIntegrand_smooth ρ hρ).differentiable (by norm_num) ((t, x), s)).hasFDerivAt).comp_hasDerivAt t
    (((hasDerivAt_id t).prodMk (hasDerivAt_const t x)).prodMk (hasDerivAt_const t s))
  have h₂ := (((H.companionIntegrand_smooth ρ hρ).differentiable (by norm_num) ((t, x), s)).hasFDerivAt).comp_hasDerivAt s
    ((hasDerivAt_const s (t, x)).prodMk (hasDerivAt_id s))
  let L := (ContinuousLinearMap.inl ℝ (ℝ × V) ℝ).comp (ContinuousLinearMap.inr ℝ ℝ V)
  have hL : HasFDerivAt (fun y : V => ((t, y), s)) L x := by
    convert (L.hasFDerivAt (x := x)).const_add (((t, 0), s) : (ℝ × V) × ℝ) using 1
    funext y
    change ((t, y), s) = ((t + 0, 0 + y), s + 0)
    simp
  have hspace := (((H.sweepIntegrand_smooth ρ hρ).differentiable (by norm_num) ((t, x), s)).hasFDerivAt).comp x hL
  have hspace' := (hρ'.comp x ((hasFDerivAt_id x).sub_const (H.curve (t, s)))).smul_const (u ⨯₃ v)
  have he₁ : fderiv ℝ (H.fluxIntegrand ρ) ((t, x), s) ((1, 0), 0) =
      (-D u) • v + ρ w • timeD (angleD H.curve) (t, s) := by
    rw [add_comm]
    exact h₁.unique ht'
  have he₂ : fderiv ℝ (H.companionIntegrand ρ) ((t, x), s) (0, 1) =
      (-D v) • u + ρ w • angleD (timeD H.curve) (t, s) := by
    rw [add_comm]
    exact h₂.unique hs'
  have he₃ : ((fderiv ℝ (H.sweepIntegrand ρ) ((t, x), s)).comp
        ((ContinuousLinearMap.inl ℝ (ℝ × V) ℝ).comp (ContinuousLinearMap.inr ℝ ℝ V))) =
      D.smulRight (u ⨯₃ v) := by
    exact hspace.unique hspace'
  rw [he₁, he₂, he₃, curl_scalar_mul, cross_cross_eq_smul_sub_smul', dotProduct_comm u (grad D),
    grad_dot, grad_dot,
    mixedDerivatives H.smooth]
  simp only [neg_smul]
  abel

/-- The spatial curl of the swept current is the time derivative of the loop current. -/
theorem transport (hρ : ContDiff ℝ 1 ρ) (t : ℝ) (x : V) :
    timeD (H.flux ρ) (t, x) = curl (spaceD (H.sweep ρ) (t, x)) := by
  let p := (t, x)
  let L := (ContinuousLinearMap.inl ℝ (ℝ × V) ℝ).comp (ContinuousLinearMap.inr ℝ ℝ V)
  let D (s : ℝ) := (fderiv ℝ (H.sweepIntegrand ρ) (p, s)).comp L
  let Q (s : ℝ) := fderiv ℝ (H.companionIntegrand ρ) (p, s) (0, 1)
  have hD : Continuous D :=
    (((contDiff_one_iff_fderiv.mp (H.sweepIntegrand_smooth ρ hρ)).2).comp
      (continuous_const.prodMk continuous_id)).clm_comp continuous_const
  have hQ : Continuous Q :=
    (((contDiff_one_iff_fderiv.mp (H.companionIntegrand_smooth ρ hρ)).2).comp
      (continuous_const.prodMk continuous_id)).clm_apply continuous_const
  have he : spaceD (H.sweep ρ) p = ∫ s in (0 : ℝ)..period, D s := by
    apply ContinuousLinearMap.ext
    intro v
    change fderiv ℝ (H.sweep ρ) p (0, v) = _
    rw [ContinuousLinearMap.intervalIntegral_apply (hD.intervalIntegrable _ _) v]
    exact fderiv_intervalParameter_apply (H.sweepIntegrand_smooth ρ hρ) period_pos.le p (0, v)
  have hseam : (∫ s in (0 : ℝ)..period, Q s) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => H.companionIntegrand ρ (p, s))
      (fun s _ => ?_) (hQ.intervalIntegrable _ _)]
    · simp only [companionIntegrand, p, H.seam, H.seam_timeD, sub_self]
    · exact (((H.companionIntegrand_smooth ρ hρ).differentiable (by norm_num) (p, s)).hasFDerivAt).comp_hasDerivAt s
        ((hasDerivAt_const s p).prodMk (hasDerivAt_id s))
  change fderiv ℝ (fun y => ∫ s in (0 : ℝ)..period, H.fluxIntegrand ρ (y, s)) p (1, 0) =
    curl (spaceD (H.sweep ρ) p)
  rw [fderiv_intervalParameter_apply (H.fluxIntegrand_smooth ρ hρ) period_pos.le p (1, 0), he]
  have hEq : (∫ s in (0 : ℝ)..period, fderiv ℝ (H.fluxIntegrand ρ) (p, s) ((1, 0), 0)) =
      ∫ s in (0 : ℝ)..period, curl (D s) + Q s :=
    intervalIntegral.integral_congr fun s _ => H.transport_integrand ρ hρ t s x
  have hCD : Continuous (fun s => curl (D s)) := curlCLM.continuous.comp hD
  rw [hEq, intervalIntegral.integral_add (hCD.intervalIntegrable _ _)
    (hQ.intervalIntegrable _ _), hseam, add_zero]
  exact curlCLM.intervalIntegral_comp_comm (hD.intervalIntegrable _ _)

/-- Propagate a spatial potential by integrating the swept current in time. -/
def potential (A : V → V) (p : ℝ × V) : V := A p.2 + ∫ t in (0 : ℝ)..p.1, H.sweep ρ (t, p.2)

theorem potential_smooth (hρ : ContDiff ℝ 1 ρ) {A : V → V} (hA : ContDiff ℝ 1 A) :
    ContDiff ℝ 1 (H.potential ρ A) := hA.snd'.add (contDiff_primitive (H.sweep_smooth ρ hρ))

theorem potential_zero (A : V → V) (x : V) : H.potential ρ A (0, x) = A x := by simp [potential]

theorem potential_timeD (hρ : ContDiff ℝ 1 ρ) {A : V → V} (hA : ContDiff ℝ 1 A) (t : ℝ) (x : V) :
    timeD (H.potential ρ A) (t, x) = H.sweep ρ (t, x) := by
  have h := hasDerivAt_timeD ((H.potential_smooth ρ hρ hA).differentiable (by norm_num) (t, x))
  have hE : Continuous (fun u => H.sweep ρ (u, x)) :=
    (H.sweep_smooth ρ hρ).continuous.comp (continuous_id.prodMk continuous_const)
  have hI := (hE.integral_hasStrictDerivAt 0 t).hasDerivAt
  exact h.unique (by simpa only [zero_add] using! ((hasDerivAt_const t (A x)).add hI))

theorem potential_curl (hρ : ContDiff ℝ 1 ρ) {A : V → V} (hA : ContDiff ℝ 1 A)
    (hinit : ∀ x, curl (fderiv ℝ A x) = H.flux ρ (0, x)) (t : ℝ) (x : V) (ht : 0 ≤ t) :
    curl (spaceD (H.potential ρ A) (t, x)) = H.flux ρ (t, x) := by
  let B (p : ℝ × V) := ∫ u in (0 : ℝ)..p.1, H.sweep ρ (u, p.2)
  have hB := contDiff_primitive (H.sweep_smooth ρ hρ)
  have he : spaceD (H.potential ρ A) (t, x) = fderiv ℝ A x + spaceD B (t, x) :=
    (hasFDerivAt_spaceD ((H.potential_smooth ρ hρ hA).differentiable (by norm_num) (t, x))).unique
      ((hA.differentiable (by norm_num) x).hasFDerivAt.add (hasFDerivAt_spaceD (hB.differentiable (by norm_num) (t, x))))
  have hD : Continuous (fun u => spaceD (H.sweep ρ) (u, x)) :=
    (((contDiff_one_iff_fderiv.mp (H.sweep_smooth ρ hρ)).2).clm_comp continuous_const).comp
      (continuous_id.prodMk continuous_const)
  have hEq : (∫ u in (0 : ℝ)..t, curl (spaceD (H.sweep ρ) (u, x))) =
      H.flux ρ (t, x) - H.flux ρ (0, x) := by
    have hc : Continuous (fun u => curl (spaceD (H.sweep ρ) (u, x))) := curlCLM.continuous.comp hD
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => H.flux ρ (u, x))
      (fun u _ => ?_) (hc.intervalIntegrable _ _)
    rw [← H.transport ρ hρ]
    exact hasDerivAt_timeD ((H.flux_smooth ρ hρ).differentiable (by norm_num) (u, x))
  rw [he, spaceD_primitive (H.sweep_smooth ρ hρ) t x ht]
  change curlCLM (fderiv ℝ A x + ∫ u in (0 : ℝ)..t, spaceD (H.sweep ρ) (u, x)) = _
  rw [map_add, ← curlCLM.intervalIntegral_comp_comm (hD.intervalIntegrable _ _)]
  change curl (fderiv ℝ A x) + (∫ u in (0 : ℝ)..t, curl (spaceD (H.sweep ρ) (u, x))) = _
  rw [hinit, hEq]
  abel

end LoopMotion
end
end CookBorromean.Borromean
