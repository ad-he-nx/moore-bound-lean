module

public import CookBorromean.TripleCurrents

@[expose] public section

set_option backward.privateInPublic true
set_option backward.isDefEq.respectTransparency false


/-! Conservation of the triple intersection integral, including its boundary terms. -/

open Set MeasureTheory
open scoped ContDiff Matrix Topology

namespace CookBorromean.Borromean

noncomputable section

local notation "strip" => Icc (0 : ℝ) 1
local notation "angles" => Icc (0 : ℝ) period

private def angleScalar (q : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := spaceD q p 1

private theorem angleScalar_continuous {q : ℝ × ℝ → ℝ} (hq : ContDiff ℝ 1 q) :
    Continuous (angleScalar q) := ((contDiff_spaceD (n := 0) hq).clm_apply contDiff_const).continuous

private theorem timeD_continuous {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ × X → E} (hf : ContDiff ℝ 1 f) :
    Continuous (timeD f) := (contDiff_timeD (n := 0) hf).continuous

/-- The time primitive of the first closed pullback form has angular derivative
equal to its angular coefficient when that coefficient vanishes initially. -/
private theorem angleScalar_primitive {p q : ℝ × ℝ → ℝ} (hp : ContDiff ℝ 1 p)
    (hq : ContDiff ℝ 1 q) (hclosed : ∀ t ∈ strip, ∀ s ∈ angles, timeD q (t, s) = angleScalar p (t, s))
    (hstart : ∀ s ∈ angles, q (0, s) = 0) {t s : ℝ} (ht : t ∈ strip) (hs : s ∈ angles) :
    angleScalar (fun x : ℝ × ℝ => ∫ u in (0 : ℝ)..x.1, p (u, x.2)) (t, s) = q (t, s) := by
  have hD : Continuous (fun u => spaceD p (u, s)) :=
    (contDiff_spaceD (n := 0) hp).continuous.comp (continuous_id.prodMk continuous_const)
  rw [angleScalar, spaceD_primitive hp t s ht.1,
    ContinuousLinearMap.intervalIntegral_apply (hD.intervalIntegrable _ _)]
  have hclosed' : (∫ u in (0 : ℝ)..t, angleScalar p (u, s)) =
      ∫ u in (0 : ℝ)..t, timeD q (u, s) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le ht.1] at hu
    exact (hclosed u ⟨hu.1, hu.2.trans ht.2⟩ s hs).symm
  change (∫ u in (0 : ℝ)..t, angleScalar p (u, s)) = q (t, s)
  rw [hclosed', intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => hasDerivAt_timeD (hq.differentiable (by norm_num) (u, s)))
    (((timeD_continuous hq).comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _),
    hstart s hs, sub_zero]

/-- The integral of the wedge of two closed pullbacks on the time cylinder
vanishes with the indicated endpoint conditions. -/
theorem pullback_integral_zero {p q r s : ℝ × ℝ → ℝ}
    (hp : ContDiff ℝ 1 p) (hq : ContDiff ℝ 1 q) (hr : ContDiff ℝ 1 r) (hs : ContDiff ℝ 1 s)
    (h₁ : ∀ t ∈ strip, ∀ u ∈ angles, timeD q (t, u) = angleScalar p (t, u))
    (h₂ : ∀ t ∈ strip, ∀ u ∈ angles, timeD s (t, u) = angleScalar r (t, u))
    (hP : ∀ t, p (t, period) = p (t, 0)) (hR : ∀ t, r (t, period) = r (t, 0))
    (hstart : ∀ u ∈ angles, q (0, u) = 0) (hend : ∀ u ∈ angles, s (1, u) = 0) :
    (∫ t in (0 : ℝ)..1, ∫ u in (0 : ℝ)..period, p (t, u) * s (t, u) - q (t, u) * r (t, u)) = 0 := by
  let F (x : ℝ × ℝ) := ∫ t in (0 : ℝ)..x.1, p (t, x.2)
  have hF : ContDiff ℝ 1 F := contDiff_primitive hp
  let J (t : ℝ) := ∫ u in (0 : ℝ)..period, F (t, u) * s (t, u)
  have hJ (t : ℝ) (ht : t ∈ strip) : HasDerivAt J
      (∫ u in (0 : ℝ)..period, p (t, u) * s (t, u) - q (t, u) * r (t, u)) t := by
    have hFD (u : ℝ) : HasDerivAt (fun v => F (v, u)) (p (t, u)) t := by
      rw [← timeD_primitive hp t u]
      exact hasDerivAt_timeD (hF.differentiable (by norm_num) (t, u))
    let W := fun x : ℝ × ℝ => F x * s x
    have hW : ContDiff ℝ 1 W := hF.mul hs
    have he (u : ℝ) : fderiv ℝ W (t, u) (1, 0) = p (t, u) * s (t, u) + F (t, u) * timeD s (t, u) :=
      (hasDerivAt_timeD (hW.differentiable (by norm_num) (t, u))).unique
        ((hFD u).mul (hasDerivAt_timeD (hs.differentiable (by norm_num) (t, u))))
    have hboundary : (∫ u in (0 : ℝ)..period,
        q (t, u) * r (t, u) + F (t, u) * timeD s (t, u)) = 0 := by
      have hcont : Continuous (fun u => q (t, u) * r (t, u) + F (t, u) * timeD s (t, u)) := by
        exact (((hq.continuous.mul hr.continuous).add (hF.continuous.mul (timeD_continuous hs))).comp
          (continuous_const.prodMk continuous_id))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => F (t, u) * r (t, u))
        (fun u hu => ?_) (hcont.intervalIntegrable _ _)]
      · have hFseam : F (t, period) = F (t, 0) := by simp only [F, hP]
        rw [hFseam, hR, sub_self]
      · rw [uIcc_of_le period_pos.le] at hu
        rw [← angleScalar_primitive hp hq h₁ hstart ht hu, h₂ t ht u hu]
        exact ((hasFDerivAt_spaceD (hF.differentiable (by norm_num) (t, u))).hasDerivAt).mul
          ((hasFDerivAt_spaceD (hr.differentiable (by norm_num) (t, u))).hasDerivAt)
    have hc₁ : Continuous (fun u => p (t, u) * s (t, u) - q (t, u) * r (t, u)) :=
      ((hp.continuous.mul hs.continuous).sub (hq.continuous.mul hr.continuous)).comp
        (continuous_const.prodMk continuous_id)
    have hc₂ : Continuous (fun u => q (t, u) * r (t, u) + F (t, u) * timeD s (t, u)) :=
      ((hq.continuous.mul hr.continuous).add (hF.continuous.mul (timeD_continuous hs))).comp
        (continuous_const.prodMk continuous_id)
    have hsum : (∫ u in (0 : ℝ)..period, p (t, u) * s (t, u) + F (t, u) * timeD s (t, u)) =
        ∫ u in (0 : ℝ)..period, p (t, u) * s (t, u) - q (t, u) * r (t, u) := by
      calc
        _ = ∫ u in (0 : ℝ)..period, (p (t, u) * s (t, u) - q (t, u) * r (t, u)) +
            (q (t, u) * r (t, u) + F (t, u) * timeD s (t, u)) := by
          apply intervalIntegral.integral_congr
          intro u _
          ring
        _ = _ := by rw [intervalIntegral.integral_add (hc₁.intervalIntegrable _ _)
          (hc₂.intervalIntegrable _ _), hboundary, add_zero]
    have hd : HasDerivAt J (∫ u in (0 : ℝ)..period, fderiv ℝ W (t, u) (1, 0)) t := by
      have h := (hasFDerivAt_intervalParameter hW period_pos.le t).hasDerivAt
      rw [ContinuousLinearMap.intervalIntegral_apply] at h
      · exact h
      · exact ((((contDiff_one_iff_fderiv.mp hW).2).comp
          (continuous_const.prodMk continuous_id)).clm_comp continuous_const).intervalIntegrable _ _
    simpa only [he, hsum] using hd
  have hI := contDiff_intervalParameter ((hp.mul hs).sub (hq.mul hr)) period_pos.le
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := J)
    (fun t ht => hJ t (by simpa only [uIcc_of_le zero_le_one] using ht))
    (hI.continuous.intervalIntegrable _ _)]
  have hJ₀ : J 0 = 0 := by simp [J, F]
  have hJ₁ : J 1 = 0 := by
    unfold J
    conv_rhs => rw [show (0 : ℝ) = (∫ _u in (0 : ℝ)..period, (0 : ℝ)) by simp]
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le period_pos.le] at hu
    simp only [hend u hu, mul_zero]
  rw [hJ₀, hJ₁, sub_zero]

def pullbackTime (H : LoopMotion) (A : ℝ × V → V) (z : V) (p : ℝ × ℝ) : ℝ :=
  A (p.1, H.curve p + z) ⬝ᵥ timeD H.curve p

def pullbackAngle (H : LoopMotion) (A : ℝ × V → V) (z : V) (p : ℝ × ℝ) : ℝ :=
  A (p.1, H.curve p + z) ⬝ᵥ angleD H.curve p

theorem pullbackTime_smooth (H : LoopMotion) {A : ℝ × V → V} (hA : ContDiff ℝ 1 A) (z : V) :
    ContDiff ℝ 1 (pullbackTime H A z) :=
  contDiff_dot (hA.comp (contDiff_fst.prodMk ((H.smooth.of_le (by norm_num)).add contDiff_const)))
    (contDiff_timeD (n := 1) H.smooth)

theorem pullbackAngle_smooth (H : LoopMotion) {A : ℝ × V → V} (hA : ContDiff ℝ 1 A) (z : V) :
    ContDiff ℝ 1 (pullbackAngle H A z) :=
  contDiff_dot (hA.comp (contDiff_fst.prodMk ((H.smooth.of_le (by norm_num)).add contDiff_const)))
    (contDiff_angleD H.smooth)

theorem pullbackTime_seam (H : LoopMotion) (A : ℝ × V → V) (z : V) (t : ℝ) :
    pullbackTime H A z (t, period) = pullbackTime H A z (t, 0) := by
  simp only [pullbackTime, H.seam, H.seam_timeD]

/-- A potential with vanishing time derivative and spatial curl on the tube
pulls back to a closed form on the time cylinder. -/
theorem pullback_closed (H : LoopMotion) {A : ℝ × V → V} (hA : ContDiff ℝ 1 A)
    (z : V) (t u : ℝ) (ht : timeD A (t, H.curve (t, u) + z) = 0)
    (hc : curl (spaceD A (t, H.curve (t, u) + z)) = 0) :
    timeD (pullbackAngle H A z) (t, u) = angleScalar (pullbackTime H A z) (t, u) := by
  let p := (t, H.curve (t, u) + z)
  let v := timeD H.curve (t, u)
  let w := angleD H.curve (t, u)
  have hH := H.smooth.differentiable (by norm_num) (t, u)
  have hv : HasDerivAt (fun t' => A (t', H.curve (t', u) + z)) (spaceD A p v) t := by
    have h := (hA.differentiable (by norm_num) p).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk ((hasDerivAt_timeD hH).add_const z))
    change HasDerivAt (fun t' => A (t', H.curve (t', u) + z)) (fderiv ℝ A p (1, v)) t at h
    rwa [fderiv_pair_apply, ht, smul_zero, zero_add] at h
  have hw : HasDerivAt (fun u' => A (t, H.curve (t, u') + z)) (spaceD A p w) u := by
    have h := (hA.differentiable (by norm_num) p).hasFDerivAt.comp_hasDerivAt u
      ((hasDerivAt_const u t).prodMk ((hasDerivAt_angleD hH).add_const z))
    change HasDerivAt (fun u' => A (t, H.curve (t, u') + z)) (fderiv ℝ A p (0, w)) u at h
    rwa [fderiv_pair_apply, zero_smul, zero_add] at h
  have h₁ := (hasDerivAt_timeD ((pullbackAngle_smooth H hA z).differentiable (by norm_num) (t, u))).unique
    (hasDerivAt_dot hv (hasDerivAt_timeD ((contDiff_angleD H.smooth).differentiable (by norm_num) (t, u))))
  have h₂ := (hasFDerivAt_spaceD ((pullbackTime_smooth H hA z).differentiable (by norm_num) (t, u))).hasDerivAt.unique
    (hasDerivAt_dot hw (hasDerivAt_angleD ((contDiff_timeD (n := 1) H.smooth).differentiable (by norm_num) (t, u))))
  have he := curl_pairing (spaceD A p) v w
  change curl (spaceD A p) = 0 at hc
  rw [hc, zero_dotProduct, eq_comm, sub_eq_zero] at he
  change _ = spaceD (pullbackTime H A z) (t, u) 1
  rw [h₁, h₂, mixedDerivatives H.smooth, he]

end
end CookBorromean.Borromean
