module

public import CookBorromean.TripleInvariant
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem

@[expose] public section

set_option backward.privateInPublic true
set_option backward.isDefEq.respectTransparency false


/-! The signed integral vanishes when the spatial potentials are curl free. -/

open Set MeasureTheory Metric
open scoped ContDiff Matrix

namespace CookBorromean.Borromean

noncomputable section

private theorem hasDerivAt_line (x v : V) : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
  simpa only [one_smul] using! (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x)

private theorem directional_on_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : V → E} (x v : V) (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun t : ℝ => f (x + t • v)) (fderiv ℝ f x v) 0 := by
  have h : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • v) := by
    simpa only [zero_smul, add_zero] using hf.hasFDerivAt
  exact h.comp_hasDerivAt 0 (hasDerivAt_line x v)

private def radialPrimitive (A : V → V) (x : V) : ℝ := ∫ r in (0 : ℝ)..1, A (r • x) ⬝ᵥ x

private theorem radialPrimitive_smooth {A : V → V} (hA : ContDiff ℝ 1 A) :
    ContDiff ℝ 1 (radialPrimitive A) :=
  contDiff_intervalParameter
    (contDiff_dot (hA.comp (contDiff_snd.smul contDiff_fst)) contDiff_fst) zero_le_one

private theorem radialPrimitive_fderiv {A : V → V} (hA : ContDiff ℝ 1 A)
    (hc : ∀ x, curl (fderiv ℝ A x) = 0) (x v : V) :
    fderiv ℝ (radialPrimitive A) x v = A x ⬝ᵥ v := by
  let g (p : V × ℝ) := A (p.2 • p.1) ⬝ᵥ p.1
  have hg : ContDiff ℝ 1 g := contDiff_dot (hA.comp (contDiff_snd.smul contDiff_fst)) contDiff_fst
  change fderiv ℝ (fun x => ∫ r in (0 : ℝ)..1, g (x, r)) x v = _
  rw [fderiv_intervalParameter_apply hg zero_le_one x v]
  let f (r : ℝ) := r * (A (r • x) ⬝ᵥ v)
  have hderiv (r : ℝ) : HasDerivAt f (fderiv ℝ g (x, r) (v, 0)) r := by
    let D := fderiv ℝ A (r • x)
    have hp : HasDerivAt (fun t : ℝ => r • (x + t • v)) (r • v) 0 :=
      (hasDerivAt_line x v).const_smul r
    have hDA : HasFDerivAt A D (r • (x + (0 : ℝ) • v)) := by
      simpa only [zero_smul, add_zero] using (hA.differentiable (by norm_num) (r • x)).hasFDerivAt
    have hpath : HasDerivAt (fun t : ℝ => A (r • (x + t • v))) (r • D v) 0 := by
      simpa only [map_smul] using! hDA.comp_hasDerivAt 0 hp
    have hh := (hg.differentiable (by norm_num) (x, r)).hasFDerivAt
    have hh' : HasFDerivAt g (fderiv ℝ g (x, r)) (x + (0 : ℝ) • v, r) := by
      simpa only [zero_smul, add_zero] using hh
    have hh'' : HasDerivAt (fun t : ℝ => g (x + t • v, r)) (fderiv ℝ g (x, r) (v, 0)) 0 :=
      HasFDerivAt.comp_hasDerivAt 0 (f := fun t : ℝ => (x + t • v, r)) hh'
        ((hasDerivAt_line x v).prodMk (hasDerivAt_const 0 r))
    have he := hh''.unique (hasDerivAt_dot hpath (hasDerivAt_line x v))
    have he' : fderiv ℝ g (x, r) (v, 0) = (r • D v) ⬝ᵥ x + A (r • x) ⬝ᵥ v := by
      simpa only [zero_smul, add_zero] using he
    have hs := curl_pairing D v x
    rw [show curl D = 0 from hc (r • x), zero_dotProduct, eq_comm, sub_eq_zero] at hs
    rw [he', smul_dotProduct, hs]
    have hlinear : HasDerivAt (fun r : ℝ => r • x) x r := by
      simpa only [one_smul] using! (hasDerivAt_id r).smul_const x
    have hf := (hasDerivAt_id r).mul (hasDerivAt_dot
      ((hA.differentiable (by norm_num) (r • x)).hasFDerivAt.comp_hasDerivAt r hlinear)
      (hasDerivAt_const r v))
    simpa [dotProduct_zero, add_comm] using! hf
  have hcont : Continuous (fun r => fderiv ℝ g (x, r) (v, 0)) :=
    (((contDiff_one_iff_fderiv.mp hg).2).comp (continuous_const.prodMk continuous_id)).clm_apply
      continuous_const
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hderiv r)
    (hcont.intervalIntegrable _ _)]
  simp [f]

private theorem divergence_cross (D E : V →L[ℝ] V) (u v : V) :
    (∑ i, (D (axis i) ⨯₃ v + u ⨯₃ E (axis i)) i) = curl D ⬝ᵥ v - u ⬝ᵥ curl E := by
  simp [Fin.sum_univ_three, cross_apply, dotProduct, curl, Pi.add_apply]
  ring

/-- With constant boundary loops, all three potentials are curl free. Their
signed triple product is the divergence of a compactly supported field. -/
theorem signedTriple_integral_zero_of_curlFree (A : Fin 3 → V → V)
    (hA : ∀ i, ContDiff ℝ 1 (A i)) (hc : ∀ i x, curl (fderiv ℝ (A i) x) = 0)
    {R : ℝ} (hR : 0 ≤ R) (hbound : ∀ i x, R < ‖x‖ → A i x = 0) :
    (∫ x, signedTriple (fun i => A i x)) = 0 := by
  let P := radialPrimitive (A 0)
  let W (x : V) := P x • (A 2 x ⨯₃ A 1 x)
  let J (x : V) := signedTriple (fun i => A i x)
  have hP : ContDiff ℝ 1 P := radialPrimitive_smooth (hA 0)
  have hW : ContDiff ℝ 1 W := hP.smul (contDiff_cross (hA 2) (hA 1))
  have hJ : Continuous J := (contDiff_dot (hA 0) (contDiff_cross (hA 2) (hA 1))).continuous
  have he (x : V) : (∑ i, fderiv ℝ W x (axis i) i) = J x := by
    let D := fderiv ℝ (A 2) x
    let E := fderiv ℝ (A 1) x
    have hd (i : Fin 3) : fderiv ℝ W x (axis i) =
        P x • (D (axis i) ⨯₃ A 1 x + A 2 x ⨯₃ E (axis i)) +
          (A 0 x ⬝ᵥ axis i) • (A 2 x ⨯₃ A 1 x) := by
      have h₀ := directional_on_line x (axis i) (hP.differentiable (by norm_num) x)
      have h₁ := directional_on_line x (axis i) ((hA 2).differentiable (by norm_num) x)
      have h₂ := directional_on_line x (axis i) ((hA 1).differentiable (by norm_num) x)
      have hw := directional_on_line x (axis i) (hW.differentiable (by norm_num) x)
      have hh := h₀.smul (hasDerivAt_cross h₁ h₂)
      simp only [zero_smul, add_zero] at hh
      have he' : fderiv ℝ P x (axis i) = A 0 x ⬝ᵥ axis i := radialPrimitive_fderiv (hA 0) (hc 0) x _
      rw [he'] at hh
      exact hw.unique hh
    have hz : (∑ i, (D (axis i) ⨯₃ A 1 x + A 2 x ⨯₃ E (axis i)) i) = 0 := by
      rw [divergence_cross, show curl D = 0 from hc 2 x, show curl E = 0 from hc 1 x]
      simp
    have hh (i : Fin 3) : A 0 x ⬝ᵥ axis i = A 0 x i := by simp [dotProduct, axis, Pi.single_apply]
    calc
      _ = ∑ i, (P x * (D (axis i) ⨯₃ A 1 x + A 2 x ⨯₃ E (axis i)) i +
          A 0 x i * (A 2 x ⨯₃ A 1 x) i) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hd, hh]
        rfl
      _ = P x * (∑ i, (D (axis i) ⨯₃ A 1 x + A 2 x ⨯₃ E (axis i)) i) + J x := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
        rfl
      _ = J x := by rw [hz, mul_zero, zero_add]
  let lo : V := fun _ => -(R + 1)
  let hi : V := fun _ => R + 1
  have hle : lo ≤ hi := fun i => by dsimp [lo, hi]; linarith
  have hlarge (x : V) (hx : x ∉ Icc lo hi) : R < ‖x‖ := by
    by_contra! h
    apply hx
    refine ⟨fun i => ?_, fun i => ?_⟩
    all_goals
      have hi := (norm_le_pi_norm x i).trans h
      rw [Real.norm_eq_abs] at hi
      dsimp [lo, hi]
      linarith [(abs_le.mp hi).1, (abs_le.mp hi).2]
  have hcompact : (∫ x in Icc lo hi, J x) = ∫ x, J x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [J, signedTriple, hbound 0 x (hlarge x hx)])
  rw [← hcompact]
  have he' : (fun x => ∑ i : Fin 3, fderiv ℝ W x (Pi.single i 1) i) = J := funext he
  have hd := MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable lo hi hle W (fderiv ℝ W)
    (∅ : Set V) countable_empty hW.continuous.continuousOn
    (fun x _ => (hW.differentiable (by norm_num) x).hasFDerivAt)
    (by rw [he']; exact hJ.continuousOn.integrableOn_compact isCompact_Icc)
  rw [he'] at hd
  rw [hd]
  apply Finset.sum_eq_zero
  intro i _
  have hf (r : ℝ) (hr : |r| = R + 1) (x : Fin 2 → ℝ) : W (Fin.insertNth i r x) = 0 := by
    let y := Fin.insertNth (α := fun _ : Fin 3 => ℝ) i r x
    have hx := norm_le_pi_norm y i
    change ‖Fin.insertNth (α := fun _ : Fin 3 => ℝ) i r x i‖ ≤ ‖y‖ at hx
    rw [Fin.insertNth_apply_same, Real.norm_eq_abs, hr] at hx
    have hz : R < ‖y‖ := (by linarith : R < R + 1).trans_le hx
    change P y • (A 2 y ⨯₃ A 1 y) = 0
    rw [hbound 2 y hz]
    simp
  simp only [hf (hi i) (by dsimp [hi]; rw [abs_of_nonneg (by linarith)]),
    hf (lo i) (by dsimp [lo]; rw [abs_neg, abs_of_nonneg (by linarith)]), Pi.zero_apply, integral_zero,
    sub_zero]

end
end CookBorromean.Borromean
