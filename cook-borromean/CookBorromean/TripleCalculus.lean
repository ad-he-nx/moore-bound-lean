module

public import CookBorromean.SmoothLinkHomotopy
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

set_option backward.isDefEq.respectTransparency false


/-! Calculus for the compactly supported currents used in the triple-linking proof. -/

open Set MeasureTheory Filter Metric
open scoped ContDiff Matrix Topology

namespace CookBorromean.Borromean

noncomputable section

set_option maxHeartbeats 500000

abbrev V := Fin 3 → ℝ

section Parametric

variable {P E Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [ProperSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
  [SecondCountableTopology Y] {μ : Measure Y} [IsLocallyFiniteMeasure μ]

/-- On a compact integration domain, jointly continuous partial derivatives
are locally uniformly bounded, allowing differentiation under the integral. -/
theorem hasFDerivAt_compactIntegral {F : P → Y → E} {D : P → Y → P →L[ℝ] E}
    {S : Set Y} (hS : IsCompact S) (hSm : MeasurableSet S) (hF : Continuous (Function.uncurry F))
    (hD : Continuous (Function.uncurry D)) (hd : ∀ p y, HasFDerivAt (F · y) (D p y) p) (p : P) :
    HasFDerivAt (fun q => ∫ y in S, F q y ∂μ) (∫ y in S, D p y ∂μ) p := by
  obtain ⟨M, hM⟩ := ((isCompact_closedBall p 1).prod hS).bddAbove_image hD.norm.continuousOn
  have hc (q : P) : Continuous (F q) := hF.comp (continuous_const.prodMk continuous_id)
  have hcD : Continuous (D p) := hD.comp (continuous_const.prodMk continuous_id)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := μ.restrict S) (s := Metric.ball p 1)
    (bound := fun _ => M) (Metric.ball_mem_nhds p zero_lt_one) (.of_forall fun q => (hc q).aestronglyMeasurable)
    ((hc p).continuousOn.integrableOn_compact hS) hcD.aestronglyMeasurable ?_
    (integrableOn_const hS.measure_ne_top)
    (.of_forall fun y q _ => hd q y)
  rw [ae_restrict_iff' hSm]
  refine Eventually.of_forall fun y hy q hq => ?_
  apply hM
  exact ⟨(q, y), mem_prod.mpr ⟨ball_subset_closedBall hq, hy⟩, rfl⟩

end Parametric

section Time

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

def timeD (F : ℝ × X → E) (p : ℝ × X) : E := fderiv ℝ F p (1, 0)

def spaceD (F : ℝ × X → E) (p : ℝ × X) : X →L[ℝ] E :=
  (fderiv ℝ F p).comp (ContinuousLinearMap.inr ℝ ℝ X)

theorem hasDerivAt_timeD {F : ℝ × X → E} {t : ℝ} {x : X}
    (hF : DifferentiableAt ℝ F (t, x)) : HasDerivAt (fun s => F (s, x)) (timeD F (t, x)) t := by
  exact hF.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))

theorem hasFDerivAt_spaceD {F : ℝ × X → E} {t : ℝ} {x : X}
    (hF : DifferentiableAt ℝ F (t, x)) : HasFDerivAt (fun y => F (t, y)) (spaceD F (t, x)) x := by
  exact hF.hasFDerivAt.comp x ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))

theorem fderiv_pair_apply {F : ℝ × X → E} (p : ℝ × X) (a : ℝ) (v : X) :
    fderiv ℝ F p (a, v) = a • timeD F p + spaceD F p v := by
  rw [show (a, v) = a • ((1, 0) : ℝ × X) + (0, v) by simp, map_add, map_smul]
  rfl

theorem contDiff_timeD {F : ℝ × X → E} {n : WithTop ℕ∞} (hF : ContDiff ℝ (n + 1) F) :
    ContDiff ℝ n (timeD F) := hF.fderiv_right (m := n) le_rfl |>.clm_apply contDiff_const

theorem contDiff_spaceD {F : ℝ × X → E} {n : WithTop ℕ∞} (hF : ContDiff ℝ (n + 1) F) :
    ContDiff ℝ n (spaceD F) := (hF.fderiv_right (m := n) le_rfl).clm_comp contDiff_const

variable [ProperSpace X] [CompleteSpace E]

omit [CompleteSpace E] in
theorem hasFDerivAt_intervalParameter {F : X × ℝ → E} (hF : ContDiff ℝ 1 F)
    {a b : ℝ} (hab : a ≤ b) (x : X) :
    HasFDerivAt (fun y => ∫ t in a..b, F (y, t))
      (∫ t in a..b, (fderiv ℝ F (x, t)).comp (ContinuousLinearMap.inl ℝ X ℝ)) x := by
  have hD : Continuous fun p : X × ℝ => (fderiv ℝ F p).comp (ContinuousLinearMap.inl ℝ X ℝ) :=
    ((contDiff_one_iff_fderiv.mp hF).2).clm_comp continuous_const
  simp only [intervalIntegral.integral_of_le hab,
    setIntegral_congr_set (Ioc_ae_eq_Icc (α := ℝ) (μ := volume))]
  refine hasFDerivAt_compactIntegral (F := fun y t => F (y, t))
    (D := fun y t => (fderiv ℝ F (y, t)).comp (ContinuousLinearMap.inl ℝ X ℝ))
    isCompact_Icc measurableSet_Icc hF.continuous hD ?_ x
  intro y t
  exact (hF.differentiable (by norm_num) (y, t)).hasFDerivAt.comp y
    ((hasFDerivAt_id y).prodMk (hasFDerivAt_const t y))

omit [CompleteSpace E] in
theorem contDiff_intervalParameter {F : X × ℝ → E} (hF : ContDiff ℝ 1 F)
    {a b : ℝ} (hab : a ≤ b) : ContDiff ℝ 1 (fun x => ∫ t in a..b, F (x, t)) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun x => (hasFDerivAt_intervalParameter hF hab x).differentiableAt, ?_⟩
  have he : fderiv ℝ (fun x => ∫ t in a..b, F (x, t)) = fun x =>
      ∫ t in a..b, (fderiv ℝ F (x, t)).comp (ContinuousLinearMap.inl ℝ X ℝ) :=
    funext fun x => (hasFDerivAt_intervalParameter hF hab x).fderiv
  rw [he]
  simp only [intervalIntegral.integral_of_le hab,
    setIntegral_congr_set (Ioc_ae_eq_Icc (α := ℝ) (μ := volume))]
  exact continuous_parametric_integral_of_continuous
    (((contDiff_one_iff_fderiv.mp hF).2).clm_comp continuous_const) isCompact_Icc

omit [CompleteSpace E] in
theorem fderiv_intervalParameter_apply {F : X × ℝ → E} (hF : ContDiff ℝ 1 F)
    {a b : ℝ} (hab : a ≤ b) (x v : X) :
    fderiv ℝ (fun y => ∫ t in a..b, F (y, t)) x v =
      ∫ t in a..b, fderiv ℝ F (x, t) (v, 0) := by
  rw [(hasFDerivAt_intervalParameter hF hab x).fderiv]
  have hc : Continuous fun t => (fderiv ℝ F (x, t)).comp (ContinuousLinearMap.inl ℝ X ℝ) :=
    (((contDiff_one_iff_fderiv.mp hF).2).comp (continuous_const.prodMk continuous_id)).clm_comp
      continuous_const
  exact ContinuousLinearMap.intervalIntegral_apply (hc.intervalIntegrable _ _) v

omit [CompleteSpace E] in
/-- Integration with a variable upper time bound retains continuous first derivatives. -/
theorem contDiff_primitive {F : ℝ × X → E} (hF : ContDiff ℝ 1 F) :
    ContDiff ℝ 1 (fun p : ℝ × X => ∫ t in (0 : ℝ)..p.1, F (t, p.2)) := by
  have hG : ContDiff ℝ 1 (fun q : (ℝ × X) × ℝ => F (q.1.1 * q.2, q.1.2)) :=
    hF.comp ((contDiff_fst.fst.mul contDiff_snd).prodMk contDiff_fst.snd)
  have h := contDiff_fst.smul (contDiff_intervalParameter hG (a := 0) (b := 1) zero_le_one)
  convert h using 1
  funext p
  simpa only [mul_zero, mul_one] using!
    (intervalIntegral.smul_integral_comp_mul_left (fun t => F (t, p.2)) (a := 0) (b := 1) p.1).symm

theorem timeD_primitive {F : ℝ × X → E} (hF : ContDiff ℝ 1 F) (t : ℝ) (x : X) :
    timeD (fun p : ℝ × X => ∫ u in (0 : ℝ)..p.1, F (u, p.2)) (t, x) = F (t, x) := by
  have h₁ := hasDerivAt_timeD ((contDiff_primitive hF).differentiable (by norm_num) (t, x))
  have hc : Continuous (fun u => F (u, x)) := hF.continuous.comp (continuous_id.prodMk continuous_const)
  have h₂ := (hc.integral_hasStrictDerivAt 0 t).hasDerivAt
  exact h₁.unique h₂

omit [CompleteSpace E] in
theorem spaceD_primitive {F : ℝ × X → E} (hF : ContDiff ℝ 1 F) (t : ℝ) (x : X) (ht : 0 ≤ t) :
    spaceD (fun p : ℝ × X => ∫ u in (0 : ℝ)..p.1, F (u, p.2)) (t, x) =
      ∫ u in (0 : ℝ)..t, spaceD F (u, x) := by
  have h₁ := hasFDerivAt_spaceD ((contDiff_primitive hF).differentiable (by norm_num) (t, x))
  have h₂ : ContDiff ℝ 1 (fun p : X × ℝ => F (p.2, p.1)) :=
    hF.comp (contDiff_snd.prodMk contDiff_fst)
  have he (u : ℝ) : (fderiv ℝ (fun p : X × ℝ => F (p.2, p.1)) (x, u)).comp
      (ContinuousLinearMap.inl ℝ X ℝ) = spaceD F (u, x) := by
    have h := (hF.differentiable (by norm_num) (u, x)).hasFDerivAt.comp (x, u)
      (ContinuousLinearEquiv.prodComm ℝ X ℝ).hasFDerivAt
    change (fderiv ℝ (F ∘ (ContinuousLinearEquiv.prodComm ℝ X ℝ)) (x, u)).comp _ = _
    rw [h.fderiv]
    rfl
  have hd := hasFDerivAt_intervalParameter h₂ ht x
  simp_rw [he] at hd
  exact h₁.unique hd

end Time

section Vector

def axis (i : Fin 3) : V := Pi.single i 1

def curl (D : V →L[ℝ] V) : V :=
  ![D (axis 1) 2 - D (axis 2) 1, D (axis 2) 0 - D (axis 0) 2,
    D (axis 0) 1 - D (axis 1) 0]

def grad (D : V →L[ℝ] ℝ) : V := fun i => D (axis i)

theorem axis_expansion (u : V) : (∑ i, u i • axis i) = u := by
  ext i
  simp [axis, Finset.sum_apply, Pi.smul_apply, Pi.single_apply]

theorem clm_apply_axis {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : V →L[ℝ] E) (u : V) : D u = u 0 • D (axis 0) + u 1 • D (axis 1) + u 2 • D (axis 2) := by
  conv_lhs => rw [← axis_expansion u]
  rw [map_sum, Fin.sum_univ_three]
  simp

theorem grad_dot (D : V →L[ℝ] ℝ) (u : V) : grad D ⬝ᵥ u = D u := by
  rw [clm_apply_axis D u]
  simp [dotProduct, grad, Fin.sum_univ_three, mul_comm]

theorem curl_pairing (D : V →L[ℝ] V) (u v : V) :
    curl D ⬝ᵥ (u ⨯₃ v) = (D u) ⬝ᵥ v - (D v) ⬝ᵥ u := by
  rw [clm_apply_axis D u, clm_apply_axis D v]
  simp [dotProduct, curl, cross_apply, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply]
  ring

theorem curl_scalar_mul (D : V →L[ℝ] ℝ) (u : V) :
    curl (D.smulRight u) = grad D ⨯₃ u := by
  ext i
  fin_cases i <;> rfl

def curlCLM : (V →L[ℝ] V) →L[ℝ] V :=
  ({ toFun := curl
     map_add' := by intro D E; ext i; fin_cases i <;> simp [curl] <;> ring
     map_smul' := by intro r D; ext i; fin_cases i <;> simp [curl] <;> ring } :
    (V →L[ℝ] V) →ₗ[ℝ] V).toContinuousLinearMap

@[simp] theorem curlCLM_apply (D : V →L[ℝ] V) : curlCLM D = curl D := rfl

def dotCLM (u : V) : V →L[ℝ] ℝ :=
  ({ toFun := fun v => v ⬝ᵥ u
     map_add' := fun _ _ => add_dotProduct _ _ _
     map_smul' := fun _ _ => smul_dotProduct _ _ _ } : V →ₗ[ℝ] ℝ).toContinuousLinearMap

@[simp] theorem dotCLM_apply (u v : V) : dotCLM u v = v ⬝ᵥ u := rfl

theorem contDiff_dot {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : WithTop ℕ∞} {F G : X → V} (hF : ContDiff ℝ n F) (hG : ContDiff ℝ n G) :
    ContDiff ℝ n (fun x => F x ⬝ᵥ G x) := by
  unfold dotProduct
  exact ContDiff.sum fun i _ => ((contDiff_pi.mp hF) i).mul ((contDiff_pi.mp hG) i)

theorem contDiff_cross {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : WithTop ℕ∞} {F G : X → V} (hF : ContDiff ℝ n F) (hG : ContDiff ℝ n G) :
    ContDiff ℝ n (fun x => F x ⨯₃ G x) := by
  apply contDiff_pi.mpr
  intro i
  have h (j k : Fin 3) : ContDiff ℝ n (fun x => F x j * G x k - F x k * G x j) :=
    (((contDiff_pi.mp hF) j).mul ((contDiff_pi.mp hG) k)).sub
    (((contDiff_pi.mp hF) k).mul ((contDiff_pi.mp hG) j))
  fin_cases i
  · exact h 1 2
  · exact h 2 0
  · exact h 0 1

theorem hasDerivAt_dot {F G : ℝ → V} {u v : V} {t : ℝ}
    (hF : HasDerivAt F u t) (hG : HasDerivAt G v t) :
    HasDerivAt (fun x => F x ⬝ᵥ G x) (u ⬝ᵥ G t + F t ⬝ᵥ v) t := by
  have h (i : Fin 3) : HasDerivAt (fun x => F x i * G x i) (u i * G t i + F t i * v i) t := by
    have h₁ : HasDerivAt (fun x => F x i) (u i) t :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasFDerivAt.comp_hasDerivAt t hF
    have h₂ : HasDerivAt (fun x => G x i) (v i) t :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasFDerivAt.comp_hasDerivAt t hG
    exact h₁.mul h₂
  simp only [dotProduct, Fin.sum_univ_three]
  convert ((h 0).add (h 1)).add (h 2) using 1
  ring

theorem hasDerivAt_cross {F G : ℝ → V} {u v : V} {t : ℝ}
    (hF : HasDerivAt F u t) (hG : HasDerivAt G v t) :
    HasDerivAt (fun x => F x ⨯₃ G x) (u ⨯₃ G t + F t ⨯₃ v) t := by
  apply hasDerivAt_pi.mpr
  intro i
  have h₁ (j : Fin 3) : HasDerivAt (fun x => F x j) (u j) t :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j).hasFDerivAt.comp_hasDerivAt t hF
  have h₂ (j : Fin 3) : HasDerivAt (fun x => G x j) (v j) t :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j).hasFDerivAt.comp_hasDerivAt t hG
  have h (j k : Fin 3) : HasDerivAt (fun x => F x j * G x k - F x k * G x j)
      (u j * G t k - u k * G t j + (F t j * v k - F t k * v j)) t := by
    convert ((h₁ j).mul (h₂ k)).sub ((h₁ k).mul (h₂ j)) using 1
    ring
  fin_cases i
  · exact h 1 2
  · exact h 2 0
  · exact h 0 1

end Vector

end
end CookBorromean.Borromean
