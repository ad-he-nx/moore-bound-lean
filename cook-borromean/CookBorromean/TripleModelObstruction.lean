module

public import CookBorromean.TripleEndpoints
public import CookBorromean.TripleNormalization
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public section

set_option backward.privateInPublic true
set_option backward.isDefEq.respectTransparency false


/-! Evaluation at the explicit Borromean model and at a contraction endpoint. -/

open Set MeasureTheory Metric
open scoped ContDiff Matrix

namespace CookBorromean.Borromean

noncomputable section

local notation "strip" => Icc (0 : ℝ) 1
local notation "angles" => Icc (0 : ℝ) period

private abbrev toV := EuclideanSpace.equiv (Fin 3) ℝ

private def ellipse (i : Fin 3) (s : ℝ) : V :=
  ![![2 * Real.cos s, Real.sin s, 0], ![0, 2 * Real.cos s, Real.sin s],
    ![Real.sin s, 0, 2 * Real.cos s]] i

private def velocity (i : Fin 3) (s : ℝ) : V :=
  ![![2 * -Real.sin s, Real.cos s, 0], ![0, 2 * -Real.sin s, Real.cos s],
    ![Real.cos s, 0, 2 * -Real.sin s]] i

private theorem exp_eq (s : ℝ) : (Circle.exp s : ℂ) = (Real.cos s : ℂ) + (Real.sin s : ℂ) * Complex.I := by
  rw [Circle.coe_exp, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

private theorem ellipse_eq (i : Fin 3) (s : ℝ) : ellipse i s = toV (model i (Circle.exp s)) := by
  have h₁ : (Circle.exp s : ℂ).re = Real.cos s := by rw [exp_eq]; simp; rfl
  have h₂ : (Circle.exp s : ℂ).im = Real.sin s := by rw [exp_eq]; simp; rfl
  fin_cases i <;> apply funext <;> intro k <;> fin_cases k <;>
    first | exact congrArg (fun u : ℝ => 2 * u) h₁.symm | exact h₂.symm | rfl

private theorem ellipse_smooth (i : Fin 3) : ContDiff ℝ 2 (ellipse i) := by
  have hc : ContDiff ℝ 2 (fun s => 2 * Real.cos s) := contDiff_const.mul Real.contDiff_cos
  have hs : ContDiff ℝ 2 Real.sin := Real.contDiff_sin
  apply contDiff_pi.mpr
  intro k
  fin_cases i <;> fin_cases k <;> first | exact hc | exact hs | exact contDiff_const

private theorem ellipse_derivative (i : Fin 3) (s : ℝ) : HasDerivAt (ellipse i) (velocity i s) s := by
  have hc := (Real.hasDerivAt_cos s).const_mul 2
  have hs := Real.hasDerivAt_sin s
  apply hasDerivAt_pi.mpr
  intro k
  fin_cases i <;> fin_cases k <;> first | exact hc | exact hs | exact hasDerivAt_const s 0

private def radial (i : Fin 3) : LoopMotion where
  curve p := p.1 • ellipse i p.2
  smooth := contDiff_fst.smul ((ellipse_smooth i).comp contDiff_snd)
  seam r := by rw [ellipse_eq, ellipse_eq]; simp [period]

private theorem radial_time (i : Fin 3) (r s : ℝ) : timeD (radial i).curve (r, s) = ellipse i s := by
  have h := hasDerivAt_timeD ((radial i).smooth.differentiable (by norm_num) (r, s))
  exact h.unique (by simpa only [one_smul] using! (hasDerivAt_id r).smul_const (ellipse i s))

private theorem radial_angle (i : Fin 3) (r s : ℝ) : angleD (radial i).curve (r, s) = r • velocity i s :=
  (hasDerivAt_angleD ((radial i).smooth.differentiable (by norm_num) (r, s))).unique
    ((ellipse_derivative i s).const_smul r)

private theorem radial_normal (i : Fin 3) (r s : ℝ) :
    timeD (radial i).curve (r, s) ⨯₃ angleD (radial i).curve (r, s) = (2 * r) • axis (normalAxis i) := by
  rw [radial_time, radial_angle]
  apply funext
  intro k
  fin_cases i <;> fin_cases k <;>
    simp [ellipse, velocity, axis, normalAxis, cross_apply, Pi.smul_apply] <;>
    linear_combination (2 * r) * Real.sin_sq_add_cos_sq s

private theorem radial_bound (i : Fin 3) (r : ℝ) (hr : r ∈ strip) (s : ℝ) : ‖(radial i).curve (r, s)‖ ≤ 2 := by
  have h : ‖ellipse i s‖ ≤ 2 := (pi_norm_le_iff_of_nonneg (by norm_num)).mpr (fun j => by
    have hc : |2 * Real.cos s| ≤ 2 := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      linarith [Real.abs_cos_le_one s]
    have hs : |Real.sin s| ≤ 2 := (Real.abs_sin_le_one s).trans (by norm_num)
    fin_cases i <;> fin_cases j <;> first | exact hc | exact hs | simp [ellipse])
  change ‖r • ellipse i s‖ ≤ 2
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr.1]
  nlinarith only [mul_le_mul_of_nonneg_left h hr.1, hr.2]

/-- The smoothed spatial potential of the oriented elliptical disk. -/
def diskPotential (ρ : V → ℝ) (i : Fin 3) (x : V) : V :=
  (radial i).potential ρ (fun _ => 0) (1, x)

private theorem diskPotential_smooth (ρ : V → ℝ) (hρ : ContDiff ℝ 1 ρ) (i : Fin 3) :
    ContDiff ℝ 1 (diskPotential ρ i) :=
  ((radial i).potential_smooth ρ hρ contDiff_const).comp (contDiff_const.prodMk contDiff_id)

private theorem diskPotential_curl (ρ : V → ℝ) (hρ : ContDiff ℝ 1 ρ) (i : Fin 3) (x : V) :
    curl (fderiv ℝ (diskPotential ρ i) x) = (radial i).flux ρ (1, x) := by
  have h : ∀ x : V, curl (fderiv ℝ (fun _ : V => (0 : V)) x) = (radial i).flux ρ (0, x) := by
    intro x
    rw [fderiv_fun_const]
    simp [curl, LoopMotion.flux, LoopMotion.fluxIntegrand, radial_angle]
  have he := (hasFDerivAt_spaceD (((radial i).potential_smooth ρ hρ (A := fun _ => 0)
    contDiff_const).differentiable (by norm_num) (1, x))).fderiv
  change fderiv ℝ (diskPotential ρ i) x = _ at he
  rw [he]
  exact (radial i).potential_curl ρ hρ contDiff_const h 1 x zero_le_one

private theorem diskPotential_zero (ρ : V → ℝ) (i : Fin 3) (x : V)
    (h : ∀ r ∈ strip, ∀ s ∈ angles, ρ (x - (radial i).curve (r, s)) = 0) :
    diskPotential ρ i x = 0 := by
  unfold diskPotential LoopMotion.potential
  simp only [zero_add]
  calc
    _ = ∫ _r in (0 : ℝ)..1, (0 : V) := intervalIntegral.integral_congr fun r hr =>
      (radial i).sweep_zero ρ (h r (by simpa only [uIcc_of_le zero_le_one] using hr))
    _ = 0 := by simp

private def diskWeight (ρ : V → ℝ) (i : Fin 3) (x : V) : ℝ :=
  ∫ r in (0 : ℝ)..1, ∫ s in (0 : ℝ)..period, ρ (x - (radial i).curve (r, s)) * (2 * r)

private theorem diskPotential_eq_weight (ρ : V → ℝ) (i : Fin 3) (x : V) :
    diskPotential ρ i x = diskWeight ρ i x • axis (normalAxis i) := by
  unfold diskPotential LoopMotion.potential LoopMotion.sweep LoopMotion.sweepIntegrand diskWeight
  simp only [zero_add, radial_normal, smul_smul, intervalIntegral.integral_smul_const]

/-- A spatial smoothing kernel obtained from a one-dimensional kernel. -/
def productKernel (g : ℝ → ℝ) (x : V) : ℝ := g (x 0) * g (x 1) * g (x 2)

private theorem productKernel_permute (g : ℝ → ℝ) (x : V) (i : Fin 3) :
    productKernel g x = g (x (normalAxis i)) * g (x (majorAxis i)) * g (x (minorAxis i)) := by
  fin_cases i <;> dsimp [productKernel, normalAxis, majorAxis, minorAxis] <;> ring

private theorem exists_large_normal {ε : ℝ} (hε : 0 ≤ ε) {x : V} (hx : ε < ‖x‖) :
    ∃ i : Fin 3, ε < |x (normalAxis i)| := by
  by_contra! hn
  apply (not_le_of_gt hx)
  apply (pi_norm_le_iff_of_nonneg hε).mpr
  intro i
  rw [Real.norm_eq_abs]
  fin_cases i
  · exact hn 1
  · exact hn 2
  · exact hn 0

private theorem diskWeight_product (g : ℝ → ℝ) (i : Fin 3) (x : V) :
    diskWeight (productKernel g) i x = g (x (normalAxis i)) *
      ∫ r in (0 : ℝ)..1, ∫ s in (0 : ℝ)..period,
        g (x (majorAxis i) - 2 * (r * Real.cos s)) *
          g (x (minorAxis i) - r * Real.sin s) * (2 * r) := by
  unfold diskWeight
  simp_rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro r _
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only
  rw [productKernel_permute g _ i]
  have hn : (radial i).curve (r, s) (normalAxis i) = 0 := by
    fin_cases i <;> change r * 0 = 0 <;> rw [mul_zero]
  have ha : (radial i).curve (r, s) (majorAxis i) = 2 * (r * Real.cos s) := by
    fin_cases i <;> change r * (2 * Real.cos s) = 2 * (r * Real.cos s) <;> ring
  have hb : (radial i).curve (r, s) (minorAxis i) = r * Real.sin s := by
    fin_cases i <;> rfl
  simp only [Pi.sub_apply, hn, ha, hb, sub_zero]
  ring

/-- The oriented Borromean model has signed triple integral `-1` for every
sufficiently small product kernel of mass one. -/
theorem model_integral_eq_neg_one (g : ℝ → ℝ) (hg : Continuous g) (hm : ∫ u, g u = 1)
    {ε : ℝ} (hε : 0 ≤ ε) (hs : ε ≤ 1 / 4) (hz : ∀ u, ε < |u| → g u = 0) :
    (∫ x, signedTriple (fun i => diskPotential (productKernel g) i x)) = -1 := by
  let ρ := productKernel g
  have hv : (∫ x, productKernel g x) = 1 := by
    have h : productKernel g = fun x => ∏ i : Fin 3, g (x i) := by
      funext x
      simp [productKernel, Fin.prod_univ_three]
    rw [h, integral_fintype_prod_volume_eq_pow, hm, one_pow]
  have hpt (x : V) : signedTriple (fun i => diskPotential ρ i x) = -productKernel g x := by
    have he : signedTriple (fun i => diskPotential ρ i x) =
        -(diskWeight ρ 0 x * diskWeight ρ 1 x * diskWeight ρ 2 x) := by
      simp only [signedTriple, diskPotential_eq_weight]
      change (diskWeight ρ 0 x • axis 2) ⬝ᵥ
        ((diskWeight ρ 2 x • axis 1) ⨯₃ (diskWeight ρ 1 x • axis 0)) = _
      simp [dotProduct, axis, cross_apply, Pi.single_apply, Pi.smul_apply]
      ring
    rw [he]
    by_cases hx : ‖x‖ ≤ ε
    · have hw (i : Fin 3) : diskWeight ρ i x = g (x (normalAxis i)) := by
        have h (j : Fin 3) : |x j| ≤ ε := by
          rw [← Real.norm_eq_abs]
          exact (norm_le_pi_norm x j).trans hx
        rw [diskWeight_product, ellipse_mass_one g hg hm hs hz (h _) (h _), mul_one]
      rw [hw 0, hw 1, hw 2]
      change -(g (x 2) * g (x 0) * g (x 1)) = -(g (x 0) * g (x 1) * g (x 2))
      ring
    · obtain ⟨i, hi⟩ := exists_large_normal hε (lt_of_not_ge hx)
      have h := hz _ hi
      have hw : diskWeight ρ i x = 0 := by rw [diskWeight_product, h, zero_mul]
      rw [productKernel_permute g x i, h, zero_mul, zero_mul, neg_zero]
      fin_cases i
      · rw [show diskWeight ρ 0 x = 0 from hw]; simp
      · rw [show diskWeight ρ 1 x = 0 from hw]; simp
      · rw [show diskWeight ρ 2 x = 0 from hw]; simp
  calc
    _ = ∫ x, -productKernel g x := integral_congr_ae (Filter.Eventually.of_forall hpt)
    _ = -1 := by rw [integral_neg, hv]

private theorem compact_positive_lower {X : Type*} [TopologicalSpace X] {S : Set X} {f : X → ℝ}
    (hc : IsCompact S) (hn : S.Nonempty) (hf : Continuous f) (hp : ∀ x ∈ S, 0 < f x) :
    ∃ d > 0, ∀ x ∈ S, d ≤ f x := by
  obtain ⟨d, ⟨x, hx, rfl⟩, hl⟩ := (hc.image hf).exists_isLeast (hn.image f)
  exact ⟨f x, hp x hx, fun y hy => hl (mem_image_of_mem _ hy)⟩

private theorem radial_mem_disk (i : Fin 3) (r : ℝ) (hr : r ∈ strip) (s : ℝ) :
    r • model i (Circle.exp s) ∈ disk i := by
  have h0 : (0 : Space) ∈ disk i := by simp [disk, PiLp.zero_apply]
  have h := disk_convex i (model_mem_disk i (Circle.exp s)) h0 hr.1 (sub_nonneg.mpr hr.2)
    (show r + (1 - r) = 1 by ring)
  simpa only [smul_zero, add_zero] using h

private theorem disk_clearance : ∃ d > 0, ∀ i s, s ∈ angles → ∀ r ∈ strip, ∀ u ∈ angles,
    d < dist (ellipse i s) ((radial (missedDisk i)).curve (r, u)) := by
  let S : Set (ℝ × ℝ × ℝ) := angles ×ˢ (strip ×ˢ angles)
  have hS : IsCompact S := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have h0 : (0 : ℝ) ∈ angles := ⟨le_rfl, period_pos.le⟩
  have hn : S.Nonempty := ⟨(0, 0, 0), h0, ⟨le_rfl, zero_le_one⟩, h0⟩
  have bound (i : Fin 3) : ∃ d > 0, ∀ p ∈ S,
      d ≤ dist (ellipse i p.1) ((radial (missedDisk i)).curve p.2) := by
    apply compact_positive_lower hS hn
      (((ellipse_smooth i).continuous.comp continuous_fst).dist
        ((radial (missedDisk i)).smooth.continuous.comp continuous_snd))
    intro p hp
    apply dist_pos.mpr
    change ellipse i p.1 ≠ p.2.1 • ellipse (missedDisk i) p.2.2
    rw [ellipse_eq]
    change toV (model i (Circle.exp p.1)) ≠ p.2.1 • ellipse (missedDisk i) p.2.2
    rw [ellipse_eq, ← map_smul]
    intro he
    have hy := radial_mem_disk (missedDisk i) p.2.1 hp.2.1 p.2.2
    apply disjoint_left.mp (model_misses_disk i) (mem_range_self (Circle.exp p.1))
    rw [toV.injective he]
    exact hy
  choose d hd hle using bound
  obtain ⟨e, he, hl⟩ := Blocking.exists_pos_lt_finite Finset.univ d (fun i _ => hd i)
  exact ⟨e, he, fun i s hs r hr u hu => (hl i (Finset.mem_univ _)).trans_le
    (hle i (s, r, u) ⟨hs, hr, hu⟩)⟩

private def angleComplex (s : ℝ) : ℂ := (Real.cos s : ℂ) + (Real.sin s : ℂ) * Complex.I

private theorem angleComplex_smooth : ContDiff ℝ 2 angleComplex :=
  (Complex.ofRealCLM.contDiff.comp Real.contDiff_cos).add
    ((Complex.ofRealCLM.contDiff.comp Real.contDiff_sin).mul contDiff_const)

private def fromSmooth (F : ℝ × ℂ → Space) (hF : ContDiff ℝ ∞ F) : LoopMotion where
  curve p := toV (F (p.1, angleComplex p.2))
  smooth := toV.contDiff.comp ((hF.of_le (m := 2) (by decide)).comp
    (contDiff_fst.prodMk (angleComplex_smooth.comp contDiff_snd)))
  seam t := by
    have h : angleComplex period = angleComplex 0 := by
      rw [show angleComplex period = (Circle.exp period : ℂ) from (exp_eq period).symm,
        show angleComplex 0 = (Circle.exp 0 : ℂ) from (exp_eq 0).symm]
      simp [period]
    rw [h]

private theorem motion_clearance {H : Fin 3 → LoopMotion}
    (hd : ∀ i j : Fin 3, i ≠ j → ∀ t ∈ strip, ∀ s ∈ angles, ∀ u ∈ angles,
      (H i).curve (t, s) ≠ (H j).curve (t, u)) :
    ∃ d > 0, ∀ i j : Fin 3, i ≠ j → ∀ t ∈ strip, ∀ s ∈ angles, ∀ u ∈ angles,
      d < dist ((H i).curve (t, s)) ((H j).curve (t, u)) := by
  classical
  let P := {p : Fin 3 × Fin 3 // p.1 ≠ p.2}
  let S : Set (ℝ × ℝ × ℝ) := strip ×ˢ (angles ×ˢ angles)
  have hS : IsCompact S := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have h0 : (0 : ℝ) ∈ angles := ⟨le_rfl, period_pos.le⟩
  have hn : S.Nonempty := ⟨(0, 0, 0), ⟨le_rfl, zero_le_one⟩, h0, h0⟩
  have bound (p : P) : ∃ d > 0, ∀ x ∈ S,
      d ≤ dist ((H p.val.1).curve (x.1, x.2.1)) ((H p.val.2).curve (x.1, x.2.2)) := by
    apply compact_positive_lower hS hn
      (((H p.val.1).smooth.continuous.comp (continuous_fst.prodMk continuous_snd.fst)).dist
        ((H p.val.2).smooth.continuous.comp (continuous_fst.prodMk continuous_snd.snd)))
    exact fun x hx => dist_pos.mpr (hd _ _ p.property x.1 hx.1 x.2.1 hx.2.1 x.2.2 hx.2.2)
  choose d hd hle using bound
  obtain ⟨e, he, hl⟩ := Blocking.exists_pos_lt_finite Finset.univ d (fun i _ => hd i)
  exact ⟨e, he, fun i j hij t ht s hs u hu => (hl ⟨(i, j), hij⟩ (Finset.mem_univ _)).trans_le
    (hle ⟨(i, j), hij⟩ (t, s, u) ⟨ht, hs, hu⟩)⟩

/-- The explicit Borromean link cannot be contracted by a link homotopy. -/
theorem model_does_not_contract (c : Fin 3 → Space) :
    ¬ Nonempty (LinkHomotopy model (fun i => ContinuousMap.const Circle (c i))) := by
  rintro ⟨G⟩
  obtain ⟨G', F, hF, he⟩ := G.exists_smooth_relative ellipseMap (fun i _ => c i) ellipseMap_contDiff
    (fun _ => contDiff_const) (fun _ _ => rfl) (fun _ _ => rfl)
  let H (i : Fin 3) := fromSmooth (F i) (hF i)
  have hval (i : Fin 3) (t : unitInterval) (s : ℝ) :
      (H i).curve (t.val, s) = toV (G'.component i (t, Circle.exp s)) := by
    change toV (F i (t.val, angleComplex s)) = _
    rw [show angleComplex s = (Circle.exp s : ℂ) from (exp_eq s).symm, he]
  have hzero (i : Fin 3) (s : ℝ) : (H i).curve (0, s) = ellipse i s := by
    rw [show (H i).curve (0, s) = toV (G'.component i (0, Circle.exp s)) from hval i 0 s, ellipse_eq]
    exact congrArg toV ((G'.component i).map_zero_left _)
  have hone (i : Fin 3) (s : ℝ) : (H i).curve (1, s) = toV (c i) := by
    rw [show (H i).curve (1, s) = toV (G'.component i (1, Circle.exp s)) from hval i 1 s]
    exact congrArg toV ((G'.component i).map_one_left _)
  have hdiff (i : Fin 3) (s : ℝ) : angleD (H i).curve (1, s) = 0 := by
    have h := hasDerivAt_angleD ((H i).smooth.differentiable (by norm_num) (1, s))
    rw [show (fun u => (H i).curve (1, u)) = fun _ => toV (c i) from funext (hone i)] at h
    exact h.unique (hasDerivAt_const s _)
  have hdisj (i j : Fin 3) (hij : i ≠ j) (t : ℝ) (ht : t ∈ strip) (s : ℝ) (_hs : s ∈ angles)
      (u : ℝ) (_hu : u ∈ angles) : (H i).curve (t, s) ≠ (H j).curve (t, u) := by
    let t' : unitInterval := ⟨t, ht⟩
    rw [hval i t' s, hval j t' u]
    intro eq
    exact disjoint_left.mp (G'.disjointAt t' hij) (mem_range_self (Circle.exp s))
      ⟨Circle.exp u, (toV.injective eq).symm⟩
  obtain ⟨d, hd, hgap⟩ := motion_clearance hdisj
  obtain ⟨e, he', hmiss⟩ := disk_clearance
  let ε := min (1 / 4 : ℝ) (min (d / 4) (e / 4))
  have hε : 0 < ε := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hεsmall : ε ≤ 1 / 4 := min_le_left _ _
  have hεd : 2 * ε ≤ d := by
    have h := (min_le_right (1 / 4 : ℝ) (min (d / 4) (e / 4))).trans (min_le_left _ _)
    linarith
  have hεe : 2 * ε ≤ e := by
    have h := (min_le_right (1 / 4 : ℝ) (min (d / 4) (e / 4))).trans (min_le_right _ _)
    linarith
  let K : ContDiffBump (0 : ℝ) := ⟨ε / 2, ε, by positivity, half_lt_self hε⟩
  let g : ℝ → ℝ := K.normed volume
  have hg : ContDiff ℝ 1 g := K.contDiff_normed
  have hm : (∫ u, g u) = 1 := K.integral_normed
  have hz (u : ℝ) (hu : ε < |u|) : g u = 0 := by
    have h : K u = 0 := K.zero_of_le_dist (by simpa only [dist_zero_right, Real.norm_eq_abs] using hu.le)
    simp [g, ContDiffBump.normed_def, h]
  let ρ : V → ℝ := productKernel g
  have hρ : ContDiff ℝ 1 ρ := ((hg.comp (contDiff_apply ℝ (fun _ => ℝ) (0 : Fin 3))).mul
    (hg.comp (contDiff_apply ℝ (fun _ => ℝ) (1 : Fin 3)))).mul (hg.comp (contDiff_apply ℝ (fun _ => ℝ) (2 : Fin 3)))
  have hk (x : V) (hx : ε < ‖x‖) : ρ x = 0 := by
    obtain ⟨i, hi⟩ := exists_large_normal hε.le hx
    change productKernel g x = 0
    rw [productKernel_permute g x i, hz _ hi, zero_mul, zero_mul]
  have hflux (i : Fin 3) (x : V) : curl (fderiv ℝ (diskPotential ρ i) x) = (H i).flux ρ (0, x) := by
    rw [diskPotential_curl ρ hρ]
    apply intervalIntegral.integral_congr
    intro s _
    have hfun : (fun u => (radial i).curve (1, u)) = fun u => (H i).curve (0, u) :=
      funext fun u => (one_smul ℝ (ellipse i u)).trans (hzero i u).symm
    have hd₁ := hasDerivAt_angleD ((radial i).smooth.differentiable (by norm_num) (1, s))
    rw [hfun] at hd₁
    have hder := hd₁.unique (hasDerivAt_angleD ((H i).smooth.differentiable (by norm_num) (0, s)))
    change ρ (x - (radial i).curve (1, s)) • angleD (radial i).curve (1, s) =
      ρ (x - (H i).curve (0, s)) • angleD (H i).curve (0, s)
    rw [congrFun hfun s, hder]
  let A (i : Fin 3) := SweptPotential.ofInitial (H i) ρ hρ (diskPotential ρ i)
    (diskPotential_smooth ρ hρ i) (hflux i)
  have hA0 (i : Fin 3) (x : V) : (A i).field (0, x) = diskPotential ρ i x := (H i).potential_zero ρ _ x
  have hstart (i : Fin 3) (s : ℝ) (hs : s ∈ angles) (z : V) (hz : ‖z‖ ≤ ε) :
      (A (missedDisk i)).field (0, (H i).curve (0, s) + z) = 0 := by
    rw [hA0, hzero]
    apply diskPotential_zero
    intro r hr u hu
    apply hk
    have h := dist_triangle (ellipse i s) (ellipse i s + z) ((radial (missedDisk i)).curve (r, u))
    rw [dist_comm (ellipse i s) (ellipse i s + z), dist_eq_norm (ellipse i s + z) (ellipse i s),
      add_sub_cancel_left, dist_eq_norm (ellipse i s + z)] at h
    linarith only [h, hmiss i s hs r hr u hu, hz, hεe]
  let D := ⋃ i : Fin 3, (H i).curve '' (strip ×ˢ angles)
  have hD : IsCompact D := isCompact_iUnion fun i =>
    (isCompact_Icc.prod isCompact_Icc).image (H i).smooth.continuous
  obtain ⟨M, hM⟩ := hD.isBounded.exists_norm_le
  let R := max 2 M + ε
  have hR : 0 ≤ R := by linarith [le_max_left 2 M]
  have hbound (i : Fin 3) (t : ℝ) (ht : t ∈ strip) (x : V) (hx : R < ‖x‖) : (A i).field (t, x) = 0 := by
    have hnorm (y : V) (hy : ‖y‖ ≤ max 2 M) : ρ (x - y) = 0 := by
      apply hk
      have h := norm_add_le (x - y) y
      rw [sub_add_cancel] at h
      linarith only [hx, h, hy]
    have h0 : diskPotential ρ i x = 0 := diskPotential_zero ρ i x fun r hr s _ =>
      hnorm _ ((radial_bound i r hr s).trans (le_max_left _ _))
    change diskPotential ρ i x + (∫ u in (0 : ℝ)..t, (H i).sweep ρ (u, x)) = 0
    rw [h0, zero_add]
    calc
      _ = ∫ _u in (0 : ℝ)..t, (0 : V) := by
        apply intervalIntegral.integral_congr
        intro u hu
        rw [uIcc_of_le ht.1] at hu
        apply (H i).sweep_zero
        intro s hs
        exact hnorm _ ((hM _ (mem_iUnion.mpr ⟨i, (u, s), ⟨⟨hu.1, hu.2.trans ht.2⟩, hs⟩, rfl⟩)).trans
          (le_max_right _ _))
      _ = 0 := by simp
  have hEnd : (∫ x, signedTriple (fun i => (A i).field (1, x))) = 0 := by
    refine signedTriple_integral_zero_of_curlFree (fun i x => (A i).field (1, x))
      (fun i => (A i).smooth.comp (contDiff_const.prodMk contDiff_id)) ?_ hR ?_
    · intro i x
      rw [(hasFDerivAt_spaceD ((A i).smooth.differentiable (by norm_num) (1, x))).fderiv, (A i).curl_eq 1 x zero_le_one]
      unfold LoopMotion.flux
      calc
        _ = ∫ _s in (0 : ℝ)..period, (0 : V) := intervalIntegral.integral_congr fun s _ => by
          simp only [LoopMotion.fluxIntegrand, hdiff, smul_zero]
        _ = 0 := by simp
    · exact fun i x => hbound i 1 ⟨zero_le_one, le_rfl⟩ x
  have hEq := signedTriple_integral_eq H ρ A hρ hk hbound
    (fun i j hij t ht s hs u hu => hεd.trans_lt (hgap i j hij t ht s hs u hu)) hstart
    (fun i s _ => hdiff i s)
  simp only [hEnd, hA0] at hEq
  have hInitial := model_integral_eq_neg_one g hg.continuous hm hε.le hεsmall hz
  change 0 = ∫ x, signedTriple (fun i => diskPotential (productKernel g) i x) at hEq
  rw [hInitial] at hEq
  norm_num at hEq

theorem model_not_linkHomotopicToUnlink : ¬ LinkHomotopicToUnlink model := by
  rintro ⟨U, hU, ⟨H⟩⟩
  obtain ⟨c, _, ⟨G⟩⟩ := splitRoundUnlink_contracts hU
  exact model_does_not_contract c ⟨H.trans G⟩

/-- Cook's rigid-motion counterexample for three congruent copies, including
reflected realizations of the Borromean model. -/
theorem rigid_counterexample :
    ∃ K : EmbeddedCircle, IsTame K ∧ IsUnknot K ∧ 0 < volume K.carrier ∧
      ∀ g : Fin 3 → RigidMotion, PairwiseDisjointComponents (rigidPlacement K g) →
        ¬ IsModelPlacement (rigidPlacement K g) := by
  obtain ⟨K, ht, hu, hvol, hK⟩ := theorem1Geometric
  refine ⟨K, ht, hu, hvol, fun g hD hm => ?_⟩
  obtain ⟨c, _, h⟩ := model_contracts_of_placement_unlinks hD hm (hK 3 g hD)
  exact model_does_not_contract c h

end
end CookBorromean.Borromean
