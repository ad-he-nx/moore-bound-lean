module

public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.ResolventTransform
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

set_option backward.privateInPublic true


open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace FifoFeedback

private noncomputable def moment (μ : Measure ℝ) (n : ℕ) : ℝ :=
  ∫ t, t ^ n ∂μ

private noncomputable def momentSeries (d : ℕ → ℝ) (w : ℂ) : ℂ :=
  FormalMultilinearSeries.ofScalarsSum (fun n => (d n : ℂ)) w

private theorem analyticAt_momentSeries {d : ℕ → ℝ} {r C : ℝ}
    (hb : ∀ n, |d n| ≤ C * r ^ n)
    {w : ℂ} (hr : 0 < r) (hw : ‖w‖ < r⁻¹) :
    AnalyticAt ℂ (momentSeries d) w := by
  let p := FormalMultilinearSeries.ofScalars ℂ (fun n => (d n : ℂ))
  obtain ⟨s, hws, hsr⟩ := exists_between hw
  have hs : 0 ≤ s := (norm_nonneg w).trans hws.le
  let R : ℝ≥0 := ⟨s, hs⟩
  have hR : (R : ℝ≥0∞) ≤ p.radius := by
    apply p.le_radius_of_summable_norm
    have hrs : r * s < 1 := by
      rw [← mul_inv_cancel₀ hr.ne']
      exact mul_lt_mul_of_pos_left hsr hr
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (norm_nonneg _) (pow_nonneg hs _)) ?_
      ((summable_geometric_of_lt_one (mul_nonneg hr.le hs) hrs).mul_left C)
    intro n
    change ‖p n‖ * s ^ n ≤ C * (r * s) ^ n
    rw [mul_pow, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hs _)
    simpa [p, FormalMultilinearSeries.ofScalars_norm, Complex.norm_real, Real.norm_eq_abs] using hb n
  exact (p.hasFPowerSeriesOnBall (by
    exact lt_of_lt_of_le (by exact_mod_cast (norm_nonneg w).trans_lt hws) hR)).analyticAt_of_mem
      (by rw [mem_eball, edist_zero_right]; exact lt_of_lt_of_le (by exact_mod_cast hws) hR)

private theorem momentSeries_real (d : ℕ → ℝ) (w : ℝ) :
    (momentSeries d (w : ℂ)).im = 0 := by
  rw [momentSeries, FormalMultilinearSeries.ofScalars_sum_eq]
  have hterm (n : ℕ) : (d n : ℂ) • (w : ℂ) ^ n = ((d n * w ^ n : ℝ) : ℂ) := by
    push_cast
    rfl
  simp_rw [hterm]
  rw [← Complex.ofReal_tsum]
  simp

private theorem inv_im_neg {z : ℂ} (hz : 0 < z.im) : z⁻¹.im < 0 := by
  have hne : z ≠ 0 := by
    intro h
    simp [h] at hz
  rw [Complex.inv_im]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos hz) (Complex.normSq_pos.mpr hne)

private theorem inv_im_pos {z : ℂ} (hz : z.im < 0) : 0 < z⁻¹.im := by
  have hne : z ≠ 0 := by
    intro h
    simp [h] at hz
  rw [Complex.inv_im]
  exact div_pos (neg_pos.mpr hz) (Complex.normSq_pos.mpr hne)

private theorem momentSeries_resolvent {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : ∀ᵐ t ∂μ, t ∈ Icc (0 : ℝ) 1)
    {w : ℂ} (hw : ‖w‖ < 1) (hwn : w ≠ 0) :
    resolventTransform μ w⁻¹ = -w * momentSeries (moment μ) w := by
  have hdom : ∀ n, ∀ᵐ t : ℝ ∂μ, ‖((t : ℂ) * w) ^ n‖ ≤ ‖w‖ ^ n := by
    intro n
    filter_upwards [hμ] with t ht
    rw [norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact pow_le_pow_left₀ (mul_nonneg ht.1 (norm_nonneg _))
      (mul_le_of_le_one_left (norm_nonneg w) ht.2) _
  have hsum := summable_geometric_of_lt_one (norm_nonneg w) hw
  have hswap := hasSum_integral_of_dominated_convergence
    (μ := μ) (F := fun n (t : ℝ) => ((t : ℂ) * w) ^ n)
    (f := fun t : ℝ => (1 - (t : ℂ) * w)⁻¹)
    (fun n _ => ‖w‖ ^ n)
    (fun _ => by fun_prop) hdom
    (Eventually.of_forall fun _ => hsum) (integrable_const _)
    (by
      filter_upwards [hμ] with t ht
      apply hasSum_geometric_of_norm_lt_one
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg w) ht.2).trans_lt hw)
  have hterm (n : ℕ) : (∫ t : ℝ, ((t : ℂ) * w) ^ n ∂μ) = (moment μ n : ℂ) * w ^ n := by
    simp_rw [mul_pow]
    rw [integral_mul_const]
    congr 1
    simp [moment, ← Complex.ofReal_pow, integral_complex_ofReal]
  rw [resolventTransform_apply, momentSeries, FormalMultilinearSeries.ofScalars_sum_eq]
  simp_rw [smul_eq_mul]
  simp_rw [hterm] at hswap
  rw [hswap.tsum_eq, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hμ] with t ht
  rw [resolvent, Ring.inverse_eq_inv]
  change ((t : ℂ) - w⁻¹)⁻¹ = -w * (1 - (t : ℂ) * w)⁻¹
  have heq : (t : ℂ) - w⁻¹ = -(1 - (t : ℂ) * w) * w⁻¹ := by
    field_simp
    ring
  rw [heq, mul_inv, inv_neg, inv_inv]
  ring

private theorem resolvent_analyticAt_offReal {μ : Measure ℝ} [IsFiniteMeasure μ]
    {z : ℂ} (hz : z.im ≠ 0) : AnalyticAt ℂ (resolventTransform μ) z := by
  have hop : IsOpen ((algebraMap ℝ ℂ '' μ.support)ᶜ) :=
    (Complex.isometry_ofReal.isClosedEmbedding.isClosedMap _ Measure.isClosed_support).isOpen_compl
  refine (hop.analyticOn_iff_analyticOnNhd.mp analyticOn_resolventTransform) z ?_
  intro hm
  obtain ⟨t, _, rfl⟩ := hm
  exact hz (by simp)

private theorem momentSeries_sub
    {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ᵐ t ∂μ, t ∈ Icc (0 : ℝ) 1) (hν : ∀ᵐ t ∂ν, t ∈ Icc (0 : ℝ) 1)
    {w : ℂ} (hw : ‖w‖ < 1) :
    momentSeries (fun n => moment μ n - moment ν n) w =
      momentSeries (moment μ) w - momentSeries (moment ν) w := by
  have hconverges (ξ : Measure ℝ) [IsFiniteMeasure ξ]
      (hξ : ∀ᵐ t ∂ξ, t ∈ Icc (0 : ℝ) 1) :
      Summable (fun n => (moment ξ n : ℂ) * w ^ n) := by
    have hbound (n : ℕ) : |moment ξ n| ≤ (ξ univ).toReal := by
      rw [← one_mul (ξ univ).toReal, ← Real.norm_eq_abs]
      apply norm_integral_le_of_norm_le_const (C := 1)
      filter_upwards [hξ] with t ht
      simpa [Real.norm_eq_abs, abs_of_nonneg ht.1] using pow_le_one₀ ht.1 ht.2 (n := n)
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (norm_nonneg w) hw).mul_left (ξ univ).toReal) ?_
    intro n
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hbound n) (pow_nonneg (norm_nonneg _) _)
  simp only [momentSeries, FormalMultilinearSeries.ofScalars_sum_eq, smul_eq_mul,
    Complex.ofReal_sub, sub_mul]
  exact (hconverges μ hμ).tsum_sub (hconverges ν hν)

/-- An exponentially small moment difference extends the resolvent difference of
two finite measures across the real interval to the right of the decay radius. -/
private theorem resolvent_sub_eq_momentSeries
    {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ᵐ t ∂μ, t ∈ Icc (0 : ℝ) 1) (hν : ∀ᵐ t ∂ν, t ∈ Icc (0 : ℝ) 1)
    {r C : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hb : ∀ n, |moment μ n - moment ν n| ≤ C * r ^ n)
    {z : ℂ} (hz : 0 < z.im) (hrz : r < ‖z‖) :
    resolventTransform μ z - resolventTransform ν z =
      -z⁻¹ * momentSeries (fun n => moment μ n - moment ν n) z⁻¹ := by
  let domain := ball (0 : ℂ) r⁻¹ ∩ {w : ℂ | w.im < 0}
  let left := fun w : ℂ => resolventTransform μ w⁻¹ - resolventTransform ν w⁻¹
  let right := fun w : ℂ => -w * momentSeries (fun n => moment μ n - moment ν n) w
  have hLeft : AnalyticOnNhd ℂ left domain := by
    intro w hw
    have hwi : w.im < 0 := hw.2
    have hwi' := inv_im_pos hwi
    have hwn : w ≠ 0 := by
      intro h
      simp [h] at hwi
    have hInv : AnalyticAt ℂ (fun w : ℂ => w⁻¹) w := analyticAt_id.inv hwn
    exact ((resolvent_analyticAt_offReal (μ := μ) hwi'.ne').comp hInv).sub
      ((resolvent_analyticAt_offReal (μ := ν) hwi'.ne').comp hInv)
  have hRight : AnalyticOnNhd ℂ right domain := by
    intro w hw
    have hwr : ‖w‖ < r⁻¹ := by simpa [dist_zero_right] using hw.1
    exact analyticAt_id.neg.mul (analyticAt_momentSeries hb hr hwr)
  have hconn : IsPreconnected domain :=
    ((convex_ball (0 : ℂ) _).inter (convex_halfSpace_im_lt 0)).isPreconnected
  have hrinv : 1 < r⁻¹ := by simpa using (inv_lt_inv₀ (show (0 : ℝ) < 1 by norm_num) hr).2 hr1
  let w₀ : ℂ := -(1 / 2 : ℂ) * Complex.I
  have hw₀ : ‖w₀‖ < 1 := by norm_num [w₀, norm_mul, norm_div]
  have hw₀im : w₀.im < 0 := by norm_num [w₀, Complex.mul_im, Complex.div_re, Complex.div_im]
  have hs₀ : w₀ ∈ domain := ⟨by simpa using hw₀.trans hrinv, hw₀im⟩
  have heq : left =ᶠ[𝓝 w₀] right := by
    have ha := continuous_norm.continuousAt (x := w₀) |>.eventually (gt_mem_nhds hw₀)
    have hi := Complex.continuous_im.continuousAt (x := w₀) |>.eventually (gt_mem_nhds hw₀im)
    filter_upwards [ha, hi] with w hw hwi
    have hwn : w ≠ 0 := by
      intro h
      simp [h] at hwi
    dsimp [left, right]
    rw [momentSeries_resolvent hμ hw hwn, momentSeries_resolvent hν hw hwn,
      momentSeries_sub hμ hν hw]
    ring
  have hwz : z⁻¹ ∈ domain := by
    refine ⟨?_, inv_im_neg hz⟩
    rw [mem_ball, dist_zero_right, norm_inv]
    exact inv_lt_inv₀ (hr.trans hrz) hr |>.2 hrz
  simpa [left, right] using hLeft.eqOn_of_preconnected_of_eventuallyEq hRight hconn hs₀ heq hwz

private def aboveReal (x ε : ℝ) : ℂ := ⟨x, ε⟩

private noncomputable def poissonKernel (ε x t : ℝ) : ℝ :=
  ε / ((x - t) ^ 2 + ε ^ 2)

private theorem kernel_nonneg {ε : ℝ} (hε : 0 < ε) (x t : ℝ) :
    0 ≤ poissonKernel ε x t := by
  unfold poissonKernel
  positivity

private theorem kernel_le_inv {ε : ℝ} (hε : 0 < ε) (x t : ℝ) :
    poissonKernel ε x t ≤ ε⁻¹ := by
  rw [poissonKernel, ← one_div ε]
  have hden : 0 < (x - t) ^ 2 + ε ^ 2 := by positivity
  apply (div_le_div_iff₀ hden hε).mpr
  nlinarith [sq_nonneg (x - t)]

private theorem resolvent_im_eq_kernel {μ : Measure ℝ} [IsFiniteMeasure μ]
    (x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (resolventTransform μ (aboveReal x ε)).im = ∫ t, poissonKernel ε x t ∂μ := by
  have hnot : aboveReal x ε ∉ algebraMap ℝ ℂ '' μ.support := by
    rintro ⟨t, -, ht⟩
    have he := congrArg Complex.im ht
    change (t : ℂ).im = ε at he
    simp at he
    linarith
  rw [resolventTransform_apply]
  have him := integral_im (integrable_resolvent (μ := μ) hnot)
  change (∫ t, (resolvent (aboveReal x ε) t).im ∂μ) =
    (∫ t, resolvent (aboveReal x ε) t ∂μ).im at him
  rw [← him]
  apply integral_congr_ae
  filter_upwards with t
  rw [resolvent, Ring.inverse_eq_inv]
  change (((t : ℂ) - aboveReal x ε)⁻¹).im = _
  simp only [Complex.inv_im, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, aboveReal, zero_sub, neg_neg, poissonKernel]
  ring_nf

private noncomputable def intervalKernel (a b ε t : ℝ) : ℝ :=
  Real.arctan ((b - t) / ε) - Real.arctan ((a - t) / ε)

private theorem integral_poissonKernel {a b ε : ℝ} (hab : a ≤ b) (hε : 0 < ε) (t : ℝ) :
    (∫ x in Ioc a b, poissonKernel ε x t) = intervalKernel a b ε t := by
  rw [← intervalIntegral.integral_of_le hab]
  have hderiv (x : ℝ) : HasDerivAt (fun x => Real.arctan ((x - t) / ε))
      (poissonKernel ε x t) x := by
    have h := (Real.hasDerivAt_arctan' ((x - t) / ε)).comp x
      (((hasDerivAt_id x).sub_const t).div_const ε)
    have heq : poissonKernel ε x t =
        (1 + ((x - t) / ε) ^ 2)⁻¹ * (1 / ε) := by
      unfold poissonKernel
      field_simp [hε.ne', show 0 < ε ^ 2 + (x - t) ^ 2 by positivity]
      ring
    rw [heq]
    exact h
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x)
  exact (show Continuous (fun x => poissonKernel ε x t) by
    unfold poissonKernel
    exact continuous_const.div (by fun_prop) (fun _ => by positivity)).intervalIntegrable _ _

private theorem integral_resolvent_im_eq {μ : Measure ℝ} [IsFiniteMeasure μ]
    {a b ε : ℝ} (hab : a ≤ b) (hε : 0 < ε) :
    (∫ x in Ioc a b, (resolventTransform μ (aboveReal x ε)).im) =
      ∫ t, intervalKernel a b ε t ∂μ := by
  have hkernel : Integrable (Function.uncurry (poissonKernel ε))
      ((volume.restrict (Ioc a b)).prod μ) := by
    apply Integrable.of_bound (C := ε⁻¹)
    · unfold Function.uncurry poissonKernel
      apply AEMeasurable.aestronglyMeasurable
      fun_prop
    · filter_upwards with x
      rw [Function.uncurry, Real.norm_eq_abs, abs_of_nonneg (kernel_nonneg hε _ _)]
      exact kernel_le_inv hε _ _
  simp_rw [resolvent_im_eq_kernel _ hε]
  rw [integral_integral_swap hkernel]
  simp_rw [integral_poissonKernel hab hε]

private theorem arctan_div_tendsto {c : ℝ} (hc : c ≠ 0) :
    Tendsto (fun ε : ℝ => Real.arctan (c / ε)) (𝓝[>] 0)
      (𝓝 (if 0 < c then Real.pi / 2 else -(Real.pi / 2))) := by
  by_cases h : 0 < c
  · rw [if_pos h]
    have htop : Tendsto (fun ε : ℝ => c * ε⁻¹) (𝓝[>] 0) atTop :=
      (tendsto_const_mul_atTop_of_pos h).2 tendsto_inv_nhdsGT_zero
    simpa only [Function.comp_def, div_eq_mul_inv] using
      ((tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp htop)
  · rw [if_neg h]
    have hneg : c < 0 := lt_of_le_of_ne (le_of_not_gt h) hc
    have hbot : Tendsto (fun ε : ℝ => c * ε⁻¹) (𝓝[>] 0) atBot :=
      (tendsto_const_mul_atBot_of_neg hneg).2 tendsto_inv_nhdsGT_zero
    simpa only [Function.comp_def, div_eq_mul_inv] using
      ((tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atBot).comp hbot)

private theorem integral_intervalKernel_tendsto {μ : Measure ℝ} [IsFiniteMeasure μ]
    {a b : ℝ} (hab : a < b) (ha : μ {a} = 0) (hb : μ {b} = 0) :
    Tendsto (fun ε : ℝ => ∫ t, intervalKernel a b ε t ∂μ) (𝓝[>] 0)
      (𝓝 (Real.pi * (μ (Ioo a b)).toReal)) := by
  have hμa : ∀ᵐ t ∂μ, t ≠ a := by simpa [ae_iff] using ha
  have hμb : ∀ᵐ t ∂μ, t ≠ b := by simpa [ae_iff] using hb
  have h := tendsto_integral_filter_of_norm_le_const
    (μ := μ) (F := fun ε t => intervalKernel a b ε t)
    (l := 𝓝[>] (0 : ℝ)) (f := (Ioo a b).indicator (fun _ => Real.pi))
    (Eventually.of_forall fun ε => by unfold intervalKernel; fun_prop)
    ⟨Real.pi, Eventually.of_forall fun ε => ae_of_all _ fun t => by
      rw [Real.norm_eq_abs, abs_le]
      unfold intervalKernel
      constructor <;> linarith [Real.neg_pi_div_two_lt_arctan ((b - t) / ε),
        Real.arctan_lt_pi_div_two ((b - t) / ε), Real.neg_pi_div_two_lt_arctan ((a - t) / ε),
        Real.arctan_lt_pi_div_two ((a - t) / ε)]⟩
    (by
      filter_upwards [hμa, hμb] with t hta htb
      have h := (arctan_div_tendsto (sub_ne_zero.mpr htb.symm)).sub
        (arctan_div_tendsto (sub_ne_zero.mpr hta.symm))
      have he : (if 0 < b - t then Real.pi / 2 else -(Real.pi / 2)) -
          (if 0 < a - t then Real.pi / 2 else -(Real.pi / 2)) =
            (Ioo a b).indicator (fun _ => Real.pi) t := by
        simp only [sub_pos]
        by_cases h₁ : a < t
        · by_cases h₂ : t < b
          · rw [if_pos h₂, if_neg (not_lt.mpr h₁.le), indicator_of_mem (show t ∈ Ioo a b from ⟨h₁, h₂⟩)]
            ring
          · rw [if_neg h₂, if_neg (not_lt.mpr h₁.le),
              indicator_of_notMem (show t ∉ Ioo a b from fun hx => h₂ hx.2), sub_self]
        · have h₂ : t < b := (le_of_not_gt h₁).trans_lt hab
          have h₃ : t < a := lt_of_le_of_ne (le_of_not_gt h₁) hta
          rw [if_pos h₂, if_pos h₃, indicator_of_notMem (show t ∉ Ioo a b from fun hx => h₁ hx.1), sub_self]
      rw [← he]
      exact h)
  simpa [integral_indicator measurableSet_Ioo, measureReal_def, mul_comm] using h

private theorem resolvent_diff_is_real_at_boundary
    {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ᵐ t ∂μ, t ∈ Icc (0 : ℝ) 1) (hν : ∀ᵐ t ∂ν, t ∈ Icc (0 : ℝ) 1)
    {r C : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hb : ∀ n, |moment μ n - moment ν n| ≤ C * r ^ n)
    {a b : ℝ} (ha : r < a) :
    Tendsto (fun ε : ℝ => ∫ x in Ioc a b,
      (resolventTransform μ (aboveReal x ε)).im - (resolventTransform ν (aboveReal x ε)).im)
      (𝓝[>] 0) (𝓝 0) := by
  let G := fun z : ℂ => (-z⁻¹ * momentSeries (fun n => moment μ n - moment ν n) z⁻¹).im
  have hG (z : ℂ) (hz : r < ‖z‖) : ContinuousAt G z := by
    have hne : z ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt (hr.trans hz))
    have hInv : ContinuousAt (fun w : ℂ => w⁻¹) z := continuousAt_inv₀ hne
    have hn : ‖z⁻¹‖ < r⁻¹ := by
      rw [norm_inv]
      exact (inv_lt_inv₀ (hr.trans hz) hr).mpr hz
    exact Complex.continuous_im.continuousAt.comp
      (hInv.neg.mul ((analyticAt_momentSeries hb hr hn).continuousAt.comp hInv))
  have hnorm (x ε : ℝ) (hx : r < x) : r < ‖aboveReal x ε‖ :=
    hx.trans_le (Complex.re_le_norm (aboveReal x ε))
  have hvanish (x : ℝ) : G (aboveReal x 0) = 0 := by
    change (-((x : ℂ)⁻¹) *
      momentSeries (fun n => moment μ n - moment ν n) ((x : ℂ)⁻¹)).im = 0
    rw [← Complex.ofReal_inv, Complex.mul_im, Complex.neg_im, Complex.ofReal_im,
      momentSeries_real]
    ring
  have ht := tendsto_integral_filter_of_norm_le_const
    (μ := volume.restrict (Ioc a b)) (F := fun ε x => G (aboveReal x ε))
    (l := 𝓝[>] (0 : ℝ)) (f := fun _ => (0 : ℝ))
  have hcompact : IsCompact ((fun x : ℝ × ℝ => aboveReal x.1 x.2) '' (Icc a b ×ˢ Icc 0 1)) :=
    (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous
  have hcont : ContinuousOn (fun z => ‖G z‖)
      ((fun x : ℝ × ℝ => aboveReal x.1 x.2) '' (Icc a b ×ˢ Icc 0 1)) := by
    rintro _ ⟨⟨x, ε⟩, hx, rfl⟩
    exact (hG _ (hnorm x ε (ha.trans_le hx.1.1))).norm.continuousWithinAt
  obtain ⟨C', hC'⟩ := hcompact.bddAbove_image hcont
  have hε : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioc 0 1 := by
    filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0),
      eventually_nhdsWithin_of_eventually_nhds
        (show ∀ᶠ ε : ℝ in 𝓝 0, ε < 1 from Iio_mem_nhds (by norm_num))]
      with ε hlo hhi
    exact ⟨hlo, hhi.le⟩
  have hfmeas : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      AEStronglyMeasurable (fun x => G (aboveReal x ε)) (volume.restrict (Ioc a b)) := by
    apply Eventually.of_forall
    intro ε
    apply ContinuousOn.aestronglyMeasurable (s := Ioc a b) _ measurableSet_Ioc
    intro x hx
    have hcv : ContinuousAt (fun x : ℝ => aboveReal x ε) x :=
      (Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk continuous_const)).continuousAt
    have hh : ContinuousAt (fun x => G (aboveReal x ε)) x :=
      (hG _ (hnorm x ε (ha.trans hx.1))).comp
        (f := fun x : ℝ => aboveReal x ε) (x := x) hcv
    exact hh.continuousWithinAt
  have hBound : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ᵐ x ∂(volume.restrict (Ioc a b)), ‖G (aboveReal x ε)‖ ≤ C' := by
    filter_upwards [hε] with ε hε'
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact hC' ⟨_, ⟨(x, ε), ⟨⟨hx.1.le, hx.2⟩, ⟨hε'.1.le, hε'.2⟩⟩, rfl⟩, rfl⟩
  have hT : ∀ᵐ x ∂(volume.restrict (Ioc a b)),
      Tendsto (fun ε => G (aboveReal x ε)) (𝓝[>] 0) (𝓝 (0 : ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hcv : ContinuousAt (aboveReal x) 0 :=
      (Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_id)).continuousAt
    have hh : ContinuousAt (fun ε => G (aboveReal x ε)) 0 :=
      (hG _ (hnorm x 0 (ha.trans hx.1))).comp hcv
    have ht := hh.tendsto.mono_left
      (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi 0))
    simpa only [hvanish x] using ht
  have h := ht hfmeas ⟨C', hBound⟩ hT
  rw [integral_zero] at h
  apply h.congr'
  filter_upwards [hε] with ε hε'
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  have heq := resolvent_sub_eq_momentSeries hμ hν hr hr1 hb (z := aboveReal x ε)
    hε'.1 (hnorm x ε (ha.trans hx.1))
  exact (congrArg Complex.im heq).symm

/-- If the differences of the moments decay geometrically, the two measures
agree on intervals strictly beyond that decay radius with null endpoints. -/
private theorem measure_Ioo_eq_of_moment_bound_null_endpoints
    {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ᵐ t ∂μ, t ∈ Icc (0 : ℝ) 1) (hν : ∀ᵐ t ∂ν, t ∈ Icc (0 : ℝ) 1)
    {r C : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hmom : ∀ n, |moment μ n - moment ν n| ≤ C * r ^ n)
    {a b : ℝ} (ha : r < a) (hab : a < b)
    (haμ : μ {a} = 0) (hbμ : μ {b} = 0) (haν : ν {a} = 0) (hbν : ν {b} = 0) :
    μ (Ioo a b) = ν (Ioo a b) := by
  have hzero := resolvent_diff_is_real_at_boundary hμ hν hr hr1 hmom (b := b) ha
  have hmass := (integral_intervalKernel_tendsto hab haμ hbμ).sub
    (integral_intervalKernel_tendsto hab haν hbν)
  have he : (fun ε : ℝ => (∫ t, intervalKernel a b ε t ∂μ) - ∫ t, intervalKernel a b ε t ∂ν) =ᶠ[𝓝[>] 0]
      (fun ε : ℝ => ∫ x in Ioc a b,
        (resolventTransform μ (aboveReal x ε)).im - (resolventTransform ν (aboveReal x ε)).im) := by
    filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with ε hε
    have hInt (ξ : Measure ℝ) [IsFiniteMeasure ξ] : Integrable
        (fun x => (resolventTransform ξ (aboveReal x ε)).im) (volume.restrict (Ioc a b)) := by
      simp_rw [resolvent_im_eq_kernel _ hε]
      have hkernel : Integrable (Function.uncurry (poissonKernel ε))
          ((volume.restrict (Ioc a b)).prod ξ) := by
        apply Integrable.of_bound (C := ε⁻¹)
        · unfold Function.uncurry poissonKernel
          apply AEMeasurable.aestronglyMeasurable
          fun_prop
        · filter_upwards with x
          rw [Function.uncurry, Real.norm_eq_abs, abs_of_nonneg (kernel_nonneg hε _ _)]
          exact kernel_le_inv hε _ _
      exact hkernel.integral_prod_left
    rw [integral_sub (hInt μ) (hInt ν), integral_resolvent_im_eq hab.le hε,
      integral_resolvent_im_eq hab.le hε]
  have hh := tendsto_nhds_unique (hmass.congr' he) hzero
  have hreal : (μ (Ioo a b)).toReal = (ν (Ioo a b)).toReal := by nlinarith [Real.pi_pos]
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hreal

private theorem exists_null_endpoints {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {a b : ℝ} (hab : a < b) : ∃ x ∈ Ioo a b, μ {x} = 0 ∧ ν {x} = 0 := by
  have hcount (ξ : Measure ℝ) [IsFiniteMeasure ξ] : {x : ℝ | 0 < ξ {x}}.Countable :=
    Measure.countable_meas_pos_of_disjoint_iUnion (fun _ => measurableSet_singleton _)
      (fun _ _ h => disjoint_singleton.mpr h)
  let S := {x : ℝ | 0 < μ {x}} ∪ {x : ℝ | 0 < ν {x}}
  have hs : S.Countable := (hcount μ).union (hcount ν)
  have hvol : volume (Ioo a b) ≠ 0 := by rw [Real.volume_Ioo]; positivity
  by_contra! h
  apply hvol
  refine measure_mono_null (t := S) ?_ (hs.measure_zero _)
  intro x hx
  have hx' := h x hx
  simp only [S, mem_union, mem_ofPred_eq, pos_iff_ne_zero]
  tauto

/-- A geometric decay bound on the difference of the real moments identifies
the restrictions of two finite measures to the part beyond the decay radius. -/
theorem restrict_Ioi_eq_of_moment_bound
    {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : ∀ᵐ t ∂μ, t ∈ Icc (0 : ℝ) 1) (hν : ∀ᵐ t ∂ν, t ∈ Icc (0 : ℝ) 1)
    {r C : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hmom : ∀ n : ℕ, |(∫ t, t ^ n ∂μ) - (∫ t, t ^ n ∂ν)| ≤ C * r ^ n) :
    μ.restrict (Ioi r) = ν.restrict (Ioi r) := by
  have hupper (ξ : Measure ℝ) (hξ : ∀ᵐ t ∂ξ, t ∈ Icc (0 : ℝ) 1)
      {a b : ℝ} (hb : 1 < b) : ξ (Ioi a) = ξ (Ioo a b) := by
    apply measure_congr
    filter_upwards [hξ] with t ht
    apply propext
    exact ⟨fun h => ⟨h, ht.2.trans_lt hb⟩, fun h => h.1⟩
  have hpoint (ξ : Measure ℝ) (hξ : ∀ᵐ t ∂ξ, t ∈ Icc (0 : ℝ) 1)
      {b : ℝ} (hb : 1 < b) : ξ {b} = 0 := by
    have h : ∀ᵐ t ∂ξ, t ≠ b := hξ.mono fun t ht => (ht.2.trans_lt hb).ne
    simpa [ae_iff] using h
  have hray (x : ℝ) (hx : r ≤ x) : μ (Ioi x) = ν (Ioi x) := by
    let d (n : ℕ) := 1 / ((n : ℝ) + 1)
    have hd (n : ℕ) : 0 < d n := by dsimp [d]; positivity
    have hT : Tendsto d atTop (𝓝 0) := by
      have h := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 1)
      simpa [d, Function.comp_def] using h
    choose c hc hμc hνc using fun n => exists_null_endpoints (μ := μ) (ν := ν)
      (lt_add_of_pos_right x (hd n))
    have hceq (n : ℕ) : μ (Ioi (c n)) = ν (Ioi (c n)) := by
      let b := max 2 (c n + 1)
      have hb : 1 < b := (by norm_num : (1 : ℝ) < 2).trans_le (le_max_left _ _)
      have hcb : c n < b := (lt_add_of_pos_right _ zero_lt_one).trans_le (le_max_right _ _)
      rw [hupper μ hμ hb, hupper ν hν hb]
      exact measure_Ioo_eq_of_moment_bound_null_endpoints hμ hν hr hr1 hmom
        (hx.trans_lt (hc n).1) hcb (hμc n) (hpoint μ hμ hb) (hνc n) (hpoint ν hν hb)
    have hUnion : (⋃ n, Ioi (c n)) = Ioi x := by
      ext y
      constructor
      · intro hy
        obtain ⟨n, hn⟩ := mem_iUnion.mp hy
        exact (hc n).1.trans hn
      · intro hy
        have hxy : 0 < y - x := sub_pos.mpr hy
        obtain ⟨n, hn⟩ := (hT.eventually_lt_const hxy).exists
        exact mem_iUnion.mpr ⟨n, (hc n).2.trans (by linarith)⟩
    have hdirected : Directed (· ⊆ ·) (fun n => Ioi (c n)) := by
      intro i j
      rcases le_total (c i) (c j) with h | h
      · exact ⟨i, Subset.rfl, Ioi_subset_Ioi h⟩
      · exact ⟨j, Ioi_subset_Ioi h, Subset.rfl⟩
    rw [← hUnion, hdirected.measure_iUnion, hdirected.measure_iUnion]
    simp_rw [hceq]
  let μ' := μ.restrict (Ioi r)
  let ν' := ν.restrict (Ioi r)
  have hall (a : ℝ) : μ' (Ioi a) = ν' (Ioi a) := by
    simp only [μ', ν', Measure.restrict_apply measurableSet_Ioi, Ioi_inter_Ioi]
    exact hray _ (le_max_right _ _)
  apply Measure.ext_of_Ioc
  intro a b hab
  rw [← Ioi_sdiff_Ioi,
    measure_sdiff (Ioi_subset_Ioi hab.le) measurableSet_Ioi.nullMeasurableSet (measure_ne_top _ _),
    measure_sdiff (Ioi_subset_Ioi hab.le) measurableSet_Ioi.nullMeasurableSet (measure_ne_top _ _),
    hall a, hall b]

end FifoFeedback
