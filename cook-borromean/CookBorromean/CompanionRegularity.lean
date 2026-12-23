module

public import CookBorromean.BlockingCoordinates
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Topology.EMetricSpace.BoundedVariation

@[expose] public section

set_option backward.privateInPublic true
set_option backward.isDefEq.respectTransparency false


/-! Hausdorff measure and length estimates for carriers meeting a radius band. -/

open Set Filter MeasureTheory
open scoped MeasureTheory ENNReal Topology

namespace CookBorromean.CompanionRegularity

noncomputable section

private def planar (x : Space) : ℂ := ⟨x 0, x 1⟩

private theorem planar_continuous : Continuous planar := by
  have he : planar = fun x => (x 0 : ℂ) + (x 1 : ℂ) * Complex.I := by
    funext x
    apply Complex.ext <;> simp [planar]
  rw [he]
  exact (Complex.continuous_ofReal.comp (continuous_coordinate 0)).add
    ((Complex.continuous_ofReal.comp (continuous_coordinate 1)).mul continuous_const)

private def cylindrical : Space ≃ₜ (ℂ × ℝ) where
  toFun x := (planar x, x 2)
  invFun p := point p.1.re p.1.im p.2
  left_inv _ := point_ext rfl rfl rfl
  right_inv _ := Prod.ext (Complex.ext rfl rfl) rfl
  continuous_toFun := planar_continuous.prodMk (continuous_coordinate 2)
  continuous_invFun := continuous_point (Complex.continuous_re.comp continuous_fst)
    (Complex.continuous_im.comp continuous_fst) continuous_snd

private theorem planar_norm_sq (x : Space) :
    ‖planar x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  change x 0 * x 0 + x 1 * x 1 = _
  ring

private theorem norm_sq (x : Space) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [Real.norm_eq_abs]

private theorem planar_dist_le (x y : Space) : dist (planar x) (planar y) ≤ dist x y := by
  rw [dist_eq_norm, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  have he : planar x - planar y = planar (x - y) := rfl
  rw [he, planar_norm_sq, norm_sq]
  linarith [sq_nonneg ((x - y) 2)]

private theorem norm_planar_of_round {r : ℝ} {x : Space} (hx : x ∈ roundCircle 0 r) :
    ‖planar x‖ = r := by
  have hr : ‖x‖ = r := by simpa only [dist_zero_right] using hx.1
  have hz : x 2 = 0 := hx.2
  rw [← hr, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), planar_norm_sq, norm_sq, hz]
  ring

private def annulus (z : ℂ) (r d : ℝ) :=
  Metric.closedBall z (r + d) \ Metric.ball z (max 0 (r - d))

private theorem annulus_measure (z : ℂ) {r d : ℝ} (hr : 0 < r) (hd : 0 ≤ d) (hd₁ : d ≤ 1) :
    volume (annulus z r d) ≤
      volume (Metric.ball (0 : ℂ) 1) * ENNReal.ofReal (4 * (r + 1) * d) := by
  let v := volume (Metric.ball (0 : ℂ) 1)
  have hv : v ≠ ∞ := measure_ball_lt_top.ne
  have hp : 0 ≤ r + d := by positivity
  have hs : 0 ≤ max 0 (r - d) := le_max_left _ _
  have hle : max 0 (r - d) ≤ r + d := max_le hp (by linarith)
  have hsub : Metric.ball z (max 0 (r - d)) ⊆ Metric.closedBall z (r + d) :=
    (Metric.ball_subset_ball hle).trans Metric.ball_subset_closedBall
  rw [annulus, measure_diff hsub Metric.isOpen_ball.measurableSet.nullMeasurableSet measure_ball_lt_top.ne,
    Measure.addHaar_closedBall (μ := (volume : Measure ℂ)) z hp,
    Measure.addHaar_ball (μ := (volume : Measure ℂ)) z hs, Complex.finrank_real_complex]
  change ENNReal.ofReal ((r + d) ^ 2) * v - ENNReal.ofReal (max 0 (r - d) ^ 2) * v ≤
    v * ENNReal.ofReal (4 * (r + 1) * d)
  rw [← ENNReal.sub_mul (fun _ _ => hv), ← ENNReal.ofReal_sub _ (sq_nonneg _), mul_comm]
  apply mul_le_mul_right
  apply ENNReal.ofReal_le_ofReal
  rcases le_or_gt d r with h | h
  · rw [max_eq_right (sub_nonneg.mpr h)]
    nlinarith [mul_nonneg hr.le hd]
  · rw [max_eq_left (by linarith)]
    nlinarith [mul_nonneg (show 0 ≤ d - r by linarith) (show 0 ≤ 3 * r + d by positivity),
      mul_nonneg hd (sub_nonneg.mpr hd₁)]

def difference (K C : Set Space) : Set Space := {v | ∃ x ∈ K, ∃ y ∈ C, x - y = v}

private theorem tube_bound {A : Set Space} {r : ℝ} (hr : 0 < r)
    (hA : Metric.ediam A ≤ 1) :
    volume (cylindrical '' difference A (roundCircle 0 r)) ≤
      (volume (Metric.ball (0 : ℂ) 1) * ENNReal.ofReal (8 * (r + 1))) * Metric.ediam A ^ 2 := by
  by_cases hn : A.Nonempty
  · obtain ⟨a, ha⟩ := hn
    let d := (Metric.ediam A).toReal
    have hfin : Metric.ediam A ≠ ∞ := ne_of_lt (hA.trans_lt ENNReal.one_lt_top)
    have hd : 0 ≤ d := ENNReal.toReal_nonneg
    have hd₁ : d ≤ 1 := by simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top hA
    have hsub : cylindrical '' difference A (roundCircle 0 r) ⊆
        annulus (planar a) r d ×ˢ Icc (a 2 - d) (a 2 + d) := by
      rintro _ ⟨v, ⟨x, hx, y, hy, rfl⟩, rfl⟩
      have hxa : dist x a ≤ d := by
        rw [dist_edist]
        exact ENNReal.toReal_mono hfin (Metric.edist_le_ediam_of_mem hx ha)
      have hpa := (planar_dist_le x a).trans hxa
      have hy' := norm_planar_of_round hy
      have hz : y 2 = 0 := hy.2
      have htri := norm_sub_le (planar x - planar a) (planar y)
      have hrev := norm_sub_norm_le (planar y) (planar x - planar a)
      rw [hy', ← dist_eq_norm, norm_sub_rev] at hrev
      rw [hy', ← dist_eq_norm (planar x) (planar a)] at htri
      have hp : planar (x - y) - planar a = (planar x - planar a) - planar y := by
        change planar x - planar y - planar a = _
        abel
      change (planar (x - y), (x - y) 2) ∈ _
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [Metric.mem_closedBall, dist_eq_norm, hp]
        rw [dist_eq_norm] at htri hpa
        linarith
      · rw [Metric.mem_ball, not_lt, max_le_iff, dist_eq_norm, hp]
        exact ⟨norm_nonneg _, by linarith⟩
      · have habs := abs_le.mp ((Blocking.coordinate_abs_sub_le x a 2).trans hxa)
        change x 2 - y 2 ∈ _
        rw [hz, sub_zero]
        exact ⟨by linarith [habs.1], by linarith [habs.2]⟩
    refine (measure_mono hsub).trans ?_
    change ((volume : Measure ℂ).prod (volume : Measure ℝ))
      (annulus (planar a) r d ×ˢ Icc _ _) ≤ _
    rw [Measure.prod_prod, Real.volume_Icc]
    have he : a 2 + d - (a 2 - d) = 2 * d := by ring
    rw [he]
    refine (mul_le_mul_left (annulus_measure (planar a) hr hd hd₁) _).trans_eq ?_
    rw [mul_assoc, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 4 * (r + 1) * d),
      ← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_pow hd,
      mul_assoc (volume (Metric.ball (0 : ℂ) 1)) (ENNReal.ofReal (8 * (r + 1))),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ 8 * (r + 1))]
    congr 2
    ring
  · rw [not_nonempty_iff_eq_empty.mp hn]
    simp [difference]

/-- A ball in the difference set forces positive two-dimensional Hausdorff measure. -/
theorem hausdorff_two_pos_of_difference {K : Set Space} {a : Space} {r b : ℝ}
    (hr : 0 < r) (hb : 0 < b)
    (h : Metric.ball a b ⊆ difference K (roundCircle 0 r)) :
    0 < μH[2] K := by
  by_contra! hK
  let V := volume (cylindrical '' Metric.ball a b)
  let M := volume (Metric.ball (0 : ℂ) 1) * ENNReal.ofReal (8 * (r + 1))
  have hV : 0 < V := (cylindrical.isOpenMap _ Metric.isOpen_ball).measure_pos _
    ((Metric.nonempty_ball.mpr hb).image _)
  have hM : M ≠ ∞ := ENNReal.mul_ne_top measure_ball_lt_top.ne ENNReal.ofReal_ne_top
  have hinf : (⨅ (t : ℕ → Set Space) (_ : K ⊆ ⋃ n, t n)
      (_ : ∀ n, Metric.ediam (t n) ≤ 1),
      ∑' n, ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ (2 : ℝ)) = 0 := by
    rw [Measure.hausdorffMeasure_apply] at hK
    exact le_antisymm ((le_iSup₂ (α := ℝ≥0∞) 1 (by norm_num : (0 : ℝ≥0∞) < 1)).trans hK) bot_le
  have hbound (t : ℕ → Set Space) (ht : K ⊆ ⋃ n, t n) (hd : ∀ n, Metric.ediam (t n) ≤ 1) :
      V ≤ M * (∑' n, ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ (2 : ℝ)) := by
    have hcover : cylindrical '' Metric.ball a b ⊆
        ⋃ n, cylindrical '' difference (t n) (roundCircle 0 r) := by
      rintro _ ⟨v, hv, rfl⟩
      obtain ⟨x, hx, y, hy, he⟩ := h hv
      obtain ⟨n, hn⟩ := mem_iUnion.mp (ht hx)
      exact mem_iUnion.mpr ⟨n, v, ⟨x, hn, y, hy, he⟩, rfl⟩
    refine (measure_mono hcover).trans ((measure_iUnion_le _).trans ?_)
    rw [← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro n
    refine (tube_bound hr (hd n)).trans_eq ?_
    by_cases hn : (t n).Nonempty
    · simp [M, iSup_pos hn]
    · rw [not_nonempty_iff_eq_empty.mp hn]
      simp [M]
  have h' : V / M ≤ (⨅ (t : ℕ → Set Space) (_ : K ⊆ ⋃ n, t n)
      (_ : ∀ n, Metric.ediam (t n) ≤ 1),
      ∑' n, ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ (2 : ℝ)) :=
    le_iInf fun t => le_iInf fun ht => le_iInf fun hd =>
      ENNReal.div_le_of_le_mul (by simpa only [mul_comm] using hbound t ht hd)
  rw [hinf] at h'
  exact (not_le_of_gt (ENNReal.div_pos hV.ne' hM)) h'

private theorem interval_cover (I : ℕ → ℝ) (n : ℕ) :
    Icc (I 0) (I (n + 1)) ⊆ ⋃ k : Fin (n + 1), Icc (I k.val) (I (k.val + 1)) := by
  induction n with
  | zero =>
    intro x hx
    exact mem_iUnion.mpr ⟨0, hx⟩
  | succ n ih =>
    intro x hx
    by_cases h : x ≤ I (n + 1)
    · obtain ⟨k, hk⟩ := mem_iUnion.mp (ih ⟨hx.1, h⟩)
      exact mem_iUnion.mpr ⟨k.castSucc, hk⟩
    · exact mem_iUnion.mpr ⟨Fin.last (n + 1), ⟨le_of_not_ge h, hx.2⟩⟩

/-- A continuous parametrization of finite total variation has zero
two-dimensional Hausdorff measure. -/
theorem hausdorff_two_zero_of_variation {f : ℝ → Space} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b)) (hab : a ≤ b)
    (hV : BoundedVariationOn f (Icc a b)) : μH[2] (f '' Icc a b) = 0 := by
  let I (n k : ℕ) : ℝ := a + (b - a) * k / (n + 1)
  have hI (n : ℕ) : Monotone (I n) := by
    intro k l hkl
    unfold I
    gcongr
  have hstart (n : ℕ) : I n 0 = a := by simp [I]
  have hend (n : ℕ) : I n (n + 1) = b := by
    unfold I
    push_cast
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [mul_div_cancel_right₀ _ hn]
    ring
  let U (n : ℕ) (k : Fin (n + 1)) := f '' Icc (I n k.val) (I n (k.val + 1))
  let r (n : ℕ) := ⨆ k : Fin (n + 1), Metric.ediam (U n k)
  have hsub (n : ℕ) (k : Fin (n + 1)) :
      Icc (I n k.val) (I n (k.val + 1)) ⊆ Icc a b := by
    rw [← hstart n, ← hend n]
    exact Icc_subset_Icc ((hI n) (Nat.zero_le _)) ((hI n) (Nat.succ_le_of_lt k.isLt))
  have hr : Tendsto r atTop (𝓝 0) := by
    apply tendsto_order.2
    refine ⟨fun x hx => (not_lt_of_ge bot_le hx).elim, fun e he => ?_⟩
    obtain ⟨η, hη, heη⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp he
    have hη' : 0 < (η : ℝ) := by exact_mod_cast hη
    obtain ⟨δ, hδ, hδf⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hf) η hη'
    obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / δ)
    refine eventually_atTop.2 ⟨N, fun n hn => ?_⟩
    have hδn : (b - a) / ((n : ℝ) + 1) < δ := by
      have hh : (N : ℝ) ≤ n := by exact_mod_cast hn
      have h := (div_lt_iff₀ hδ).mp hN
      apply (div_lt_iff₀ (by positivity)).2
      nlinarith
    refine (iSup_le fun k => ?_).trans_lt heη
    apply Metric.ediam_le_iff.mpr
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal]
    apply ENNReal.ofReal_le_ofReal
    apply (hδf s (hsub n k hs) t (hsub n k ht) ?_).le
    rw [Real.dist_eq]
    have hstep : I n (k.val + 1) - I n k.val = (b - a) / (n + 1) := by
      unfold I
      push_cast
      ring
    exact (abs_le.mpr ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩).trans_lt hδn
  have hcover (n : ℕ) : f '' Icc a b ⊆ ⋃ k, U n k := by
    rw [← hstart n, ← hend n, ← image_iUnion]
    exact image_mono (interval_cover (I n) n)
  have hdiam (n : ℕ) (k : Fin (n + 1)) :
      Metric.ediam (U n k) ≤ eVariationOn f (Icc (I n k.val) (I n (k.val + 1))) := by
    apply Metric.ediam_le_iff.mpr
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    exact eVariationOn.edist_le f hs ht
  have hsum (n : ℕ) :
      (∑ k, Metric.ediam (U n k) ^ (2 : ℝ)) ≤ r n * eVariationOn f (Icc a b) := by
    calc
      _ ≤ ∑ k : Fin (n + 1), r n * eVariationOn f (Icc (I n k.val) (I n (k.val + 1))) := by
        apply Finset.sum_le_sum
        intro k _
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, pow_two]
        exact mul_le_mul' (le_iSup (fun k => Metric.ediam (U n k)) k) (hdiam n k)
      _ = _ := by
        rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k : ℕ => eVariationOn f (Icc (I n k) (I n (k + 1)))),
          eVariationOn.sum' f (hI n), hstart, hend]
  have hlim := (ENNReal.Tendsto.mul_const hr (Or.inr hV)).liminf_eq
  apply le_antisymm _ bot_le
  calc
    _ ≤ liminf (fun n => ∑ k, Metric.ediam (U n k) ^ (2 : ℝ)) atTop :=
      Measure.hausdorffMeasure_le_liminf_sum 2 _ r hr U
        (Eventually.of_forall fun n k => le_iSup (fun k => Metric.ediam (U n k)) k)
        (Eventually.of_forall hcover)
    _ ≤ liminf (fun n => r n * eVariationOn f (Icc a b)) atTop :=
      liminf_le_liminf (Eventually.of_forall hsum)
    _ = 0 := by simpa only [zero_mul] using hlim

end
end CookBorromean.CompanionRegularity
