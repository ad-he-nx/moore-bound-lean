module

public import GraybillDeal.Orthant

@[expose] public section

set_option backward.isDefEq.respectTransparency false


/-! # Weighted integration by parts for the three profiles in the correction -/

open MeasureTheory Set Filter
open scoped BigOperators Topology

namespace GraybillDeal

noncomputable section

/-- A test function is an exponential times an affine function. -/
abbrev Affine := ℝ × Coordinates

def affineEval (l : Affine) (t : Coordinates) : ℝ := l.1 + ∑ i, l.2 i * t i

def test (r : Coordinates) (l : Affine) (t : Coordinates) : ℝ :=
  exponential r t * affineEval l t

def testDerivative (r : Coordinates) (i : Fin 3) (l : Affine) : Affine :=
  (l.2 i - r i * l.1, fun j => -r i * l.2 j)

@[fun_prop] theorem measurable_exponential (r : Coordinates) : Measurable (exponential r) := by
  unfold exponential
  fun_prop

@[fun_prop] theorem measurable_affineEval (l : Affine) : Measurable (affineEval l) := by
  unfold affineEval
  fun_prop

@[fun_prop] theorem measurable_test (r : Coordinates) (l : Affine) : Measurable (test r l) :=
  (measurable_exponential r).mul (measurable_affineEval l)

@[fun_prop] theorem measurable_profile (b : Coordinates) (d : ℕ) : Measurable (profile b d) := by
  unfold profile
  fun_prop

@[fun_prop] theorem measurable_first (b : Coordinates) (d : ℕ) (i : Fin 3) :
    Measurable (first b d i) := by
  unfold first slope
  fun_prop

@[fun_prop] theorem measurable_mixed (b : Coordinates) (d : ℕ) (i j : Fin 3) :
    Measurable (mixed b d i j) := by
  unfold mixed slope
  fun_prop

theorem weighted_sum_slice (k t : Coordinates) (i : Fin 3) (u : ℝ) :
    (∑ j, k j * slice t i u j) = k i * u + ∑ j ∈ Finset.univ.erase i, k j * t j := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), slice_same, add_comm]
  congr 1
  exact Finset.sum_congr rfl fun j hj => by rw [slice_other t u (Finset.ne_of_mem_erase hj)]

theorem exponential_slice (r t : Coordinates) (i : Fin 3) (u : ℝ) :
    exponential r (slice t i u) =
      Real.exp (-r i * u) * Real.exp (-(∑ j ∈ Finset.univ.erase i, r j * t j)) := by
  rw [exponential, weighted_sum_slice, neg_add_rev, Real.exp_add, neg_mul, mul_comm]

theorem affineEval_slice (l : Affine) (t : Coordinates) (i : Fin 3) (u : ℝ) :
    affineEval l (slice t i u) =
      (l.1 + ∑ j ∈ Finset.univ.erase i, l.2 j * t j) + l.2 i * u := by
  rw [affineEval, weighted_sum_slice]
  ring

theorem testDerivative_eval (r : Coordinates) (i : Fin 3) (l : Affine) (t : Coordinates) :
    affineEval (testDerivative r i l) t = l.2 i - r i * affineEval l t := by
  simp only [testDerivative, affineEval, mul_assoc, ← Finset.mul_sum]
  ring

theorem hasDerivAt_test (r : Coordinates) (i : Fin 3) (l : Affine)
    (t : Coordinates) :
    HasDerivAt (fun u => test r l (slice t i u)) (test r (testDerivative r i l) t) (t i) := by
  let A := l.1 + ∑ j ∈ Finset.univ.erase i, l.2 j * t j
  let K := Real.exp (-(∑ j ∈ Finset.univ.erase i, r j * t j))
  have he := (((hasDerivAt_id (t i)).const_mul (-r i)).exp).mul_const K
  have ha := ((hasDerivAt_id (t i)).const_mul (l.2 i)).const_add A
  have hd := he.mul ha
  have hfun : (fun u => test r l (slice t i u)) =
      (fun u => (Real.exp (-r i * id u) * K) * (A + l.2 i * id u)) := by
    funext u
    simp [test, exponential_slice, affineEval_slice, A, K]
  rw [hfun]
  convert hd using 1
  rw [test, testDerivative_eval]
  have hE := exponential_slice r t i (t i)
  have hA := affineEval_slice l t i (t i)
  rw [slice_self] at hE hA
  simp only [id_eq, mul_one, hE, hA]
  unfold K A
  ring

private theorem mul4_le_W4 {t : Coordinates} (ht : positive t) (i j k l : Fin 3) :
    t i * t j * t k * t l ≤ W t ^ 4 := by
  calc
    _ ≤ W t * W t * W t * W t := by
      apply mul_le_mul
      · apply mul_le_mul
        · exact mul_le_mul (coordinate_le_W ht i) (coordinate_le_W ht j) (ht j).le (W_pos ht).le
        · exact coordinate_le_W ht k
        · exact (ht k).le
        · exact mul_nonneg (W_pos ht).le (W_pos ht).le
      · exact coordinate_le_W ht l
      · exact (ht l).le
      · exact mul_nonneg (mul_nonneg (W_pos ht).le (W_pos ht).le) (W_pos ht).le
    _ = _ := by ring

private theorem mul3_le_W3 {t : Coordinates} (ht : positive t) :
    t 0 * t 1 * t 2 ≤ W t ^ 3 := by
  have hW := (W_pos ht).le
  calc
    _ ≤ W t * W t * W t :=
      mul_le_mul (mul_le_mul (coordinate_le_W ht 0) (coordinate_le_W ht 1) (ht 1).le hW)
        (coordinate_le_W ht 2) (ht 2).le (mul_nonneg hW hW)
    _ = _ := by ring

theorem baseRatio_pos {t : Coordinates} (ht : positive t) : 0 < baseRatio t := by
  unfold baseRatio
  exact div_pos (mul_pos (mul_pos (pow_pos (ht 0) _) (pow_pos (ht 1) _)) (pow_pos (ht 2) _))
    (pow_pos (W_pos ht) _)

theorem baseRatio_le_W2 {t : Coordinates} (ht : positive t) : baseRatio t ≤ W t ^ 2 := by
  unfold baseRatio
  apply (div_le_iff₀ (pow_pos (W_pos ht) 4)).2
  calc
    _ = (t 0 * t 1 * t 2) ^ 2 := by ring
    _ ≤ (W t ^ 3) ^ 2 := pow_le_pow_left₀
      (mul_nonneg (mul_nonneg (ht 0).le (ht 1).le) (ht 2).le) (mul3_le_W3 ht) 2
    _ = _ := by ring

theorem baseRatio_div_le_W {t : Coordinates} (ht : positive t) (i : Fin 3) :
    baseRatio t / t i ≤ W t := by
  apply (div_le_iff₀ (ht i)).2
  unfold baseRatio
  apply (div_le_iff₀ (pow_pos (W_pos ht) 4)).2
  have hW := W_pos ht
  have H (a b : Fin 3) :
      t 0 * t 1 * t 2 * (t a * t b) ≤ W t * W t ^ 4 := by
    calc
      _ = (t 0 * t 1 * t 2) * (t a * t b) := rfl
      _ ≤ W t ^ 3 * (W t * W t) :=
        mul_le_mul (mul3_le_W3 ht)
          (mul_le_mul (coordinate_le_W ht a) (coordinate_le_W ht b) (ht b).le hW.le)
          (mul_nonneg (ht a).le (ht b).le) (pow_nonneg hW.le 3)
      _ = _ := by ring
  fin_cases i
  · change _ ≤ W t * t 0 * W t ^ 4
    nlinarith only [mul_le_mul_of_nonneg_right (H 1 2) (ht 0).le]
  · change _ ≤ W t * t 1 * W t ^ 4
    nlinarith only [mul_le_mul_of_nonneg_right (H 0 2) (ht 1).le]
  · change _ ≤ W t * t 2 * W t ^ 4
    nlinarith only [mul_le_mul_of_nonneg_right (H 0 1) (ht 2).le]

theorem baseRatio_div_pair_le_one {t : Coordinates} (ht : positive t)
    {i j : Fin 3} (hij : i ≠ j) : baseRatio t / (t i * t j) ≤ 1 := by
  apply (div_le_iff₀ (mul_pos (ht i) (ht j))).2
  unfold baseRatio
  apply (div_le_iff₀ (pow_pos (W_pos ht) 4)).2
  simp only [one_mul]
  fin_cases i <;> fin_cases j <;> try contradiction
  · change _ ≤ (t 0 * t 1) * W t ^ 4
    nlinarith only [mul_le_mul_of_nonneg_right (mul4_le_W4 ht 0 1 2 2)
      (mul_nonneg (ht 0).le (ht 1).le)]
  · change _ ≤ (t 0 * t 2) * W t ^ 4
    nlinarith only [mul_le_mul_of_nonneg_right (mul4_le_W4 ht 0 1 1 2)
      (mul_nonneg (ht 0).le (ht 2).le)]
  · change _ ≤ (t 1 * t 0) * W t ^ 4
    nlinarith only [mul_le_mul_of_nonneg_right (mul4_le_W4 ht 0 1 2 2)
      (mul_nonneg (ht 0).le (ht 1).le)]
  · change _ ≤ (t 1 * t 2) * W t ^ 4
    nlinarith only [mul_le_mul_of_nonneg_right (mul4_le_W4 ht 0 0 1 2)
      (mul_nonneg (ht 1).le (ht 2).le)]
  · change _ ≤ (t 2 * t 0) * W t ^ 4
    nlinarith only [mul_le_mul_of_nonneg_right (mul4_le_W4 ht 0 1 1 2)
      (mul_nonneg (ht 0).le (ht 2).le)]
  · change _ ≤ (t 2 * t 1) * W t ^ 4
    nlinarith only [mul_le_mul_of_nonneg_right (mul4_le_W4 ht 0 0 1 2)
      (mul_nonneg (ht 1).le (ht 2).le)]

/-- Conditions shared by ψ and the two profiles appearing in Tψ. -/
structure ProfileBounds (p q : ℝ) (b : Coordinates) (d : ℕ) : Prop where
  pos_exp : ∀ i, 0 < b i
  degree_pos : 0 < d
  degree_le : d ≤ 5
  exp_le : ∀ i, b i + d ≤ p + q + 8
  le_psi : ∀ t, positive t → profile b d t ≤ psi p q t

private theorem psiExponent_pos {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (i : Fin 3) :
    0 < psiExponent p q i := by
  fin_cases i <;> simp [psiExponent, rhoExponent, shape] <;> linarith

theorem baseProfileBounds {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    ProfileBounds p q (psiExponent p q) 4 := by
  refine ⟨psiExponent_pos hp hq, by decide, by decide, ?_, fun _ _ => le_rfl⟩
  intro i
  norm_num
  linarith [(psiExponent_bounds hp hq i).2]

theorem shiftProfileBounds {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (k : Fin 3) :
    ProfileBounds p q (shiftExponent (psiExponent p q) k) 5 := by
  refine ⟨?_, by decide, by decide, ?_, ?_⟩
  · intro i
    unfold shiftExponent
    split_ifs <;> linarith [psiExponent_pos hp hq i]
  · intro i
    unfold shiftExponent
    split_ifs <;> norm_num <;> linarith [(psiExponent_bounds hp hq i).2]
  · intro t ht
    rw [show (5 : ℕ) = 4 + 1 by decide, profile_shift _ 4 _ ht]
    have hh : 0 ≤ psi p q t := by
      rw [psi_eq_rho_mul ht]
      exact mul_nonneg (div_nonneg (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (ht i).le _) (pow_nonneg (W_pos ht).le _)) (baseRatio_pos ht).le
    simpa using! mul_le_mul_of_nonneg_right ((div_le_one (W_pos ht)).2 (coordinate_le_W ht k)) hh

private theorem affineEval_bound (l : Affine) {t : Coordinates} (ht : positive t) :
    |affineEval l t| ≤ (|l.1| + ∑ i, |l.2 i|) * (1 + W t) := by
  unfold affineEval
  have H : |∑ i, l.2 i * t i| ≤ (∑ i, |l.2 i|) * W t := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [abs_mul, abs_of_pos (ht i)]
    exact mul_le_mul_of_nonneg_left (coordinate_le_W ht i) (abs_nonneg _)
  have hn : 0 ≤ ∑ i, |l.2 i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  exact (abs_add_le _ _).trans ((add_le_add le_rfl H).trans (by
    nlinarith [mul_nonneg (abs_nonneg l.1) (W_pos ht).le]))

private theorem integrable_with_test {p q : ℝ} {r : Coordinates}
    (ha : positive (shape p q)) (hr : positive r)
    {f : Coordinates → ℝ} (hf : Measurable f) {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ t, positive t → |f t| ≤ K * (rho p q t * (1 + W t) ^ 2))
    (l : Affine) : Integrable (fun t => f t * test r l t) (orthantVolume 3) := by
  let M := |l.1| + ∑ i, |l.2 i|
  have hM : 0 ≤ M := add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  apply integrable_of_gammaKernel_bound ha hr (hf.mul (measurable_test r l)) (K := K * M)
  intro t ht
  have hE : 0 < exponential r t := Real.exp_pos _
  have hW : 0 ≤ 1 + W t := by linarith [W_pos ht]
  have hrho : 0 ≤ rho p q t :=
    div_nonneg (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (ht i).le _) (pow_nonneg (W_pos ht).le _)
  rw [Pi.mul_apply, abs_mul, test, abs_mul, abs_of_pos hE]
  calc
    _ ≤ (K * (rho p q t * (1 + W t) ^ 2)) *
        (exponential r t * (M * (1 + W t))) :=
      mul_le_mul (hb t ht) (mul_le_mul_of_nonneg_left (affineEval_bound l ht) hE.le)
        (mul_nonneg hE.le (abs_nonneg _)) (mul_nonneg hK (mul_nonneg hrho (sq_nonneg _)))
    _ = _ := by
      rw [show gammaKernel (shape p q) r t = rho p q t * exponential r t by
        simp [gammaKernel, rho, rhoExponent, profile]]
      ring

private theorem profile_pos (b : Coordinates) (d : ℕ) {t : Coordinates} (ht : positive t) :
    0 < profile b d t :=
  div_pos (Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (ht i) _) (pow_pos (W_pos ht) _)

theorem integrable_profile_test {p q : ℝ} {r b : Coordinates} {d : ℕ}
    (ha : positive (shape p q)) (hr : positive r) (hb : ProfileBounds p q b d) (l : Affine) :
    Integrable (fun t => profile b d t * test r l t) (orthantVolume 3) := by
  apply integrable_with_test ha hr (measurable_profile b d) zero_le_one _ l
  intro t ht
  have hrho := (profile_pos (rhoExponent p q) 0 ht).le
  rw [abs_of_pos (profile_pos b d ht), one_mul]
  calc
    _ ≤ psi p q t := hb.le_psi t ht
    _ = _ := psi_eq_rho_mul ht
    _ ≤ rho p q t * W t ^ 2 := mul_le_mul_of_nonneg_left (baseRatio_le_W2 ht) hrho
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (W_pos ht).le (by linarith) 2) hrho

theorem integrable_first_test {p q : ℝ} {r b : Coordinates} {d : ℕ}
    (ha : positive (shape p q)) (hr : positive r) (hb : ProfileBounds p q b d)
    (i : Fin 3) (l : Affine) :
    Integrable (fun t => first b d i t * test r l t) (orthantVolume 3) := by
  let M := p + q + 8
  have hM : 0 ≤ M := (add_nonneg (hb.pos_exp i).le (Nat.cast_nonneg d)).trans (hb.exp_le i)
  apply integrable_with_test ha hr (measurable_first b d i) hM _ l
  intro t ht
  have hW := W_pos ht
  have hrho := (profile_pos (rhoExponent p q) 0 ht).le
  rw [first, abs_mul, abs_of_pos (profile_pos b d ht)]
  calc
    _ ≤ psi p q t * (M / t i) :=
      mul_le_mul (hb.le_psi t ht) (abs_slope_le ht (fun k => ⟨(hb.pos_exp k).le, hb.exp_le k⟩) i)
        (abs_nonneg _) (profile_pos (psiExponent p q) 4 ht).le
    _ = M * (rho p q t * (baseRatio t / t i)) := by rw [psi_eq_rho_mul ht]; ring
    _ ≤ M * (rho p q t * W t) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (baseRatio_div_le_W ht i) hrho) hM
    _ ≤ _ := by gcongr; nlinarith [sq_nonneg (W t)]

theorem integrable_mixed_test {p q : ℝ} {r b : Coordinates} {d : ℕ}
    (ha : positive (shape p q)) (hr : positive r) (hb : ProfileBounds p q b d)
    {i j : Fin 3} (hij : i ≠ j) (l : Affine) :
    Integrable (fun t => mixed b d i j t * test r l t) (orthantVolume 3) := by
  apply integrable_with_test ha hr (measurable_mixed b d i j)
    (show 0 ≤ C0 p q by unfold C0; positivity) _ l
  intro t ht
  have hW := W_pos ht
  have hrho := (profile_pos (rhoExponent p q) 0 ht).le
  have hC0 : 0 ≤ C0 p q := by unfold C0; positivity
  change |profile b d t * mixedFactor b d i j t| ≤ _
  rw [abs_mul, abs_of_pos (profile_pos b d ht)]
  calc
    _ ≤ psi p q t * (C0 p q / (t i * t j)) :=
      mul_le_mul (hb.le_psi t ht)
        (abs_mixedFactor_le ht hb.degree_le (fun k => ⟨(hb.pos_exp k).le, hb.exp_le k⟩) i j)
        (abs_nonneg _) (profile_pos (psiExponent p q) 4 ht).le
    _ = C0 p q * (rho p q t * (baseRatio t / (t i * t j))) := by
      rw [psi_eq_rho_mul ht]
      ring
    _ ≤ C0 p q * (rho p q t * 1) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (baseRatio_div_pair_le_one ht hij) hrho) hC0
    _ ≤ _ := by gcongr; nlinarith [sq_nonneg (W t)]

@[simp] theorem slice_slice_same (t : Coordinates) (i : Fin 3) (u v : ℝ) :
    slice (slice t i u) i v = slice t i v := by
  ext j
  by_cases hj : j = i
  · simp [hj]
  · rw [slice_other _ _ hj, slice_other _ _ hj, slice_other _ _ hj]

private theorem continuousAt_profile_slice_zero {p q : ℝ} {b : Coordinates} {d : ℕ}
    (hb : ProfileBounds p q b d) {t : Coordinates} (ht : positive t) (i : Fin 3) :
    ContinuousAt (fun u => profile b d (slice t i u)) 0 := by
  simp_rw [profile_slice]
  have hp := Real.continuousAt_rpow_const 0 (b i) (.inr (hb.pos_exp i).le)
  apply (hp.mul continuousAt_const).div
  · exact (continuousAt_id.add continuousAt_const).pow d
  · exact pow_ne_zero d (by simpa using! (faceSum_pos ht i).ne')

private theorem profile_slice_zero {p q : ℝ} {b : Coordinates} {d : ℕ}
    (hb : ProfileBounds p q b d) (t : Coordinates) (i : Fin 3) :
    profile b d (slice t i 0) = 0 := by
  rw [profile_slice, Real.zero_rpow (hb.pos_exp i).ne', zero_mul, zero_div]

theorem profile_test_slice_zero {p q : ℝ} {r b : Coordinates} {d : ℕ}
    (hb : ProfileBounds p q b d) {t : Coordinates} (ht : positive t) (i : Fin 3) (l : Affine) :
    Tendsto (fun u => profile b d (slice t i u) * test r l (slice t i u)) (𝓝[>] 0) (𝓝 0) := by
  have htest : ContinuousAt (fun u => test r l (slice t i u)) 0 := by
    simp_rw [test, exponential_slice, affineEval_slice]
    fun_prop
  have hh := ((continuousAt_profile_slice_zero hb ht i).mul htest).continuousWithinAt
    (s := Ioi (0 : ℝ))
  simpa only [ContinuousWithinAt, Pi.mul_apply, profile_slice_zero hb, zero_mul] using! hh

private theorem profile_test_slice_atTop {p q : ℝ} {r b : Coordinates} {d : ℕ}
    (hr : positive r) (hb : ProfileBounds p q b d) (t : Coordinates) (i : Fin 3) (l : Affine) :
    Tendsto (fun u => profile b d (slice t i u) * test r l (slice t i u)) atTop (𝓝 0) := by
  let A := l.1 + ∑ j ∈ Finset.univ.erase i, l.2 j * t j
  let K := Real.exp (-(∑ j ∈ Finset.univ.erase i, r j * t j)) *
    ∏ j ∈ Finset.univ.erase i, t j ^ b j
  have h₀ := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (b i) (r i) (hr i)
  have h₁ := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (b i + 1) (r i) (hr i)
  have hpol : Tendsto
      (fun u => A * (u ^ b i * Real.exp (-r i * u)) +
        l.2 i * (u ^ (b i + 1) * Real.exp (-r i * u))) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using! (h₀.const_mul A).add (h₁.const_mul (l.2 i))
  have hW : Tendsto (fun u : ℝ => u + faceSum t i) atTop atTop :=
    tendsto_atTop_add_const_right atTop _ tendsto_id
  have hd : Tendsto (fun u => ((u + faceSum t i) ^ d)⁻¹) atTop (𝓝 0) :=
    ((tendsto_pow_atTop (Nat.ne_of_gt hb.degree_pos)).comp hW).inv_tendsto_atTop
  have hlim := (hpol.mul hd).const_mul K
  simp only [mul_zero] at hlim
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  rw [profile_slice, test, exponential_slice, affineEval_slice, Real.rpow_add hu, Real.rpow_one]
  unfold K A
  ring

private theorem slope_slice_other {b t : Coordinates} {d : ℕ} {i j : Fin 3}
    (hij : i ≠ j) (u : ℝ) :
    slope b d j (slice t i u) = b j / t j - (d : ℝ) / (u + faceSum t i) := by
  rw [slope, W_slice, slice_other t u hij.symm]

theorem first_test_slice_zero {p q : ℝ} {r b : Coordinates} {d : ℕ}
    (hb : ProfileBounds p q b d) {t : Coordinates} (ht : positive t)
    {i j : Fin 3} (hij : i ≠ j) (l : Affine) :
    Tendsto (fun u => first b d j (slice t i u) * test r l (slice t i u)) (𝓝[>] 0) (𝓝 0) := by
  have hSlope : ContinuousAt (fun u => slope b d j (slice t i u)) 0 := by
    simp_rw [slope_slice_other hij]
    apply continuousAt_const.sub (continuousAt_const.div
      (continuousAt_id.add continuousAt_const) _)
    simpa using! (faceSum_pos ht i).ne'
  have H := (profile_test_slice_zero (r := r) hb ht i l).mul
    (hSlope.continuousWithinAt (s := Ioi (0 : ℝ)))
  simpa only [ContinuousWithinAt, first, zero_mul, mul_right_comm] using! H

private theorem first_test_slice_atTop {p q : ℝ} {r b : Coordinates} {d : ℕ}
    (hr : positive r) (hb : ProfileBounds p q b d) (t : Coordinates)
    {i j : Fin 3} (hij : i ≠ j) (l : Affine) :
    Tendsto (fun u => first b d j (slice t i u) * test r l (slice t i u)) atTop (𝓝 0) := by
  have hW : Tendsto (fun u : ℝ => u + faceSum t i) atTop atTop :=
    tendsto_atTop_add_const_right atTop _ tendsto_id
  have hSlope : Tendsto (fun u => slope b d j (slice t i u)) atTop (𝓝 (b j / t j)) := by
    simp_rw [slope_slice_other hij, div_eq_mul_inv]
    simpa only [mul_zero, sub_zero] using!
      (tendsto_const_nhds (x := b j * (t j)⁻¹)).sub (hW.inv_tendsto_atTop.const_mul (d : ℝ))
  have H := (profile_test_slice_atTop hr hb t i l).mul hSlope
  simpa only [first, zero_mul, mul_right_comm] using! H

def moment (r : Coordinates) (f : Coordinates → ℝ) (l : Affine) : ℝ :=
  ∫ t, f t * test r l t ∂orthantVolume 3

/-- Transfer one coordinate derivative from a profile to the exponential-affine test. -/
private theorem coordinate_ibp {r : Coordinates} {f f' : Coordinates → ℝ}
    (i : Fin 3) (l : Affine)
    (hF : Integrable (fun t => f' t * test r l t) (orthantVolume 3))
    (hG : Integrable (fun t => f t * test r (testDerivative r i l) t) (orthantVolume 3))
    (hf : ∀ t, positive t → HasDerivAt (fun u => f (slice t i u)) (f' t) (t i))
    (h0 : ∀ t, positive t →
      Tendsto (fun u => f (slice t i u) * test r l (slice t i u)) (𝓝[>] 0) (𝓝 0))
    (hInf : ∀ t, positive t →
      Tendsto (fun u => f (slice t i u) * test r l (slice t i u)) atTop (𝓝 0)) :
    moment r f' l = -moment r f (testDerivative r i l) := by
  unfold moment
  rw [← integral_neg]
  apply orthant_integral_eq_of_slice i hF hG.neg
  intro t ht hfi hgi
  have h₁ (u : ℝ) (hu : u ∈ Ioi (0 : ℝ)) :=
    hf (slice t i u) (positive_slice ht i hu)
  have h₂ (u : ℝ) :=
    hasDerivAt_test r i l (slice t i u)
  have hgi' : Integrable (-(fun u : ℝ => f (slice t i u) *
      test r (testDerivative r i l) (slice t i u))) positiveLine := hgi
  have hgi'' := hgi'.neg
  rw [neg_neg] at hgi''
  have H := integral_Ioi_mul_deriv_eq_deriv_mul (a := (0 : ℝ)) (a' := (0 : ℝ)) (b' := (0 : ℝ))
    (u := fun u => test r l (slice t i u))
    (u' := fun u => test r (testDerivative r i l) (slice t i u))
    (v := fun u => f (slice t i u)) (v' := fun u => f' (slice t i u))
    (fun u _ => by simpa only [slice_same, slice_slice_same] using! h₂ u)
    (fun u hu => by simpa only [slice_same, slice_slice_same] using! h₁ u hu)
    (by simpa only [positiveLine, Pi.mul_apply, mul_comm] using! hfi)
    (by simpa only [positiveLine, Pi.mul_apply, mul_comm] using! hgi'')
    (by simpa only [Pi.mul_apply, mul_comm] using! h0 t ht)
    (by simpa only [Pi.mul_apply, mul_comm] using! hInf t ht)
  simpa only [positiveLine, Pi.neg_apply, mul_comm, sub_zero, zero_sub, integral_neg] using! H

theorem first_ibp {p q : ℝ} {r b : Coordinates} {d : ℕ}
    (ha : positive (shape p q)) (hr : positive r) (hb : ProfileBounds p q b d)
    (i : Fin 3) (l : Affine) :
    moment r (first b d i) l = -moment r (profile b d) (testDerivative r i l) := by
  apply coordinate_ibp i l (integrable_first_test ha hr hb i l)
    (integrable_profile_test ha hr hb _) (fun _ ht => hasDerivAt_profile b d i ht)
    (fun _ ht => profile_test_slice_zero hb ht i l)
    (fun t _ => profile_test_slice_atTop hr hb t i l)

theorem mixed_ibp {p q : ℝ} {r b : Coordinates} {d : ℕ}
    (ha : positive (shape p q)) (hr : positive r) (hb : ProfileBounds p q b d)
    {i j : Fin 3} (hij : i ≠ j) (l : Affine) :
    moment r (mixed b d i j) l =
      moment r (profile b d) (testDerivative r j (testDerivative r i l)) := by
  rw [coordinate_ibp i l (integrable_mixed_test ha hr hb hij l)
    (integrable_first_test ha hr hb j _) (fun _ ht => hasDerivAt_first b d hij ht)
    (fun _ ht => first_test_slice_zero hb ht hij l)
    (fun t _ => first_test_slice_atTop hr hb t hij l),
    first_ibp ha hr hb j, neg_neg]

end
end GraybillDeal
