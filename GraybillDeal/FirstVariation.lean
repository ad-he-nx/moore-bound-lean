module

public import GraybillDeal.GammaDensity

@[expose] public section

set_option backward.isDefEq.respectTransparency false


/-! # Exact negative first variation

The proof transfers data derivatives to an exponential times an affine test function.
The cancellation then takes place at the rates of the normalized experiment.
-/

open MeasureTheory Set Filter
open scoped BigOperators

namespace GraybillDeal

noncomputable section

def oneTest : Affine := (1, 0)

def coordinateTest (i : Fin 3) : Affine := (0, fun j => if j = i then 1 else 0)

def crossTest (p q : ℝ) (r : Coordinates) : Affine := (0, ![q * r 0, -p * r 1, 0])

def rateSurface (p q : ℝ) (r : Coordinates) : ℝ :=
  r 0 * r 1 - p * r 2 * r 1 - q * r 2 * r 0

@[simp] theorem affineEval_one (t : Coordinates) : affineEval oneTest t = 1 := by
  simp [oneTest, affineEval]

@[simp] theorem test_one (r t : Coordinates) : test r oneTest t = exponential r t := by
  simp [test]

@[simp] theorem affineEval_coordinate (i : Fin 3) (t : Coordinates) :
    affineEval (coordinateTest i) t = t i := by
  simp only [affineEval, coordinateTest, zero_add, ite_mul, zero_mul, one_mul]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

theorem affineEval_cross (p q : ℝ) (r t : Coordinates) :
    affineEval (crossTest p q r) t = q * r 0 * t 0 - p * r 1 * t 1 := by
  simp [affineEval, crossTest, Fin.sum_univ_three]
  ring

private theorem moment_add (r : Coordinates) (l : Affine) {f g : Coordinates → ℝ}
    (hf : Integrable (fun t => f t * test r l t) (orthantVolume 3))
    (hg : Integrable (fun t => g t * test r l t) (orthantVolume 3)) :
    moment r (fun t => f t + g t) l = moment r f l + moment r g l := by
  simp_rw [moment, add_mul]
  exact integral_add hf hg

private theorem moment_sub (r : Coordinates) (l : Affine) {f g : Coordinates → ℝ}
    (hf : Integrable (fun t => f t * test r l t) (orthantVolume 3))
    (hg : Integrable (fun t => g t * test r l t) (orthantVolume 3)) :
    moment r (fun t => f t - g t) l = moment r f l - moment r g l := by
  simp_rw [moment, sub_mul]
  exact integral_sub hf hg

private theorem moment_mul (r : Coordinates) (l : Affine) (c : ℝ) (f : Coordinates → ℝ) :
    moment r (fun t => c * f t) l = c * moment r f l := by
  simp_rw [moment, mul_assoc, integral_const_mul]

private theorem integral_test_combo (r : Coordinates) (l₁ l₂ l₃ : Affine)
    {f : Coordinates → ℝ} (c₁ c₂ c₃ : ℝ)
    (h₁ : Integrable (fun t => f t * test r l₁ t) (orthantVolume 3))
    (h₂ : Integrable (fun t => f t * test r l₂ t) (orthantVolume 3))
    (h₃ : Integrable (fun t => f t * test r l₃ t) (orthantVolume 3)) :
    (∫ t, f t * (c₁ * test r l₁ t + c₂ * test r l₂ t + c₃ * test r l₃ t)
      ∂orthantVolume 3) =
    c₁ * moment r f l₁ + c₂ * moment r f l₂ + c₃ * moment r f l₃ := by
  simp_rw [moment, mul_add, mul_left_comm (f _) _]
  calc
    _ = (∫ t, c₁ * (f t * test r l₁ t) + c₂ * (f t * test r l₂ t) ∂orthantVolume 3) +
        ∫ t, c₃ * (f t * test r l₃ t) ∂orthantVolume 3 :=
      integral_add ((h₁.const_mul c₁).add (h₂.const_mul c₂)) (h₃.const_mul c₃)
    _ = _ := by rw [integral_add (h₁.const_mul c₁) (h₂.const_mul c₂)]; simp_rw [integral_const_mul]

theorem shape_positive {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) : positive (shape p q) := by
  intro i
  fin_cases i <;> simp [shape] <;> linarith

theorem rate_positive {p q w : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hw : 0 < w) (hw' : w < 1) :
    positive (rate p q w) := by
  intro i
  fin_cases i <;> simp [rate]
  · exact div_pos (by linarith) (by positivity)
  · exact div_pos (by linarith) (mul_pos (by norm_num) (sub_pos.mpr hw'))

theorem normalized_rateSurface {p q w : ℝ} (hw : 0 < w) (hw' : w < 1) :
    rateSurface p q (rate p q w) = 0 := by
  have hne := (sub_pos.mpr hw').ne'
  change p / (2 * w) * (q / (2 * (1 - w))) -
    p * (1 / 2) * (q / (2 * (1 - w))) -
      q * (1 / 2) * (p / (2 * w)) = 0
  field_simp [hw.ne', hne]
  ring

private theorem psi_integrable_test {p q : ℝ} {r : Coordinates}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : positive r) (l : Affine) :
    Integrable (fun t => psi p q t * test r l t) (orthantVolume 3) :=
  integrable_profile_test (shape_positive hp hq) hr (baseProfileBounds hp hq) l

private theorem tilt_integrable_test {p q : ℝ} {r : Coordinates}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : positive r) (l : Affine) :
    Integrable (fun t => tilt p q t * test r l t) (orthantVolume 3) := by
  let ha := shape_positive hp hq
  have h₀ := integrable_profile_test ha hr (baseProfileBounds hp hq) l
  have h₁ := integrable_profile_test ha hr (shiftProfileBounds hp hq 0) l
  have h₂ := integrable_profile_test ha hr (shiftProfileBounds hp hq 1) l
  convert (((h₀.const_mul (2 * (q - p))).sub (h₁.const_mul (4 * q))).add
    (h₂.const_mul (4 * p))) using 1
  funext t
  simp [tilt, psi, scaledProfile]
  ring

private theorem tiltMixed_integrable_test {p q : ℝ} {r : Coordinates}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : positive r)
    {i j : Fin 3} (hij : i ≠ j) (l : Affine) :
    Integrable (fun t => tiltMixed p q i j t * test r l t) (orthantVolume 3) := by
  let ha := shape_positive hp hq
  have h₀ := integrable_mixed_test ha hr (baseProfileBounds hp hq) hij l
  have h₁ := integrable_mixed_test ha hr (shiftProfileBounds hp hq 0) hij l
  have h₂ := integrable_mixed_test ha hr (shiftProfileBounds hp hq 1) hij l
  convert (((h₀.const_mul (2 * (q - p))).sub (h₁.const_mul (4 * q))).add
    (h₂.const_mul (4 * p))) using 1
  funext t
  simp [tiltMixed]
  ring

private theorem tiltMixed_ibp {p q : ℝ} {r : Coordinates}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : positive r)
    {i j : Fin 3} (hij : i ≠ j) (l : Affine) :
    moment r (tiltMixed p q i j) l = moment r (tilt p q) (testDerivative r j (testDerivative r i l)) := by
  let ha := shape_positive hp hq
  let b₀ := baseProfileBounds hp hq
  let b₁ := shiftProfileBounds hp hq 0
  let b₂ := shiftProfileBounds hp hq 1
  let l' := testDerivative r j (testDerivative r i l)
  have h₀ := (integrable_mixed_test ha hr b₀ hij l).const_mul (2 * (q - p))
  have h₁ := (integrable_mixed_test ha hr b₁ hij l).const_mul (4 * q)
  have h₂ := (integrable_mixed_test ha hr b₂ hij l).const_mul (4 * p)
  have h₀' := (integrable_profile_test ha hr b₀ l').const_mul (2 * (q - p))
  have h₁' := (integrable_profile_test ha hr b₁ l').const_mul (4 * q)
  have h₂' := (integrable_profile_test ha hr b₂ l').const_mul (4 * p)
  change moment r (fun t => 2 * (q - p) * mixed (psiExponent p q) 4 i j t -
      4 * q * mixed (shiftExponent (psiExponent p q) 0) 5 i j t +
        4 * p * mixed (shiftExponent (psiExponent p q) 1) 5 i j t) l =
    moment r (fun t => 2 * (q - p) * profile (psiExponent p q) 4 t -
      4 * q * profile (shiftExponent (psiExponent p q) 0) 5 t +
        4 * p * profile (shiftExponent (psiExponent p q) 1) 5 t) l'
  rw [moment_add r l (by simpa only [sub_mul, mul_assoc] using! h₀.sub h₁) (by simpa only [mul_assoc] using! h₂),
    moment_sub r l (by simpa only [mul_assoc] using h₀) (by simpa only [mul_assoc] using h₁),
    moment_add r l' (by simpa only [sub_mul, mul_assoc] using! h₀'.sub h₁')
      (by simpa only [mul_assoc] using h₂'),
    moment_sub r l' (by simpa only [mul_assoc] using h₀') (by simpa only [mul_assoc] using h₁')]
  simp_rw [moment_mul, mixed_ibp ha hr b₀ hij, mixed_ibp ha hr b₁ hij, mixed_ibp ha hr b₂ hij]
  rfl

private theorem tilt_moment {p q : ℝ} {r : Coordinates}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : positive r) :
    moment r (tilt p q) oneTest = moment r (psi p q) (crossTest p q r) := by
  let b := psiExponent p q
  let ha := shape_positive hp hq
  let hb := baseProfileBounds hp hq
  have hI (i : Fin 3) :
      (∫ t, (psi p q t + t i * first b 4 i t) * test r oneTest t ∂orthantVolume 3) =
      ∫ t, psi p q t * (r i * test r (coordinateTest i) t) ∂orthantVolume 3 := by
    have h1 := psi_integrable_test hp hq hr oneTest
    have h2 := integrable_first_test ha hr hb i (coordinateTest i)
    have h3 := psi_integrable_test hp hq hr (testDerivative r i (coordinateTest i))
    have he (t : Coordinates) :
        (psi p q t + t i * first b 4 i t) * test r oneTest t =
          psi p q t * test r oneTest t + first b 4 i t * test r (coordinateTest i) t := by
      simp [test]
      ring
    simp_rw [he]
    have h2' : Integrable (fun t => first b 4 i t * test r (coordinateTest i) t)
        (orthantVolume 3) := h2
    rw [integral_add h1 h2']
    change moment r (psi p q) oneTest + moment r (first b 4 i) (coordinateTest i) = _
    rw [first_ibp ha hr hb i, ← sub_eq_add_neg]
    unfold moment
    change (∫ t, psi p q t * test r oneTest t ∂orthantVolume 3) -
      (∫ t, psi p q t * test r (testDerivative r i (coordinateTest i)) t ∂orthantVolume 3) = _
    rw [← integral_sub h1 h3]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro t
    simp [test, testDerivative_eval, coordinateTest]
    ring
  let f (i : Fin 3) (t : Coordinates) :=
    (psi p q t + t i * first b 4 i t) * test r oneTest t
  have hf (i : Fin 3) : Integrable (f i) (orthantVolume 3) := by
    refine ((integrable_profile_test ha hr hb oneTest).add
      (integrable_first_test ha hr hb i (coordinateTest i))).congr
      (Eventually.of_forall fun t => ?_)
    simp [f, b, psi, test, Pi.add_apply]
    ring
  calc
    _ = ∫ t, q * f 0 t - p * f 1 t ∂orthantVolume 3 := by
      apply integral_congr_ae
      filter_upwards [ae_positive_orthant 3] with t ht
      rw [tilt_eq_T ht]
      simp only [T, psi, partial_mul_coordinate _ _ _ ht, f, b]
      ring
    _ = q * (∫ t, f 0 t ∂orthantVolume 3) - p * ∫ t, f 1 t ∂orthantVolume 3 := by
      rw [integral_sub ((hf 0).const_mul q) ((hf 1).const_mul p)]
      simp_rw [integral_const_mul]
    _ = _ := by
      change q * (∫ t, (psi p q t + t 0 * first b 4 0 t) * test r oneTest t ∂orthantVolume 3) -
        p * (∫ t, (psi p q t + t 1 * first b 4 1 t) * test r oneTest t ∂orthantVolume 3) = _
      rw [hI 0, hI 1]
      have hleft := (psi_integrable_test hp hq hr (coordinateTest 0)).const_mul (q * r 0)
      have hright := (psi_integrable_test hp hq hr (coordinateTest 1)).const_mul (p * r 1)
      simp_rw [show ∀ t, psi p q t * (r 0 * test r (coordinateTest 0) t) =
          r 0 * (psi p q t * test r (coordinateTest 0) t) from fun _ => by ring,
        show ∀ t, psi p q t * (r 1 * test r (coordinateTest 1) t) =
          r 1 * (psi p q t * test r (coordinateTest 1) t) from fun _ => by ring,
        integral_const_mul]
      rw [← mul_assoc, ← mul_assoc, ← integral_const_mul, ← integral_const_mul,
        ← integral_sub hleft hright]
      apply integral_congr_ae
      exact Eventually.of_forall fun t => by simp [test, affineEval_cross]; ring

private theorem testSecond_eval (r : Coordinates) (i j : Fin 3) (l : Affine) (t : Coordinates) :
    affineEval (testDerivative r j (testDerivative r i l)) t =
      -(r i * l.2 j) - r j * l.2 i + r j * r i * affineEval l t := by
  rw [testDerivative_eval, testDerivative_eval]
  change -r i * l.2 j - r j * (l.2 i - r i * affineEval l t) = _
  ring

private theorem crossCoeff_zero (p q : ℝ) (r : Coordinates) :
    (crossTest p q r).2 0 = q * r 0 := rfl

private theorem crossCoeff_one (p q : ℝ) (r : Coordinates) :
    (crossTest p q r).2 1 = -p * r 1 := rfl

private theorem crossCoeff_two (p q : ℝ) (r : Coordinates) :
    (crossTest p q r).2 2 = 0 := rfl

private theorem cross_base_test (p q : ℝ) (r t : Coordinates) :
    test r (testDerivative r 0 (testDerivative r 2 (crossTest p q r))) t -
      test r (testDerivative r 1 (testDerivative r 2 (crossTest p q r))) t =
    r 2 * (r 0 - r 1) * test r (crossTest p q r) t -
      r 2 * (q * r 0 + p * r 1) * test r oneTest t := by
  simp only [test, testSecond_eval, crossCoeff_zero, crossCoeff_one, crossCoeff_two,
    affineEval_one, mul_one]
  ring

private theorem cross_tilt_test {p q : ℝ} {r : Coordinates}
    (hΛ : rateSurface p q r = 0) (t : Coordinates) :
    test r (testDerivative r 1 (testDerivative r 0 (crossTest p q r))) t -
      p * test r (testDerivative r 1 (testDerivative r 2 (crossTest p q r))) t -
      q * test r (testDerivative r 0 (testDerivative r 2 (crossTest p q r))) t =
    p * q * r 2 * (r 0 - r 1) * test r oneTest t := by
  have h := congrArg (fun v : ℝ =>
    v * (affineEval (crossTest p q r) t + (p - q)) * exponential r t) hΛ
  simp only [zero_mul, rateSurface] at h
  simp only [test, testSecond_eval, crossCoeff_zero, crossCoeff_one, crossCoeff_two,
    affineEval_one, mul_one]
  linear_combination h

private theorem weighted_cancellation {p q : ℝ} {r : Coordinates}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : positive r) (hΛ : rateSurface p q r = 0) :
    moment r (g p q) (crossTest p q r) =
      -r 2 * (q * r 0 + p * r 1) * moment r (psi p q) oneTest := by
  let u := crossTest p q r
  let b := psiExponent p q
  let d (i j : Fin 3) := testDerivative r j (testDerivative r i u)
  let a := r 2 * (r 0 - r 1)
  let c := r 2 * (q * r 0 + p * r 1)
  let F (i : Fin 3) := mixed b 4 2 i
  let H (i j : Fin 3) := tiltMixed p q i j
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  let ha := shape_positive hp hq
  let hb := baseProfileBounds hp hq
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have iF0 := integrable_mixed_test ha hr hb h20 u
  have iF1 := integrable_mixed_test ha hr hb h21 u
  have iH01 := tiltMixed_integrable_test hp hq hr h01 u
  have iH21 := (tiltMixed_integrable_test hp hq hr h21 u).const_mul p
  have iH20 := (tiltMixed_integrable_test hp hq hr h20 u).const_mul q
  have iF : Integrable (fun t => (F 0 t - F 1 t) * test r u t) (orthantVolume 3) := by
    simpa only [F, sub_mul] using! iF0.sub iF1
  have iH : Integrable (fun t => (H 0 1 t - p * H 2 1 t - q * H 2 0 t) * test r u t)
      (orthantVolume 3) := by
    simpa only [H, sub_mul, mul_assoc] using! (iH01.sub iH21).sub iH20
  have hF : moment r (fun t => F 0 t - F 1 t) u =
      a * moment r (psi p q) u - c * moment r (psi p q) oneTest := by
    rw [moment_sub r u iF0 iF1]
    change moment r (mixed b 4 2 0) u - moment r (mixed b 4 2 1) u = _
    rw [mixed_ibp ha hr hb h20, mixed_ibp ha hr hb h21]
    change moment r (psi p q) (d 2 0) - moment r (psi p q) (d 2 1) = _
    have h₁ := integrable_profile_test ha hr hb (d 2 0)
    have h₂ := integrable_profile_test ha hr hb (d 2 1)
    calc
      _ = ∫ t, psi p q t * (test r (d 2 0) t - test r (d 2 1) t) ∂orthantVolume 3 := by
        simp_rw [moment, mul_sub]
        exact (integral_sub h₁ h₂).symm
      _ = ∫ t, a * (psi p q t * test r u t) - c * (psi p q t * test r oneTest t)
          ∂orthantVolume 3 := by
        apply integral_congr_ae
        apply Eventually.of_forall
        intro t
        simp only [d, u]
        rw [cross_base_test p q r t]
        ring
      _ = _ := by
        rw [integral_sub ((psi_integrable_test hp hq hr u).const_mul a)
          ((psi_integrable_test hp hq hr oneTest).const_mul c)]
        simp_rw [moment, integral_const_mul]
  have hH : moment r (fun t => H 0 1 t - p * H 2 1 t - q * H 2 0 t) u =
      p * q * a * moment r (tilt p q) oneTest := by
    have iH' : Integrable (fun t => (H 0 1 t - p * H 2 1 t) * test r u t)
        (orthantVolume 3) := by
      simpa only [H, sub_mul, mul_assoc] using! iH01.sub iH21
    rw [moment_sub r u iH' (by simpa only [H, mul_assoc] using iH20),
      moment_sub r u iH01 (by simpa only [H, mul_assoc] using iH21)]
    simp only [H, moment_mul, tiltMixed_ibp hp hq hr h01, tiltMixed_ibp hp hq hr h21,
      tiltMixed_ibp hp hq hr h20]
    let f := tilt p q
    have h₁ := tilt_integrable_test hp hq hr (d 0 1)
    have h₂ := tilt_integrable_test hp hq hr (d 2 1)
    have h₃ := tilt_integrable_test hp hq hr (d 2 0)
    change moment r f (d 0 1) - p * moment r f (d 2 1) - q * moment r f (d 2 0) = _
    calc
      _ = ∫ t, f t * (test r (d 0 1) t - p * test r (d 2 1) t - q * test r (d 2 0) t)
          ∂orthantVolume 3 := by
        have hc := integral_test_combo r (d 0 1) (d 2 1) (d 2 0) 1 (-p) (-q) h₁ h₂ h₃
        simpa only [one_mul, neg_mul, ← sub_eq_add_neg] using hc.symm
      _ = ∫ t, p * q * a * (f t * test r oneTest t) ∂orthantVolume 3 := by
        apply integral_congr_ae
        exact Eventually.of_forall fun t => by
          simp only [d, u]
          rw [cross_tilt_test hΛ t]
          unfold a
          ring
      _ = _ := by rw [integral_const_mul]; rfl
  have hg : moment r (g p q) u =
      moment r (fun t => F 0 t - F 1 t) u -
        (p * q)⁻¹ * moment r (fun t => H 0 1 t - p * H 2 1 t - q * H 2 0 t) u := by
    have h_eq : g p q = fun t => (F 0 t - F 1 t) -
        (p * q)⁻¹ * (H 0 1 t - p * H 2 1 t - q * H 2 0 t) := by
      funext t
      unfold g F H
      rw [div_eq_mul_inv, mul_comm _ ((p * q)⁻¹)]
    rw [h_eq, moment_sub r u iF (by simpa only [mul_assoc] using iH.const_mul ((p * q)⁻¹)),
      moment_mul]
  change moment r (g p q) u = -r 2 * (q * r 0 + p * r 1) * moment r (psi p q) oneTest
  rw [hg, hF, hH, tilt_moment hp hq hr]
  unfold c
  field_simp [hp0.ne', hq0.ne']
  ring

theorem rate_ratio {p q w : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hw : 0 < w) (hw' : w < 1) :
    let r := rate p q w
    w = p * r 1 / (q * r 0 + p * r 1) := by
  let r := rate p q w
  have hr := rate_positive hp hq hw hw'
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hden : 0 < q * r 0 + p * r 1 := add_pos (mul_pos hq0 (hr 0)) (mul_pos hp0 (hr 1))
  change w = p * r 1 / (q * r 0 + p * r 1)
  apply (eq_div_iff hden.ne').2
  have h0 : r 0 = p / (2 * w) := rfl
  have h1 : r 1 = q / (2 * (1 - w)) := rfl
  rw [h0, h1]
  field_simp [hw.ne', (sub_pos.mpr hw').ne']
  ring

private theorem psi_moment_pos {p q : ℝ} {r : Coordinates}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : positive r) :
    0 < moment r (psi p q) oneTest := by
  have hi := integrable_profile_test (shape_positive hp hq) hr (baseProfileBounds hp hq) oneTest
  let f : Coordinates → ℝ := fun t => psi p q t * test r oneTest t
  have hpos : ∀ᵐ t ∂orthantVolume 3, 0 < f t := by
    filter_upwards [ae_positive_orthant 3] with t ht
    have hψ : 0 < psi p q t := by
      rw [psi_eq_rho_mul ht]
      exact mul_pos (div_pos (Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (ht i) _)
        (pow_pos (W_pos ht) _)) (baseRatio_pos ht)
    exact mul_pos hψ (by rw [test_one]; exact Real.exp_pos _)
  change 0 < ∫ t, f t ∂orthantVolume 3
  rw [integral_pos_iff_support_of_nonneg_ae (hpos.mono fun _ ht => ht.le) hi]
  have hsupport : Function.support f =ᵐ[orthantVolume 3] (univ : Set Coordinates) := by
    filter_upwards [hpos] with t ht
    apply propext
    change t ∈ Function.support f ↔ t ∈ (univ : Set Coordinates)
    simp [Function.mem_support, ht.ne']
  rw [measure_congr hsupport]
  exact bot_lt_iff_ne_bot.mpr (mt Measure.measure_univ_eq_zero.mp orthantVolume_ne_zero)

/-- Lemma 2 (A.5), as an equality of actual expectations under the product gamma law. -/
theorem first_variation_identity {p q w : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hw : 0 < w) (hw' : w < 1) :
    linear p q w (correctionA p q) =
      -(1 / 2 : ℝ) * ∫ t, baseRatio t ∂normalizedLaw p q w := by
  let a := shape p q
  let r := rate p q w
  let u := crossTest p q r
  let K := gammaNormalizer a r
  let c := q * r 0 + p * r 1
  have ha := shape_positive hp hq
  have hr := rate_positive hp hq hw hw'
  have hc : 0 < c := add_pos (mul_pos (by linarith) (hr 0)) (mul_pos (by linarith) (hr 1))
  have hrate : r 2 = 1 / 2 := rfl
  have hρ (t : Coordinates) : gammaKernel a r t = rho p q t * exponential r t := by
    simp [a, gammaKernel, rho, profile, rhoExponent]
  have hF : (∫ t, baseRatio t ∂normalizedLaw p q w) = K * moment r (psi p q) oneTest := by
    rw [expectation_eq_orthant ha hr]
    change K * (∫ t, gammaKernel a r t * baseRatio t ∂orthantVolume 3) =
      K * moment r (psi p q) oneTest
    congr 1
    apply integral_congr_ae
    filter_upwards [ae_positive_orthant 3] with t ht
    rw [hρ, psi_eq_rho_mul ht, test_one]
    ring
  have hG : linear p q w (correctionA p q) = K * (moment r (g p q) u / c) := by
    unfold linear
    rw [expectation_eq_orthant ha hr]
    change K * (∫ t, gammaKernel a r t * (t 2 * (h t - w) * correctionA p q t)
      ∂orthantVolume 3) = _
    congr 1
    rw [div_eq_mul_inv, moment, ← integral_mul_const]
    apply integral_congr_ae
    filter_upwards [ae_positive_orthant 3] with t ht
    have hρ0 : 0 < rho p q t :=
      div_pos (Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (ht i) _) (pow_pos (W_pos ht) _)
    rw [hρ, correctionA_eq_differential ht, h_eq ht, test, affineEval_cross]
    have hwc : w = p * r 1 / c := rate_ratio hp hq hw hw'
    rw [hwc]
    field_simp [(ht 2).ne', hρ0.ne', (S_pos ht).ne', hc.ne']
    unfold c S
    ring
  rw [hG, hF, weighted_cancellation hp hq hr (normalized_rateSurface (p := p) (q := q) hw hw')]
  change K * (-r 2 * c * moment r (psi p q) oneTest / c) = _
  rw [hrate]
  field_simp [hc.ne']

theorem baseRatio_expectation_pos {p q w : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hw : 0 < w) (hw' : w < 1) :
    0 < ∫ t, baseRatio t ∂normalizedLaw p q w := by
  let r := rate p q w
  let a := shape p q
  have ha := shape_positive hp hq
  have hr := rate_positive hp hq hw hw'
  rw [expectation_eq_orthant ha hr]
  apply mul_pos (gammaNormalizer_pos ha hr)
  have hI : (∫ t, gammaKernel a r t * baseRatio t ∂orthantVolume 3) =
      moment r (psi p q) oneTest := by
    apply integral_congr_ae
    filter_upwards [ae_positive_orthant 3] with t ht
    rw [psi_eq_rho_mul ht, test_one]
    simp [a, gammaKernel, rho, profile, rhoExponent]
    ring
  rw [hI]
  exact psi_moment_pos hp hq hr

/-- A strictly negative linear coefficient for every normalized variance ratio. -/
theorem first_variation_negative {p q w : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hw : 0 < w) (hw' : w < 1) :
    linear p q w (correctionA p q) < 0 := by
  rw [first_variation_identity hp hq hw hw']
  exact mul_neg_of_neg_of_pos (by norm_num) (baseRatio_expectation_pos hp hq hw hw')

theorem linear_correctionA_integrable {p q w : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hw : 0 < w) (hw' : w < 1) :
    Integrable (fun t => t 2 * (h t - w) * correctionA p q t) (normalizedLaw p q w) := by
  by_contra H
  have hL := first_variation_negative hp hq hw hw'
  unfold linear at hL
  rw [integral_undef H] at hL
  exact (lt_irrefl 0) hL

/-- The improving step in this corollary may depend on the fixed ratio w. -/
theorem pointwise_improving_step {p q w : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hw : 0 < w) (hw' : w < 1) :
    ∃ ε : ℝ, 0 < ε ∧
      (∀ t, h t + ε * correctionA p q t ∈ Icc (0 : ℝ) 1) ∧
      2 * ε * linear p q w (correctionA p q) +
        ε ^ 2 * quadratic p q w (correctionA p q) < 0 := by
  let L := linear p q w (correctionA p q)
  let Q := quadratic p q w (correctionA p q)
  let ε := min (1 / (C p q + 1)) (-L / (|Q| + 1))
  have hL : L < 0 := first_variation_negative hp hq hw hw'
  have hC := C_pos hp hq
  have hQa : 0 < |Q| + 1 := by positivity
  have hε : 0 < ε := lt_min
    (div_pos zero_lt_one (by positivity)) (div_pos (neg_pos.mpr hL) hQa)
  have hεC : |ε| * C p q ≤ 1 := by
    rw [abs_of_pos hε]
    have h := (le_div_iff₀ (show 0 < C p q + 1 by positivity)).1
      (min_le_left (1 / (C p q + 1)) (-L / (|Q| + 1)))
    nlinarith
  have hεQ : ε * Q ≤ -L := by
    calc
      _ ≤ ε * (|Q| + 1) :=
        mul_le_mul_of_nonneg_left (by linarith [le_abs_self Q]) hε.le
      _ ≤ _ := (le_div_iff₀ hQa).1 (min_le_right (1 / (C p q + 1)) (-L / (|Q| + 1)))
  refine ⟨ε, hε, correctionA_weight_mem hp hq hεC, ?_⟩
  change 2 * ε * L + ε ^ 2 * Q < 0
  have hneg := mul_neg_of_pos_of_neg hε hL
  nlinarith [mul_le_mul_of_nonneg_left hεQ hε.le]

end
end GraybillDeal
