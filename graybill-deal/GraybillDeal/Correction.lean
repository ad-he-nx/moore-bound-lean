module

public import GraybillDeal.Model
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section

set_option backward.isDefEq.respectTransparency false


/-! # The differential correction -/

open MeasureTheory Set Filter
open scoped BigOperators Topology Classical

namespace GraybillDeal

noncomputable section

def slice (t : Coordinates) (i : Fin 3) (u : ℝ) : Coordinates := Function.update t i u

@[simp] theorem slice_same (t : Coordinates) (i : Fin 3) (u : ℝ) : slice t i u i = u := by
  simp [slice]

theorem slice_other (t : Coordinates) {i j : Fin 3} (u : ℝ) (hij : j ≠ i) :
    slice t i u j = t j := by simp [slice, Function.update_of_ne hij]

@[simp] theorem slice_self (t : Coordinates) (i : Fin 3) : slice t i (t i) = t := by
  simp [slice]

theorem positive_slice {t : Coordinates} (ht : positive t) (i : Fin 3) {u : ℝ} (hu : 0 < u) :
    positive (slice t i u) := by
  intro j
  by_cases hji : j = i
  · simpa [hji] using hu
  · simpa [slice_other t u hji] using ht j

def faceSum (t : Coordinates) (i : Fin 3) : ℝ := ∑ j ∈ Finset.univ.erase i, t j

theorem W_slice (t : Coordinates) (i : Fin 3) (u : ℝ) :
    W (slice t i u) = u + faceSum t i := by
  unfold W faceSum
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), slice_same, add_comm]
  congr 1
  exact Finset.sum_congr rfl fun j hj => slice_other t u (Finset.ne_of_mem_erase hj)

theorem faceSum_pos {t : Coordinates} (ht : positive t) (i : Fin 3) : 0 < faceSum t i := by
  unfold faceSum
  refine Finset.sum_pos (fun j _ => ht j) ?_
  fin_cases i <;> decide

theorem measurable_slice (t : Coordinates) (i : Fin 3) : Measurable (slice t i) := by
  apply measurable_pi_lambda
  intro j
  by_cases hji : j = i
  · subst j
    simpa only [slice_same] using! (measurable_id : Measurable fun x : ℝ => x)
  · simpa only [slice_other t _ hji] using (measurable_const : Measurable fun _ : ℝ => t j)

def partialDeriv (i : Fin 3) (f : Coordinates → ℝ) (t : Coordinates) : ℝ :=
  deriv (fun u => f (slice t i u)) (t i)

def profile (b : Coordinates) (d : ℕ) (t : Coordinates) : ℝ :=
  (∏ i, (t i) ^ (b i)) / W t ^ d

def slope (b : Coordinates) (d : ℕ) (i : Fin 3) (t : Coordinates) : ℝ :=
  b i / t i - (d : ℝ) / W t

def first (b : Coordinates) (d : ℕ) (i : Fin 3) (t : Coordinates) : ℝ :=
  profile b d t * slope b d i t

def mixed (b : Coordinates) (d : ℕ) (i j : Fin 3) (t : Coordinates) : ℝ :=
  profile b d t * (slope b d i t * slope b d j t + (d : ℝ) / W t ^ 2)

theorem profile_slice (b : Coordinates) (d : ℕ) (t : Coordinates) (i : Fin 3) (u : ℝ) :
    profile b d (slice t i u) =
      (u ^ (b i)) * (∏ j ∈ Finset.univ.erase i, (t j) ^ (b j)) / (u + faceSum t i) ^ d := by
  unfold profile
  rw [W_slice, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), slice_same]
  congr 2
  exact Finset.prod_congr rfl fun j hj => by rw [slice_other t u (Finset.ne_of_mem_erase hj)]

theorem hasDerivAt_profile (b : Coordinates) (d : ℕ) (i : Fin 3)
    {t : Coordinates} (ht : positive t) :
    HasDerivAt (fun u => profile b d (slice t i u)) (first b d i t) (t i) := by
  let P := ∏ j ∈ Finset.univ.erase i, (t j) ^ (b j)
  have hnum := (Real.hasDerivAt_rpow_const (p := b i) (x := t i)
    (.inl (ht i).ne')).mul_const P
  have hden := ((hasDerivAt_id (t i)).add_const (faceSum t i)).pow d
  have hw : t i + faceSum t i = W t := by
    simpa only [slice_self] using (W_slice t i (t i)).symm
  have hd := hnum.div hden (by change (t i + faceSum t i) ^ d ≠ 0; rw [hw]; exact pow_ne_zero d (W_pos ht).ne')
  have hP : profile b d t = t i ^ (b i) * P / W t ^ d := by
    simpa only [slice_self, ← hw] using profile_slice b d t i (t i)
  have hpw : (t i) ^ (b i - 1) = (t i) ^ b i / t i := by
    rw [Real.rpow_sub (ht i), Real.rpow_one]
  rw [show (fun u => profile b d (slice t i u)) =
    (fun u => (u ^ (b i)) * P / (u + faceSum t i) ^ d) from funext (profile_slice b d t i)]
  have hvalue : first b d i t =
      ((b i * (t i) ^ (b i - 1) * P) * (t i + faceSum t i) ^ d -
        (t i) ^ (b i) * P * ((d : ℝ) * (t i + faceSum t i) ^ (d - 1) * 1)) /
      ((t i + faceSum t i) ^ d) ^ 2 := by
    rw [hw, hpw]
    simp only [first, slope, hP]
    have hW := W_pos ht
    cases d with
    | zero =>
      simp
      ring
    | succ d =>
      simp only [Nat.cast_succ, Nat.succ_sub_one, pow_succ, mul_one]
      field_simp [(ht i).ne', hW.ne']
  rw [hvalue]
  exact hd

theorem partial_profile (b : Coordinates) (d : ℕ) (i : Fin 3)
    {t : Coordinates} (ht : positive t) : partialDeriv i (profile b d) t = first b d i t :=
  (hasDerivAt_profile b d i ht).deriv

theorem hasDerivAt_first (b : Coordinates) (d : ℕ) {i j : Fin 3} (hij : i ≠ j)
    {t : Coordinates} (ht : positive t) :
    HasDerivAt (fun u => first b d j (slice t i u)) (mixed b d i j t) (t i) := by
  have hw : t i + faceSum t i = W t := by
    simpa only [slice_self] using (W_slice t i (t i)).symm
  have hs : HasDerivAt (fun u => slope b d j (slice t i u)) ((d : ℝ) / W t ^ 2) (t i) := by
    have hh := ((hasDerivAt_const (t i) (d : ℝ)).div
      ((hasDerivAt_id (t i)).add_const (faceSum t i))
      (by change t i + faceSum t i ≠ 0; rw [hw]; exact (W_pos ht).ne')).const_sub (b j / t j)
    simp only [id_eq, hw, zero_mul, mul_one, zero_sub, neg_div, neg_neg] at hh
    simpa [slope, W_slice, slice_other t _ hij.symm] using hh
  have hD := (hasDerivAt_profile b d i ht).mul hs
  convert hD using 1 <;> try rfl
  simp only [first, mixed, slice_self]
  ring

theorem partial_partial_profile (b : Coordinates) (d : ℕ) {i j : Fin 3} (hij : i ≠ j)
    {t : Coordinates} (ht : positive t) :
    partialDeriv i (partialDeriv j (profile b d)) t = mixed b d i j t := by
  apply HasDerivAt.deriv
  apply (hasDerivAt_first b d hij ht).congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds (ht i)] with u hu
  exact partial_profile b d j (positive_slice ht i hu)

def rhoExponent (p q : ℝ) : Coordinates := fun i => shape p q i - 1

def psiExponent (p q : ℝ) : Coordinates := fun i => rhoExponent p q i + 2

def shiftExponent (b : Coordinates) (k : Fin 3) : Coordinates :=
  fun i => b i + if i = k then 1 else 0

def rho (p q : ℝ) := profile (rhoExponent p q) 0

def psi (p q : ℝ) := profile (psiExponent p q) 4

def scaledProfile (b : Coordinates) (k : Fin 3) := profile (shiftExponent b k) 5

def baseRatio (t : Coordinates) : ℝ := t 0 ^ 2 * t 1 ^ 2 * t 2 ^ 2 / W t ^ 4

def a0 (t : Coordinates) : ℝ := t 0 * t 1 / W t ^ 2

theorem profile_shift (b : Coordinates) (d : ℕ) (k : Fin 3) {t : Coordinates}
    (ht : positive t) :
    profile (shiftExponent b k) (d + 1) t = (t k / W t) * profile b d t := by
  unfold profile shiftExponent
  simp_rw [Real.rpow_add (ht _)]
  rw [Finset.prod_mul_distrib]
  have hp : (∏ i : Fin 3, t i ^ (if i = k then (1 : ℝ) else 0)) = t k := by
    rw [Finset.prod_eq_single k]
    · simp
    · intro i _ hik
      simp [hik]
    · simp
  rw [hp, pow_succ]
  field_simp [(W_pos ht).ne']

theorem psi_eq_rho_mul {p q : ℝ} {t : Coordinates} (ht : positive t) :
    psi p q t = rho p q t * baseRatio t := by
  unfold psi rho profile psiExponent baseRatio
  simp_rw [Real.rpow_add (ht _), Real.rpow_two]
  rw [Finset.prod_mul_distrib]
  norm_num [Fin.prod_univ_three]
  ring

/-- Tψ as a linear combination of the three profiles. -/
def tilt (p q : ℝ) (t : Coordinates) : ℝ :=
  2 * (q - p) * psi p q t - 4 * q * scaledProfile (psiExponent p q) 0 t +
    4 * p * scaledProfile (psiExponent p q) 1 t

def tiltMixed (p q : ℝ) (i j : Fin 3) (t : Coordinates) : ℝ :=
  2 * (q - p) * mixed (psiExponent p q) 4 i j t -
    4 * q * mixed (shiftExponent (psiExponent p q) 0) 5 i j t +
    4 * p * mixed (shiftExponent (psiExponent p q) 1) 5 i j t

def T (p q : ℝ) (f : Coordinates → ℝ) (t : Coordinates) : ℝ :=
  q * partialDeriv 0 (fun u => u 0 * f u) t - p * partialDeriv 1 (fun u => u 1 * f u) t

def B (p q : ℝ) (f : Coordinates → ℝ) (t : Coordinates) : ℝ :=
  partialDeriv 0 (partialDeriv 1 f) t - p * partialDeriv 2 (partialDeriv 1 f) t -
    q * partialDeriv 2 (partialDeriv 0 f) t

def g (p q : ℝ) (t : Coordinates) : ℝ :=
  mixed (psiExponent p q) 4 2 0 t - mixed (psiExponent p q) 4 2 1 t -
    (tiltMixed p q 0 1 t - p * tiltMixed p q 2 1 t -
      q * tiltMixed p q 2 0 t) / (p * q)

theorem partial_mul_coordinate (b : Coordinates) (d : ℕ) (i : Fin 3)
    {t : Coordinates} (ht : positive t) :
    partialDeriv i (fun u => u i * profile b d u) t =
      profile b d t + t i * first b d i t := by
  unfold partialDeriv
  simp only [slice_same]
  simpa only [id_eq, slice_self, one_mul] using!
    ((hasDerivAt_id (t i)).mul (hasDerivAt_profile b d i ht)).deriv

theorem tilt_eq_T {p q : ℝ} {t : Coordinates} (ht : positive t) :
    tilt p q t = T p q (psi p q) t := by
  unfold tilt T
  simp only [psi, partial_mul_coordinate _ _ _ ht, scaledProfile, profile_shift _ 4 _ ht,
    first, slope, psiExponent, rhoExponent, shape, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [(ht 0).ne', (ht 1).ne', (W_pos ht).ne']
  ring

theorem tiltMixed_eq_partial_partial {p q : ℝ} {i j : Fin 3} (hij : i ≠ j)
    {t : Coordinates} (ht : positive t) :
    partialDeriv i (partialDeriv j (T p q (psi p q))) t = tiltMixed p q i j t := by
  let b := psiExponent p q
  let f (u : Coordinates) := 2 * (q - p) * first b 4 j u -
    4 * q * first (shiftExponent b 0) 5 j u + 4 * p * first (shiftExponent b 1) 5 j u
  have hF : ∀ u, positive u → partialDeriv j (T p q (psi p q)) u = f u := by
    intro u hu
    apply HasDerivAt.deriv
    have hd := (((hasDerivAt_profile b 4 j hu).const_mul (2 * (q - p))).sub
      ((hasDerivAt_profile (shiftExponent b 0) 5 j hu).const_mul (4 * q))).add
      ((hasDerivAt_profile (shiftExponent b 1) 5 j hu).const_mul (4 * p))
    apply hd.congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds (hu j)] with v hv
    exact (tilt_eq_T (p := p) (q := q) (positive_slice hu j hv)).symm
  apply HasDerivAt.deriv
  have hd := (((hasDerivAt_first b 4 hij ht).const_mul (2 * (q - p))).sub
    ((hasDerivAt_first (shiftExponent b 0) 5 hij ht).const_mul (4 * q))).add
    ((hasDerivAt_first (shiftExponent b 1) 5 hij ht).const_mul (4 * p))
  apply hd.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds (ht i)] with v hv
  exact hF _ (positive_slice ht i hv)

/-- Equality to the differential expression in (A.1) on the positive orthant. -/
theorem g_eq_differential {p q : ℝ} {t : Coordinates} (ht : positive t) :
    g p q t = partialDeriv 2 (fun u => partialDeriv 0 (psi p q) u - partialDeriv 1 (psi p q) u) t -
      B p q (T p q (psi p q)) t / (p * q) := by
  have hh : partialDeriv 2 (fun u => partialDeriv 0 (psi p q) u - partialDeriv 1 (psi p q) u) t =
      mixed (psiExponent p q) 4 2 0 t - mixed (psiExponent p q) 4 2 1 t := by
    apply HasDerivAt.deriv
    apply ((hasDerivAt_first _ 4 (by decide : (2 : Fin 3) ≠ 0) ht).sub
      (hasDerivAt_first _ 4 (by decide : (2 : Fin 3) ≠ 1) ht)).congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds (ht 2)] with v hv
    rw [show partialDeriv 0 (psi p q) (slice t 2 v) = _ from
        partial_profile _ _ _ (positive_slice ht 2 hv),
      show partialDeriv 1 (psi p q) (slice t 2 v) = _ from
        partial_profile _ _ _ (positive_slice ht 2 hv)]
    rfl
  simp only [g, B, hh, tiltMixed_eq_partial_partial (by decide : (0 : Fin 3) ≠ 1) ht,
    tiltMixed_eq_partial_partial (by decide : (2 : Fin 3) ≠ 1) ht,
    tiltMixed_eq_partial_partial (by decide : (2 : Fin 3) ≠ 0) ht]

/-- The mixed-derivative multiplier with the powers already canceled. -/
def mixedFactor (b : Coordinates) (d : ℕ) (i j : Fin 3) (t : Coordinates) : ℝ :=
  slope b d i t * slope b d j t + (d : ℝ) / W t ^ 2

def tiltFactor (p q : ℝ) (i j : Fin 3) (t : Coordinates) : ℝ :=
  2 * (q - p) * mixedFactor (psiExponent p q) 4 i j t -
    4 * q * (t 0 / W t) * mixedFactor (shiftExponent (psiExponent p q) 0) 5 i j t +
    4 * p * (t 1 / W t) * mixedFactor (shiftExponent (psiExponent p q) 1) 5 i j t

def gFactor (p q : ℝ) (t : Coordinates) : ℝ :=
  mixedFactor (psiExponent p q) 4 2 0 t - mixedFactor (psiExponent p q) 4 2 1 t -
    (tiltFactor p q 0 1 t - p * tiltFactor p q 2 1 t -
      q * tiltFactor p q 2 0 t) / (p * q)

theorem g_eq_psi_mul {p q : ℝ} {t : Coordinates} (ht : positive t) :
    g p q t = psi p q t * gFactor p q t := by
  unfold g gFactor tiltMixed tiltFactor mixed mixedFactor
  simp only [profile_shift _ 4 _ ht, psi]
  ring

/-- A factored rational form of (A.1), extended by zero off the positive orthant. -/
def correctionA (p q : ℝ) (t : Coordinates) : ℝ :=
  if t ∈ positiveOrthant then S t / t 2 * baseRatio t * gFactor p q t else 0

theorem correctionA_eq_differential {p q : ℝ} {t : Coordinates} (ht : positive t) :
    correctionA p q t = S t * g p q t / (t 2 * rho p q t) := by
  have hρ : 0 < rho p q t := by
    unfold rho profile
    exact div_pos (Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (ht i) _) (by simp)
  rw [correctionA, if_pos (show t ∈ positiveOrthant from ht), g_eq_psi_mul ht, psi_eq_rho_mul ht]
  field_simp [(ht 2).ne', hρ.ne']

@[fun_prop] theorem measurable_correctionA (p q : ℝ) : Measurable (correctionA p q) := by
  unfold correctionA
  apply Measurable.ite measurableSet_positiveOrthant
  · unfold baseRatio gFactor tiltFactor mixedFactor slope
    fun_prop (disch := assumption)
  · exact measurable_const

def C0 (p q : ℝ) : ℝ := (p + q + 8) ^ 2 + 5

def C (p q : ℝ) : ℝ := C0 p q * (1 + 6 * (p + q) * (1 + p + q) / (p * q))

theorem C_pos {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) : 0 < C p q := by
  have hp' : 0 < p := by linarith
  have hq' : 0 < q := by linarith
  unfold C C0
  positivity

theorem abs_slope_le {t b : Coordinates} {d : ℕ} {M : ℝ}
    (ht : positive t) (hb : ∀ i, 0 ≤ b i ∧ b i + d ≤ M) (k : Fin 3) :
    |slope b d k t| ≤ M / t k := by
  have hd' : (d : ℝ) / W t ≤ (d : ℝ) / t k :=
    div_le_div_of_nonneg_left (by positivity) (ht k) (coordinate_le_W ht k)
  calc
    |slope b d k t| ≤ b k / t k + (d : ℝ) / W t := by
      unfold slope
      simpa [abs_of_nonneg (div_nonneg (hb k).1 (ht k).le),
        abs_of_nonneg (div_nonneg (Nat.cast_nonneg d) (W_pos ht).le)] using
        (abs_sub_le (b k / t k) 0 ((d : ℝ) / W t))
    _ ≤ M / t k := by
      calc
        _ ≤ b k / t k + (d : ℝ) / t k := add_le_add le_rfl hd'
        _ = (b k + (d : ℝ)) / t k := (add_div _ _ _).symm
        _ ≤ _ := div_le_div_of_nonneg_right (hb k).2 (ht k).le

theorem abs_mixedFactor_le {t b : Coordinates} {d : ℕ} {M : ℝ}
    (ht : positive t) (hd : d ≤ 5) (hb : ∀ i, 0 ≤ b i ∧ b i + d ≤ M)
    (i j : Fin 3) :
    |mixedFactor b d i j t| ≤ (M ^ 2 + 5) / (t i * t j) := by
  have hw := W_pos ht
  have hM : 0 ≤ M := le_trans (add_nonneg (hb i).1 (Nat.cast_nonneg d)) (hb i).2
  have hsl := abs_slope_le ht hb
  unfold mixedFactor
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (d : ℝ) / W t ^ 2)]
  have hp := mul_le_mul (hsl i) (hsl j) (abs_nonneg _) (div_nonneg hM (ht i).le)
  have hwprod : t i * t j ≤ W t ^ 2 := by
    simpa [pow_two] using mul_le_mul (coordinate_le_W ht i) (coordinate_le_W ht j)
      (ht j).le hw.le
  have hd'' : (d : ℝ) / W t ^ 2 ≤ 5 / (t i * t j) := by
    have hdc : (d : ℝ) ≤ 5 := by exact_mod_cast hd
    apply (div_le_div_of_nonneg_right hdc (sq_nonneg (W t))).trans
    exact div_le_div_of_nonneg_left (by norm_num) (mul_pos (ht i) (ht j)) hwprod
  have hh := add_le_add hp hd''
  rwa [div_mul_div_comm, ← pow_two, ← add_div] at hh

theorem psiExponent_bounds {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (i : Fin 3) :
    0 ≤ psiExponent p q i ∧ psiExponent p q i + 5 + 1 ≤ p + q + 8 := by
  fin_cases i <;> simp [psiExponent, rhoExponent, shape] <;> constructor <;> linarith

private theorem mixedFactor_base_bound {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {t : Coordinates} (ht : positive t) (i j : Fin 3) :
    |mixedFactor (psiExponent p q) 4 i j t| ≤ C0 p q / (t i * t j) := by
  apply abs_mixedFactor_le ht (by decide) _ i j
  intro k
  obtain ⟨h₁, h₂⟩ := psiExponent_bounds hp hq k
  exact ⟨h₁, by push_cast; linarith⟩

private theorem mixedFactor_shift_bound {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {t : Coordinates} (ht : positive t) (k i j : Fin 3) :
    |mixedFactor (shiftExponent (psiExponent p q) k) 5 i j t| ≤ C0 p q / (t i * t j) := by
  apply abs_mixedFactor_le ht (by decide) _ i j
  intro l
  obtain ⟨h₁, h₂⟩ := psiExponent_bounds hp hq l
  unfold shiftExponent
  split_ifs <;> push_cast <;> constructor <;> linarith

private theorem tiltFactor_bound {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {t : Coordinates} (ht : positive t) (i j : Fin 3) :
    |tiltFactor p q i j t| ≤ 6 * (p + q) * (C0 p q / (t i * t j)) := by
  have hp' : 0 < p := by linarith
  have hq' : 0 < q := by linarith
  let D := C0 p q / (t i * t j)
  have hD : 0 ≤ D := div_nonneg (by unfold C0; positivity) (mul_nonneg (ht i).le (ht j).le)
  have hratio (k : Fin 3) : |t k / W t| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg (ht k).le (W_pos ht).le)]
    exact (div_le_one (W_pos ht)).2 (coordinate_le_W ht k)
  have hdiff : |q - p| ≤ p + q := abs_le.2 ⟨by linarith, by linarith⟩
  let A := 2 * (q - p) * mixedFactor (psiExponent p q) 4 i j t
  let E := 4 * q * (t 0 / W t) * mixedFactor (shiftExponent (psiExponent p q) 0) 5 i j t
  let F := 4 * p * (t 1 / W t) * mixedFactor (shiftExponent (psiExponent p q) 1) 5 i j t
  have hA : |A| ≤ 2 * (p + q) * D := by
    unfold A
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hdiff (by norm_num))
      (mixedFactor_base_bound hp hq ht i j) (abs_nonneg _) (by positivity)
  have hE : |E| ≤ 4 * q * D := by
    unfold E
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 * q)]
    simpa using mul_le_mul (mul_le_mul_of_nonneg_left (hratio 0) (by positivity : 0 ≤ 4 * q))
      (mixedFactor_shift_bound hp hq ht 0 i j) (abs_nonneg _) (by positivity)
  have hF : |F| ≤ 4 * p * D := by
    unfold F
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 * p)]
    simpa using mul_le_mul (mul_le_mul_of_nonneg_left (hratio 1) (by positivity : 0 ≤ 4 * p))
      (mixedFactor_shift_bound hp hq ht 1 i j) (abs_nonneg _) (by positivity)
  change |A - E + F| ≤ 6 * (p + q) * D
  calc
    |A - E + F| ≤ |A| + |E| + |F| :=
      (abs_add_le _ _).trans (add_le_add (by simpa using abs_sub_le A 0 E) le_rfl)
    _ ≤ 2 * (p + q) * D + 4 * q * D + 4 * p * D := by gcongr
    _ = _ := by ring

theorem abs_gFactor_le {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {t : Coordinates} (ht : positive t) :
    |gFactor p q t| ≤ C p q *
      (1 / (t 2 * t 0) + 1 / (t 2 * t 1) + 1 / (t 0 * t 1)) := by
  let A := 1 / (t 2 * t 0)
  let E := 1 / (t 2 * t 1)
  let F := 1 / (t 0 * t 1)
  let K := 6 * (p + q) * C0 p q
  have hp' : 0 < p := by linarith
  have hq' : 0 < q := by linarith
  have hA : 0 ≤ A := div_nonneg zero_le_one (mul_nonneg (ht 2).le (ht 0).le)
  have hE : 0 ≤ E := div_nonneg zero_le_one (mul_nonneg (ht 2).le (ht 1).le)
  have hF : 0 ≤ F := div_nonneg zero_le_one (mul_nonneg (ht 0).le (ht 1).le)
  have hK : 0 ≤ K := by unfold K C0; positivity
  have hbase₁ : |mixedFactor (psiExponent p q) 4 2 0 t| ≤ C0 p q * A := by
    simpa [A, div_eq_mul_inv, mul_assoc] using mixedFactor_base_bound hp hq ht 2 0
  have hbase₂ : |mixedFactor (psiExponent p q) 4 2 1 t| ≤ C0 p q * E := by
    simpa [E, div_eq_mul_inv, mul_assoc] using mixedFactor_base_bound hp hq ht 2 1
  have htilt₁ : |tiltFactor p q 0 1 t| ≤ K * F := by
    simpa [K, F, div_eq_mul_inv, mul_assoc] using tiltFactor_bound hp hq ht 0 1
  have htilt₂ : |p * tiltFactor p q 2 1 t| ≤ p * (K * E) := by
    rw [abs_mul, abs_of_nonneg hp'.le]
    apply mul_le_mul_of_nonneg_left _ hp'.le
    simpa [K, E, div_eq_mul_inv, mul_assoc] using tiltFactor_bound hp hq ht 2 1
  have htilt₃ : |q * tiltFactor p q 2 0 t| ≤ q * (K * A) := by
    rw [abs_mul, abs_of_nonneg hq'.le]
    apply mul_le_mul_of_nonneg_left _ hq'.le
    simpa [K, A, div_eq_mul_inv, mul_assoc] using tiltFactor_bound hp hq ht 2 0
  have hsub (a b : ℝ) : |a - b| ≤ |a| + |b| := by simpa using abs_sub_le a 0 b
  have hTilt : |tiltFactor p q 0 1 t - p * tiltFactor p q 2 1 t -
      q * tiltFactor p q 2 0 t| ≤ K * F + p * (K * E) + q * (K * A) := by
    calc
      _ ≤ |tiltFactor p q 0 1 t - p * tiltFactor p q 2 1 t| +
        |q * tiltFactor p q 2 0 t| := hsub _ _
      _ ≤ _ := add_le_add
        ((hsub (tiltFactor p q 0 1 t) (p * tiltFactor p q 2 1 t)).trans
          (add_le_add htilt₁ htilt₂)) htilt₃
  unfold gFactor
  calc
    _ ≤ |mixedFactor (psiExponent p q) 4 2 0 t| +
        |mixedFactor (psiExponent p q) 4 2 1 t| +
        |(tiltFactor p q 0 1 t - p * tiltFactor p q 2 1 t -
          q * tiltFactor p q 2 0 t) / (p * q)| :=
      (hsub _ _).trans (add_le_add (hsub _ _) le_rfl)
    _ ≤ C0 p q * (A + E) + (K * F + p * (K * E) + q * (K * A)) / (p * q) := by
      rw [abs_div, abs_of_nonneg (mul_nonneg hp'.le hq'.le), mul_add]
      exact add_le_add (add_le_add hbase₁ hbase₂) (div_le_div_of_nonneg_right hTilt (by positivity))
    _ ≤ C0 p q * (A + E + F) + K * (1 + p + q) * (A + E + F) / (p * q) := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left (by linarith) (by unfold C0; positivity)
      · apply div_le_div_of_nonneg_right _ (by positivity)
        have h₁ := mul_le_mul_of_nonneg_left (show F ≤ A + E + F by linarith) hK
        have h₂ := mul_le_mul_of_nonneg_left (show E ≤ A + E + F by linarith)
          (mul_nonneg hp'.le hK)
        have h₃ := mul_le_mul_of_nonneg_left (show A ≤ A + E + F by linarith)
          (mul_nonneg hq'.le hK)
        nlinarith only [h₁, h₂, h₃]
    _ = _ := by unfold C K; ring

theorem a0_le_weight {t : Coordinates} (ht : positive t) : a0 t ≤ h t * (1 - h t) := by
  have hs := S_pos ht
  have hsw : S t ≤ W t := by rw [W_eq]; unfold S; linarith [ht 2]
  rw [h_eq ht]
  have heq : t 0 / S t * (1 - t 0 / S t) = t 0 * t 1 / S t ^ 2 := by
    field_simp [hs.ne']
    unfold S
    ring
  rw [heq]
  exact div_le_div_of_nonneg_left (mul_nonneg (ht 0).le (ht 1).le) (by positivity)
    (pow_le_pow_left₀ hs.le hsw 2)

/-- The pointwise bounds of Lemma 3 on the positive orthant. -/
theorem correctionA_bounds {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {t : Coordinates} (ht : positive t) :
    |correctionA p q t| ≤ C p q * (S t * t 0 * t 1 / W t ^ 3) ∧
    |correctionA p q t| ≤ C p q * a0 t ∧
    |correctionA p q t| ≤ C p q * (h t * (1 - h t)) := by
  have hw := W_pos ht
  have hs := S_pos ht
  have hsw : S t ≤ W t := by rw [W_eq]; unfold S; linarith [ht 2]
  have hc := (C_pos hp hq).le
  have hr : 0 ≤ S t / t 2 * baseRatio t := by
    unfold baseRatio
    exact mul_nonneg (div_nonneg hs.le (ht 2).le) (by positivity)
  have h1 : |correctionA p q t| ≤ C p q * (S t * t 0 * t 1 / W t ^ 3) := by
    rw [correctionA, if_pos (show t ∈ positiveOrthant from ht), abs_mul, abs_of_nonneg hr]
    refine (mul_le_mul_of_nonneg_left (abs_gFactor_le hp hq ht) hr).trans_eq ?_
    unfold baseRatio
    field_simp [(ht 0).ne', (ht 1).ne', (ht 2).ne', hw.ne']
    rw [W_eq]
    ring
  have h2 : S t * t 0 * t 1 / W t ^ 3 ≤ a0 t := by
    have hx : S t / W t ≤ 1 := (div_le_one hw).2 hsw
    have h0 : 0 ≤ a0 t := div_nonneg (mul_nonneg (ht 0).le (ht 1).le) (sq_nonneg _)
    calc
      _ = S t / W t * a0 t := by unfold a0; field_simp [hw.ne']
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right hx h0
  exact ⟨h1, h1.trans (mul_le_mul_of_nonneg_left h2 hc),
    h1.trans (mul_le_mul_of_nonneg_left (h2.trans (a0_le_weight ht)) hc)⟩

theorem abs_correctionA_le {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (t : Coordinates) :
    |correctionA p q t| ≤ C p q * (h t * (1 - h t)) := by
  by_cases ht : t ∈ positiveOrthant
  · exact (correctionA_bounds hp hq ht).2.2
  · rw [correctionA, if_neg ht, abs_zero]
    obtain ⟨hl, hu⟩ := h_mem t
    exact mul_nonneg (C_pos hp hq).le (mul_nonneg hl (sub_nonneg.mpr hu))

theorem correctionA_degreeZero (p q : ℝ) : DegreeZero (correctionA p q) := by
  intro c hc t
  have hpos : (c • t) ∈ positiveOrthant ↔ t ∈ positiveOrthant := by
    change (∀ i, 0 < c * t i) ↔ ∀ i, 0 < t i
    simp [mul_pos_iff_of_pos_left hc]
  have hW : W (c • t) = c * W t := by simp [W, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  have hS : S (c • t) = c * S t := by simp [S, Pi.smul_apply, smul_eq_mul, mul_add]
  rw [correctionA, correctionA, if_congr hpos rfl rfl]
  split_ifs with ht
  · have hW' := (W_pos ht).ne'
    have hsl (b : Coordinates) (d : ℕ) (i : Fin 3) :
        slope b d i (c • t) = slope b d i t / c := by
      simp only [slope, hW, Pi.smul_apply, smul_eq_mul]
      field_simp [hc.ne', hW', (ht i).ne']
    have hmf (b : Coordinates) (d : ℕ) (i j : Fin 3) :
        mixedFactor b d i j (c • t) = mixedFactor b d i j t / c ^ 2 := by
      simp only [mixedFactor, hsl, hW]
      field_simp [hc.ne', hW']
    simp only [gFactor, tiltFactor, hmf, hS, baseRatio, hW, Pi.smul_apply, smul_eq_mul]
    field_simp [hc.ne', hW', (ht 2).ne']
  · rfl

theorem weight_mem_of_abs_bound {a : Correction} {ε K : ℝ} {t : Coordinates}
    (ha : |a t| ≤ K * (h t * (1 - h t))) (he : |ε| * K ≤ 1) :
    h t + ε * a t ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨hl, hu⟩ := h_mem t
  have hprod : 0 ≤ h t * (1 - h t) := mul_nonneg hl (sub_nonneg.mpr hu)
  have hb : |ε * a t| ≤ h t * (1 - h t) := by
    rw [abs_mul]
    calc
      _ ≤ |ε| * (K * (h t * (1 - h t))) := mul_le_mul_of_nonneg_left ha (abs_nonneg _)
      _ = (|ε| * K) * (h t * (1 - h t)) := by ring
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right he hprod
  obtain ⟨hlo, hup⟩ := abs_le.mp hb
  constructor <;> nlinarith [sq_nonneg (h t), sq_nonneg (1 - h t)]

theorem correctionA_weight_mem {p q ε : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (he : |ε| * C p q ≤ 1) (t : Coordinates) :
    h t + ε * correctionA p q t ∈ Icc (0 : ℝ) 1 :=
  weight_mem_of_abs_bound (abs_correctionA_le hp hq t) he

end
end GraybillDeal
