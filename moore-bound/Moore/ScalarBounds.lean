module

public import Moore.Counting
public import Mathlib.Tactic.FieldSimp

@[expose] public section

set_option backward.isDefEq.respectTransparency false


open scoped BigOperators

namespace Moore

/-- The shift isolates the factor (2x+1) in the inner eigenvalue estimates. -/
theorem shifted_cubic (r x : ℝ) :
    8 * cubic r x = 1 - (2 * x + 1) * (8 * r + 1 + (2 * x + 1) - (2 * x + 1)^2) := by
  unfold cubic
  ring

/-- The threshold used to count outer eigenvalues, with multiplicity. -/
def IsOuter (t x : ℝ) : Prop := 3 * t^2 / 2 ≤ x^2

noncomputable instance (t x : ℝ) : Decidable (IsOuter t x) :=
  inferInstanceAs (Decidable (3 * t^2 / 2 ≤ x^2))

private theorem abs_odd_part_le {r s x : ℝ} (hx : r ≤ x^2)
    (h : |cubic r x| ≤ s) : |x * (x^2 - 2 * r)| ≤ s + (x^2 - r) := by
  rw [show x * (x^2 - 2 * r) = cubic r x - (x^2 - r) by unfold cubic; ring]
  exact (abs_sub _ _).trans (add_le_add h (by rw [abs_of_nonneg (sub_nonneg.mpr hx)]))

/-- The cubic bound confines the spectrum to the interval of radius (2t). -/
theorem abs_lt_two_mul_of_abs_cubic_le {t s x : ℝ} (ht : 3 ≤ t) (hs : s ≤ t^2)
    (h : |cubic (t^2) x| ≤ s) : |x| < 2 * t := by
  by_contra! hx
  have hx2 : (2 * t)^2 ≤ x^2 := by
    rw [← sq_abs x]
    exact pow_le_pow_left₀ (by positivity) hx 2
  have hr : t^2 ≤ x^2 := by nlinarith [sq_nonneg t]
  have hd : 0 ≤ x^2 - 2 * t^2 := by nlinarith
  have hf : 6 ≤ |x| := by linarith
  have hu := abs_odd_part_le hr h
  rw [abs_mul, abs_of_nonneg hd] at hu
  have hlo : 6 * (x^2 - 2 * t^2) ≤ |x| * (x^2 - 2 * t^2) :=
    mul_le_mul_of_nonneg_right hf hd
  nlinarith [sq_nonneg (t - 3)]

private theorem abs_shift_mul_le {t s x : ℝ} (h : |cubic (t^2) x| ≤ s) :
    |(2 * x + 1) * (8 * t^2 + 1 + (2 * x + 1) - (2 * x + 1)^2)| ≤ 1 + 8 * s := by
  rw [show (2 * x + 1) * (8 * t^2 + 1 + (2 * x + 1) - (2 * x + 1)^2) =
      1 - 8 * cubic (t^2) x by linarith [shifted_cubic (t^2) x]]
  calc
    |1 - 8 * cubic (t^2) x| ≤ |(1 : ℝ)| + |8 * cubic (t^2) x| := abs_sub _ _
    _ ≤ 1 + 8 * s := by rw [abs_mul, abs_one, abs_of_nonneg (by norm_num : 0 ≤ (8 : ℝ))]
                        linarith

/-- The first inner estimate, used to put the shifted eigenvalue within (1/2) of zero. -/
theorem inner_abs_shift_le_coarse {t s x : ℝ} (ht : 3 ≤ t)
    (hinner : ¬ IsOuter t x) (h : |cubic (t^2) x| ≤ s) :
    |2 * x + 1| ≤ (1 + 8 * s) / t^2 := by
  have hx2 : x^2 < 3 * t^2 / 2 := lt_of_not_ge hinner
  have hx : |x| ≤ 3 * t / 2 :=
    abs_le_of_sq_le_sq (by nlinarith [sq_nonneg t]) (by positivity)
  have ht3 : 3 * t ≤ t^2 := by nlinarith [mul_nonneg (show 0 ≤ t by linarith) (show 0 ≤ t - 3 by linarith)]
  have hfactor : t^2 ≤ 8 * t^2 + 1 + (2 * x + 1) - (2 * x + 1)^2 := by
    nlinarith [le_abs_self x]
  have htpos : 0 < t^2 := by positivity
  have hprod := abs_shift_mul_le h
  rw [abs_mul, abs_of_nonneg (htpos.le.trans hfactor)] at hprod
  apply (le_div_iff₀ htpos).2
  exact (mul_le_mul_of_nonneg_left hfactor (abs_nonneg _)).trans hprod

/-- The sharp inner estimate once the coarse estimate is at most (1/2). -/
theorem inner_abs_shift_le {t s x : ℝ} (ht : 3 ≤ t)
    (hsmall : 1 + 8 * s ≤ t^2 / 2) (hinner : ¬ IsOuter t x)
    (h : |cubic (t^2) x| ≤ s) : |2 * x + 1| ≤ (s + 1/8) / t^2 := by
  have htpos : 0 < t^2 := by positivity
  have hy : |2 * x + 1| ≤ 1/2 :=
    (inner_abs_shift_le_coarse ht hinner h).trans ((div_le_iff₀ htpos).2 (by linarith))
  have hy2 : (2 * x + 1)^2 ≤ (1/2 : ℝ)^2 := by
    rw [← sq_abs (2 * x + 1)]
    exact pow_le_pow_left₀ (abs_nonneg _) hy 2
  have hfactor : 8 * t^2 ≤ 8 * t^2 + 1 + (2 * x + 1) - (2 * x + 1)^2 := by
    linarith [(abs_le.mp hy).1]
  have hprod := abs_shift_mul_le h
  rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 8 * t^2 + 1 + (2 * x + 1) - (2 * x + 1)^2)] at hprod
  have h := (mul_le_mul_of_nonneg_left hfactor (abs_nonneg (2 * x + 1))).trans hprod
  exact (le_div_iff₀ htpos).2 (by nlinarith only [h])

/-- The outer estimate places the square of an eigenvalue near (2t^2). -/
theorem outer_sq_close {t s x : ℝ} (ht : 3 ≤ t) (hs : s ≤ t^2)
    (houter : IsOuter t x) (h : |cubic (t^2) x| ≤ s) :
    |x^2 - 2 * t^2| < 2 * t := by
  have hx2 : 3 * t^2 / 2 ≤ x^2 := houter
  have hr : t^2 ≤ x^2 := by nlinarith [sq_nonneg t]
  have hx : 0 < |x| := by
    apply abs_pos.mpr
    intro he
    rw [he] at hr
    nlinarith
  have hu := abs_odd_part_le hr h
  rw [abs_mul] at hu
  have hbound : |x| * |x^2 - 2 * t^2| ≤ |x| * |x| := by
    calc
      _ ≤ s + (x^2 - t^2) := hu
      _ ≤ x^2 := by linarith
      _ = _ := by rw [← sq, sq_abs]
  exact (le_of_mul_le_mul_left hbound hx).trans_lt (abs_lt_two_mul_of_abs_cubic_le ht hs h)

theorem outer_sq_lower {t s x : ℝ} (ht : 3 ≤ t) (hs : s ≤ t^2)
    (houter : IsOuter t x) (h : |cubic (t^2) x| ≤ s) : 2 * t^2 - 2 * t ≤ x^2 := by
  linarith [(abs_lt.mp (outer_sq_close ht hs houter h)).1]

theorem outer_abs_shift_le {t s x : ℝ} (ht : 3 ≤ t) (hs : s ≤ t^2)
    (houter : IsOuter t x) (h : |cubic (t^2) x| ≤ s) :
    |2 * x + 1| ≤ 1 + 2 * Real.sqrt (2 * t^2 + 2 * t) := by
  have hx : |x| ≤ Real.sqrt (2 * t^2 + 2 * t) :=
    Real.abs_le_sqrt (by linarith [(abs_lt.mp (outer_sq_close ht hs houter h)).2])
  calc
    |2 * x + 1| ≤ |2 * x| + |(1 : ℝ)| := abs_add_le _ _
    _ ≤ _ := by rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_one]
                linarith

/-- The square-sum bound limits the number of outer eigenvalues. This form does not
require division by the size of the residual spectrum. -/
theorem outer_count_le {N : ℕ} {t s : ℝ} {eigenvalue : Fin N → ℝ}
    (ht : 3 ≤ t) (hs : s ≤ t^2)
    (h : ∀ i, |cubic (t^2) (eigenvalue i)| ≤ s)
    (hmoment : (∑ i, (eigenvalue i)^2) ≤ (N : ℝ) * (t^2 + 1)) :
    ((Finset.univ.filter fun i => IsOuter t (eigenvalue i)).card : ℝ) ≤
      (N : ℝ) * (1/2 + 1/t) := by
  let outer : Finset (Fin N) := Finset.univ.filter fun i => IsOuter t (eigenvalue i)
  let lower : ℝ := 2 * t^2 - 2 * t
  have hlower : 0 < lower := by dsimp [lower]; nlinarith [sq_nonneg (t - 3)]
  have hpositive : 0 < t := by linarith
  have hratio : (1/2 + 1/t) * lower = t^2 + t - 2 := by
    dsimp [lower]
    field_simp
    ring
  apply le_of_mul_le_mul_right _ hlower
  calc
    (outer.card : ℝ) * lower = ∑ _i ∈ outer, lower := by simp [nsmul_eq_mul]
    _ ≤ ∑ i ∈ outer, (eigenvalue i)^2 := by
      apply Finset.sum_le_sum
      intro i hi
      exact outer_sq_lower ht hs (Finset.mem_filter.mp hi).2 (h i)
    _ ≤ ∑ i, (eigenvalue i)^2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => sq_nonneg _
    _ ≤ (N : ℝ) * (t^2 + 1) := hmoment
    _ ≤ ((N : ℝ) * (1/2 + 1/t)) * lower := by
      rw [mul_assoc, hratio]
      exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)

end Moore
