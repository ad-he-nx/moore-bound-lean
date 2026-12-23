module

public import Moore.ScalarBounds
public import Moore.Spectrum
public import Mathlib.Algebra.Ring.Int.Parity
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FieldSimp

@[expose] public section

set_option backward.isDefEq.respectTransparency false


open scoped BigOperators
open Matrix

namespace Moore

/-- Reducing the shifted integer matrix modulo two gives the identity. -/
theorem odd_det_one_add_two_smul {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℤ) : Odd (Matrix.det (1 + (2 : ℤ) • A)) := by
  let M : Matrix V V ℤ := 1 + (2 : ℤ) • A
  have hmap : M.map (fun x : ℤ => (x : ZMod 2)) = 1 := by
    ext i j
    rw [Matrix.map_apply]
    change (((1 : Matrix V V ℤ) i j + 2 * A i j : ℤ) : ZMod 2) =
      (1 : Matrix V V (ZMod 2)) i j
    push_cast
    simp [Matrix.one_apply, CharTwo.two_eq_zero]
  have h : (M.det : ZMod 2) = (1 : ℤ) := by
    rw [Int.cast_det, hmap, Matrix.det_one]
    norm_num
  change Odd M.det
  apply Int.odd_iff.mpr
  have hmod := (ZMod.intCast_eq_intCast_iff' M.det 1 2).mp h
  simpa using hmod

/-- The same shifted determinant over the reals has absolute value at least one. -/
theorem one_le_abs_shifted_adj_det {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    1 ≤ |Matrix.det (1 + (2 : ℝ) • G.adjMatrix ℝ)| := by
  let M : Matrix V V ℤ := 1 + (2 : ℤ) • G.adjMatrix ℤ
  have hmap : M.map (fun x : ℤ => (x : ℝ)) = 1 + (2 : ℝ) • G.adjMatrix ℝ := by
    ext i j
    rw [Matrix.map_apply]
    change (((1 : Matrix V V ℤ) i j + 2 * G.adjMatrix ℤ i j : ℤ) : ℝ) =
      (1 : Matrix V V ℝ) i j + 2 * G.adjMatrix ℝ i j
    push_cast
    by_cases hij : i = j <;> by_cases hadj : G.Adj i j <;>
      simp [Matrix.one_apply, hij, SimpleGraph.adjMatrix_apply, hadj]
  have hcast : (M.det : ℝ) = Matrix.det (1 + (2 : ℝ) • G.adjMatrix ℝ) := by
    rw [Int.cast_det, hmap]
  have hne : M.det ≠ 0 := by
    have h := odd_det_one_add_two_smul (G.adjMatrix ℤ)
    change Odd M.det at h
    intro hz
    rw [hz] at h
    exact Int.not_odd_zero h
  rw [← hcast]
  exact_mod_cast Int.one_le_abs hne

/-- The logarithmic determinant bound from a partition of the shifted eigenvalues.
The hypothesis `1 ≤ |determinant|` also proves that every factor is nonzero. -/
theorem log_abs_det_le_of_factors {N : ℕ} {m determinant a b η : ℝ}
    (f : Fin N → ℝ) (outer : Finset (Fin N))
    (hm : 0 < m) (ha : 0 < a) (hab : a ≤ b)
    (hdet : determinant = m * ∏ i, f i) (hunit : 1 ≤ |determinant|)
    (hinner : ∀ i ∉ outer, |f i| ≤ a) (houter : ∀ i ∈ outer, |f i| ≤ b)
    (hcount : (outer.card : ℝ) ≤ (N : ℝ) * (1/2 + η)) :
    0 ≤ Real.log |determinant| ∧
      Real.log |determinant| ≤
        Real.log m + (N : ℝ) * (Real.log (a*b) / 2 + η * Real.log (b/a)) := by
  have hb : 0 < b := ha.trans_le hab
  have hne (i : Fin N) : f i ≠ 0 := by
    intro hi
    have hz : (∏ j, f j) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi
    rw [hdet, hz, mul_zero, abs_zero] at hunit
    norm_num at hunit
  have hprod : (∏ i, f i) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hne i)
  have hlog (i : Fin N) : Real.log (f i) ≤
      Real.log a + (if i ∈ outer then Real.log b - Real.log a else 0) := by
    rw [← Real.log_abs]
    by_cases hi : i ∈ outer
    · rw [if_pos hi, add_sub_cancel]
      exact Real.log_le_log (abs_pos.mpr (hne i)) (houter i hi)
    · rw [if_neg hi, add_zero]
      exact Real.log_le_log (abs_pos.mpr (hne i)) (hinner i hi)
  have hsum : (∑ i, (Real.log a + if i ∈ outer then Real.log b - Real.log a else 0)) =
      (N : ℝ) * Real.log a + (outer.card : ℝ) * (Real.log b - Real.log a) := by
    rw [Finset.sum_add_distrib, ← Finset.sum_filter]
    simp [nsmul_eq_mul, mul_sub]
  have hdiff : 0 ≤ Real.log b - Real.log a := sub_nonneg.mpr (Real.log_le_log ha hab)
  refine ⟨Real.log_nonneg hunit, ?_⟩
  rw [Real.log_abs, hdet, Real.log_mul hm.ne' hprod, Real.log_prod (fun i _ => hne i)]
  apply add_le_add_right
  calc
    (∑ i, Real.log (f i)) ≤
        (∑ i, (Real.log a + if i ∈ outer then Real.log b - Real.log a else 0)) :=
      Finset.sum_le_sum (fun i _ => hlog i)
    _ = _ := hsum
    _ ≤ (N : ℝ) * Real.log a + ((N : ℝ) * (1/2 + η)) * (Real.log b - Real.log a) :=
      add_le_add_right (mul_le_mul_of_nonneg_right hcount hdiff) _
    _ = _ := by
      rw [Real.log_mul ha.ne' hb.ne', Real.log_div hb.ne' ha.ne']
      ring

/-- The common conclusion for the explicit and asymptotic estimates, with arbitrary
positive inner and outer factor bounds. -/
theorem shifted_adj_log_bounds {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} {t a b : ℝ}
    (ht : 3 ≤ t) (hsqrt : t^2 = (d : ℝ) - 1)
    (hdegree : DegreeAtMost G d) (hdiam : DiameterAtMostThree G)
    (hregular : deficit d (Fintype.card V) < (1 + (d - 1) + (d - 1)^2 : ℕ))
    (hs : deficit d (Fintype.card V) ≤ t^2)
    (ha : 0 < a) (hab : a ≤ b)
    (hinner : ∀ x : ℝ, |cubic (t^2) x| ≤ deficit d (Fintype.card V) →
      ¬ IsOuter t x → |2*x+1| ≤ a)
    (houter : ∀ x : ℝ, |cubic (t^2) x| ≤ deficit d (Fintype.card V) →
      IsOuter t x → |2*x+1| ≤ b) :
    0 ≤ Real.log |Matrix.det (1 + (2 : ℝ) • G.adjMatrix ℝ)| ∧
      Real.log |Matrix.det (1 + (2 : ℝ) • G.adjMatrix ℝ)| ≤
        Real.log (2 * (d : ℝ) + 1) +
        (↑(Fintype.card V - 1) : ℝ) * (Real.log (a*b) / 2 + (1/t) * Real.log (b/a)) := by
  have hdreal : (1 : ℝ) ≤ d := by linarith [sq_nonneg t]
  have hd : 1 ≤ d := by exact_mod_cast hdreal
  obtain ⟨eigenvalue, hcubic, hmoment, hdet, _⟩ :=
    spectral_data_of_small_deficit hd hdegree hdiam hregular
  simp_rw [← hsqrt] at hcubic
  let outer := Finset.univ.filter (fun i => IsOuter t (eigenvalue i))
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos
  have hN : ((Fintype.card V - 1 : ℕ) : ℝ) = (Fintype.card V : ℝ) - 1 := by
    simpa only [Nat.cast_one] using (Nat.cast_sub (R := ℝ) hn)
  have hsums : (∑ i, (eigenvalue i)^2) ≤
      (↑(Fintype.card V - 1) : ℝ) * (t^2 + 1) := by
    rw [hmoment, hN, hsqrt]
    nlinarith [sq_nonneg ((d : ℝ) - 1)]
  have hcount := outer_count_le ht hs hcubic hsums
  apply log_abs_det_le_of_factors (fun i => 1 + 2 * eigenvalue i) outer
    (by positivity) ha hab hdet (one_le_abs_shifted_adj_det G) _ _ hcount
  · intro i hi
    have hi' : ¬ IsOuter t (eigenvalue i) := by simpa [outer] using hi
    simpa [add_comm] using hinner (eigenvalue i) (hcubic i) hi'
  · intro i hi
    have hi' : IsOuter t (eigenvalue i) := by simpa [outer] using hi
    simpa [add_comm] using houter (eigenvalue i) (hcubic i) hi'

end Moore
