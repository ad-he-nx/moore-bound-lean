module

public import Moore.DeterminantBound
public import Moore.Extremal

@[expose] public section

set_option backward.isDefEq.respectTransparency false


namespace Moore

/-- The numerical inequality behind the cutoff. Set `u = t / 32` and use
`log u ≤ u - 1` to get a uniform bound for all `t ≥ 32`. -/
theorem cutoff_log_ratio_le {t : ℝ} (ht : 32 ≤ t) :
    (1/t) * Real.log (18 * t^2) ≤ (15/32) * Real.log 2 := by
  have htpos : 0 < t := by linarith
  let u : ℝ := t / 32
  have hu : 1 ≤ u := by dsimp [u]; linarith
  have hupos : 0 < u := by linarith
  have hu_eq : t = 32 * u := by dsimp [u]; ring
  have hlog := Real.log_le_sub_one_of_pos hupos
  have hlog2 : (1/2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    rw [show (1 : ℝ) - 2⁻¹ = 1/2 by norm_num] at h
    exact h
  have hbase : Real.log 18432 ≤ 15 * Real.log 2 := by
    have h := Real.log_le_log (show (0 : ℝ) < 18432 by norm_num)
      (show (18432 : ℝ) ≤ 2^15 by norm_num)
    rwa [Real.log_pow, Nat.cast_ofNat] at h
  have hsplit : Real.log (18 * t^2) = Real.log 18432 + 2 * Real.log u := by
    rw [show (18 : ℝ) * t^2 = 18432 * u^2 by rw [hu_eq]; ring,
      Real.log_mul (by norm_num) (pow_ne_zero _ hupos.ne'), Real.log_pow]
    norm_num
  have hscaled : Real.log (18 * t^2) ≤ t * ((15/32) * Real.log 2) := by
    rw [hsplit, hu_eq]
    nlinarith [mul_nonneg (show 0 ≤ u - 1 by linarith)
      (show 0 ≤ 15 * Real.log 2 - 2 by linarith)]
  rw [one_div, inv_mul_eq_div]
  exact (div_le_iff₀ htpos).2 (by simpa only [mul_comm] using hscaled)

private theorem cutoff_log_coefficient_le {t : ℝ} (ht : 32 ≤ t) :
    Real.log ((1 / (6*t)) * (3*t)) / 2 +
      (1/t) * Real.log ((3*t) / (1 / (6*t))) ≤ -(Real.log 2 / 32) := by
  have htpos : 0 < t := by linarith
  have hp : (1 / (6*t)) * (3*t) = (1/2 : ℝ) := by
    field_simp
    ring
  have hq : (3*t) / (1 / (6*t)) = 18*t^2 := by
    field_simp
    ring
  rw [hp, hq, one_div (2 : ℝ), Real.log_inv]
  linarith [cutoff_log_ratio_le ht]

private theorem cutoff_inner_factor {t s x : ℝ} (ht : 32 ≤ t) (hs : s ≤ t/8)
    (h : |cubic (t^2) x| ≤ s) (hi : ¬ IsOuter t x) :
    |2*x+1| ≤ 1/(6*t) := by
  have htpos : 0 < t := by linarith
  have ht2 : 0 < t^2 := by positivity
  have hsmall : 1 + 8*s ≤ t^2/2 := by nlinarith [sq_nonneg (t-32)]
  refine (inner_abs_shift_le (by linarith : 3 ≤ t) hsmall hi h).trans ?_
  calc
    (s + 1/8) / t^2 ≤ (t/6) / t^2 :=
      div_le_div_of_nonneg_right (by linarith) ht2.le
    _ = 1/(6*t) := by
      field_simp


private theorem cutoff_outer_factor {t s x : ℝ} (ht : 32 ≤ t) (hs : s ≤ t^2)
    (h : |cubic (t^2) x| ≤ s) (ho : IsOuter t x) :
    |2*x+1| ≤ 3*t := by
  have hsq : Real.sqrt (2*t^2+2*t) ≤ (3*t - 1)/2 :=
    Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith [sq_nonneg (t-32)]⟩
  exact (outer_abs_shift_le (by linarith : 3 ≤ t) hs ho h).trans (by linarith)

/-- The real logarithm of the factor `2*d+1` is controlled by the elementary
integer bound `m < 2^m`. -/
private theorem log_lt_natCast_mul_log_two (m : ℕ) (hm : 0 < m) :
    Real.log (m : ℝ) < (m : ℝ) * Real.log 2 := by
  have hpow : (m : ℝ) < (2 : ℝ)^m := by exact_mod_cast Nat.lt_two_pow_self (n := m)
  have h := Real.log_lt_log (show (0 : ℝ) < m by exact_mod_cast hm) hpow
  rwa [Real.log_pow] at h

/-- Explicit degree cutoff, uniformly over all finite graphs in the preprint. -/
theorem cutoff_bound : CutoffBound := by
  intro d hd V _ _ G hdegree hdiam
  classical
  let t := Real.sqrt ((d : ℝ) - 1)
  let s := deficit d (Fintype.card V)
  let N := Fintype.card V - 1
  let a : ℝ := 1 / (6*t)
  let b : ℝ := 3*t
  let m : ℕ := 2*d+1
  change t/8 < s
  by_contra! hs
  have hdreal : (1025 : ℝ) ≤ d := by exact_mod_cast hd
  have ht : 32 ≤ t := Real.le_sqrt_of_sq_le (by linarith [hdreal])
  have htpos : 0 < t := by linarith
  have hsq : t^2 = (d : ℝ) - 1 := Real.sq_sqrt (by linarith)
  have hst : s ≤ t^2 := by nlinarith [sq_nonneg (t-32)]
  have hsd : s ≤ (d : ℝ) := by linarith
  have hd₁ : 1 ≤ d := by omega
  have hr : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    simpa only [Nat.cast_one] using (Nat.cast_sub (R := ℝ) hd₁)
  have hbranch : ((1 + (d - 1) + (d - 1)^2 : ℕ) : ℝ) = 1+t^2+(t^2)^2 := by
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_pow, hr, ← hsq]
  have hregular : s < ((1 + (d - 1) + (d - 1)^2 : ℕ) : ℝ) := by
    rw [hbranch]
    linarith [sq_nonneg (t^2)]
  have ha : 0 < a := by dsimp [a]; positivity
  have hab : a ≤ b := by
    dsimp [a, b]
    apply (div_le_iff₀ (by positivity : 0 < 6*t)).2
    nlinarith [sq_nonneg (t-32)]
  obtain ⟨hdetlo, hdethi⟩ := shifted_adj_log_bounds G (by linarith : 3 ≤ t)
    hsq hdegree hdiam hregular hst ha hab
    (fun _ hx hi => cutoff_inner_factor ht hs hx hi)
    (fun _ hx ho => cutoff_outer_factor ht hst hx ho)
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos
  have hN : (N : ℝ) = (Fintype.card V : ℝ) - 1 := by
    simpa only [Nat.cast_one, N] using (Nat.cast_sub (R := ℝ) hn)
  have hN_eq : (N : ℝ) = (d : ℝ) * (1+t^2+(t^2)^2) - s := by
    rw [hN]
    dsimp only [s, deficit, mooreBound]
    push_cast
    rw [hr, ← hsq]
    ring
  have hbig : (32 : ℝ) * (m : ℝ) ≤ N := by
    have ht2 : 96 ≤ (t^2)^2 := by
      have ht' : 1024 ≤ t^2 := by nlinarith [sq_nonneg (t-32)]
      nlinarith [sq_nonneg (t^2 - 1024)]
    calc
      (32 : ℝ) * (m : ℝ) ≤ 96 * (d : ℝ) := by push_cast [m]; linarith
      _ ≤ (N : ℝ) := by
        rw [hN_eq]
        have hdpos : 0 ≤ (d : ℝ) := by positivity
        nlinarith [mul_nonneg hdpos (sub_nonneg.mpr ht2), mul_nonneg hdpos (sq_nonneg t)]
  have hlogpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hm : Real.log (2 * (d : ℝ) + 1) < (m : ℝ) * Real.log 2 := by
    simpa only [m, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] using
      log_lt_natCast_mul_log_two m (by dsimp [m]; omega)
  have hcoeff := cutoff_log_coefficient_le ht
  have hmul := mul_le_mul_of_nonneg_left hcoeff (Nat.cast_nonneg N)
  have hcancel : (m : ℝ) * Real.log 2 ≤ (N : ℝ) * (Real.log 2 / 32) := by
    have hp := mul_le_mul_of_nonneg_right hbig hlogpos.le
    nlinarith only [hp]
  have hneg : Real.log (2 * (d : ℝ) + 1) +
      (N : ℝ) * (Real.log (a*b) / 2 + (1/t) * Real.log (b/a)) < 0 := by
    change (N : ℝ) * (Real.log (a*b) / 2 + (1/t) * Real.log (b/a)) ≤
      (N : ℝ) * (-(Real.log 2 / 32)) at hmul
    linarith
  exact (not_lt_of_ge hdetlo) (hdethi.trans_lt hneg)

/-- The explicit bound stated for the extremal order (n(d,3)). -/
theorem extremal_cutoff_bound {d : ℕ} (hd : 1025 ≤ d) :
    Real.sqrt ((d : ℝ) - 1) / 8 < deficit d (extremalOrder d) := by
  classical
  obtain ⟨hn, G, hdegree, hdiam⟩ := extremalOrder_feasible d
  letI : Nonempty (Fin (extremalOrder d)) := ⟨⟨0, hn⟩⟩
  simpa only [Fintype.card_fin] using
    cutoff_bound d hd (Fin (extremalOrder d)) G hdegree hdiam

/-- Unbounded additive deficit already at the fixed diameter cap three. -/
theorem diameter_three_deficit_unbounded (C : ℝ) :
    ∃ d : ℕ, 1025 ≤ d ∧ C < deficit d (extremalOrder d) := by
  obtain ⟨d, hd⟩ := exists_nat_gt (max (1025 : ℝ) ((8 * max C 0)^2 + 1))
  have hdreal : (1025 : ℝ) ≤ d := (le_max_left _ _).trans hd.le
  have hdcut : 1025 ≤ d := by exact_mod_cast hdreal
  have hsquare : (8 * max C 0)^2 ≤ (d : ℝ) - 1 := by
    have h := (le_max_right (1025 : ℝ) ((8 * max C 0)^2 + 1)).trans hd.le
    linarith
  have hroot : 8 * max C 0 ≤ Real.sqrt ((d : ℝ) - 1) := Real.le_sqrt_of_sq_le hsquare
  have hC : C ≤ Real.sqrt ((d : ℝ) - 1) / 8 := by
    linarith [le_max_left C 0]
  exact ⟨d, hdcut, hC.trans_lt (extremal_cutoff_bound hdcut)⟩

end Moore
