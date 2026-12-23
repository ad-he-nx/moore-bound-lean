module

public import Moore.DeterminantBound

@[expose] public section

set_option backward.privateInPublic true
set_option backward.isDefEq.respectTransparency false


open Filter
open scoped Topology

namespace Moore

private noncomputable def innerScale (c t : ℝ) : ℝ := c + 1 / (8 * t)
private noncomputable def outerScale (t : ℝ) : ℝ := 1 / t + 2 * Real.sqrt (2 + 2 / t)
private noncomputable def innerFactor (c t : ℝ) : ℝ := innerScale c t / t
private noncomputable def outerFactor (t : ℝ) : ℝ := t * outerScale t

private theorem outerFactor_eq {t : ℝ} (ht : 0 < t) :
    outerFactor t = 1 + 2 * Real.sqrt (2 * t^2 + 2 * t) := by
  have he : 2 * t^2 + 2 * t = t^2 * (2 + 2 / t) := by
    field_simp

  rw [he, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]
  unfold outerFactor outerScale
  field_simp


/-- The coefficient of the residual-spectrum size in the logarithmic determinant
bound has a limit determined by the two scaled factor bounds. -/
private theorem tendsto_log_coefficient {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ => Real.log (innerFactor c t * outerFactor t) / 2 +
      (1/t) * Real.log (outerFactor t / innerFactor c t))
      atTop (𝓝 (Real.log (2 * Real.sqrt 2 * c) / 2)) := by
  have hinv : Tendsto (fun t : ℝ => 1/t) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_inv_atTop_zero (𝕜 := ℝ))
  have ha : Tendsto (innerScale c) atTop (𝓝 c) := by
    have h := (hinv.const_mul (1/8 : ℝ)).const_add c
    simp only [mul_zero, add_zero] at h
    refine h.congr (fun t => ?_)
    unfold innerScale
    ring
  have hb : Tendsto outerScale atTop (𝓝 (2 * Real.sqrt 2)) := by
    have hh : Tendsto (fun t : ℝ => 2 + 2/t) atTop (𝓝 2) := by
      simpa only [mul_one_div, mul_zero, add_zero] using (hinv.const_mul 2).const_add 2
    simpa only [zero_add, outerScale] using! hinv.add (hh.sqrt.const_mul 2)
  have hab : Tendsto (fun t : ℝ => Real.log (innerFactor c t * outerFactor t) / 2)
      atTop (𝓝 (Real.log (2 * Real.sqrt 2 * c) / 2)) := by
    have hlim : Tendsto (fun t : ℝ => outerScale t * innerScale c t) atTop
        (𝓝 (2 * Real.sqrt 2 * c)) := hb.mul ha
    refine ((hlim.log (by positivity)).div_const 2).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    dsimp only [innerFactor, outerFactor]
    congr 2
    field_simp

  have hlog : Tendsto (fun t : ℝ => Real.log t / t) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hcorrection : Tendsto (fun t : ℝ =>
      (1/t) * Real.log (outerFactor t / innerFactor c t)) atTop (𝓝 0) := by
    have hlogb : Tendsto (fun t => Real.log (outerScale t)) atTop
        (𝓝 (Real.log (2 * Real.sqrt 2))) := hb.log (by positivity)
    have hloga : Tendsto (fun t => Real.log (innerScale c t)) atTop (𝓝 (Real.log c)) :=
      ha.log hc.ne'
    have hlim := (hlog.const_mul 2).add (hinv.mul (hlogb.sub hloga))
    simp only [mul_zero, zero_mul, add_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hapos : 0 < innerScale c t := by unfold innerScale; positivity
    have hbpos : 0 < outerScale t := by unfold outerScale; positivity
    have hratio : outerFactor t / innerFactor c t = t^2 * (outerScale t / innerScale c t) := by
      unfold outerFactor innerFactor
      field_simp

    rw [hratio, Real.log_mul (pow_ne_zero _ ht.ne') (div_ne_zero hbpos.ne' hapos.ne'),
      Real.log_pow, Real.log_div hbpos.ne' hapos.ne']
    push_cast
    ring
  simpa only [add_zero] using hab.add hcorrection

private theorem tendsto_sqrt_degree :
    Tendsto (fun d : ℕ => Real.sqrt ((d : ℝ) - 1)) atTop atTop := by
  refine tendsto_atTop.2 fun x => ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (x^2 + 1)] with d hd
  exact Real.le_sqrt_of_sq_le (by linarith)

private theorem tendsto_log_degree_ratio :
    Tendsto (fun d : ℕ => Real.log (2 * (d : ℝ) + 1) / (d : ℝ)) atTop (𝓝 0) := by
  have hlin : Tendsto (fun d : ℕ => 2 * (d : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
  have hlog : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hfactor : Tendsto (fun d : ℕ => 2 + 1 / (d : ℝ)) atTop (𝓝 2) := by
    have h := ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp tendsto_natCast_atTop_atTop).const_add 2
    simpa only [Function.comp_def, add_zero, one_div] using h
  have hlim := (hlog.comp hlin).mul hfactor
  simp only [zero_mul] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with d hd
  have hdpos : (0 : ℝ) < d := by exact_mod_cast Nat.zero_lt_of_lt hd
  have hlinpos : 0 < 2 * (d : ℝ) + 1 := by positivity
  dsimp only [Function.comp_apply]
  field_simp

/-- Every positive coefficient strictly below (1/(2√2)) is a uniform lower
bound on the normalized deficit for sufficiently large degrees. -/
theorem eventual_bound : EventualBound := by
  intro c hc hcsharp
  let L : ℝ := Real.log (2 * Real.sqrt 2 * c) / 2
  have hscale : 0 < 2 * Real.sqrt 2 := by positivity
  have hprod : 2 * Real.sqrt 2 * c < 1 := by
    have h := (lt_div_iff₀ hscale).1 hcsharp
    simpa only [mul_comm] using h
  have hL : L < 0 := by
    have h := Real.log_lt_log (by positivity : 0 < 2 * Real.sqrt 2 * c) hprod
    rw [Real.log_one] at h
    dsimp [L]
    linarith
  have hcoefficient := ((tendsto_log_coefficient hc).comp tendsto_sqrt_degree).eventually_lt_const
    (show L < L/2 by linarith)
  have hlog := tendsto_log_degree_ratio.eventually_lt_const (show 0 < -(L/2) by linarith)
  have htlarge := tendsto_sqrt_degree.eventually_ge_atTop (max 4 (32*c))
  obtain ⟨D, hD⟩ := eventually_atTop.1
    (hcoefficient.and (hlog.and (htlarge.and (eventually_ge_atTop (3 : ℕ)))))
  have hD₃ : 3 ≤ D := (hD D le_rfl).2.2.2
  refine ⟨D, hD₃, ?_⟩
  intro d hd V _ _ G hdegree hdiam
  classical
  obtain ⟨hcoef, hlog, htlarge, hd₃⟩ := hD d hd
  let t := Real.sqrt ((d : ℝ) - 1)
  let s := deficit d (Fintype.card V)
  let N := Fintype.card V - 1
  let a := innerFactor c t
  let b := outerFactor t
  change c*t < s
  by_contra! hs
  have ht₄ : 4 ≤ t := (le_max_left _ _).trans htlarge
  have hct : 32*c ≤ t := (le_max_right _ _).trans htlarge
  have htpos : 0 < t := by linarith
  have hdreal : (3 : ℝ) ≤ d := by exact_mod_cast hd₃
  have hsq : t^2 = (d : ℝ) - 1 := Real.sq_sqrt (by linarith)
  have hst : s ≤ t^2 := by
    have hp := mul_le_mul_of_nonneg_right hct htpos.le
    nlinarith
  have hsmall : 1 + 8*s ≤ t^2/2 := by
    have hp : 8*c*t ≤ t^2/4 := by
      nlinarith [mul_le_mul_of_nonneg_right hct htpos.le]
    nlinarith [sq_nonneg (t-4)]
  have hregular : s < ((1 + (d - 1) + (d - 1)^2 : ℕ) : ℝ) := by
    have hr : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      simpa only [Nat.cast_one] using (Nat.cast_sub (R := ℝ) (by omega : 1 ≤ d))
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_pow, hr, ← hsq]
    linarith [sq_nonneg (t^2)]
  have ha : 0 < a := by dsimp [a, innerFactor, innerScale]; positivity
  have hab : a ≤ b := by
    have hsmallA : innerScale c t ≤ 1 := by
      unfold innerScale
      have hdiv : 1/(8*t) ≤ 1/4 :=
        (div_le_iff₀ (by positivity)).2 (by linarith)
      have hsqrt : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
      have hc' : c < 1/2 := hcsharp.trans_le
        (one_div_le_one_div_of_le (by norm_num) (by linarith))
      linarith
    have hle : a ≤ 1 := (div_le_iff₀ htpos).2 (by linarith)
    have hge : 1 ≤ b := by dsimp [b]; rw [outerFactor_eq htpos]; linarith [Real.sqrt_nonneg (2 * t^2 + 2 * t)]
    exact hle.trans hge
  obtain ⟨hlo, hhi⟩ := shifted_adj_log_bounds G (by linarith : 3 ≤ t)
    hsq hdegree hdiam hregular hst ha hab
    (fun x hx hi => by
      have hinner := inner_abs_shift_le (by linarith : 3 ≤ t) hsmall hi hx
      apply hinner.trans
      calc
        (s + 1/8) / t^2 ≤ (c*t + 1/8) / t^2 :=
          div_le_div_of_nonneg_right (by linarith) (sq_nonneg t)
        _ = a := by dsimp [a, innerFactor, innerScale]; field_simp)
    (fun x hx ho => by
      rw [show b = 1 + 2 * Real.sqrt (2 * t^2 + 2 * t) from outerFactor_eq htpos]
      exact outer_abs_shift_le (by linarith : 3 ≤ t) hst ho hx)
  have hreg := regular_of_small_deficit ((degreeAtMost_iff G d).1 hdegree) hdiam hregular
  have hNd : (d : ℝ) ≤ (N : ℝ) := by
    obtain ⟨v⟩ := ‹Nonempty V›
    have h := G.degree_lt_card_verts v
    rw [hreg v] at h
    exact_mod_cast Nat.le_pred_of_lt h
  have hdpos : (0 : ℝ) < d := by linarith
  have hupper : Real.log (2 * (d : ℝ) + 1) < (d : ℝ) * (-(L/2)) := by
    exact (div_lt_iff₀ hdpos).1 hlog |>.trans_eq (mul_comm _ _)
  have hcA : Real.log (a*b) / 2 + (1/t) * Real.log (b/a) ≤ L/2 := hcoef.le
  have hneg : Real.log (2 * (d : ℝ) + 1) +
      (N : ℝ) * (Real.log (a*b) / 2 + (1/t) * Real.log (b/a)) < 0 := by
    have h₁ := mul_le_mul_of_nonneg_left hcA (Nat.cast_nonneg N)
    have h₂ := mul_le_mul_of_nonpos_right hNd (show L/2 ≤ 0 by linarith)
    linarith
  exact (not_lt_of_ge hlo) (hhi.trans_lt hneg)

end Moore
