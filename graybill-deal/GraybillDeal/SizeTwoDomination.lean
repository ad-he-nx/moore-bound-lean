module

public import GraybillDeal.SizeTwo

@[expose] public section

set_option backward.privateInPublic true
set_option backward.isDefEq.respectTransparency false


/-! # A uniform step for designs with a size-two sample -/

open MeasureTheory Set Filter
open scoped Classical

namespace GraybillDeal
noncomputable section

/-- The common cutoff includes the thresholds of the critical endpoints only. -/
def sizeTwoCutoff (p q : ℝ) : ℝ :=
  min (1/4) (min (if p = 1 then endpointTau q else 1/4)
    (if q = 1 then endpointTau p else 1/4))

theorem sizeTwoCutoff_pos (p q : ℝ) : 0 < sizeTwoCutoff p q := by
  unfold sizeTwoCutoff
  refine lt_min (by norm_num) (lt_min ?_ ?_)
  all_goals split_ifs <;> first | exact endpointTau_pos _ | norm_num

theorem sizeTwoCutoff_le_quarter (p q : ℝ) : sizeTwoCutoff p q ≤ 1/4 :=
  min_le_left _ _

theorem sizeTwoCutoff_le_right (q : ℝ) : sizeTwoCutoff 1 q ≤ endpointTau q := by
  unfold sizeTwoCutoff
  rw [if_pos (rfl : (1 : ℝ) = 1)]
  exact (min_le_right _ _).trans (min_le_left _ _)

theorem sizeTwoCutoff_le_left (p : ℝ) : sizeTwoCutoff p 1 ≤ endpointTau p := by
  unfold sizeTwoCutoff
  rw [if_pos (rfl : (1 : ℝ) = 1)]
  exact (min_le_right _ _).trans (min_le_right _ _)

/-- The quadratic coefficient at a regular endpoint with dominant degree k. -/
def regularEndpointBound (k ℓ : ℝ) : ℝ := designMoment ℓ * (2*k/(k-1))

private theorem designMoment_pos {k : ℝ} (hk : 0 < k) : 0 < designMoment k := by
  unfold designMoment
  positivity

private theorem regularEndpointBound_pos {k ℓ : ℝ} (hk : 1 < k) (hℓ : 0 < ℓ) :
    0 < regularEndpointBound k ℓ := by
  unfold regularEndpointBound
  have h := designMoment_pos hℓ
  have hk0 : 0 < k := by linarith
  have hk1 : 0 < k-1 := sub_pos.mpr hk
  positivity

def linearEndpointRatio (c k ℓ : ℝ) : ℝ :=
  if k = 1 then 0 else 4*(1/4 + regularEndpointBound k ℓ)/c

/-- The bound M of Section 6.2. A critical endpoint adds no positive linear term. -/
def sizeTwoLinearRatio (p q : ℝ) : ℝ :=
  let c := boxConstant p q
  let τ := sizeTwoCutoff p q
  max (1/(c*τ^2)) (max (linearEndpointRatio c p q) (linearEndpointRatio c q p))

theorem sizeTwoLinearRatio_pos {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    0 < sizeTwoLinearRatio p q := by
  unfold sizeTwoLinearRatio
  have hc := boxConstant_pos hp hq
  have hτ := sizeTwoCutoff_pos p q
  exact (show 0 < 1/(boxConstant p q * sizeTwoCutoff p q^2) by positivity).trans_le
    (le_max_left _ _)

/-- The coefficient η on the size-two correction in (B.1). -/
def sizeTwoMix (p q : ℝ) : ℝ := 1/(1 + 2*sizeTwoLinearRatio p q)

theorem sizeTwoMix_pos {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    0 < sizeTwoMix p q := by
  unfold sizeTwoMix
  have hM := sizeTwoLinearRatio_pos hp hq
  positivity

private theorem sizeTwoMix_mul_le_half {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    sizeTwoMix p q * sizeTwoLinearRatio p q ≤ 1/2 := by
  unfold sizeTwoMix
  have hM := sizeTwoLinearRatio_pos hp hq
  rw [div_mul_eq_mul_div, one_mul]
  exact (div_le_iff₀ (by positivity)).2 (by linarith)

def quadraticEndpointRatio (c η k ℓ : ℝ) : ℝ :=
  if k = 1 then 4*(4*designMoment ℓ+1)/(η*endpointB ℓ) else 8*regularEndpointBound k ℓ/c

def sizeTwoBaseRatio (p q : ℝ) : ℝ :=
  let c := boxConstant p q
  let τ := sizeTwoCutoff p q
  let η := sizeTwoMix p q
  max (1/(2*c*τ^2)) (max (quadraticEndpointRatio c η p q) (quadraticEndpointRatio c η q p))

/-- The uniform bound N of Section 6.2. -/
def sizeTwoRiskRatio (p q : ℝ) : ℝ := (C p q + sizeTwoMix p q)^2 * sizeTwoBaseRatio p q

/-- The step ε in (B.1). -/
def sizeTwoStep (p q : ℝ) : ℝ := 1/(1 + C p q + sizeTwoMix p q + sizeTwoRiskRatio p q)

def sizeTwoCorrection (p q : ℝ) (t : Coordinates) : ℝ :=
  correctionA p q t + sizeTwoMix p q * correctionB t

@[fun_prop] theorem measurable_sizeTwoCorrection (p q : ℝ) : Measurable (sizeTwoCorrection p q) :=
  (measurable_correctionA p q).add (measurable_const.mul measurable_correctionB)

theorem sizeTwoCorrection_degreeZero (p q : ℝ) : DegreeZero (sizeTwoCorrection p q) := by
  intro c hc t
  unfold sizeTwoCorrection
  rw [correctionA_degreeZero p q c hc t, correctionB_degreeZero c hc t]

private theorem abs_sizeTwoCorrection_le_a0 {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {t : Coordinates} (ht : positive t) :
    |sizeTwoCorrection p q t| ≤ (C p q + sizeTwoMix p q) * a0 t := by
  have hη := sizeTwoMix_pos (zero_lt_one.trans_le hp) (zero_lt_one.trans_le hq)
  calc
    _ ≤ |correctionA p q t| + |sizeTwoMix p q * correctionB t| := abs_add_le _ _
    _ ≤ C p q * a0 t + sizeTwoMix p q * a0 t := by
      rw [abs_mul, abs_of_pos hη]
      exact add_le_add (correctionA_bounds hp hq ht).2.1
        (mul_le_mul_of_nonneg_left (abs_correctionB_le ht) hη.le)
    _ = _ := by rw [add_mul]

theorem abs_sizeTwoCorrection_le_weight {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (t : Coordinates) :
    |sizeTwoCorrection p q t| ≤ (C p q + sizeTwoMix p q) * (h t * (1-h t)) := by
  have hη := sizeTwoMix_pos (zero_lt_one.trans_le hp) (zero_lt_one.trans_le hq)
  have hK := add_pos (C_pos hp hq) hη
  by_cases ht : t ∈ positiveOrthant
  · exact (abs_sizeTwoCorrection_le_a0 hp hq ht).trans
      (mul_le_mul_of_nonneg_left (a0_le_weight ht) hK.le)
  · simp only [sizeTwoCorrection, correctionA, correctionB, if_neg ht, mul_zero, add_zero, abs_zero]
    exact mul_nonneg hK.le (mul_nonneg (h_mem t).1 (sub_nonneg.mpr (h_mem t).2))

theorem abs_sizeTwoCorrection_le {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (t : Coordinates) :
    |sizeTwoCorrection p q t| ≤ C p q + sizeTwoMix p q := by
  have hK := add_pos (C_pos hp hq)
    (sizeTwoMix_pos (zero_lt_one.trans_le hp) (zero_lt_one.trans_le hq))
  have hprod : h t * (1-h t) ≤ 1 := by nlinarith [(h_mem t).2, sq_nonneg (h t)]
  exact (abs_sizeTwoCorrection_le_weight hp hq t).trans
    ((mul_le_mul_of_nonneg_left hprod hK.le).trans_eq (mul_one _))

private theorem linear_sizeTwoCorrection {p q w : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hw : 0 < w) (hw' : w < 1) :
    linear p q w (sizeTwoCorrection p q) =
      linear p q w (correctionA p q) + sizeTwoMix p q * linear p q w correctionB := by
  unfold linear
  simp only [sizeTwoCorrection, mul_add, ← mul_left_comm (sizeTwoMix p q)]
  have hA := linear_correctionA_integrable hp hq hw hw'
  have hB := (linear_correctionB_integrable hp hq hw hw').const_mul (sizeTwoMix p q)
  rw [integral_add hA hB, integral_const_mul]

private theorem quadratic_sizeTwoCorrection_le {p q w : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hw : 0 < w) (hw' : w < 1) :
    quadratic p q w (sizeTwoCorrection p q) ≤ (C p q + sizeTwoMix p q)^2 * quadratic p q w a0 := by
  let P := normalizedLaw p q w
  let K := C p q + sizeTwoMix p q
  have hcompare : ∀ᵐ t ∂P, t 2 * sizeTwoCorrection p q t^2 ≤ K^2 * (t 2 * a0 t^2) := by
    filter_upwards [normalized_ae_pos p q w] with t ht
    have H := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) (abs_sizeTwoCorrection_le_a0 hp hq ht) 2) (ht 2).le
    rwa [sq_abs, mul_pow, mul_left_comm (t 2)] at H
  have hR := (quadratic_a0_integrable hp hq hw hw').const_mul (K^2)
  have hL : Integrable (fun t => t 2 * sizeTwoCorrection p q t^2) P := by
    refine hR.mono' (by fun_prop) ?_
    filter_upwards [normalized_ae_pos p q w, hcompare] with t ht hb
    rwa [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (ht 2).le (sq_nonneg _))]
  have H := integral_mono_ae hL hR hcompare
  rwa [integral_const_mul] at H

/-- The estimates for one tail, in terms of its dominant and smaller residual degrees. -/
private structure TailBounds (k ℓ u L Q : ℝ) : Prop where
  criticalLinear : k = 1 → L ≤ -(endpointB ℓ/2)*u^2*Real.log (1/u)
  criticalQuadratic : k = 1 → Q ≤ (4*designMoment ℓ+1)*u^2*(1+Real.log (1/u))
  regularLinear : 1 < k → |L| ≤ (1/4+regularEndpointBound k ℓ)*u^2
  regularQuadratic : 1 < k → Q ≤ regularEndpointBound k ℓ*u^2

private theorem rightTailBounds {p q w : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hw : 1/2 ≤ w) (hw' : w < 1) (ht : 1-w ≤ sizeTwoCutoff p q) :
    TailBounds p q (1-w) (linear p q w correctionB) (quadratic p q w a0) := by
  constructor
  · intro h
    subst p
    exact critical_linear_right hq hw hw' (ht.trans (sizeTwoCutoff_le_right q))
  · intro h
    subst p
    exact critical_quadratic_right hq hw hw'
  · intro h
    exact regular_linear_right h hq hw hw'
  · intro h
    have H := regular_quadratic_right h hq (by linarith) hw' hw
    unfold regularEndpointBound
    linarith only [H]

private theorem leftTailBounds {p q w : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hw : 0 < w) (hw' : w ≤ 1/2) (ht : w ≤ sizeTwoCutoff p q) :
    TailBounds q p w (linear p q w correctionB) (quadratic p q w a0) := by
  constructor
  · intro h
    subst q
    exact critical_linear_left hp hw hw' (ht.trans (sizeTwoCutoff_le_left p))
  · intro h
    subst q
    exact critical_quadratic_left hp hw hw'
  · intro h
    exact regular_linear_left hp h hw hw'
  · intro h
    have H := regular_quadratic_left hp h hw (by linarith) hw'
    unfold regularEndpointBound
    linarith only [H]

private theorem log_inv_ge_one {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1/4) :
    1 ≤ Real.log (1/u) := by
  have hinv : (4:ℝ) ≤ 1/u := (le_div_iff₀ hu).2 (by linarith)
  apply le_trans _ (Real.log_le_log (by norm_num : (0:ℝ) < 4) hinv)
  rw [show (4:ℝ) = 2*2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
  norm_num at h
  linarith

private theorem quarter_sq_le {c u A : ℝ} (hc : 0 ≤ c) (hu : u ≤ 1/2)
    (hA : c*u^2*(1-u)^2 ≤ A) : c*u^2/4 ≤ A := by
  have H : (1/2 : ℝ)^2 ≤ (1-u)^2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) 2
  nlinarith only [mul_le_mul_of_nonneg_left H (mul_nonneg hc (sq_nonneg u)), hA]

private theorem central_firstVariation_bound {c τ w A : ℝ} (hc : 0 ≤ c)
    (hτ : 0 ≤ τ) (hw : τ ≤ w) (hw' : τ ≤ 1-w)
    (hA : c*w^2*(1-w)^2 ≤ A) :
    c*τ^2/4 ≤ A := by
  by_cases h : w ≤ 1/2
  · have H := quarter_sq_le hc h hA
    have hs := pow_le_pow_left₀ hτ hw 2
    nlinarith only [H, mul_le_mul_of_nonneg_left hs hc]
  · have H : c*(1-w)^2/4 ≤ A :=
      quarter_sq_le hc (by linarith) (by nlinarith only [hA])
    have hs := pow_le_pow_left₀ hτ hw' 2
    nlinarith only [H, mul_le_mul_of_nonneg_left hs hc]

/-- Compare two bounds that share the same nonnegative scale. -/
private theorem ratio_bound {x A s a b R : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hA : 0 ≤ A)
    (hx : x ≤ b*s) (hs : a*s ≤ A) (hR : b/a ≤ R) : x ≤ R*A := by
  calc
    _ ≤ b*s := hx
    _ = (b/a)*(a*s) := by field_simp [ha.ne']
    _ ≤ (b/a)*A := mul_le_mul_of_nonneg_left hs (div_nonneg hb ha.le)
    _ ≤ _ := mul_le_mul_of_nonneg_right hR hA

private theorem tail_linear_ratio {k ℓ u L Q c A M : ℝ} (hk : 1 ≤ k) (hℓ : 0 < ℓ)
    (hc : 0 < c) (hM : 0 ≤ M) (hu : 0 < u) (hu' : u ≤ 1/4)
    (hA : c*u^2*(1-u)^2 ≤ A) (hbounds : TailBounds k ℓ u L Q)
    (hR : linearEndpointRatio c k ℓ ≤ M) :
    max L 0 ≤ M*A := by
  have hA0 : 0 ≤ A := (by positivity : 0 ≤ c*u^2*(1-u)^2).trans hA
  apply max_le _ (mul_nonneg hM hA0)
  by_cases he : k = 1
  · have hL := hbounds.criticalLinear he
    have hLog := log_inv_ge_one hu hu'
    have hneg : -(endpointB ℓ/2)*u^2*Real.log (1/u) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith [endpointB_pos hℓ]) (sq_nonneg u))
        (by linarith)
    exact hL.trans (hneg.trans (mul_nonneg hM hA0))
  · have hk' : 1 < k := lt_of_le_of_ne hk (Ne.symm he)
    have hL := (le_abs_self L).trans (hbounds.regularLinear hk')
    apply ratio_bound (a := c/4) (div_pos hc (by norm_num))
      (by linarith [regularEndpointBound_pos hk' hℓ]) hA0 hL
    · have h := quarter_sq_le hc.le (by linarith) hA
      linarith only [h]
    · unfold linearEndpointRatio at hR
      rw [if_neg he] at hR
      rw [div_div_eq_mul_div]
      simpa [mul_comm] using hR

theorem sizeTwo_linearRatio_bound {p q w : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hw : 0 < w) (hw' : w < 1) :
    max (linear p q w correctionB) 0 ≤ sizeTwoLinearRatio p q * (-linear p q w (correctionA p q)) := by
  let c := boxConstant p q
  let τ := sizeTwoCutoff p q
  let A := -linear p q w (correctionA p q)
  let M := sizeTwoLinearRatio p q
  have hp0 := zero_lt_one.trans_le hp
  have hq0 := zero_lt_one.trans_le hq
  have hc : 0 < c := boxConstant_pos hp0 hq0
  have hM : 0 < M := sizeTwoLinearRatio_pos hp0 hq0
  have hA : c*w^2*(1-w)^2 ≤ A := linear_lower_bound hp hq hw hw'
  have hA0 : 0 ≤ A := (by positivity : 0 ≤ c*w^2*(1-w)^2).trans hA
  have hτ := sizeTwoCutoff_pos p q
  have hτ' : τ ≤ 1/4 := sizeTwoCutoff_le_quarter p q
  by_cases hleft : w ≤ τ
  · apply tail_linear_ratio hq hp0 hc hM.le hw (hleft.trans hτ')
      hA (leftTailBounds hp hq hw (by linarith) hleft)
    exact (le_max_right _ _).trans (le_max_right _ _)
  by_cases hright : 1-w ≤ τ
  · have hAr : c*(1-w)^2*(1-(1-w))^2 ≤ A := by nlinarith only [hA]
    apply tail_linear_ratio hp hq0 hc hM.le (sub_pos.mpr hw') (hright.trans hτ')
      hAr (rightTailBounds hp hq (by linarith) hw' hright)
    exact (le_max_left _ _).trans (le_max_right _ _)
  · have hL := (central_endpoint_bounds hp hq hw hw').1
    have hLc := (le_abs_self (linear p q w correctionB)).trans hL
    have hA' := central_firstVariation_bound hc.le hτ.le (le_of_not_ge hleft)
      (le_of_not_ge hright) hA
    apply ratio_bound (a := c*τ^2/4) (b := 1/4) (s := 1)
      (by positivity) (by norm_num) hA0
    · simpa using max_le hLc (by norm_num : (0:ℝ) ≤ 1/4)
    · simpa using hA'
    · rw [div_div_eq_mul_div, show (1/4:ℝ)*4 = 1 by norm_num]
      exact le_max_left _ _

theorem sizeTwo_linear_le_half {p q w : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hw : 0 < w) (hw' : w < 1) :
    linear p q w (sizeTwoCorrection p q) ≤ linear p q w (correctionA p q)/2 := by
  let A := linear p q w (correctionA p q)
  let B := linear p q w correctionB
  let η := sizeTwoMix p q
  let M := sizeTwoLinearRatio p q
  have hp0 := zero_lt_one.trans_le hp
  have hq0 := zero_lt_one.trans_le hq
  have hA : A < 0 := first_variation_negative hp hq hw hw'
  have hη : 0 < η := sizeTwoMix_pos hp0 hq0
  have hB : B ≤ M*(-A) := (le_max_left B 0).trans (sizeTwo_linearRatio_bound hp hq hw hw')
  rw [linear_sizeTwoCorrection hp hq hw hw']
  change A + η*B ≤ A/2
  have h := mul_le_mul_of_nonneg_left hB hη.le
  have H := mul_le_mul_of_nonneg_right (sizeTwoMix_mul_le_half hp0 hq0) (neg_nonneg.mpr hA.le)
  change (η*M)*(-A) ≤ 1/2*(-A) at H
  nlinarith only [h, H]

private theorem tail_quadratic_ratio {k ℓ u L Q c A η R : ℝ} (hk : 1 ≤ k) (hℓ : 0 < ℓ)
    (hc : 0 < c) (hη : 0 < η) (hu : 0 < u) (hu' : u ≤ 1/4)
    (hA : c*u^2/8 ≤ A) (hA' : -η*L ≤ A) (hbounds : TailBounds k ℓ u L Q)
    (hR : quadraticEndpointRatio c η k ℓ ≤ R) :
    Q ≤ R*A := by
  have hA0 : 0 ≤ A := (by positivity : 0 ≤ c*u^2/8).trans hA
  by_cases he : k = 1
  · let b := endpointB ℓ
    let d := 4*designMoment ℓ+1
    let l := Real.log (1/u)
    have hb : 0 < b := endpointB_pos hℓ
    have hd : 0 < d := by dsimp [d]; linarith [designMoment_pos hℓ]
    have hl : 1 ≤ l := log_inv_ge_one hu hu'
    have hQ : Q ≤ d*u^2*(1+l) := hbounds.criticalQuadratic he
    have hL : L ≤ -(b/2)*u^2*l := hbounds.criticalLinear he
    apply ratio_bound (a := η*b/2) (b := 2*d) (s := u^2*l)
      (by positivity) (by positivity) hA0
    · have H := mul_le_mul_of_nonneg_left (show 1+l ≤ 2*l by linarith)
        (mul_nonneg hd.le (sq_nonneg u))
      nlinarith only [hQ, H]
    · have H := mul_le_mul_of_nonneg_left hL hη.le
      nlinarith only [H, hA']
    · unfold quadraticEndpointRatio at hR
      rw [if_pos he] at hR
      rw [div_div_eq_mul_div]
      convert hR using 1
      unfold b d
      ring
  · have hk' : 1 < k := lt_of_le_of_ne hk (Ne.symm he)
    have hB := regularEndpointBound_pos hk' hℓ
    apply ratio_bound (a := c/8) (div_pos hc (by norm_num)) hB.le hA0
      (hbounds.regularQuadratic hk')
    · linarith only [hA]
    · unfold quadraticEndpointRatio at hR
      rw [if_neg he] at hR
      rw [div_div_eq_mul_div]
      simpa [mul_comm] using hR

private theorem tail_negative_linear {p q w u : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hw : 0 < w) (hw' : w < 1) (hu : u ≤ 1/2)
    (hA : boxConstant p q*u^2*(1-u)^2 ≤ -linear p q w (correctionA p q)) :
    boxConstant p q*u^2/8 ≤ -linear p q w (sizeTwoCorrection p q) := by
  have hc := boxConstant_pos (zero_lt_one.trans_le hp) (zero_lt_one.trans_le hq)
  have h := quarter_sq_le hc.le hu hA
  nlinarith only [h, sizeTwo_linear_le_half hp hq hw hw']

private theorem neg_sizeTwoLinear_ge_mix {p q w : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hw : 0 < w) (hw' : w < 1) :
    -sizeTwoMix p q * linear p q w correctionB ≤ -linear p q w (sizeTwoCorrection p q) := by
  rw [linear_sizeTwoCorrection hp hq hw hw']
  linarith only [first_variation_negative hp hq hw hw']

private theorem quadratic_a0_le_sizeTwoBaseRatio {p q w : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hw : 0 < w) (hw' : w < 1) :
    quadratic p q w a0 ≤ sizeTwoBaseRatio p q * (-linear p q w (sizeTwoCorrection p q)) := by
  let c := boxConstant p q
  let τ := sizeTwoCutoff p q
  let η := sizeTwoMix p q
  let A := -linear p q w (sizeTwoCorrection p q)
  have hp0 := zero_lt_one.trans_le hp
  have hq0 := zero_lt_one.trans_le hq
  have hc : 0 < c := boxConstant_pos hp0 hq0
  have hη : 0 < η := sizeTwoMix_pos hp0 hq0
  have hτ := sizeTwoCutoff_pos p q
  have hτ' : τ ≤ 1/4 := sizeTwoCutoff_le_quarter p q
  have hA : c*w^2*(1-w)^2 ≤ -linear p q w (correctionA p q) := linear_lower_bound hp hq hw hw'
  have hηL : -η * linear p q w correctionB ≤ A := neg_sizeTwoLinear_ge_mix hp hq hw hw'
  by_cases hleft : w ≤ τ
  · have h := tail_negative_linear hp hq hw hw' (show w ≤ 1/2 by linarith) hA
    apply tail_quadratic_ratio hq hp0 hc hη hw (hleft.trans hτ') h hηL
      (leftTailBounds hp hq hw (by linarith) hleft)
    exact (le_max_right _ _).trans (le_max_right _ _)
  by_cases hright : 1-w ≤ τ
  · have hAr : c*(1-w)^2*(1-(1-w))^2 ≤ -linear p q w (correctionA p q) :=
      by nlinarith only [hA]
    have h := tail_negative_linear hp hq hw hw' (show 1-w ≤ 1/2 by linarith) hAr
    apply tail_quadratic_ratio hp hq0 hc hη (sub_pos.mpr hw') (hright.trans hτ') h hηL
      (rightTailBounds hp hq (by linarith) hw' hright)
    exact (le_max_left _ _).trans (le_max_right _ _)
  · have hQ := (central_endpoint_bounds hp hq hw hw').2
    have hLA := central_firstVariation_bound hc.le hτ.le (le_of_not_ge hleft)
      (le_of_not_ge hright) hA
    have hA' : c*τ^2/8 ≤ A := by
      have hL := sizeTwo_linear_le_half hp hq hw hw'
      change _ ≤ -linear p q w (sizeTwoCorrection p q)
      nlinarith only [hLA, hL]
    have hA0 : 0 ≤ A := (by positivity : 0 ≤ c*τ^2/8).trans hA'
    apply ratio_bound (a := c*τ^2/8) (b := 1/16) (s := 1)
      (by positivity) (by norm_num) hA0
    · simpa using hQ
    · simpa using hA'
    · have h : (1/16)/(c*τ^2/8) = 1/(2*c*τ^2) := by
        field_simp [hc.ne', hτ.ne']
        ring
      rw [h]
      exact le_max_left _ _

theorem sizeTwoRiskRatio_bound {p q w : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hw : 0 < w) (hw' : w < 1) :
    quadratic p q w (sizeTwoCorrection p q) ≤
      sizeTwoRiskRatio p q * (-linear p q w (sizeTwoCorrection p q)) := by
  calc
    _ ≤ (C p q + sizeTwoMix p q)^2 * quadratic p q w a0 :=
      quadratic_sizeTwoCorrection_le hp hq hw hw'
    _ ≤ (C p q + sizeTwoMix p q)^2 *
        (sizeTwoBaseRatio p q * (-linear p q w (sizeTwoCorrection p q))) :=
      mul_le_mul_of_nonneg_left (quadratic_a0_le_sizeTwoBaseRatio hp hq hw hw') (sq_nonneg _)
    _ = _ := by unfold sizeTwoRiskRatio; rw [mul_assoc]

theorem sizeTwoRiskRatio_pos {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    0 < sizeTwoRiskRatio p q := by
  have hp0 := zero_lt_one.trans_le hp
  have hq0 := zero_lt_one.trans_le hq
  have hc := boxConstant_pos hp0 hq0
  have hτ := sizeTwoCutoff_pos p q
  have hη := sizeTwoMix_pos hp0 hq0
  have hC := C_pos hp hq
  have hR : 0 < sizeTwoBaseRatio p q :=
    (show 0 < 1/(2*boxConstant p q*sizeTwoCutoff p q^2) by positivity).trans_le
      (le_max_left _ _)
  unfold sizeTwoRiskRatio
  positivity

theorem sizeTwoStep_pos {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) : 0 < sizeTwoStep p q := by
  unfold sizeTwoStep
  have hN := sizeTwoRiskRatio_pos hp hq
  have hC := C_pos hp hq
  have hη := sizeTwoMix_pos (zero_lt_one.trans_le hp) (zero_lt_one.trans_le hq)
  positivity

theorem sizeTwoStep_weight {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (t : Coordinates) :
    h t + sizeTwoStep p q * sizeTwoCorrection p q t ∈ Icc (0 : ℝ) 1 := by
  apply weight_mem_of_abs_bound (abs_sizeTwoCorrection_le_weight hp hq t)
  rw [abs_of_pos (sizeTwoStep_pos hp hq), sizeTwoStep, div_mul_eq_mul_div, one_mul]
  have hN := sizeTwoRiskRatio_pos hp hq
  have hC := C_pos hp hq
  have hη := sizeTwoMix_pos (zero_lt_one.trans_le hp) (zero_lt_one.trans_le hq)
  exact (div_le_one (by positivity)).2 (by linarith)

/-- Section 6.2, with one explicit step for every positive variance ratio. -/
theorem sizeTwo_normalized_improvement {p q w : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hw : 0 < w) (hw' : w < 1) :
    2*sizeTwoStep p q*linear p q w (sizeTwoCorrection p q) +
      sizeTwoStep p q^2*quadratic p q w (sizeTwoCorrection p q) < 0 := by
  let ε := sizeTwoStep p q
  let N := sizeTwoRiskRatio p q
  let L := linear p q w (sizeTwoCorrection p q)
  let Q := quadratic p q w (sizeTwoCorrection p q)
  have hε : 0 < ε := sizeTwoStep_pos hp hq
  have hN : 0 < N := sizeTwoRiskRatio_pos hp hq
  have hC := C_pos hp hq
  have hη := sizeTwoMix_pos (zero_lt_one.trans_le hp) (zero_lt_one.trans_le hq)
  have hεN : ε*N ≤ 1 := by
    change (1/(1+C p q+sizeTwoMix p q+N))*N ≤ 1
    rw [div_mul_eq_mul_div, one_mul]
    exact (div_le_one (by positivity)).2 (by linarith)
  have hL : L < 0 := (sizeTwo_linear_le_half hp hq hw hw').trans_lt
    (div_neg_of_neg_of_pos (first_variation_negative hp hq hw hw') (by norm_num))
  have hQ : ε*Q ≤ -L := by
    calc
      _ ≤ ε*(N*(-L)) :=
        mul_le_mul_of_nonneg_left (sizeTwoRiskRatio_bound hp hq hw hw') hε.le
      _ = (ε*N)*(-L) := by rw [mul_assoc]
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right hεN (neg_nonneg.mpr hL.le)
  change 2*ε*L + ε^2*Q < 0
  nlinarith only [mul_le_mul_of_nonneg_left hQ hε.le, mul_neg_of_pos_of_neg hε hL]

end
end GraybillDeal
