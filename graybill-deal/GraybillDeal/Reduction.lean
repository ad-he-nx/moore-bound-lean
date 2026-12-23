module

public import GraybillDeal.Model
public import Mathlib.Probability.Independence.Integration

@[expose] public section

set_option backward.isDefEq.respectTransparency false


/-! # Risk reduction under the summary-statistic laws

The inputs are the normalized variance coordinates and the signed normalized difference.
The first coordinate of the residual decomposition is a separate centered noise variable.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal BigOperators

namespace GraybillDeal

noncomputable section

def squareDifference (t : Coordinates) : Coordinates := ![t 0, t 1, (t 2) ^ 2]

def reflectDifference (t : Coordinates) : Coordinates := ![t 0, t 1, -t 2]

@[fun_prop] theorem measurable_squareDifference : Measurable squareDifference := by
  apply measurable_pi_lambda
  intro i
  fin_cases i <;> simp [squareDifference] <;> fun_prop

@[fun_prop] theorem measurable_reflectDifference : Measurable reflectDifference := by
  apply measurable_pi_lambda
  intro i
  fin_cases i <;> simp [reflectDifference] <;> fun_prop

@[simp] theorem squareDifference_reflect (t : Coordinates) :
    squareDifference (reflectDifference t) = squareDifference t := by
  ext i
  fin_cases i <;> simp [squareDifference, reflectDifference]

/-- Hypotheses used by the risk reduction, recorded independently of their eventual
    derivation from the raw normal sampling law. -/
structure SummaryLaws {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (e : Ω → ℝ) (s : Ω → Coordinates) (p q w : ℝ) : Prop where
  measurable_noise : Measurable e
  measurable_stats : Measurable s
  centered : (∫ ω, e ω ∂P) = 0
  noise_sq : Integrable (fun ω => e ω ^ 2) P
  difference_sq : Integrable (fun ω => (s ω 2) ^ 2) P
  independent : e ⟂ᵢ[P] s
  symmetric : (P.map s).map reflectDifference = P.map s
  squared_law : P.map (squareDifference ∘ s) = normalizedLaw p q w

def deviation {Ω : Type*} (e : Ω → ℝ) (s : Ω → Coordinates)
    (w ε : ℝ) (a : Correction) (ω : Ω) : ℝ :=
  e ω + s ω 2 * (h (squareDifference (s ω)) - w + ε * a (squareDifference (s ω)))

private theorem h_sub_bound {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) (t : Coordinates) :
    |h t - w| ≤ 1 := by
  obtain ⟨hl, hu⟩ := h_mem t
  exact abs_le.2 ⟨by linarith [hw.2], by linarith [hw.1]⟩

private theorem integrable_sq_add_mul {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {e d b : Ω → ℝ}
    (he : Measurable e) (hd : Measurable d) (hb : Measurable b)
    (he2 : Integrable (fun ω => e ω ^ 2) P) (hd2 : Integrable (fun ω => d ω ^ 2) P)
    {K : ℝ} (hK : 0 ≤ K) (hbound : ∀ ω, |b ω| ≤ K) :
    Integrable (fun ω => (e ω + d ω * b ω) ^ 2) P := by
  refine ((he2.const_mul 2).add (hd2.const_mul (2 * K ^ 2))).mono'
    (by fun_prop) (Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (e ω + d ω * b ω))]
  simp only [Pi.add_apply]
  have hb2 : b ω ^ 2 ≤ K ^ 2 := by
    nlinarith [sq_abs (b ω), mul_nonneg (sub_nonneg.mpr (hbound ω)) (add_nonneg hK (abs_nonneg (b ω)))]
  have hd2b := mul_le_mul_of_nonneg_left hb2 (sq_nonneg (d ω))
  nlinarith [sq_nonneg (e ω - d ω * b ω)]

private theorem integrable_of_square {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {f : Ω → ℝ} (hm : Measurable f)
    (h2 : Integrable (fun ω => f ω ^ 2) P) : Integrable f P := by
  refine ((integrable_const (1 : ℝ)).add h2).mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun ω => ?_)
  simp only [Real.norm_eq_abs, Pi.add_apply]
  nlinarith [sq_nonneg (|f ω| - 1), sq_abs (f ω)]

private theorem odd_integral_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s : Ω → Coordinates} (hs : Measurable s)
    (hsym : (P.map s).map reflectDifference = P.map s)
    {b : Correction} (hb : Measurable b) :
    (∫ ω, s ω 2 * b (squareDifference (s ω)) ∂P) = 0 := by
  let f : Coordinates → ℝ := fun t => t 2 * b (squareDifference t)
  have hf : Measurable f := (measurable_pi_apply 2).mul (hb.comp measurable_squareDifference)
  have hodd : ∀ t, f (reflectDifference t) = -f t := by
    intro t
    rw [show f (reflectDifference t) = (-t 2) * b (squareDifference (reflectDifference t)) by rfl,
      squareDifference_reflect, neg_mul]
  have hI : (∫ t, f t ∂P.map s) = -(∫ t, f t ∂P.map s) := by
    calc
      (∫ t, f t ∂P.map s) = ∫ t, f t ∂(P.map s).map reflectDifference := by rw [hsym]
      _ = ∫ t, f (reflectDifference t) ∂P.map s :=
        integral_map measurable_reflectDifference.aemeasurable hf.aestronglyMeasurable
      _ = -(∫ t, f t ∂P.map s) := by simp_rw [hodd, integral_neg]
  rw [← integral_map hs.aemeasurable hf.aestronglyMeasurable]
  linarith

/-- The normalized form of Lemma 1, including both squared-integrability assertions. -/
theorem risk_decomposition {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {e : Ω → ℝ} {s : Ω → Coordinates}
    {p q w : ℝ} (laws : SummaryLaws P e s p q w) (hw : w ∈ Icc (0 : ℝ) 1)
    {a : Correction} (ha : Measurable a) {B : ℝ} (hB : 0 ≤ B)
    (hab : ∀ t, |a t| ≤ B) (ε : ℝ) :
    Integrable (deviation e s w ε a) P ∧
    (∫ ω, deviation e s w ε a ω ∂P) = 0 ∧
    Integrable (fun ω => (deviation e s w ε a ω) ^ 2) P ∧
    Integrable (fun ω => (deviation e s w 0 a ω) ^ 2) P ∧
    (∫ ω, (deviation e s w ε a ω) ^ 2 ∂P) -
      (∫ ω, (deviation e s w 0 a ω) ^ 2 ∂P) =
      2 * ε * linear p q w a + ε ^ 2 * quadratic p q w a := by
  let t := squareDifference ∘ s
  let d : Ω → ℝ := fun ω => s ω 2
  let b : Ω → ℝ := fun ω => h (t ω) - w
  let A : Ω → ℝ := a ∘ t
  have hm_t : Measurable t := measurable_squareDifference.comp laws.measurable_stats
  have hm_d : Measurable d := (measurable_pi_apply 2).comp laws.measurable_stats
  have hm_b : Measurable b := (measurable_h.comp hm_t).sub measurable_const
  have hm_A : Measurable A := ha.comp hm_t
  have hm_e := laws.measurable_noise
  have h_b : ∀ ω, |b ω| ≤ 1 := fun ω => h_sub_bound hw (t ω)
  have h_A : ∀ ω, |A ω| ≤ B := fun ω => hab (t ω)
  have hm_bA : Measurable (fun ω => b ω + ε * A ω) :=
    hm_b.add (measurable_const.mul hm_A)
  have hbound : ∀ ω, |b ω + ε * A ω| ≤ 1 + |ε| * B := by
    intro ω
    exact (abs_add_le _ _).trans (add_le_add (h_b ω)
      (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h_A ω) (abs_nonneg _)))
  have hsq := integrable_sq_add_mul hm_e hm_d hm_bA laws.noise_sq laws.difference_sq
    (by positivity) hbound
  have hsq0 := integrable_sq_add_mul hm_e hm_d hm_b laws.noise_sq laws.difference_sq
    (by norm_num) h_b
  have hint : Integrable (deviation e s w ε a) P := integrable_of_square
    (hm_e.add (hm_d.mul hm_bA)) hsq
  have hcenter : (∫ ω, deviation e s w ε a ω ∂P) = 0 := by
    let β : Correction := fun u => h u - w + ε * a u
    have hm_β : Measurable β := (measurable_h.sub measurable_const).add
      (measurable_const.mul ha)
    have hn := integrable_of_square hm_e laws.noise_sq
    have hc : Integrable (fun ω => d ω * β (t ω)) P := by
      convert hint.sub hn using 1
      funext ω
      simp [deviation, d, β, t]
    change (∫ ω, e ω + d ω * β (t ω) ∂P) = 0
    rw [integral_add hn hc, laws.centered, zero_add]
    exact odd_integral_zero laws.measurable_stats laws.symmetric hm_β
  have hq : Integrable (fun ω => d ω ^ 2 * A ω ^ 2) P := by
    refine (laws.difference_sq.const_mul (B ^ 2)).mono' ((hm_d.pow_const 2).mul (hm_A.pow_const 2)).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    have hA2 : A ω ^ 2 ≤ B ^ 2 := by
      nlinarith [sq_abs (A ω), mul_nonneg (sub_nonneg.mpr (h_A ω))
        (add_nonneg hB (abs_nonneg (A ω)))]
    exact (mul_le_mul_of_nonneg_left hA2 (sq_nonneg (d ω))).trans_eq (mul_comm _ _)
  have hl : Integrable (fun ω => d ω ^ 2 * b ω * A ω) P := by
    refine (laws.difference_sq.const_mul B).mono' (((hm_d.pow_const 2).mul hm_b).mul hm_A).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _)]
    calc
      d ω ^ 2 * |b ω| * |A ω| ≤ d ω ^ 2 * 1 * B :=
        mul_le_mul (mul_le_mul_of_nonneg_left (h_b ω) (sq_nonneg _)) (h_A ω)
          (abs_nonneg _) (by positivity)
      _ = B * (s ω 2) ^ 2 := by unfold d; ring
  let g : Coordinates → ℝ := fun u => u 2 * a (squareDifference u)
  have hm_g : Measurable g := (measurable_pi_apply 2).mul (ha.comp measurable_squareDifference)
  have hx : (∫ ω, e ω * (d ω * A ω) ∂P) = 0 := by
    calc
      (∫ ω, e ω * (d ω * A ω) ∂P) = (∫ ω, e ω ∂P) * ∫ ω, d ω * A ω ∂P := by
        exact (laws.independent.comp measurable_id hm_g).integral_fun_mul_eq_mul_integral
          hm_e.aestronglyMeasurable (hm_g.comp laws.measurable_stats).aestronglyMeasurable
      _ = 0 := by rw [laws.centered, zero_mul]
  have hxi : Integrable (fun ω => e ω * (d ω * A ω)) P := by
    refine ((laws.noise_sq.add (laws.difference_sq.const_mul (B ^ 2)))).mono'
      (hm_e.mul (hm_d.mul hm_A)).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    simp only [Real.norm_eq_abs, abs_mul, Pi.add_apply]
    have hpos := mul_nonneg (abs_nonneg (e ω)) (abs_nonneg (d ω))
    have hmul := mul_le_mul_of_nonneg_left (h_A ω) hpos
    change |e ω| * (|d ω| * |A ω|) ≤ e ω ^ 2 + B ^ 2 * d ω ^ 2
    nlinarith [sq_nonneg (|e ω| - B * |d ω|), sq_abs (e ω), sq_abs (d ω)]
  have hL : (∫ ω, d ω ^ 2 * b ω * A ω ∂P) = linear p q w a := by
    unfold linear
    rw [← laws.squared_law, integral_map hm_t.aemeasurable]
    · rfl
    · exact (((measurable_pi_apply 2).mul (measurable_h.sub measurable_const)).mul ha).aestronglyMeasurable
  have hQ : (∫ ω, d ω ^ 2 * A ω ^ 2 ∂P) = quadratic p q w a := by
    unfold quadratic
    rw [← laws.squared_law, integral_map hm_t.aemeasurable]
    · rfl
    · exact ((measurable_pi_apply 2).mul (ha.pow_const 2)).aestronglyMeasurable
  refine ⟨hint, hcenter, hsq, by simpa [deviation, d, b, t] using hsq0, ?_⟩
  have hsq' : Integrable (fun ω => (deviation e s w ε a ω) ^ 2) P := hsq
  have hsq0' : Integrable (fun ω => (deviation e s w 0 a ω) ^ 2) P := by
    simpa [deviation, d, b, t] using hsq0
  rw [← integral_sub hsq' hsq0']
  have heq : (fun ω => (deviation e s w ε a ω) ^ 2 - (deviation e s w 0 a ω) ^ 2) =
    fun ω => (2 * ε * (e ω * (d ω * A ω)) + 2 * ε * (d ω ^ 2 * b ω * A ω)) +
      ε ^ 2 * (d ω ^ 2 * A ω ^ 2) := by
    funext ω
    simp only [deviation, d, A, t, b, Function.comp_apply]
    ring
  have iX := hxi.const_mul (2 * ε)
  have iL := hl.const_mul (2 * ε)
  have iQ := hq.const_mul (ε ^ 2)
  rw [heq]
  calc
    _ = (∫ ω, 2 * ε * (e ω * (d ω * A ω)) + 2 * ε * (d ω ^ 2 * b ω * A ω) ∂P) +
        ∫ ω, ε ^ 2 * (d ω ^ 2 * A ω ^ 2) ∂P := integral_add (iX.add iL) iQ
    _ = _ := by
      rw [integral_add iX iL]
      simp only [integral_const_mul, hx, hL, hQ, mul_zero, zero_add]

@[fun_prop] theorem measurable_sampleMean (m : ℕ) :
    Measurable (sampleMean (m := m)) := by
  unfold sampleMean
  fun_prop

@[fun_prop] theorem measurable_sampleVariance (m : ℕ) :
    Measurable (sampleVariance (m := m)) := by
  unfold sampleVariance
  fun_prop

@[fun_prop] theorem measurable_rawCoordinates (m n : ℕ) :
    Measurable (rawCoordinates (m := m) (n := n)) := by
  apply measurable_pi_lambda
  intro i
  fin_cases i <;> simp [rawCoordinates] <;> fun_prop

theorem measurable_estimator {m n : ℕ} {a : Correction} (ha : Measurable a) (ε : ℝ) :
    Measurable (estimator (m := m) (n := n) a ε) := by
  unfold estimator
  exact ((measurable_sampleMean m).comp measurable_fst).add
    ((((measurable_sampleMean n).comp measurable_snd).sub
      ((measurable_sampleMean m).comp measurable_fst)).mul
      ((measurable_h.comp (measurable_rawCoordinates m n)).add
        (measurable_const.mul (ha.comp (measurable_rawCoordinates m n)))))

theorem estimator_convex {m n : ℕ} {a : Correction} {ε : ℝ}
    (hb : ∀ t, h t + ε * a t ∈ Icc (0 : ℝ) 1) (s : Samples m n) :
    ∃ b ∈ Icc (0 : ℝ) 1,
      estimator a ε s = (1 - b) * sampleMean s.1 + b * sampleMean s.2 := by
  exact ⟨_, hb (rawCoordinates s), by unfold estimator; ring⟩

def normalizedNoise {m n : ℕ} (μ w V : ℝ) (s : Samples m n) : ℝ :=
  (sampleMean s.1 - μ + w * (sampleMean s.2 - sampleMean s.1)) / Real.sqrt V

def normalizedStats {m n : ℕ} (V : ℝ) (s : Samples m n) : Coordinates :=
  ![rawCoordinates s 0 / V, rawCoordinates s 1 / V,
    (sampleMean s.2 - sampleMean s.1) / Real.sqrt V]

theorem squared_normalizedStats {m n : ℕ} {V : ℝ} (hV : 0 < V) (s : Samples m n) :
    squareDifference (normalizedStats V s) = V⁻¹ • rawCoordinates s := by
  have hr : 0 < Real.sqrt V := Real.sqrt_pos.2 hV
  ext i
  fin_cases i <;> simp [squareDifference, normalizedStats, rawCoordinates, Pi.smul_apply, smul_eq_mul]
  · ring
  · ring
  · rw [div_pow, Real.sq_sqrt hV.le]
    ring

theorem estimator_sub_eq {m n : ℕ} {a : Correction} (ha0 : DegreeZero a)
    {V : ℝ} (hV : 0 < V) (μ w ε : ℝ) (s : Samples m n) :
    estimator a ε s - μ =
      Real.sqrt V * deviation (normalizedNoise μ w V) (normalizedStats V) w ε a s := by
  have hr : 0 < Real.sqrt V := Real.sqrt_pos.2 hV
  unfold estimator deviation normalizedNoise
  rw [squared_normalizedStats hV, h_degreeZero _ (inv_pos.2 hV), ha0 _ (inv_pos.2 hV)]
  rw [show normalizedStats V s 2 = (sampleMean s.2 - sampleMean s.1) / Real.sqrt V from rfl]
  field_simp [hr.ne']
  ring

/-- Lemma 1 in the raw data coordinates. Its summary-law hypothesis is the normal-sample bridge. -/
theorem raw_risk_decomposition {m n : ℕ} {P : Measure (Samples m n)} [IsProbabilityMeasure P]
    {μ V p q w : ℝ} (hV : 0 < V) (hw : w ∈ Icc (0 : ℝ) 1)
    (laws : SummaryLaws P (normalizedNoise μ w V) (normalizedStats V) p q w)
    {a : Correction} (ha : Measurable a) (ha0 : DegreeZero a) {K : ℝ} (hK : 0 ≤ K)
    (haK : ∀ t, |a t| ≤ K) (ε : ℝ) :
    Integrable (estimator (m := m) (n := n) a ε) P ∧
    (∫ s, estimator a ε s ∂P) = μ ∧
    Integrable (fun s => (estimator a ε s - μ) ^ 2) P ∧
    Integrable (fun s => (graybillDeal s - μ) ^ 2) P ∧
    (risk P μ (estimator a ε) - risk P μ graybillDeal) / V =
      2 * ε * linear p q w a + ε ^ 2 * quadratic p q w a := by
  let R := normalizedNoise (m := m) (n := n) μ w V
  let U := normalizedStats (m := m) (n := n) V
  let D := deviation R U w ε a
  let D₀ := deviation R U w 0 a
  obtain ⟨iD, eD, iD2, iD₀2, hdiff⟩ := risk_decomposition laws hw ha hK haK ε
  have h₀ (s : Samples m n) : graybillDeal s = estimator a 0 s := by
    simp [graybillDeal, estimator]
  have hE (s : Samples m n) : estimator a ε s = Real.sqrt V * D s + μ := by
    linarith [estimator_sub_eq ha0 hV μ w ε s]
  have hE2 (s : Samples m n) : (estimator a ε s - μ) ^ 2 = V * D s ^ 2 := by
    rw [estimator_sub_eq ha0 hV, mul_pow, Real.sq_sqrt hV.le]
  have hE₀2 (s : Samples m n) : (graybillDeal s - μ) ^ 2 = V * D₀ s ^ 2 := by
    rw [h₀, estimator_sub_eq ha0 hV, mul_pow, Real.sq_sqrt hV.le]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact ((iD.const_mul (Real.sqrt V)).add (integrable_const μ)).congr
      (Eventually.of_forall fun s => (hE s).symm)
  · calc
      _ = ∫ s, Real.sqrt V * D s + μ ∂P := integral_congr_ae (Eventually.of_forall hE)
      _ = _ := by
        rw [integral_add (iD.const_mul (Real.sqrt V)) (integrable_const μ), integral_const_mul]
        change Real.sqrt V * (∫ s, deviation R U w ε a s ∂P) + _ = _
        simp [R, U, eD]
  · exact (iD2.const_mul V).congr (Eventually.of_forall fun s => (hE2 s).symm)
  · exact (iD₀2.const_mul V).congr (Eventually.of_forall fun s => (hE₀2 s).symm)
  · unfold risk
    simp_rw [hE2, hE₀2, integral_const_mul]
    rw [← mul_sub, mul_div_cancel_left₀ _ hV.ne']
    exact hdiff

def totalVariance (m n : ℕ) (vx vy : ℝ≥0) : ℝ := (vx : ℝ) / m + (vy : ℝ) / n

def varianceShare (m n : ℕ) (vx vy : ℝ≥0) : ℝ :=
  ((vx : ℝ) / m) / totalVariance m n vx vy

theorem totalVariance_pos {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {vx vy : ℝ≥0} (hx : 0 < vx) (hy : 0 < vy) :
    0 < totalVariance m n vx vy := by
  have hmx : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hny : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  exact add_pos (div_pos (by exact_mod_cast hx) hmx) (div_pos (by exact_mod_cast hy) hny)

theorem varianceShare_mem {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {vx vy : ℝ≥0} (hx : 0 < vx) (hy : 0 < vy) :
    varianceShare m n vx vy ∈ Ioo (0 : ℝ) 1 := by
  have hV := totalVariance_pos hm hn hx hy
  have hmx : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hny : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hx' : 0 < (vx : ℝ) / m := div_pos (by exact_mod_cast hx) hmx
  have hy' : 0 < (vy : ℝ) / n := div_pos (by exact_mod_cast hy) hny
  exact ⟨div_pos hx' hV, (div_lt_one hV).2 (by unfold totalVariance; linarith)⟩

/-- Lemma 1 for the paper's raw normal experiment, conditional on the stated laws of its
    summaries. This theorem records the exact normalization and residual degrees. -/
theorem normal_risk_decomposition {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {μ : ℝ} {vx vy : ℝ≥0} (hx : 0 < vx) (hy : 0 < vy)
    (laws : SummaryLaws (normalSamples m n μ vx vy)
      (normalizedNoise μ (varianceShare m n vx vy) (totalVariance m n vx vy))
      (normalizedStats (totalVariance m n vx vy))
      (m - 1 : ℕ) (n - 1 : ℕ) (varianceShare m n vx vy))
    {a : Correction} (ha : Measurable a) (ha0 : DegreeZero a) {K : ℝ} (hK : 0 ≤ K)
    (haK : ∀ t, |a t| ≤ K) (ε : ℝ) :
    let P := normalSamples m n μ vx vy
    let w := varianceShare m n vx vy
    let p : ℝ := (m - 1 : ℕ)
    let q : ℝ := (n - 1 : ℕ)
    Integrable (estimator (m := m) (n := n) a ε) P ∧
    (∫ s, estimator a ε s ∂P) = μ ∧
    Integrable (fun s => (estimator a ε s - μ) ^ 2) P ∧
    Integrable (fun s => (graybillDeal s - μ) ^ 2) P ∧
    (risk P μ (estimator a ε) - risk P μ graybillDeal) / totalVariance m n vx vy =
      2 * ε * linear p q w a + ε ^ 2 * quadratic p q w a := by
  letI : IsProbabilityMeasure (normalSamples m n μ vx vy) := by
    unfold normalSamples
    infer_instance
  exact raw_risk_decomposition (totalVariance_pos hm hn hx hy)
    (Ioo_subset_Icc_self (varianceShare_mem hm hn hx hy)) laws ha ha0 hK haK ε

end
end GraybillDeal
