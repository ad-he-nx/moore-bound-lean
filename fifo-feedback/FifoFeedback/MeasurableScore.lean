module

public import FifoFeedback.RelativeEntropyVariational
public import FifoFeedback.MeasurablePacking
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section


/-! # Bounded likelihood tests for channels on measurable alphabets -/

namespace FifoFeedback

open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open scoped NNReal ENNReal Topology

theorem exists_bounded_channel_score {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure (X × Y)) (U : Measure X) (Q : Measure Y)
    [IsProbabilityMeasure P] [IsProbabilityMeasure U] [IsProbabilityMeasure Q]
    (hU : P.fst = U) {r : ℝ} (hr : 0 ≤ r) (hI : ENNReal.ofReal r < klDiv P (U.prod Q)) :
    ∃ (g : X × Y → ℝ), Measurable g ∧ (∃ C : ℝ, ∀ z, |g z| ≤ C) ∧
      r < (∫ z, g z ∂P) ∧
      ∀ x, (∫⁻ y, ENNReal.ofReal (Real.exp (g (x, y))) ∂Q) = 1 := by
  have hx : ∃ f : X × Y → ℝ, Measurable f ∧ (∃ C : ℝ, ∀ z, |f z| ≤ C) ∧
      ENNReal.ofReal r < klTest P (U.prod Q) f := by
    by_contra! h
    exact (not_le_of_gt hI) (klDiv_le_of_bounded_measurable_tests _ _
      (fun f hf hb => h f hf hb))
  obtain ⟨f, hf, ⟨C, hC⟩, htest⟩ := hx
  let Z (x : X) : ℝ := ∫ y, Real.exp (f (x, y)) ∂Q
  have hfm : Measurable (fun z : X × Y => Real.exp (f z)) := hf.exp
  have hE (x : X) : Integrable (fun y => Real.exp (f (x, y))) Q :=
    Integrable.of_bound (hfm.comp measurable_prodMk_left).aestronglyMeasurable (Real.exp C)
      (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hC (x, y))))
  have hupper (x : X) : Z x ≤ Real.exp C := by
    calc
      _ ≤ ∫ _ : Y, Real.exp C ∂Q :=
        integral_mono (hE x) (integrable_const _) (fun y => Real.exp_le_exp.mpr
          ((le_abs_self _).trans (hC (x, y))))
      _ = _ := by simp
  have hlower (x : X) : Real.exp (-C) ≤ Z x := by
    calc
      _ = ∫ _ : Y, Real.exp (-C) ∂Q := by simp
      _ ≤ _ := integral_mono (integrable_const _) (hE x)
        (fun y => Real.exp_le_exp.mpr (abs_le.mp (hC (x, y))).1)
  have hZpos (x : X) : 0 < Z x := (Real.exp_pos _).trans_le (hlower x)
  have hZm : Measurable Z := (hfm.stronglyMeasurable.integral_prod_right' (ν := Q)).measurable
  have hlog (x : X) : |Real.log (Z x)| ≤ C := by
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have h := Real.log_le_log (Real.exp_pos _) (hlower x)
      rwa [Real.log_exp] at h
    · have h := Real.log_le_log (hZpos x) (hupper x)
      rwa [Real.log_exp] at h
  let g (z : X × Y) := f z - Real.log (Z z.1)
  have hg : Measurable g := hf.sub (hZm.log.comp measurable_fst)
  have hgb (z : X × Y) : |g z| ≤ 2 * C :=
    (abs_sub _ _).trans ((add_le_add (hC z) (hlog z.1)).trans (by ring_nf; rfl))
  have hfi : Integrable f P := Integrable.of_bound hf.aestronglyMeasurable C
    (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hC z)
  have hZi : Integrable (fun z : X × Y => Real.log (Z z.1)) P :=
    Integrable.of_bound (hZm.log.comp measurable_fst).aestronglyMeasurable C
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hlog z.1)
  have hlogI : (∫ z, Real.log (Z z.1) ∂P) ≤
      ∫ z, Real.exp (f z) - 1 ∂U.prod Q := by
    rw [← integral_map measurable_fst.aemeasurable hZm.log.aestronglyMeasurable,
      show P.map Prod.fst = U from hU]
    have hbound : ∀ z : X × Y, ‖Real.exp (f z) - 1‖ ≤ Real.exp C + 1 := by
      intro z
      rw [Real.norm_eq_abs]
      refine (abs_sub _ _).trans ?_
      rw [abs_of_pos (Real.exp_pos _), abs_one]
      exact add_le_add_left (Real.exp_le_exp.mpr ((le_abs_self _).trans (hC z))) _
    have hi : Integrable (fun z : X × Y => Real.exp (f z) - 1) (U.prod Q) :=
      Integrable.of_bound (hfm.sub measurable_const).aestronglyMeasurable _ (ae_of_all _ hbound)
    rw [integral_prod _ hi]
    have he (x : X) : (∫ y, Real.exp (f (x, y)) - 1 ∂Q) = Z x - 1 := by
      rw [integral_sub (hE x) (integrable_const _), integral_const, probReal_univ, one_smul]
    simp_rw [he]
    exact integral_mono (Integrable.of_bound hZm.log.aestronglyMeasurable C
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hlog x))
      (hi.integral_prod_left.congr (ae_of_all _ he))
      (fun x => Real.log_le_sub_one_of_pos (hZpos x))
  refine ⟨g, hg, ⟨2 * C, hgb⟩, ?_, ?_⟩
  · rw [klTest] at htest
    have hp := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr).mp htest
    change r < ∫ z, (f z - Real.log (Z z.1)) ∂P
    rw [integral_sub hfi hZi]
    linarith
  · intro x
    let G (y : Y) := Real.exp (f (x, y)) / Z x
    have hG : Integrable G Q := (hE x).div_const _
    have hG0 : ∀ᵐ y ∂Q, 0 ≤ G y := ae_of_all _ fun y =>
      div_nonneg (Real.exp_nonneg _) (hZpos x).le
    have hEx (y : Y) : Real.exp (g (x, y)) = G y := by
      simp [g, G, Real.exp_sub, Real.exp_log (hZpos x)]
    simp_rw [hEx]
    rw [← ofReal_integral_eq_lintegral_ofReal hG hG0,
      show (∫ y, G y ∂Q) = 1 from by dsimp [G]; rw [integral_div, ← show Z x = _ from rfl,
        div_self (hZpos x).ne'], ENNReal.ofReal_one]

theorem threshold_measure_le_of_exponential_test {Y : Type*} [MeasurableSpace Y]
    (Q : Measure Y) {g : Y → ℝ} (hg : Measurable g) {τ : ℝ}
    (h : (∫⁻ y, ENNReal.ofReal (Real.exp (g y)) ∂Q) ≤ 1) :
    Q {y | τ ≤ g y} ≤ ENNReal.ofReal (Real.exp (-τ)) := by
  have hset : {y | τ ≤ g y} =
      {y | ENNReal.ofReal (Real.exp τ) ≤ ENNReal.ofReal (Real.exp (g y))} := by
    ext y
    simp only [mem_ofPred_eq, ENNReal.ofReal_le_ofReal_iff (Real.exp_nonneg _), Real.exp_le_exp]
  have hm := mul_meas_ge_le_lintegral (μ := Q) hg.exp.ennreal_ofReal (ENNReal.ofReal (Real.exp τ))
  rw [← hset] at hm
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr (Real.exp_pos τ)).ne'
    ENNReal.ofReal_ne_top).mp
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, add_neg_cancel, Real.exp_zero,
    ENNReal.ofReal_one]
  exact hm.trans h

theorem eventual_measurable_packing {X Y : ℕ → Type*}
    [∀ n, MeasurableSpace (X n)] [∀ n, MeasurableSpace (Y n)]
    (P : (n : ℕ) → Measure (X n)) [∀ n, IsProbabilityMeasure (P n)]
    (K : (n : ℕ) → Kernel (X n) (Y n)) [∀ n, IsMarkovKernel (K n)]
    (G : (n : ℕ) → Set (X n)) (hGm : ∀ n, MeasurableSet (G n))
    (T : (n : ℕ) → X n → Set (Y n))
    (hTm : ∀ n, MeasurableSet {z : X n × Y n | z.2 ∈ T n z.1})
    {c ε : ℝ≥0∞} (hc : 0 < c) (hε : 0 < ε)
    (hG : ∀ᶠ n : ℕ in atTop, c ≤ P n (G n))
    {r τ : ℝ} (hr : 0 < r) (hτr : r < τ)
    (hBound : ∀ n x, (K n ∘ₘ P n) (T n x) ≤ ENNReal.ofReal (Real.exp (-(n : ℝ) * τ)))
    (hlimit : Tendsto (fun n : ℕ => ∫⁻ x, K n x (T n x)ᶜ ∂P n) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, ∃ (M : ℕ) (word : Fin (M + 1) → X n)
      (decode : Y n → Fin (M + 1)), Measurable decode ∧ (∀ i, word i ∈ G n) ∧
      (∀ i, K n (word i) {y | decode y ≠ i} ≤ ε) ∧
      (n : ℝ) * r < Real.log ((M + 1 : ℕ) : ℝ) := by
  let q := ε * c * ENNReal.ofReal (1 / 4)
  have hq : 0 < q := ENNReal.mul_pos (ENNReal.mul_pos hε.ne' hc.ne').ne'
    ((ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 1 / 4))).ne'
  let M (n : ℕ) := ⌊Real.exp ((n : ℝ) * r)⌋₊
  let a (n : ℕ) := ENNReal.ofReal (Real.exp (-(n : ℝ) * τ))
  have hrate : ∀ᶠ n : ℕ in atTop, ((M n + 1 : ℕ) : ℝ≥0∞) * a n < q := by
    have hratio : Real.exp (r - τ) < 1 := by
      rw [← Real.exp_zero, Real.exp_lt_exp]; linarith
    have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_nonneg _) hratio).const_mul (2 : ℝ)
    rw [mul_zero] at hl
    have hreal := ((ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp hl).eventually_lt_const
      (show ENNReal.ofReal 0 < q by simpa using hq)
    filter_upwards [hreal] with n hn
    change ENNReal.ofReal (2 * Real.exp (r - τ) ^ n) < q at hn
    dsimp only [a]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    apply lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ?_) hn
    have he : 1 ≤ Real.exp ((n : ℝ) * r) :=
      by simpa using Real.exp_le_exp.mpr (mul_nonneg (Nat.cast_nonneg n) hr.le)
    have hM := Nat.floor_le (Real.exp_nonneg ((n : ℝ) * r))
    have heq : 2 * Real.exp ((n : ℝ) * r) * Real.exp (-(n : ℝ) * τ) =
        2 * Real.exp (r - τ) ^ n := by
      rw [mul_assoc, ← Real.exp_add, ← Real.exp_nat_mul]
      congr 2
      ring
    rw [← heq]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
    push_cast
    dsimp [M]
    linarith
  filter_upwards [hG, hlimit.eventually_lt_const hq, hrate] with n hgn hfn hpn
  have hval : (∫⁻ x, K n x (T n x)ᶜ ∂P n) + ((M n + 1 : ℕ) : ℝ≥0∞) * a n <
      ε * P n (G n) := by
    refine (ENNReal.add_lt_add hfn hpn).trans_le ?_
    have heq : q + q ≤ ε * c := by
      dsimp [q]
      rw [← mul_add, ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)]
      simpa only [mul_one, ENNReal.ofReal_one] using
        (mul_le_mul' (le_refl (ε * c)) (ENNReal.ofReal_le_ofReal (by norm_num :
          (1 / 4 : ℝ) + 1 / 4 ≤ 1)))
    exact heq.trans (mul_le_mul' le_rfl hgn)
  obtain ⟨word, decode, hm, hw, he⟩ := measurable_one_shot_packing (P n) (K n) (T n) (hTm n)
    (hGm n) (Nat.succ_pos (M n)) (hBound n) hval
  refine ⟨M n, word, decode, hm, hw, he, ?_⟩
  have h := Real.log_lt_log (Real.exp_pos ((n : ℝ) * r))
    (Nat.lt_floor_add_one (Real.exp ((n : ℝ) * r)))
  rw [Real.log_exp, ← Nat.cast_succ] at h
  exact h

end FifoFeedback
