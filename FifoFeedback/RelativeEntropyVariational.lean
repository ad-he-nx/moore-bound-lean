module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import FifoFeedback.KernelInformation
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

@[expose] public section


/-! # Variational formula and weak lower semicontinuity of relative entropy -/

namespace FifoFeedback

open MeasureTheory InformationTheory Filter Set
open scoped ENNReal Topology BoundedContinuousFunction

variable {X : Type*} [MeasurableSpace X]

noncomputable def klTest (P Q : Measure X) (g : X → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((∫ x, g x ∂P) - ∫ x, Real.exp (g x) - 1 ∂Q)

private theorem exp_sub_le (r g : ℝ) (hr : 0 ≤ r) :
    r * g - (Real.exp g - 1) ≤ klFun r := by
  by_cases h0 : r = 0
  · simp [h0, klFun, Real.exp_nonneg]
  have hp := lt_of_le_of_ne hr (Ne.symm h0)
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (g - Real.log r)) hr
  rw [Real.exp_sub, Real.exp_log hp, mul_div_cancel₀ _ h0] at h
  unfold klFun
  nlinarith

private theorem integrable_exp_sub_bounded (Q : Measure X) [IsFiniteMeasure Q]
    {g : X → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ x, |g x| ≤ C) :
    Integrable (fun x => Real.exp (g x) - 1) Q := by
  apply Integrable.of_bound ((hg.exp.sub measurable_const).aestronglyMeasurable) (Real.exp C + 1)
  refine ae_of_all _ fun x => ?_
  rw [Real.norm_eq_abs]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_pos (Real.exp_pos _), abs_one]
  exact add_le_add_left (Real.exp_le_exp.mpr ((le_abs_self _).trans (hC x))) _

theorem klTest_le_klDiv (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {g : X → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ x, |g x| ≤ C) :
    klTest P Q g ≤ klDiv P Q := by
  by_cases htop : klDiv P Q = ⊤
  · simp [htop]
  obtain ⟨hac, hllr⟩ := klDiv_ne_top_iff.mp htop
  have hgi : Integrable g P :=
    Integrable.of_bound hg.aestronglyMeasurable C (ae_of_all _ (by simpa [Real.norm_eq_abs] using hC))
  have hge := integrable_exp_sub_bounded Q hg hC
  rw [klTest, ← integral_toReal_rnDeriv_mul hac, ← integral_sub
    ((integrable_toReal_rnDeriv_mul_iff hac).mpr hgi) hge,
    ← ENNReal.ofReal_toReal htop, toReal_klDiv_eq_integral_klFun hac]
  exact ENNReal.ofReal_le_ofReal (integral_mono
    (((integrable_toReal_rnDeriv_mul_iff hac).mpr hgi).sub hge)
    ((integrable_klFun_rnDeriv_iff hac).mpr hllr)
    (fun x => exp_sub_le _ _ ENNReal.toReal_nonneg))

theorem klDiv_le_of_bounded_measurable_tests (P Q : Measure X) [IsFiniteMeasure P]
    [IsFiniteMeasure Q] {L : ℝ≥0∞}
    (h : ∀ (g : X → ℝ), Measurable g → (∃ C : ℝ, ∀ x, |g x| ≤ C) → klTest P Q g ≤ L) :
    klDiv P Q ≤ L := by
  classical
  by_cases hac : P ≪ Q
  · let r (x : X) := (P.rnDeriv Q x).toReal
    have hr : Measurable r := (Measure.measurable_rnDeriv _ _).ennreal_toReal
    let g (n : ℕ) (x : X) : ℝ :=
      if r x = 0 then -(n : ℝ) else if |Real.log (r x)| ≤ n then Real.log (r x) else 0
    let k (n : ℕ) (x : X) : ℝ≥0∞ :=
      ENNReal.ofReal (if r x = 0 then 1 - Real.exp (-(n : ℝ)) else
        if |Real.log (r x)| ≤ n then klFun (r x) else 0)
    have hgm (n : ℕ) : Measurable (g n) :=
      measurable_const.piecewise (measurableSet_eq_fun hr measurable_const)
        (hr.log.piecewise (measurableSet_le (continuous_abs.measurable.comp hr.log) measurable_const)
          measurable_const)
    have hgb (n : ℕ) (x : X) : |g n x| ≤ n := by
      unfold g
      split_ifs with h₀ h₁
      · rw [abs_neg, Nat.abs_cast]
      · exact h₁
      · simpa only [abs_zero] using (Nat.cast_nonneg (α := ℝ) n)
    have hkm (n : ℕ) : Measurable (k n) :=
      ENNReal.measurable_ofReal.comp
        (measurable_const.piecewise (measurableSet_eq_fun hr measurable_const)
          ((continuous_klFun.measurable.comp hr).piecewise
            (measurableSet_le (continuous_abs.measurable.comp hr.log) measurable_const) measurable_const))
    have hk_nonneg (n : ℕ) (x : X) : 0 ≤
        (if r x = 0 then 1 - Real.exp (-(n : ℝ)) else
          if |Real.log (r x)| ≤ n then klFun (r x) else 0) := by
      split_ifs
      · exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n]))
      · exact klFun_nonneg ENNReal.toReal_nonneg
      · exact le_rfl
    have hk_eq (n : ℕ) (x : X) : r x * g n x - (Real.exp (g n x) - 1) =
        (if r x = 0 then 1 - Real.exp (-(n : ℝ)) else
          if |Real.log (r x)| ≤ n then klFun (r x) else 0) := by
      by_cases hx : r x = 0
      · simp [g, hx]
      by_cases hn : |Real.log (r x)| ≤ n
      · have hp : 0 < r x := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hx)
        simp [g, hx, hn, Real.exp_log hp, klFun]
        ring
      · simp [g, hx, hn]
    have hk_mono : Monotone k := by
      intro m n hmn x
      have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
      apply ENNReal.ofReal_le_ofReal
      by_cases hx : r x = 0
      · simp only [if_pos hx]
        exact sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg hmn')) _
      simp only [if_neg hx]
      split_ifs with hm hn hn
      · exact le_rfl
      · exact False.elim (hn (hm.trans hmn'))
      · exact klFun_nonneg ENNReal.toReal_nonneg
      · exact le_rfl
    have hk_sup (x : X) : (⨆ n, k n x) = ENNReal.ofReal (klFun (r x)) := by
      by_cases hx : r x = 0
      · have hlim : Tendsto (fun n : ℕ => k n x) atTop (𝓝 1) := by
          have he : Tendsto (fun n : ℕ => Real.exp (-(n : ℝ))) atTop (𝓝 0) :=
            Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
          have hu := (ENNReal.continuous_ofReal.tendsto (1 - 0 : ℝ)).comp
            (tendsto_const_nhds.sub he)
          simpa only [k, if_pos hx, Function.comp_def, sub_zero, ENNReal.ofReal_one] using hu
        have hle : ∀ n, k n x ≤ 1 := by
          intro n
          simp only [k, if_pos hx, ← ENNReal.ofReal_one]
          apply ENNReal.ofReal_le_ofReal
          linarith [Real.exp_pos (-(n : ℝ))]
        simpa [hx, klFun] using le_antisymm (iSup_le hle)
          (le_of_tendsto hlim (Eventually.of_forall (fun n => le_iSup (fun j => k j x) n)))
      · obtain ⟨n, hn⟩ := exists_nat_gt |Real.log (r x)|
        apply le_antisymm
        · apply iSup_le
          intro m
          simp only [k, if_neg hx]
          split_ifs <;> simp
        · have hne : k n x = ENNReal.ofReal (klFun (r x)) := by simp [k, hx, hn.le]
          rw [← hne]
          exact le_iSup (fun j => k j x) n
    have hk_int (n : ℕ) : (∫⁻ x, k n x ∂Q) = klTest P Q (g n) := by
      let Z (x : X) := r x * g n x - (Real.exp (g n x) - 1)
      have hgi : Integrable (g n) P := Integrable.of_bound (hgm n).aestronglyMeasurable n
        (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hgb n x)
      have hprod : Integrable (fun x => r x * g n x) Q :=
        (integrable_toReal_rnDeriv_mul_iff hac).mpr hgi
      have hge := integrable_exp_sub_bounded Q (hgm n) (hgb n)
      have hZ : Integrable Z Q := hprod.sub hge
      have hZe (x : X) : ENNReal.ofReal (Z x) = k n x :=
        congrArg ENNReal.ofReal (hk_eq n x)
      simp_rw [← hZe]
      have hZ0 : ∀ᵐ x ∂Q, 0 ≤ Z x := ae_of_all _ fun x => by
        dsimp [Z]
        rw [hk_eq]
        exact hk_nonneg n x
      rw [← ofReal_integral_eq_lintegral_ofReal hZ hZ0]
      rw [klTest, ← integral_toReal_rnDeriv_mul hac (f := g n), ← integral_sub hprod hge]
    rw [klDiv_eq_lintegral_klFun_of_ac hac]
    change (∫⁻ x, ENNReal.ofReal (klFun (r x)) ∂Q) ≤ L
    simp_rw [← hk_sup]
    rw [lintegral_iSup hkm hk_mono]
    exact iSup_le fun n => (hk_int n).trans_le (h (g n) (hgm n) ⟨n, hgb n⟩)
  · rw [klDiv_of_not_ac hac]
    by_contra! hL
    have hL' : L ≠ ⊤ := hL.ne
    have hb : ∃ B : Set X, MeasurableSet B ∧ Q B = 0 ∧ P B ≠ 0 := by
      by_contra! hn
      exact hac (Measure.AbsolutelyContinuous.mk fun B hB hQB => hn B hB hQB)
    obtain ⟨B, hB, hQB, hPB⟩ := hb
    have hPpos : 0 < P.real B := ENNReal.toReal_pos hPB (measure_ne_top _ _)
    let C := (L.toReal + 1) / P.real B
    have hC : 0 ≤ C := by dsimp [C]; positivity
    let g := B.indicator (fun (_ : X) => C)
    have hm : Measurable g := measurable_const.indicator hB
    have hg (x : X) : |g x| ≤ C := by
      by_cases hx : x ∈ B <;> simp [g, hx, abs_of_nonneg hC, hC]
    have hQint : (∫ x, Real.exp (g x) - 1 ∂Q) = 0 := by
      apply integral_eq_zero_of_ae
      have hc : ∀ᵐ x ∂Q, x ∉ B := ae_iff.mpr (by simpa using hQB)
      filter_upwards [hc] with x hx
      simp [g, hx]
    have hPint : (∫ x, g x ∂P) = L.toReal + 1 := by
      rw [integral_indicator hB, setIntegral_const, smul_eq_mul]
      change P.real B * ((L.toReal + 1) / P.real B) = L.toReal + 1
      field_simp
    have ht := h g hm ⟨C, hg⟩
    rw [klTest, hQint, hPint, sub_zero] at ht
    have hh := ENNReal.toReal_mono hL' ht
    rw [ENNReal.toReal_ofReal (by positivity)] at hh
    linarith


section WeakConvergence

variable [TopologicalSpace X] [NormalSpace X] [BorelSpace X]

private theorem continuous_test_approx (P Q : Measure X) [IsFiniteMeasure P] [IsFiniteMeasure Q]
    [(P + Q).WeaklyRegular] {g : X → ℝ} (hg : Measurable g)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ x, |g x| ≤ C) :
    ∃ f : ℕ → X →ᵇ ℝ, Tendsto (fun n => klTest P Q (f n)) atTop (𝓝 (klTest P Q g)) := by
  let μ := P + Q
  have hgi : Integrable g μ := Integrable.of_bound hg.aestronglyMeasurable C
    (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hb x)
  let δ (n : ℕ) : ℝ≥0∞ := ENNReal.ofReal (1 / ((n : ℝ) + 1))
  have hδ (n : ℕ) : δ n ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity))
  choose f hf _ using fun n : ℕ =>
    (memLp_one_iff_integrable.mpr hgi).exists_boundedContinuous_eLpNorm_sub_le
      ENNReal.one_ne_top (hδ n)
  have hδlim : Tendsto δ atTop (𝓝 0) := by
    have he := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp
      (tendsto_add_atTop_nat 1)
    simpa only [δ, Function.comp_def, Nat.cast_add, Nat.cast_one, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp he
  have hlp : Tendsto (fun n => eLpNorm ((f n : X → ℝ) - g) 1 μ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hδlim (fun _ => zero_le)
      (fun n => by rw [eLpNorm_sub_comm]; exact hf n)
  have hmeas := tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hlp
  obtain ⟨r, _, hr⟩ := hmeas.exists_seq_tendsto_ae
  let clip (t : ℝ) := max (-C) (min C t)
  have hclip : Continuous clip := continuous_const.max (continuous_const.min continuous_id)
  have hclip_bd (t : ℝ) : |clip t| ≤ C :=
    abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hclip_eq (x : X) : clip (g x) = g x := by
    obtain ⟨h₁, h₂⟩ := abs_le.mp (hb x)
    simp [clip, min_eq_right h₂, max_eq_right h₁]
  let F (n : ℕ) : X →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun x => clip (f (r n) x), hclip.comp (f (r n)).continuous⟩ (2 * C) (fun x y => by
      rw [Real.dist_eq]
      change |clip (f (r n) x) - clip (f (r n) y)| ≤ 2 * C
      have h := (abs_sub (clip (f (r n) x)) (clip (f (r n) y))).trans
        (add_le_add (hclip_bd _) (hclip_bd _))
      linarith)
  have hFbd (n : ℕ) (x : X) : |F n x| ≤ C := hclip_bd _
  have hF : ∀ᵐ x ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (g x)) := by
    filter_upwards [hr] with x hx
    change Tendsto (fun n => clip (f (r n) x)) atTop (𝓝 (g x))
    rw [← hclip_eq x]
    exact (hclip.tendsto (g x)).comp hx
  obtain ⟨hP, hQ⟩ := ae_add_measure_iff.mp hF
  have hPi := tendsto_integral_of_dominated_convergence (μ := P) (fun _ => C)
    (fun n => (F n).continuous.aestronglyMeasurable) (integrable_const _)
    (fun n => ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hFbd n x) hP
  have hQi := tendsto_integral_of_dominated_convergence (μ := Q) (fun _ => Real.exp C + 1)
    (fun n => ((F n).continuous.rexp.sub continuous_const).aestronglyMeasurable)
    (integrable_const _) (fun n => ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]
      refine (abs_sub _ _).trans ?_
      rw [abs_of_pos (Real.exp_pos _), abs_one]
      exact add_le_add_left (Real.exp_le_exp.mpr ((le_abs_self _).trans (hFbd n x))) _)
    (f := fun x => Real.exp (g x) - 1) (by
      filter_upwards [hQ] with x hx
      exact ((Real.continuous_exp.tendsto (g x)).comp hx).sub tendsto_const_nhds)
  exact ⟨F, (ENNReal.continuous_ofReal.tendsto _).comp (hPi.sub hQi)⟩

theorem klDiv_le_of_boundedContinuous_tests (P Q : Measure X) [IsFiniteMeasure P]
    [IsFiniteMeasure Q] [(P + Q).WeaklyRegular] {L : ℝ≥0∞}
    (h : ∀ g : X →ᵇ ℝ, klTest P Q g ≤ L) : klDiv P Q ≤ L := by
  apply klDiv_le_of_bounded_measurable_tests P Q
  intro g hg hb
  obtain ⟨C, hC⟩ := hb
  obtain ⟨f, hf⟩ := continuous_test_approx P Q hg (le_max_right C 0)
    (fun x => (hC x).trans (le_max_left C 0))
  exact le_of_tendsto hf (Eventually.of_forall fun n => h (f n))

private theorem klTest_tendsto {ι : Type*} {l : Filter ι}
    {P Q : ProbabilityMeasure X} {Pₙ Qₙ : ι → ProbabilityMeasure X}
    (hP : Tendsto Pₙ l (𝓝 P)) (hQ : Tendsto Qₙ l (𝓝 Q)) (f : X →ᵇ ℝ) :
    Tendsto (fun n => klTest (Pₙ n : Measure X) (Qₙ n : Measure X) f) l
      (𝓝 (klTest (P : Measure X) (Q : Measure X) f)) := by
  let e : X →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun x => Real.exp (f x) - 1, f.continuous.rexp.sub continuous_const⟩
    (2 * (Real.exp ‖f‖ + 1)) (fun x y => by
      have hb (z : X) : |Real.exp (f z) - 1| ≤ Real.exp ‖f‖ + 1 := by
        refine (abs_sub _ _).trans ?_
        rw [abs_of_pos (Real.exp_pos _), abs_one]
        exact add_le_add_left (Real.exp_le_exp.mpr ((le_abs_self _).trans
          (by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm z))) _
      rw [Real.dist_eq]
      change |(Real.exp (f x) - 1) - (Real.exp (f y) - 1)| ≤ 2 * (Real.exp ‖f‖ + 1)
      linarith [(abs_sub (Real.exp (f x) - 1) (Real.exp (f y) - 1)).trans (add_le_add (hb x) (hb y))])
  have hp := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hP) f
  have hq := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hQ) e
  exact (ENNReal.continuous_ofReal.tendsto _).comp (hp.sub hq)

/-- Weak limits preserve an eventual upper bound on relative entropy. -/
theorem klDiv_le_of_weak_tendsto {ι : Type*} {l : Filter ι} [NeBot l]
    {P Q : ProbabilityMeasure X} {Pₙ Qₙ : ι → ProbabilityMeasure X}
    [((P : Measure X) + (Q : Measure X)).WeaklyRegular]
    (hP : Tendsto Pₙ l (𝓝 P)) (hQ : Tendsto Qₙ l (𝓝 Q))
    {L : ℝ≥0∞} (h : ∀ᶠ n in l, klDiv (Pₙ n : Measure X) (Qₙ n : Measure X) ≤ L) :
    klDiv (P : Measure X) (Q : Measure X) ≤ L := by
  apply klDiv_le_of_boundedContinuous_tests
  intro g
  apply le_of_tendsto (klTest_tendsto hP hQ g)
  filter_upwards [h] with n hn
  exact (klTest_le_klDiv _ _ g.continuous.measurable
    (fun x => by simpa only [Real.norm_eq_abs] using g.norm_coe_le_norm x)).trans hn

end WeakConvergence

end FifoFeedback
