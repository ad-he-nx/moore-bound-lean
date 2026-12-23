module

public import FifoFeedback.ContinuousSparse

@[expose] public section


/-! # Likelihood tests for sparse no-feedback codes -/

namespace FifoFeedback

open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open scoped ENNReal NNReal Topology

def continuousSparseProduce (L : ℝ≥0) {n : ℕ} (w s : ContinuousBlock n) : ContinuousBlock n :=
  continuousDeparture (continuousSparseArrivals L w) s

theorem measurable_continuousSparseProduce (L : ℝ≥0) (n : ℕ) :
    Measurable (fun z : ContinuousBlock n × ContinuousBlock n => continuousSparseProduce L z.1 z.2) :=
  (measurable_continuousDeparture n).comp
    (((measurable_continuousSparseArrivals L n).comp measurable_fst).prodMk measurable_snd)

noncomputable def continuousSparseJoint (U F : Measure ℝ≥0) (n : ℕ) :
    Measure (ContinuousBlock n × ContinuousBlock n) :=
  (continuousServices U n).prod (continuousServices F n)

instance continuousSparseJoint_isProbabilityMeasure (U F : Measure ℝ≥0) [IsProbabilityMeasure U] [IsProbabilityMeasure F] (n : ℕ) :
    IsProbabilityMeasure (continuousSparseJoint U F n) :=
  inferInstanceAs (IsProbabilityMeasure ((continuousServices U n).prod (continuousServices F n)))

theorem continuousSparseProduce_succ {n : ℕ} (L : ℝ≥0) (w s : ContinuousBlock (n + 1)) :
    (continuousSparseProduce L w s).1 = continuousSparseProduce L w.1 s.1 := rfl

theorem continuousSparse_joint_succ (U F : Measure ℝ≥0)
    [IsProbabilityMeasure U] [IsProbabilityMeasure F] (n : ℕ) :
    MeasurePreserving (fun z : ContinuousBlock (n + 1) × ContinuousBlock (n + 1) =>
      ((z.1.1, z.2.1), (z.1.2, z.2.2))) (continuousSparseJoint U F (n + 1))
      ((continuousSparseJoint U F n).prod (U.prod F)) :=
  measurePreserving_shuffle (continuousServices U n) U (continuousServices F n) F

theorem continuousSparseDecodeScore_abs (L : ℝ≥0) (g : ℝ≥0 × ℝ≥0 → ℝ) {C : ℝ}
    (hC : 0 ≤ C) (hb : ∀ z, |g z| ≤ C) {n : ℕ} (w d : ContinuousBlock n) :
    |continuousSparseDecodeScore L g w d| ≤ (n : ℝ) * C := by
  induction n with
  | zero => simp [continuousSparseDecodeScore]
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul]
    simp only [continuousSparseDecodeScore]
    refine (abs_add_le _ _).trans (add_le_add (ih w.1 d.1) ?_)
    split
    · apply hb
    · simpa using hC

theorem continuousSparse_false_test (U F : Measure ℝ≥0)
    [IsProbabilityMeasure U] [IsProbabilityMeasure F]
    (L : ℝ≥0) {g : ℝ≥0 × ℝ≥0 → ℝ} (hg : Measurable g)
    (hE : ∀ x, (∫⁻ y, ENNReal.ofReal (Real.exp (g (x, y))) ∂continuousAdditiveOutput U F) = 1)
    (n : ℕ) (x : ContinuousBlock n) :
    (∫⁻ z, ENNReal.ofReal (Real.exp (continuousSparseDecodeScore L g x
      (continuousSparseProduce L z.1 z.2))) ∂continuousSparseJoint U F n) = 1 := by
  induction n with
  | zero =>
    simp only [continuousSparseDecodeScore, Real.exp_zero, ENNReal.ofReal_one, lintegral_const, one_mul]
    exact (continuousSparseJoint_isProbabilityMeasure U F 0).measure_univ
  | succ n ih =>
    let J := continuousSparseJoint U F n
    let H := U.prod F
    let R := ContinuousBlock n × ContinuousBlock n
    let V (p : R) := continuousSparseProduce L p.1 p.2
    let t := ((n + 1 : ℕ) : ℝ≥0) * L
    let A (p : R) := ENNReal.ofReal (Real.exp (continuousSparseDecodeScore L g x.1 (V p)))
    let e (z : R × (ℝ≥0 × ℝ≥0)) := ENNReal.ofReal (Real.exp
      (if continuousLast (V z.1) ≤ t then g (x.2, z.2.1 + z.2.2) else 0))
    have hV : Measurable V := measurable_continuousSparseProduce L n
    have hA : Measurable A := (((measurable_continuousSparseDecodeScore L hg n).comp
      (measurable_const.prodMk hV)).exp).ennreal_ofReal
    have he : Measurable e := (Measurable.ite
      (measurableSet_le ((measurable_continuousLast n).comp (hV.comp measurable_fst)) measurable_const)
      (hg.comp (measurable_const.prodMk ((measurable_fst.comp measurable_snd).add
        (measurable_snd.comp measurable_snd)))) measurable_const).exp.ennreal_ofReal
    let f (z : R × (ℝ≥0 × ℝ≥0)) := A z.1 * e z
    have hf : Measurable f := (hA.comp measurable_fst).mul he
    have hs := continuousSparse_joint_succ U F n
    calc
      _ = ∫⁻ z, f z ∂J.prod H := by
        rw [← hs.map_eq, lintegral_map hf hs.measurable]
        apply lintegral_congr
        intro z
        unfold f A e
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
        congr 2
        change continuousSparseDecodeScore L g x.1 (V (z.1.1, z.2.1)) +
          (if continuousLast (V (z.1.1, z.2.1)) ≤ t then
            g (x.2, (continuousSparseProduce L z.1 z.2).2 - t) else 0) = _
        split
        · rename_i h
          have ho : (continuousSparseProduce L z.1 z.2).2 - t = z.1.2 + z.2.2 :=
            continuousSparse_observation L z.1 z.2 h
          rw [ho]
        · rfl
      _ = _ := by
        rw [lintegral_prod _ hf.aemeasurable]
        have h (p : R) : (∫⁻ z, f (p, z) ∂H) = A p := by
          have hsec : Measurable (fun z : ℝ≥0 × ℝ≥0 => e (p, z)) := he.comp measurable_prodMk_left
          change (∫⁻ z, A p * e (p, z) ∂H) = _
          rw [lintegral_const_mul _ hsec]
          suffices (∫⁻ z, e (p, z) ∂H) = 1 by rw [this, mul_one]
          by_cases hp : continuousLast (V p) ≤ t
          · have hfun : Measurable (fun y : ℝ≥0 => ENNReal.ofReal (Real.exp (g (x.2, y)))) :=
              (hg.comp measurable_prodMk_left).exp.ennreal_ofReal
            have hadd : Measurable (fun z : ℝ≥0 × ℝ≥0 => z.1 + z.2) := measurable_fst.add measurable_snd
            simp only [e, if_pos hp]
            rw [← lintegral_map hfun hadd]
            exact hE x.2
          · simp [e, hp, H]
        simp_rw [h]
        exact ih x.1

private theorem integrable_of_abs_bound {X : Type*} [MeasurableSpace X] {P : Measure X}
    [IsProbabilityMeasure P] {f : X → ℝ} (hf : Measurable f) (B : ℝ) (hB : ∀ x, |f x| ≤ B) :
    Integrable f P := Integrable.of_bound hf.aestronglyMeasurable B
  (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hB x)

/-- The centered score of the selected observations has variance at most linear
in the number of packets. The selection at each step depends on the past. -/
theorem continuousSparse_centered_secondMoment (U F : Measure ℝ≥0)
    [IsProbabilityMeasure U] [IsProbabilityMeasure F]
    (L : ℝ≥0) {g : ℝ≥0 × ℝ≥0 → ℝ} (hg : Measurable g) {C : ℝ}
    (hC : 0 ≤ C) (hb : ∀ z, |g z| ≤ C)
    (hmean : (∫ z : ℝ≥0 × ℝ≥0, g (z.1, z.1 + z.2) ∂U.prod F) = 0) (n : ℕ) :
    (∫ z, (continuousSparseDecodeScore L g z.1 (continuousSparseProduce L z.1 z.2)) ^ 2
      ∂continuousSparseJoint U F n) ≤ (n : ℝ) * C ^ 2 := by
  induction n with
  | zero => simp [continuousSparseDecodeScore]
  | succ n ih =>
    let J := continuousSparseJoint U F n
    let H := U.prod F
    let R := ContinuousBlock n × ContinuousBlock n
    let V (p : R) := continuousSparseProduce L p.1 p.2
    let t := ((n + 1 : ℕ) : ℝ≥0) * L
    let A (p : R) := continuousSparseDecodeScore L g p.1 (V p)
    let e (z : R × (ℝ≥0 × ℝ≥0)) :=
      if continuousLast (V z.1) ≤ t then g (z.2.1, z.2.1 + z.2.2) else 0
    have hV : Measurable V := measurable_continuousSparseProduce L n
    have hA : Measurable A := (measurable_continuousSparseDecodeScore L hg n).comp
      (measurable_fst.prodMk hV)
    have he : Measurable e := Measurable.ite
      (measurableSet_le ((measurable_continuousLast n).comp (hV.comp measurable_fst)) measurable_const)
      (hg.comp ((measurable_fst.comp measurable_snd).prodMk ((measurable_fst.comp measurable_snd).add
        (measurable_snd.comp measurable_snd)))) measurable_const
    let f (z : R × (ℝ≥0 × ℝ≥0)) := (A z.1 + e z) ^ 2
    have hf : Measurable f := ((hA.comp measurable_fst).add he).pow_const _
    have hAb (p : R) : |A p| ≤ (n : ℝ) * C := continuousSparseDecodeScore_abs L g hC hb p.1 (V p)
    have heb (z : R × (ℝ≥0 × ℝ≥0)) : |e z| ≤ C := by
      unfold e
      split
      · apply hb
      · simpa using hC
    have hb₂ {x c : ℝ} (hx : |x| ≤ c) : |x ^ 2| ≤ c ^ 2 := by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hx _
    have hfi : Integrable f (J.prod H) := integrable_of_abs_bound hf (((n : ℝ) * C + C) ^ 2) fun z =>
      hb₂ ((abs_add_le _ _).trans (add_le_add (hAb z.1) (heb z)))
    have hcenter (p : R) : (∫ z, e (p, z) ∂H) = 0 := by
      by_cases hp : continuousLast (V p) ≤ t
      · simpa only [e, if_pos hp] using hmean
      · simp [e, hp]
    have hlocal (p : R) : (∫ z, f (p, z) ∂H) ≤ (A p) ^ 2 + C ^ 2 := by
      have hme : Measurable (fun z : ℝ≥0 × ℝ≥0 => e (p, z)) := he.comp measurable_prodMk_left
      have hei := integrable_of_abs_bound (P := H) hme C (fun z => heb (p, z))
      have hsq := integrable_of_abs_bound (P := H) (hme.pow_const (2 : ℕ)) (C ^ 2)
        (fun z => hb₂ (heb (p, z)))
      have hsplit (z : ℝ≥0 × ℝ≥0) : f (p, z) = ((A p) ^ 2 + (2 * A p) * e (p, z)) + (e (p, z)) ^ 2 := by
        dsimp [f]
        ring
      simp_rw [hsplit]
      let A₀ : (ℝ≥0 × ℝ≥0) → ℝ := fun _ => (A p) ^ 2
      let A₁ : (ℝ≥0 × ℝ≥0) → ℝ := fun z => (2 * A p) * e (p, z)
      have hA₀ : Integrable A₀ H := integrable_const _
      have hA₁ : Integrable A₁ H := hei.const_mul _
      change (∫ z, (A₀ + A₁) z + (e (p, z)) ^ 2 ∂H) ≤ _
      rw [integral_add (hA₀.add hA₁) hsq]
      change (∫ z, A₀ z + A₁ z ∂H) + (∫ z, e (p, z) ^ 2 ∂H) ≤ _
      rw [integral_add hA₀ hA₁]
      dsimp only [A₀, A₁]
      rw [integral_const, probReal_univ, one_smul,
        integral_const_mul, hcenter, mul_zero, add_zero]
      refine add_le_add le_rfl ?_
      calc
        _ ≤ ∫ _ : ℝ≥0 × ℝ≥0, C ^ 2 ∂H := integral_mono hsq (integrable_const _) fun z =>
          (le_abs_self _).trans (hb₂ (heb (p, z)))
        _ = _ := by simp
    have hs := continuousSparse_joint_succ U F n
    calc
      _ = ∫ z, f z ∂J.prod H := by
        rw [← hs.map_eq, integral_map hs.measurable.aemeasurable hf.aestronglyMeasurable]
        apply integral_congr_ae
        filter_upwards with z
        unfold f A e
        congr 1
        change continuousSparseDecodeScore L g z.1.1 (V (z.1.1, z.2.1)) +
          (if continuousLast (V (z.1.1, z.2.1)) ≤ t then
            g (z.1.2, (continuousSparseProduce L z.1 z.2).2 - t) else 0) = _
        split
        · rename_i h
          have ho : (continuousSparseProduce L z.1 z.2).2 - t = z.1.2 + z.2.2 :=
            continuousSparse_observation L z.1 z.2 h
          rw [ho]
        · rfl
      _ = ∫ p, ∫ z, f (p, z) ∂H ∂J := integral_prod _ hfi
      _ ≤ ∫ p, (A p) ^ 2 + C ^ 2 ∂J :=
        integral_mono hfi.integral_prod_left
          ((integrable_of_abs_bound (hA.pow_const (2 : ℕ)) (((n : ℝ) * C) ^ 2)
            (fun p => hb₂ (hAb p))).add (integrable_const _)) hlocal
      _ ≤ _ := by
        rw [integral_add (integrable_of_abs_bound (hA.pow_const (2 : ℕ)) (((n : ℝ) * C) ^ 2)
          (fun p => hb₂ (hAb p))) (integrable_const _), integral_const, probReal_univ, one_smul,
          Nat.cast_succ, add_mul, one_mul]
        exact add_le_add ih le_rfl

end FifoFeedback
