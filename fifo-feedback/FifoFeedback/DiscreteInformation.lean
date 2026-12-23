module

public import FifoFeedback.BlockDivergence
public import FifoFeedback.Information
public import FifoFeedback.Residual
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

@[expose] public section

set_option backward.privateInPublic true


/-! # Discrete relative entropy and conditional laws -/

namespace FifoFeedback

open InformationTheory MeasureTheory ProbabilityTheory Set
open scoped ENNReal

private theorem pmf_ac_of_support {X : Type*} [MeasurableSpace X] {P Q : PMF X}
    (h : ∀ x, Q x = 0 → P x = 0) : P.toMeasure ≪ Q.toMeasure := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hq => ?_
  rw [Q.toMeasure_apply hs, ENNReal.tsum_eq_zero] at hq
  rw [P.toMeasure_apply hs, ENNReal.tsum_eq_zero]
  intro x
  by_cases hx : x ∈ s
  · rw [indicator_of_mem hx]
    exact h x (by simpa only [indicator_of_mem hx] using hq x)
  · exact indicator_of_notMem hx _

theorem blockDivergence_eq_klDiv {X : Type*} [Countable X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (P Q : PMF X) :
    blockDivergence P Q = klDiv P.toMeasure Q.toMeasure := by
  by_cases h : ∀ x, Q x = 0 → P x = 0
  · have hac := pmf_ac_of_support h
    rw [klDiv_eq_lintegral_klFun_of_ac hac, lintegral_countable']
    apply tsum_congr
    intro x
    rw [Q.toMeasure_apply_singleton x (measurableSet_singleton x)]
    by_cases hQ : Q x = 0
    · simp [massDivergence, hQ, h x hQ]
    · have hRn : P.toMeasure.rnDeriv Q.toMeasure x = P x / Q x := by
        have hr := Measure.setLIntegral_rnDeriv hac ({x} : Set X)
        rw [lintegral_singleton, P.toMeasure_apply_singleton x (measurableSet_singleton x),
          Q.toMeasure_apply_singleton x (measurableSet_singleton x)] at hr
        exact (ENNReal.eq_div_iff hQ (Q.apply_ne_top x)).mpr (by simpa [mul_comm] using hr)
      have hpos := ENNReal.toReal_pos hQ (Q.apply_ne_top x)
      rw [hRn, ENNReal.toReal_div]
      calc
        _ = ENNReal.ofReal ((Q x).toReal * klFun ((P x).toReal / (Q x).toReal)) := by
          rw [massDivergence, if_neg hQ]
          congr 1
          unfold klFun
          field_simp [hpos.ne']
        _ = _ := by rw [ENNReal.ofReal_mul hpos.le, ENNReal.ofReal_toReal (Q.apply_ne_top x), mul_comm]
  · push Not at h
    obtain ⟨x, hx, hp⟩ := h
    have hn : ¬ P.toMeasure ≪ Q.toMeasure := by
      intro hac
      have hq : Q.toMeasure {x} = 0 := by rwa [Q.toMeasure_apply_singleton x (measurableSet_singleton x)]
      have hz := hac hq
      rw [P.toMeasure_apply_singleton x (measurableSet_singleton x)] at hz
      exact hp hz
    rw [klDiv_of_not_ac hn, blockDivergence]
    exact ENNReal.tsum_eq_top_of_eq_top ⟨x, by simp [massDivergence, hx, hp]⟩

private theorem massDivergence_mul {r p q : ℝ≥0∞}
    (hr : r ≠ ⊤) (_hp : p ≠ ⊤) (hq : q ≠ ⊤) :
    massDivergence (r * p) (r * q) = r * massDivergence p q := by
  by_cases hr0 : r = 0
  · simp [hr0, massDivergence]
  by_cases hq0 : q = 0
  · by_cases hp0 : p = 0
    · simp [massDivergence, hp0, hq0]
    · simp [massDivergence, hq0, hp0, hr0, ENNReal.mul_top]
  have hrpos := ENNReal.toReal_pos hr0 hr
  have hqpos := ENNReal.toReal_pos hq0 hq
  rw [massDivergence, if_neg (mul_ne_zero hr0 hq0), massDivergence, if_neg hq0,
    ENNReal.toReal_mul, ENNReal.toReal_mul]
  have hright : r * ENNReal.ofReal (p.toReal * Real.log (p.toReal / q.toReal) + q.toReal - p.toReal) =
      ENNReal.ofReal (r.toReal * (p.toReal * Real.log (p.toReal / q.toReal) + q.toReal - p.toReal)) := by
    rw [ENNReal.ofReal_mul hrpos.le, ENNReal.ofReal_toReal hr]
  rw [hright, show r.toReal * p.toReal / (r.toReal * q.toReal) = p.toReal / q.toReal by
    field_simp [hrpos.ne', hqpos.ne']]
  congr 1
  ring

noncomputable def jointLaw {X Y : Type*} (P : PMF X) (κ : X → PMF Y) : PMF (X × Y) :=
  P.bind (fun x => (κ x).map (Prod.mk x))

theorem jointLaw_apply {X Y : Type*} (P : PMF X) (κ : X → PMF Y) (x : X) (y : Y) :
    jointLaw P κ (x, y) = P x * κ x y := by
  classical
  rw [jointLaw, PMF.bind_apply]
  simp_rw [map_mk_apply, mul_ite, mul_zero]
  rw [tsum_eq_single x]
  · simp
  · intro a ha
    rw [if_neg (Ne.symm ha)]

private noncomputable def kernelOfPMF {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [Countable X] [MeasurableSingletonClass X] (κ : X → PMF Y) : Kernel X Y :=
  ⟨fun x => (κ x).toMeasure, measurable_of_countable _⟩

private instance kernelOfPMF_markov {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [Countable X] [MeasurableSingletonClass X] (κ : X → PMF Y) :
    IsMarkovKernel (kernelOfPMF κ) :=
  ⟨fun _ => inferInstanceAs (IsProbabilityMeasure (PMF.toMeasure _))⟩

private theorem jointLaw_toMeasure {X Y : Type*} [Countable X] [Countable Y]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (P : PMF X) (κ : X → PMF Y) :
    (jointLaw P κ).toMeasure = P.toMeasure ⊗ₘ kernelOfPMF κ := by
  apply Measure.ext_of_singleton
  rintro ⟨x, y⟩
  rw [(jointLaw P κ).toMeasure_apply_singleton _ (measurableSet_singleton _), jointLaw_apply]
  rw [← singleton_prod_singleton, Measure.compProd_apply_prod (measurableSet_singleton _)
    (measurableSet_singleton _), lintegral_singleton]
  change P x * κ x y = (κ x).toMeasure {y} * P.toMeasure {x}
  rw [(κ x).toMeasure_apply_singleton y (measurableSet_singleton y),
    P.toMeasure_apply_singleton x (measurableSet_singleton x), mul_comm]

theorem productLaw_toMeasure {X Y : Type*} [Countable X] [Countable Y]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (P : PMF X) (Q : PMF Y) :
    (productLaw P Q).toMeasure = P.toMeasure.prod Q.toMeasure := by
  change (jointLaw P (fun _ => Q)).toMeasure = _
  rw [jointLaw_toMeasure]
  have he : kernelOfPMF (fun _ : X => Q) = Kernel.const X Q.toMeasure := by
    ext x
    rfl
  rw [he, Measure.compProd_const]

private theorem jointDivergence_same_left {X Y : Type*}
    (P : PMF X) (κ η : X → PMF Y) :
    blockDivergence (jointLaw P κ) (jointLaw P η) =
      ∑' x, P x * blockDivergence (κ x) (η x) := by
  unfold blockDivergence
  rw [ENNReal.tsum_prod']
  simp_rw [jointLaw_apply, massDivergence_mul (P.apply_ne_top _) ((κ _).apply_ne_top _)
    ((η _).apply_ne_top _), ENNReal.tsum_mul_left]

/-- The discrete chain rule, including infinite values of divergence. -/
theorem jointDivergence_chain {X Y : Type*} [Countable X] [Countable Y]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (P Q : PMF X) (κ η : X → PMF Y) :
    blockDivergence (jointLaw P κ) (jointLaw Q η) = blockDivergence P Q +
      ∑' x, P x * blockDivergence (κ x) (η x) := by
  rw [← jointDivergence_same_left, blockDivergence_eq_klDiv (jointLaw P κ) (jointLaw Q η),
    blockDivergence_eq_klDiv P Q, blockDivergence_eq_klDiv (jointLaw P κ) (jointLaw P η)]
  simp only [jointLaw_toMeasure]
  exact klDiv_compProd_eq_add _ _ _ _

theorem pmf_toMeasure_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (p : PMF X) {f : X → Y} (hf : Measurable f) :
    (p.map f).toMeasure = p.toMeasure.map f := by
  ext s hs
  rw [PMF.toMeasure_map_apply f p s hf hs, Measure.map_apply hf hs]

theorem blockDivergence_map_le {X Y : Type*} [Countable X] [Countable Y]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (p q : PMF X) (f : X → Y) :
    blockDivergence (p.map f) (q.map f) ≤ blockDivergence p q := by
  simp only [blockDivergence_eq_klDiv, pmf_toMeasure_map _ (measurable_of_countable f)]
  exact klDiv_map_le _ _ (measurable_of_countable f)

theorem blockDivergence_map_of_leftInverse {X Y : Type*} [Countable X] [Countable Y]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (p q : PMF X) {f : X → Y} {g : Y → X} (h : Function.LeftInverse g f) :
    blockDivergence (p.map f) (q.map f) = blockDivergence p q := by
  apply le_antisymm (blockDivergence_map_le p q f)
  simpa only [PMF.map_comp, h.comp_eq_id, PMF.map_id] using blockDivergence_map_le (p.map f) (q.map f) g

private theorem productLaw_fst {X Y : Type*} (p : PMF X) (q : PMF Y) :
    (productLaw p q).map Prod.fst = p := by
  simp only [productLaw, PMF.map_bind, PMF.map_comp, Function.comp_def]
  change p.bind (fun x => q.map (Function.const Y x)) = p
  simp only [PMF.map_const, PMF.bind_pure]

private theorem productLaw_snd {X Y : Type*} (p : PMF X) (q : PMF Y) :
    (productLaw p q).map Prod.snd = q := by
  simp only [productLaw, PMF.map_bind, PMF.map_comp, Function.comp_def]
  change p.bind (fun _ => q.map id) = q
  simp only [PMF.map_id, PMF.bind_const]

theorem blockDivergence_marginals_le {X Y : Type*} [Countable X] [Countable Y]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    [StandardBorelSpace Y] [Nonempty Y] (p : PMF (X × Y)) (P : PMF X) (Q : PMF Y) :
    blockDivergence (p.map Prod.fst) P + blockDivergence (p.map Prod.snd) Q ≤
      blockDivergence p (productLaw P Q) := by
  simp only [blockDivergence_eq_klDiv, productLaw_toMeasure, pmf_toMeasure_map _ measurable_fst,
    pmf_toMeasure_map _ measurable_snd]
  exact klDiv_marginals_le_product p.toMeasure P.toMeasure Q.toMeasure

theorem blockDivergence_information_deficit {X Y : Type*} [Countable X] [Countable Y]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    [StandardBorelSpace X] [Nonempty X] (p : PMF (X × Y)) (Q : PMF Y) :
    blockDivergence p (productLaw (p.map Prod.fst) Q) =
      blockDivergence p (productLaw (p.map Prod.fst) (p.map Prod.snd)) +
        blockDivergence (p.map Prod.snd) Q := by
  simp only [blockDivergence_eq_klDiv, productLaw_toMeasure,
    pmf_toMeasure_map _ measurable_fst, pmf_toMeasure_map _ measurable_snd]
  exact klDiv_information_deficit p.toMeasure Q.toMeasure

end FifoFeedback
