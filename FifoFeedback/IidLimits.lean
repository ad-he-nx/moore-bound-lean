module

public import FifoFeedback.Stream
public import FifoFeedback.Entropy
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.StrongLaw
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

@[expose] public section


/-! # I.i.d. block limits for service and departure information -/

namespace FifoFeedback

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators ProbabilityTheory

noncomputable def iidSchedule (p : PMF ℕ) : Measure Schedule :=
  Measure.infinitePi (fun _ : ℕ => p.toMeasure)

instance (p : PMF ℕ) : IsProbabilityMeasure (iidSchedule p) := by
  unfold iidSchedule
  infer_instance

theorem iidSchedule_prefix (p : PMF ℕ) (n : ℕ) :
    (iidSchedule p).map (takePrefix n) = (iidBlock p n).toMeasure := by
  apply Measure.ext_of_singleton
  intro a
  rw [Measure.map_apply (takePrefix_measurable n) (measurableSet_singleton a),
    (iidBlock p n).toMeasure_apply_singleton a (measurableSet_singleton a), iidBlock_apply]
  let I := Finset.range n
  let s (i : ℕ) : Set ℕ := if hi : i < n then {a ⟨i, hi⟩} else univ
  have he : (takePrefix n) ⁻¹' {a} = Set.pi (I : Set ℕ) s := by
    ext x
    constructor
    · intro hx i hi
      have h := congrFun (Set.mem_singleton_iff.mp hx) ⟨i, Finset.mem_range.mp hi⟩
      simp [s, Finset.mem_range.mp hi, ← h, takePrefix]
    · intro hx
      apply Set.mem_singleton_iff.mpr
      funext i
      have h := hx i.val (Finset.mem_range.mpr i.isLt)
      simpa [s, i.isLt, takePrefix] using h
  rw [he, iidSchedule, Measure.infinitePi_pi _ (fun i _ => (s i).to_countable.measurableSet)]
  let e : Fin n ≃ I :=
    ⟨fun i => ⟨i, Finset.mem_range.mpr i.isLt⟩,
      fun i => ⟨i, Finset.mem_range.mp i.property⟩, fun _ => rfl, fun _ => rfl⟩
  rw [← Finset.prod_attach I]
  have h : (∏ i : Fin n, p (a i)) = ∏ j : I, p.toMeasure (s j.val) := by
    apply Fintype.prod_equiv e
    intro i
    simp [e, s, i.isLt, p.toMeasure_apply_singleton _ (measurableSet_singleton _)]
  simpa using h.symm

private theorem iidSchedule_eval (p : PMF ℕ) (i : ℕ) :
    (iidSchedule p).map (fun x : Schedule => x i) = p.toMeasure :=
  Measure.infinitePi_map_eval (fun _ : ℕ => p.toMeasure) i

theorem pmf_integrable_of_summable {p : PMF ℕ} {f : ℕ → ℝ}
    (hs : Summable (fun i => (p i).toReal * |f i|)) : Integrable f p.toMeasure := by
  refine ⟨(measurable_of_countable f).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm, lintegral_countable']
  have h (i : ℕ) : ‖f i‖ₑ * p.toMeasure {i} = ENNReal.ofReal ((p i).toReal * |f i|) := by
    rw [p.toMeasure_apply_singleton i (measurableSet_singleton i), ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (p.apply_ne_top i), ← Real.norm_eq_abs, ofReal_norm, mul_comm]
  simp_rw [h]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _)) hs]
  exact ENNReal.ofReal_lt_top

theorem iidSchedule_slln (p : PMF ℕ) {g : ℕ → ℝ} (hg : Integrable g p.toMeasure) :
    ∀ᵐ x ∂iidSchedule p,
      Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, g (x i)) / n) atTop
        (𝓝 (∫ s, g s ∂p.toMeasure)) := by
  let X (i : ℕ) (x : Schedule) := g (x i)
  have hm (i : ℕ) : Measurable (X i) :=
    (measurable_of_countable g).comp (measurable_pi_apply i)
  have hmap (i : ℕ) : (iidSchedule p).map (X i) = p.toMeasure.map g := by
    have h := Measure.map_map (μ := iidSchedule p) (measurable_of_countable g)
      (measurable_pi_apply i : Measurable (fun x : Schedule => x i))
    rw [iidSchedule_eval] at h
    exact h.symm
  have hind : iIndepFun X (iidSchedule p) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => p.toMeasure) (X := fun _ => g)
      (fun _ => measurable_of_countable _)
  have hi : Integrable (X 0) (iidSchedule p) := by
    have hh : MeasurePreserving (fun x : Schedule => x 0) (iidSchedule p) p.toMeasure :=
      ⟨measurable_pi_apply _, iidSchedule_eval p 0⟩
    exact hh.integrable_comp_of_integrable hg
  have hIdent (i : ℕ) : IdentDistrib (X i) (X 0) (iidSchedule p) (iidSchedule p) :=
    ⟨(hm i).aemeasurable, (hm 0).aemeasurable, (hmap i).trans (hmap 0).symm⟩
  have h := strong_law_ae_real X hi (fun i j hij => hind.indepFun hij) hIdent
  have he : (∫ x, X 0 x ∂iidSchedule p) = ∫ s, g s ∂p.toMeasure := by
    have hm₀ : Measurable (fun x : Schedule => x 0) := measurable_pi_apply _
    have hh := integral_map (μ := iidSchedule p) (f := g) hm₀.aemeasurable
      (measurable_of_countable g).aestronglyMeasurable
    rw [iidSchedule_eval] at hh
    exact hh.symm
  rwa [he] at h

theorem mean_integral {p : PMF ℕ} (hp : mean p ≠ ⊤) :
    Integrable (fun k : ℕ => (k : ℝ)) p.toMeasure ∧
      (∫ k : ℕ, (k : ℝ) ∂p.toMeasure) = (mean p).toReal := by
  have hs := mean_hasSum hp
  have hi : Integrable (fun k : ℕ => (k : ℝ)) p.toMeasure :=
    pmf_integrable_of_summable (by simpa using hs.summable)
  refine ⟨hi, ?_⟩
  rw [integral_countable hi]
  simp_rw [measureReal_def, p.toMeasure_apply_singleton _ (measurableSet_singleton _), smul_eq_mul]
  exact hs.tsum_eq

theorem information_integral {p : PMF ℕ} (hp : mean p ≠ ⊤) :
    Integrable (fun k => -Real.log (p k).toReal) p.toMeasure ∧
      (∫ k, -Real.log (p k).toReal ∂p.toMeasure) = entropy p := by
  have hpos (k : ℕ) : 0 ≤ -Real.log (p k).toReal :=
    neg_nonneg.mpr (Real.log_nonpos ENNReal.toReal_nonneg
      (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one k)))
  have hi : Integrable (fun k => -Real.log (p k).toReal) p.toMeasure := by
    apply pmf_integrable_of_summable
    simp_rw [abs_of_nonneg (hpos _)]
    simpa only [entropyTerm, neg_mul, mul_neg] using entropy_summable hp
  refine ⟨hi, ?_⟩
  rw [integral_countable hi]
  simp only [entropy, entropyTerm, measureReal_def, p.toMeasure_apply_singleton _ (measurableSet_singleton _),
    smul_eq_mul, neg_mul, mul_neg]

end FifoFeedback
