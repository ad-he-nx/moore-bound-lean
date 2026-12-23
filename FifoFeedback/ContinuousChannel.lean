module

public import FifoFeedback.MapProbability

public import FifoFeedback.ContinuousIID
public import FifoFeedback.MeasurableScore

@[expose] public section


/-! # Conditional densities of continuous causal gap blocks -/

namespace FifoFeedback

open MeasureTheory ProbabilityTheory Filter Set InformationTheory
open scoped NNReal ENNReal Topology

/-- The channel obtained by sampling noise independently of its input. -/
noncomputable def independentNoiseKernel {X Y S : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace S]
    (P : Measure S) [IsProbabilityMeasure P] {g : X × S → Y} (hg : Measurable g) :
    Kernel X Y where
  toFun x := P.map (fun s => g (x, s))
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro B hB
    have he (x : X) : (P.map (fun s => g (x, s))) B = P ((fun s => (x, s)) ⁻¹' (g ⁻¹' B)) := by
      have hm : Measurable (fun s : S => g (x, s)) := hg.comp measurable_prodMk_left
      rw [Measure.map_apply hm hB]
      rfl
    simpa only [he] using (measurable_measure_prodMk_left (ν := P) (hg hB))

instance {X Y S : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace S]
    (P : Measure S) [IsProbabilityMeasure P] {g : X × S → Y} (hg : Measurable g) :
    IsMarkovKernel (independentNoiseKernel P hg) :=
  ⟨fun _ => FifoFeedback.probability_map (hg.comp measurable_prodMk_left).aemeasurable⟩

theorem independentNoiseKernel_apply {X Y S : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace S]
    (P : Measure S) [IsProbabilityMeasure P] {g : X × S → Y} (hg : Measurable g) (x : X) :
    independentNoiseKernel P hg x = P.map (fun s => g (x, s)) := rfl

theorem independentNoiseKernel_compProd {X Y S : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace S]
    (A : Measure X) [IsProbabilityMeasure A] (P : Measure S) [IsProbabilityMeasure P]
    {g : X × S → Y} (hg : Measurable g) :
    A ⊗ₘ independentNoiseKernel P hg = (A.prod P).map (fun z => (z.1, g z)) := by
  let f := fun z : X × S => (z.1, g z)
  have hf : Measurable f := measurable_fst.prodMk hg
  ext B hB
  rw [Measure.compProd_apply hB, Measure.map_apply hf hB, Measure.prod_apply (hf hB)]
  congr with x
  have hm : Measurable (fun s : S => g (x, s)) := hg.comp measurable_prodMk_left
  rw [independentNoiseKernel_apply, Measure.map_apply hm
    (measurable_prodMk_left hB)]
  rfl

theorem independentNoiseKernel_output {X Y S : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace S]
    (A : Measure X) [IsProbabilityMeasure A] (P : Measure S) [IsProbabilityMeasure P]
    {g : X × S → Y} (hg : Measurable g) :
    (independentNoiseKernel P hg) ∘ₘ A = (A.prod P).map g := by
  rw [← Measure.snd_compProd, independentNoiseKernel_compProd, Measure.snd,
    Measure.map_map measurable_snd (measurable_fst.prodMk hg)]
  rfl

noncomputable def continuousBlockVolume : (n : ℕ) → Measure (ContinuousBlock n)
  | 0 => Measure.dirac ()
  | n + 1 => (continuousBlockVolume n).prod continuousTimeMeasure

instance continuousBlockVolume_sigmaFinite (n : ℕ) : SigmaFinite (continuousBlockVolume n) := by
  induction n with
  | zero =>
    change SigmaFinite (Measure.dirac ())
    infer_instance
  | succ n =>
    change SigmaFinite ((continuousBlockVolume n).prod continuousTimeMeasure)
    infer_instance

noncomputable def continuousProductDensity (f : ℝ≥0 → ℝ≥0∞) : {n : ℕ} → ContinuousBlock n → ℝ≥0∞
  | 0, _ => 1
  | _ + 1, s => continuousProductDensity f s.1 * f s.2

theorem measurable_continuousProductDensity {f : ℝ≥0 → ℝ≥0∞} (hf : Measurable f) (n : ℕ) :
    Measurable (@continuousProductDensity f n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact (ih.comp measurable_fst).mul (hf.comp measurable_snd)

theorem continuousServices_withDensity {F : Measure ℝ≥0} {f : ℝ≥0 → ℝ≥0∞}
    (hf : Measurable f) (hF : F = continuousTimeMeasure.withDensity f) (n : ℕ) :
    continuousServices F n = (continuousBlockVolume n).withDensity (continuousProductDensity f) := by
  induction n with
  | zero =>
    change Measure.dirac () = (Measure.dirac ()).withDensity (1 : Unit → ℝ≥0∞)
    rw [withDensity_one]
  | succ n ih =>
    change (continuousServices F n).prod F =
      ((continuousBlockVolume n).prod continuousTimeMeasure).withDensity
        (fun z => continuousProductDensity f z.1 * f z.2)
    rw [ih, hF, prod_withDensity (measurable_continuousProductDensity hf n) hf]

def continuousPolicyGaps (w : (i : ℕ) → ContinuousBlock i → ℝ≥0) :
    {n : ℕ} → ContinuousBlock n → ContinuousBlock n
  | 0, _ => ()
  | i + 1, s =>
    let y := continuousPolicyGaps w s.1
    (y, w i y + s.2)

theorem measurable_continuousPolicyGaps {X : Type*} [MeasurableSpace X]
    {w : X → (i : ℕ) → ContinuousBlock i → ℝ≥0}
    (hw : ∀ i, Measurable (fun z : X × ContinuousBlock i => w z.1 i z.2)) (n : ℕ) :
    Measurable (fun z : X × ContinuousBlock n => continuousPolicyGaps (w z.1) z.2) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have h : Measurable (fun z : X × ContinuousBlock (n + 1) =>
        continuousPolicyGaps (w z.1) z.2.1) :=
      ih.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    exact h.prodMk
      (((hw n).comp (measurable_fst.prodMk h)).add (measurable_snd.comp measurable_snd))

theorem measurable_continuousPolicyGaps_fixed {w : (i : ℕ) → ContinuousBlock i → ℝ≥0}
    (hw : ∀ i, Measurable (w i)) (n : ℕ) : Measurable (@continuousPolicyGaps w n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have hp := ih.comp (measurable_fst : Measurable (Prod.fst : ContinuousBlock n × ℝ≥0 → _))
    exact hp.prodMk (((hw n).comp hp).add measurable_snd)

noncomputable def continuousPolicyLaw (F : Measure ℝ≥0)
    (w : (i : ℕ) → ContinuousBlock i → ℝ≥0) (n : ℕ) : Measure (ContinuousBlock n) :=
  (continuousServices F n).map (continuousPolicyGaps w)

theorem continuousPolicyLaw_probability (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    {w : (i : ℕ) → ContinuousBlock i → ℝ≥0} (hw : ∀ i, Measurable (w i)) (n : ℕ) :
    IsProbabilityMeasure (continuousPolicyLaw F w n) :=
  FifoFeedback.probability_map (measurable_continuousPolicyGaps_fixed hw n).aemeasurable

theorem continuousPolicyLaw_succ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    {w : (i : ℕ) → ContinuousBlock i → ℝ≥0} (hw : ∀ i, Measurable (w i)) (n : ℕ) :
    continuousPolicyLaw F w (n + 1) =
      continuousPolicyLaw F w n ⊗ₘ continuousTranslateKernel F (hw n) := by
  have hgap := measurable_continuousPolicyGaps_fixed hw n
  have hm : Measurable (fun z : ContinuousBlock n × ℝ≥0 => (z.1, w n z.1 + z.2)) :=
    measurable_fst.prodMk (((hw n).comp measurable_fst).add measurable_snd)
  letI := continuousPolicyLaw_probability F hw n
  rw [continuousTranslate_compProd]
  unfold continuousPolicyLaw
  have hh := Measure.map_prod_map (continuousServices F n) F hgap (measurable_id (α := ℝ≥0))
  rw [Measure.map_id] at hh
  rw [hh, Measure.map_map hm (hgap.prodMap measurable_id)]
  rfl

noncomputable def continuousPolicyDensity (f : ℝ → ℝ≥0∞) (w : (i : ℕ) → ContinuousBlock i → ℝ≥0) :
    {n : ℕ} → ContinuousBlock n → ℝ≥0∞
  | 0, _ => 1
  | i + 1, y => continuousPolicyDensity f w y.1 * f ((y.2 : ℝ) - w i y.1)

theorem measurable_continuousPolicyDensity {X : Type*} [MeasurableSpace X]
    {f : ℝ → ℝ≥0∞} (hf : Measurable f)
    {w : X → (i : ℕ) → ContinuousBlock i → ℝ≥0}
    (hw : ∀ i, Measurable (fun z : X × ContinuousBlock i => w z.1 i z.2)) (n : ℕ) :
    Measurable (fun z : X × ContinuousBlock n => continuousPolicyDensity f (w z.1) z.2) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    let π := fun z : X × ContinuousBlock (n + 1) => (z.1, z.2.1)
    have hp : Measurable π := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
    exact (ih.comp hp).mul (hf.comp
      ((NNReal.continuous_coe.measurable.comp (measurable_snd.comp measurable_snd)).sub
        (NNReal.continuous_coe.measurable.comp ((hw n).comp hp))))

theorem measurable_continuousPolicyDensity_fixed {f : ℝ → ℝ≥0∞} (hf : Measurable f)
    {w : (i : ℕ) → ContinuousBlock i → ℝ≥0} (hw : ∀ i, Measurable (w i)) (n : ℕ) :
    Measurable (@continuousPolicyDensity f w n) := by
  apply (measurable_continuousPolicyDensity (X := Unit) hf
    (w := fun _ => w) (fun i => (hw i).comp measurable_snd) n).comp
    (measurable_prodMk_left (x := ()))

theorem continuousPolicyLaw_withDensity (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) (h0 : ∀ t < 0, f t = 0)
    (hF : F = continuousTimeMeasure.withDensity (fun t : ℝ≥0 => f t))
    {w : (i : ℕ) → ContinuousBlock i → ℝ≥0} (hw : ∀ i, Measurable (w i)) (n : ℕ) :
    continuousPolicyLaw F w n =
      (continuousBlockVolume n).withDensity (continuousPolicyDensity f w) := by
  induction n with
  | zero =>
    change (Measure.dirac ()).map (fun _ : Unit => ()) =
      (Measure.dirac ()).withDensity (1 : Unit → ℝ≥0∞)
    rw [Measure.map_dirac' measurable_const, withDensity_one]
  | succ n ih =>
    let K := continuousTranslateKernel F (hw n)
    let L := Kernel.const (ContinuousBlock n) continuousTimeMeasure
    let g (x : ContinuousBlock n) (t : ℝ≥0) := f ((t : ℝ) - w n x)
    have hg : Measurable (Function.uncurry g) := hf.comp
      ((NNReal.continuous_coe.measurable.comp measurable_snd).sub
        (NNReal.continuous_coe.measurable.comp ((hw n).comp measurable_fst)))
    have he : K = L.withDensity g := by
      ext1 x
      rw [Kernel.withDensity_apply _ hg, Kernel.const_apply]
      exact continuousServiceTranslate_withDensity F f hf h0 hF (w n x)
    letI : IsSFiniteKernel (L.withDensity g) := he ▸ inferInstanceAs (IsSFiniteKernel K)
    rw [continuousPolicyLaw_succ F hw]
    change continuousPolicyLaw F w n ⊗ₘ K = _
    have hm : Measurable (fun z : ContinuousBlock n × ℝ≥0 => continuousPolicyDensity f w z.1) :=
      (measurable_continuousPolicyDensity_fixed hf hw n).comp measurable_fst
    have hg' : Measurable (fun z : ContinuousBlock n × ℝ≥0 => g z.1 z.2) := hg
    rw [he, ih, Measure.compProd_withDensity hg, Measure.compProd_const,
      prod_withDensity_left (measurable_continuousPolicyDensity_fixed hf hw n),
      ← withDensity_mul _ hm hg']
    rfl

theorem continuousPolicyDensity_on_path {f : ℝ → ℝ≥0∞}
    (w : (i : ℕ) → ContinuousBlock i → ℝ≥0) {n : ℕ} (s : ContinuousBlock n) :
    continuousPolicyDensity f w (continuousPolicyGaps w s) =
      continuousProductDensity (fun t : ℝ≥0 => f t) s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let y := continuousPolicyGaps w s.1
    change continuousPolicyDensity f w y * f (((w n y + s.2 : ℝ≥0) : ℝ) - w n y) =
      continuousProductDensity (fun t : ℝ≥0 => f t) s.1 * f (s.2 : ℝ)
    rw [ih, NNReal.coe_add, add_sub_cancel_left]

end FifoFeedback
