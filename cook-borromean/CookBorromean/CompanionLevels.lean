module

public import CookBorromean.NinePoints
public import CookBorromean.StagePoses
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section

set_option backward.privateInPublic true
set_option backward.isDefEq.respectTransparency false


/-! Fubini passes the fixed-tuple estimate to all placements and radii. -/

open Filter Set MeasureTheory
open scoped Topology ENNReal

namespace CookBorromean.Blocking

noncomputable section

set_option maxHeartbeats 1000000

def angle (z : Circle) : ℝ := Complex.arg (z : ℂ)

def angleCurve (K : EmbeddedCircle) (t : ℝ) : Space := K.toLoop (Circle.exp t)

theorem continuous_angleCurve (K : EmbeddedCircle) : Continuous (angleCurve K) :=
  K.toLoop.continuous.comp Circle.exp.continuous

theorem angleCurve_injOn (K : EmbeddedCircle) : InjOn (angleCurve K) (Ioo (-Real.pi) Real.pi) := by
  intro t ht s hs h
  have h' := congrArg angle (K.isEmbedding.injective h)
  simpa only [angle, Circle.arg_exp ht.1 ht.2.le, Circle.arg_exp hs.1 hs.2.le] using h'

theorem range_angleCurve (K : EmbeddedCircle) :
    angleCurve K '' Icc (-Real.pi) Real.pi = K.carrier := by
  apply le_antisymm
  · rintro _ ⟨t, _, rfl⟩
    exact mem_range_self _
  · rintro _ ⟨z, rfl⟩
    exact ⟨angle z, ⟨(Complex.neg_pi_lt_arg (z : ℂ)).le, Complex.arg_le_pi (z : ℂ)⟩,
      congrArg K.toLoop (Circle.exp_arg z)⟩

open NinePoints

private abbrev Times := Fin 9 → ℝ
private abbrev Witness := Parameters × ℝ × ℝ

private def goodTimes : Set Times := {t | (∀ j, t j ∈ Ioo (-Real.pi) Real.pi) ∧ Function.Injective t}

private theorem measurableSet_goodTimes : MeasurableSet goodTimes := by
  have h : goodTimes = (univ.pi (fun _ => Ioo (-Real.pi) Real.pi)) ∩
      ⋂ i : Fin 9, ⋂ j : Fin 9, ⋂ _ : i ≠ j, {t | t i ≠ t j} := by
    ext t
    simp only [goodTimes, mem_setOf_eq, mem_inter_iff, mem_univ_pi, mem_iInter]
    exact and_congr_right fun _ => ⟨fun h _ _ hij he => hij (h he), fun h _ _ he => by
      by_contra hn
      exact h _ _ hn he⟩
  rw [h]
  exact (MeasurableSet.univ_pi fun _ => measurableSet_Ioo).inter
    (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      (isOpen_ne_fun (continuous_apply i) (continuous_apply j)).measurableSet)

private def equations (K : EmbeddedCircle) (i : Fin 3) (z : (Times × Coefficients) × Witness) : Prop :=
  ∀ j, let x := evaluate z.2.1 (z.2.2.1 • angleCurve K (z.1.1 j))
       x i + perturb z.1.2 x = z.2.2.2

private theorem closed_equations (K : EmbeddedCircle) (i : Fin 3) :
    IsClosed {z | equations K i z} := by
  rw [show {z | equations K i z} = ⋂ j : Fin 9, {z : (Times × Coefficients) × Witness |
    let x := evaluate z.2.1 (z.2.2.1 • angleCurve K (z.1.1 j))
    x i + perturb z.1.2 x = z.2.2.2} by ext z; simp [equations]]
  apply isClosed_iInter
  intro j
  have hx : Continuous (fun z : (Times × Coefficients) × Witness =>
      evaluate z.2.1 (z.2.2.1 • angleCurve K (z.1.1 j))) :=
    continuous_evaluation (X := (Times × Coefficients) × Witness)
      (fun z => z.2.1) (fun z => z.2.2.1 • angleCurve K (z.1.1 j))
      continuous_snd.fst (continuous_snd.snd.fst.smul ((continuous_angleCurve K).comp
        ((continuous_apply j).comp continuous_fst.fst)))
  exact isClosed_eq (((continuous_coordinate i).comp hx).add
    (continuous_perturb.comp (continuous_fst.snd.prodMk hx))) continuous_snd.snd.snd

private def exception (K : EmbeddedCircle) (a A : ℝ) (i : Fin 3) : Set (Times × Coefficients) :=
  {p | p.1 ∈ goodTimes ∧ ∃ w : Witness, w.1 ∈ rigidParameters ∧ w.2.1 ∈ Icc a A ∧ equations K i (p, w)}

private theorem measurableSet_exception (K : EmbeddedCircle) (a A : ℝ) (i : Fin 3) :
    MeasurableSet (exception K a A i) := by
  let W : Set Witness := rigidParameters ×ˢ (Icc a A ×ˢ univ)
  let E : Set ((Times × Coefficients) × Witness) := (univ ×ˢ W) ∩ {z | equations K i z}
  have hE : IsClosed E := (isClosed_univ.prod (rigidParameters_closed.prod
    (isClosed_Icc.prod isClosed_univ))).inter (closed_equations K i)
  have he : exception K a A i = Prod.fst ⁻¹' goodTimes ∩ Prod.fst '' E := by
    ext p
    constructor
    · rintro ⟨h, w, hw, hr, he⟩
      exact ⟨h, ⟨(p, w), ⟨⟨mem_univ _, hw, hr, mem_univ _⟩, he⟩, rfl⟩⟩
    · rintro ⟨h, ⟨⟨p', w⟩, ⟨hw, he⟩, rfl⟩⟩
      exact ⟨h, w, hw.2.1, hw.2.2.1, he⟩
  rw [he]
  refine (measurableSet_goodTimes.preimage measurable_fst).inter ?_
  obtain ⟨K', hc, hcov⟩ := isSigmaCompact_univ.of_isClosed_subset hE (subset_univ E)
  rw [← hcov, image_iUnion]
  exact MeasurableSet.iUnion fun n => ((hc n).image continuous_fst).isClosed.measurableSet

private theorem ae_no_exception (K : EmbeddedCircle) {a A : ℝ} (ha : 0 < a) (i : Fin 3) :
    ∀ᵐ Q : Coefficients, volume {t : Times | (t, Q) ∈ exception K a A i} = 0 := by
  let μ : Measure Times := volume
  let ν : Measure Coefficients := volume
  have hnull : μ.prod ν (exception K a A i) = 0 := by
    apply (Measure.measure_prod_null (measurableSet_exception K a A i)).2
    apply Eventually.of_forall
    intro t
    by_cases ht : t ∈ goodTimes
    · have hu : Function.Injective (fun j => angleCurve K (t j)) := by
        intro j k he
        exact ht.2 (angleCurve_injOn K (ht.1 j) (ht.1 k) he)
      apply measure_mono_null _ (fixed_tuple_null hu i)
      rintro Q ⟨_, w, hw, hr, he⟩
      exact ⟨parameterIsometry w.1 hw, w.2.1, w.2.2, ha.trans_le hr.1, he⟩
    · have he : Prod.mk t ⁻¹' exception K a A i = ∅ := by
        ext Q
        exact ⟨fun h => ht h.1, False.elim⟩
      simp [he]
  have hswap : ν.prod μ (Prod.swap ⁻¹' exception K a A i) = 0 :=
    (Measure.measurePreserving_swap.measure_preimage
      (measurableSet_exception K a A i).nullMeasurableSet).trans hnull
  exact Measure.measure_ae_null_of_prod_null hswap

private theorem repeat_times_null : volume {t : Times | ¬ Function.Injective t} = 0 := by
  have he : {t : Times | ¬ Function.Injective t} =
      ⋃ i : Fin 9, ⋃ j : Fin 9, ⋃ _ : i ≠ j, {t : Times | t i = t j} := by
    ext t
    simp only [mem_setOf_eq, mem_iUnion, Function.Injective, not_forall]
    constructor
    · rintro ⟨i, j, h, hn⟩; exact ⟨i, j, hn, h⟩
    · rintro ⟨i, j, hn, h⟩; exact ⟨i, j, h, hn⟩
  rw [he]
  simp only [measure_iUnion_null_iff]
  intro i j hij
  let S : Submodule ℝ Times := {
    carrier := {t : Times | t i = t j}
    zero_mem' := rfl
    add_mem' := by
      intro x y hx hy
      change x i = x j at hx
      change y i = y j at hy
      exact congrArg₂ (· + ·) hx hy
    smul_mem' := by
      intro c x hx
      change x i = x j at hx
      exact congrArg (c * ·) hx }
  change volume (S : Set Times) = 0
  apply Measure.addHaar_submodule
  intro h
  have he : (Pi.single i (1 : ℝ) : Times) ∈ S := h.symm ▸ Submodule.mem_top
  change (Pi.single i (1 : ℝ) : Times) i = (Pi.single i (1 : ℝ) : Times) j at he
  simp [Pi.single_eq_same, Pi.single_eq_of_ne hij.symm] at he

theorem ae_levels_null (K : EmbeddedCircle) {a A : ℝ} (ha : 0 < a) (i : Fin 3) :
    ∀ᵐ Q : Coefficients, ∀ (g : RigidMotion) (r : ℝ), r ∈ Icc a A → ∀ c : ℝ,
      volume {t : ℝ | t ∈ Icc (-Real.pi) Real.pi ∧
        let x := g (r • angleCurve K t)
        x i + perturb Q x = c} = 0 := by
  filter_upwards [ae_no_exception K (A := A) ha i] with Q hQ g r hr c
  let S : Set ℝ := {t | t ∈ Ioo (-Real.pi) Real.pi ∧
    let x := g (r • angleCurve K t)
    x i + perturb Q x = c}
  have hsub : (univ.pi fun _ : Fin 9 => S) ⊆
      {t : Times | (t, Q) ∈ exception K a A i} ∪ {t : Times | ¬ Function.Injective t} := by
    intro t ht
    have h (j : Fin 9) := ht j (mem_univ _)
    by_cases hinj : Function.Injective t
    · left
      refine ⟨⟨fun j => (h j).1, hinj⟩, ⟨parametersOf g, r, c⟩, parametersOf_rigid g, hr, ?_⟩
      intro j
      simpa only [evaluate_parametersOf] using (h j).2
    · exact Or.inr hinj
  have hS : volume S = 0 := by
    have hp := measure_mono_null hsub (measure_union_null hQ repeat_times_null)
    rw [volume_pi_pi] at hp
    obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp hp
    exact hj
  apply measure_mono_null (t := S ∪ {-Real.pi, Real.pi}) _
    (measure_union_null hS (((finite_singleton Real.pi).insert (-Real.pi)).measure_zero volume))
  intro t ht
  rcases lt_or_eq_of_le ht.1.1 with hl | hl
  · rcases lt_or_eq_of_le ht.1.2 with hu | hu
    · exact Or.inl ⟨⟨hl, hu⟩, ht.2⟩
    · exact Or.inr (Or.inr hu)
  · exact Or.inr (Or.inl hl.symm)

end
end CookBorromean.Blocking
