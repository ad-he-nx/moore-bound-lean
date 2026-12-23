module

public import CookBorromean.CompanionFamily
public import CookBorromean.CompanionCoordinates

@[expose] public section

set_option backward.privateInPublic true
set_option backward.isDefEq.respectTransparency false


/-! Annulus paths and slab control for continuous angular parametrizations. -/

open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace CookBorromean.Blocking

noncomputable section

private instance : PreconnectedSpace AngleInterval :=
  Subtype.preconnectedSpace isPreconnected_Icc

private theorem annulus_point {P : EmbeddedCircle} {f : AngularLoop} {b : ℝ} (hb : 0 < b)
    (hc : minSeparation P.carrier (range f) ≤ b) (he : ¬ range f ⊆ P.carrier) :
    ∃ t, Metric.infDist (f t) P.carrier ∈ Ioo 0 (3 * b / 2) := by
  obtain ⟨x, hx, y, ⟨t, rfl⟩, hd⟩ := exists_minSeparation_pair P.compact_carrier
    (isCompact_range f.continuous) P.nonempty_carrier (range_nonempty _)
  let d (t : AngleInterval) := Metric.infDist (f t) P.carrier
  have ht : d t ≤ b := by
    have h := Metric.infDist_le_dist_of_mem (x := f t) hx
    rw [dist_comm, hd] at h
    exact h.trans hc
  by_cases hpos : 0 < d t
  · exact ⟨t, hpos, by linarith⟩
  obtain ⟨_, ⟨s, rfl⟩, hs⟩ := not_subset.mp he
  have hs' : 0 < d s := (Metric.infDist_pos_iff_notMem_closure P.nonempty_carrier).mp
    (by rwa [P.compact_carrier.isClosed.closure_eq])
  let a := min b (d s) / 2
  have ha : 0 < a := half_pos (lt_min hb hs')
  have hab : a < 3 * b / 2 := by dsimp [a]; linarith [min_le_left b (d s)]
  have has : a ≤ d s := by dsimp [a]; linarith [min_le_right b (d s)]
  obtain ⟨u, hu⟩ := intermediate_value_univ t s ((Metric.continuous_infDist_pt _).comp f.continuous)
    (show a ∈ Icc (d t) (d s) from ⟨(le_of_not_gt hpos).trans ha.le, has⟩)
  change d u = a at hu
  exact ⟨u, by change d u ∈ _; rw [hu]; exact ⟨ha, hab⟩⟩

private structure Arc where
  lower : AngleInterval
  upper : AngleInterval
  lt : lower.val < upper.val

private def Arc.param (s : Arc) (t : unitInterval) : AngleInterval :=
  ⟨s.lower.val + (s.upper.val - s.lower.val) * t.val,
    ⟨s.lower.property.1.trans (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr s.lt.le) t.property.1)),
      (show s.lower.val + (s.upper.val - s.lower.val) * t.val ≤ s.upper.val by
        nlinarith only [mul_nonneg (sub_nonneg.mpr s.lt.le) (sub_nonneg.mpr t.property.2)]).trans
        s.upper.property.2⟩⟩

private theorem Arc.continuous_param (s : Arc) : Continuous s.param :=
  (continuous_const.add (continuous_const.mul continuous_subtype_val)).subtype_mk _

private theorem Arc.preimage_null (s : Arc) {B : Set ℝ} (hB : volume B = 0) :
    volume {t : unitInterval | (s.param t).val ∈ B} = 0 := by
  rw [← volume_image_subtype_coe measurableSet_Icc]
  apply measure_mono_null (t := (fun t : ℝ => s.lower.val + (s.upper.val - s.lower.val) * t) ⁻¹' B)
  · rintro _ ⟨t, ht, rfl⟩
    exact ht
  · have he : (fun t : ℝ => s.lower.val + (s.upper.val - s.lower.val) * t) =
        (· + s.lower.val) ∘ ((s.upper.val - s.lower.val) * ·) := by
      funext t
      exact add_comm _ _
    rw [he, preimage_comp, Real.volume_preimage_mul_left (sub_ne_zero.mpr s.lt.ne'),
      measure_preimage_add_right, hB, mul_zero]

private theorem local_annulus_arc {P : EmbeddedCircle} {f : AngularLoop} {b : ℝ} (hb : 0 < b)
    (hc : minSeparation P.carrier (range f) ≤ b) (he : ¬ range f ⊆ P.carrier) :
    ∃ τ, 0 < τ ∧ τ < b / 4 ∧ ∃ s : Arc, ∀ g : AngularLoop, dist g f < τ →
      ∀ t : unitInterval, Metric.infDist (g (s.param t)) P.carrier ∈ Icc τ (3 * b / 2 - τ) := by
  obtain ⟨x, hx⟩ := annulus_point hb hc he
  let d := Metric.infDist (f x) P.carrier
  let τ := min b (min d (3 * b / 2 - d)) / 8
  have hτ : 0 < τ := div_pos (lt_min hb (lt_min hx.1 (sub_pos.mpr hx.2))) (by norm_num)
  have hτb : τ < b / 4 := by dsimp [τ]; linarith [min_le_left b (min d (3 * b / 2 - d))]
  have hτd : 8 * τ ≤ d := by
    dsimp [τ]
    linarith [(min_le_right b (min d (3 * b / 2 - d))).trans (min_le_left d (3 * b / 2 - d))]
  have hτu : 8 * τ ≤ 3 * b / 2 - d := by
    dsimp [τ]
    linarith [(min_le_right b (min d (3 * b / 2 - d))).trans (min_le_right d (3 * b / 2 - d))]
  have hcont : Continuous (fun t : AngleInterval => Metric.infDist (f t) P.carrier) :=
    (Metric.continuous_infDist_pt _).comp f.continuous
  obtain ⟨r, hr, hh⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := x)) τ hτ
  let a := max (-Real.pi) (x.val - r / 2)
  let c := min Real.pi (x.val + r / 2)
  have hac : a < c := by
    apply max_lt_iff.mpr
    exact ⟨lt_min (by linarith [Real.pi_pos]) (by linarith [x.property.1]),
      lt_min (by linarith [x.property.2]) (by linarith)⟩
  have ha : a ∈ Icc (-Real.pi) Real.pi :=
    ⟨le_max_left _ _, hac.le.trans (min_le_left _ _)⟩
  have hc' : c ∈ Icc (-Real.pi) Real.pi :=
    ⟨(le_max_left _ _).trans hac.le, min_le_left _ _⟩
  let s : Arc := ⟨⟨a, ha⟩, ⟨c, hc'⟩, hac⟩
  refine ⟨τ, hτ, hτb, s, fun g hg t => ?_⟩
  have ht : dist (s.param t) x < r := by
    change |(s.param t).val - x.val| < r
    have hl : a ≤ (s.param t).val :=
      le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hac.le) t.property.1)
    have hu : (s.param t).val ≤ c := by
      change a + (c - a) * t.val ≤ c
      nlinarith only [mul_nonneg (sub_nonneg.mpr hac.le) (sub_nonneg.mpr t.property.2)]
    rw [abs_lt]
    exact ⟨by linarith [le_max_right (-Real.pi) (x.val - r / 2)], by
      linarith [min_le_right Real.pi (x.val + r / 2)]⟩
  have h₁ : dist (Metric.infDist (f (s.param t)) P.carrier) d < τ := hh ht
  have h₂ := (Metric.lipschitz_infDist_pt P.carrier).dist_le_mul (g (s.param t)) (f (s.param t))
  simp only [NNReal.coe_one, one_mul] at h₂
  have h₃ := (ContinuousMap.dist_apply_le_dist (s.param t) : dist (g (s.param t)) (f (s.param t)) ≤ dist g f)
  have h₄ : dist (Metric.infDist (g (s.param t)) P.carrier) d < 2 * τ := by
    linarith [dist_triangle (Metric.infDist (g (s.param t)) P.carrier)
      (Metric.infDist (f (s.param t)) P.carrier) d]
  rw [Real.dist_eq, abs_lt] at h₄
  exact ⟨by linarith [h₄.1], by linarith [h₄.2]⟩

private theorem finite_arcs {P : EmbeddedCircle} {b : ℝ} (hb : 0 < b)
    {F : Set AngularLoop} (hF : IsCompact F)
    (hclose : ∀ f ∈ F, minSeparation P.carrier (range f) ≤ b)
    (hescape : ∀ f ∈ F, ¬ range f ⊆ P.carrier) :
    ∃ (S : Finset Arc) (τ : ℝ), 0 < τ ∧ τ < b / 4 ∧ ∀ f ∈ F, ∃ s ∈ S,
      ∀ t, Metric.infDist (f (s.param t)) P.carrier ∈ Icc τ (3 * b / 2 - τ) := by
  classical
  have h (f : F) := local_annulus_arc hb (hclose f.val f.property) (hescape f.val f.property)
  choose τ hτ hτb s hs using h
  let U (f : F) := Metric.ball f.val (τ f)
  obtain ⟨J, hJ⟩ := hF.elim_finite_subcover U (fun _ => Metric.isOpen_ball) (by
    intro f hf
    exact mem_iUnion.mpr ⟨⟨f, hf⟩, Metric.mem_ball_self (hτ ⟨f, hf⟩)⟩)
  obtain ⟨r, hr, hrJ⟩ := exists_pos_lt_finite J τ fun f _ => hτ f
  let a := min r (b / 8)
  refine ⟨J.image s, a, lt_min hr (by positivity), (min_le_right _ _).trans_lt (by linarith),
    fun f hf => ?_⟩
  obtain ⟨j, hj, hfj⟩ := mem_iUnion₂.mp (hJ hf)
  refine ⟨s j, Finset.mem_image_of_mem s hj, fun t => ?_⟩
  have h := hs j f hfj t
  have hle : a ≤ τ j := (min_le_left _ _).trans (hrJ j hj).le
  exact ⟨hle.trans h.1, h.2.trans (by linarith)⟩

theorem angular_bound {F : Set AngularLoop} (hF : IsCompact F) :
    ∃ R > 0, ∀ f ∈ F, ∀ t, ‖f t‖ ≤ R := by
  obtain ⟨R, hR⟩ := ((hF.prod (isCompact_univ (X := AngleInterval))).image continuous_eval).isBounded.exists_norm_le
  exact ⟨max R 1, zero_lt_one.trans_le (le_max_right _ _), fun f hf t =>
    (hR (f t) ⟨(f, t), ⟨hf, mem_univ _⟩, rfl⟩).trans (le_max_left _ _)⟩

theorem exists_boxSamples_of_angular {P : EmbeddedCircle} {b : ℝ} (hb : 0 < b)
    {F : Set AngularLoop} (hF : IsCompact F)
    (hclose : ∀ f ∈ F, minSeparation P.carrier (range f) ≤ b)
    (hescape : ∀ f ∈ F, ¬ range f ⊆ P.carrier) (D : BoxCoordinates)
    (hnull : ∀ f ∈ F, ∀ i c, volume {t : ℝ | ∃ ht : t ∈ AngleInterval, D.chart (f ⟨t, ht⟩) i = c} = 0) :
    Nonempty (BoxSamples P b ((fun f : AngularLoop => range f) '' F)) := by
  obtain ⟨S, τ, hτ, hτb, hS⟩ := finite_arcs hb hF hclose hescape
  obtain ⟨R, _, hBound⟩ := angular_bound hF
  let tests := (fun f : AngularLoop => range f) '' F
  have hchoose (C : tests) : ∃ f ∈ F, range f = C.val := C.property
  choose pose hpose hrange using hchoose
  refine ⟨{ coords := D
            Sample := Arc
            segments := S
            path := fun C s t => pose C (s.param t)
            path_mem := fun C s t => hrange C ▸ mem_range_self (s.param t)
            radius := R
            bounded := fun C s t => hBound _ (hpose C) (s.param t)
            margin := τ
            margin_pos := hτ
            margin_small := hτb
            covers := fun C => hS _ (hpose C)
            wall_width := ?_ }⟩
  intro walls η hη
  let q (f : AngularLoop) (s : Arc) (t : unitInterval) := D.chart (f (s.param t))
  have hq (f : AngularLoop) (s : Arc) : Continuous (q f s) :=
    D.chart.continuous.comp (f.continuous.comp s.continuous_param)
  have hn (f : AngularLoop) (hf : f ∈ F) (s : Arc) (i : Fin 3) (c : ℝ) :
      volume {t | q f s t i = c} = 0 := by
    apply measure_mono_null _ (s.preimage_null (hnull f hf i c))
    exact fun t ht => ⟨(s.param t).property, ht⟩
  have hl (f g : AngularLoop) (s : Arc) (t : unitInterval) :
      dist (q f s t) (q g s t) ≤ 2 * dist f g := by
    exact (D.lip.dist_le_mul _ _).trans
      (mul_le_mul_of_nonneg_left (ContinuousMap.dist_apply_le_dist _) (by norm_num))
  obtain ⟨r, hr, hw⟩ := exists_uniform_wall_width_of hF q (fun f _ s => hq f s) hn hl S walls hη
  exact ⟨r, hr, fun f s hs => hw _ (hpose f) s hs⟩

end
end CookBorromean.Blocking
