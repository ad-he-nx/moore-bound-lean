module

public import CookBorromean.BlockingAnnulus
public import CookBorromean.BlockingCoordinates
public import Mathlib.Analysis.Normed.Affine.MazurUlam
public import Mathlib.MeasureTheory.Constructions.UnitInterval

@[expose] public section

set_option backward.isDefEq.respectTransparency false


/-! Coordinate levels on the chosen segments are null, uniformly in nearby poses. -/

open Filter Set MeasureTheory
open scoped BigOperators ENNReal Topology

namespace CookBorromean.Blocking

noncomputable section

def sampleMap {P : EmbeddedCircle} {R : ℝ} (hR : 0 < R) (f : Pose P)
    (s : StraightSegment P) (t : unitInterval) : Space :=
  coordinates hR (f (s.param t))

theorem continuous_sampleMap {P : EmbeddedCircle} {R : ℝ} (hR : 0 < R) (f : Pose P)
    (s : StraightSegment P) : Continuous (sampleMap hR f s) :=
  (coordinates hR).continuous.comp (f.continuous.comp s.continuous_param)

theorem sampleMap_dist_le {P : EmbeddedCircle} {R : ℝ} (hR : 0 < R) (f g : Pose P)
    (s : StraightSegment P) (t : unitInterval) :
    dist (sampleMap hR f s t) (sampleMap hR g s t) ≤ 2 * dist f g := by
  have h := (coordinates_lip hR).dist_le_mul (f (s.param t)) (g (s.param t))
  exact h.trans (mul_le_mul_of_nonneg_left (ContinuousMap.dist_apply_le_dist _) (by norm_num))

theorem sample_coordinate_quadratic {P : EmbeddedCircle} {b R : ℝ} (F : TestFamily P b)
    (hR : 0 < R) (hBound : ∀ f ∈ F.poses, ∀ p : P.carrier, ‖f p‖ ≤ R)
    {f : Pose P} (hf : f ∈ F.poses) (s : StraightSegment P) (i : Fin 3) :
    ∃ a > 0, ∃ v w : ℝ, ∀ t : unitInterval,
      sampleMap hR f s t i = a * t.val ^ 2 + v * t.val + w := by
  obtain ⟨g, hg⟩ := F.rigid f hf
  let p := g s.start
  let u := g s.finish - p
  have hu : u ≠ 0 := sub_ne_zero.mpr (fun h => s.distinct (g.injective h).symm)
  have hnorm : 0 < ∑ j : Fin 3, (u j) ^ 2 := by
    have h := sq_pos_of_pos (norm_pos_iff.mpr hu)
    rw [EuclideanSpace.norm_sq_eq] at h
    simpa only [Real.norm_eq_abs, sq_abs] using h
  refine ⟨coefficient R * ∑ j : Fin 3, (u j) ^ 2,
    mul_pos (coefficient_pos hR) hnorm, u i + 2 * coefficient R * ∑ j : Fin 3, p j * u j,
    p i + coefficient R * ∑ j : Fin 3, (p j) ^ 2, fun t => ?_⟩
  have hpoint : f (s.param t) = t.val • u + p := by
    rw [hg]
    change g (AffineMap.lineMap s.start s.finish t.val) = _
    let G := g.toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap
    change G (AffineMap.lineMap s.start s.finish t.val) = _
    rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module']
    rfl
  have hc (j : Fin 3) : f (s.param t) j ∈ Icc (-R) R := by
    apply abs_le.mp
    exact (PiLp.norm_apply_le (f (s.param t)) j).trans (hBound f hf _)
  rw [sampleMap, coordinates_apply hR _ _ hc, hpoint]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_three]
  ring

private theorem finite_quadratic_level {a v w c : ℝ} (ha : 0 < a) :
    {t : ℝ | a * t ^ 2 + v * t + w = c}.Finite := by
  let S : Set ℝ := {t : ℝ | a * t ^ 2 + v * t + w = c}
  by_cases hn : S.Nonempty
  · obtain ⟨t₀, ht₀⟩ := hn
    have h0 : a * t₀ ^ 2 + v * t₀ + w = c := ht₀
    apply (Set.finite_singleton (-v / a - t₀)).insert t₀ |>.subset
    intro t ht
    have h1 : a * t ^ 2 + v * t + w = c := ht
    have h : (t - t₀) * (a * (t + t₀) + v) = 0 := by nlinarith only [h0, h1]
    rcases mul_eq_zero.mp h with he | he
    · exact Or.inl (sub_eq_zero.mp he)
    · apply Or.inr
      change t = -v / a - t₀
      apply eq_sub_of_add_eq
      exact (eq_div_iff ha.ne').2 (by nlinarith only [he])
  · rw [show {t : ℝ | a * t ^ 2 + v * t + w = c} = ∅ from not_nonempty_iff_eq_empty.mp hn]
    exact finite_empty

theorem sample_level_null {P : EmbeddedCircle} {b R : ℝ} (F : TestFamily P b)
    (hR : 0 < R) (hBound : ∀ f ∈ F.poses, ∀ p : P.carrier, ‖f p‖ ≤ R)
    {f : Pose P} (hf : f ∈ F.poses) (s : StraightSegment P) (i : Fin 3) (c : ℝ) :
    volume {t : unitInterval | sampleMap hR f s t i = c} = 0 := by
  obtain ⟨a, ha, v, w, h⟩ := sample_coordinate_quadratic F hR hBound hf s i
  have hfin : {t : unitInterval | sampleMap hR f s t i = c}.Finite := by
    refine (Set.Finite.preimage Subtype.val_injective.injOn
      (finite_quadratic_level (v := v) (w := w) (c := c) ha)).subset ?_
    intro t ht
    change sampleMap hR f s t i = c at ht
    rw [h t] at ht
    exact ht
  exact hfin.measure_zero volume

private theorem exists_small_slab (q : unitInterval → ℝ) (hq : Continuous q) (c : ℝ)
    (hnull : volume {t | q t = c} = 0) {η : ℝ} (hη : 0 < η) :
    ∃ r > 0, volume {t | |q t - c| ≤ r} < ENNReal.ofReal η := by
  let A (n : ℕ) : Set unitInterval := {t | |q t - c| ≤ Iteration.budget n}
  have hstep (n : ℕ) : A (n + 1) ⊆ A n := by
    intro t ht
    change |q t - c| ≤ Iteration.budget (n + 1) at ht
    change |q t - c| ≤ Iteration.budget n
    rw [Iteration.budget_succ] at ht
    linarith [Iteration.budget_pos n]
  have hanti : Antitone A := antitone_nat_of_succ_le hstep
  have hclosed (n : ℕ) : IsClosed (A n) :=
    isClosed_le ((hq.sub continuous_const).abs) continuous_const
  have hi : (⋂ n, A n) = {t | q t = c} := by
    ext t
    simp only [mem_iInter, A, mem_setOf_eq]
    constructor
    · intro h
      have hle : |q t - c| ≤ 0 := ge_of_tendsto' Iteration.budget_tendsto h
      exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hle (abs_nonneg _)))
    · intro h n
      simp [h, (Iteration.budget_pos n).le]
  have ht : Tendsto (fun n : ℕ => volume (A n)) atTop (𝓝 (volume (⋂ n, A n))) :=
    tendsto_measure_iInter_atTop (μ := (volume : Measure unitInterval))
      (fun n => (hclosed n).measurableSet.nullMeasurableSet) hanti
      ⟨0, measure_ne_top volume _⟩
  rw [hi, hnull] at ht
  have he : ∀ᶠ n : ℕ in atTop, volume (A n) < ENNReal.ofReal η :=
    ht.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hη))
  obtain ⟨n, hn⟩ := he.exists
  exact ⟨Iteration.budget n, Iteration.budget_pos n, hn⟩

/-- A thin slab has uniformly small parameter measure over the compact family,
for a fixed straight segment. -/
theorem exists_uniform_slab_of {X : Type*} [MetricSpace X] {F : Set X} (hF : IsCompact F)
    (q : X → unitInterval → ℝ)
    (hcont : ∀ f ∈ F, Continuous (q f))
    (hnull : ∀ f ∈ F, ∀ c, volume {t | q f t = c} = 0)
    (hLip : ∀ f g t, |q f t - q g t| ≤ 2 * dist f g) (c : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ r > 0, ∀ f ∈ F,
      volume {t : unitInterval | |q f t - c| < r} ≤ ENNReal.ofReal η := by
  classical
  have h (f : F) := exists_small_slab (q f.val) (hcont _ f.property) c
    (hnull _ f.property c) hη
  choose δ hδ hm using h
  let U (f : F) : Set X := Metric.ball f.val (δ f / 4)
  obtain ⟨J, hJ⟩ := hF.elim_finite_subcover U (fun _ => Metric.isOpen_ball) (by
    intro f hf
    exact mem_iUnion.mpr ⟨⟨f, hf⟩, Metric.mem_ball_self (by linarith [hδ ⟨f, hf⟩])⟩)
  obtain ⟨r, hr, hrJ⟩ := exists_pos_lt_finite J (fun j => δ j / 2) (fun j _ => half_pos (hδ j))
  refine ⟨r, hr, fun f hf => ?_⟩
  obtain ⟨j, hj⟩ := mem_iUnion.mp (hJ hf)
  obtain ⟨hjJ, hfj⟩ := mem_iUnion.mp hj
  refine (measure_mono (t := {t : unitInterval | |q j.val t - c| ≤ δ j}) ?_).trans
    (hm j).le
  intro t ht
  have hdf : dist f j.val < δ j / 4 := hfj
  have hdist := hLip j.val f t
  rw [dist_comm j.val f] at hdist
  have htri := abs_sub_le (q j.val t) (q f t) c
  change |q f t - c| < r at ht
  change |q j.val t - c| ≤ δ j
  linarith [hrJ j hjJ]

/-- Finitely many coordinate walls can be removed with a common positive width
and a prescribed total loss, for all selected segments and poses. -/
theorem exists_uniform_wall_width_of {X S : Type*} [MetricSpace X] {F : Set X}
    (hF : IsCompact F) (q : X → S → unitInterval → Space)
    (hcont : ∀ f ∈ F, ∀ s, Continuous (q f s))
    (hnull : ∀ f ∈ F, ∀ s i c, volume {t | q f s t i = c} = 0)
    (hLip : ∀ f g s t, dist (q f s t) (q g s t) ≤ 2 * dist f g)
    (samples : Finset S) (walls : Finset (Fin 3 × ℝ)) {η : ℝ} (hη : 0 < η) :
    ∃ r > 0, ∀ f ∈ F, ∀ s ∈ samples,
      volume {t : unitInterval | ∃ w ∈ walls, |q f s t w.1 - w.2| < r} ≤
        ENNReal.ofReal η := by
  classical
  induction walls using Finset.induction_on generalizing η with
  | empty =>
    exact ⟨1, zero_lt_one, by simp⟩
  | insert w walls hw ih =>
    obtain ⟨a, ha, hA⟩ := ih (half_pos hη)
    have h (s : S) := exists_uniform_slab_of hF (fun f t => q f s t w.1)
      (fun f hf => (continuous_coordinate w.1).comp (hcont f hf s))
      (fun f hf => hnull f hf s w.1)
      (fun f g t => (coordinate_abs_sub_le _ _ _).trans (hLip f g s t))
      w.2 (half_pos hη)
    choose δ hδ hB using h
    obtain ⟨d, hd, hds⟩ := exists_pos_lt_finite samples δ fun s _ => hδ s
    refine ⟨min a d, lt_min ha hd, fun f hf s hs => ?_⟩
    let B := {t : unitInterval | |q f s t w.1 - w.2| < δ s}
    let A := {t : unitInterval | ∃ v ∈ walls, |q f s t v.1 - v.2| < a}
    have hsub : {t : unitInterval | ∃ v ∈ insert w walls,
        |q f s t v.1 - v.2| < min a d} ⊆ A ∪ B := by
      rintro t ⟨v, hv, ht⟩
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact Or.inr (ht.trans_le ((min_le_right _ _).trans (hds s hs).le))
      · exact Or.inl ⟨v, hv, ht.trans_le (min_le_left _ _)⟩
    calc
      _ ≤ volume (A ∪ B) := measure_mono hsub
      _ ≤ volume A + volume B := measure_union_le _ _
      _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) :=
        add_le_add (hA f hf s hs) (hB s f hf)
      _ = ENNReal.ofReal η := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]


theorem exists_uniform_slab {P : EmbeddedCircle} {b R : ℝ} (F : TestFamily P b)
    (hR : 0 < R) (hBound : ∀ f ∈ F.poses, ∀ p : P.carrier, ‖f p‖ ≤ R)
    (s : StraightSegment P) (i : Fin 3) (c : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ r > 0, ∀ f ∈ F.poses,
      volume {t : unitInterval | |sampleMap hR f s t i - c| < r} ≤ ENNReal.ofReal η :=
  exists_uniform_slab_of F.compact (fun f t => sampleMap hR f s t i)
    (fun f _ => (continuous_coordinate i).comp (continuous_sampleMap hR f s))
    (fun _ hf c => sample_level_null F hR hBound hf s i c)
    (fun f g t => (coordinate_abs_sub_le _ _ i).trans (sampleMap_dist_le hR f g s t)) c hη

theorem exists_uniform_wall_width {P : EmbeddedCircle} {b R : ℝ} (F : TestFamily P b)
    (hR : 0 < R) (hBound : ∀ f ∈ F.poses, ∀ p : P.carrier, ‖f p‖ ≤ R)
    (samples : Finset (StraightSegment P)) (walls : Finset (Fin 3 × ℝ)) {η : ℝ} (hη : 0 < η) :
    ∃ r > 0, ∀ f ∈ F.poses, ∀ s ∈ samples,
      volume {t : unitInterval | ∃ w ∈ walls, |sampleMap hR f s t w.1 - w.2| < r} ≤
        ENNReal.ofReal η :=
  exists_uniform_wall_width_of F.compact (sampleMap hR) (fun f _ s => continuous_sampleMap hR f s)
    (fun _ hf => sample_level_null F hR hBound hf) (sampleMap_dist_le hR) samples walls hη

end

end CookBorromean.Blocking
