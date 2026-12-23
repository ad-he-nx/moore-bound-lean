module

public import CookBorromean.IterationBasics
public import CookBorromean.PlacementBasics
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Topology.ContinuousMap.Compact

@[expose] public section

set_option backward.isDefEq.respectTransparency false


/-! A compact family of nearby poses admits finitely many straight segment witnesses. -/

open Set

namespace CookBorromean.Blocking

noncomputable section

instance (P : EmbeddedCircle) : CompactSpace P.carrier :=
  isCompact_iff_compactSpace.mp P.compact_carrier

private theorem preconnected_circle : PreconnectedSpace Circle := by
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]
    norm_num
  exact Subtype.preconnectedSpace (isPreconnected_sphere hrank (0 : ℂ) 1)

theorem preconnected_carrier (P : EmbeddedCircle) : IsPreconnected P.carrier := by
  letI := preconnected_circle
  exact isPreconnected_range P.toLoop.continuous

abbrev Pose (P : EmbeddedCircle) := C(P.carrier, Space)

/-- A compact family of restrictions of rigid motions to the stage curve. -/
structure TestFamily (P : EmbeddedCircle) (b : ℝ) where
  poses : Set (Pose P)
  compact : IsCompact poses
  rigid : ∀ f ∈ poses, ∃ g : RigidMotion, ∀ p : P.carrier, f p = g p.val
  close : ∀ f ∈ poses, minSeparation P.carrier (range f) ≤ b
  escapes : ∀ f ∈ poses, ¬ range f ⊆ P.carrier

/-- Every nonempty relatively open piece of the stage curve contains a straight segment. -/
def HasLocalSegments (P : EmbeddedCircle) : Prop :=
  ∀ O : Set Space, IsOpen O → (O ∩ P.carrier).Nonempty →
    ∃ p q : Space, p ≠ q ∧ segment ℝ p q ⊆ O ∩ P.carrier

structure StraightSegment (P : EmbeddedCircle) where
  start : Space
  finish : Space
  distinct : start ≠ finish
  inside : segment ℝ start finish ⊆ P.carrier

def StraightSegment.param {P : EmbeddedCircle} (s : StraightSegment P) (t : unitInterval) : P.carrier :=
  ⟨AffineMap.lineMap s.start s.finish t.val, s.inside (by
    rw [segment_eq_image_lineMap]
    exact ⟨t.val, t.property, rfl⟩)⟩

theorem StraightSegment.continuous_param {P : EmbeddedCircle} (s : StraightSegment P) :
    Continuous s.param := by
  apply Continuous.subtype_mk
  simp only [AffineMap.lineMap_apply_module']
  exact ((continuous_subtype_val.smul continuous_const).add continuous_const)

theorem TestFamily.exists_bound {P : EmbeddedCircle} {b : ℝ} (F : TestFamily P b) :
    ∃ R > 0, ∀ f ∈ F.poses, ∀ p : P.carrier, ‖f p‖ ≤ R := by
  obtain ⟨R, hR⟩ := P.compact_carrier.isBounded.exists_norm_le
  refine ⟨max 1 (R + b + Metric.diam P.carrier), zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro f hf q
  haveI : Nonempty P.carrier := P.nonempty_carrier.to_subtype
  obtain ⟨x, hx, y, ⟨p, rfl⟩, hd⟩ := exists_minSeparation_pair P.compact_carrier
    (isCompact_range f.continuous) P.nonempty_carrier (range_nonempty _)
  obtain ⟨g, hg⟩ := F.rigid f hf
  have hnear : dist (f p) x ≤ b := by rw [dist_comm, hd]; exact F.close f hf
  have hdiam : dist (f q) (f p) ≤ Metric.diam P.carrier := by
    rw [hg q, hg p, g.dist_eq]
    exact Metric.dist_le_diam_of_mem P.compact_carrier.isBounded q.property p.property
  have htri := dist_triangle (f q) (f p) (0 : Space)
  have htri' := dist_triangle (f p) x (0 : Space)
  simp only [dist_zero_right] at htri htri'
  exact (show ‖f q‖ ≤ R + b + Metric.diam P.carrier by linarith [hR x hx]).trans (le_max_right _ _)

private theorem exists_annulus_point {P : EmbeddedCircle} {b : ℝ} (F : TestFamily P b)
    (hb : 0 < b) {f : Pose P} (hf : f ∈ F.poses) :
    ∃ x : P.carrier, Metric.infDist (f x) P.carrier ∈ Ioo 0 (3 * b / 2) := by
  have hne : Nonempty P.carrier := P.nonempty_carrier.to_subtype
  have hne' : (range f).Nonempty := range_nonempty _
  obtain ⟨p, hp, q, ⟨x, rfl⟩, he⟩ := exists_minSeparation_pair P.compact_carrier
    (isCompact_range f.continuous) P.nonempty_carrier hne'
  let d : P.carrier → ℝ := fun y => Metric.infDist (f y) P.carrier
  have hclose : d x ≤ b := by
    have h := Metric.infDist_le_dist_of_mem (x := f x) hp
    rw [dist_comm, he] at h
    exact h.trans (F.close f hf)
  by_cases hx : 0 < d x
  · exact ⟨x, hx, by linarith⟩
  obtain ⟨q, ⟨y, rfl⟩, hy⟩ := not_subset.mp (F.escapes f hf)
  have hypos : 0 < d y :=
    (Metric.infDist_pos_iff_notMem_closure P.nonempty_carrier).mp
      (by simpa only [P.compact_carrier.isClosed.closure_eq] using hy)
  letI : PreconnectedSpace P.carrier := Subtype.preconnectedSpace (preconnected_carrier P)
  let a := min b (d y) / 2
  have ha : 0 < a := half_pos (lt_min hb hypos)
  have hab : a ≤ b := by
    have := min_le_left b (d y)
    dsimp [a]
    linarith
  have hay : a ≤ d y := by
    have := min_le_right b (d y)
    dsimp [a]
    linarith
  have hd : Continuous d := (Metric.continuous_infDist_pt _).comp f.continuous
  obtain ⟨z, hz⟩ := intermediate_value_univ x y hd
    (show a ∈ Icc (d x) (d y) from ⟨(le_of_not_gt hx).trans ha.le, hay⟩)
  exact ⟨z, by change d z ∈ _; rw [hz]; exact ⟨ha, by linarith⟩⟩

private theorem local_annulus_segment {P : EmbeddedCircle} {b : ℝ} (F : TestFamily P b)
    (hP : HasLocalSegments P) (hb : 0 < b) {f : Pose P} (hf : f ∈ F.poses) :
    ∃ τ, 0 < τ ∧ τ < b / 4 ∧ ∃ s : StraightSegment P, ∀ g : Pose P, dist g f < τ →
      ∀ t : unitInterval, Metric.infDist (g (s.param t)) P.carrier ∈ Icc τ (3 * b / 2 - τ) := by
  obtain ⟨x, hx⟩ := exists_annulus_point F hb hf
  obtain ⟨g, hg⟩ := F.rigid f hf
  let d := Metric.infDist (f x) P.carrier
  let τ := min b (min d (3 * b / 2 - d)) / 8
  have hτ : 0 < τ := by
    exact div_pos (lt_min hb (lt_min hx.1 (sub_pos.mpr hx.2))) (by norm_num)
  have hτb : τ < b / 4 := by
    have := min_le_left b (min d (3 * b / 2 - d))
    dsimp [τ]
    linarith
  have hτd : 8 * τ ≤ d := by
    have h := (min_le_right b (min d (3 * b / 2 - d))).trans (min_le_left d _)
    dsimp [τ]
    linarith
  have hτu : 8 * τ ≤ 3 * b / 2 - d := by
    have h := (min_le_right b (min d (3 * b / 2 - d))).trans (min_le_right d _)
    dsimp [τ]
    linarith
  let O : Set Space := {p | dist (Metric.infDist (g p) P.carrier) d < τ}
  have hO : IsOpen O := Metric.isOpen_ball.preimage ((Metric.continuous_infDist_pt _).comp g.continuous)
  have hxO : x.val ∈ O := by
    change dist (Metric.infDist (g x.val) P.carrier) d < τ
    rw [← hg x, show Metric.infDist (f x) P.carrier = d from rfl, dist_self]
    exact hτ
  obtain ⟨p, q, hpq, hp⟩ := hP O hO ⟨x.val, hxO, x.property⟩
  let s : StraightSegment P := ⟨p, q, hpq, fun _ hy => (hp hy).2⟩
  refine ⟨τ, hτ, hτb, s, fun k hk t => ?_⟩
  have hz : (s.param t).val ∈ segment ℝ p q := by
    rw [segment_eq_image_lineMap]
    exact ⟨t.val, t.property, rfl⟩
  have he : dist (Metric.infDist (f (s.param t)) P.carrier) d < τ := by
    rw [hg]
    exact (hp hz).1
  have hkk : dist (k (s.param t)) (f (s.param t)) < τ :=
    (ContinuousMap.dist_apply_le_dist (s.param t)).trans_lt hk
  have hh := (Metric.lipschitz_infDist_pt P.carrier).dist_le_mul (k (s.param t)) (f (s.param t))
  simp only [NNReal.coe_one, one_mul] at hh
  have htri := dist_triangle (Metric.infDist (k (s.param t)) P.carrier)
    (Metric.infDist (f (s.param t)) P.carrier) d
  have habs : |Metric.infDist (k (s.param t)) P.carrier - d| < 2 * τ := by
    rw [← Real.dist_eq]
    linarith
  obtain ⟨hl, hu⟩ := abs_lt.mp habs
  exact ⟨by linarith, by linarith⟩

theorem exists_pos_lt_finite {α : Type*} (A : Finset α) (f : α → ℝ)
    (hf : ∀ a ∈ A, 0 < f a) : ∃ τ > 0, ∀ a ∈ A, τ < f a := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | insert a A ha ih =>
    obtain ⟨τ, hτ, hsmall⟩ := ih fun p hp => hf p (Finset.mem_insert_of_mem hp)
    have hpos := hf a (Finset.mem_insert_self _ _)
    refine ⟨min τ (f a / 2), lt_min hτ (half_pos hpos), ?_⟩
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact (min_le_right _ _).trans_lt (half_lt_self hpos)
    · exact (min_le_left _ _).trans_lt (hsmall p hp)

/-- A finite list of straight segments with a common positive annulus margin. -/
structure AnnulusSamples {P : EmbeddedCircle} {b : ℝ} (F : TestFamily P b) where
  segments : Finset (StraightSegment P)
  margin : ℝ
  margin_pos : 0 < margin
  margin_small : margin < b / 4
  covers : ∀ f ∈ F.poses, ∃ s ∈ segments, ∀ t : unitInterval,
    Metric.infDist (f (s.param t)) P.carrier ∈ Icc margin (3 * b / 2 - margin)

theorem exists_annulus_samples {P : EmbeddedCircle} {b : ℝ} (F : TestFamily P b)
    (hP : HasLocalSegments P) (hb : 0 < b) : Nonempty (AnnulusSamples F) := by
  classical
  have h (f : F.poses) := local_annulus_segment F hP hb f.property
  choose τ hτ hτb s hs using h
  let U (f : F.poses) : Set (Pose P) := Metric.ball f.val (τ f)
  obtain ⟨J, hJ⟩ := F.compact.elim_finite_subcover U (fun _ => Metric.isOpen_ball) (by
    intro f hf
    exact mem_iUnion.mpr ⟨⟨f, hf⟩, Metric.mem_ball_self (hτ ⟨f, hf⟩)⟩)
  obtain ⟨a, ha, hsmall⟩ := exists_pos_lt_finite J τ fun f _ => hτ f
  let margin := min a (b / 8)
  have hmargin : 0 < margin := lt_min ha (by positivity)
  have hmarginb : margin < b / 4 := (min_le_right _ _).trans_lt (by linarith)
  refine ⟨⟨J.image s, margin, hmargin, hmarginb, fun f hf => ?_⟩⟩
  obtain ⟨j, hj⟩ := mem_iUnion.mp (hJ hf)
  obtain ⟨hjJ, hfj⟩ := mem_iUnion.mp hj
  refine ⟨s j, Finset.mem_image_of_mem s hjJ, fun t => ?_⟩
  have he := hs j f hfj t
  have hle : margin ≤ τ j := (min_le_left _ _).trans (hsmall j hjJ).le
  exact ⟨hle.trans he.1, he.2.trans (by linarith)⟩

end

end CookBorromean.Blocking
