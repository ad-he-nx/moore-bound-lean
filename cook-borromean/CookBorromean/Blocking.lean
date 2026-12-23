module

public import CookBorromean.BlockingNested

@[expose] public section

set_option backward.privateInPublic true
set_option backward.isDefEq.respectTransparency false


/-!
# Collared blocking sets for congruent copies

Each level uses one common piecewise affine coordinate chart. The enlarged
cells contain the original cells in their interiors and remain within the
raw cells in the original coordinates.
-/

open Set MeasureTheory
open scoped ENNReal

namespace CookBorromean.Blocking

noncomputable section

private structure Collars {P : EmbeddedCircle} {b : ℝ} {tests : Set (Set Space)}
    {samples : BoxSamples P b tests} {mesh : ℝ} {n : ℕ} (L : Level samples mesh n) where
  η : ℝ
  η_pos : 0 < η
  η_small : 2 * η < L.shrink.width
  η_annulus : η ≤ samples.margin / 8
  chart : Space ≃ₜ Space
  forwardLip : LipschitzWith 2 chart
  inverseLip : LipschitzWith 2 chart.symm
  affine : AffineCover chart
  inverseAffine : AffineCover chart.symm
  approx : ∀ x, dist (chart x) (samples.coords.chart x) < η
  inverseApprox : ∀ x, dist (chart.symm x) ((samples.coords.chart).symm x) < 2 * η

private theorem exists_collars {P : EmbeddedCircle} {b : ℝ} {tests : Set (Set Space)}
    {samples : BoxSamples P b tests} {mesh : ℝ} {n : ℕ} (L : Level samples mesh n) :
    Nonempty (Collars L) := by
  let η := min (L.shrink.width / 4) (samples.margin / 8)
  have hη : 0 < η := lt_min (by linarith [L.shrink.pos]) (by linarith [samples.margin_pos])
  have hη' : 2 * η < L.shrink.width := by
    have hl : η ≤ L.shrink.width / 4 := min_le_left _ _
    linarith [L.shrink.pos]
  obtain ⟨G, hLipF, hLipI, ⟨A⟩, ⟨B⟩, hForward, hInverse⟩ := samples.coords.approximate η hη
  exact ⟨⟨η, hη, hη', min_le_right _ _, G, hLipF, hLipI, A, B, hForward, hInverse⟩⟩

private def Collars.expanded {P : EmbeddedCircle} {b : ℝ} {tests : Set (Set Space)}
    {samples : BoxSamples P b tests} {mesh : ℝ} {n : ℕ} {L : Level samples mesh n}
    (C : Collars L) (Q : ↥L.raw) : Cube :=
  (Q.val.shrink L.shrink.width (L.shrink.fits _ Q.property)).enlarge C.η C.η_pos.le

private def Collars.cell {P : EmbeddedCircle} {b : ℝ} {tests : Set (Set Space)}
    {samples : BoxSamples P b tests} {mesh : ℝ} {n : ℕ} {L : Level samples mesh n}
    (C : Collars L) (Q : ↥L.raw) : Set Space :=
  C.chart.symm '' (C.expanded Q).carrier

private theorem Collars.original_inside {P : EmbeddedCircle} {b : ℝ} {tests : Set (Set Space)}
    {samples : BoxSamples P b tests} {mesh : ℝ} {n : ℕ} {L : Level samples mesh n}
    (C : Collars L) (Q : ↥L.raw) :
    (samples.coords.chart).symm '' (Q.val.shrink L.shrink.width (L.shrink.fits _ Q.property)).carrier ⊆
      interior (C.cell Q) := by
  rintro _ ⟨y, hy, rfl⟩
  let x := (samples.coords.chart).symm y
  have hx : dist (C.chart x) y < C.η := by
    have h := C.approx x
    rwa [show samples.coords.chart x = y from (samples.coords.chart).apply_symm_apply y] at h
  have hz : C.chart x ∈ (C.expanded Q).core :=
    Cube.enlarge_mem_core _ C.η_pos hy fun i => (coordinate_abs_sub_le _ _ i).trans_lt hx
  have hopen : IsOpen (C.chart.symm '' (C.expanded Q).core) :=
    C.chart.symm.isOpenMap _ (C.expanded Q).isOpen_core
  apply interior_maximal (image_mono (C.expanded Q).core_subset) hopen
  exact ⟨C.chart x, hz, C.chart.symm_apply_apply x⟩

private theorem Collars.inside_raw {P : EmbeddedCircle} {b : ℝ} {tests : Set (Set Space)}
    {samples : BoxSamples P b tests} {mesh : ℝ} {n : ℕ} {L : Level samples mesh n}
    (C : Collars L) (Q : ↥L.raw) : C.cell Q ⊆ (samples.coords.chart).symm '' Q.val.core := by
  rintro _ ⟨z, hz, rfl⟩
  let x := C.chart.symm z
  have hdist : dist (samples.coords.chart x) z < C.η := by
    rw [dist_comm]
    have h := C.approx x
    rwa [show C.chart x = z from C.chart.apply_symm_apply z] at h
  have hy : samples.coords.chart x ∈ Q.val.core :=
    Q.val.enlarge_shrink_mem_core (L.shrink.fits _ Q.property) C.η_pos.le C.η_small hz
      fun i => ((coordinate_abs_sub_le _ _ i).trans_lt hdist).le
  exact ⟨samples.coords.chart x, hy, (samples.coords.chart).symm_apply_apply x⟩

private theorem Collars.expanded_inside {P : EmbeddedCircle} {b : ℝ} {tests : Set (Set Space)}
    {samples : BoxSamples P b tests} {mesh : ℝ} {n : ℕ} {L : Level samples mesh n}
    (C : Collars L) (Q : ↥L.raw) : (C.expanded Q).carrier ⊆ Q.val.core := by
  intro x hx
  exact Q.val.enlarge_shrink_mem_core (L.shrink.fits _ Q.property) C.η_pos.le C.η_small hx
    fun i => by simp [C.η_pos.le]

private theorem Collars.disjoint_cells {P : EmbeddedCircle} {b : ℝ} {tests : Set (Set Space)}
    {samples : BoxSamples P b tests} {mesh : ℝ} {n : ℕ} {L : Level samples mesh n}
    (C : Collars L) : Pairwise fun Q Q' : ↥L.raw => Disjoint (C.cell Q) (C.cell Q') := by
  intro Q Q' hne
  have h := L.cores Q.property Q'.property (fun h => hne (Subtype.ext h))
  apply Disjoint.mono (C.inside_raw Q) (C.inside_raw Q')
  apply Set.disjoint_left.mpr
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
  have e := (samples.coords.chart).symm.injective he
  exact Set.disjoint_left.mp h hx (e ▸ hy)

private theorem Collars.cell_dist {P : EmbeddedCircle} {b : ℝ} {tests : Set (Set Space)}
    {samples : BoxSamples P b tests} {mesh : ℝ} {n : ℕ} {L : Level samples mesh n}
    (C : Collars L) (Q : ↥L.raw) {x y : Space} (hx : x ∈ C.cell Q) (hy : y ∈ C.cell Q) :
    dist x y ≤ 6 * mesh * Iteration.budget n := by
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨v, hv, rfl⟩ := hy
  have h := C.inverseLip.dist_le_mul u v
  simp only [NNReal.coe_ofNat] at h
  have hd := (C.expanded Q).dist_le hu hv
  have hwidth : (C.expanded Q).width ≤ mesh * Iteration.budget n := by
    change Q.val.width - 2 * L.shrink.width + 2 * C.η ≤ mesh * Iteration.budget n
    linarith [L.width Q.val Q.property, C.η_small, L.shrink.pos]
  linarith

/-- The compact blocking set and its collared defining sequence. The common
first grid chart supplies full cells and their smaller interior cells. -/
structure BlockingTower {P : EmbeddedCircle} {b : ℝ} (tests : Set (Set Space)) where
  blockingSet : Set Space
  compact : IsCompact blockingSet
  hits : ∀ f ∈ tests, (blockingSet ∩ f).Nonempty
  mesh : ℝ
  mesh_pos : 0 < mesh
  mesh_small : mesh < b / 32
  raw : ℕ → Finset Cube
  expanded : ∀ n, ↥(raw n) → Cube
  chart : ℕ → Space ≃ₜ Space
  chartAffine : ∀ n, AffineCover (chart n)
  inverseAffine : ∀ n, AffineCover (chart n).symm
  chartForwardLip : ∀ n, LipschitzWith 2 (chart n)
  chartInverseLip : ∀ n, LipschitzWith 2 (chart n).symm
  first_on_grid : ∀ Q : ↥(raw 0), ∃ k, Q.val = gridCube mesh mesh_pos k
  first_expanded_inside : ∀ Q : ↥(raw 0), (expanded 0 Q).carrier ⊆ Q.val.core
  first_raw_safe : ∀ Q : ↥(raw 0), ∀ x ∈ (chart 0).symm '' Q.val.carrier,
    x ∉ P.carrier ∧ Metric.infDist x P.carrier < 2 * b
  disjoint : ∀ n, Pairwise fun Q Q' : ↥(raw n) =>
    Disjoint ((chart n).symm '' (expanded n Q).carrier) ((chart n).symm '' (expanded n Q').carrier)
  nested : ∀ n (Q : ↥(raw (n + 1))), ∃ Q' : ↥(raw n),
    (chart (n + 1)).symm '' (expanded (n + 1) Q).carrier ⊆
      interior ((chart n).symm '' (expanded n Q').carrier)
  cell_dist : ∀ n (Q : ↥(raw n)) {x y : Space},
    x ∈ (chart n).symm '' (expanded n Q).carrier →
    y ∈ (chart n).symm '' (expanded n Q).carrier →
    dist x y ≤ 6 * mesh * Iteration.budget n
  intersection : blockingSet = ⋂ n, ⋃ Q : ↥(raw n), (chart n).symm '' (expanded n Q).carrier

def BlockingTower.cell {P : EmbeddedCircle} {b : ℝ} {tests : Set (Set Space)} (T : BlockingTower (P := P) (b := b) tests)
    (n : ℕ) (Q : ↥(T.raw n)) : Set Space :=
  (T.chart n).symm '' (T.expanded n Q).carrier

theorem BlockingTower.compact_cell {P : EmbeddedCircle} {b : ℝ} {tests : Set (Set Space)}
    (T : BlockingTower (P := P) (b := b) tests) (n : ℕ) (Q : ↥(T.raw n)) : IsCompact (T.cell n Q) :=
  (T.expanded n Q).isCompact_carrier.image (T.chart n).symm.continuous

theorem BlockingTower.summable_diameter_bound {P : EmbeddedCircle} {b : ℝ} {tests : Set (Set Space)}
    (T : BlockingTower (P := P) (b := b) tests) :
    ∃ d : ℕ → ℝ, Summable d ∧ ∀ n (Q : ↥(T.raw n)), Metric.diam (T.cell n Q) ≤ d n := by
  have hs : Summable Iteration.budget :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  refine ⟨fun n => 6 * T.mesh * Iteration.budget n, hs.mul_left _, fun n Q => ?_⟩
  exact Metric.diam_le_of_forall_dist_le
    (mul_nonneg (mul_nonneg (by norm_num) T.mesh_pos.le) (Iteration.budget_pos n).le)
    (fun _ hx _ hy => T.cell_dist n Q hx hy)

private theorem raw_child_of_level {P : EmbeddedCircle} {b : ℝ} {tests : Set (Set Space)}
    {samples : BoxSamples P b tests} (S : Seed samples) (n : ℕ)
    (Q : ↥((levels S (n + 1)).raw)) :
    ∃ Q' : ↥((levels S n).raw), Q.val.core ⊆
      (Q'.val.shrink (levels S n).shrink.width
        ((levels S n).shrink.fits _ Q'.property)).carrier := by
  obtain ⟨Q, hQ⟩ := Q
  have hQ' : Q ∈ children (levels S n).shrunken := by
    simpa only [levels_raw_succ] using hQ
  obtain ⟨A, hA, a, hAQ⟩ := mem_children.mp hQ'
  obtain ⟨B, hB, hw, hBA⟩ := mem_shrunkFamily.mp hA
  refine ⟨⟨B, hB⟩, ?_⟩
  change Q.core ⊆
    (B.shrink (levels S n).shrink.width ((levels S n).shrink.fits B hB)).carrier
  rw [← hAQ]
  have he : B.shrink (levels S n).shrink.width
      ((levels S n).shrink.fits B hB) = A := hBA
  rw [he]
  exact (A.child a).core_subset.trans (A.child_subset a)

/-- Build the collared blocking tower from annulus paths and slab bounds. -/
theorem exists_blocking_tower_of_samples {P : EmbeddedCircle} {b : ℝ} {tests : Set (Set Space)}
    (samples : BoxSamples P b tests) (hb : 0 < b) : Nonempty (BlockingTower (P := P) (b := b) tests) := by
  obtain ⟨S⟩ := exists_seed hb samples
  let L := levels S
  let C (n : ℕ) : Collars (L n) := Classical.choice (exists_collars (L n))
  let E := (samples.coords.chart).symm '' coordinateBlockingSet S
  refine ⟨{
    blockingSet := E
    compact := (coordinateBlockingSet_compact S).image (samples.coords.chart).symm.continuous
    hits := ?_
    mesh := S.mesh
    mesh_pos := S.mesh_pos
    mesh_small := S.mesh_small
    raw := fun n => (L n).raw
    expanded := fun n => (C n).expanded
    chart := fun n => (C n).chart
    chartAffine := fun n => (C n).affine
    inverseAffine := fun n => (C n).inverseAffine
    chartForwardLip := fun n => (C n).forwardLip
    chartInverseLip := fun n => (C n).inverseLip
    first_on_grid := fun Q => S.onGrid Q.val Q.property
    first_expanded_inside := fun Q => (C 0).expanded_inside Q
    first_raw_safe := ?_
    disjoint := fun n => (C n).disjoint_cells
    nested := ?_
    cell_dist := fun n Q {x y} hx hy => (C n).cell_dist Q (x := x) (y := y) hx hy
    intersection := ?_ }⟩
  · intro f hf
    obtain ⟨s, _, hs⟩ := coordinateBlockingSet_retains S ⟨f, hf⟩
    have hne : ((samples.sample ⟨f, hf⟩ s) ⁻¹' coordinateBlockingSet S).Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty.mp h, measure_empty] at hs
      exact (not_le_of_gt (ENNReal.ofReal_pos.mpr (by norm_num))) hs
    obtain ⟨t, ht⟩ := hne
    exact ⟨samples.path ⟨f, hf⟩ s t, ⟨_, ht, samples.coords.chart.symm_apply_apply _⟩,
      samples.path_mem ⟨f, hf⟩ s t⟩
  · intro Q
    rintro _ ⟨x, hx, rfl⟩
    have hm := S.band Q.val Q.property x hx
    have ha := (C 0).inverseApprox x
    have hη := (C 0).η_annulus
    have ht := (Metric.lipschitz_infDist_pt P.carrier).dist_le_mul
      ((C 0).chart.symm x) ((samples.coords.chart).symm x)
    simp only [NNReal.coe_one, one_mul, Real.dist_eq] at ht
    obtain ⟨hl, hu⟩ := abs_le.mp ht
    have hp : 0 < Metric.infDist ((C 0).chart.symm x) P.carrier := by
      linarith [hm.1, samples.margin_pos]
    exact ⟨fun hp' => (ne_of_gt hp) (Metric.infDist_zero_of_mem hp'),
      by linarith [hm.2, samples.margin_small]⟩
  · intro n Q
    obtain ⟨Q', hQ'⟩ := raw_child_of_level S n Q
    exact ⟨Q', ((C (n + 1)).inside_raw Q).trans
      ((image_mono hQ').trans ((C n).original_inside Q'))⟩
  · ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      apply mem_iInter.mpr
      intro n
      have h := mem_iInter.mp hy n
      obtain ⟨Q, hQ, hyQ⟩ := mem_cubeUnion.mp h
      obtain ⟨B, hB, hw, rfl⟩ := mem_shrunkFamily.mp hQ
      exact mem_iUnion.mpr ⟨⟨B, hB⟩, interior_subset
        ((C n).original_inside ⟨B, hB⟩ ⟨y, hyQ, rfl⟩)⟩
    · intro hx
      refine ⟨samples.coords.chart x, mem_iInter.mpr (fun n => ?_), (samples.coords.chart).symm_apply_apply x⟩
      obtain ⟨Q, hQ⟩ := mem_iUnion.mp (mem_iInter.mp hx (n + 1))
      obtain ⟨Q', hQ'⟩ := raw_child_of_level S n Q
      obtain ⟨y, hy, he⟩ := (C (n + 1)).inside_raw Q hQ
      have hey : y = samples.coords.chart x := by
        simpa only [Homeomorph.apply_symm_apply] using congrArg (samples.coords.chart) he
      refine mem_cubeUnion.mpr ⟨_, mem_shrunkFamily.mpr
        ⟨Q'.val, Q'.property, (L n).shrink.fits _ Q'.property, rfl⟩, ?_⟩
      rw [← hey]
      exact hQ' hy

theorem exists_blocking_tower {P : EmbeddedCircle} {b : ℝ} (F : TestFamily P b)
    (hP : HasLocalSegments P) (hb : 0 < b) :
    Nonempty (BlockingTower (P := P) (b := b) F.carriers) := by
  obtain ⟨samples⟩ := exists_boxSamples_of_segments F hP hb
  exact exists_blocking_tower_of_samples samples hb

end

end CookBorromean.Blocking
