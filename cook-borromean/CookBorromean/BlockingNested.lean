module

public import CookBorromean.BlockingBoxes
public import CookBorromean.BlockingSamples

@[expose] public section

set_option backward.isDefEq.respectTransparency false


/-! The nested finite unions retain at least half of a witness segment for each pose. -/

open Filter Set MeasureTheory
open scoped ENNReal Topology

namespace CookBorromean.Blocking

noncomputable section

/-- The retained full grid cells, before the first strict shrink. -/
structure Seed {P : EmbeddedCircle} {b : ℝ} {tests : Set (Set Space)}
    (samples : BoxSamples P b tests) where
  mesh : ℝ
  mesh_pos : 0 < mesh
  mesh_small : mesh < b / 32
  raw : Finset Cube
  onGrid : ∀ Q ∈ raw, ∃ k, Q = gridCube mesh mesh_pos k
  width : ∀ Q ∈ raw, Q.width ≤ mesh
  cores : (raw : Set Cube).Pairwise (fun Q Q' => Disjoint Q.core Q'.core)
  band : ∀ Q ∈ raw, ∀ x ∈ Q.carrier, Metric.infDist ((samples.coords.chart).symm x) P.carrier ∈
    Icc (samples.margin / 2) (3 * b / 2)
  covers : ∀ f : tests, ∃ s ∈ samples.segments, ∀ t, samples.sample f s t ∈ cubeUnion raw

theorem exists_seed {P : EmbeddedCircle} {b : ℝ} (hb : 0 < b)
    (samples : BoxSamples P b tests) : Nonempty (Seed samples) := by
  classical
  let mesh := min (b / 64) (samples.margin / 24)
  have hm : 0 < mesh := lt_min (by positivity) (by linarith [samples.margin_pos])
  have hmb : mesh < b / 32 := (min_le_left _ _).trans_lt (by linarith)
  have hmτ : 6 * mesh < samples.margin / 2 := by
    have h := min_le_right (b / 64) (samples.margin / 24)
    change mesh ≤ samples.margin / 24 at h
    linarith [samples.margin_pos]
  let M := ‖samples.coords.chart 0‖ + 2 * samples.radius
  obtain ⟨N, hN⟩ := exists_nat_gt (M / mesh)
  let indices : Finset (Fin 3 → ℤ) := Fintype.piFinset fun _ =>
    Finset.Icc (-(N : ℤ)) (N : ℤ)
  let good (Q : Cube) : Prop := ∀ x ∈ Q.carrier,
    Metric.infDist ((samples.coords.chart).symm x) P.carrier ∈ Icc (samples.margin / 2) (3 * b / 2)
  let raw := (indices.image (gridCube mesh hm)).filter good
  have onGrid (Q : Cube) (hQ : Q ∈ raw) : ∃ k, Q = gridCube mesh hm k := by
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hQ).1
    exact ⟨k, hk.symm⟩
  refine ⟨{
    mesh := mesh
    mesh_pos := hm
    mesh_small := hmb
    raw := raw
    onGrid := onGrid
    width := fun Q hQ => ?_
    cores := ?_
    band := fun Q hQ => (Finset.mem_filter.mp hQ).2
    covers := ?_ }⟩
  · obtain ⟨k, rfl⟩ := onGrid Q hQ
    exact le_rfl
  · intro Q hQ Q' hQ' hne
    obtain ⟨k, rfl⟩ := onGrid Q hQ
    obtain ⟨l, rfl⟩ := onGrid Q' hQ'
    exact gridCube_core_disjoint mesh hm (fun h => hne (congrArg (gridCube mesh hm) h))
  · intro f
    obtain ⟨s, hs, hann⟩ := samples.covers f
    refine ⟨s, hs, fun t => ?_⟩
    let p := samples.path f s t
    let y := samples.sample f s t
    let Q := gridCube mesh hm (gridIndex mesh y)
    have hy : y ∈ Q.carrier := mem_gridCube mesh hm y
    have hcoord : dist y (samples.coords.chart 0) ≤ 2 * ‖p‖ := by
      simpa only [BoxSamples.sample, p, y, dist_zero_right, NNReal.coe_ofNat] using
        samples.coords.lip.dist_le_mul p 0
    have hnorm : ‖y‖ ≤ M := by
      have ht := dist_triangle y (samples.coords.chart 0) (0 : Space)
      simp only [dist_zero_right] at ht
      dsimp [M]
      linarith [samples.bounded f s t]
    have hi : gridIndex mesh y ∈ indices := by
      apply Fintype.mem_piFinset.mpr
      intro i
      have ha : |y i| ≤ M := (PiLp.norm_apply_le y i).trans hnorm
      obtain ⟨hl, hu⟩ := abs_le.mp ha
      have hl' : -(N : ℝ) ≤ y i / mesh := by
        have hd := div_le_div_of_nonneg_right hl hm.le
        rw [neg_div] at hd
        linarith
      have hu' : y i / mesh ≤ (N : ℝ) :=
        (div_le_div_of_nonneg_right hu hm.le).trans hN.le
      apply Finset.mem_Icc.mpr
      constructor
      · apply Int.le_floor.mpr
        simpa only [Int.cast_neg, Int.cast_natCast] using hl'
      · change ⌊y i / mesh⌋ ≤ (N : ℤ)
        exact Int.cast_le.mp (show (⌊y i / mesh⌋ : ℝ) ≤ ((N : ℤ) : ℝ) by
          rw [Int.cast_natCast]; exact (Int.floor_le _).trans hu')
    have hgood : good Q := by
      intro x hx
      have hx' : dist ((samples.coords.chart).symm x) p ≤ 6 * mesh := by
        have he : (samples.coords.chart).symm y = p := (samples.coords.chart).symm_apply_apply p
        have hd := samples.coords.inverseLip.dist_le_mul x y
        rw [he, NNReal.coe_ofNat] at hd
        have hdiam : dist x y ≤ 3 * mesh := Q.dist_le hx hy
        linarith
      have hdiff := (Metric.lipschitz_infDist_pt P.carrier).dist_le_mul ((samples.coords.chart).symm x) p
      simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hdiff
      obtain ⟨hl, hu⟩ := abs_le.mp (hdiff.trans hx')
      have ha := hann t
      exact ⟨by linarith [ha.1], by linarith [ha.2]⟩
    exact mem_cubeUnion.mpr ⟨Q, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hi, hgood⟩, hy⟩

def lossBudget (n : ℕ) : ℝ := (1 / 4) * Iteration.budget n

theorem lossBudget_pos (n : ℕ) : 0 < lossBudget n :=
  mul_pos (by norm_num) (Iteration.budget_pos n)

theorem tsum_lossBudget : ∑' n, ENNReal.ofReal (lossBudget n) = ENNReal.ofReal (1 / 2) := by
  have hs : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => (lossBudget_pos n).le)
    (show Summable lossBudget from hs.mul_left _)]
  congr 1
  unfold lossBudget Iteration.budget
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

/-- A shrink width and its uniform loss estimate for one level. -/
structure ShrinkData {P : EmbeddedCircle} {b : ℝ} {tests : Set (Set Space)}
    (samples : BoxSamples P b tests) (raw : Finset Cube) (n : ℕ) where
  width : ℝ
  pos : 0 < width
  fits : ∀ Q ∈ raw, 2 * width < Q.width
  loss : ∀ f : tests, ∀ s ∈ samples.segments,
    volume {t : unitInterval | ∃ w ∈ familyWalls raw,
      |samples.sample f s t w.1 - w.2| < width} ≤ ENNReal.ofReal (lossBudget n)

theorem exists_shrink_data {P : EmbeddedCircle} {b : ℝ}
    (samples : BoxSamples P b tests) (raw : Finset Cube) (n : ℕ) :
    Nonempty (ShrinkData samples raw n) := by
  obtain ⟨d, hd, hD⟩ := samples.wall_width (familyWalls raw) _ (lossBudget_pos n)
  obtain ⟨r, hr, hR'⟩ := exists_pos_lt_finite raw (fun Q => Q.width / 2)
    (fun Q _ => half_pos Q.width_pos)
  refine ⟨{ width := min d r, pos := lt_min hd hr, fits := fun Q hQ => ?_, loss := ?_ }⟩
  · have hw := (min_le_right d r).trans_lt (hR' Q hQ)
    linarith
  · intro f s hs
    refine (measure_mono (t := {t : unitInterval | ∃ w ∈ familyWalls raw,
      |samples.sample f s t w.1 - w.2| < d}) ?_).trans (hD f s hs)
    rintro t ⟨w, hw, ht⟩
    exact ⟨w, hw, ht.trans_le (min_le_left _ _)⟩

structure Level {P : EmbeddedCircle} {b : ℝ} {tests : Set (Set Space)}
    (samples : BoxSamples P b tests) (mesh : ℝ) (n : ℕ) where
  raw : Finset Cube
  cores : (raw : Set Cube).Pairwise (fun Q Q' => Disjoint Q.core Q'.core)
  width : ∀ Q ∈ raw, Q.width ≤ mesh * Iteration.budget n
  shrink : ShrinkData samples raw n

def Level.shrunken {P : EmbeddedCircle} {b : ℝ} {tests : Set (Set Space)}
    {samples : BoxSamples P b tests} {mesh : ℝ} {n : ℕ} (L : Level samples mesh n) : Finset Cube :=
  shrunkFamily L.raw L.shrink.width L.shrink.fits

theorem Level.shrunken_disjoint {P : EmbeddedCircle} {b : ℝ} {tests : Set (Set Space)}
    {samples : BoxSamples P b tests} {mesh : ℝ} {n : ℕ} (L : Level samples mesh n) :
    (L.shrunken : Set Cube).Pairwise (fun Q Q' => Disjoint Q.carrier Q'.carrier) :=
  shrunkFamily_disjoint L.shrink.pos L.shrink.fits L.cores

/-- The dyadic levels are obtained by bisecting the already shrunken parent cubes. -/
def levels {P : EmbeddedCircle} {b : ℝ} {tests : Set (Set Space)}
    {samples : BoxSamples P b tests} (S : Seed samples) : ∀ n, Level samples S.mesh n
  | 0 => ⟨S.raw, S.cores, by simpa using S.width,
      Classical.choice (exists_shrink_data samples S.raw 0)⟩
  | n + 1 =>
    let L := levels S n
    ⟨children L.shrunken, children_core_disjoint L.shrunken_disjoint, by
      intro Q hQ
      obtain ⟨parent, hp, a, rfl⟩ := mem_children.mp hQ
      obtain ⟨raw, hr, hw, rfl⟩ := mem_shrunkFamily.mp hp
      have h := L.width raw hr
      have hpos := L.shrink.pos
      rw [Iteration.budget_succ]
      change (raw.width - 2 * L.shrink.width) / 2 ≤ S.mesh * (Iteration.budget n / 2)
      linarith,
      Classical.choice (exists_shrink_data samples (children L.shrunken) (n + 1))⟩

theorem levels_raw_zero {P : EmbeddedCircle} {b : ℝ} {tests : Set (Set Space)}
    {samples : BoxSamples P b tests} (S : Seed samples) :
    (levels S 0).raw = S.raw := rfl

theorem levels_raw_succ {P : EmbeddedCircle} {b : ℝ} {tests : Set (Set Space)}
    {samples : BoxSamples P b tests} (S : Seed samples) (n : ℕ) :
    (levels S (n + 1)).raw = children (levels S n).shrunken := rfl

def coordinateBlockingSet {P : EmbeddedCircle} {b : ℝ} {tests : Set (Set Space)}
    {samples : BoxSamples P b tests} (S : Seed samples) : Set Space :=
  ⋂ n, cubeUnion (levels S n).shrunken

theorem coordinateBlockingSet_compact {P : EmbeddedCircle} {b : ℝ} {tests : Set (Set Space)}
     {samples : BoxSamples P b tests} (S : Seed samples) :
    IsCompact (coordinateBlockingSet S) := by
  unfold coordinateBlockingSet
  exact (isCompact_cubeUnion (levels S 0).shrunken).of_isClosed_subset
    (isClosed_iInter fun n => (isCompact_cubeUnion (levels S n).shrunken).isClosed)
    (iInter_subset _ 0)

/-- A whole pose retains at least half of one selected straight segment in the nested intersection. -/
theorem coordinateBlockingSet_retains {P : EmbeddedCircle} {b : ℝ} {tests : Set (Set Space)}
     {samples : BoxSamples P b tests} (S : Seed samples) (f : tests) :
    ∃ s ∈ samples.segments, ENNReal.ofReal (1 / 2) ≤
      volume ((samples.sample f s) ⁻¹' coordinateBlockingSet S) := by
  classical
  obtain ⟨s, hs, hfirst⟩ := S.covers f
  let L := levels S
  let G := (samples.sample f s) ⁻¹' coordinateBlockingSet S
  let loss (n : ℕ) : Set unitInterval := {t | ∃ w ∈ familyWalls (L n).raw,
    |samples.sample f s t w.1 - w.2| < (L n).shrink.width}
  have hloss : volume (⋃ n, loss n) ≤ ENNReal.ofReal (1 / 2) := by
    calc
      _ ≤ ∑' n, volume (loss n) := measure_iUnion_le _
      _ ≤ ∑' n, ENNReal.ofReal (lossBudget n) :=
        ENNReal.tsum_le_tsum fun n => (L n).shrink.loss f s hs
      _ = _ := tsum_lossBudget
  have hcover : univ ⊆ G ∪ ⋃ n, loss n := by
    intro t _
    by_cases hg : t ∈ G
    · exact Or.inl hg
    have hnot : ∃ n, samples.sample f s t ∉ cubeUnion (L n).shrunken := by
      apply not_forall.mp
      simpa only [G, coordinateBlockingSet, mem_preimage, mem_iInter, L] using hg
    let n := Nat.find hnot
    have hn : samples.sample f s t ∉ cubeUnion (L n).shrunken := Nat.find_spec hnot
    have hraw : samples.sample f s t ∈ cubeUnion (L (Nat.find hnot)).raw := by
      cases he : Nat.find hnot with
      | zero => exact hfirst t
      | succ k =>
        have hk : k < Nat.find hnot := by rw [he]; exact Nat.lt_succ_self k
        have hgood : samples.sample f s t ∈ cubeUnion (L k).shrunken := by
          by_contra hh
          exact (not_le_of_gt hk) (Nat.find_min' hnot hh)
        change samples.sample f s t ∈ cubeUnion (children (L k).shrunken)
        rw [cubeUnion_children]
        exact hgood
    exact Or.inr (mem_iUnion.mpr ⟨n, cubeUnion_shrink_loss (L n).shrink.fits hraw hn⟩)
  have htotal : (1 : ℝ≥0∞) ≤ volume G + ENNReal.ofReal (1 / 2) := by
    calc
      _ = volume (univ : Set unitInterval) := (measure_univ).symm
      _ ≤ volume (G ∪ ⋃ n, loss n) := measure_mono hcover
      _ ≤ volume G + volume (⋃ n, loss n) := measure_union_le _ _
      _ ≤ _ := add_le_add_right hloss _
  refine ⟨s, hs, ?_⟩
  change ENNReal.ofReal (1 / 2) ≤ volume G
  have he : ENNReal.ofReal (1 / 2) = (1 : ℝ≥0∞) - ENNReal.ofReal (1 / 2) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by norm_num)]
    norm_num
  rw [he]
  exact tsub_le_iff_right.mpr htotal

end

end CookBorromean.Blocking
