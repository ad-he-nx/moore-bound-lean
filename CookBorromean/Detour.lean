module

public import CookBorromean.Coordinates
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

set_option backward.privateInPublic true
set_option backward.isDefEq.respectTransparency false


/-!
# The local detour of Section 4

The formulas and estimates are stated in Euclidean space. The inverse homeomorphism
takes the transverse segment to the spike.
-/

open Set

namespace CookBorromean.Detour

noncomputable section

/-- The closed box on which the detour acts. -/
def box : Set Space :=
  {p | p 0 ∈ Icc (-1) 2 ∧ p 1 ∈ Icc (-1) 1 ∧ p 2 ∈ Icc (-1) 1}

theorem isCompact_box : IsCompact box := by
  let assemble : ℝ × ℝ × ℝ → Space := fun p => point p.1 p.2.1 p.2.2
  have hc : Continuous assemble :=
    continuous_point continuous_fst continuous_snd.fst continuous_snd.snd
  have he : box = assemble '' (Icc (-1) 2 ×ˢ (Icc (-1) 1 ×ˢ Icc (-1) 1)) := by
    ext p
    constructor
    · intro hp
      exact ⟨(p 0, p 1, p 2), hp, point_coordinates p⟩
    · rintro ⟨⟨x, y, z⟩, h, rfl⟩
      exact ⟨h.1, h.2.1, h.2.2⟩
  rw [he]
  exact (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image hc

/-- The continuous piecewise affine interpolant of the four knots, extended affinely
on the two outer intervals. -/
def interpolate (δ x : ℝ) : ℝ :=
  δ * x - δ + (1 - 2 * δ) * min x 0 + (2 - δ) * max (x - 1) 0

theorem interpolate_left (δ : ℝ) {x : ℝ} (hx : x ≤ 0) :
    interpolate δ x = (1 - δ) * x - δ := by
  rw [interpolate, min_eq_left hx, max_eq_right (by linarith)]
  ring

theorem interpolate_middle (δ : ℝ) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    interpolate δ x = δ * (x - 1) := by
  rw [interpolate, min_eq_right hx, max_eq_right (by linarith)]
  ring

theorem interpolate_right (δ : ℝ) {x : ℝ} (hx : 1 ≤ x) :
    interpolate δ x = 2 * x - 2 := by
  rw [interpolate, min_eq_right (by linarith), max_eq_left (by linarith)]
  ring

theorem continuous_interpolate (δ : ℝ) : Continuous (interpolate δ) := by
  unfold interpolate
  exact ((continuous_const.mul continuous_id).sub continuous_const).add
    (continuous_const.mul (continuous_id.min continuous_const)) |>.add
    (continuous_const.mul ((continuous_id.sub continuous_const).max continuous_const))

@[simp] theorem interpolate_neg_one (δ : ℝ) : interpolate δ (-1) = -1 := by
  rw [interpolate_left δ (by norm_num : (-1 : ℝ) ≤ 0)]
  ring

@[simp] theorem interpolate_zero (δ : ℝ) : interpolate δ 0 = -δ := by
  rw [interpolate_middle δ le_rfl (by norm_num : (0 : ℝ) ≤ 1)]
  ring

@[simp] theorem interpolate_one (δ : ℝ) : interpolate δ 1 = 0 := by
  rw [interpolate_right δ le_rfl]
  norm_num

@[simp] theorem interpolate_two (δ : ℝ) : interpolate δ 2 = 2 := by
  rw [interpolate_right δ (by norm_num : (1 : ℝ) ≤ 2)]
  norm_num

theorem strictMono_interpolate {δ : ℝ} (hδ : 0 < δ) (hhalf : δ ≤ 1 / 2) :
    StrictMono (interpolate δ) := by
  intro x y hxy
  have ha := mul_pos hδ (sub_pos.mpr hxy)
  have hb := mul_nonneg (show 0 ≤ 1 - 2 * δ by linarith)
    (sub_nonneg.mpr (min_le_min_right (0 : ℝ) hxy.le))
  have hc := mul_nonneg (show 0 ≤ 2 - δ by linarith)
    (sub_nonneg.mpr (max_le_max_right (0 : ℝ) (sub_le_sub_right hxy.le 1)))
  dsimp [interpolate]
  nlinarith only [ha, hb, hc]

theorem interpolate_displacement {δ x : ℝ} (hδ : 0 ≤ δ) (hhalf : δ ≤ 1 / 2)
    (hx : x ∈ Icc (-1 : ℝ) 2) :
    0 ≤ x - interpolate δ x ∧ x - interpolate δ x ≤ 1 := by
  obtain ⟨hleft, hright⟩ := hx
  rcases le_or_gt x 0 with hneg | hpos
  · rw [interpolate_left δ hneg]
    constructor <;> nlinarith [mul_nonneg hδ (show 0 ≤ x + 1 by linarith),
      mul_nonneg hδ (neg_nonneg.mpr hneg)]
  rcases le_or_gt x 1 with hone | hone
  · rw [interpolate_middle δ hpos.le hone]
    constructor <;> nlinarith [mul_nonneg hδ (show 0 ≤ 1 - x by linarith),
      mul_nonneg (show 0 ≤ 1 - δ by linarith) (show 0 ≤ 1 - x by linarith)]
  · rw [interpolate_right δ hone.le]
    constructor <;> linarith

theorem interpolate_uniform {δ x : ℝ} (hδ : 0 ≤ δ) (hx : x ∈ Icc (-1 : ℝ) 2) :
    |interpolate δ x - interpolate 0 x| ≤ δ := by
  obtain ⟨hleft, _⟩ := hx
  rcases le_or_gt x 0 with hneg | hpos
  · rw [interpolate_left δ hneg, interpolate_left 0 hneg, abs_le]
    constructor <;> nlinarith [mul_nonneg hδ (show 0 ≤ x + 1 by linarith),
      mul_nonneg hδ (neg_nonneg.mpr hneg)]
  rcases le_or_gt x 1 with hone | hone
  · rw [interpolate_middle δ hpos.le hone, interpolate_middle 0 hpos.le hone, abs_le]
    constructor <;> nlinarith [mul_nonneg hδ hpos.le,
      mul_nonneg hδ (show 0 ≤ 1 - x by linarith)]
  · simp [interpolate_right, hone.le, hδ]

/-- The first coordinate of the detour along a fixed transverse fiber. -/
def fiber (δ y z x : ℝ) : ℝ := min x (interpolate δ x + 2 * max |y| |z|)

def map (δ : ℝ) (p : Space) : Space :=
  point (fiber δ (p 1) (p 2) (p 0)) (p 1) (p 2)

theorem continuous_fiber (δ y z : ℝ) : Continuous (fiber δ y z) :=
  continuous_id.min ((continuous_interpolate δ).add continuous_const)

theorem continuous_map (δ : ℝ) : Continuous (map δ) := by
  have hx := continuous_coordinate 0
  have hy := continuous_coordinate 1
  have hz := continuous_coordinate 2
  exact continuous_point
    (hx.min (((continuous_interpolate δ).comp hx).add
      (continuous_const.mul (hy.abs.max hz.abs)))) hy hz

theorem strictMono_fiber {δ : ℝ} (hδ : 0 < δ) (hhalf : δ ≤ 1 / 2) (y z : ℝ) :
    StrictMono (fiber δ y z) := by
  intro x x' h
  exact lt_min ((min_le_left _ _).trans_lt h)
    ((min_le_right _ _).trans_lt (add_lt_add_left (strictMono_interpolate hδ hhalf h) _))

private theorem transverse_nonneg (y z : ℝ) : 0 ≤ max |y| |z| :=
  (abs_nonneg y).trans (le_max_left _ _)

@[simp] theorem fiber_neg_one (δ y z : ℝ) : fiber δ y z (-1) = -1 := by
  rw [fiber, interpolate_neg_one]
  exact min_eq_left (by linarith [transverse_nonneg y z])

@[simp] theorem fiber_two (δ y z : ℝ) : fiber δ y z 2 = 2 := by
  rw [fiber, interpolate_two]
  exact min_eq_left (by linarith [transverse_nonneg y z])

theorem mapsTo_box {δ : ℝ} (hδ : 0 < δ) (hhalf : δ ≤ 1 / 2) : MapsTo (map δ) box box := by
  intro p hp
  have hm := (strictMono_fiber hδ hhalf (p 1) (p 2)).monotone
  have hl := hm hp.1.1
  have hu := hm hp.1.2
  simpa [box, map] using
    (show fiber δ (p 1) (p 2) (p 0) ∈ Icc (-1) 2 ∧ _ from
      ⟨⟨by simpa using hl, by simpa using hu⟩, hp.2⟩)

theorem injective_map {δ : ℝ} (hδ : 0 < δ) (hhalf : δ ≤ 1 / 2) :
    Function.Injective (map δ) := by
  intro p q h
  have hy : p 1 = q 1 := by simpa [map] using congrArg (fun v : Space => v 1) h
  have hz : p 2 = q 2 := by simpa [map] using congrArg (fun v : Space => v 2) h
  have hx : fiber δ (p 1) (p 2) (p 0) = fiber δ (q 1) (q 2) (q 0) := by
    simpa [map] using congrArg (fun v : Space => v 0) h
  rw [← hy, ← hz] at hx
  exact point_ext ((strictMono_fiber hδ hhalf _ _).injective hx) hy hz

theorem surjOn_box (δ : ℝ) : SurjOn (map δ) box box := by
  intro p hp
  have hp' : p 0 ∈ Icc (fiber δ (p 1) (p 2) (-1)) (fiber δ (p 1) (p 2) 2) := by
    simpa using hp.1
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 2)
    (continuous_fiber δ (p 1) (p 2)).continuousOn hp'
  refine ⟨point x (p 1) (p 2), by simpa [box] using And.intro hx hp.2, ?_⟩
  exact point_ext (by simpa [map] using he) (by simp [map]) (by simp [map])

/-- The detour on the closed box is an ambient homeomorphism of that box. -/
noncomputable def homeomorph {δ : ℝ} (hδ : 0 < δ) (hhalf : δ ≤ 1 / 2) : box ≃ₜ box := by
  let f : box → box := fun p => ⟨map δ p, mapsTo_box hδ hhalf p.property⟩
  have hf : Function.Bijective f := by
    constructor
    · intro p q h
      exact Subtype.ext ((injective_map hδ hhalf) (congrArg Subtype.val h))
    · intro p
      obtain ⟨q, hq, he⟩ := surjOn_box δ p.property
      exact ⟨⟨q, hq⟩, Subtype.ext he⟩
  letI : CompactSpace box := isCompact_iff_compactSpace.mp isCompact_box
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf)
    (((continuous_map δ).comp continuous_subtype_val).subtype_mk _)

@[simp] theorem homeomorph_apply {δ : ℝ} (hδ : 0 < δ) (hhalf : δ ≤ 1 / 2) (p : box) :
    (homeomorph hδ hhalf p).val = map δ p := rfl

theorem map_fixes_frontier {δ : ℝ} (hδ : 0 ≤ δ) (hhalf : δ ≤ 1 / 2)
    {p : Space} (hp : p ∈ frontier box) : map δ p = p := by
  have hpbox : p ∈ box := by
    simpa only [isCompact_box.isClosed.closure_eq] using frontier_subset_closure hp
  suffices h : fiber δ (p 1) (p 2) (p 0) = p 0 by simp [map, h]
  by_cases hl : p 0 = -1
  · simp [hl]
  by_cases hu : p 0 = 2
  · simp [hu]
  by_cases ht : 1 ≤ max |p 1| |p 2|
  · exact min_eq_left (by linarith [(interpolate_displacement hδ hhalf hpbox.1).2])
  have hmax := lt_of_not_ge ht
  let core : Set Space :=
    {q | q 0 ∈ Ioo (-1) 2 ∧ q 1 ∈ Ioo (-1) 1 ∧ q 2 ∈ Ioo (-1) 1}
  have hc : IsOpen core :=
    (isOpen_Ioo.preimage (continuous_coordinate 0)).inter
      ((isOpen_Ioo.preimage (continuous_coordinate 1)).inter
        (isOpen_Ioo.preimage (continuous_coordinate 2)))
  have hs : core ⊆ box :=
    fun _ h => ⟨Ioo_subset_Icc_self h.1, Ioo_subset_Icc_self h.2.1, Ioo_subset_Icc_self h.2.2⟩
  have hpc : p ∈ core :=
    ⟨⟨lt_of_le_of_ne hpbox.1.1 (Ne.symm hl), lt_of_le_of_ne hpbox.1.2 hu⟩,
      abs_lt.mp ((le_max_left _ _).trans_lt hmax),
      abs_lt.mp ((le_max_right _ _).trans_lt hmax)⟩
  exact (hp.2 (interior_maximal hs hc hpc)).elim

/-- The detour maps converge uniformly on the box to the continuous map at zero thickness. -/
theorem map_uniform {δ : ℝ} (hδ : 0 ≤ δ) {p : Space} (hp : p ∈ box) :
    dist (map δ p) (map 0 p) ≤ δ := by
  rw [map, map, dist_point_x]
  unfold fiber
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
  · simpa using hδ
  · simpa only [add_sub_add_right_eq_sub] using interpolate_uniform hδ hp.1

def transverseSegment : Set Space :=
  (fun y : ℝ => point 0 y 0) '' Icc (-1) 1

def detourSegment : Set Space :=
  (fun x : ℝ => point x 0 0) '' Icc 0 1

def spikeX (δ y : ℝ) : ℝ := max 0 (1 - 2 * |y| / δ)

def spikePoint (δ y : ℝ) : Space := point (spikeX δ y) y 0

def spike (δ : ℝ) : Set Space := spikePoint δ '' Icc (-1) 1

theorem spikeX_mem {δ : ℝ} (hδ : 0 < δ) (y : ℝ) : spikeX δ y ∈ Icc 0 1 :=
  ⟨le_max_left _ _, max_le zero_le_one
    (sub_le_self _ (div_nonneg (mul_nonneg (by norm_num) (abs_nonneg y)) hδ.le))⟩

theorem spikeX_eq_zero {δ y : ℝ} (hδ : 0 < δ) (hy : δ ≤ 2 * |y|) :
    spikeX δ y = 0 := by
  have h : 1 ≤ 2 * |y| / δ := (le_div_iff₀ hδ).mpr (by simpa using hy)
  exact max_eq_left (by linarith)

theorem spikePoint_mem_box {δ y : ℝ} (hδ : 0 < δ) (hy : y ∈ Icc (-1 : ℝ) 1) :
    spikePoint δ y ∈ box := by
  have hx := spikeX_mem hδ y
  simpa [spikePoint, box] using
    (show spikeX δ y ∈ Icc (-1) 2 ∧ y ∈ Icc (-1) 1 ∧ (0 : ℝ) ∈ Icc (-1) 1 from
      ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, hy, by norm_num⟩)

theorem map_spikePoint {δ : ℝ} (hδ : 0 < δ) (y : ℝ) :
    map δ (spikePoint δ y) = point 0 y 0 := by
  suffices h : fiber δ y 0 (spikeX δ y) = 0 by simp [map, spikePoint, h]
  rw [fiber, abs_zero, max_eq_left (abs_nonneg y)]
  rcases le_or_gt δ (2 * |y|) with h | h
  · rw [spikeX_eq_zero hδ h, interpolate_zero]
    exact min_eq_left (by linarith)
  · have hdiv : 2 * |y| / δ < 1 := (div_lt_iff₀ hδ).mpr (by simpa using h)
    have hx : spikeX δ y = 1 - 2 * |y| / δ := max_eq_right (by linarith)
    have hm := spikeX_mem hδ y
    rw [interpolate_middle δ hm.1 hm.2]
    have hz : δ * (spikeX δ y - 1) + 2 * |y| = 0 := by
      rw [hx]
      field_simp
      ring
    rw [hz, min_eq_right hm.1]

/-- The inverse homeomorphism sends a point on the transverse segment to the spike. -/
theorem homeomorph_symm_apply_transverse {δ y : ℝ} (hδ : 0 < δ) (hhalf : δ ≤ 1 / 2)
    (hy : y ∈ Icc (-1 : ℝ) 1) :
    (homeomorph hδ hhalf).symm
      ⟨point 0 y 0, by simpa [box, hy]⟩ = ⟨spikePoint δ y, spikePoint_mem_box hδ hy⟩ := by
  apply (homeomorph hδ hhalf).injective
  rw [Homeomorph.apply_symm_apply]
  exact Subtype.ext (map_spikePoint hδ y).symm

/-- The preimage of the transverse segment, restricted to the box, is exactly the spike. -/
theorem preimage_transverseSegment {δ : ℝ} (hδ : 0 < δ) (hhalf : δ ≤ 1 / 2) :
    map δ ⁻¹' transverseSegment ∩ box = spike δ := by
  ext p
  constructor
  · rintro ⟨⟨y, hy, he⟩, _⟩
    exact ⟨y, hy, (injective_map hδ hhalf) ((map_spikePoint hδ y).trans he)⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨⟨y, hy, (map_spikePoint hδ y).symm⟩, spikePoint_mem_box hδ hy⟩

private def transverseAt (δ x : ℝ) : ℝ := (δ / 2) * (1 - x)

private theorem transverseAt_bounds {δ x : ℝ} (hδ : 0 < δ) (hx : x ∈ Icc (0 : ℝ) 1) :
    0 ≤ transverseAt δ x ∧ transverseAt δ x ≤ δ / 2 := by
  unfold transverseAt
  have hd : 0 ≤ δ / 2 := by positivity
  refine ⟨mul_nonneg hd (sub_nonneg.mpr hx.2), ?_⟩
  calc
    δ / 2 * (1 - x) ≤ δ / 2 * 1 :=
      mul_le_mul_of_nonneg_left (by linarith [hx.1]) hd
    _ = δ / 2 := mul_one _

private theorem transverseAt_mem {δ x : ℝ} (hδ : 0 < δ) (hhalf : δ ≤ 1 / 2)
    (hx : x ∈ Icc (0 : ℝ) 1) : transverseAt δ x ∈ Icc (-1 : ℝ) 1 := by
  obtain ⟨hl, hu⟩ := transverseAt_bounds hδ hx
  exact ⟨by linarith, by linarith⟩

private theorem spikeX_transverseAt {δ x : ℝ} (hδ : 0 < δ) (hx : x ∈ Icc (0 : ℝ) 1) :
    spikeX δ (transverseAt δ x) = x := by
  rw [spikeX, abs_of_nonneg (transverseAt_bounds hδ hx).1]
  have he : 1 - 2 * transverseAt δ x / δ = x := by
    unfold transverseAt
    field_simp
    ring
  rw [he, max_eq_right hx.1]

/-- The spike converges to the union of the transverse and detour segments in Euclidean
Hausdorff distance, with an explicit rate. -/
theorem hausdorffDist_spike {δ : ℝ} (hδ : 0 < δ) (hhalf : δ ≤ 1 / 2) :
    Metric.hausdorffDist (spike δ) (transverseSegment ∪ detourSegment) ≤ δ / 2 := by
  apply Metric.hausdorffDist_le_of_mem_dist (by positivity)
  · rintro _ ⟨y, hy, rfl⟩
    rcases le_or_gt δ (2 * |y|) with h | h
    · refine ⟨point 0 y 0, Or.inl ⟨y, hy, rfl⟩, ?_⟩
      simp [spikePoint, spikeX_eq_zero hδ h]
      positivity
    · refine ⟨point (spikeX δ y) 0 0, Or.inr ⟨_, spikeX_mem hδ y, rfl⟩, ?_⟩
      rw [spikePoint, dist_point_y, sub_zero]
      linarith
  · intro p hp
    rcases hp with ⟨y, hy, rfl⟩ | ⟨x, hx, rfl⟩
    · rcases le_or_gt δ (2 * |y|) with h | h
      · refine ⟨spikePoint δ y, ⟨y, hy, rfl⟩, ?_⟩
        simp [spikePoint, spikeX_eq_zero hδ h]
        positivity
      · let y' := if 0 ≤ y then δ / 2 else - (δ / 2)
        have hpos : 0 ≤ δ / 2 := by positivity
        have habs : |y'| = δ / 2 := by
          dsimp [y']
          split <;> simp [abs_of_nonneg hpos]
        have hy' : y' ∈ Icc (-1 : ℝ) 1 := by
          obtain ⟨hl, hu⟩ := abs_le.mp habs.le
          exact ⟨by linarith, by linarith⟩
        refine ⟨spikePoint δ y', ⟨y', hy', rfl⟩, ?_⟩
        rw [spikePoint, spikeX_eq_zero hδ (by rw [habs]; linarith), dist_point_y, abs_le]
        obtain ⟨hl, hu⟩ := abs_lt.mp (show |y| < δ / 2 by linarith)
        dsimp [y']
        split <;> constructor <;> linarith
    · refine ⟨spikePoint δ (transverseAt δ x),
        ⟨_, transverseAt_mem hδ hhalf hx, rfl⟩, ?_⟩
      rw [spikePoint, spikeX_transverseAt hδ hx, dist_point_y, zero_sub, abs_neg,
        abs_of_nonneg (transverseAt_bounds hδ hx).1]
      exact (transverseAt_bounds hδ hx).2

theorem continuous_spikeX (δ : ℝ) : Continuous (spikeX δ) := by
  unfold spikeX
  exact continuous_const.max
    (continuous_const.sub ((continuous_const.mul continuous_id.abs).div_const δ))

/-- The initial transverse segment, parametrized by its unchanged transverse coordinate. -/
def transverseParam : C(Icc (-1 : ℝ) 1, Space) :=
  ⟨fun y => point 0 y.val 0, continuous_point continuous_const continuous_subtype_val continuous_const⟩

def spikeParam (δ : ℝ) : C(Icc (-1 : ℝ) 1, Space) :=
  ⟨fun y => spikePoint δ y.val, continuous_point ((continuous_spikeX δ).comp continuous_subtype_val)
    continuous_subtype_val continuous_const⟩

/-- Scale the spike's first coordinate by time, keeping the transverse parameter fixed. -/
def graphHomotopy (δ : ℝ) : ContinuousMap.Homotopy transverseParam (spikeParam δ) where
  toFun ty := point (ty.1.val * spikeX δ ty.2.val) ty.2.val 0
  continuous_toFun := continuous_point
    ((continuous_subtype_val.comp continuous_fst).mul
      ((continuous_spikeX δ).comp (continuous_subtype_val.comp continuous_snd)))
    (continuous_subtype_val.comp continuous_snd) continuous_const
  map_zero_left y := by
    change point (0 * spikeX δ y.val) y.val 0 = point 0 y.val 0
    rw [zero_mul]
  map_one_left y := by
    change point (1 * spikeX δ y.val) y.val 0 = point (spikeX δ y.val) y.val 0
    rw [one_mul]

theorem graphHomotopy_fixes_endpoints {δ : ℝ} (hδ : 0 < δ) (hhalf : δ ≤ 1 / 2)
    (u : unitInterval) (y : Icc (-1 : ℝ) 1) (hy : y.val = -1 ∨ y.val = 1) :
    graphHomotopy δ (u, y) = transverseParam y := by
  change point (u.val * spikeX δ y.val) y.val 0 = point 0 y.val 0
  have habs : |y.val| = 1 := by rcases hy with hy | hy <;> rw [hy] <;> norm_num
  rw [spikeX_eq_zero hδ (by rw [habs]; linarith), mul_zero]

private theorem homotopy_x_mem {δ : ℝ} (hδ : 0 < δ) (u : unitInterval) (y : ℝ) :
    u.val * spikeX δ y ∈ Icc (0 : ℝ) 1 := by
  have hs := spikeX_mem hδ y
  exact ⟨mul_nonneg u.property.1 hs.1, mul_le_one₀ u.property.2 hs.1 hs.2⟩

theorem graphHomotopy_mem_box {δ : ℝ} (hδ : 0 < δ)
    (u : unitInterval) (y : Icc (-1 : ℝ) 1) : graphHomotopy δ (u, y) ∈ box := by
  change point (u.val * spikeX δ y.val) y.val 0 ∈ box
  have hx := homotopy_x_mem hδ u y.val
  refine ⟨?_, ?_, ?_⟩
  · rw [point_x]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · simp [y.property]
  · simp

/-- Every point of the homotopy trace has a witness on the final spike within distance δ. -/
theorem graphHomotopy_trace {δ : ℝ} (hδ : 0 < δ) (hhalf : δ ≤ 1 / 2)
    (u : unitInterval) (y : Icc (-1 : ℝ) 1) :
    ∃ q ∈ spike δ, dist (graphHomotopy δ (u, y)) q ≤ δ := by
  change ∃ q ∈ spike δ, dist (point (u.val * spikeX δ y.val) y.val 0) q ≤ δ
  rcases le_or_gt δ (2 * |y.val|) with h | h
  · refine ⟨spikePoint δ y.val, ⟨y.val, y.property, rfl⟩, ?_⟩
    simp [spikePoint, spikeX_eq_zero hδ h, hδ.le]
  · let x := u.val * spikeX δ y.val
    have hx : x ∈ Icc (0 : ℝ) 1 := homotopy_x_mem hδ u y.val
    refine ⟨spikePoint δ (transverseAt δ x), ⟨_, transverseAt_mem hδ hhalf hx, rfl⟩, ?_⟩
    change dist (point x y.val 0) (spikePoint δ (transverseAt δ x)) ≤ δ
    rw [spikePoint, spikeX_transverseAt hδ hx, dist_point_y]
    obtain ⟨hl, hu'⟩ := abs_lt.mp (show |y.val| < δ / 2 by linarith)
    obtain ⟨hlo, hhi⟩ := transverseAt_bounds hδ hx
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩

end

end CookBorromean.Detour
