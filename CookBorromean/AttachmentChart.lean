module

public import CookBorromean.DetourPL
public import CookBorromean.Iteration

@[expose] public section

set_option backward.isDefEq.respectTransparency false


open Filter Set
open scoped Topology

namespace CookBorromean

noncomputable section

/-- The chart and supported finite approximants needed for one detour.
The chart is ambient, so both sides of the chart boundary are available. -/
structure AttachmentChart (P : EmbeddedCircle) (Z : Set Space) (r : ℝ) where
  neighborhood : Set Space
  open_neighborhood : IsOpen neighborhood
  avoids : Disjoint neighborhood Z
  diameter : ∀ x ∈ neighborhood, ∀ y ∈ neighborhood, dist x y ≤ r
  near : ∀ x ∈ neighborhood, ∃ y ∈ P.carrier, dist x y ≤ r
  coord : Space ≃ₜ Space
  coordPL : Blocking.AffineCover coord
  coordUC : UniformContinuous coord
  coordSymmUC : UniformContinuous coord.symm
  contains_box : coord '' Detour.box ⊆ neighborhood
  transverse : coord ⁻¹' P.carrier ∩ Detour.box = Detour.transverseSegment
  matching : ℕ → Space ≃ₜ Space
  matchingPL : ∀ m, Blocking.AffineCover (matching m)
  matchingFixesCurve : ∀ m, EqOn (matching m) id P.carrier
  matchingFixesOutside : ∀ m x, x ∉ neighborhood → matching m x = x
  limit : Space ≃ₜ Space
  forward : TendstoUniformly (fun m x => matching m x) limit atTop
  inverse : TendstoUniformly (fun m x => (matching m).symm x) limit.symm atTop

namespace AttachmentChart

open Detour

variable {P : EmbeddedCircle} {Z : Set Space} {r : ℝ} (A : AttachmentChart P Z r)

theorem limitFixesCurve : EqOn A.limit id P.carrier := by
  intro x hx
  exact tendsto_nhds_unique (A.forward.tendsto_at x)
    (by simpa only [A.matchingFixesCurve _ hx] using!
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => x) atTop (𝓝 x)))

theorem limitFixesOutside (x : Space) (hx : x ∉ A.neighborhood) : A.limit x = x :=
  tendsto_nhds_unique (A.forward.tendsto_at x)
    (by simpa only [A.matchingFixesOutside _ x hx] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => x) atTop (𝓝 x)))

private theorem exists_bound : ∃ R : ℝ, A.neighborhood ⊆ Metric.closedBall 0 R := by
  have ho : point 0 0 0 ∈ box := by norm_num [box]
  have hp := A.contains_box (mem_image_of_mem A.coord ho)
  refine ⟨r + ‖A.coord (point 0 0 0)‖, fun x hx => ?_⟩
  rw [Metric.mem_closedBall, ← dist_zero_right (A.coord (point 0 0 0))]
  exact (dist_triangle x (A.coord (point 0 0 0)) 0).trans
    (add_le_add_left (A.diameter x hx _ hp) _)

private theorem limitUC : UniformContinuous A.limit := by
  obtain ⟨R, hR⟩ := A.exists_bound
  refine FixedOutsideBall.uniformContinuous (R := R) (fun x hx => A.limitFixesOutside x ?_)
    A.limit.continuous
  exact fun h => (not_le_of_gt hx) (by simpa using hR h)

def stageChart (m : ℕ) : Space ≃ₜ Space := A.coord.trans (A.matching m)

def limitChart : Space ≃ₜ Space := A.coord.trans A.limit

theorem stageBox (m : ℕ) : A.stageChart m '' box ⊆ A.neighborhood := by
  rintro _ ⟨p, hp, rfl⟩
  exact AmbientPatch.homeomorph_mapsTo (A.matchingFixesOutside m)
    (A.contains_box (mem_image_of_mem A.coord hp))

theorem limitBox : A.limitChart '' box ⊆ A.neighborhood := by
  rintro _ ⟨p, hp, rfl⟩
  exact AmbientPatch.homeomorph_mapsTo A.limitFixesOutside
    (A.contains_box (mem_image_of_mem A.coord hp))

theorem stageTransverse (m : ℕ) :
    A.stageChart m ⁻¹' P.carrier ∩ box = transverseSegment := by
  rw [← A.transverse]
  ext x
  refine and_congr_left fun _ => ?_
  change A.matching m (A.coord x) ∈ P.carrier ↔ A.coord x ∈ P.carrier
  constructor
  · intro h
    have he := A.matchingFixesCurve m h
    exact (show A.coord x = A.matching m (A.coord x) from (A.matching m).injective he.symm) ▸ h
  · intro h
    rwa [A.matchingFixesCurve m h]

theorem limitTransverse :
    A.limitChart ⁻¹' P.carrier ∩ box = transverseSegment := by
  rw [← A.transverse]
  ext x
  refine and_congr_left fun _ => ?_
  change A.limit (A.coord x) ∈ P.carrier ↔ A.coord x ∈ P.carrier
  constructor
  · intro h
    have he := A.limitFixesCurve h
    exact (show A.coord x = A.limit (A.coord x) from A.limit.injective he.symm) ▸ h
  · intro h
    rwa [A.limitFixesCurve h]

private theorem uniform_constant (f : Space → Space) :
    TendstoUniformly (fun _ : ℕ => f) f atTop :=
  Metric.tendstoUniformly_iff.mpr fun ε hε => Eventually.of_forall fun _ x => by simpa using hε

theorem stage_tendsto : TendstoUniformly (fun m x => A.stageChart m x) A.limitChart atTop := by
  change TendstoUniformly (fun m x => A.matching m (A.coord x)) (fun x => A.limit (A.coord x)) atTop
  exact tendstoUniformly_comp_maps A.forward (uniform_constant A.coord) A.limitUC

theorem stage_symm_tendsto :
    TendstoUniformly (fun m x => (A.stageChart m).symm x) A.limitChart.symm atTop := by
  change TendstoUniformly (fun m x => A.coord.symm ((A.matching m).symm x))
    (fun x => A.coord.symm (A.limit.symm x)) atTop
  exact tendstoUniformly_comp_maps (uniform_constant A.coord.symm) A.inverse A.coordSymmUC

theorem limitChartUC : UniformContinuous A.limitChart := A.limitUC.comp A.coordUC

def move (m : ℕ) {δ : ℝ} (hδ : 0 < δ) (hhalf : δ ≤ 1 / 2) : Space ≃ₜ Space :=
  ((A.stageChart m).symm.trans (ambient hδ hhalf).symm).trans (A.stageChart m)

def movePL (m : ℕ) {δ : ℝ} (hδ : 0 < δ) (hhalf : δ ≤ 1 / 2) :
    Blocking.AffineCover (A.move m hδ hhalf) :=
  let C := A.coordPL.comp (A.matchingPL m)
  (C.symm.comp (ambientAffineCover hδ hhalf).symm).comp C

theorem move_apply (m : ℕ) {δ : ℝ} (hδ : 0 < δ) (hhalf : δ ≤ 1 / 2) (x : Space) :
    A.move m hδ hhalf x = A.stageChart m ((ambient hδ hhalf).symm ((A.stageChart m).symm x)) := rfl

theorem move_fixes (m : ℕ) {δ : ℝ} (hδ : 0 < δ) (hhalf : δ ≤ 1 / 2) {x : Space}
    (hx : (A.stageChart m).symm x ∉ box) : A.move m hδ hhalf x = x := by
  rw [A.move_apply, ambient_symm_of_not_mem hδ hhalf hx, Homeomorph.apply_symm_apply]

theorem move_fixes_outside (m : ℕ) {δ : ℝ} (hδ : 0 < δ) (hhalf : δ ≤ 1 / 2) (x : Space)
    (hx : x ∉ A.neighborhood) : A.move m hδ hhalf x = x :=
  A.move_fixes m hδ hhalf (fun hp => hx (A.stageBox m ⟨_, hp, Homeomorph.apply_symm_apply _ _⟩))

def inverseLimit (x : Space) : Space :=
  A.limitChart (ambientMap 0 (A.limitChart.symm x))

theorem inverseLimit_fixes (x : Space) (hx : x ∉ A.neighborhood) : A.inverseLimit x = x := by
  have hp : A.limitChart.symm x ∉ box :=
    fun h => hx (A.limitBox ⟨_, h, Homeomorph.apply_symm_apply _ _⟩)
  rw [inverseLimit, ambientMap_of_not_mem 0 hp, Homeomorph.apply_symm_apply]

theorem inverseLimit_mapsTo : MapsTo A.inverseLimit A.neighborhood A.neighborhood := by
  intro x hx
  by_cases hp : A.limitChart.symm x ∈ box
  · have hmap : ambientMap 0 (A.limitChart.symm x) ∈ box := by
      rw [ambientMap_of_mem 0 hp]
      have hδ : ∀ m, 0 < Iteration.budget m / 2 := fun m =>
        div_pos (Iteration.budget_pos m) (by norm_num)
      have hh : ∀ m, Iteration.budget m / 2 ≤ 1 / 2 := fun m =>
        div_le_div_of_nonneg_right (pow_le_one₀ (by norm_num) (by norm_num)) (by norm_num)
      have ht : Tendsto (fun m => Iteration.budget m / 2) atTop (𝓝 0) := by
        simpa using Iteration.budget_tendsto.div_const 2
      have he := (tendstoUniformly_ambient hδ hh ht).tendsto_at (A.limitChart.symm x)
      rw [← ambientMap_of_mem 0 hp]
      exact isCompact_box.isClosed.mem_of_tendsto he (Eventually.of_forall fun m => by
        rw [ambient_apply, ambientMap_of_mem _ hp]
        exact mapsTo_box (hδ m) (hh m) hp)
    exact A.limitBox (mem_image_of_mem A.limitChart hmap)
  · simpa only [inverseLimit, ambientMap_of_not_mem 0 hp, Homeomorph.apply_symm_apply] using hx

theorem inverse_tendsto {δ : ℕ → ℝ} (hδ : ∀ m, 0 < δ m) (hh : ∀ m, δ m ≤ 1 / 2)
    (ht : Tendsto δ atTop (𝓝 0)) :
    TendstoUniformly (fun m x => (A.move m (hδ m) (hh m)).symm x) A.inverseLimit atTop := by
  change TendstoUniformly
    (fun m x => A.stageChart m (ambient (hδ m) (hh m) ((A.stageChart m).symm x)))
    (fun x => A.limitChart (ambientMap 0 (A.limitChart.symm x))) atTop
  exact tendstoUniformly_comp_maps A.stage_tendsto
    (tendstoUniformly_comp_maps (tendstoUniformly_ambient hδ hh ht) A.stage_symm_tendsto
      uniformContinuous_ambientMap_zero) A.limitChartUC

private theorem lineMap_mem_box {x y : Space} (hx : x ∈ box) (hy : y ∈ box) (t : unitInterval) :
    AffineMap.lineMap x y t.val ∈ box := by
  have hc (i : Fin 3) (a b : ℝ) (hxi : x i ∈ Icc a b) (hyi : y i ∈ Icc a b) :
      AffineMap.lineMap x y t.val i ∈ Icc a b := by
    rw [AffineMap.lineMap_apply_module]
    change (1 - t.val) * x i + t.val * y i ∈ Icc a b
    obtain ⟨h0, h1⟩ := t.property
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hxi.1),
        mul_nonneg h0 (sub_nonneg.mpr hyi.1)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hxi.2),
        mul_nonneg h0 (sub_nonneg.mpr hyi.2)]
  exact ⟨hc 0 _ _ hx.1 hy.1, hc 1 _ _ hx.2.1 hy.2.1, hc 2 _ _ hx.2.2 hy.2.2⟩

def path (m : ℕ) {δ : ℝ} (hδ : 0 < δ) (hh : δ ≤ 1 / 2)
    (tx : unitInterval × Space) : Space :=
  let q := (A.stageChart m).symm tx.2
  A.stageChart m (AffineMap.lineMap q ((ambient hδ hh).symm q) tx.1.val)

theorem path_continuous (m : ℕ) {δ : ℝ} (hδ : 0 < δ) (hh : δ ≤ 1 / 2) :
    Continuous (A.path m hδ hh) := by
  have hq := (A.stageChart m).symm.continuous.comp
    (continuous_snd : Continuous (Prod.snd : unitInterval × Space → Space))
  unfold path
  simp_rw [AffineMap.lineMap_apply_module]
  exact (A.stageChart m).continuous.comp
    (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul hq).add
      ((continuous_subtype_val.comp continuous_fst).smul ((ambient hδ hh).symm.continuous.comp hq)))

@[simp] theorem path_zero (m : ℕ) {δ : ℝ} (hδ : 0 < δ) (hh : δ ≤ 1 / 2) (x : Space) :
    A.path m hδ hh (0, x) = x := by simp [path]

@[simp] theorem path_one (m : ℕ) {δ : ℝ} (hδ : 0 < δ) (hh : δ ≤ 1 / 2) (x : Space) :
    A.path m hδ hh (1, x) = A.move m hδ hh x := by simp [path, move_apply]

theorem path_fixes (m : ℕ) {δ : ℝ} (hδ : 0 < δ) (hh : δ ≤ 1 / 2)
    (t : unitInterval) {x : Space} (hx : (A.stageChart m).symm x ∉ box) :
    A.path m hδ hh (t, x) = x := by
  simp [path, ambient_symm_of_not_mem hδ hh hx]

theorem path_fixes_outside (m : ℕ) {δ : ℝ} (hδ : 0 < δ) (hh : δ ≤ 1 / 2)
    (t : unitInterval) (x : Space) (hx : x ∉ A.neighborhood) :
    A.path m hδ hh (t, x) = x :=
  A.path_fixes m hδ hh t (fun hp => hx (A.stageBox m ⟨_, hp, Homeomorph.apply_symm_apply _ _⟩))

theorem path_mapsTo (m : ℕ) {δ : ℝ} (hδ : 0 < δ) (hh : δ ≤ 1 / 2) (t : unitInterval) :
    MapsTo (fun x => A.path m hδ hh (t, x)) A.neighborhood A.neighborhood := by
  intro x hx
  by_cases hp : (A.stageChart m).symm x ∈ box
  · exact A.stageBox m (mem_image_of_mem _ (lineMap_mem_box hp
      (ambient_symm_mapsTo_box hδ hh hp) t))
  · change A.path m hδ hh (t, x) ∈ A.neighborhood
    rwa [A.path_fixes m hδ hh t hp]

theorem path_transverse (m : ℕ) {δ : ℝ} (hδ : 0 < δ) (hh : δ ≤ 1 / 2)
    (t : unitInterval) (y : Icc (-1 : ℝ) 1) :
    A.path m hδ hh (t, A.stageChart m (point 0 y.val 0)) =
      A.stageChart m (graphHomotopy δ (t, y)) := by
  dsimp [path]
  rw [Homeomorph.symm_apply_apply, ambient_symm_apply_transverse hδ hh y.property]
  apply congrArg (A.stageChart m)
  change AffineMap.lineMap (point 0 y.val 0) (spikePoint δ y.val) t.val =
    point (t.val * spikeX δ y.val) y.val 0
  apply point_ext <;> simp [AffineMap.lineMap_apply_module, spikePoint]
  ring

theorem transverse_subset_box : transverseSegment ⊆ box := by
  rintro _ ⟨y, hy, rfl⟩
  simpa [box, hy]

theorem detour_subset_box : detourSegment ⊆ box := by
  rintro _ ⟨x, hx, rfl⟩
  have hx' : x ∈ Icc (-1 : ℝ) 2 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  simpa [box, hx']

theorem spike_subset_box {δ : ℝ} (hδ : 0 < δ) : spike δ ⊆ box := by
  rintro _ ⟨y, hy, rfl⟩
  exact spikePoint_mem_box hδ hy

theorem spike_mem_image_move (m : ℕ) {δ : ℝ} (hδ : 0 < δ) (hh : δ ≤ 1 / 2)
    {q : Space} (hq : q ∈ spike δ) :
    ∃ x ∈ P.carrier ∩ A.neighborhood, A.move m hδ hh x = A.stageChart m q := by
  obtain ⟨y, hy, rfl⟩ := hq
  have hj : point 0 y 0 ∈ transverseSegment := ⟨y, hy, rfl⟩
  have h := hj
  rw [← A.stageTransverse m] at h
  refine ⟨A.stageChart m (point 0 y 0), ⟨h.1, A.stageBox m (mem_image_of_mem _ h.2)⟩, ?_⟩
  rw [A.move_apply, Homeomorph.symm_apply_apply, ambient_symm_apply_transverse hδ hh hy]

end AttachmentChart
end
end CookBorromean
