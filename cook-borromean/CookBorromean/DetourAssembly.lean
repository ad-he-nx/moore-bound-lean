module

public import CookBorromean.AttachmentChart
public import CookBorromean.PlacementBasics

@[expose] public section

set_option maxHeartbeats 2400000
set_option backward.privateInPublic true
set_option backward.isDefEq.respectTransparency false


open Filter Set
open scoped Topology

namespace CookBorromean.DetourAssembly

noncomputable section

open Detour

/-- The disjoint attachment data for a single step of the iteration. -/
structure Family (P : EmbeddedCircle) (Z : Set Space) (r : ℝ) where
  Index : Type
  finite : Fintype Index
  chart : Index → AttachmentChart P Z r
  disjoint : Pairwise (fun i j => Disjoint (chart i).neighborhood (chart j).neighborhood)
  radius_nonneg : 0 ≤ r

namespace Family

variable {P : EmbeddedCircle} {Z : Set Space} {r : ℝ} (A : Family P Z r)

private local instance : Fintype A.Index := A.finite

private def indices : List A.Index := Finset.univ.toList

private theorem nodup_indices : A.indices.Nodup := Finset.nodup_toList _

private theorem mem_indices (i : A.Index) : i ∈ A.indices := by simp [indices]

private def thickness (m : ℕ) : ℝ := Iteration.budget m / 2

theorem thickness_pos (m : ℕ) : 0 < thickness m :=
  div_pos (Iteration.budget_pos m) (by norm_num)

theorem thickness_le (m : ℕ) : thickness m ≤ 1 / 2 :=
  div_le_div_of_nonneg_right (pow_le_one₀ (by norm_num) (by norm_num)) (by norm_num)

private theorem thickness_tendsto : Tendsto thickness atTop (𝓝 0) := by
  simpa only [zero_div] using! Iteration.budget_tendsto.div_const 2

private def localMove (m : ℕ) (i : A.Index) : Space ≃ₜ Space :=
  (A.chart i).move m (thickness_pos m) (thickness_le m)

private theorem localMove_fixes (m : ℕ) (i : A.Index) (x : Space)
    (hx : x ∉ (A.chart i).neighborhood) : A.localMove m i x = x :=
  (A.chart i).move_fixes_outside m _ _ x hx

/-- The finite ambient composition of the local inverse detours. -/
def move (m : ℕ) : Space ≃ₜ Space := AmbientPatch.homeomorphs (A.localMove m) A.indices

def movePL (m : ℕ) : Blocking.AffineCover (A.move m) :=
  AmbientPatch.affineCover_homeomorphs _ (fun i => (A.chart i).movePL m _ _) _

private theorem move_eq_local (m : ℕ) (i : A.Index) {x : Space}
    (hx : x ∈ (A.chart i).neighborhood) : A.move m x = A.localMove m i x := by
  rw [move, AmbientPatch.homeomorphs_apply]
  exact AmbientPatch.maps_eq_local A.disjoint (A.localMove_fixes m)
    (fun j => AmbientPatch.homeomorph_mapsTo (A.localMove_fixes m j))
    A.nodup_indices (A.mem_indices i) hx

theorem move_fixes (m : ℕ) (x : Space) (hx : ∀ i, x ∉ (A.chart i).neighborhood) :
    A.move m x = x := by
  rw [move, AmbientPatch.homeomorphs_apply]
  exact AmbientPatch.maps_eq_self (A.localMove_fixes m) _ fun i _ => hx i

theorem displacement (m : ℕ) (x : Space) : dist (A.move m x) x ≤ r := by
  by_cases hx : ∃ i, x ∈ (A.chart i).neighborhood
  · obtain ⟨i, hi⟩ := hx
    rw [A.move_eq_local m i hi]
    exact (A.chart i).diameter _ (AmbientPatch.homeomorph_mapsTo (A.localMove_fixes m i) hi) _ hi
  · rw [A.move_fixes m x fun i hi => hx ⟨i, hi⟩, dist_self]
    exact A.radius_nonneg

theorem fixesFar (m : ℕ) (x : Space) (hx : ∀ y ∈ P.carrier, r < dist x y) :
    A.move m x = x := by
  apply A.move_fixes m x
  intro i hi
  obtain ⟨y, hy, hxy⟩ := (A.chart i).near x hi
  exact (not_lt_of_ge hxy) (hx y hy)

theorem fixesProtected (m : ℕ) : EqOn (A.move m) id Z := fun x hx =>
  A.move_fixes m x fun i hi => disjoint_left.mp (A.chart i).avoids hi hx

theorem inverse_displacement (m : ℕ) (x : Space) : dist ((A.move m).symm x) x ≤ r := by
  rw [dist_comm, ← (A.move m).apply_symm_apply x]
  simpa only [Homeomorph.symm_apply_apply] using A.displacement m ((A.move m).symm x)

theorem inverse_fixesFar (m : ℕ) (x : Space) (hx : ∀ y ∈ P.carrier, r < dist x y) :
    (A.move m).symm x = x :=
  (A.move m).symm_apply_eq.mpr (A.fixesFar m x hx).symm

def inverseLimit : Space → Space :=
  AmbientPatch.maps (fun i => (A.chart i).inverseLimit) A.indices

theorem inverse_tendsto :
    TendstoUniformly (fun m x => (A.move m).symm x) A.inverseLimit atTop := by
  have he (m : ℕ) (x : Space) : (A.move m).symm x =
      AmbientPatch.maps (fun i => (A.localMove m i).symm) A.indices x :=
    AmbientPatch.homeomorphs_symm_apply _ A.disjoint (A.localMove_fixes m) A.nodup_indices x
  simp_rw [he]
  exact AmbientPatch.tendstoUniformly_maps A.disjoint
    (fun m i => AmbientPatch.symm_fixes (A.localMove_fixes m i))
    (fun i => (A.chart i).inverseLimit_fixes)
    (fun m i => AmbientPatch.homeomorph_mapsTo (AmbientPatch.symm_fixes (A.localMove_fixes m i)))
    (fun i => (A.chart i).inverseLimit_mapsTo)
    (fun i => (A.chart i).inverse_tendsto thickness_pos thickness_le thickness_tendsto) A.nodup_indices

private def localPath (m : ℕ) (i : A.Index) :=
  (A.chart i).path m (thickness_pos m) (thickness_le m)

private def path (m : ℕ) (t : unitInterval) (x : Space) : Space :=
  AmbientPatch.maps (fun i y => A.localPath m i (t, y)) A.indices x

private theorem path_eq_local (m : ℕ) (t : unitInterval) (i : A.Index)
    {x : Space} (hx : x ∈ (A.chart i).neighborhood) : A.path m t x = A.localPath m i (t, x) :=
  AmbientPatch.maps_eq_local A.disjoint
    (fun j => (A.chart j).path_fixes_outside m _ _ t)
    (fun j => (A.chart j).path_mapsTo m _ _ t) A.nodup_indices (A.mem_indices i) hx

private theorem path_fixes (m : ℕ) (t : unitInterval) {x : Space}
    (hx : ∀ i, x ∉ (A.chart i).neighborhood) : A.path m t x = x :=
  AmbientPatch.maps_eq_self (fun j => (A.chart j).path_fixes_outside m _ _ t) _ fun j _ => hx j

def homotopy (m : ℕ) : ContinuousMap.Homotopy P.toLoop (P.move (A.move m)).toLoop where
  toFun ts := A.path m ts.1 (P.toLoop ts.2)
  continuous_toFun := (AmbientPatch.continuous_maps
    (fun i => (A.chart i).path_continuous m _ _) A.indices).comp
      (continuous_fst.prodMk (P.toLoop.continuous.comp continuous_snd))
  map_zero_left s := by
    by_cases h : ∃ i, P.toLoop s ∈ (A.chart i).neighborhood
    · obtain ⟨i, hi⟩ := h
      rw [A.path_eq_local m 0 i hi]
      exact (A.chart i).path_zero m _ _ _
    · exact A.path_fixes m 0 (fun i hi => h ⟨i, hi⟩)
  map_one_left s := by
    change A.path m 1 (P.toLoop s) = A.move m (P.toLoop s)
    by_cases h : ∃ i, P.toLoop s ∈ (A.chart i).neighborhood
    · obtain ⟨i, hi⟩ := h
      rw [A.path_eq_local m 1 i hi, A.move_eq_local m i hi]
      exact (A.chart i).path_one m _ _ _
    · have hh : ∀ i, P.toLoop s ∉ (A.chart i).neighborhood := fun i hi => h ⟨i, hi⟩
      rw [A.path_fixes m 1 hh, A.move_fixes m _ hh]

/-- The compact set approached by the perturbed carriers. -/
def limitSet : Set Space :=
  P.carrier ∪ ⋃ i, (A.chart i).limitChart '' detourSegment

theorem compact_limitSet : IsCompact A.limitSet := by
  apply P.compact_carrier.union
  apply isCompact_iUnion
  intro i
  exact (isCompact_Icc.image
    (continuous_point continuous_id continuous_const continuous_const)).image
      (A.chart i).limitChart.continuous

private theorem limitSet_of_point {i : A.Index} {q : Space}
    (hq : q ∈ transverseSegment ∪ detourSegment) :
    (A.chart i).limitChart q ∈ A.limitSet := by
  rcases hq with hj | hi
  · have hj' := hj
    rw [← (A.chart i).limitTransverse] at hj'
    exact Or.inl hj'.1
  · exact Or.inr (mem_iUnion.mpr ⟨i, mem_image_of_mem _ hi⟩)

private theorem hausdorff_finite (m : ℕ) :
    Metric.hausdorffEDist (spike (thickness m)) (transverseSegment ∪ detourSegment) ≠ ⊤ := by
  apply Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
  · exact ⟨spikePoint (thickness m) 0, 0, by norm_num, rfl⟩
  · exact ⟨point 0 0 0, Or.inl ⟨0, by norm_num, rfl⟩⟩
  · exact isCompact_box.isBounded.subset (AttachmentChart.spike_subset_box (thickness_pos m))
  · exact isCompact_box.isBounded.subset
      (union_subset AttachmentChart.transverse_subset_box AttachmentChart.detour_subset_box)

private theorem spike_near (m : ℕ) {q : Space} (hq : q ∈ spike (thickness m)) :
    ∃ p ∈ transverseSegment ∪ detourSegment, dist q p < thickness m :=
  Metric.exists_dist_lt_of_hausdorffDist_lt hq
    ((hausdorffDist_spike (thickness_pos m) (thickness_le m)).trans_lt
      (by linarith [thickness_pos m])) (hausdorff_finite m)

private theorem near_spike (m : ℕ) {q : Space} (hq : q ∈ transverseSegment ∪ detourSegment) :
    ∃ p ∈ spike (thickness m), dist p q < thickness m :=
  Metric.exists_dist_lt_of_hausdorffDist_lt' hq
    ((hausdorffDist_spike (thickness_pos m) (thickness_le m)).trans_lt
      (by linarith [thickness_pos m])) (hausdorff_finite m)

private theorem eventually_chart_control (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m in atTop, ∀ i : A.Index, ∀ q p : Space, dist q p ≤ thickness m →
      dist ((A.chart i).stageChart m q) ((A.chart i).stageChart m p) ≤ ε ∧
      dist ((A.chart i).stageChart m q) ((A.chart i).limitChart p) ≤ ε := by
  refine eventually_all.mpr fun i => ?_
  let C := A.chart i
  obtain ⟨d, hd, hmod⟩ := Metric.uniformContinuous_iff.mp C.limitChartUC (ε / 3) (by positivity)
  filter_upwards [thickness_tendsto.eventually (gt_mem_nhds hd),
    Metric.tendstoUniformly_iff.mp C.stage_tendsto (ε / 3) (by positivity)] with m hm hc q p hqp
  have hh := hmod (hqp.trans_lt hm)
  have hcross := dist_triangle (C.stageChart m q) (C.limitChart q) (C.limitChart p)
  change dist (C.stageChart m q) (C.stageChart m p) ≤ ε ∧
    dist (C.stageChart m q) (C.limitChart p) ≤ ε
  constructor
  · have he := dist_triangle (C.stageChart m q) (C.limitChart p) (C.stageChart m p)
    linarith only [hcross, he, hh, hc q, hc p, dist_comm (C.stageChart m q) (C.limitChart q)]
  · linarith only [hcross, hh, hc q, hε, dist_comm (C.stageChart m q) (C.limitChart q)]

private theorem spike_in_moved_curve (m : ℕ) (i : A.Index) {q : Space}
    (hq : q ∈ spike (thickness m)) : (A.chart i).stageChart m q ∈ (P.move (A.move m)).carrier := by
  obtain ⟨x, hx, he⟩ := (A.chart i).spike_mem_image_move m _ _ hq
  rw [EmbeddedCircle.carrier_move]
  exact ⟨x, hx.1, (A.move_eq_local m i hx.2).trans he⟩

/-- Both Hausdorff witnesses and the trace witnesses are eventually uniformly small. -/
theorem eventually_estimates (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m in atTop,
      (∀ t s, ∃ y ∈ (P.move (A.move m)).carrier, dist (A.homotopy m (t, s)) y ≤ ε) ∧
      (∀ x ∈ A.limitSet, ∃ y ∈ (P.move (A.move m)).carrier, dist x y ≤ ε) ∧
      (∀ y ∈ (P.move (A.move m)).carrier, ∃ x ∈ A.limitSet, dist y x ≤ ε) := by
  filter_upwards [A.eventually_chart_control ε hε] with m hm
  have hopen (x : Space) (hx : x ∈ P.carrier) (i : A.Index)
      (hb : ((A.chart i).stageChart m).symm x ∈ box) :
      ((A.chart i).stageChart m).symm x ∈ transverseSegment := by
    rw [← (A.chart i).stageTransverse m]
    exact ⟨by simpa only [mem_preimage, Homeomorph.apply_symm_apply], hb⟩
  refine ⟨?_, ?_, ?_⟩
  · intro t s
    let x := P.toLoop s
    have hx : x ∈ P.carrier := mem_range_self s
    change ∃ y ∈ (P.move (A.move m)).carrier, dist (A.path m t x) y ≤ ε
    have hfix (h : A.path m t x = x) (h' : A.move m x = x) :
        ∃ y ∈ (P.move (A.move m)).carrier, dist (A.path m t x) y ≤ ε :=
      ⟨x, by rw [EmbeddedCircle.carrier_move, ← h']; exact mem_image_of_mem _ hx,
        by simpa only [h, dist_self] using hε.le⟩
    by_cases hv : ∃ i, x ∈ (A.chart i).neighborhood
    · obtain ⟨i, hi⟩ := hv
      let C := A.chart i
      by_cases hb : (C.stageChart m).symm x ∈ box
      · obtain ⟨y, hy, he⟩ := hopen x hx i hb
        have hxe : C.stageChart m (point 0 y 0) = x :=
          ((C.stageChart m).apply_symm_apply x).symm ▸ congrArg (C.stageChart m) he
        obtain ⟨q, hq, hdist⟩ := graphHomotopy_trace (thickness_pos m) (thickness_le m) t ⟨y, hy⟩
        refine ⟨C.stageChart m q, A.spike_in_moved_curve m i hq, ?_⟩
        rw [A.path_eq_local m t i hi]
        change dist (C.path m _ _ (t, x)) _ ≤ ε
        rw [← hxe, C.path_transverse m _ _ t ⟨y, hy⟩]
        exact (hm i _ _ hdist).1
      · apply hfix
        · exact (A.path_eq_local m t i hi).trans (C.path_fixes m _ _ t hb)
        · exact (A.move_eq_local m i hi).trans (C.move_fixes m _ _ hb)
    · exact hfix (A.path_fixes m t fun i hi => hv ⟨i, hi⟩)
        (A.move_fixes m x fun i hi => hv ⟨i, hi⟩)
  · intro x hx
    rcases hx with hp | he
    · have hfix (h : A.move m x = x) :
          ∃ y ∈ (P.move (A.move m)).carrier, dist x y ≤ ε :=
        ⟨x, by rw [EmbeddedCircle.carrier_move, ← h]; exact mem_image_of_mem _ hp,
          by simpa only [dist_self] using hε.le⟩
      by_cases hv : ∃ i, x ∈ (A.chart i).neighborhood
      · obtain ⟨i, hi⟩ := hv
        let C := A.chart i
        by_cases hb : (C.stageChart m).symm x ∈ box
        · obtain ⟨q, hq, hdist⟩ := near_spike m (Or.inl (hopen x hp i hb))
          refine ⟨C.stageChart m q, A.spike_in_moved_curve m i hq, ?_⟩
          have hh : dist (C.stageChart m q) (C.stageChart m ((C.stageChart m).symm x)) ≤ ε :=
            (hm i q ((C.stageChart m).symm x) hdist.le).1
          rwa [Homeomorph.apply_symm_apply, dist_comm] at hh
        · exact hfix ((A.move_eq_local m i hi).trans (C.move_fixes m _ _ hb))
      · exact hfix (A.move_fixes m x fun i hi => hv ⟨i, hi⟩)
    · obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.mp he
      obtain ⟨p, hp, hdist⟩ := near_spike m (Or.inr hq)
      exact ⟨(A.chart i).stageChart m p, A.spike_in_moved_curve m i hp,
        by rw [dist_comm]; exact (hm i p q hdist.le).2⟩
  · rw [EmbeddedCircle.carrier_move]
    rintro _ ⟨x, hx, rfl⟩
    have hfix (h : A.move m x = x) : ∃ y ∈ A.limitSet, dist (A.move m x) y ≤ ε :=
      ⟨x, Or.inl hx, by simpa only [h, dist_self] using hε.le⟩
    by_cases hv : ∃ i, x ∈ (A.chart i).neighborhood
    · obtain ⟨i, hi⟩ := hv
      let C := A.chart i
      by_cases hb : (C.stageChart m).symm x ∈ box
      · obtain ⟨y, hy, he⟩ := hopen x hx i hb
        let q := spikePoint (thickness m) y
        have hq : q ∈ spike (thickness m) := ⟨y, hy, rfl⟩
        have hf : A.move m x = C.stageChart m q := by
          rw [A.move_eq_local m i hi]
          change C.move m _ _ x = _
          rw [C.move_apply, ← he, ambient_symm_apply_transverse _ _ hy]
        obtain ⟨p, hp, hdist⟩ := spike_near m hq
        exact ⟨C.limitChart p, A.limitSet_of_point hp, hf ▸ (hm i q p hdist.le).2⟩
      · exact hfix ((A.move_eq_local m i hi).trans (C.move_fixes m _ _ hb))
    · exact hfix (A.move_fixes m x fun i hi => hv ⟨i, hi⟩)

theorem hausdorff_tendsto :
    Tendsto (fun m => Metric.hausdorffDist (P.move (A.move m)).carrier A.limitSet) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [A.eventually_estimates (ε / 2) (by positivity)] with m hm
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.hausdorffDist_nonneg]
  exact (Metric.hausdorffDist_le_of_mem_dist (by positivity) hm.2.2 hm.2.1).trans_lt (by linarith)

theorem placement_bound {m : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (hZ : Z ⊆ P.carrier)
    (hnear : ∀ x ∈ A.limitSet, ∃ y ∈ (P.move (A.move m)).carrier, dist x y ≤ ε)
    (g : RigidMotion) (h : (Z ∩ g '' Z).Nonempty ∨ (A.limitSet ∩ g '' A.limitSet).Nonempty) :
    minSeparation (P.move (A.move m)).carrier (g '' (P.move (A.move m)).carrier) ≤ 2 * ε := by
  rcases h with ⟨x, hx, z, hz, he⟩ | ⟨x, hx, z, hz, he⟩
  · have hmem : Z ⊆ (P.move (A.move m)).carrier := fun p hp => by
      rw [EmbeddedCircle.carrier_move]
      exact ⟨p, hZ hp, A.fixesProtected m hp⟩
    have hxg : x ∈ g '' (P.move (A.move m)).carrier := ⟨z, hmem hz, he⟩
    exact (minSeparation_le_dist (hmem hx) hxg).trans (by rw [dist_self]; positivity)
  · obtain ⟨x', hx', hxx'⟩ := hnear x hx
    obtain ⟨z', hz', hzz'⟩ := hnear z hz
    apply (minSeparation_le_dist hx' (mem_image_of_mem g hz')).trans
    have hg : dist x (g z') ≤ ε := by rw [← he, g.dist_eq]; exact hzz'
    linarith only [dist_triangle x' x (g z'), hg, hxx', dist_comm x' x]

/-- The iteration interface, conditional on disjoint chart construction, admissibility
under protected PL moves, and coverage of the close relative placements. -/
def stepCandidatesOfBounds {L b : ℝ} (A : Family P Z (L * b))
    (mode : Iteration.TargetMode)
    {admissible : EmbeddedCircle → Prop}
    (preserve : ∀ h : Space ≃ₜ Space, Blocking.AffineCover h → EqOn h id Z →
      admissible (P.move h))
    (bound : ∀ m ε, 0 ≤ ε →
      (∀ x ∈ A.limitSet, ∃ y ∈ (P.move (A.move m)).carrier, dist x y ≤ ε) →
      ∀ g : mode.Index, minSeparation P.carrier (mode.target P g) ≤ b →
        minSeparation (P.move (A.move m)).carrier
          (mode.target (P.move (A.move m)) g) ≤ 2 * ε) :
    Iteration.StepCandidates P Z admissible L b mode := by
  have hsel (n : ℕ) : ∃ m, n ≤ m ∧
      (∀ t s, ∃ y ∈ (P.move (A.move m)).carrier,
        dist (A.homotopy m (t, s)) y ≤ Iteration.budget n) ∧
      (∀ x ∈ A.limitSet, ∃ y ∈ (P.move (A.move m)).carrier,
        dist x y ≤ Iteration.budget n) := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp (A.eventually_estimates _ (Iteration.budget_pos n))
    have h := hN (max n N) (le_max_right _ _)
    exact ⟨max n N, le_max_left _ _, h.1, h.2.1⟩
  choose k hk htrace hnear using hsel
  exact {
    move := fun n => A.move (k n)
    error := Iteration.budget
    error_tendsto := Iteration.budget_tendsto
    inverseLimit := A.inverseLimit
    inverse_tendsto := Metric.tendstoUniformly_iff.mpr fun ε hε =>
      (tendsto_atTop_mono hk tendsto_id).eventually
        (Metric.tendstoUniformly_iff.mp A.inverse_tendsto ε hε)
    displacement := fun n => A.displacement (k n)
    fixesFar := fun n => A.fixesFar (k n)
    fixesProtected := fun n => A.fixesProtected (k n)
    preserves := fun n => preserve _ (A.movePL (k n)) (A.fixesProtected (k n))
    homotopy := fun n => A.homotopy (k n)
    trace := htrace
    placement := fun n g hg => bound (k n) _ (Iteration.budget_pos n).le (hnear n) g hg
  }

def stepCandidates {L b : ℝ} (A : Family P Z (L * b)) (hZ : Z ⊆ P.carrier)
    {admissible : EmbeddedCircle → Prop}
    (preserve : ∀ h : Space ≃ₜ Space, Blocking.AffineCover h → EqOn h id Z →
      admissible (P.move h))
    (cover : ∀ g : RigidMotion, minSeparation P.carrier (g '' P.carrier) ≤ b →
      (Z ∩ g '' Z).Nonempty ∨ (A.limitSet ∩ g '' A.limitSet).Nonempty) :
    Iteration.StepCandidates P Z admissible L b :=
  A.stepCandidatesOfBounds .moving preserve fun _ _ hε hnear g hg =>
    A.placement_bound hε hZ hnear g (cover g hg)

def stationaryStepCandidates {L b : ℝ} (A : Family P Z (L * b))
    {tests : Set (Set Space)} {admissible : EmbeddedCircle → Prop}
    (preserve : ∀ h : Space ≃ₜ Space, Blocking.AffineCover h → EqOn h id Z →
      admissible (P.move h))
    (cover : ∀ C ∈ tests, minSeparation P.carrier C ≤ b → (A.limitSet ∩ C).Nonempty) :
    Iteration.StepCandidates P Z admissible L b (.stationary tests) :=
  A.stepCandidatesOfBounds (.stationary tests) preserve fun _ _ hε hnear C hC => by
    obtain ⟨x, hx, hxC⟩ := cover C.val C.property hC
    obtain ⟨y, hy, hdist⟩ := hnear x hx
    exact (minSeparation_le_dist hy hxC).trans (by linarith [dist_comm x y])

end Family
end
end CookBorromean.DetourAssembly
