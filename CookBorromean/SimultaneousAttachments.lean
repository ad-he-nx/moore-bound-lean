module

public import CookBorromean.GridCorridor
public import CookBorromean.CubeShrink
public import CookBorromean.PolygonalRoutes
public import CookBorromean.AttachmentStub
public import CookBorromean.DisjointRoutes

@[expose] public section

set_option backward.isDefEq.respectTransparency false


open Set

namespace CookBorromean.Blocking

noncomputable section

/-- A tame carrier represented by a finite polygonal image under an ambient
homeomorphism. This is the tameness input used for corridor routing. -/
def HasPolygonalRepresentative (P : EmbeddedCircle) : Prop :=
  ∃ H : Space ≃ₜ Space, ∃ n : ℕ, ∃ u v : Fin n → Space,
    H '' P.carrier = ⋃ i, segment ℝ (u i) (v i)

theorem BlockingTower.cell_disjoint_carrier {P : EmbeddedCircle} {b : ℝ}
    {tests : Set (Set Space)} (T : BlockingTower (P := P) (b := b) tests) (i : ↥(T.raw 0)) :
    Disjoint (T.cell 0 i) P.carrier := by
  refine disjoint_left.mpr fun x hx hp => ?_
  obtain ⟨y, hy, rfl⟩ := hx
  have hm : (T.chart 0).symm y ∈ (T.chart 0).symm '' i.val.carrier :=
    mem_image_of_mem _ (i.val.core_subset (T.first_expanded_inside i hy))
  exact (T.first_raw_safe i _ hm).1 hp

set_option maxHeartbeats 900000 in
/-- Choose all the attachments at once. The finite route construction works
with straight guards, then the affine stubs are thinned inside the resulting
disjoint open neighborhoods. -/
theorem BlockingTower.exists_attachmentCharts {P : EmbeddedCircle} {b : ℝ}
    {tests : Set (Set Space)} (T : BlockingTower (P := P) (b := b) tests) {Z : Set Space} (hZ : IsClosed Z)
    (hZP : Z ⊆ P.carrier) (hpoly : HasPolygonalRepresentative P)
    (hdense : P.carrier ⊆ closure (attachmentPoints P Z)) :
    ∃ V : ↥(T.raw 0) → Set Space,
      Pairwise (fun i j => Disjoint (V i) (V j)) ∧
      ∀ i, IsOpen (V i) ∧ T.cell 0 i ⊆ V i ∧ Disjoint (V i) Z ∧
        (∀ x ∈ V i, ∀ y ∈ V i, dist x y ≤ 32 * b) ∧
        (∀ x ∈ V i, ∃ y ∈ P.carrier, dist x y ≤ 32 * b) ∧
        Nonempty (RoutedChart P (V i) (T.cell 0 i)) := by
  classical
  let ι := ↥(T.raw 0)
  let Q (i : ι) := T.cell 0 i
  have hb : 0 < b := by linarith [T.mesh_pos, T.mesh_small]
  have hq (i : ι) : ∃ q ∈ interior (Q i), q ∈ (T.chart 0).symm '' i.val.carrier := by
    obtain ⟨x, hx⟩ := (T.expanded 0 i).core_nonempty
    refine ⟨(T.chart 0).symm x, ?_, mem_image_of_mem _
      (i.val.core_subset (T.first_expanded_inside i ((T.expanded 0 i).core_subset hx)))⟩
    change (T.chart 0).symm x ∈ interior ((T.chart 0).symm '' (T.expanded 0 i).carrier)
    rw [← Homeomorph.image_interior]
    exact mem_image_of_mem _
      (interior_maximal (T.expanded 0 i).core_subset (T.expanded 0 i).isOpen_core hx)
  choose q hq hqraw using hq
  let allowed (i : ι) := Metric.ball (q i) (3 * b) ∩ attachmentPoints P Z
  have hallowed (i : ι) : (allowed i).Infinite := by
    apply attachmentPoints_infinite hZ Metric.isOpen_ball
    obtain ⟨y, hy, hd⟩ := (Metric.infDist_lt_iff P.nonempty_carrier).mp
      (T.first_raw_safe i (q i) (hqraw i)).2
    have hyb : y ∈ Metric.ball (q i) (3 * b) := by
      rw [Metric.mem_ball, dist_comm]
      linarith
    exact mem_closure_iff.mp (hdense hy) _ Metric.isOpen_ball hyb
  obtain ⟨p, hp_inj, hp⟩ := exists_distinct_choices allowed hallowed
  have hpP (i : ι) : p i ∈ P.carrier := (hp i).2.1.1
  have hpZ (i : ι) : p i ∉ Z := (hp i).2.1.2
  have hnear (i : ι) : dist (q i) (p i) < 3 * b := by
    rw [dist_comm]
    exact (hp i).1
  choose C hCo hCc hpC hQC hCnear hCavoid using fun i =>
    T.exists_gridCorridor i (hpP i) (hqraw i) (hnear i)
  let forbidden := Z ∪ ⋃ i, Q i
  have hprot : IsClosed forbidden := hZ.union
    (isClosed_iUnion_of_finite fun i => (T.compact_cell 0 i).isClosed)
  have hpnot (i : ι) : p i ∉ forbidden := by
    rintro (hz | hq)
    · exact hpZ i hz
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hq
      exact disjoint_left.mp (T.cell_disjoint_carrier j) hj (hpP i)
  obtain ⟨U, hU, hdU⟩ := disjoint_open_neighborhoods
    (K := fun i : ι => {p i}) (O := fun i => C i \ forbidden)
    (fun _ => isCompact_singleton) (fun i => (hCo i).sdiff hprot)
    (fun i _ hx => by
      have he := mem_singleton_iff.mp hx
      subst_vars
      exact ⟨hpC i, hpnot i⟩)
    (fun i j hij => disjoint_singleton.mpr (hp_inj.ne hij))
  choose e he heBox heJ using fun i => exists_affineStub (hp i).2.2 (hU i).1
    ((hU i).2.1 (mem_singleton _))
  let G (i : ι) := e i '' axialGuard
  have hGU (i : ι) : G i ⊆ U i :=
    (image_mono axialGuard_subset_box).trans (heBox i)
  let endpoints (i : ι) := (e i (point (-1) 0 0), e i (point 2 0 0))
  have hG (i : ι) : G i = segment ℝ (endpoints i).1 (endpoints i).2 :=
    image_segment (𝕜 := ℝ) (e i).toAffineMap _ _
  let s : ℝ := 1 / 2
  have hs : s ∈ Ioo (0 : ℝ) 1 := by norm_num [s]
  have hsGuard : point s 0 0 ∈ axialGuard := by
    rw [axialGuard_eq]
    exact ⟨s, by norm_num [s], rfl⟩
  have hs_not (i : ι) : e i (point s 0 0) ∉ P.carrier := by
    intro heP
    have hmem : point s 0 0 ∈ (e i) ⁻¹' P.carrier ∩ Detour.box :=
      ⟨heP, axialGuard_subset_box hsGuard⟩
    rw [heJ i] at hmem
    obtain ⟨t, _, ht⟩ := hmem
    have hh := congrArg (fun x : Space => x 0) ht
    norm_num [s] at hh
  have hqP (i : ι) : q i ∉ P.carrier :=
    fun h => disjoint_left.mp (T.cell_disjoint_carrier i) (interior_subset (hq i)) h
  obtain ⟨H, n, u, v, hH⟩ := hpoly
  let R : RouteObstacles ι := {
    corridor := fun i => C i \ P.carrier
    cell := Q
    stub := endpoints
    source := fun i => e i (point s 0 0)
    target := q
    open_corridor := fun i => (hCo i).sdiff P.compact_carrier.isClosed
    connected_corridor := fun i => (isPathConnected_sdiff_tameCarrier P H u v hH (hCo i)
      (hCc i).isConnected).isConnected
    source_in := fun i => ⟨((hU i).2.2 (hGU i (mem_image_of_mem _ hsGuard))).1, hs_not i⟩
    target_in := fun i => ⟨hQC i (interior_subset (hq i)), hqP i⟩
    source_stub := fun i => hG i ▸ mem_image_of_mem _ hsGuard
    target_cell := fun i => interior_subset (hq i)
    cell_disjoint := T.disjoint 0
    stub_disjoint := fun i j hij => by
      change Disjoint (segment ℝ (endpoints i).1 (endpoints i).2)
        (segment ℝ (endpoints j).1 (endpoints j).2)
      rw [← hG i, ← hG j]
      exact (hdU hij).mono (hGU i) (hGU j)
    stub_cell := fun i j => by
      rw [← hG i]
      exact disjoint_left.mpr fun x hx hy => ((hU i).2.2 (hGU i hx)).2
        (Or.inr (mem_iUnion.mpr ⟨j, hy⟩))
    avoids_cell := fun i j hij => (hCavoid i j hij.symm).mono_left diff_subset
  }
  obtain ⟨paths, hpRoute, hdisj⟩ := R.exists_disjoint_paths
  let K (i : ι) := R.support i (paths i)
  have hK (i : ι) : IsCompact (K i) := by
    have hg : IsCompact (R.guard i) := by
      change IsCompact (segment ℝ (endpoints i).1 (endpoints i).2)
      rw [← Path.range_segment]
      exact isCompact_range (Path.segment _ _).continuous
    exact (hg.union (T.compact_cell 0 i)).union (isCompact_range (paths i).path.continuous)
  let O (i : ι) := Metric.ball (p i) (16 * b) \ Z
  have hkO (i : ι) : K i ⊆ O i := by
    have hcball : C i ⊆ Metric.ball (p i) (16 * b) := fun x hx => by
      have hh : dist x (p i) < 14 * b := hCnear i hx
      change dist x (p i) < 16 * b
      linarith
    intro x hx
    rcases hx with (hx | hx) | hx
    · have he' : x ∈ G i := (hG i).symm ▸ hx
      have hu := (hU i).2.2 (hGU i he')
      exact ⟨hcball hu.1, fun hz => hu.2 (Or.inl hz)⟩
    · exact ⟨hcball (hQC i hx), fun hz => disjoint_left.mp (T.cell_disjoint_carrier i) hx (hZP hz)⟩
    · have hr := hpRoute i hx
      exact ⟨hcball hr.1, fun hz => hr.2 (hZP hz)⟩
  obtain ⟨V, hV, hVdisj⟩ := disjoint_open_neighborhoods hK
    (O := O) (fun _ => Metric.isOpen_ball.sdiff hZ) hkO hdisj
  refine ⟨V, hVdisj, fun i => ?_⟩
  obtain ⟨hVo, hKV, hVO⟩ := hV i
  refine ⟨hVo, fun x hx => hKV (Or.inl (Or.inr hx)),
    disjoint_left.mpr (fun x hx => (hVO hx).2), ?_, ?_, ?_⟩
  · intro x hx y hy
    have h₁ : dist x (p i) < 16 * b := (hVO hx).1
    have h₂ : dist y (p i) < 16 * b := (hVO hy).1
    exact (dist_triangle x (p i) y).trans (by rw [dist_comm (p i) y]; linarith)
  · intro x hx
    have hd : dist x (p i) < 16 * b := (hVO hx).1
    exact ⟨p i, hpP i, by linarith⟩
  · obtain ⟨E, hE, hEJ, hEs⟩ := exists_thinStub P (e i) (heJ i) hVo
      (fun x hx => hKV (Or.inl (Or.inl (show x ∈ segment ℝ (endpoints i).1 (endpoints i).2
        from hG i ▸ hx))))
    apply exists_routedChart P hVo E hE hEJ hs (hq i)
    rw [hEs]
    exact ⟨(paths i).path, fun t => ⟨hKV (Or.inr (mem_range_self t)), (hpRoute i (mem_range_self t)).2⟩⟩

end
end CookBorromean.Blocking
