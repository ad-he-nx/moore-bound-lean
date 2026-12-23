module

public import CookBorromean.AvoidSegments

@[expose] public section

set_option backward.isDefEq.respectTransparency false


open Set

namespace CookBorromean

noncomputable section

/-- A path represented by finitely many straight edges. The range equality
also certifies that the edge list contains no unused segments. -/
structure PolygonalPath (a b : Space) where
  path : Path a b
  edges : List (Space × Space)
  range_eq : range path = ⋃ e ∈ edges, segment ℝ e.1 e.2

namespace PolygonalPath

def straight (a b : Space) : PolygonalPath a b where
  path := Path.segment a b
  edges := [(a, b)]
  range_eq := by simp

def trans {a b c : Space} (p : PolygonalPath a b) (q : PolygonalPath b c) :
    PolygonalPath a c where
  path := p.path.trans q.path
  edges := p.edges ++ q.edges
  range_eq := by
    rw [Path.trans_range, p.range_eq, q.range_eq]
    ext x
    simp only [mem_union, mem_iUnion, List.mem_append]
    constructor
    · rintro (⟨e, he, hx⟩ | ⟨e, he, hx⟩)
      · exact ⟨e, Or.inl he, hx⟩
      · exact ⟨e, Or.inr he, hx⟩
    · rintro ⟨e, he | he, hx⟩
      · exact Or.inl ⟨e, he, hx⟩
      · exact Or.inr ⟨e, he, hx⟩

theorem exists_in_open_connected {O : Set Space} (hO : IsOpen O) (hconn : IsConnected O)
    {a b : Space} (ha : a ∈ O) (hb : b ∈ O) :
    ∃ p : PolygonalPath a b, range p.path ⊆ O := by
  let A := {x | ∃ p : PolygonalPath a x, range p.path ⊆ O}
  have haA : a ∈ A := ⟨straight a a, by simp [straight, ha]⟩
  have hAO : A ⊆ O := by
    rintro x ⟨p, hp⟩
    exact hp p.path.target_mem_range
  have hball {x : Space} {r : ℝ} (hsub : Metric.ball x r ⊆ O) {y : Space}
      (hy : y ∈ A) (hyb : y ∈ Metric.ball x r) :
      Metric.ball x r ⊆ A := by
    obtain ⟨p, hp⟩ := hy
    intro z hz
    refine ⟨p.trans (straight y z), ?_⟩
    change range (p.path.trans (Path.segment y z)) ⊆ O
    rw [Path.trans_range, Path.range_segment]
    exact union_subset hp (((convex_ball x r).segment_subset hyb hz).trans hsub)
  have ho : IsOpen A := by
    refine Metric.isOpen_iff.mpr fun x hx => ?_
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hO x (hAO hx)
    exact ⟨r, hr, hball hsub hx (Metric.mem_ball_self hr)⟩
  have hc : closure A ∩ O ⊆ A := by
    intro x hx
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hO x hx.2
    obtain ⟨y, hyb, hy⟩ := mem_closure_iff.mp hx.1 _ Metric.isOpen_ball (Metric.mem_ball_self hr)
    exact hball hsub hy hyb (Metric.mem_ball_self hr)
  exact hconn.isPreconnected.subset_of_closure_inter_subset ho ⟨a, ha, haA⟩ hc hb

end PolygonalPath

/-- Delete a finite edge list from an open connected set and route two
remaining points by a polygonal path. -/
theorem exists_polygonal_avoiding {O : Set Space} (hO : IsOpen O) (hconn : IsConnected O)
    (L : List (Space × Space)) {a b : Space}
    (ha : a ∈ O \ ⋃ e ∈ L, segment ℝ e.1 e.2)
    (hb : b ∈ O \ ⋃ e ∈ L, segment ℝ e.1 e.2) :
    ∃ p : PolygonalPath a b, range p.path ⊆ O \ ⋃ e ∈ L, segment ℝ e.1 e.2 := by
  classical
  let I := {e // e ∈ L.toFinset}
  have he : (⋃ e : I, segment ℝ e.val.1 e.val.2) = ⋃ e ∈ L, segment ℝ e.1 e.2 := by
    ext x
    simp [I]
  have hC : IsClosed (⋃ e : I, segment ℝ e.val.1 e.val.2) :=
    isClosed_iUnion_of_finite fun e => by
      rw [← Path.range_segment]
      exact (isCompact_range (Path.segment e.val.1 e.val.2).continuous).isClosed
  have hp := isPathConnected_sdiff_segments (fun e : I => e.val.1) (fun e : I => e.val.2) hO hconn
  rw [he] at hC hp
  exact PolygonalPath.exists_in_open_connected (hO.sdiff hC) hp.isConnected ha hb

/-- Open sets for routing, together with the compact sets and straight stubs
that must remain disjoint during the simultaneous construction. -/
structure RouteObstacles (ι : Type*) where
  corridor : ι → Set Space
  cell : ι → Set Space
  stub : ι → Space × Space
  source : ι → Space
  target : ι → Space
  open_corridor : ∀ i, IsOpen (corridor i)
  connected_corridor : ∀ i, IsConnected (corridor i)
  source_in : ∀ i, source i ∈ corridor i
  target_in : ∀ i, target i ∈ corridor i
  source_stub : ∀ i, source i ∈ segment ℝ (stub i).1 (stub i).2
  target_cell : ∀ i, target i ∈ cell i
  cell_disjoint : Pairwise fun i j => Disjoint (cell i) (cell j)
  stub_disjoint : Pairwise fun i j => Disjoint (segment ℝ (stub i).1 (stub i).2)
    (segment ℝ (stub j).1 (stub j).2)
  stub_cell : ∀ i j, Disjoint (segment ℝ (stub i).1 (stub i).2) (cell j)
  avoids_cell : ∀ i j, i ≠ j → Disjoint (corridor i) (cell j)

namespace RouteObstacles

variable {ι : Type*} (R : RouteObstacles ι)

def guard (i : ι) : Set Space := segment ℝ (R.stub i).1 (R.stub i).2

def support (i : ι) (p : PolygonalPath (R.source i) (R.target i)) : Set Space :=
  (R.guard i ∪ R.cell i) ∪ range p.path

set_option maxHeartbeats 600000 in
/-- Polygonal paths may be chosen in succession. Each path avoids the other
stubs, the other cells, and every previously chosen path. -/
theorem exists_disjoint_paths [Fintype ι] :
    ∃ p : ∀ i, PolygonalPath (R.source i) (R.target i),
      (∀ i, range (p i).path ⊆ R.corridor i) ∧
      Pairwise (fun i j => Disjoint (R.support i (p i)) (R.support j (p j))) := by
  classical
  have h (S : Finset ι) : ∃ p : ∀ i, PolygonalPath (R.source i) (R.target i),
      (∀ i ∈ S, range (p i).path ⊆ R.corridor i) ∧
      (∀ i ∈ S, ∀ j, i ≠ j → Disjoint (range (p i).path) (R.guard j)) ∧
      (S : Set ι).Pairwise (fun i j => Disjoint (range (p i).path) (range (p j).path)) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨fun i => PolygonalPath.straight _ _, by simp, by simp, by simp⟩
    | @insert i S hi ih =>
      obtain ⟨p, hp, hpg, hpp⟩ := ih
      let L := ((Finset.univ.erase i).toList.map R.stub) ++ S.toList.flatMap (fun j => (p j).edges)
      have hL : (⋃ e ∈ L, segment ℝ e.1 e.2) =
          (⋃ j ∈ Finset.univ.erase i, R.guard j) ∪ ⋃ j ∈ S, range (p j).path := by
        ext x
        constructor
        · intro hx
          obtain ⟨e, he, hxe⟩ := mem_iUnion₂.mp hx
          rcases List.mem_append.mp he with he | he
          · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp he
            exact Or.inl (mem_iUnion₂.mpr ⟨j, Finset.mem_toList.mp hj, hxe⟩)
          · obtain ⟨j, hj, he⟩ := List.mem_flatMap.mp he
            refine Or.inr (mem_iUnion₂.mpr ⟨j, Finset.mem_toList.mp hj, ?_⟩)
            rw [(p j).range_eq]
            exact mem_iUnion₂.mpr ⟨e, he, hxe⟩
        · rintro (hx | hx)
          · obtain ⟨j, hj, hx⟩ := mem_iUnion₂.mp hx
            exact mem_iUnion₂.mpr ⟨R.stub j, List.mem_append.mpr
              (Or.inl (List.mem_map.mpr ⟨j, Finset.mem_toList.mpr hj, rfl⟩)), hx⟩
          · obtain ⟨j, hj, hx⟩ := mem_iUnion₂.mp hx
            rw [(p j).range_eq] at hx
            obtain ⟨e, he, hx⟩ := mem_iUnion₂.mp hx
            exact mem_iUnion₂.mpr ⟨e, List.mem_append.mpr
              (Or.inr (List.mem_flatMap.mpr ⟨j, Finset.mem_toList.mpr hj, he⟩)), hx⟩
      have hsource : R.source i ∈ R.corridor i \ ⋃ e ∈ L, segment ℝ e.1 e.2 := by
        rw [hL]
        refine ⟨R.source_in i, ?_⟩
        rintro (hs | hs)
        · obtain ⟨j, hj, hmem⟩ := mem_iUnion₂.mp hs
          exact disjoint_left.mp (R.stub_disjoint (Finset.ne_of_mem_erase hj).symm)
            (R.source_stub i) hmem
        · obtain ⟨j, hj, hmem⟩ := mem_iUnion₂.mp hs
          exact disjoint_left.mp (hpg j hj i (fun e => hi (e ▸ hj))) hmem (R.source_stub i)
      have htarget : R.target i ∈ R.corridor i \ ⋃ e ∈ L, segment ℝ e.1 e.2 := by
        rw [hL]
        refine ⟨R.target_in i, ?_⟩
        rintro (hs | hs)
        · obtain ⟨j, _, hmem⟩ := mem_iUnion₂.mp hs
          exact disjoint_left.mp (R.stub_cell j i) hmem (R.target_cell i)
        · obtain ⟨j, hj, hmem⟩ := mem_iUnion₂.mp hs
          exact disjoint_left.mp (R.avoids_cell j i (fun e => hi (e ▸ hj)))
            (hp j hj hmem) (R.target_cell i)
      obtain ⟨q, hq⟩ := exists_polygonal_avoiding (R.open_corridor i) (R.connected_corridor i) L hsource htarget
      rw [hL] at hq
      have hqg (j : ι) (hj : i ≠ j) : Disjoint (range q.path) (R.guard j) :=
        disjoint_left.mpr fun x hx hxg =>
          (hq hx).2 (Or.inl (mem_iUnion₂.mpr ⟨j, Finset.mem_erase.mpr ⟨hj.symm, Finset.mem_univ _⟩, hxg⟩))
      have hqp (j : ι) (hj : j ∈ S) : Disjoint (range q.path) (range (p j).path) :=
        disjoint_left.mpr fun x hx hxp => (hq hx).2 (Or.inr (mem_iUnion₂.mpr ⟨j, hj, hxp⟩))
      refine ⟨Function.update p i q, ?_, ?_, ?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · simpa only [Function.update_self] using! (fun _ hx => (hq hx).1 : range q.path ⊆ R.corridor j)
        · simpa [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))] using hp j hj
      · intro j hj k hk
        rcases Finset.mem_insert.mp hj with rfl | hj
        · simpa using hqg k hk
        · simpa [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))] using hpg j hj k hk
      · intro j hj k hk hjk
        change j ∈ insert i S at hj
        change k ∈ insert i S at hk
        by_cases hji : j = i
        · subst j
          have hk' : k ∈ S := (Finset.mem_insert.mp hk).resolve_left hjk.symm
          simpa only [Function.update_self, Function.update_of_ne hjk.symm] using hqp k hk'
        · have hj' : j ∈ S := (Finset.mem_insert.mp hj).resolve_left hji
          by_cases hki : k = i
          · subst k
            simpa only [Function.update_self, Function.update_of_ne hji] using (hqp j hj').symm
          · have hk' : k ∈ S := (Finset.mem_insert.mp hk).resolve_left hki
            simpa only [Function.update_of_ne hji, Function.update_of_ne hki] using hpp hj' hk' hjk
  obtain ⟨p, hp, hpg, hpp⟩ := h Finset.univ
  refine ⟨p, fun i => hp i (Finset.mem_univ i), fun i j hij => ?_⟩
  have hpc (i j : ι) (hij : i ≠ j) : Disjoint (range (p i).path) (R.cell j) :=
    (R.avoids_cell i j hij).mono_left (hp i (Finset.mem_univ i))
  refine disjoint_left.mpr fun x hx hy => ?_
  rcases hx with (hi | hi) | hi <;> rcases hy with (hj | hj) | hj
  · exact disjoint_left.mp (R.stub_disjoint hij) hi hj
  · exact disjoint_left.mp (R.stub_cell i j) hi hj
  · exact disjoint_left.mp (hpg j (Finset.mem_univ _) i hij.symm) hj hi
  · exact disjoint_left.mp (R.stub_cell j i) hj hi
  · exact disjoint_left.mp (R.cell_disjoint hij) hi hj
  · exact disjoint_left.mp (hpc j i hij.symm) hj hi
  · exact disjoint_left.mp (hpg i (Finset.mem_univ _) j hij) hi hj
  · exact disjoint_left.mp (hpc i j hij) hi hj
  · exact disjoint_left.mp (hpp (Finset.mem_univ _) (Finset.mem_univ _) hij) hi hj

end RouteObstacles
end
end CookBorromean
