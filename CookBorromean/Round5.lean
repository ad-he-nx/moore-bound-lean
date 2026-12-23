module

public import CookBorromean.StagePoses
public import CookBorromean.PermanentCubes
public import CookBorromean.PolygonalUnknot
public import CookBorromean.Clearance

@[expose] public section

set_option backward.isDefEq.respectTransparency false


open Filter MeasureTheory Set
open scoped Topology

namespace CookBorromean

noncomputable section

theorem polygonal_local {P : EmbeddedCircle} (hP : IsPolygonal P) (x : Space) :
    LocallyPolygonalAt P x := by
  obtain ⟨n, u, v, h⟩ := hP
  exact ⟨univ, isOpen_univ, mem_univ _, n, u, v, fun y _ => by rw [h]; exact mem_iUnion⟩

theorem polygonal_segments {P : EmbeddedCircle} (hP : IsPolygonal P) :
    Blocking.HasLocalSegments P :=
  hasLocalSegments_of_dense_attachmentPoints
    (attachmentPoints_dense_of_locallyPolygonal (Z := ∅) isClosed_empty
      (by rw [diff_empty]; exact subset_closure) (fun x _ => polygonal_local hP x))

private theorem cellMatching_fixedOutside {Q : Set Space} (hQ : IsCompact Q)
    (M : CellMatching (interior Q)) : ∃ R, FixedOutsideBall M.limit R := by
  obtain ⟨R, hR⟩ := hQ.isBounded.exists_norm_le
  refine ⟨R, fun x hx => ?_⟩
  have h : x ∉ interior Q := fun hi => (not_le_of_gt hx) (hR x (interior_subset hi))
  exact tendsto_nhds_unique (M.forward.tendsto_at x)
    (by simpa only [M.fixes _ x h] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => x) atTop (𝓝 x)))

/-- A compactly supported tower matching puts a positive-volume permanent
set on a polygonal unknot while preserving local polygonality off that set. -/
theorem exists_initial_stage :
    ∃ (P : EmbeddedCircle) (E : Set Space), IsCompact E ∧ 0 < volume E ∧
      Admissible E P ∧ IsUnknot P := by
  obtain ⟨P, hpoly, hunknot⟩ := PolygonalUnknot.exists_polygonal_unknot
  have hsegments := polygonal_segments hpoly
  obtain ⟨a, b, hab, hsegment⟩ := hsegments univ isOpen_univ
    (by rw [univ_inter]; exact P.nonempty_carrier)
  have hseg : segment ℝ a b ⊆ P.carrier := fun x hx => (hsegment hx).2
  obtain ⟨r, hr⟩ := P.compact_carrier.isBounded.exists_norm_le
  let R := max 0 r
  have hR : 0 ≤ R := le_max_left _ _
  let Q : Blocking.Cube := ⟨fun _ => -(R + 1), 2 * (R + 1), by positivity⟩
  have hcore : P.carrier ⊆ interior Q.carrier := by
    rw [Q.interior_carrier]
    intro x hx i
    have h := Blocking.coordinate_abs_sub_le x (0 : Space) i
    simp only [PiLp.zero_apply, sub_zero, dist_zero_right] at h
    have hxi := abs_le.mp (h.trans ((hr x hx).trans (le_max_right 0 r)))
    change -(R + 1) < x i ∧ x i < -(R + 1) + 2 * (R + 1)
    exact ⟨by linarith [hxi.1], by linarith [hxi.2]⟩
  obtain ⟨M, S, hS, himage, hno, hstab⟩ :=
    (PermanentCubes.rooted Q).exists_cellMatching_on_segment_with_model hab
      (by rw [PermanentCubes.rooted_root_carrier]; exact hseg.trans hcore)
  rw [PermanentCubes.rooted_intersection] at himage
  let E := PermanentCubes.permanent Q
  have hdense : P.carrier ⊆ closure (P.carrier \ S) := by
    intro x hx
    refine mem_closure_iff.mpr fun O hO hxO => ?_
    obtain ⟨u, v, huv, hsub⟩ := hsegments O hO ⟨x, hxO, hx⟩
    obtain ⟨y, hy, hyS⟩ := not_subset.mp (fun hh => huv (hno u v hh))
    exact ⟨y, (hsub hy).1, (hsub hy).2, hyS⟩
  have hdiff : (P.move M.limit).carrier \ E = M.limit '' (P.carrier \ S) := by
    rw [Set.image_diff M.limit.injective, EmbeddedCircle.carrier_move, himage]
  have htame : IsTame P := ⟨P, Homeomorph.refl Space, hpoly, image_id _⟩
  obtain ⟨Rb, hRb⟩ := cellMatching_fixedOutside
    (by rw [PermanentCubes.rooted_root_carrier]; exact Q.isCompact_carrier) M
  refine ⟨P.move M.limit, E, PermanentCubes.compact_permanent Q, PermanentCubes.volume_permanent_pos Q,
    ⟨htame.move M.limit, ?_, ?_, ?_⟩, hunknot.move_of_fixedOutside M.limit hRb⟩
  · rw [EmbeddedCircle.carrier_move, show E = M.limit '' S from himage.symm]
    exact image_mono (hS.trans hseg)
  · rw [hdiff, ← M.limit.image_closure, EmbeddedCircle.carrier_move]
    exact image_mono hdense
  · intro x hx
    rw [hdiff] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨n, U, hU, hyU, he⟩ := hstab y hy.2
    exact (polygonal_local hpoly y).move_of_localAgreement (M.affine n) hU hyU he

/-- The geometric congruent-copy theorem, with all construction hypotheses
discharged. The same positive-volume tame unknot works for every finite family. -/
theorem theorem1Geometric : Theorem1Geometric := by
  obtain ⟨P, E, hE, hpos, hP, hunknot⟩ := exists_initial_stage
  let T : Iteration.System := {
    initial := P
    fixedSet := E
    admissible := Admissible E
    initial_admissible := hP
    L := 32
    L_pos := by norm_num
    initialScale := 2 * Metric.diam P.carrier + 1
    initialScale_pos := by positivity
    candidates := fun _ _ hQ hb => Blocking.exists_admissible_candidates hE hpos hQ hb }
  obtain ⟨I, hI⟩ := Iteration.exists_unlinking_limit T (by dsimp [T]; linarith)
  obtain ⟨R, hR⟩ := I.bounded_support
  refine ⟨I.limitCurve, hP.tame.move I.limit, hunknot.move_of_fixedOutside I.limit hR, ?_, hI⟩
  exact hpos.trans_le (measure_mono (I.fixedSet_subset_limitCurve hP.contains))

end
end CookBorromean
