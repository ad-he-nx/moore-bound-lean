module

public import CookBorromean.BlockingAnnulus
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Connected.LocPathConnected

@[expose] public section

set_option backward.privateInPublic true
set_option backward.isDefEq.respectTransparency false


open Set

namespace CookBorromean

noncomputable section

private def directions (a u v : Space) : Submodule ℝ Space :=
  Submodule.span ℝ ({u - a, v - a} : Set Space)

private def plane (a u v : Space) : Set Space :=
  (fun x => x - a) ⁻¹' (directions a u v : Set Space)

private theorem plane_closed (a u v : Space) : IsClosed (plane a u v) :=
  (directions a u v).closed_of_finiteDimensional.preimage (continuous_id.sub continuous_const)

private theorem plane_compl_dense (a u v : Space) : Dense (plane a u v)ᶜ := by
  classical
  let D := directions a u v
  have hdim : Module.finrank ℝ D ≤ 2 := by
    let S : Finset Space := {u - a, v - a}
    have hS : (S : Set Space) = {u - a, v - a} := by ext x; simp [S]
    have hc : S.card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
    have h := finrank_span_finset_le_card (R := ℝ) S
    rw [hS] at h
    exact h.trans hc
  have hproper : D ≠ ⊤ := by
    intro h
    rw [h, finrank_top, finrank_euclideanSpace_fin] at hdim
    omega
  have hd : Dense (D : Set Space)ᶜ := by
    apply interior_eq_empty_iff_dense_compl.mp
    by_contra h
    exact hproper (D.eq_top_of_nonempty_interior' (nonempty_iff_ne_empty.mpr h))
  exact hd.preimage (isOpenMap_sub_right a)

private theorem segment_subset_plane (a u v : Space) : segment ℝ u v ⊆ plane a u v := by
  intro x hx
  rw [segment_eq_image_lineMap] at hx
  obtain ⟨t, _, rfl⟩ := hx
  change AffineMap.lineMap u v t - a ∈ directions a u v
  have he : AffineMap.lineMap u v t - a = (1 - t) • (u - a) + t • (v - a) := by
    rw [AffineMap.lineMap_apply_module]
    module
  rw [he]
  exact (directions a u v).add_mem
    ((directions a u v).smul_mem _ (Submodule.subset_span (by simp)))
    ((directions a u v).smul_mem _ (Submodule.subset_span (by simp)))

private theorem disjoint_segment_of_not_mem_plane {a c u v : Space}
    (ha : a ∉ segment ℝ u v) (hc : c ∉ plane a u v) :
    Disjoint (segment ℝ a c) (segment ℝ u v) := by
  refine disjoint_left.mpr fun x hx hu => ?_
  rw [segment_eq_image_lineMap] at hx
  obtain ⟨t, _, rfl⟩ := hx
  by_cases ht : t = 0
  · exact ha (by simpa [ht] using hu)
  · have hmem := segment_subset_plane a u v hu
    change AffineMap.lineMap a c t - a ∈ directions a u v at hmem
    rw [AffineMap.lineMap_apply_module', add_sub_cancel_right] at hmem
    exact hc (by
      change c - a ∈ directions a u v
      simpa [smul_smul, ht] using (directions a u v).smul_mem t⁻¹ hmem)

private theorem dense_avoiding_planes {ι : Type*} [Finite ι] (a : Space) (u v : ι → Space) :
    Dense (⋂ i, (plane a (u i) (v i))ᶜ) := by
  letI : Countable ι := Finite.to_countable
  exact dense_iInter_of_isOpen (fun i => (plane_closed a (u i) (v i)).isOpen_compl)
    (fun i => plane_compl_dense a (u i) (v i))

private theorem dense_avoiding_segments {ι : Type*} [Finite ι] (u v : ι → Space) :
    Dense (⋃ i, segment ℝ (u i) (v i))ᶜ := by
  apply (dense_avoiding_planes (0 : Space) u v).mono
  intro x hx h
  obtain ⟨i, hi⟩ := mem_iUnion.mp h
  exact (mem_iInter.mp hx i) (segment_subset_plane _ _ _ hi)

private theorem joined_ball_avoiding_segments {ι : Type*} [Finite ι] (u v : ι → Space)
    {z a b : Space} {r : ℝ}
    (ha : a ∈ Metric.ball z r \ ⋃ i, segment ℝ (u i) (v i))
    (hb : b ∈ Metric.ball z r \ ⋃ i, segment ℝ (u i) (v i)) :
    JoinedIn (Metric.ball z r \ ⋃ i, segment ℝ (u i) (v i)) a b := by
  let D (x : Space) := ⋂ i, (plane x (u i) (v i))ᶜ
  have ho (x : Space) : IsOpen (D x) :=
    isOpen_iInter_of_finite fun _ => (plane_closed _ _ _).isOpen_compl
  have hd : Dense (D a ∩ D b) :=
    (dense_avoiding_planes a u v).inter_of_isOpen_left (dense_avoiding_planes b u v) (ho a)
  obtain ⟨c, hcb, hc⟩ := dense_iff_inter_open.mp hd (Metric.ball z r)
    Metric.isOpen_ball ⟨a, ha.1⟩
  have path_from {x : Space} (hx : x ∈ Metric.ball z r \ ⋃ i, segment ℝ (u i) (v i))
      (hxc : c ∈ D x) : JoinedIn (Metric.ball z r \ ⋃ i, segment ℝ (u i) (v i)) x c := by
    refine JoinedIn.of_segment_subset fun y hy =>
      ⟨(convex_ball z r).segment_subset hx.1 hcb hy, ?_⟩
    intro h
    obtain ⟨i, hi⟩ := mem_iUnion.mp h
    exact disjoint_left.mp
      (disjoint_segment_of_not_mem_plane (fun he => hx.2 (mem_iUnion.mpr ⟨i, he⟩))
        (mem_iInter.mp hxc i)) hy hi
  exact (path_from ha hc.1).trans (path_from hb hc.2).symm

/-- Removing finitely many closed straight segments from a nonempty connected
open subset of three-space leaves a path-connected open subset. -/
theorem isPathConnected_sdiff_segments {ι : Type*} [Finite ι] (u v : ι → Space)
    {O : Set Space} (hO : IsOpen O) (hconn : IsConnected O) :
    IsPathConnected (O \ ⋃ i, segment ℝ (u i) (v i)) := by
  let C := ⋃ i, segment ℝ (u i) (v i)
  have hd : Dense Cᶜ := dense_avoiding_segments u v
  obtain ⟨a, haO, ha⟩ := dense_iff_inter_open.mp hd O hO hconn.nonempty
  let A := pathComponentIn (O \ C) a
  have haA : a ∈ A := mem_pathComponentIn_self ⟨haO, ha⟩
  have hlocal {x : Space} (hx : x ∈ closure A) (hxO : x ∈ O) :
      ∃ r > 0, Metric.ball x r ⊆ O ∧ Metric.ball x r \ C ⊆ A := by
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hO x hxO
    obtain ⟨y, hyball, hyA⟩ := mem_closure_iff.mp hx _ Metric.isOpen_ball (Metric.mem_ball_self hr)
    change JoinedIn (O \ C) a y at hyA
    refine ⟨r, hr, hsub, fun z hz => hyA.trans ?_⟩
    have h := joined_ball_avoiding_segments u v (z := x) (r := r)
      ⟨hyball, hyA.target_mem.2⟩ hz
    exact h.mono fun _ hk => ⟨hsub hk.1, hk.2⟩
  have hinner : closure A ∩ O ⊆ interior (closure A) := by
    intro x hx
    obtain ⟨r, hr, _, hsub⟩ := hlocal hx.1 hx.2
    have hball : Metric.ball x r ⊆ closure A :=
      (hd.open_subset_closure_inter Metric.isOpen_ball).trans (closure_mono (fun y hy =>
        hsub ⟨hy.1, hy.2⟩))
    exact interior_maximal hball Metric.isOpen_ball (Metric.mem_ball_self hr)
  have hOcl : O ⊆ interior (closure A) := by
    apply hconn.isPreconnected.subset_of_closure_inter_subset isOpen_interior
    · exact ⟨a, haO, hinner ⟨subset_closure haA, haO⟩⟩
    · intro x hx
      have hsub : closure (interior (closure A)) ⊆ closure A :=
        closure_minimal interior_subset isClosed_closure
      exact hinner ⟨hsub hx.1, hx.2⟩
  refine ⟨a, ⟨haO, ha⟩, fun b hb => ?_⟩
  obtain ⟨r, hr, _, hsub⟩ := hlocal (interior_subset (hOcl hb.1)) hb.1
  exact hsub ⟨Metric.mem_ball_self hr, hb.2⟩

/-- The corridor complement of a tame curve is path connected when a
polygonal image of the carrier is given. -/
theorem isPathConnected_sdiff_tameCarrier (P : EmbeddedCircle)
    (H : Space ≃ₜ Space) {ι : Type*} [Finite ι] (u v : ι → Space)
    (hpoly : H '' P.carrier = ⋃ i, segment ℝ (u i) (v i))
    {O : Set Space} (hO : IsOpen O) (hconn : IsConnected O) :
    IsPathConnected (O \ P.carrier) := by
  have h := isPathConnected_sdiff_segments u v (H.isOpenMap _ hO) (hconn.image H H.continuous.continuousOn)
  have himage : H.symm '' (H '' O \ ⋃ i, segment ℝ (u i) (v i)) = O \ P.carrier := by
    rw [← hpoly, ← Set.image_diff H.injective]
    ext x
    simp
  exact himage ▸ h.image H.symm.continuous

end
end CookBorromean
