module

public import CookBorromean.RoutedChart

@[expose] public section

set_option backward.isDefEq.respectTransparency false


open Set

namespace CookBorromean

noncomputable section

/-- Enlarge finitely many disjoint compact sets inside prescribed open neighborhoods. -/
theorem disjoint_open_neighborhoods {ι : Type*} [Finite ι] {K O : ι → Set Space}
    (hK : ∀ i, IsCompact (K i)) (hO : ∀ i, IsOpen (O i)) (hKO : ∀ i, K i ⊆ O i)
    (hdisj : Pairwise (fun i j => Disjoint (K i) (K j))) :
    ∃ V : ι → Set Space, (∀ i, IsOpen (V i) ∧ K i ⊆ V i ∧ V i ⊆ O i) ∧
      Pairwise (fun i j => Disjoint (V i) (V j)) := by
  classical
  have h (i j : ι) : ∃ δ > 0, i ≠ j →
      Disjoint (Metric.thickening δ (K i)) (Metric.thickening δ (K j)) := by
    by_cases he : i = j
    · exact ⟨1, zero_lt_one, fun hn => (hn he).elim⟩
    · obtain ⟨d, hd, hpair⟩ := (hdisj he).exists_thickenings (hK i) (hK j).isClosed
      exact ⟨d, hd, fun _ => hpair⟩
  choose d hd hp using h
  let V (i : ι) := O i ∩ ⋂ j, Metric.thickening (min (d i j) (d j i)) (K i)
  refine ⟨V, ?_, ?_⟩
  · intro i
    refine ⟨(hO i).inter (isOpen_iInter_of_finite fun _ => Metric.isOpen_thickening), ?_, inter_subset_left⟩
    intro x hx
    exact ⟨hKO i hx, mem_iInter.mpr fun j => Metric.self_subset_thickening
      (lt_min (hd i j) (hd j i)) _ hx⟩
  · intro i j hij
    have hh (i j : ι) : V i ⊆ Metric.thickening (d i j) (K i) :=
      fun _ hx => Metric.thickening_mono (min_le_left _ _) _ (mem_iInter.mp hx.2 j)
    apply (hp i j hij).mono (hh i j)
    intro x hx
    exact Metric.thickening_mono (min_le_right _ _) _ (mem_iInter.mp hx.2 i)

/-- Data for a route from a straight attachment stub to a first-level cell. -/
structure AttachmentRoute (P : EmbeddedCircle) (Q : Set Space) where
  attachment : Space
  attachment_mem : attachment ∈ P.carrier
  stub : Space ≃ᵃ[ℝ] Space
  stubTransverse : stub ⁻¹' P.carrier ∩ Detour.box = Detour.transverseSegment
  source : ℝ
  source_mem : source ∈ Ioo 0 1
  target : Space
  target_mem : target ∈ interior Q
  path : Path (stub (point source 0 0)) target
  pathAvoidsCurve : ∀ t, path t ∉ P.carrier

def AttachmentRoute.support {P : EmbeddedCircle} {Q : Set Space} (A : AttachmentRoute P Q) :
    Set Space :=
  A.stub '' Detour.box ∪ range A.path ∪ Q

theorem AttachmentRoute.compact_support {P : EmbeddedCircle} {Q : Set Space}
    (A : AttachmentRoute P Q) (hQ : IsCompact Q) : IsCompact A.support :=
  ((Detour.isCompact_box.image A.stub.continuous_of_finiteDimensional).union
    (isCompact_range A.path.continuous)).union hQ

/-- Disjoint route supports yield disjoint chart neighborhoods with the manuscript's
diameter and near-curve bounds. -/
theorem exists_disjoint_routedCharts {ι : Type*} [Finite ι] (P : EmbeddedCircle) (Z : Set Space)
    (hZ : IsClosed Z) {b : ℝ} (hb : 0 < b) {Q : ι → Set Space} (hQ : ∀ i, IsCompact (Q i))
    (route : ∀ i, AttachmentRoute P (Q i))
    (hdisj : Pairwise (fun i j => Disjoint (route i).support (route j).support))
    (hnear : ∀ i, (route i).support ⊆ Metric.ball (route i).attachment (16 * b))
    (havoid : ∀ i, Disjoint (route i).support Z) :
    ∃ V : ι → Set Space,
      Pairwise (fun i j => Disjoint (V i) (V j)) ∧
      ∀ i, IsOpen (V i) ∧ Q i ⊆ V i ∧ Disjoint (V i) Z ∧
        (∀ x ∈ V i, ∀ y ∈ V i, dist x y ≤ 32 * b) ∧
        (∀ x ∈ V i, ∃ y ∈ P.carrier, dist x y ≤ 32 * b) ∧
        Nonempty (RoutedChart P (V i) (Q i)) := by
  let O (i : ι) := Metric.ball (route i).attachment (16 * b) \ Z
  obtain ⟨V, hV, hd⟩ := disjoint_open_neighborhoods
    (fun i => (route i).compact_support (hQ i))
    (fun i => Metric.isOpen_ball.sdiff hZ)
    (O := O) (fun i x hx => ⟨hnear i hx, fun hz => disjoint_left.mp (havoid i) hx hz⟩) hdisj
  refine ⟨V, hd, fun i => ?_⟩
  obtain ⟨ho, hs, hsub⟩ := hV i
  let R := route i
  refine ⟨ho, fun x hx => hs (Or.inr hx),
    disjoint_left.mpr (fun x hx => (hsub hx).2), ?_, ?_, ?_⟩
  · intro x hx y hy
    have h₁ : dist x R.attachment < 16 * b := (hsub hx).1
    have h₂ : dist y R.attachment < 16 * b := (hsub hy).1
    exact (dist_triangle x R.attachment y).trans (by rw [dist_comm R.attachment y]; linarith)
  · intro x hx
    have h₁ : dist x R.attachment < 16 * b := (hsub hx).1
    exact ⟨R.attachment, R.attachment_mem, by linarith⟩
  · apply exists_routedChart P ho R.stub (fun x hx => hs (Or.inl (Or.inl hx)))
      R.stubTransverse R.source_mem R.target_mem
    exact ⟨R.path, fun t => ⟨hs (Or.inl (Or.inr (mem_range_self t))), R.pathAvoidsCurve t⟩⟩

end
end CookBorromean
