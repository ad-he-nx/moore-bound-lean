module

public import CookBorromean.Round4
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Topology.Compactness.Lindelof

@[expose] public section

set_option backward.privateInPublic true
set_option backward.isDefEq.respectTransparency false


open Set MeasureTheory
open scoped Topology

namespace CookBorromean

noncomputable section

/-- Restrict a closed affine piece to the parameter interval of a segment. -/
private def segmentPiece {f : Space → Space} (C : Blocking.AffineCover f)
    (a b : Space) (j : C.Piece) : Set ℝ :=
  Icc 0 1 ∩ ⋂ k, {t | C.lower j k (AffineMap.lineMap a b t) ≤
    C.upper j k (AffineMap.lineMap a b t)}

private theorem segmentPiece_interval {f : Space → Space} (C : Blocking.AffineCover f)
    (a b : Space) (j : C.Piece) (hne : (segmentPiece C a b j).Nonempty) :
    ∃ u v, u ≤ v ∧ segmentPiece C a b j = Icc u v := by
  let L : ℝ →ᵃ[ℝ] Space := AffineMap.lineMap a b
  have hclosed : IsClosed (⋂ k : C.Face, {t : ℝ | C.lower j k (L t) ≤ C.upper j k (L t)}) :=
    isClosed_iInter fun k => isClosed_le
      ((C.lower j k).continuous_of_finiteDimensional.comp L.continuous_of_finiteDimensional)
      ((C.upper j k).continuous_of_finiteDimensional.comp L.continuous_of_finiteDimensional)
  have hc : IsCompact (segmentPiece C a b j) := isCompact_Icc.inter_right hclosed
  have hconv : Convex ℝ (segmentPiece C a b j) := by
    refine (convex_Icc (0 : ℝ) 1).inter (convex_iInter fun k => ?_)
    let A := (C.lower j k - C.upper j k).comp L
    have he : {t : ℝ | C.lower j k (L t) ≤ C.upper j k (L t)} = A ⁻¹' Iic 0 := by
      ext t
      change C.lower j k (L t) ≤ C.upper j k (L t) ↔
        C.lower j k (L t) - C.upper j k (L t) ≤ 0
      exact sub_nonpos.symm
    rw [he]
    exact (convex_Iic _).affine_preimage _
  obtain ⟨u, hu, hle⟩ := hc.exists_isLeast hne
  obtain ⟨v, hv, hge⟩ := hc.exists_isGreatest hne
  exact ⟨u, v, hle hv, Subset.antisymm (fun _ hx => ⟨hle hx, hge hx⟩)
    (hconv.ordConnected.out hu hv)⟩

private theorem reindex_segments {ι : Type*} [Fintype ι] (u v : ι → Space) :
    ∃ n : ℕ, ∃ u' v' : Fin n → Space, (⋃ i, segment ℝ (u i) (v i)) =
      ⋃ j, segment ℝ (u' j) (v' j) := by
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, u ∘ e.symm, v ∘ e.symm, ?_⟩
  ext x
  simp only [mem_iUnion, Function.comp_apply]
  exact ⟨fun ⟨i, hi⟩ => ⟨e i, by simpa using hi⟩, fun ⟨j, hj⟩ => ⟨e.symm j, hj⟩⟩

/-- A finite affine cover sends each straight segment to a finite union of
straight segments. -/
theorem Blocking.AffineCover.image_segment_finite {f : Space → Space} (C : Blocking.AffineCover f)
    (a b : Space) :
    ∃ n : ℕ, ∃ u v : Fin n → Space, f '' segment ℝ a b = ⋃ i, segment ℝ (u i) (v i) := by
  classical
  letI := C.finitePieces
  let J := {j : C.Piece // (segmentPiece C a b j).Nonempty}
  letI : Fintype J := Fintype.ofFinite _
  choose s t hst hinterval using fun j : J => segmentPiece_interval C a b j.val j.property
  let L : ℝ →ᵃ[ℝ] Space := AffineMap.lineMap a b
  let G (j : J) := (C.formula j.val).toAffineMap.comp L
  have he (j : J) (r : ℝ) (hr : r ∈ segmentPiece C a b j.val) : f (L r) = G j r :=
    C.agrees j.val _ (fun k => mem_iInter.mp hr.2 k)
  have hj (j : J) : G j '' segmentPiece C a b j.val = segment ℝ (G j (s j)) (G j (t j)) := by
    rw [hinterval j, ← segment_eq_Icc (hst j), image_segment]
  have hu : f '' segment ℝ a b = ⋃ j, segment ℝ (G j (s j)) (G j (t j)) := by
    rw [segment_eq_image_lineMap]
    apply Subset.antisymm
    · rintro _ ⟨_, ⟨r, hr, rfl⟩, rfl⟩
      obtain ⟨i, hi⟩ := C.covers (L r)
      have hri : r ∈ segmentPiece C a b i := ⟨hr, mem_iInter.mpr hi⟩
      let j : J := ⟨i, r, hri⟩
      refine mem_iUnion.mpr ⟨j, ?_⟩
      rw [← hj j]
      exact ⟨r, hri, (he j r hri).symm⟩
    · intro x hx
      obtain ⟨j, hx⟩ := mem_iUnion.mp hx
      rw [← hj j] at hx
      obtain ⟨r, hr, rfl⟩ := hx
      exact ⟨L r, mem_image_of_mem L hr.1, he j r hr⟩
  obtain ⟨n, u, v, hh⟩ := reindex_segments (fun j => G j (s j)) (fun j => G j (t j))
  exact ⟨n, u, v, hu.trans hh⟩

theorem Blocking.AffineCover.image_polygonal {f : Space → Space} (C : Blocking.AffineCover f)
    {n : ℕ} (u v : Fin n → Space) :
    ∃ m : ℕ, ∃ a b : Fin m → Space,
      f '' (⋃ i, segment ℝ (u i) (v i)) = ⋃ j, segment ℝ (a j) (b j) := by
  choose d a b h using fun i => C.image_segment_finite (u i) (v i)
  obtain ⟨m, a', b', h'⟩ := reindex_segments (ι := Σ i, Fin (d i))
    (fun j => a j.1 j.2) (fun j => b j.1 j.2)
  refine ⟨m, a', b', ?_⟩
  rw [image_iUnion, ← h']
  ext x
  simp only [mem_iUnion, h, Sigma.exists]

theorem LocallyPolygonalAt.move {P : EmbeddedCircle} {x : Space} (hp : LocallyPolygonalAt P x)
    (h : Space ≃ₜ Space) (C : Blocking.AffineCover h) :
    LocallyPolygonalAt (P.move h) (h x) := by
  obtain ⟨O, ho, hx, n, u, v, hp⟩ := hp
  obtain ⟨m, a, b, he⟩ := C.image_polygonal u v
  refine ⟨h '' O, h.isOpenMap _ ho, mem_image_of_mem _ hx, m, a, b, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  rw [EmbeddedCircle.carrier_move, h.injective.mem_set_image, ← mem_iUnion, ← he,
    h.injective.mem_set_image, mem_iUnion]
  exact hp z hz

/-- Local polygonality can be transported through a map which agrees locally
with a finite piecewise-affine homeomorphism. -/
theorem LocallyPolygonalAt.move_of_localAgreement {P : EmbeddedCircle} {x : Space}
    (hp : LocallyPolygonalAt P x) {h k : Space ≃ₜ Space} (C : Blocking.AffineCover h)
    {U : Set Space} (ho : IsOpen U) (hx : x ∈ U) (he : EqOn h k U) :
    LocallyPolygonalAt (P.move k) (k x) := by
  obtain ⟨O, hO, hxO, n, u, v, hp⟩ := hp.move h C
  refine ⟨O ∩ h '' U, hO.inter (h.isOpenMap _ ho),
    ⟨he hx ▸ hxO, ⟨x, hx, he hx⟩⟩, n, u, v, ?_⟩
  rintro _ ⟨hy, y, hyU, rfl⟩
  have hh := hp (h y) hy
  rw [EmbeddedCircle.carrier_move, h.injective.mem_set_image, he hyU] at hh
  rw [EmbeddedCircle.carrier_move, he hyU, k.injective.mem_set_image]
  exact hh

theorem IsTame.move {P : EmbeddedCircle} (hP : IsTame P) (h : Space ≃ₜ Space) :
    IsTame (P.move h) := by
  obtain ⟨Q, g, hQ, he⟩ := hP
  refine ⟨Q, g.trans h, hQ, ?_⟩
  rw [EmbeddedCircle.carrier_move, ← he, image_image]
  rfl

theorem volume_segment_zero (a b : Space) : volume (segment ℝ a b) = 0 := by
  let p : Fin 2 → Space := ![a, b]
  let S := affineSpan ℝ (range p)
  have hdim : Module.finrank ℝ S.direction ≤ 1 := by
    change Module.finrank ℝ (affineSpan ℝ (range p)).direction ≤ 1
    rw [direction_affineSpan]
    exact finrank_vectorSpan_range_le ℝ p (by decide)
  have hproper : S ≠ ⊤ := by
    intro he
    rw [he, AffineSubspace.direction_top, finrank_top, finrank_euclideanSpace_fin] at hdim
    omega
  refine measure_mono_null (fun x hx => ?_) (Measure.addHaar_affineSubspace volume S hproper)
  rw [segment_eq_image_lineMap] at hx
  obtain ⟨t, _, rfl⟩ := hx
  have ha : a ∈ S := subset_affineSpan ℝ _ ⟨0, rfl⟩
  have hb : b ∈ S := subset_affineSpan ℝ _ ⟨1, rfl⟩
  rw [AffineMap.lineMap_apply]
  exact S.smul_vsub_vadd_mem t hb ha ha

/-- The fixed set carries all of the volume of every admissible stage. -/
theorem volume_diff_eq_zero_of_locallyPolygonal {P : EmbeddedCircle} {E : Set Space}
    (hp : ∀ x ∈ P.carrier \ E, LocallyPolygonalAt P x) : volume (P.carrier \ E) = 0 := by
  classical
  let X := ↥(P.carrier \ E)
  have hn (x : X) : ∃ U : Set Space, IsOpen U ∧ x.val ∈ U ∧ volume (P.carrier ∩ U) = 0 := by
    obtain ⟨U, hU, hxU, n, u, v, hh⟩ := hp x x.property
    refine ⟨U, hU, hxU, measure_mono_null ?_ (measure_iUnion_null_iff.mpr
      (fun i => volume_segment_zero (u i) (v i)))⟩
    exact fun y hy => mem_iUnion.mpr ((hh y hy.2).mp hy.1)
  choose U hU hUx hz using hn
  have hcover : P.carrier \ E ⊆ ⋃ x : X, U x := fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hUx _⟩
  have hL : IsLindelof (P.carrier \ E) := HereditarilyLindelofSpace.isLindelof _
  obtain ⟨I, hIc, hI⟩ := hL.elim_countable_subcover U hU hcover
  letI : Countable I := hIc.to_subtype
  have hsub : P.carrier \ E ⊆ ⋃ i : I, P.carrier ∩ U i.val := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hI hx)
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, hx.1, hxi⟩
  exact measure_mono_null hsub (measure_iUnion_null_iff.mpr fun i => hz i.val)

/-- The stage invariant for the permanent positive-volume set. -/
structure Admissible (E : Set Space) (P : EmbeddedCircle) : Prop where
  tame : IsTame P
  contains : E ⊆ P.carrier
  dense : P.carrier ⊆ closure (P.carrier \ E)
  polygonal : ∀ x ∈ P.carrier \ E, LocallyPolygonalAt P x

theorem Admissible.move {E : Set Space} {P : EmbeddedCircle} (hp : Admissible E P)
    (h : Space ≃ₜ Space) (C : Blocking.AffineCover h) (hE : EqOn h id E) :
    Admissible E (P.move h) := by
  have himage : h '' E = E := by
    rw [image_congr hE, image_id]
  have hd : (P.move h).carrier \ E = h '' (P.carrier \ E) := by
    rw [Set.image_diff h.injective, himage, EmbeddedCircle.carrier_move]
  refine ⟨hp.tame.move h, ?_, ?_, ?_⟩
  · rw [EmbeddedCircle.carrier_move, ← himage]
    exact image_mono hp.contains
  · rw [hd, ← h.image_closure, EmbeddedCircle.carrier_move]
    exact image_mono hp.dense
  · intro x hx
    rw [hd] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact (hp.polygonal y hy).move h C

theorem Admissible.volume_eq {E : Set Space} {P : EmbeddedCircle} (hp : Admissible E P)
    (hE : MeasurableSet E) : volume P.carrier = volume E := by
  rw [← diff_union_of_subset hp.contains, measure_union disjoint_sdiff_left hE,
    volume_diff_eq_zero_of_locallyPolygonal hp.polygonal, zero_add]

end
end CookBorromean
