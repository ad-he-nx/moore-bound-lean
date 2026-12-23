module

public import CookBorromean.CubeTopology
public import CookBorromean.AttachmentStub
public import Mathlib.Analysis.Convex.Topology

@[expose] public section

set_option backward.isDefEq.respectTransparency false


open Set

namespace CookBorromean

noncomputable section

/-- The stage curve agrees locally with a finite union of straight segments. -/
def LocallyPolygonalAt (P : EmbeddedCircle) (p : Space) : Prop :=
  ∃ O : Set Space, IsOpen O ∧ p ∈ O ∧ ∃ n : ℕ, ∃ u v : Fin n → Space,
    ∀ x ∈ O, x ∈ P.carrier ↔ ∃ i, x ∈ segment ℝ (u i) (v i)

private theorem carrier_inter_open_infinite (P : EmbeddedCircle) {O : Set Space}
    (ho : IsOpen O) (hne : (O ∩ P.carrier).Nonempty) : (O ∩ P.carrier).Infinite := by
  intro hf
  obtain ⟨p, hpO, hpP⟩ := hne
  let W := O \ ((O ∩ P.carrier) \ {p})
  have hW : IsOpen W := ho.sdiff (hf.subset diff_subset).isClosed
  have hpW : p ∈ W := ⟨hpO, fun h => h.2 (mem_singleton _)⟩
  obtain ⟨t, ht⟩ := hpP
  obtain ⟨s, hs⟩ : ∃ s : Circle, s ≠ t := by
    by_cases h : t = 1
    · exact ⟨Circle.exp Real.pi, by simpa only [h] using Circle.exp_pi_ne_one⟩
    · exact ⟨1, Ne.symm h⟩
  let q := P.toLoop s
  have hqp : q ≠ p := fun h => hs (P.isEmbedding.injective (h.trans ht.symm))
  have hs : P.carrier ⊆ W ∪ ({p} : Set Space)ᶜ := by
    intro x hx
    by_cases he : x = p
    · exact Or.inl (he.symm ▸ hpW)
    · exact Or.inr he
  have hh := Blocking.preconnected_carrier P W ({p} : Set Space)ᶜ hW isClosed_singleton.isOpen_compl
    hs ⟨p, ⟨t, ht⟩, hpW⟩ ⟨q, mem_range_self s, hqp⟩
  obtain ⟨x, hxP, hxW, hxp⟩ := hh
  exact hxW.2 ⟨⟨hxW.1, hxP⟩, hxp⟩

private theorem transverse_inter_subsingleton {a b : Space}
    (hab : ¬ segment ℝ a b ⊆ transverseLine) :
    (transverseLine ∩ segment ℝ a b).Subsingleton := by
  intro x hx y hy
  obtain ⟨hxL, hxS⟩ := hx
  obtain ⟨hyL, hyS⟩ := hy
  rw [segment_eq_image_lineMap] at hxS hyS
  obtain ⟨t, _, rfl⟩ := hxS
  obtain ⟨s, _, rfl⟩ := hyS
  by_cases hts : t = s
  · rw [hts]
  · exfalso
    apply hab
    intro z hz
    rw [segment_eq_image_lineMap] at hz
    obtain ⟨r, _, rfl⟩ := hz
    have hcoord (i : Fin 3) (ht : AffineMap.lineMap a b t i = 0)
        (hs : AffineMap.lineMap a b s i = 0) : AffineMap.lineMap a b r i = 0 := by
      rw [AffineMap.lineMap_apply_module'] at ht hs ⊢
      change t * (b i - a i) + a i = 0 at ht
      change s * (b i - a i) + a i = 0 at hs
      change r * (b i - a i) + a i = 0
      have hm : (t - s) * (b i - a i) = 0 := by linarith only [ht, hs, sub_mul t s (b i - a i)]
      have hzero := (mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr hts)
      rw [hzero, mul_zero, zero_add] at ht ⊢
      exact ht
    exact ⟨hcoord 0 hxL.1 hyL.1, hcoord 2 hxL.2 hyL.2⟩

private theorem segment_closed (a b : Space) : IsClosed (segment ℝ a b) := by
  rw [← Path.range_segment]
  exact (isCompact_range (Path.segment a b).continuous).isClosed

/-- Every relatively open patch on which the curve is polygonal contains
a point where the curve agrees with a single straight line. -/
theorem exists_regularPoint_of_polygonal {P : EmbeddedCircle} {O : Set Space}
    (hO : IsOpen O) (hOP : (O ∩ P.carrier).Nonempty)
    {n : ℕ} (u v : Fin n → Space)
    (hpoly : ∀ x ∈ O, x ∈ P.carrier ↔ ∃ i, x ∈ segment ℝ (u i) (v i)) :
    ∃ x ∈ O ∩ P.carrier, RegularPoint P x := by
  classical
  obtain ⟨y, hy, hyu⟩ := ((carrier_inter_open_infinite P hO hOP).diff (finite_range u)).nonempty
  obtain ⟨i, hi⟩ := (hpoly y hy.1).mp hy.2
  have huv : u i ≠ v i := by
    intro he
    rw [← he, segment_same] at hi
    exact hyu ⟨i, (mem_singleton_iff.mp hi).symm⟩
  obtain ⟨B, hB⟩ := exists_linear_axis (v i - u i) (sub_ne_zero.mpr huv.symm) 1
  let e := B.toAffineEquiv.trans (AffineEquiv.constVAdd ℝ Space (u i))
  let g : ℝ → Space := fun t => point 0 t 0
  have hg (t : ℝ) : e (g t) = AffineMap.lineMap (u i) (v i) t := by
    have hcoord : g t = t • EuclideanSpace.single 1 1 := by apply point_ext <;> simp [g]
    change u i + B (g t) = _
    rw [hcoord, B.map_smul, hB, AffineMap.lineMap_apply_module']
    exact add_comm _ _
  let S (j : Fin n) := segment ℝ (e.symm (u j)) (e.symm (v j))
  have hS (j : Fin n) (x : Space) : x ∈ S j ↔ e x ∈ segment ℝ (u j) (v j) := by
    have hh := image_segment (𝕜 := ℝ) e.symm.toAffineMap (u j) (v j)
    change e.symm '' segment ℝ (u j) (v j) = S j at hh
    rw [← hh]
    constructor
    · rintro ⟨z, hz, rfl⟩
      rwa [e.apply_symm_apply]
    · intro h
      exact ⟨e x, h, e.symm_apply_apply x⟩
  let Bad := ⋃ j : {j // ¬ S j ⊆ transverseLine}, S j.val
  have hBad : IsClosed Bad := isClosed_iUnion_of_finite fun _ => segment_closed _ _
  have hfBad : (transverseLine ∩ Bad).Finite := by
    have he : transverseLine ∩ Bad = ⋃ j : {j // ¬ S j ⊆ transverseLine}, transverseLine ∩ S j.val := by
      ext x
      constructor
      · rintro ⟨hx, hy⟩
        obtain ⟨j, hj⟩ := mem_iUnion.mp hy
        exact mem_iUnion.mpr ⟨j, hx, hj⟩
      · intro hx
        obtain ⟨j, hj, hk⟩ := mem_iUnion.mp hx
        exact ⟨hj, mem_iUnion.mpr ⟨j, hk⟩⟩
    rw [he]
    exact finite_iUnion fun j => (transverse_inter_subsingleton j.property).finite
  let J : Set ℝ := Ioo 0 1 ∩ (fun t => e (g t)) ⁻¹' O
  have hgcont : Continuous g := continuous_point continuous_const continuous_id continuous_const
  have hOpenJ : IsOpen J := isOpen_Ioo.inter
    (hO.preimage (e.continuous_of_finiteDimensional.comp hgcont))
  have hJ : J.Nonempty := by
    rw [segment_eq_image_lineMap] at hi
    obtain ⟨t, ht, rfl⟩ := hi
    have htcl : t ∈ closure (Ioo (0 : ℝ) 1) := by rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]; exact ht
    obtain ⟨s, hsO, hs⟩ := mem_closure_iff.mp htcl _ (hO.preimage
      (e.continuous_of_finiteDimensional.comp hgcont)) (by
        change e (g t) ∈ O
        rw [hg]
        exact hy.1)
    exact ⟨s, hs, hsO⟩
  have hInf : (g '' J).Infinite := by
    obtain ⟨t, ht⟩ := hJ
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hOpenJ t ht
    have hgb : Function.Injective g := fun a b he => congrArg (fun x : Space => x 1) he
    apply ((Ioo_infinite (show t - r < t + r by linarith)).image hgb.injOn).mono
    apply image_mono
    intro s hs
    apply hsub
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  obtain ⟨z, ⟨t, ht, rfl⟩, hz⟩ := (hInf.diff hfBad).nonempty
  have hgt : g t ∈ transverseLine := by simp [transverseLine, g]
  let D := ((e ⁻¹' O) ∩ (fun x : Space => x 1) ⁻¹' Ioo 0 1) \ Bad
  have hD : IsOpen D := ((hO.preimage e.continuous_of_finiteDimensional).inter
    (isOpen_Ioo.preimage (continuous_coordinate 1))).sdiff hBad
  have hgtD : g t ∈ D := ⟨⟨ht.2, ht.1⟩, fun h => hz ⟨hgt, h⟩⟩
  have hline (x : Space) (hx : x ∈ D) : e x ∈ P.carrier ↔ x ∈ transverseLine := by
    constructor
    · intro h
      obtain ⟨j, hj⟩ := (hpoly _ hx.1.1).mp h
      have hjx := (hS j x).mpr hj
      by_contra hn
      have hns : ¬ S j ⊆ transverseLine := fun he => hn (he hjx)
      exact hx.2 (mem_iUnion.mpr ⟨⟨j, hns⟩, hjx⟩)
    · intro h
      apply (hpoly _ hx.1.1).mpr
      refine ⟨i, ?_⟩
      have he : x = g (x 1) := by apply point_ext <;> simp [g, h.1, h.2]
      rw [congrArg e he, hg, segment_eq_image_lineMap]
      exact ⟨x 1, Ioo_subset_Icc_self hx.1.2, rfl⟩
  refine ⟨e (g t), ⟨ht.2, (hline _ hgtD).mpr hgt⟩, ?_⟩
  let E := (AffineEquiv.constVAdd ℝ Space (g t)).trans e
  let O' := e '' D
  refine ⟨E, O', e.toHomeomorphOfFiniteDimensional.isOpenMap _ hD,
    by change e (g t + 0) = _; rw [add_zero], mem_image_of_mem _ hgtD, ?_⟩
  intro x hx
  change e (g t + x) ∈ e '' D at hx
  change e (g t + x) ∈ P.carrier ↔ x ∈ transverseLine
  rw [hline _ (e.injective.mem_set_image.mp hx)]
  change 0 + x 0 = 0 ∧ 0 + x 2 = 0 ↔ x 0 = 0 ∧ x 2 = 0
  simp

/-- The manuscript's local polygonality and density hypotheses supply the
dense regular attachment points used by the chart construction. -/
theorem attachmentPoints_dense_of_locallyPolygonal {P : EmbeddedCircle} {Z : Set Space}
    (hZ : IsClosed Z) (hdense : P.carrier ⊆ closure (P.carrier \ Z))
    (hpoly : ∀ p ∈ P.carrier \ Z, LocallyPolygonalAt P p) :
    P.carrier ⊆ closure (attachmentPoints P Z) := by
  intro p hp
  refine mem_closure_iff.mpr fun O hO hpO => ?_
  obtain ⟨q, hqO, hq⟩ := mem_closure_iff.mp (hdense hp) O hO hpO
  obtain ⟨U, hU, hqU, n, u, v, hlocal⟩ := hpoly q hq
  let W := (O ∩ U) \ Z
  have hW : IsOpen W := (hO.inter hU).sdiff hZ
  have hqW : q ∈ W := ⟨⟨hqO, hqU⟩, hq.2⟩
  obtain ⟨x, hx, hreg⟩ := exists_regularPoint_of_polygonal hW ⟨q, hqW, hq.1⟩ u v
    (fun x hx => hlocal x hx.1.2)
  exact ⟨x, hx.1.1.1, ⟨hx.2, hx.1.2⟩, hreg⟩

/-- Dense regular attachment points also supply the local segments used by
the collared blocking-set theorem. -/
theorem hasLocalSegments_of_dense_attachmentPoints {P : EmbeddedCircle} {Z : Set Space}
    (hdense : P.carrier ⊆ closure (attachmentPoints P Z)) : Blocking.HasLocalSegments P := by
  intro O hO hOP
  obtain ⟨x, hxO, hxP⟩ := hOP
  obtain ⟨p, hpO, hp⟩ := mem_closure_iff.mp (hdense hxP) O hO hxO
  obtain ⟨e, V, hV, he, hpV, hline⟩ := hp.2
  let f : ℝ →ᵃ[ℝ] Space := e.toAffineMap.comp
    (LinearMap.toSpanSingleton ℝ Space (point 0 1 0)).toAffineMap
  have hf (t : ℝ) : f t = e (point 0 t 0) := by
    change e (t • point 0 1 0) = _
    apply congrArg e
    apply point_ext <;> simp
  have hf0 : f 0 = p := by
    change e ((0 : ℝ) • point 0 1 0) = p
    rw [zero_smul, he]
  have hopen : IsOpen (f ⁻¹' (O ∩ V)) := (hO.inter hV).preimage f.continuous_of_finiteDimensional
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hopen 0 (by
    change f 0 ∈ O ∩ V
    rw [hf0]
    exact ⟨hpO, hpV⟩)
  refine ⟨f 0, f (r / 2), ?_, ?_⟩
  · intro he'
    rw [hf, hf] at he'
    have hh := congrArg (fun x : Space => x 1) (e.injective he')
    simp only [point_y] at hh
    linarith
  · rw [← image_segment, segment_eq_Icc (by positivity : (0 : ℝ) ≤ r / 2)]
    rintro _ ⟨t, ht, rfl⟩
    have ht' : t ∈ Metric.ball (0 : ℝ) r := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      linarith [ht.2]
    have h := hsub ht'
    refine ⟨h.1, ?_⟩
    rw [hf]
    exact (hline _ (hf t ▸ h.2)).mpr (by simp [transverseLine])

end
end CookBorromean
