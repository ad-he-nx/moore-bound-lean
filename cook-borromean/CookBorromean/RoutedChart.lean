module

public import CookBorromean.PathTransport
public import CookBorromean.AttachmentChart
public import CookBorromean.AvoidSegments

@[expose] public section

set_option backward.isDefEq.respectTransparency false


open Set

namespace CookBorromean

noncomputable section

/-- An ambient PL attachment chart with a nondegenerate straight part in the target. -/
structure RoutedChart (P : EmbeddedCircle) (V Q : Set Space) where
  homeo : Space ≃ₜ Space
  affine : Blocking.AffineCover homeo
  uniform : UniformContinuous homeo
  uniformSymm : UniformContinuous homeo.symm
  boxInside : homeo '' Detour.box ⊆ V
  transverse : homeo ⁻¹' P.carrier ∩ Detour.box = Detour.transverseSegment
  start : Space
  finish : Space
  distinct : start ≠ finish
  straightPart : segment ℝ start finish ⊆ interior Q ∩ (homeo '' Detour.detourSegment)

private theorem affine_uniform (e : Space ≃ᵃ[ℝ] Space) : UniformContinuous e := by
  change UniformContinuous (e.toAffineMap : Space → Space)
  rw [e.toAffineMap.decomp]
  exact e.linear.toLinearMap.toContinuousLinearMap.uniformContinuous.add uniformContinuous_const

/-- Route the free end of an affine attachment stub along any path in the
corridor away from the curve. Near its endpoint the route is a translation,
which leaves a straight segment inside the target. -/
theorem exists_routedChart (P : EmbeddedCircle) {V Q : Set Space} (hV : IsOpen V)
    (stub : Space ≃ᵃ[ℝ] Space) (hbox : stub '' Detour.box ⊆ V)
    (hJ : stub ⁻¹' P.carrier ∩ Detour.box = Detour.transverseSegment)
    {s : ℝ} (hs : s ∈ Ioo 0 1) {q : Space} (hq : q ∈ interior Q)
    (path : JoinedIn (V \ P.carrier) (stub (point s 0 0)) q) :
    Nonempty (RoutedChart P V Q) := by
  let a := stub (point s 0 0)
  obtain ⟨T⟩ := SupportedTranslation.exists_transport
    (hV.sdiff P.compact_carrier.isClosed) path
  let H := stub.toHomeomorphOfFiniteDimensional.trans T.homeo
  have hmove : ∀ x, x ∉ V → T.homeo x = x := fun x hx =>
    T.fixes x fun h => hx h.1
  have hP : ∀ x ∈ P.carrier, T.homeo x = x := fun x hx =>
    T.fixes x fun h => h.2 hx
  have hm : MapsTo T.homeo V V := AmbientPatch.homeomorph_mapsTo hmove
  have he (x : Space) : T.homeo x ∈ P.carrier ↔ x ∈ P.carrier := by
    constructor
    · intro hx
      have ht : T.homeo (T.homeo x) = T.homeo x := hP _ hx
      exact (T.homeo.injective ht) ▸ hx
    · intro hx
      rwa [hP x hx]
  let mapAxis (t : ℝ) := stub (point t 0 0)
  have hc : Continuous mapAxis := stub.continuous_of_finiteDimensional.comp
    (continuous_point continuous_id continuous_const continuous_const)
  have hlocal : ∃ d > 0, Icc (s - d) (s + d) ⊆
      Ioo 0 1 ∩ {t | dist (mapAxis t) a < T.radius ∧
        mapAxis t + (q - a) ∈ interior Q} := by
    let O := Ioo (0 : ℝ) 1 ∩ mapAxis ⁻¹' Metric.ball a T.radius ∩
      (fun t => mapAxis t + (q - a)) ⁻¹' interior Q
    have ho : IsOpen O := (isOpen_Ioo.inter (Metric.isOpen_ball.preimage hc)).inter
      (isOpen_interior.preimage (hc.add continuous_const))
    have hso : s ∈ O := by
      change (s ∈ Ioo 0 1 ∧ dist a a < T.radius) ∧ a + (q - a) ∈ interior Q
      have he : a + (q - a) = q := by abel
      exact ⟨⟨hs, by rw [dist_self]; exact T.radius_pos⟩, he.symm ▸ hq⟩
    obtain ⟨d, hd, hdo⟩ := Metric.isOpen_iff.mp ho s hso
    refine ⟨d / 2, half_pos hd, fun t ht => ?_⟩
    have hball : t ∈ Metric.ball s d := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hh := hdo hball
    exact ⟨hh.1.1, hh.1.2, hh.2⟩
  obtain ⟨d, hd, hinterval⟩ := hlocal
  let axisAffine : ℝ →ᵃ[ℝ] Space :=
    stub.toAffineMap.comp ((LinearMap.toSpanSingleton ℝ Space (point 1 0 0)).toAffineMap)
  let translated : ℝ →ᵃ[ℝ] Space := axisAffine + AffineMap.const ℝ ℝ (q - a)
  have haxis (t : ℝ) : translated t = mapAxis t + (q - a) := by
    change stub (t • point 1 0 0) + (q - a) = _
    have hh : t • point 1 0 0 = point t 0 0 := by apply point_ext <;> simp
    rw [hh]
  have htrans (t : ℝ) (ht : t ∈ Icc (s - d) (s + d)) : translated t = H (point t 0 0) :=
    (haxis t).trans (T.translates _ (hinterval ht).2.1.le).symm
  refine ⟨{
    homeo := H
    affine := (show Blocking.AffineCover (stub : Space → Space) from
      { Blocking.AffineCover.identity with formula := fun _ => stub, agrees := fun _ _ _ => rfl }).comp T.affine
    uniform := T.uniform.comp (affine_uniform stub)
    uniformSymm := (affine_uniform stub.symm).comp T.uniformSymm
    boxInside := fun _ ⟨x, hx, e⟩ => e ▸ hm (hbox (mem_image_of_mem _ hx))
    transverse := by
      rw [← hJ]
      ext x
      exact and_congr (he (stub x)) Iff.rfl
    start := translated (s - d)
    finish := translated (s + d)
    distinct := ?_
    straightPart := ?_
  }⟩
  · intro hh
    rw [haxis, haxis, add_left_inj] at hh
    have hp := stub.injective hh
    have he := congrArg (fun x : Space => x 0) hp
    simp only [point_x] at he
    linarith
  · rw [← image_segment, segment_eq_Icc (by linarith : s - d ≤ s + d)]
    rintro _ ⟨t, ht, rfl⟩
    have hti := hinterval ht
    refine ⟨(haxis t).symm ▸ hti.2.2, ⟨point t 0 0, ?_, (htrans t ht).symm⟩⟩
    exact ⟨t, Ioo_subset_Icc_self hti.1, rfl⟩

/-- In a connected corridor, a polygonal representative of the tame curve
supplies the path required for the local attachment construction. -/
theorem exists_routedChart_of_tame (P : EmbeddedCircle) {V Q : Set Space}
    (hV : IsOpen V) (hconn : IsConnected V) (H : Space ≃ₜ Space)
    {ι : Type*} [Finite ι] (u v : ι → Space)
    (hpoly : H '' P.carrier = ⋃ i, segment ℝ (u i) (v i))
    (stub : Space ≃ᵃ[ℝ] Space) (hbox : stub '' Detour.box ⊆ V)
    (hJ : stub ⁻¹' P.carrier ∩ Detour.box = Detour.transverseSegment)
    {s : ℝ} (hs : s ∈ Ioo 0 1) (hs' : stub (point s 0 0) ∉ P.carrier)
    {q : Space} (hq : q ∈ interior Q) (hq' : q ∈ V \ P.carrier) :
    Nonempty (RoutedChart P V Q) := by
  have hsbox : point s 0 0 ∈ Detour.box :=
    AttachmentChart.detour_subset_box ⟨s, Ioo_subset_Icc_self hs, rfl⟩
  exact exists_routedChart P hV stub hbox hJ hs hq
    ((isPathConnected_sdiff_tameCarrier P H u v hpoly hV hconn).joinedIn _
      ⟨hbox (mem_image_of_mem _ hsbox), hs'⟩ _ hq')

end
end CookBorromean
