module

public import CookBorromean.BlockingSlabs

@[expose] public section

set_option backward.isDefEq.respectTransparency false


/-! Paths with uniform thin-slab bounds are sufficient for the nested boxes. -/

open Set MeasureTheory
open scoped ENNReal

namespace CookBorromean.Blocking

noncomputable section

def TestFamily.carriers {P : EmbeddedCircle} {b : ℝ} (F : TestFamily P b) : Set (Set Space) :=
  (fun f : Pose P => range f) '' F.poses

structure BoxCoordinates where
  chart : Space ≃ₜ Space
  lip : LipschitzWith 2 chart
  inverseLip : LipschitzWith 2 chart.symm
  approximate : ∀ η > 0, ∃ G : Space ≃ₜ Space, LipschitzWith 2 G ∧ LipschitzWith 2 G.symm ∧
    Nonempty (AffineCover G) ∧ Nonempty (AffineCover G.symm) ∧
    (∀ x, dist (G x) (chart x) < η) ∧ ∀ y, dist (G.symm y) (chart.symm y) < 2 * η

structure BoxSamples (P : EmbeddedCircle) (b : ℝ) (tests : Set (Set Space)) where
  coords : BoxCoordinates
  Sample : Type
  segments : Finset Sample
  path : tests → Sample → unitInterval → Space
  path_mem : ∀ f s t, path f s t ∈ f.val
  radius : ℝ
  bounded : ∀ f s t, ‖path f s t‖ ≤ radius
  margin : ℝ
  margin_pos : 0 < margin
  margin_small : margin < b / 4
  covers : ∀ f, ∃ s ∈ segments, ∀ t, Metric.infDist (path f s t) P.carrier ∈
    Icc margin (3 * b / 2 - margin)
  wall_width : ∀ (walls : Finset (Fin 3 × ℝ)) η, 0 < η →
    ∃ r > 0, ∀ f s, s ∈ segments →
      volume {t : unitInterval | ∃ w ∈ walls, |coords.chart (path f s t) w.1 - w.2| < r} ≤
        ENNReal.ofReal η

def BoxSamples.sample {P : EmbeddedCircle} {b : ℝ} {tests : Set (Set Space)}
    (D : BoxSamples P b tests) (f : tests) (s : D.Sample) (t : unitInterval) : Space :=
  D.coords.chart (D.path f s t)

theorem exists_boxSamples_of_segments {P : EmbeddedCircle} {b : ℝ} (F : TestFamily P b)
    (hP : HasLocalSegments P) (hb : 0 < b) : Nonempty (BoxSamples P b F.carriers) := by
  obtain ⟨R, hR, hBound⟩ := F.exists_bound
  obtain ⟨A⟩ := exists_annulus_samples F hP hb
  have hpose (f : F.carriers) : ∃ g ∈ F.poses, range g = f.val := f.property
  choose pose hpose hrange using hpose
  refine ⟨{
    coords := ⟨coordinates hR, coordinates_lip hR, coordinates_symm_lip hR,
      fun _ hη => exists_affine_approximation hR hη⟩
    Sample := StraightSegment P
    segments := A.segments
    path := fun f s t => pose f (s.param t)
    path_mem := fun f s t => hrange f ▸ mem_range_self (s.param t)
    radius := R
    bounded := fun f s t => hBound _ (hpose f) (s.param t)
    margin := A.margin
    margin_pos := A.margin_pos
    margin_small := A.margin_small
    covers := fun f => A.covers _ (hpose f)
    wall_width := ?_ }⟩
  intro walls η hη
  obtain ⟨r, hr, hw⟩ := exists_uniform_wall_width F hR hBound A.segments walls hη
  exact ⟨r, hr, fun f s hs => hw _ (hpose f) s hs⟩

end
end CookBorromean.Blocking
