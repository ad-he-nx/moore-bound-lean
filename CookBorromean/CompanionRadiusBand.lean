module

public import CookBorromean.Round7
public import CookBorromean.CompanionRegularity

@[expose] public section

set_option backward.isDefEq.respectTransparency false


/-! Proposition 6 for carriers with the incidence property of Theorem 2. -/

open Set MeasureTheory
open scoped MeasureTheory ENNReal

namespace CookBorromean

theorem proposition6_radius_band {ι : Type*} (F : CompanionFamily ι)
    (hBand : F.radii.Nonempty) (P K : EmbeddedCircle) {b : ℝ} (hb : 0 < b)
    (hHit : ∀ C ∈ F.carriers, minSeparation P.carrier C ≤ b → (K.carrier ∩ C).Nonempty) :
    0 < μH[2] K.carrier ∧ eVariationOn (Blocking.angleCurve K) (Icc (-Real.pi) Real.pi) = ∞ := by
  obtain ⟨r, hr⟩ := hBand
  have hpos := F.pos_radii r hr
  obtain ⟨p, hp⟩ := P.nonempty_carrier
  have hnonempty : (roundCircle 0 r).Nonempty := by
    rw [← range_roundParam 0 hpos]
    exact range_nonempty _
  obtain ⟨q, hq⟩ := hnonempty
  have hDiff : Metric.ball (p - q) b ⊆
      CompanionRegularity.difference K.carrier (roundCircle 0 r) := by
    intro v hv
    let g := IsometryEquiv.addRight v
    have hC : g '' roundCircle 0 r ∈ F.carriers := F.round_mem hr g
    have hd : dist p (g q) = dist v (p - q) := by
      rw [dist_eq_norm, dist_comm v, dist_eq_norm]
      congr 1
      change p - (q + v) = p - q - v
      abel
    have hnear := (minSeparation_le_dist hp (mem_image_of_mem g hq)).trans
      (hd ▸ (Metric.mem_ball.mp hv).le)
    obtain ⟨x, hx, y, hy, he⟩ := hHit _ hC hnear
    refine ⟨x, hx, y, hy, ?_⟩
    change y + v = x at he
    rw [← he]
    abel
  have hHaus := CompanionRegularity.hausdorff_two_pos_of_difference hpos hb hDiff
  refine ⟨hHaus, by_contra fun hfin => ?_⟩
  have h0 := CompanionRegularity.hausdorff_two_zero_of_variation
    (Blocking.continuous_angleCurve K).continuousOn (by linarith [Real.pi_pos]) hfin
  rw [Blocking.range_angleCurve K] at h0
  exact hHaus.ne' h0

end CookBorromean
