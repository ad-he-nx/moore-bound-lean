module

public import HalvingLinesRound0
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section

set_option backward.privateInPublic true


namespace HalvingLines

private def interpolate (a b : Point ℝ) (t : ℝ) : Point ℝ :=
  ((1 - t) * a.1 + t * b.1, (1 - t) * a.2 + t * b.2)

private theorem orientation_interpolate (a b c d : Point ℝ) (t : ℝ) :
    orientation a b (interpolate c d t) =
      (1 - t) * orientation a b c + t * orientation a b d := by
  simp only [interpolate, orientation]
  ring

private theorem orientation_on_segment (a b : Point ℝ) (t : ℝ) :
    orientation a b (interpolate a b t) = 0 := by
  simp only [interpolate, orientation]
  ring

/-- The whole affine line through the two endpoints, with an unrestricted parameter. -/
def supportingLine (a b : Point ℝ) : Set (Point ℝ) :=
  {x | ∃ t : ℝ, x = interpolate a b t}

/-- The zero set of the orientation is precisely the supporting line. -/
theorem mem_supportingLine_iff (a b x : Point ℝ) (hab : a ≠ b) :
    x ∈ supportingLine a b ↔ orientation a b x = 0 := by
  constructor
  · rintro ⟨t, rfl⟩
    exact orientation_on_segment a b t
  · intro h
    change ∃ t : ℝ, x = interpolate a b t
    by_cases hx : b.1 = a.1
    · have hy : b.2 - a.2 ≠ 0 := by
        intro heq
        exact hab (Prod.ext hx.symm (sub_eq_zero.mp heq).symm)
      have hx' : x.1 = a.1 := by
        simp [orientation, hx] at h
        exact sub_eq_zero.mp (h.resolve_left hy)
      refine ⟨(x.2 - a.2) / (b.2 - a.2), Prod.ext ?_ ?_⟩
      · simp only [interpolate, hx, hx']
        ring
      · simp only [interpolate]
        field_simp [hy]
        ring
    · have hx' : b.1 - a.1 ≠ 0 := sub_ne_zero.mpr hx
      refine ⟨(x.1 - a.1) / (b.1 - a.1), Prod.ext ?_ ?_⟩
      · simp only [interpolate]
        field_simp [hx']
        ring
      · simp only [interpolate, orientation] at h ⊢
        field_simp [hx']
        linear_combination h

/-- In general position each supporting line has a unique unordered endpoint pair. -/
theorem supportingLine_injOn_edges {n : ℕ} (S : Configuration n) (general : GeneralPosition S) :
    Set.InjOn (fun e : Edge n => supportingLine (S e.1) (S e.2)) (↑(edges n) : Set (Edge n)) := by
  rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd eq
  change supportingLine (S a) (S b) = supportingLine (S c) (S d) at eq
  have hab' : a < b := (Finset.mem_filter.mp hab).2
  have hcd' : c < d := (Finset.mem_filter.mp hcd).2
  have endpoint (k : Fin n) (hk : S k ∈ supportingLine (S c) (S d)) : k = a ∨ k = b := by
    by_contra! h
    apply general.2 a b k hab'.ne h.1.symm h.2.symm
    apply (mem_supportingLine_iff _ _ _ (fun h => hab'.ne (general.1 h))).1
    rw [eq]
    exact hk
  have hc := endpoint c (by
    exact ⟨0, by simp [interpolate]⟩)
  have hd := endpoint d (by
    exact ⟨1, by simp [interpolate]⟩)
  rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;> first | rfl | omega

private theorem opposite_of_affine_zero {u v t : ℝ}
    (hu : u ≠ 0) (hv : v ≠ 0) (ht : 0 < t) (ht' : t < 1)
    (h : (1 - t) * u + t * v = 0) : u * v < 0 := by
  have ht'' : 0 < 1 - t := sub_pos.mpr ht'
  rcases lt_or_gt_of_ne hu with hu' | hu' <;> rcases lt_or_gt_of_ne hv with hv' | hv'
  · have h₁ := mul_neg_of_pos_of_neg ht'' hu'
    have h₂ := mul_neg_of_pos_of_neg ht hv'
    linarith
  · exact mul_neg_of_neg_of_pos hu' hv'
  · exact mul_neg_of_pos_of_neg hu' hv'
  · have h₁ := mul_pos ht'' hu'
    have h₂ := mul_pos ht hv'
    linarith

private theorem interior_ratio {u v : ℝ} (h : u * v < 0) :
    0 < u / (u - v) ∧ u / (u - v) < 1 := by
  rcases mul_neg_iff.mp h with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · have hden : 0 < u - v := by linarith
    exact ⟨div_pos hu hden, (div_lt_iff₀ hden).2 (by linarith)⟩
  · have hden : u - v < 0 := by linarith
    exact ⟨div_pos_of_neg_of_neg hu hden, (div_lt_iff_of_neg hden).2 (by linarith)⟩

/-- For four points with the indicated nonzero orientations, the two open
segments intersect exactly when both pairs of endpoints have opposite signs. -/
theorem openSegmentsIntersect_iff (a b c d : Point ℝ)
    (habc : orientation a b c ≠ 0) (habd : orientation a b d ≠ 0)
    (hcda : orientation c d a ≠ 0) (hcdb : orientation c d b ≠ 0) :
    (∃ x : Point ℝ, InOpenSegment x a b ∧ InOpenSegment x c d) ↔
      orientation a b c * orientation a b d < 0 ∧
        orientation c d a * orientation c d b < 0 := by
  constructor
  · rintro ⟨x, ⟨t, ht₀, ht₁, hxab⟩, ⟨s, hs₀, hs₁, hxcd⟩⟩
    change x = interpolate a b t at hxab
    change x = interpolate c d s at hxcd
    constructor
    · apply opposite_of_affine_zero habc habd hs₀ hs₁
      rw [← orientation_interpolate, ← hxcd, hxab, orientation_on_segment]
    · apply opposite_of_affine_zero hcda hcdb ht₀ ht₁
      rw [← orientation_interpolate, ← hxab, hxcd, orientation_on_segment]
  · rintro ⟨hab, hcd⟩
    let u := orientation c d a
    let v := orientation c d b
    let w := orientation a b c
    let z := orientation a b d
    have hden : u - v ≠ 0 := by
      intro h
      have huv : u = v := sub_eq_zero.mp h
      change u * v < 0 at hcd
      rw [← huv] at hcd
      exact (not_lt_of_ge (mul_self_nonneg u)) hcd
    have hden' : w - z = -(u - v) := by
      dsimp [u, v, w, z, orientation]
      ring
    have ht := interior_ratio hcd
    have hs := interior_ratio hab
    refine ⟨interpolate a b (u / (u - v)), ⟨_, ht.1, ht.2, rfl⟩, ⟨_, hs.1, hs.2, ?_⟩⟩
    change interpolate a b (u / (u - v)) = interpolate c d (w / (w - z))
    rw [hden']
    apply Prod.ext <;> simp only [interpolate] <;> field_simp [hden] <;>
      dsimp [u, v, w, orientation] <;> ring

end HalvingLines
