module

public import CookBorromean.Detour

@[expose] public section

set_option backward.privateInPublic true
set_option backward.isDefEq.respectTransparency false


/-!
# Affine pieces of the local detour

An explicit finite cover of the ambient space by closed affine halfspaces and
affine formulas. Restricting these pieces to the box gives the chart detour.
-/

namespace CookBorromean.Detour

noncomputable section

/-- The interpolation band, maximizing transverse coordinate, and minimizing fiber branch. -/
abbrev PieceIndex := Fin 3 × Fin 4 × Bool

abbrev Halfspace := (Space →ᵃ[ℝ] ℝ) × (Space →ᵃ[ℝ] ℝ)

private def coordinateAffine (i : Fin 3) : Space →ᵃ[ℝ] ℝ :=
  (EuclideanSpace.projₗ i).toAffineMap

private def constantAffine (c : ℝ) : Space →ᵃ[ℝ] ℝ := AffineMap.const ℝ Space c

private def band (i : Fin 3) : List Halfspace :=
  ![[(coordinateAffine 0, constantAffine 0)],
    [(constantAffine 0, coordinateAffine 0), (coordinateAffine 0, constantAffine 1)],
    [(constantAffine 1, coordinateAffine 0)]] i

private def signedCoordinate (j : Fin 4) : Space →ₗ[ℝ] ℝ :=
  ![EuclideanSpace.projₗ 1, -EuclideanSpace.projₗ 1,
    EuclideanSpace.projₗ 2, -EuclideanSpace.projₗ 2] j

private def slope (δ : ℝ) (i : Fin 3) : ℝ := ![1 - δ, δ, 2] i

private def offset (δ : ℝ) (i : Fin 3) : ℝ := ![-δ, -δ, -2] i

private def displaced (δ : ℝ) (i : Fin 3) (j : Fin 4) : Space →ᵃ[ℝ] ℝ :=
  (slope δ i • EuclideanSpace.projₗ 0 + (2 : ℝ) • signedCoordinate j).toAffineMap +
    constantAffine (offset δ i)

private theorem displaced_apply (δ : ℝ) (i : Fin 3) (j : Fin 4) (p : Space) :
    displaced δ i j p = slope δ i * p 0 + 2 * signedCoordinate j p + offset δ i := rfl

private def satisfies (p : Space) (hs : List Halfspace) : Prop :=
  ∀ h ∈ hs, h.1 p ≤ h.2 p

/-- The halfspaces cutting out an affine piece of the detour. -/
def pieceConstraints (δ : ℝ) (k : PieceIndex) : List Halfspace :=
  band k.1 ++ List.ofFn (fun j : Fin 4 =>
    ((signedCoordinate j).toAffineMap, (signedCoordinate k.2.1).toAffineMap)) ++
    [if k.2.2 then (coordinateAffine 0, displaced δ k.1 k.2.1)
      else (displaced δ k.1 k.2.1, coordinateAffine 0)]

def pieceRegion (δ : ℝ) (k : PieceIndex) : Set Space :=
  {p | satisfies p (pieceConstraints δ k)}

private def assemble : (ℝ × ℝ × ℝ) →ₗ[ℝ] Space where
  toFun p := point p.1 p.2.1 p.2.2
  map_add' p q := by apply point_ext <;> rfl
  map_smul' a p := by apply point_ext <;> rfl

/-- The affine formula used on a piece. -/
def affinePiece (δ : ℝ) (k : PieceIndex) : Space →ᵃ[ℝ] Space :=
  assemble.toAffineMap.comp
    ((if k.2.2 then coordinateAffine 0 else displaced δ k.1 k.2.1).prod
      ((coordinateAffine 1).prod (coordinateAffine 2)))

private theorem mem_pieceRegion {δ : ℝ} {i : Fin 3} {j : Fin 4} {b : Bool} {p : Space} :
    p ∈ pieceRegion δ (i, j, b) ↔
      satisfies p (band i) ∧ (∀ j', signedCoordinate j' p ≤ signedCoordinate j p) ∧
        (if b then p 0 ≤ displaced δ i j p else displaced δ i j p ≤ p 0) := by
  unfold pieceRegion pieceConstraints satisfies
  simp only [Set.mem_setOf_eq, List.mem_append, List.mem_ofFn, List.mem_singleton]
  cases b <;> constructor
  all_goals
    first
    | intro h
      exact ⟨fun q hq => h q (Or.inl (Or.inl hq)),
        fun j' => h _ (Or.inl (Or.inr ⟨j', rfl⟩)), h _ (Or.inr rfl)⟩
    | rintro ⟨hband, htrans, hmin⟩ q ((h | ⟨j', rfl⟩) | rfl)
      · exact hband q h
      · exact htrans j'
      · exact hmin

private theorem exists_band (p : Space) : ∃ i, satisfies p (band i) := by
  rcases le_or_gt (p 0) 0 with h | h
  · exact ⟨0, by simpa [satisfies, band, coordinateAffine, constantAffine] using h⟩
  rcases le_or_gt (p 0) 1 with h' | h'
  · exact ⟨1, by simpa [satisfies, band, coordinateAffine, constantAffine] using And.intro h.le h'⟩
  · refine ⟨2, ?_⟩
    change satisfies p [(constantAffine 1, coordinateAffine 0)]
    simpa [satisfies, coordinateAffine, constantAffine] using h'.le

private theorem interpolate_eq_on_band (δ : ℝ) (p : Space) {i : Fin 3}
    (hi : satisfies p (band i)) : interpolate δ (p 0) = slope δ i * p 0 + offset δ i := by
  fin_cases i
  · have h : p 0 ≤ 0 := hi (coordinateAffine 0, constantAffine 0) (by simp [band])
    change interpolate δ (p 0) = (1 - δ) * p 0 + -δ
    rw [interpolate_left δ h]
    ring
  · have h₀ : 0 ≤ p 0 := hi (constantAffine 0, coordinateAffine 0) (by simp [band])
    have h₁ : p 0 ≤ 1 := hi (coordinateAffine 0, constantAffine 1) (by simp [band])
    change interpolate δ (p 0) = δ * p 0 + -δ
    rw [interpolate_middle δ h₀ h₁]
    ring
  · have h : 1 ≤ p 0 := hi (constantAffine 1, coordinateAffine 0) (by
      change (constantAffine 1, coordinateAffine 0) ∈ [(constantAffine 1, coordinateAffine 0)]
      simp)
    change interpolate δ (p 0) = 2 * p 0 + -2
    rw [interpolate_right δ h]
    ring

private theorem signedCoordinate_le (p : Space) (j : Fin 4) :
    signedCoordinate j p ≤ max |p 1| |p 2| := by
  fin_cases j
  · exact (le_abs_self (p 1)).trans (le_max_left _ _)
  · exact (neg_le_abs (p 1)).trans (le_max_left _ _)
  · exact (le_abs_self (p 2)).trans (le_max_right _ _)
  · exact (neg_le_abs (p 2)).trans (le_max_right _ _)

private theorem exists_signedCoordinate (p : Space) :
    ∃ j, signedCoordinate j p = max |p 1| |p 2| := by
  rcases le_or_gt |p 1| |p 2| with h | h
  · rw [max_eq_right h]
    rcases le_or_gt 0 (p 2) with h' | h'
    · exact ⟨2, (abs_of_nonneg h').symm⟩
    · exact ⟨3, (abs_of_neg h').symm⟩
  · rw [max_eq_left h.le]
    rcases le_or_gt 0 (p 1) with h' | h'
    · exact ⟨0, (abs_of_nonneg h').symm⟩
    · exact ⟨1, (abs_of_neg h').symm⟩

/-- The 24 closed polyhedral regions cover the chart and all of ambient space. -/
theorem exists_pieceRegion (δ : ℝ) (p : Space) : ∃ k, p ∈ pieceRegion δ k := by
  obtain ⟨i, hi⟩ := exists_band p
  obtain ⟨j, hj⟩ := exists_signedCoordinate p
  have hj' (j' : Fin 4) : signedCoordinate j' p ≤ signedCoordinate j p :=
    hj ▸ signedCoordinate_le p j'
  rcases le_total (p 0) (displaced δ i j p) with h | h
  · exact ⟨(i, j, true), mem_pieceRegion.mpr ⟨hi, hj', h⟩⟩
  · exact ⟨(i, j, false), mem_pieceRegion.mpr ⟨hi, hj', h⟩⟩

/-- The detour agrees with an affine map throughout every piece of its finite cover. -/
theorem map_eq_affinePiece (δ : ℝ) (k : PieceIndex) :
    Set.EqOn (map δ) (affinePiece δ k) (pieceRegion δ k) := by
  rcases k with ⟨i, j, b⟩
  intro p hp
  obtain ⟨hi, hj, hb⟩ := mem_pieceRegion.mp hp
  obtain ⟨j', hj'⟩ := exists_signedCoordinate p
  have hmax : signedCoordinate j p = max |p 1| |p 2| :=
    le_antisymm (signedCoordinate_le p j) (hj' ▸ hj j')
  have hdisp : interpolate δ (p 0) + 2 * max |p 1| |p 2| = displaced δ i j p := by
    rw [interpolate_eq_on_band δ p hi, ← hmax, displaced_apply]
    ring
  change point (min (p 0) (interpolate δ (p 0) + 2 * max |p 1| |p 2|)) (p 1) (p 2) =
    point ((if b then coordinateAffine 0 else displaced δ i j) p) (p 1) (p 2)
  rw [hdisp]
  cases b
  · exact congrArg (fun x => point x (p 1) (p 2)) (min_eq_right hb)
  · exact congrArg (fun x => point x (p 1) (p 2)) (min_eq_left hb)

private theorem slope_pos {δ : ℝ} (hδ : 0 < δ) (hhalf : δ ≤ 1 / 2) (i : Fin 3) :
    0 < slope δ i := by
  fin_cases i
  · change 0 < 1 - δ
    linarith
  · exact hδ
  · change (0 : ℝ) < 2
    norm_num

private theorem signedCoordinate_eq (j : Fin 4) {p q : Space}
    (hy : p 1 = q 1) (hz : p 2 = q 2) : signedCoordinate j p = signedCoordinate j q := by
  fin_cases j
  · exact hy
  · exact congrArg Neg.neg hy
  · exact hz
  · exact congrArg Neg.neg hz

/-- Every affine piece is invertible at positive thickness. -/
theorem affinePiece_bijective {δ : ℝ} (hδ : 0 < δ) (hhalf : δ ≤ 1 / 2) (k : PieceIndex) :
    Function.Bijective (affinePiece δ k) := by
  rcases k with ⟨i, j, b⟩
  cases b
  · change Function.Bijective (fun p : Space => point (displaced δ i j p) (p 1) (p 2))
    have hs := (slope_pos hδ hhalf i).ne'
    constructor
    · intro p q h
      have hy : p 1 = q 1 := by simpa using congrArg (fun v : Space => v 1) h
      have hz : p 2 = q 2 := by simpa using congrArg (fun v : Space => v 2) h
      have hd : displaced δ i j p = displaced δ i j q := by
        simpa using congrArg (fun v : Space => v 0) h
      rw [displaced_apply, displaced_apply, signedCoordinate_eq j hy hz] at hd
      have hx : slope δ i * (p 0 - q 0) = 0 := by linarith only [hd]
      exact point_ext (sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left hs)) hy hz
    · intro p
      let x := (p 0 - 2 * signedCoordinate j p - offset δ i) / slope δ i
      let q := point x (p 1) (p 2)
      have hy : q 1 = p 1 := point_y _ _ _
      have hz : q 2 = p 2 := point_z _ _ _
      refine ⟨q, point_ext ?_ (by simpa only [point_y] using hy)
        (by simpa only [point_z] using hz)⟩
      change displaced δ i j q = p 0
      rw [displaced_apply, signedCoordinate_eq j hy hz]
      change slope δ i * x + 2 * signedCoordinate j p + offset δ i = p 0
      dsimp [x]
      field_simp [hs]
      ring
  · change Function.Bijective (fun p : Space => point (p 0) (p 1) (p 2))
    simpa only [point_coordinates] using! (Function.bijective_id : Function.Bijective (id : Space → Space))

def affinePieceEquiv {δ : ℝ} (hδ : 0 < δ) (hhalf : δ ≤ 1 / 2) (k : PieceIndex) :
    Space ≃ᵃ[ℝ] Space :=
  AffineEquiv.ofBijective (affinePiece_bijective hδ hhalf k)

/-- The inverse chart map is affine on the image of each piece restricted to the box. -/
theorem homeomorph_symm_eq_on_pieceImage {δ : ℝ} (hδ : 0 < δ) (hhalf : δ ≤ 1 / 2)
    (k : PieceIndex) :
    Set.EqOn (fun p : box => ((homeomorph hδ hhalf).symm p).val)
      (fun p : box => (affinePieceEquiv hδ hhalf k).symm p.val)
      {p | p.val ∈ affinePiece δ k '' (pieceRegion δ k ∩ box)} := by
  intro p hp
  obtain ⟨x, hx, he⟩ := hp
  let q : box := ⟨x, hx.2⟩
  have hq : homeomorph hδ hhalf q = p :=
    Subtype.ext ((map_eq_affinePiece δ k hx.1).trans he)
  change ((homeomorph hδ hhalf).symm p).val = (affinePieceEquiv hδ hhalf k).symm p.val
  rw [← hq, Homeomorph.symm_apply_apply]
  change x = (affinePieceEquiv hδ hhalf k).symm (map δ x)
  rw [map_eq_affinePiece δ k hx.1]
  exact ((affinePieceEquiv hδ hhalf k).symm_apply_apply x).symm

/-- The affine images of the chart pieces cover the box for the inverse map. -/
theorem exists_pieceImage {δ : ℝ} (hδ : 0 < δ) (hhalf : δ ≤ 1 / 2) (p : box) :
    ∃ k, p.val ∈ affinePiece δ k '' (pieceRegion δ k ∩ box) := by
  let q := (homeomorph hδ hhalf).symm p
  obtain ⟨k, hk⟩ := exists_pieceRegion δ q.val
  refine ⟨k, q.val, ⟨hk, q.property⟩, ?_⟩
  have hq : homeomorph hδ hhalf q = p := (homeomorph hδ hhalf).apply_symm_apply p
  exact (map_eq_affinePiece δ k hk).symm.trans (congrArg Subtype.val hq)

end

end CookBorromean.Detour
