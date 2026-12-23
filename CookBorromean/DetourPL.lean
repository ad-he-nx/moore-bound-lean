module

public import CookBorromean.AmbientDetour
public import CookBorromean.AmbientPatch

@[expose] public section

set_option backward.privateInPublic true
set_option backward.isDefEq.respectTransparency false


open Set

namespace CookBorromean.Detour

noncomputable section

private abbrev Side := Fin 3 × Bool
private abbrev Face (δ : ℝ) := Side ⊕ (Σ k : PieceIndex, Fin (pieceConstraints δ k).length)

private def upperBound (i : Fin 3) : ℝ := if i = 0 then 2 else 1

private def coordinate (i : Fin 3) : Space →ᵃ[ℝ] ℝ :=
  (EuclideanSpace.projₗ i).toAffineMap

private def innerFace : Side → Halfspace
  | (i, true) => (coordinate i, AffineMap.const ℝ Space (upperBound i))
  | (i, false) => (AffineMap.const ℝ Space (-1), coordinate i)

private theorem mem_box_iff (p : Space) :
    p ∈ box ↔ ∀ s, (innerFace s).1 p ≤ (innerFace s).2 p := by
  constructor
  · intro hp
    rcases hp with ⟨hx, hy, hz⟩
    rintro ⟨i, b⟩
    fin_cases i <;> cases b <;> first
      | exact hx.1
      | exact hx.2
      | exact hy.1
      | exact hy.2
      | exact hz.1
      | exact hz.2
  · intro h
    exact ⟨⟨h (0, false), h (0, true)⟩, ⟨h (1, false), h (1, true)⟩,
      ⟨h (2, false), h (2, true)⟩⟩

private theorem ambientMap_eq_on_outerFace {δ : ℝ} (hδ : 0 ≤ δ) (hhalf : δ ≤ 1 / 2)
    (s : Side) (p : Space) (hs : (innerFace s).2 p ≤ (innerFace s).1 p) :
    ambientMap δ p = p := by
  by_cases hp : p ∈ box
  · rw [ambientMap_of_mem δ hp]
    have he := le_antisymm ((mem_box_iff p).mp hp s) hs
    have hx : p 0 = -1 ∨ p 0 = 2 ∨ 1 ≤ max |p 1| |p 2| := by
      obtain ⟨i, b⟩ := s
      fin_cases i <;> cases b
      · exact Or.inl he.symm
      · exact Or.inr (Or.inl he)
      · have h : p 1 = -1 := he.symm
        exact Or.inr (Or.inr (by simp [h]))
      · have h : p 1 = 1 := he
        exact Or.inr (Or.inr (by simp [h]))
      · have h : p 2 = -1 := he.symm
        exact Or.inr (Or.inr (by simp [h]))
      · have h : p 2 = 1 := he
        exact Or.inr (Or.inr (by simp [h]))
    suffices h : fiber δ (p 1) (p 2) (p 0) = p 0 by simp [map, h]
    rcases hx with hl | hu | ht
    · simp [hl]
    · simp [hu]
    · exact min_eq_left (by linarith [(interpolate_displacement hδ hhalf hp.1).2])
  · exact ambientMap_of_not_mem δ hp

private def trivialFace : Halfspace :=
  (AffineMap.const ℝ Space 0, AffineMap.const ℝ Space 0)

private def constraint (δ : ℝ) : PieceIndex ⊕ Side → Face δ → Halfspace
  | .inl _, .inl s => innerFace s
  | .inl k, .inr ⟨j, h⟩ => if k = j then (pieceConstraints δ j).get h else trivialFace
  | .inr s, .inl t => if s = t then ((innerFace t).2, (innerFace t).1) else trivialFace
  | .inr _, .inr _ => trivialFace

/-- The extended detour is affine on closed polyhedra covering all of space. -/
def ambientAffineCover {δ : ℝ} (hδ : 0 < δ) (hhalf : δ ≤ 1 / 2) :
    Blocking.AffineCover (ambient hδ hhalf) where
  Piece := PieceIndex ⊕ Side
  finitePieces := inferInstance
  Face := Face δ
  finiteFaces := inferInstance
  lower k h := (constraint δ k h).1
  upper k h := (constraint δ k h).2
  formula := Sum.elim (affinePieceEquiv hδ hhalf) (fun _ => AffineEquiv.refl ℝ Space)
  covers p := by
    by_cases hp : p ∈ box
    · obtain ⟨k, hk⟩ := exists_pieceRegion δ p
      refine ⟨.inl k, ?_⟩
      rintro (s | ⟨j, h⟩)
      · exact (mem_box_iff p).mp hp s
      · by_cases he : k = j
        · subst j
          simpa only [constraint, if_pos rfl] using! hk _ (List.get_mem _ _)
        · simp [constraint, he, trivialFace]
    · obtain ⟨s, hs⟩ := not_forall.mp (mt (mem_box_iff p).mpr hp)
      refine ⟨.inr s, ?_⟩
      rintro (t | q)
      · by_cases he : s = t
        · subst t
          simpa only [constraint, if_pos rfl] using! (lt_of_not_ge hs).le
        · simp [constraint, he, trivialFace]
      · exact le_rfl
  agrees k p h := by
    rcases k with k | s
    · have hp : p ∈ box := (mem_box_iff p).mpr (fun s => h (.inl s))
      have hk : p ∈ pieceRegion δ k := by
        intro q hq
        obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hq
        simpa only [constraint, if_pos rfl] using! h (.inr ⟨k, i⟩)
      rw [ambient_apply, ambientMap_of_mem δ hp]
      exact map_eq_affinePiece δ k hk
    · exact ambientMap_eq_on_outerFace hδ.le hhalf s p
        (by simpa only [constraint, if_pos rfl] using! h (.inl s))

end
end CookBorromean.Detour
