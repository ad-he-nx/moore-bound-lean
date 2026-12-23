module

public import CookBorromean.TowerMatching
public import CookBorromean.AmbientPatch

@[expose] public section

set_option backward.privateInPublic true
set_option backward.isDefEq.respectTransparency false


open Filter Set
open scoped Topology

namespace CookBorromean.TowerMatching

noncomputable section

/-- Two compact towers sharing the same parent relation. -/
structure Aligned where
  Index : ℕ → Type
  finite : ∀ n, Fintype (Index n)
  parent : ∀ n, Index (n + 1) → Index n
  model : ∀ n, Index n → Set Space
  target : ∀ n, Index n → Set Space
  modelCompact : ∀ n i, IsCompact (model n i)
  targetCompact : ∀ n i, IsCompact (target n i)
  modelChild : ∀ n i, model (n + 1) i ⊆ interior (model n (parent n i))
  targetChild : ∀ n i, target (n + 1) i ⊆ interior (target n (parent n i))
  targetDisjoint : ∀ n, Pairwise (fun i j => Disjoint (target n i) (target n j))
  modelBound : ℕ → ℝ
  targetBound : ℕ → ℝ
  modelSummable : Summable modelBound
  targetSummable : Summable targetBound
  modelNonneg : ∀ n, 0 ≤ modelBound n
  targetNonneg : ∀ n, 0 ≤ targetBound n
  modelDist : ∀ n i, ∀ x ∈ model n i, ∀ y ∈ model n i, dist x y ≤ modelBound n
  targetDist : ∀ n i, ∀ x ∈ target n i, ∀ y ∈ target n i, dist x y ≤ targetBound n

namespace Aligned

variable (T : Aligned)

structure FiniteStage (n : ℕ) where
  homeo : Space ≃ₜ Space
  affine : Blocking.AffineCover homeo
  mapsCell : ∀ i, homeo '' T.model n i = T.target n i

/-- A single finite family match within a parent, with its support. -/
structure ParentMove (n : ℕ) (H : T.FiniteStage n) (i : T.Index n) where
  homeo : Space ≃ₜ Space
  affine : Blocking.AffineCover homeo
  fixes : ∀ x, x ∉ interior (T.target n i) → homeo x = x
  mapsChild : ∀ j, T.parent n j = i →
    (H.homeo.trans homeo) '' T.model (n + 1) j = T.target (n + 1) j

private def indices (n : ℕ) : List (T.Index n) := by
  letI := T.finite n
  exact Finset.univ.toList

private theorem indices_nodup (n : ℕ) : (T.indices n).Nodup := by
  unfold indices
  exact Finset.nodup_toList _

private theorem mem_indices (n : ℕ) (i : T.Index n) : i ∈ T.indices n := by
  unfold indices
  simp

private theorem interiorsDisjoint (n : ℕ) :
    Pairwise (fun i j => Disjoint (interior (T.target n i)) (interior (T.target n j))) :=
  fun _ _ h => (T.targetDisjoint n h).mono interior_subset interior_subset

private def correction {n : ℕ} {H : T.FiniteStage n} (M : ∀ i, T.ParentMove n H i) :
    Space ≃ₜ Space := AmbientPatch.homeomorphs (fun i => (M i).homeo) (T.indices n)

private theorem correction_eq_local {n : ℕ} {H : T.FiniteStage n} (M : ∀ i, T.ParentMove n H i)
    (i : T.Index n) {x : Space} (hx : x ∈ interior (T.target n i)) :
    T.correction M x = (M i).homeo x := by
  rw [correction, AmbientPatch.homeomorphs_apply]
  exact AmbientPatch.maps_eq_local (T.interiorsDisjoint n) (fun j => (M j).fixes)
    (fun j => AmbientPatch.homeomorph_mapsTo (M j).fixes)
    (T.indices_nodup n) (T.mem_indices n i) hx

private theorem correction_fixes {n : ℕ} {H : T.FiniteStage n} (M : ∀ i, T.ParentMove n H i)
    (x : Space) (hx : ∀ i, x ∉ interior (T.target n i)) : T.correction M x = x := by
  rw [correction, AmbientPatch.homeomorphs_apply]
  exact AmbientPatch.maps_eq_self (fun j => (M j).fixes) _ (fun j _ => hx j)

private def next {n : ℕ} (H : T.FiniteStage n) (M : ∀ i, T.ParentMove n H i) :
    T.FiniteStage (n + 1) where
  homeo := H.homeo.trans (T.correction M)
  affine := H.affine.comp (AmbientPatch.affineCover_homeomorphs _ (fun i => (M i).affine) _)
  mapsCell j := by
    rw [← (M (T.parent n j)).mapsChild j rfl]
    apply image_congr
    intro x hx
    exact T.correction_eq_local M _ (by
      rw [← H.mapsCell, ← H.homeo.image_interior]
      exact mem_image_of_mem _ (T.modelChild n j hx))

theorem localChange_next {n : ℕ} (H : T.FiniteStage n) (M : ∀ i, T.ParentMove n H i)
    (x : Space) :
    (T.next H M).homeo x = H.homeo x ∨
      ∃ i, x ∈ T.model n i ∧ (T.next H M).homeo x ∈ T.target n i := by
  by_cases h : ∃ i, H.homeo x ∈ interior (T.target n i)
  · obtain ⟨i, hi⟩ := h
    refine Or.inr ⟨i, ?_, ?_⟩
    · have ht := interior_subset hi
      rw [← H.mapsCell] at ht
      exact H.homeo.injective.mem_set_image.mp ht
    · change T.correction M (H.homeo x) ∈ T.target n i
      rw [T.correction_eq_local M i hi]
      exact interior_subset (AmbientPatch.homeomorph_mapsTo (M i).fixes hi)
  · exact Or.inl (T.correction_fixes M _ (fun i hi => h ⟨i, hi⟩))

private def sequence (H₀ : T.FiniteStage 0)
    (localMatch : ∀ n (H : T.FiniteStage n) i, T.ParentMove n H i) :
    ∀ n, T.FiniteStage n
  | 0 => H₀
  | n + 1 => let H := sequence H₀ localMatch n
             T.next H (localMatch n H)

/-- Assemble the supported finite moves into the stages of the infinite matching argument. -/
def stages (H₀ : T.FiniteStage 0)
    (localMatch : ∀ n (H : T.FiniteStage n) i, T.ParentMove n H i) : Stages where
  Index := T.Index
  model := T.model
  target := T.target
  modelClosed n := by
    letI := T.finite n
    exact isClosed_iUnion_of_finite fun i => (T.modelCompact n i).isClosed
  targetClosed n := by
    letI := T.finite n
    exact isClosed_iUnion_of_finite fun i => (T.targetCompact n i).isClosed
  modelNested := antitone_nat_of_succ_le fun n x hx => by
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨T.parent n j, interior_subset (T.modelChild n j hj)⟩
  targetNested := antitone_nat_of_succ_le fun n x hx => by
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨T.parent n j, interior_subset (T.targetChild n j hj)⟩
  modelBound := T.modelBound
  targetBound := T.targetBound
  modelSummable := T.modelSummable
  targetSummable := T.targetSummable
  modelNonneg := T.modelNonneg
  targetNonneg := T.targetNonneg
  modelDist := T.modelDist
  targetDist := T.targetDist
  stage n := (T.sequence H₀ localMatch n).homeo
  mapsCell n := (T.sequence H₀ localMatch n).mapsCell
  localChange n := T.localChange_next (T.sequence H₀ localMatch n) _

def stages_affine (H₀ : T.FiniteStage 0)
    (localMatch : ∀ n (H : T.FiniteStage n) i, T.ParentMove n H i) (n : ℕ) :
    Blocking.AffineCover ((T.stages H₀ localMatch).stage n) :=
  (T.sequence H₀ localMatch n).affine

theorem stages_fix_outside (H₀ : T.FiniteStage 0)
    (localMatch : ∀ n (H : T.FiniteStage n) i, T.ParentMove n H i)
    {V : Set Space} (hV : ∀ i, interior (T.target 0 i) ⊆ V)
    (h₀ : ∀ x, x ∉ V → H₀.homeo x = x) (n : ℕ) (x : Space) (hx : x ∉ V) :
    (T.stages H₀ localMatch).stage n x = x := by
  have h (k : ℕ) (i : T.Index k) : interior (T.target k i) ⊆ V := by
    induction k with
    | zero => exact hV i
    | succ k ih => exact interior_subset.trans ((T.targetChild k i).trans (ih (T.parent k i)))
  induction n with
  | zero => exact h₀ x hx
  | succ n ih =>
    change T.correction (localMatch n (T.sequence H₀ localMatch n))
      ((T.stages H₀ localMatch).stage n x) = x
    rw [ih]
    exact T.correction_fixes _ _ fun i hi => hx (h n i hi)

end Aligned
end
end CookBorromean.TowerMatching
