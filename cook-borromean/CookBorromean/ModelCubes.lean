module

public import CookBorromean.BlockingBoxes
public import CookBorromean.IterationBasics

@[expose] public section

set_option backward.privateInPublic true
set_option backward.isDefEq.respectTransparency false


open Set
open scoped Topology

namespace CookBorromean.TowerMatching

noncomputable section

open Blocking

/-- The axis segment through the center of a coordinate cube. -/
def axis (Q : Cube) : Set Space :=
  {x ∈ Q.carrier | ∀ i : Fin 3, i ≠ 0 → x i = Q.lower i + Q.width / 2}

private def spacing (Q : Cube) (N : ℕ) (d : ℝ) : ℝ :=
  min (Q.width / (N + 1)) (d / 3)

/-- Place the prescribed finite number of child cubes along the parent's central axis. -/
def childCube (Q : Cube) {d : ℝ} (hd : 0 < d) {N : ℕ} (j : Fin N) : Cube where
  lower i := if i = 0 then Q.lower 0 + (j.val + 1) * spacing Q N d - spacing Q N d / 4
    else Q.lower i + Q.width / 2 - spacing Q N d / 4
  width := spacing Q N d / 2
  width_pos := half_pos (lt_min (div_pos Q.width_pos (by positivity)) (by positivity))

private theorem spacing_pos (Q : Cube) {d : ℝ} (hd : 0 < d) (N : ℕ) :
    0 < spacing Q N d :=
  lt_min (div_pos Q.width_pos (by positivity)) (by positivity)

private theorem spacing_mul_le (Q : Cube) (N : ℕ) (d : ℝ) :
    ((N : ℝ) + 1) * spacing Q N d ≤ Q.width := by
  have hp : 0 < (N : ℝ) + 1 := by positivity
  exact (le_div_iff₀' hp).mp (min_le_left _ _)

theorem childCube_subset_core (Q : Cube) {d : ℝ} (hd : 0 < d) {N : ℕ} (j : Fin N) :
    (childCube Q hd j).carrier ⊆ Q.core := by
  intro x hx i
  let s := spacing Q N d
  have hs : 0 < s := spacing_pos Q hd N
  have hsQ : s ≤ Q.width := by
    have hmul := spacing_mul_le Q N d
    change ((N : ℝ) + 1) * s ≤ Q.width at hmul
    nlinarith [mul_nonneg (show 0 ≤ (N : ℝ) by positivity) hs.le]
  have hj : (j.val : ℝ) + 1 ≤ N := by exact_mod_cast j.isLt
  have hji : 0 ≤ (j.val : ℝ) := by positivity
  obtain ⟨hl, hu⟩ := hx i
  change Q.lower i < x i ∧ x i < Q.lower i + Q.width
  by_cases h : i = 0
  · subst i
    simp only [childCube, Cube.upper, if_true] at hl hu
    change Q.lower 0 + (j.val + 1) * s - s / 4 ≤ x 0 at hl
    change x 0 ≤ Q.lower 0 + (j.val + 1) * s - s / 4 + s / 2 at hu
    have htop := spacing_mul_le Q N d
    change ((N : ℝ) + 1) * s ≤ Q.width at htop
    exact ⟨by nlinarith [mul_nonneg hji hs.le],
      by nlinarith [mul_le_mul_of_nonneg_right hj hs.le]⟩
  · simp only [childCube, Cube.upper, if_neg h] at hl hu
    change Q.lower i + Q.width / 2 - s / 4 ≤ x i at hl
    change x i ≤ Q.lower i + Q.width / 2 - s / 4 + s / 2 at hu
    exact ⟨by linarith [Q.width_pos], by linarith [Q.width_pos]⟩

theorem childCube_disjoint (Q : Cube) {d : ℝ} (hd : 0 < d) (N : ℕ) :
    Pairwise (fun i j : Fin N => Disjoint (childCube Q hd i).carrier (childCube Q hd j).carrier) := by
  have h (i j : Fin N) (hij : i < j) :
      Disjoint (childCube Q hd i).carrier (childCube Q hd j).carrier := by
    refine disjoint_left.mpr fun x hi hj => ?_
    have hu := (hi 0).2
    have hl := (hj 0).1
    simp only [childCube, Cube.upper, if_true] at hu hl
    have hs := spacing_pos Q hd N
    have he : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast hij
    nlinarith [mul_le_mul_of_nonneg_right he hs.le]
  intro i j hij
  rcases lt_or_gt_of_ne hij with hl | hu
  · exact h i j hl
  · exact (h j i hu).symm

theorem childCube_diameter (Q : Cube) {d : ℝ} (hd : 0 < d) {N : ℕ} (j : Fin N)
    {x y : Space} (hx : x ∈ (childCube Q hd j).carrier) (hy : y ∈ (childCube Q hd j).carrier) :
    dist x y ≤ d :=
  ((childCube Q hd j).dist_le hx hy).trans (by
    change 3 * (spacing Q N d / 2) ≤ d
    have he : spacing Q N d ≤ d / 3 := min_le_right _ _
    linarith)

theorem childCube_axis (Q : Cube) {d : ℝ} (hd : 0 < d) {N : ℕ} (j : Fin N)
    {i : Fin 3} (hi : i ≠ 0) :
    (childCube Q hd j).lower i + (childCube Q hd j).width / 2 =
      Q.lower i + Q.width / 2 := by
  simp only [childCube, if_neg hi]
  ring

variable {I : ℕ → Type} [∀ n, Fintype (I n)]

private def fiberFin (parent : ∀ n, I (n + 1) → I n) (n : ℕ) (i : I n) :=
  @Fintype.equivFin {j : I (n + 1) // parent n j = i} (Fintype.ofFinite _)

/-- Recursively choose model cubes for an arbitrary finitely branching tower. -/
def modelCubes (root : I 0 → Cube) (parent : ∀ n, I (n + 1) → I n) :
    ∀ n, I n → Cube
  | 0 => root
  | n + 1 => fun j => childCube (modelCubes root parent n (parent n j))
      (Iteration.budget_pos n) (fiberFin parent n (parent n j) ⟨j, rfl⟩)

theorem modelCubes_nested (root : I 0 → Cube) (parent : ∀ n, I (n + 1) → I n) (n : ℕ)
    (j : I (n + 1)) : (modelCubes root parent (n + 1) j).carrier ⊆
      (modelCubes root parent n (parent n j)).core :=
  childCube_subset_core _ (Iteration.budget_pos n) _

theorem modelCubes_disjoint (root : I 0 → Cube) (parent : ∀ n, I (n + 1) → I n)
    (hroot : Pairwise fun i j => Disjoint (root i).carrier (root j).carrier) (n : ℕ) :
    Pairwise fun i j => Disjoint (modelCubes root parent n i).carrier (modelCubes root parent n j).carrier := by
  induction n with
  | zero => exact hroot
  | succ n ih =>
    intro i j hij
    by_cases hp : parent n i = parent n j
    · have h (k : I (n + 1)) (p : I n) (hk : parent n k = p) :
          modelCubes root parent (n + 1) k =
            childCube (modelCubes root parent n p) (Iteration.budget_pos n)
              (fiberFin parent n p ⟨k, hk⟩) := by
        subst p
        rfl
      rw [h i (parent n j) hp, h j (parent n j) rfl]
      apply childCube_disjoint
      intro he
      exact hij (congrArg Subtype.val ((fiberFin parent n (parent n j)).injective he))
    · exact (ih hp).mono
        ((modelCubes_nested root parent n i).trans (Cube.core_subset _))
        ((modelCubes_nested root parent n j).trans (Cube.core_subset _))

theorem modelCubes_width (root : I 0 → Cube) (parent : ∀ n, I (n + 1) → I n) (n : ℕ)
    (j : I (n + 1)) : (modelCubes root parent (n + 1) j).width ≤ Iteration.budget n := by
  change spacing _ _ _ / 2 ≤ Iteration.budget n
  have h := min_le_right
    ((modelCubes root parent n (parent n j)).width /
      ((@Fintype.card {k // parent n k = parent n j} (Fintype.ofFinite _) : ℝ) + 1)) (Iteration.budget n / 3)
  change spacing _ _ _ ≤ Iteration.budget n / 3 at h
  linarith [Iteration.budget_pos n]

/-- If the root centers share an axis, every intersection point lies on a root axis segment. -/
theorem modelCubes_intersection_subset (root : I 0 → Cube) (parent : ∀ n, I (n + 1) → I n)
    (c : Fin 3 → ℝ) (hc : ∀ j i, i ≠ 0 → (root j).lower i + (root j).width / 2 = c i) :
    (⋂ n, ⋃ j, (modelCubes root parent n j).carrier) ⊆ ⋃ j, axis (root j) := by
  have hcenter (n : ℕ) (j : I n) (i : Fin 3) (hi : i ≠ 0) :
      (modelCubes root parent n j).lower i + (modelCubes root parent n j).width / 2 = c i := by
    induction n with
    | zero => exact hc j i hi
    | succ n ih => exact (childCube_axis _ (Iteration.budget_pos n) _ hi).trans (ih (parent n j))
  intro x hx
  obtain ⟨j, hj⟩ := mem_iUnion.mp (mem_iInter.mp hx 0)
  refine mem_iUnion.mpr ⟨j, hj, fun i hi => ?_⟩
  rw [hc j i hi]
  have hb (n : ℕ) : |x i - c i| ≤ Iteration.budget n := by
    obtain ⟨k, hk⟩ := mem_iUnion.mp (mem_iInter.mp hx (n + 1))
    obtain ⟨hl, hu⟩ := hk i
    unfold Cube.upper at hu
    have hw := modelCubes_width root parent n k
    have hcent := hcenter (n + 1) k i hi
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  have hz := ge_of_tendsto Iteration.budget_tendsto (Filter.Eventually.of_forall hb)
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hz (abs_nonneg _)))

end
end CookBorromean.TowerMatching
