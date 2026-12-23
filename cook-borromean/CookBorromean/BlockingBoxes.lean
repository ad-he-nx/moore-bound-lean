module

public import CookBorromean.Coordinates
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

set_option backward.isDefEq.respectTransparency false


/-! Coordinate cubes, strict shrinking, dyadic subdivision, and grid walls. -/

open Set
open scoped BigOperators

namespace CookBorromean.Blocking

noncomputable section

structure Cube where
  lower : Fin 3 → ℝ
  width : ℝ
  width_pos : 0 < width

def Cube.upper (Q : Cube) (i : Fin 3) : ℝ := Q.lower i + Q.width

def Cube.carrier (Q : Cube) : Set Space := {x | ∀ i, x i ∈ Icc (Q.lower i) (Q.upper i)}

def Cube.core (Q : Cube) : Set Space := {x | ∀ i, x i ∈ Ioo (Q.lower i) (Q.upper i)}

theorem Cube.core_subset (Q : Cube) : Q.core ⊆ Q.carrier :=
  fun _ hx i => Ioo_subset_Icc_self (hx i)

theorem Cube.isOpen_core (Q : Cube) : IsOpen Q.core := by
  have he : Q.core = ⋂ i : Fin 3, (fun x : Space => x i) ⁻¹' Ioo (Q.lower i) (Q.upper i) := by
    ext x
    simp [core]
  rw [he]
  exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (continuous_coordinate i)

theorem Cube.isCompact_carrier (Q : Cube) : IsCompact Q.carrier := by
  let e := EuclideanSpace.equiv (Fin 3) ℝ
  have he : Q.carrier = e.symm '' (univ.pi fun i => Icc (Q.lower i) (Q.upper i)) := by
    ext x
    constructor
    · intro hx
      exact ⟨e x, fun i _ => hx i, e.symm_apply_apply x⟩
    · rintro ⟨y, hy, rfl⟩
      exact fun i => hy i (mem_univ i)
  rw [he]
  exact (isCompact_univ_pi fun _ => isCompact_Icc).image e.symm.continuous

theorem Cube.dist_le (Q : Cube) {x y : Space} (hx : x ∈ Q.carrier) (hy : y ∈ Q.carrier) :
    dist x y ≤ 3 * Q.width := by
  have h (i : Fin 3) : dist (x i) (y i) ≤ Q.width := by
    rw [Real.dist_eq, abs_le]
    obtain ⟨hxl, hxu⟩ := hx i
    obtain ⟨hyl, hyu⟩ := hy i
    unfold upper at hxu hyu
    exact ⟨by linarith, by linarith⟩
  rw [EuclideanSpace.dist_eq, Real.sqrt_le_iff]
  refine ⟨mul_nonneg (by norm_num) Q.width_pos.le, ?_⟩
  calc
    _ ≤ ∑ _i : Fin 3, Q.width ^ 2 := Finset.sum_le_sum fun i _ =>
      (sq_le_sq₀ dist_nonneg Q.width_pos.le).2 (h i)
    _ ≤ _ := by simp; nlinarith [sq_nonneg Q.width]

def Cube.shrink (Q : Cube) (r : ℝ) (hr : 2 * r < Q.width) : Cube :=
  ⟨fun i => Q.lower i + r, Q.width - 2 * r, by linarith⟩

theorem Cube.shrink_subset_core (Q : Cube) {r : ℝ} (hr : 0 < r) (hw : 2 * r < Q.width) :
    (Q.shrink r hw).carrier ⊆ Q.core := by
  intro x hx i
  obtain ⟨hl, hu⟩ := hx i
  change Q.lower i + r ≤ x i at hl
  change x i ≤ Q.lower i + r + (Q.width - 2 * r) at hu
  exact ⟨by linarith, by unfold upper; linarith⟩

def Cube.enlarge (Q : Cube) (r : ℝ) (hr : 0 ≤ r) : Cube :=
  ⟨fun i => Q.lower i - r, Q.width + 2 * r, by linarith [Q.width_pos]⟩

theorem Cube.enlarge_mem_core (Q : Cube) {r : ℝ} (hr : 0 < r) {x y : Space}
    (hx : x ∈ Q.carrier) (he : ∀ i, |y i - x i| < r) :
    y ∈ (Q.enlarge r hr.le).core := by
  intro i
  obtain ⟨hl, hu⟩ := hx i
  obtain ⟨h', h''⟩ := abs_lt.mp (he i)
  change Q.lower i - r < y i ∧ y i < Q.lower i - r + (Q.width + 2 * r)
  unfold upper at hu
  exact ⟨by linarith, by linarith⟩

theorem Cube.enlarge_shrink_mem_core (Q : Cube) {r η : ℝ}
    (hw : 2 * r < Q.width) (hη : 0 ≤ η) (hrη : 2 * η < r) {x y : Space}
    (hx : x ∈ ((Q.shrink r hw).enlarge η hη).carrier) (he : ∀ i, |y i - x i| ≤ η) :
    y ∈ Q.core := by
  intro i
  obtain ⟨hl, hu⟩ := hx i
  obtain ⟨h', h''⟩ := abs_le.mp (he i)
  change Q.lower i + r - η ≤ x i at hl
  change x i ≤ Q.lower i + r - η + (Q.width - 2 * r + 2 * η) at hu
  exact ⟨by linarith, by unfold upper; linarith⟩

def Cube.child (Q : Cube) (a : Fin 3 → Bool) : Cube :=
  ⟨fun i => if a i then Q.lower i + Q.width / 2 else Q.lower i, Q.width / 2,
    half_pos Q.width_pos⟩

theorem Cube.child_subset (Q : Cube) (a : Fin 3 → Bool) :
    (Q.child a).carrier ⊆ Q.carrier := by
  intro x hx i
  obtain ⟨hl, hu⟩ := hx i
  change (if a i then Q.lower i + Q.width / 2 else Q.lower i) ≤ x i at hl
  change x i ≤ (if a i then Q.lower i + Q.width / 2 else Q.lower i) + Q.width / 2 at hu
  unfold upper
  cases h : a i <;> simp only [h, Bool.false_eq_true, if_false, if_true] at hl hu <;>
    exact ⟨by linarith [Q.width_pos], by linarith [Q.width_pos]⟩

theorem Cube.exists_child (Q : Cube) {x : Space} (hx : x ∈ Q.carrier) :
    ∃ a, x ∈ (Q.child a).carrier := by
  classical
  refine ⟨fun i => decide (Q.lower i + Q.width / 2 ≤ x i), fun i => ?_⟩
  obtain ⟨hl, hu⟩ := hx i
  change (if decide (Q.lower i + Q.width / 2 ≤ x i) then Q.lower i + Q.width / 2 else Q.lower i) ≤ x i ∧
    x i ≤ (if decide (Q.lower i + Q.width / 2 ≤ x i) then Q.lower i + Q.width / 2 else Q.lower i) +
      Q.width / 2
  simp only [decide_eq_true_eq]
  split_ifs with h <;> exact ⟨by linarith, by unfold upper at hu; linarith⟩

theorem Cube.child_core_disjoint (Q : Cube) {a b : Fin 3 → Bool} (hab : a ≠ b) :
    Disjoint (Q.child a).core (Q.child b).core := by
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ b i := by
    by_contra! h
    exact hab (funext h)
  apply Set.disjoint_left.mpr
  intro x hx hy
  have hx' := hx i
  have hy' := hy i
  unfold child upper at hx' hy'
  cases ha : a i <;> cases hb : b i <;> simp [ha, hb] at hi hx' hy' <;> linarith

def Cube.walls (Q : Cube) : Finset (Fin 3 × ℝ) := by
  classical
  exact (Finset.univ.image fun i => (i, Q.lower i)) ∪ (Finset.univ.image fun i => (i, Q.upper i))

theorem Cube.mem_lower_wall (Q : Cube) (i : Fin 3) : (i, Q.lower i) ∈ Q.walls := by
  classical
  exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))

theorem Cube.mem_upper_wall (Q : Cube) (i : Fin 3) : (i, Q.upper i) ∈ Q.walls := by
  classical
  exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))

theorem Cube.shrink_loss (Q : Cube) {r : ℝ} (hw : 2 * r < Q.width) {x : Space}
    (hx : x ∈ Q.carrier) (hn : x ∉ (Q.shrink r hw).carrier) :
    ∃ w ∈ Q.walls, |x w.1 - w.2| < r := by
  change ¬ (∀ i, x i ∈ Icc (Q.lower i + r) (Q.lower i + r + (Q.width - 2 * r))) at hn
  push_neg at hn
  obtain ⟨i, hi⟩ := hn
  obtain ⟨hl, hu⟩ := hx i
  by_cases h : x i < Q.lower i + r
  · refine ⟨(i, Q.lower i), Q.mem_lower_wall i, ?_⟩
    change |x i - Q.lower i| < r
    rw [abs_of_nonneg (sub_nonneg.mpr hl)]
    linarith
  · have hh : Q.lower i + r + (Q.width - 2 * r) < x i := by
      by_contra! hh
      exact hi ⟨le_of_not_gt h, hh⟩
    refine ⟨(i, Q.upper i), Q.mem_upper_wall i, ?_⟩
    change |x i - Q.upper i| < r
    rw [abs_of_nonpos (sub_nonpos.mpr hu)]
    unfold upper
    linarith

def gridCube (s : ℝ) (hs : 0 < s) (k : Fin 3 → ℤ) : Cube :=
  ⟨fun i => (k i : ℝ) * s, s, hs⟩

def gridIndex (s : ℝ) (x : Space) : Fin 3 → ℤ := fun i => ⌊x i / s⌋

theorem mem_gridCube (s : ℝ) (hs : 0 < s) (x : Space) :
    x ∈ (gridCube s hs (gridIndex s x)).carrier := by
  intro i
  change ((⌊x i / s⌋ : ℤ) : ℝ) * s ≤ x i ∧ x i ≤ ((⌊x i / s⌋ : ℤ) : ℝ) * s + s
  have hl := (le_div_iff₀ hs).mp (Int.floor_le (x i / s))
  have hu := (div_lt_iff₀ hs).mp (Int.lt_floor_add_one (x i / s))
  exact ⟨hl, by linarith [hu]⟩

theorem gridCube_core_disjoint (s : ℝ) (hs : 0 < s) {k l : Fin 3 → ℤ} (hkl : k ≠ l) :
    Disjoint (gridCube s hs k).core (gridCube s hs l).core := by
  obtain ⟨i, hi⟩ : ∃ i, k i ≠ l i := by
    by_contra! h
    exact hkl (funext h)
  apply Set.disjoint_left.mpr
  intro x hx hy
  obtain ⟨hxl, hxu⟩ := hx i
  obtain ⟨hyl, hyu⟩ := hy i
  change (k i : ℝ) * s < x i at hxl
  change x i < (k i : ℝ) * s + s at hxu
  change (l i : ℝ) * s < x i at hyl
  change x i < (l i : ℝ) * s + s at hyu
  rcases lt_or_gt_of_ne hi with h | h
  · have he : (k i : ℝ) + 1 ≤ (l i : ℝ) := by exact_mod_cast (Int.add_one_le_iff.mpr h)
    nlinarith [mul_le_mul_of_nonneg_right he hs.le]
  · have he : (l i : ℝ) + 1 ≤ (k i : ℝ) := by exact_mod_cast (Int.add_one_le_iff.mpr h)
    nlinarith [mul_le_mul_of_nonneg_right he hs.le]

def cubeUnion (A : Finset Cube) : Set Space := ⋃ Q ∈ A, Q.carrier

theorem mem_cubeUnion {A : Finset Cube} {x : Space} :
    x ∈ cubeUnion A ↔ ∃ Q ∈ A, x ∈ Q.carrier := by simp [cubeUnion]

theorem isCompact_cubeUnion (A : Finset Cube) : IsCompact (cubeUnion A) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [cubeUnion]
  | insert Q A hQ ih =>
    have he : cubeUnion (insert Q A) = Q.carrier ∪ cubeUnion A := by
      ext x
      simp [mem_cubeUnion, Finset.mem_insert]
    rw [he]
    exact Q.isCompact_carrier.union ih

def children (A : Finset Cube) : Finset Cube := by
  classical
  exact A.biUnion fun Q => Finset.univ.image Q.child

theorem mem_children {A : Finset Cube} {Q : Cube} :
    Q ∈ children A ↔ ∃ P ∈ A, ∃ a, P.child a = Q := by
  classical
  simp [children]

theorem cubeUnion_children (A : Finset Cube) : cubeUnion (children A) = cubeUnion A := by
  ext x
  simp only [mem_cubeUnion]
  constructor
  · rintro ⟨Q, hQ, hx⟩
    obtain ⟨P, hP, a, rfl⟩ := mem_children.mp hQ
    exact ⟨P, hP, P.child_subset a hx⟩
  · rintro ⟨Q, hQ, hx⟩
    obtain ⟨a, ha⟩ := Q.exists_child hx
    exact ⟨Q.child a, mem_children.mpr ⟨Q, hQ, a, rfl⟩, ha⟩

theorem children_core_disjoint {A : Finset Cube}
    (hA : (A : Set Cube).Pairwise (fun Q P => Disjoint Q.carrier P.carrier)) :
    ((children A : Finset Cube) : Set Cube).Pairwise (fun Q P => Disjoint Q.core P.core) := by
  intro Q hQ P hP hne
  obtain ⟨Q₀, hQ₀, a, rfl⟩ := mem_children.mp hQ
  obtain ⟨P₀, hP₀, b, rfl⟩ := mem_children.mp hP
  by_cases h : Q₀ = P₀
  · subst P₀
    exact Q₀.child_core_disjoint (fun he => hne (congrArg Q₀.child he))
  · exact (hA hQ₀ hP₀ h).mono
      ((Q₀.child a).core_subset.trans (Q₀.child_subset a))
      ((P₀.child b).core_subset.trans (P₀.child_subset b))

def familyWalls (A : Finset Cube) : Finset (Fin 3 × ℝ) := by
  classical
  exact A.biUnion Cube.walls

theorem mem_familyWalls {A : Finset Cube} {Q : Cube} (hQ : Q ∈ A) {w : Fin 3 × ℝ}
    (hw : w ∈ Q.walls) : w ∈ familyWalls A := by
  classical
  exact Finset.mem_biUnion.mpr ⟨Q, hQ, hw⟩

def shrunkFamily (A : Finset Cube) (r : ℝ) (h : ∀ Q ∈ A, 2 * r < Q.width) : Finset Cube := by
  classical
  exact A.attach.image fun Q => Q.val.shrink r (h _ Q.property)

theorem mem_shrunkFamily {A : Finset Cube} {r : ℝ} {h : ∀ Q ∈ A, 2 * r < Q.width} {Q : Cube} :
    Q ∈ shrunkFamily A r h ↔ ∃ P ∈ A, ∃ hh : 2 * r < P.width, P.shrink r hh = Q := by
  classical
  constructor
  · intro hQ
    obtain ⟨P, _, he⟩ := Finset.mem_image.mp hQ
    exact ⟨P.val, P.property, h _ P.property, he⟩
  · rintro ⟨P, hP, hw, rfl⟩
    exact Finset.mem_image.mpr ⟨⟨P, hP⟩, Finset.mem_attach _ _, rfl⟩

theorem shrunkFamily_disjoint {A : Finset Cube} {r : ℝ} (hr : 0 < r)
    (h : ∀ Q ∈ A, 2 * r < Q.width)
    (hA : (A : Set Cube).Pairwise (fun Q P => Disjoint Q.core P.core)) :
    ((shrunkFamily A r h : Finset Cube) : Set Cube).Pairwise (fun Q P => Disjoint Q.carrier P.carrier) := by
  intro Q hQ P hP hne
  obtain ⟨Q₀, hQ₀, hw, rfl⟩ := mem_shrunkFamily.mp hQ
  obtain ⟨P₀, hP₀, hw', rfl⟩ := mem_shrunkFamily.mp hP
  have he : Q₀ ≠ P₀ := by
    intro he
    subst P₀
    exact hne rfl
  exact (hA hQ₀ hP₀ he).mono (Q₀.shrink_subset_core hr hw) (P₀.shrink_subset_core hr hw')

theorem cubeUnion_shrunk_subset {A : Finset Cube} {r : ℝ} (hr : 0 < r)
    (h : ∀ Q ∈ A, 2 * r < Q.width) :
    cubeUnion (shrunkFamily A r h) ⊆ cubeUnion A := by
  intro x hx
  obtain ⟨Q, hQ, hxQ⟩ := mem_cubeUnion.mp hx
  obtain ⟨P, hP, hw, rfl⟩ := mem_shrunkFamily.mp hQ
  exact mem_cubeUnion.mpr ⟨P, hP, P.core_subset (P.shrink_subset_core hr hw hxQ)⟩

theorem cubeUnion_shrink_loss {A : Finset Cube} {r : ℝ} (h : ∀ Q ∈ A, 2 * r < Q.width)
    {x : Space} (hx : x ∈ cubeUnion A) (hn : x ∉ cubeUnion (shrunkFamily A r h)) :
    ∃ w ∈ familyWalls A, |x w.1 - w.2| < r := by
  obtain ⟨Q, hQ, hxQ⟩ := mem_cubeUnion.mp hx
  have hw := h Q hQ
  have hnot : x ∉ (Q.shrink r hw).carrier := by
    intro hx'
    exact hn (mem_cubeUnion.mpr ⟨_, mem_shrunkFamily.mpr ⟨Q, hQ, hw, rfl⟩, hx'⟩)
  obtain ⟨w, hwQ, hwx⟩ := Q.shrink_loss hw hxQ hnot
  exact ⟨w, mem_familyWalls hQ hwQ, hwx⟩

end

end CookBorromean.Blocking
