module

public import CookBorromean.Coordinates
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

set_option backward.privateInPublic true
set_option backward.isDefEq.respectTransparency false


/-!
# The ordered frustum subdivision of Section 2

The tetrahedra are indexed by the axis that supplies two vertices. Explicit barycentric
coordinates describe each tetrahedron by two cuts, giving coverage directly.
-/

open Set
open scoped BigOperators

namespace CookBorromean.Frustum

noncomputable section

-- Use explicit simp rules for finite vector entries.
set_option simprocs false

attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three Matrix.head_cons Matrix.tail_cons

private theorem zero_ne_two : (0 : Fin 3) ≠ 2 := by decide
private theorem one_ne_two : (1 : Fin 3) ≠ 2 := by decide
private theorem two_ne_zero : (2 : Fin 3) ≠ 0 := by decide
private theorem two_ne_one : (2 : Fin 3) ≠ 1 := by decide

attribute [local simp] zero_ne_two one_ne_two two_ne_zero two_ne_one

private theorem fin3_mk_zero (h : 0 < 3) : (⟨0, h⟩ : Fin 3) = 0 := rfl
private theorem fin3_mk_one (h : 1 < 3) : (⟨1, h⟩ : Fin 3) = 1 := rfl
private theorem fin3_mk_two (h : 2 < 3) : (⟨2, h⟩ : Fin 3) = 2 := rfl

/-- The vertex at the specified height on one coordinate axis. -/
def axis (h : ℝ) (i : Fin 3) : Space := EuclideanSpace.single i h

@[simp] theorem axis_coordinate (h : ℝ) (i j : Fin 3) :
    axis h i j = if j = i then h else 0 := by simp [axis, PiLp.single_apply]

private theorem axis_nonneg {h : ℝ} (hh : 0 ≤ h) (i k : Fin 3) : 0 ≤ axis h i k := by
  rw [axis_coordinate]
  split <;> simp [hh]

/-- The ordered list of vertices of a tetrahedron, indexed by its doubled axis. -/
def vertices (a b : ℝ) (k : Fin 3) : Fin 4 → Space :=
  ![![axis a 0, axis b 0, axis b 1, axis b 2],
    ![axis a 0, axis a 1, axis b 1, axis b 2],
    ![axis a 0, axis a 1, axis a 2, axis b 2]] k

def tetrahedron (a b : ℝ) (k : Fin 3) : Set Space :=
  convexHull ℝ (range (vertices a b k))

def Nonnegative (p : Space) : Prop := ∀ j, 0 ≤ p j

def frustum (a b : ℝ) : Set Space :=
  {p | Nonnegative p ∧ a ≤ p 0 + p 1 + p 2 ∧ p 0 + p 1 + p 2 ≤ b}

/-- The successive linear cuts. A point in tetrahedron k is between cuts k and k+1. -/
def cut (a b : ℝ) (k : Fin 4) (p : Space) : ℝ :=
  ![(p 0 + p 1 + p 2) / b, p 0 / a + p 1 / b + p 2 / b,
    p 0 / a + p 1 / a + p 2 / b, (p 0 + p 1 + p 2) / a] k

@[simp] theorem cut_zero (a b : ℝ) (p : Space) :
    cut a b 0 p = (p 0 + p 1 + p 2) / b := rfl

@[simp] theorem cut_one (a b : ℝ) (p : Space) :
    cut a b 1 p = p 0 / a + p 1 / b + p 2 / b := rfl

@[simp] theorem cut_two (a b : ℝ) (p : Space) :
    cut a b 2 p = p 0 / a + p 1 / a + p 2 / b := rfl

@[simp] theorem cut_three (a b : ℝ) (p : Space) :
    cut a b 3 p = (p 0 + p 1 + p 2) / a := rfl

private def combine (v : Fin 4 → Space) (w : Fin 4 → ℝ) : Space :=
  ∑ j, w j • v j

private theorem combination_coordinate (v : Fin 4 → Space) (w : Fin 4 → ℝ) (j : Fin 3) :
    combine v w j = ∑ i, w i * v i j := by
  change (EuclideanSpace.projₗ j) (∑ i, w i • v i) = _
  simp [map_sum, smul_eq_mul]

private theorem combine_first (a b : ℝ) (w : Fin 4 → ℝ) :
    combine (vertices a b 0) w = point (a * w 0 + b * w 1) (b * w 2) (b * w 3) := by
  apply point_ext <;> simp [combination_coordinate, Fin.sum_univ_four, vertices] <;> ring

private theorem combine_middle (a b : ℝ) (w : Fin 4 → ℝ) :
    combine (vertices a b 1) w = point (a * w 0) (a * w 1 + b * w 2) (b * w 3) := by
  apply point_ext <;> simp [combination_coordinate, Fin.sum_univ_four, vertices] <;> ring

private theorem combine_last (a b : ℝ) (w : Fin 4 → ℝ) :
    combine (vertices a b 2) w = point (a * w 0) (a * w 1) (a * w 2 + b * w 3) := by
  apply point_ext <;> simp [combination_coordinate, Fin.sum_univ_four, vertices] <;> ring

private def lower (a b x m : ℝ) : ℝ := (b * (1 - m) - x) / (b - a)
private def upper (a b x m : ℝ) : ℝ := (x - a * (1 - m)) / (b - a)

private theorem lower_add_upper {a b : ℝ} (hab : a < b) (x m : ℝ) :
    lower a b x m + upper a b x m = 1 - m := by
  unfold lower upper
  field_simp [(sub_pos.mpr hab).ne']
  ring

private theorem mix_lower_upper {a b : ℝ} (hab : a < b) (x m : ℝ) :
    a * lower a b x m + b * upper a b x m = x := by
  unfold lower upper
  field_simp [(sub_pos.mpr hab).ne']
  ring

private theorem recover_pair {a b u v m : ℝ} (hab : a < b) (h : u + v + m = 1) :
    lower a b (a * u + b * v) m = u ∧ upper a b (a * u + b * v) m = v := by
  unfold lower upper
  constructor <;> apply (div_eq_iff (sub_pos.mpr hab).ne').2
  · nlinarith only [congrArg (fun t => b * t) h]
  · nlinarith only [congrArg (fun t => a * t) h]

private theorem lower_nonneg_iff {a b x m : ℝ} (hb : 0 < b) (hab : a < b) :
    0 ≤ lower a b x m ↔ m + x / b ≤ 1 := by
  rw [lower, le_div_iff₀ (sub_pos.mpr hab), zero_mul]
  have h : x / b ≤ 1 - m ↔ x ≤ (1 - m) * b := div_le_iff₀ hb
  rw [show m + x / b ≤ 1 ↔ x / b ≤ 1 - m by constructor <;> intro hh <;> linarith, h]
  rw [mul_comm (1 - m) b, sub_nonneg]

private theorem upper_nonneg_iff {a b x m : ℝ} (ha : 0 < a) (hab : a < b) :
    0 ≤ upper a b x m ↔ 1 ≤ m + x / a := by
  rw [upper, le_div_iff₀ (sub_pos.mpr hab), zero_mul]
  have h : 1 - m ≤ x / a ↔ (1 - m) * a ≤ x := le_div_iff₀ ha
  rw [show 1 ≤ m + x / a ↔ 1 - m ≤ x / a by constructor <;> intro hh <;> linarith, h]
  rw [mul_comm (1 - m) a, sub_nonneg]

/-- Barycentric coordinates relative to one of the three tetrahedra. -/
def weights (a b : ℝ) (k : Fin 3) (p : Space) : Fin 4 → ℝ :=
  ![![lower a b (p 0) (p 1 / b + p 2 / b), upper a b (p 0) (p 1 / b + p 2 / b),
      p 1 / b, p 2 / b],
    ![p 0 / a, lower a b (p 1) (p 0 / a + p 2 / b), upper a b (p 1) (p 0 / a + p 2 / b),
      p 2 / b],
    ![p 0 / a, p 1 / a, lower a b (p 2) (p 0 / a + p 1 / a),
      upper a b (p 2) (p 0 / a + p 1 / a)]] k

theorem sum_weights {a b : ℝ} (hab : a < b) (k : Fin 3) (p : Space) :
    ∑ j, weights a b k p j = 1 := by
  fin_cases k <;> simp [weights, Fin.sum_univ_four]
  · linarith only [lower_add_upper hab (p 0) (p 1 / b + p 2 / b)]
  · linarith only [lower_add_upper hab (p 1) (p 0 / a + p 2 / b)]
  · linarith only [lower_add_upper hab (p 2) (p 0 / a + p 1 / a)]

private theorem combine_weights {a b : ℝ} (ha : 0 < a) (hab : a < b) (k : Fin 3) (p : Space) :
    combine (vertices a b k) (weights a b k p) = p := by
  have hb := ha.trans hab
  have ca (x : ℝ) : a * (x / a) = x := by field_simp
  have cb (x : ℝ) : b * (x / b) = x := by field_simp
  fin_cases k
  · change combine (vertices a b 0) (weights a b 0 p) = p
    simp [combine_first, weights, cb, mix_lower_upper hab]
  · change combine (vertices a b 1) (weights a b 1 p) = p
    simp [combine_middle, weights, ca, cb, mix_lower_upper hab]
  · change combine (vertices a b 2) (weights a b 2 p) = p
    simp [combine_last, weights, ca, mix_lower_upper hab]

private theorem weights_combine {a b : ℝ} (ha : 0 < a) (hab : a < b) (k : Fin 3)
    {w : Fin 4 → ℝ} (hw : ∑ j, w j = 1) :
    weights a b k (combine (vertices a b k) w) = w := by
  have hb := ha.trans hab
  have ca (x : ℝ) : a * x / a = x := by field_simp
  have cb (x : ℝ) : b * x / b = x := by field_simp
  simp only [Fin.sum_univ_four] at hw
  have h₀ := recover_pair hab (u := w 0) (v := w 1) (m := w 2 + w 3) (by linarith only [hw])
  have h₁ := recover_pair hab (u := w 1) (v := w 2) (m := w 0 + w 3) (by linarith only [hw])
  have h₂ := recover_pair hab (u := w 2) (v := w 3) (m := w 0 + w 1) (by linarith only [hw])
  funext j
  fin_cases k
  · change weights a b 0 (combine (vertices a b 0) w) j = w j
    rw [combine_first]
    fin_cases j <;> simp [weights, cb, h₀.1, h₀.2] <;> rfl
  · change weights a b 1 (combine (vertices a b 1) w) j = w j
    rw [combine_middle]
    fin_cases j <;> simp [weights, ca, cb, h₁.1, h₁.2] <;> rfl
  · change weights a b 2 (combine (vertices a b 2) w) j = w j
    rw [combine_last]
    fin_cases j <;> simp [weights, ca, h₂.1, h₂.2] <;> rfl

/-- All three tetrahedra are nondegenerate. -/
theorem affineIndependent_vertices {a b : ℝ} (ha : 0 < a) (hab : a < b) (k : Fin 3) :
    AffineIndependent ℝ (vertices a b k) := by
  rw [affineIndependent_iff_eq_of_fintype_affineCombination_eq]
  intro w₁ w₂ h₁ h₂ h
  rw [Finset.affineCombination_eq_linear_combination _ _ _ h₁,
    Finset.affineCombination_eq_linear_combination _ _ _ h₂] at h
  rw [← weights_combine ha hab k h₁, ← weights_combine ha hab k h₂]
  exact congrArg (weights a b k) h

private theorem exists_weights_of_mem_tetrahedron {a b : ℝ} {k : Fin 3} {p : Space}
    (hp : p ∈ tetrahedron a b k) :
    ∃ w : Fin 4 → ℝ, (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = 1 ∧
      combine (vertices a b k) w = p := by
  classical
  rw [tetrahedron, convexHull_range_eq_exists_affineCombination] at hp
  obtain ⟨s, w, h₀, h₁, he⟩ := hp
  rw [Finset.affineCombination_eq_linear_combination _ _ _ h₁] at he
  let w' : Fin 4 → ℝ := fun j => if j ∈ s then w j else 0
  refine ⟨w', ?_, ?_, ?_⟩
  · intro j
    by_cases hj : j ∈ s <;> simp [w', hj, h₀]
  · rw [← Finset.sum_subset (Finset.subset_univ s)]
    · exact (Finset.sum_congr rfl fun j hj => if_pos hj).trans h₁
    · intro j _ hj
      simp [w', hj]
  · unfold combine
    rw [← Finset.sum_subset (Finset.subset_univ s)]
    · exact (Finset.sum_congr rfl fun j hj => by simp [w', hj]).trans he
    · intro j _ hj
      simp [w', hj]

theorem mem_tetrahedron_iff_weights {a b : ℝ} (ha : 0 < a) (hab : a < b) {k : Fin 3}
    {p : Space} : p ∈ tetrahedron a b k ↔ ∀ j, 0 ≤ weights a b k p j := by
  constructor
  · intro hp
    obtain ⟨w, h₀, h₁, rfl⟩ := exists_weights_of_mem_tetrahedron hp
    simpa only [weights_combine ha hab k h₁] using h₀
  · intro hw
    exact mem_convexHull_of_exists_fintype _ _ hw (sum_weights hab k p)
      (fun j => mem_range_self j) (combine_weights ha hab k p)

private theorem nonnegative_of_tetrahedron {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {k : Fin 3} {p : Space} (hp : p ∈ tetrahedron a b k) : Nonnegative p := by
  obtain ⟨w, h₀, _, rfl⟩ := exists_weights_of_mem_tetrahedron hp
  intro j
  rw [combination_coordinate]
  apply Finset.sum_nonneg
  intro i _
  refine mul_nonneg (h₀ i) ?_
  have hb := ha.trans hab
  fin_cases k <;> fin_cases i <;> simp only [vertices, Matrix.cons_val_zero',
    Matrix.cons_val_succ', axis_nonneg ha.le, axis_nonneg hb.le]

private theorem forall_four {P : Fin 4 → Prop} :
    (∀ j, P j) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 := by
  refine ⟨fun h => ⟨h 0, h 1, h 2, h 3⟩, ?_⟩
  rintro ⟨h₀, h₁, h₂, h₃⟩ j
  fin_cases j
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃

theorem mem_tetrahedron_iff_cuts {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {k : Fin 3} {p : Space} :
    p ∈ tetrahedron a b k ↔
      Nonnegative p ∧ cut a b k.castSucc p ≤ 1 ∧ 1 ≤ cut a b k.succ p := by
  have hb := ha.trans hab
  have calc_cut (h : Nonnegative p) :
      (∀ j, 0 ≤ weights a b k p j) ↔
        cut a b k.castSucc p ≤ 1 ∧ 1 ≤ cut a b k.succ p := by
    fin_cases k
    · change (∀ j, 0 ≤ weights a b 0 p j) ↔ cut a b 0 p ≤ 1 ∧ 1 ≤ cut a b 1 p
      simp [forall_four, weights, add_div, lower_nonneg_iff hb hab, upper_nonneg_iff ha hab,
        div_nonneg (h 1) hb.le, div_nonneg (h 2) hb.le]
      constructor <;> rintro ⟨hl, hu⟩ <;> constructor <;> linarith only [hl, hu]
    · change (∀ j, 0 ≤ weights a b 1 p j) ↔ cut a b 1 p ≤ 1 ∧ 1 ≤ cut a b 2 p
      simp [forall_four, weights, lower_nonneg_iff hb hab, upper_nonneg_iff ha hab,
        div_nonneg (h 0) ha.le, div_nonneg (h 2) hb.le]
      constructor <;> rintro ⟨hl, hu⟩ <;> constructor <;> linarith only [hl, hu]
    · change (∀ j, 0 ≤ weights a b 2 p j) ↔ cut a b 2 p ≤ 1 ∧ 1 ≤ cut a b 3 p
      simp [forall_four, weights, add_div, lower_nonneg_iff hb hab, upper_nonneg_iff ha hab,
        div_nonneg (h 0) ha.le, div_nonneg (h 1) ha.le]
  constructor
  · intro hp
    exact ⟨nonnegative_of_tetrahedron ha hab hp,
      (calc_cut (nonnegative_of_tetrahedron ha hab hp)).mp
        ((mem_tetrahedron_iff_weights ha hab).mp hp)⟩
  · rintro ⟨h, hc⟩
    exact (mem_tetrahedron_iff_weights ha hab).mpr ((calc_cut h).mpr hc)

private theorem cuts_increase {a b : ℝ} (ha : 0 < a) (hab : a < b) {p : Space}
    (hp : Nonnegative p) :
    cut a b 0 p ≤ cut a b 1 p ∧ cut a b 1 p ≤ cut a b 2 p ∧ cut a b 2 p ≤ cut a b 3 p := by
  have h (j : Fin 3) : p j / b ≤ p j / a :=
    div_le_div_of_nonneg_left (hp j) ha hab.le
  simp only [cut_zero, cut_one, cut_two, cut_three, add_div]
  exact ⟨by linarith [h 0], by linarith [h 1], by linarith [h 2]⟩

/-- The three tetrahedra cover the frustum. The proof uses the ordered cuts directly. -/
theorem frustum_eq_union {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    frustum a b = ⋃ k, tetrahedron a b k := by
  have hb := ha.trans hab
  ext p
  simp only [mem_iUnion]
  constructor
  · rintro ⟨hn, hl, hu⟩
    have h0 : cut a b 0 p ≤ 1 := (div_le_iff₀ hb).mpr (by simpa using hu)
    have h3 : 1 ≤ cut a b 3 p := (le_div_iff₀ ha).mpr (by simpa using hl)
    by_cases h1 : 1 ≤ cut a b 1 p
    · exact ⟨0, (mem_tetrahedron_iff_cuts ha hab).mpr ⟨hn, h0, h1⟩⟩
    by_cases h2 : 1 ≤ cut a b 2 p
    · exact ⟨1, (mem_tetrahedron_iff_cuts ha hab).mpr ⟨hn, (le_of_not_ge h1), h2⟩⟩
    · exact ⟨2, (mem_tetrahedron_iff_cuts ha hab).mpr ⟨hn, (le_of_not_ge h2), h3⟩⟩
  · rintro ⟨k, hk⟩
    obtain ⟨hn, hl, hu⟩ := (mem_tetrahedron_iff_cuts ha hab).mp hk
    obtain ⟨h01, h12, h23⟩ := cuts_increase ha hab hn
    have h0 : cut a b 0 p ≤ 1 := by
      fin_cases k
      · exact hl
      · exact h01.trans hl
      · exact h01.trans (h12.trans hl)
    have h3 : 1 ≤ cut a b 3 p := by
      fin_cases k
      · exact hu.trans (h12.trans h23)
      · exact hu.trans h23
      · exact hu
    exact ⟨hn, by simpa using (le_div_iff₀ ha).mp h3,
      by simpa using (div_le_iff₀ hb).mp h0⟩

private theorem mem_convexHull_of_supported {ι : Type*} [Fintype ι]
    {v : ι → Space} {w : ι → ℝ} {s : Set Space} {p : Space}
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) (hp : ∑ i, w i • v i = p)
    (hs : ∀ i, w i ≠ 0 → v i ∈ s) : p ∈ convexHull ℝ s := by
  classical
  let support := Finset.univ.filter (fun i => w i ≠ 0)
  have hz (i : ι) (hi : i ∉ support) : w i = 0 := by simpa [support] using hi
  have ht : ∑ i ∈ support, w i = 1 := by
    rw [Finset.sum_subset (Finset.subset_univ support) (fun i _ hi => hz i hi), hsum]
  have he : ∑ i ∈ support, w i • v i = p := by
    rw [Finset.sum_subset (Finset.subset_univ support) (fun i _ hi => by simp [hz i hi]), hp]
  rw [← he, ← Finset.centerMass_eq_of_sum_1 _ _ ht]
  exact support.centerMass_mem_convexHull (fun i _ => hw i) (by simp [ht])
    (fun i hi => hs i (Finset.mem_filter.mp hi).2)

private theorem mem_hull_of_tetrahedron_weights {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {k : Fin 3} {p : Space} {s : Set Space} (hp : p ∈ tetrahedron a b k)
    (hs : ∀ i, weights a b k p i ≠ 0 → vertices a b k i ∈ s) : p ∈ convexHull ℝ s :=
  mem_convexHull_of_supported ((mem_tetrahedron_iff_weights ha hab).mp hp)
    (sum_weights hab k p) (combine_weights ha hab k p) hs

private theorem lower_eq_zero {a b x m : ℝ} (hb : 0 < b) (h : m + x / b = 1) :
    lower a b x m = 0 := by
  have hx := (div_eq_iff hb.ne').mp (show x / b = 1 - m by linarith)
  simp [lower, hx, mul_comm b (1 - m)]

private theorem range_first (a b : ℝ) :
    range (vertices a b 0) = {axis a 0, axis b 0, axis b 1, axis b 2} := by
  simp [vertices]
  ext p
  simp only [mem_insert_iff, mem_singleton_iff]
  tauto

private theorem range_middle (a b : ℝ) :
    range (vertices a b 1) = {axis a 0, axis a 1, axis b 1, axis b 2} := by
  simp [vertices]
  ext p
  simp only [mem_insert_iff, mem_singleton_iff]
  tauto

private theorem range_last (a b : ℝ) :
    range (vertices a b 2) = {axis a 0, axis a 1, axis a 2, axis b 2} := by
  simp [vertices]
  ext p
  simp only [mem_insert_iff, mem_singleton_iff]
  tauto

/-- The first two tetrahedra meet along the triangle with vertices A₀, B₁ and B₂. -/
theorem first_inter_middle {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    tetrahedron a b 0 ∩ tetrahedron a b 1 = convexHull ℝ {axis a 0, axis b 1, axis b 2} := by
  apply Subset.antisymm
  · rintro p ⟨hp₀, hp₁⟩
    have h := le_antisymm ((mem_tetrahedron_iff_cuts ha hab).mp hp₁).2.1
      ((mem_tetrahedron_iff_cuts ha hab).mp hp₀).2.2
    have hzero : weights a b 1 p 1 = 0 := by
      apply lower_eq_zero (ha.trans hab)
      change cut a b 1 p = 1 at h
      simp only [cut_one] at h
      linarith only [h]
    refine mem_hull_of_tetrahedron_weights ha hab hp₁ (fun i hi => ?_)
    fin_cases i <;> first | exact (hi hzero).elim | simp [vertices]
  · intro p hp
    constructor
    · apply convexHull_mono _ hp
      rw [range_first]
      intro v hv
      simp only [mem_insert_iff, mem_singleton_iff] at hv ⊢
      tauto
    · apply convexHull_mono _ hp
      rw [range_middle]
      intro v hv
      simp only [mem_insert_iff, mem_singleton_iff] at hv ⊢
      tauto

/-- The first and last tetrahedra meet along the edge with endpoints A₀ and B₂. -/
theorem first_inter_last {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    tetrahedron a b 0 ∩ tetrahedron a b 2 = convexHull ℝ {axis a 0, axis b 2} := by
  apply Subset.antisymm
  · rintro p ⟨hp₀, hp₂⟩
    obtain ⟨hn, _, hl⟩ := (mem_tetrahedron_iff_cuts ha hab).mp hp₀
    have hu := ((mem_tetrahedron_iff_cuts ha hab).mp hp₂).2.1
    have hm := (cuts_increase ha hab hn).2.1
    have he₁ : cut a b 1 p = 1 := le_antisymm (hm.trans hu) hl
    have he₂ : cut a b 2 p = 1 := le_antisymm hu (hl.trans hm)
    have hcoord : p 1 = 0 := by
      have he : p 1 / a = p 1 / b := by
        simp only [cut_one, cut_two] at he₁ he₂
        linarith only [he₁, he₂]
      have he' : p 1 * b = p 1 * a := (div_eq_div_iff ha.ne' (ha.trans hab).ne').mp he
      have hz : p 1 * (b - a) = 0 := by linarith only [he']
      exact (mul_eq_zero.mp hz).resolve_right (sub_pos.mpr hab).ne'
    have hzero₁ : weights a b 2 p 1 = 0 := by simp [weights, hcoord]
    have hzero₂ : weights a b 2 p 2 = 0 := by
      exact lower_eq_zero (ha.trans hab) he₂
    refine mem_hull_of_tetrahedron_weights ha hab hp₂ (fun i hi => ?_)
    fin_cases i <;> first | exact (hi hzero₁).elim | exact (hi hzero₂).elim | simp [vertices]
  · intro p hp
    constructor
    · apply convexHull_mono _ hp
      rw [range_first]
      intro v hv
      simp only [mem_insert_iff, mem_singleton_iff] at hv ⊢
      tauto
    · apply convexHull_mono _ hp
      rw [range_last]
      intro v hv
      simp only [mem_insert_iff, mem_singleton_iff] at hv ⊢
      tauto

/-- The middle and last tetrahedra meet along the triangle with vertices A₀, A₁ and B₂. -/
theorem middle_inter_last {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    tetrahedron a b 1 ∩ tetrahedron a b 2 = convexHull ℝ {axis a 0, axis a 1, axis b 2} := by
  apply Subset.antisymm
  · rintro p ⟨hp₁, hp₂⟩
    have h := le_antisymm ((mem_tetrahedron_iff_cuts ha hab).mp hp₂).2.1
      ((mem_tetrahedron_iff_cuts ha hab).mp hp₁).2.2
    have hzero : weights a b 2 p 2 = 0 := lower_eq_zero (ha.trans hab) h
    refine mem_hull_of_tetrahedron_weights ha hab hp₂ (fun i hi => ?_)
    fin_cases i <;> first | exact (hi hzero).elim | simp [vertices]
  · intro p hp
    constructor
    · apply convexHull_mono _ hp
      rw [range_middle]
      intro v hv
      simp only [mem_insert_iff, mem_singleton_iff] at hv ⊢
      tauto
    · apply convexHull_mono _ hp
      rw [range_last]
      intro v hv
      simp only [mem_insert_iff, mem_singleton_iff] at hv ⊢
      tauto

/-- A coordinate plane containing one side of the frustum. -/
def sidePlane (k : Fin 3) : Set Space := {p | p k = 0}

private theorem hull_section {s : Set Space} (k : Fin 3) (hs : ∀ v ∈ s, 0 ≤ v k) :
    convexHull ℝ s ∩ sidePlane k = convexHull ℝ (s ∩ sidePlane k) := by
  apply Subset.antisymm
  · rintro p ⟨hp, hp₀⟩
    obtain ⟨ι, _, w, v, hw, hsum, hv, he⟩ := mem_convexHull_iff_exists_fintype.mp hp
    have hcoord : ∑ i, w i * v i k = p k := by
      simpa only [map_sum, map_smul, smul_eq_mul, PiLp.projₗ_apply] using
        congrArg (EuclideanSpace.projₗ k) he
    have hzero : ∑ i, w i * v i k = 0 := hcoord.trans hp₀
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => mul_nonneg (hw i) (hs _ (hv i)))).mp hzero
    exact mem_convexHull_of_supported hw hsum he fun i hi =>
      ⟨hv i, (mul_eq_zero.mp (hterm i (Finset.mem_univ i))).resolve_left hi⟩
  · intro p hp
    refine ⟨convexHull_mono inter_subset_left hp, ?_⟩
    obtain ⟨ι, _, w, v, _, _, hv, he⟩ := mem_convexHull_iff_exists_fintype.mp hp
    have hcoord : ∑ i, w i * v i k = p k := by
      simpa only [map_sum, map_smul, smul_eq_mul, PiLp.projₗ_apply] using
        congrArg (EuclideanSpace.projₗ k) he
    have hzero (i : ι) : v i k = 0 := (hv i).2
    change p k = 0
    rw [← hcoord]
    simp only [hzero, mul_zero, Finset.sum_const_zero]

private theorem range_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (i k : Fin 3) :
    ∀ p ∈ range (vertices a b i), 0 ≤ p k := by
  rintro p ⟨j, rfl⟩
  fin_cases i <;> fin_cases j <;> simp only [vertices, Matrix.cons_val_zero',
    Matrix.cons_val_succ', axis_nonneg ha, axis_nonneg hb]

private theorem tetrahedron_section {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (i k : Fin 3) :
    tetrahedron a b i ∩ sidePlane k =
      convexHull ℝ (range (vertices a b i) ∩ sidePlane k) :=
  hull_section k (range_nonneg ha hb i k)

private theorem insert_section {s : Set Space} (v : Space) (k : Fin 3) :
    insert v s ∩ sidePlane k =
      if v k = 0 then insert v (s ∩ sidePlane k) else s ∩ sidePlane k := by
  by_cases hv : v k = 0
  · rw [if_pos hv, insert_inter_of_mem (show v ∈ sidePlane k from hv)]
  · rw [if_neg hv, insert_inter_of_notMem (show v ∉ sidePlane k from hv)]

private theorem singleton_section (v : Space) (k : Fin 3) :
    {v} ∩ sidePlane k = if v k = 0 then {v} else ∅ := by
  by_cases hv : v k = 0
  · rw [if_pos hv]
    exact inter_eq_left.mpr (singleton_subset_iff.mpr hv)
  · rw [if_neg hv]
    ext p
    simp only [mem_inter_iff, mem_singleton_iff, mem_empty_iff_false, iff_false]
    rintro ⟨rfl, hp⟩
    exact hv hp

private theorem sections_first {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    range (vertices a b 0) ∩ sidePlane 0 = {axis b 1, axis b 2} ∧
    range (vertices a b 0) ∩ sidePlane 1 = {axis a 0, axis b 0, axis b 2} ∧
    range (vertices a b 0) ∩ sidePlane 2 = {axis a 0, axis b 0, axis b 1} := by
  rw [range_first]
  simp [insert_section, singleton_section, ha, hb]

private theorem sections_middle {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    range (vertices a b 1) ∩ sidePlane 0 = {axis a 1, axis b 1, axis b 2} ∧
    range (vertices a b 1) ∩ sidePlane 1 = {axis a 0, axis b 2} ∧
    range (vertices a b 1) ∩ sidePlane 2 = {axis a 0, axis a 1, axis b 1} := by
  rw [range_middle]
  simp [insert_section, singleton_section, ha, hb]

private theorem sections_last {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    range (vertices a b 2) ∩ sidePlane 0 = {axis a 1, axis a 2, axis b 2} ∧
    range (vertices a b 2) ∩ sidePlane 1 = {axis a 0, axis a 2, axis b 2} ∧
    range (vertices a b 2) ∩ sidePlane 2 = {axis a 0, axis a 1} := by
  rw [range_last]
  simp [insert_section, singleton_section, ha, hb]

private theorem frustum_section {a b : ℝ} (ha : 0 < a) (hab : a < b) (k : Fin 3) :
    frustum a b ∩ sidePlane k =
      (convexHull ℝ (range (vertices a b 0) ∩ sidePlane k) ∪
        convexHull ℝ (range (vertices a b 1) ∩ sidePlane k)) ∪
        convexHull ℝ (range (vertices a b 2) ∩ sidePlane k) := by
  simp only [frustum_eq_union ha hab, iUnion_inter]
  simp_rw [tetrahedron_section ha.le (ha.trans hab).le]
  ext p
  simp only [mem_iUnion, mem_union]
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    · exact Or.inl (Or.inl hi)
    · exact Or.inl (Or.inr hi)
    · exact Or.inr hi
  · rintro ((h | h) | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩

/-- The side triangle adjacent to the outer edge BᵢBⱼ. -/
def outerTriangle (a b : ℝ) (i j : Fin 3) : Set Space :=
  convexHull ℝ {axis a i, axis b i, axis b j}

/-- The side triangle adjacent to the inner edge AᵢAⱼ. -/
def innerTriangle (a b : ℝ) (i j : Fin 3) : Set Space :=
  convexHull ℝ {axis a i, axis a j, axis b j}

private theorem outerTriangle_eq_section {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {i j k : Fin 3} (hij : i < j) (hik : i ≠ k) (hjk : j ≠ k) :
    outerTriangle a b i j = tetrahedron a b i ∩ sidePlane k := by
  have hb := ha.trans hab
  rw [outerTriangle, tetrahedron_section ha.le hb.le]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [Fin.lt_def, Fin.ext_iff] at hij hik hjk
  all_goals simp only [fin3_mk_zero, fin3_mk_one, fin3_mk_two]
  · rw [(sections_first ha.ne' hb.ne').2.2]
  · rw [(sections_first ha.ne' hb.ne').2.1]
  · rw [(sections_middle ha.ne' hb.ne').1]

private theorem innerTriangle_eq_section {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {i j k : Fin 3} (hij : i < j) (hik : i ≠ k) (hjk : j ≠ k) :
    innerTriangle a b i j = tetrahedron a b j ∩ sidePlane k := by
  have hb := ha.trans hab
  rw [innerTriangle, tetrahedron_section ha.le hb.le]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [Fin.lt_def, Fin.ext_iff] at hij hik hjk
  all_goals simp only [fin3_mk_zero, fin3_mk_one, fin3_mk_two]
  · rw [(sections_middle ha.ne' hb.ne').2.2]
  · rw [(sections_last ha.ne' hb.ne').2.1]
  · rw [(sections_last ha.ne' hb.ne').1]

/-- Each side of the frustum is covered by the two prescribed triangles. -/
theorem side_eq_triangles {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {i j k : Fin 3} (hij : i < j) (hik : i ≠ k) (hjk : j ≠ k) :
    frustum a b ∩ sidePlane k = outerTriangle a b i j ∪ innerTriangle a b i j := by
  have hb := ha.trans hab
  rw [frustum_section ha hab, outerTriangle, innerTriangle]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [Fin.lt_def, Fin.ext_iff] at hij hik hjk
  all_goals simp only [fin3_mk_zero, fin3_mk_one, fin3_mk_two]
  · rw [(sections_first ha.ne' hb.ne').2.2, (sections_middle ha.ne' hb.ne').2.2,
      (sections_last ha.ne' hb.ne').2.2]
    apply union_eq_left.mpr
    apply Subset.trans (convexHull_mono ?_) subset_union_right
    intro p hp
    simp only [mem_insert_iff, mem_singleton_iff] at hp ⊢
    tauto
  · rw [(sections_first ha.ne' hb.ne').2.1, (sections_middle ha.ne' hb.ne').2.1,
      (sections_last ha.ne' hb.ne').2.1]
    congr 1
    apply union_eq_left.mpr
    apply convexHull_mono
    intro p hp
    simp only [mem_insert_iff, mem_singleton_iff] at hp ⊢
    tauto
  · rw [(sections_first ha.ne' hb.ne').1, (sections_middle ha.ne' hb.ne').1,
      (sections_last ha.ne' hb.ne').1]
    congr 1
    apply union_eq_right.mpr
    apply convexHull_mono
    intro p hp
    simp only [mem_insert_iff, mem_singleton_iff] at hp ⊢
    tauto

/-- For i < j the common edge on the side is exactly the diagonal AᵢBⱼ. -/
theorem side_diagonal {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {i j k : Fin 3} (hij : i < j) (hik : i ≠ k) (hjk : j ≠ k) :
    outerTriangle a b i j ∩ innerTriangle a b i j = segment ℝ (axis a i) (axis b j) := by
  have hb := ha.trans hab
  rw [outerTriangle_eq_section ha hab hij hik hjk, innerTriangle_eq_section ha hab hij hik hjk]
  rw [show (tetrahedron a b i ∩ sidePlane k) ∩ (tetrahedron a b j ∩ sidePlane k) =
      (tetrahedron a b i ∩ tetrahedron a b j) ∩ sidePlane k by
    ext p
    simp only [mem_inter_iff]
    tauto]
  rw [← convexHull_pair]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [Fin.lt_def, Fin.ext_iff] at hij hik hjk
  all_goals simp only [fin3_mk_zero, fin3_mk_one, fin3_mk_two]
  · rw [first_inter_middle ha hab, hull_section]
    · simp [insert_section, singleton_section, hb.ne']
    · intro p hp
      simp only [mem_insert_iff, mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl <;> first | exact axis_nonneg ha.le _ _ |
        exact axis_nonneg hb.le _ _
  · rw [first_inter_last ha hab, hull_section]
    · simp [insert_section, singleton_section]
    · intro p hp
      simp only [mem_insert_iff, mem_singleton_iff] at hp
      rcases hp with rfl | rfl <;> first | exact axis_nonneg ha.le _ _ |
        exact axis_nonneg hb.le _ _
  · rw [middle_inter_last ha hab, hull_section]
    · simp [insert_section, singleton_section, ha.ne']
    · intro p hp
      simp only [mem_insert_iff, mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl <;> first | exact axis_nonneg ha.le _ _ |
        exact axis_nonneg hb.le _ _

end

end CookBorromean.Frustum
