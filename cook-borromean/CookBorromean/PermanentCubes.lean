module

public import CookBorromean.RelativeTower
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

set_option backward.privateInPublic true
set_option backward.isDefEq.respectTransparency false


open Set MeasureTheory
open scoped BigOperators Topology

namespace CookBorromean.PermanentCubes

noncomputable section

open Blocking

/-- The eight choices of coordinate halves at one subdivision. -/
abbrev Corner := Fin 3 → Bool

def Index : ℕ → Type
  | 0 => Unit
  | n + 1 => Index n × Corner

instance indexFintype : ∀ n, Fintype (Index n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n + 1 => @instFintypeProd _ _ (indexFintype n) inferInstance

def parent (n : ℕ) : Index (n + 1) → Index n := Prod.fst

private theorem card_index (n : ℕ) : Fintype.card (Index n) = 8 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Fintype.card (Index n × Corner) = _
    rw [Fintype.card_prod, ih, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, pow_succ]
    norm_num
    exact (pow_succ (8 : ℕ) n).symm

/-- The total width retained along one axis is `Q.width * (1 + 2⁻ⁿ) / 2`. -/
def width (Q : Cube) (n : ℕ) : ℝ :=
  Q.width * Iteration.budget n * (1 + Iteration.budget n) / 2

private theorem width_pos (Q : Cube) (n : ℕ) : 0 < width Q n := by
  have hp := Iteration.budget_pos n
  have hq := Q.width_pos
  unfold width
  positivity

private theorem width_zero (Q : Cube) : width Q 0 = Q.width := by simp [width]; ring

private theorem width_succ_lt (Q : Cube) (n : ℕ) : width Q (n + 1) < width Q n / 2 := by
  unfold width
  rw [Iteration.budget_succ]
  have h : 0 < Q.width * Iteration.budget n * Iteration.budget n :=
    mul_pos (mul_pos Q.width_pos (Iteration.budget_pos n)) (Iteration.budget_pos n)
  linarith only [h]

private theorem width_le (Q : Cube) (n : ℕ) : width Q n ≤ Q.width * Iteration.budget n := by
  have hb : Iteration.budget n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hc : 0 ≤ Q.width * Iteration.budget n := mul_nonneg Q.width_pos.le (Iteration.budget_pos n).le
  unfold width
  nlinarith only [mul_le_mul_of_nonneg_left hb hc]

private def margin (Q : Cube) (n : ℕ) := (width Q n / 2 - width Q (n + 1)) / 2

private theorem margin_pos (Q : Cube) (n : ℕ) : 0 < margin Q n :=
  half_pos (sub_pos.mpr (width_succ_lt Q n))

private theorem margin_fits (Q : Cube) (n : ℕ) {C : Cube} (h : C.width = width Q n) (a : Corner) :
    2 * margin Q n < (C.child a).width := by
  change 2 * margin Q n < C.width / 2
  rw [h]
  unfold margin
  linarith [width_pos Q (n + 1)]

private def cellWithWidth (Q : Cube) : ∀ n, Index n → {C : Cube // C.width = width Q n}
  | 0, _ => ⟨Q, (width_zero Q).symm⟩
  | n + 1, (i, a) =>
    let C := cellWithWidth Q n i
    ⟨(C.val.child a).shrink (margin Q n) (margin_fits Q n C.property a), by
      change C.val.width / 2 - 2 * margin Q n = width Q (n + 1)
      rw [C.property]
      unfold margin
      ring⟩

def cell (Q : Cube) (n : ℕ) (i : Index n) : Cube := (cellWithWidth Q n i).val

private theorem cell_width (Q : Cube) (n : ℕ) (i : Index n) : (cell Q n i).width = width Q n :=
  (cellWithWidth Q n i).property

private theorem child_core_subset (C : Cube) (a : Corner) : (C.child a).core ⊆ C.core := by
  intro x hx i
  obtain ⟨hl, hu⟩ := hx i
  change (if a i then C.lower i + C.width / 2 else C.lower i) < x i at hl
  change x i < (if a i then C.lower i + C.width / 2 else C.lower i) + C.width / 2 at hu
  change C.lower i < x i ∧ x i < C.lower i + C.width
  cases h : a i <;> simp only [h, Bool.false_eq_true, if_false, if_true] at hl hu <;>
    exact ⟨by linarith [C.width_pos], by linarith [C.width_pos]⟩

theorem nested (Q : Cube) (n : ℕ) (j : Index (n + 1)) :
    (cell Q (n + 1) j).carrier ⊆ (cell Q n (parent n j)).core := by
  rcases j with ⟨i, a⟩
  exact (Cube.shrink_subset_core _ (margin_pos Q n) (margin_fits Q n (cell_width Q n i) a)).trans
    (child_core_subset _ a)

theorem disjoint (Q : Cube) (n : ℕ) :
    Pairwise (fun i j => Disjoint (cell Q n i).carrier (cell Q n j).carrier) := by
  induction n with
  | zero => exact fun i j h => (h (Subsingleton.elim (α := Unit) i j)).elim
  | succ n ih =>
    rintro ⟨i, a⟩ ⟨j, b⟩ h
    by_cases he : i = j
    · subst j
      have hab : a ≠ b := fun he => h (Prod.ext rfl he)
      exact ((cell Q n i).child_core_disjoint hab).mono
        (Cube.shrink_subset_core _ (margin_pos Q n) (margin_fits Q n (cell_width Q n i) a))
        (Cube.shrink_subset_core _ (margin_pos Q n) (margin_fits Q n (cell_width Q n i) b))
    · exact (ih he).mono ((nested Q n (i, a)).trans (Cube.core_subset _))
        ((nested Q n (j, b)).trans (Cube.core_subset _))

def level (Q : Cube) (n : ℕ) : Set Space := ⋃ i, (cell Q n i).carrier

theorem compact_level (Q : Cube) (n : ℕ) : IsCompact (level Q n) :=
  isCompact_iUnion fun i => (cell Q n i).isCompact_carrier

private theorem level_antitone (Q : Cube) : Antitone (level Q) :=
  antitone_nat_of_succ_le fun n x hx => by
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨parent n i, Cube.core_subset _ (nested Q n i hi)⟩

def permanent (Q : Cube) : Set Space := ⋂ n, level Q n

theorem compact_permanent (Q : Cube) : IsCompact (permanent Q) :=
  (compact_level Q 0).of_isClosed_subset (isClosed_iInter fun n => (compact_level Q n).isClosed)
    (iInter_subset _ 0)

theorem volume_cube (Q : Cube) : volume Q.carrier = ENNReal.ofReal (Q.width ^ 3) := by
  let e := (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm
  have he : Q.carrier = e ⁻¹' Icc Q.lower Q.upper := by
    ext x
    constructor
    · intro hx
      exact ⟨fun i => (hx i).1, fun i => (hx i).2⟩
    · intro hx i
      exact ⟨hx.1 i, hx.2 i⟩
  have hm : MeasurableSet (Icc Q.lower Q.upper) := measurableSet_Icc
  rw [he, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).measure_preimage
    hm.nullMeasurableSet, Real.volume_Icc_pi]
  have h (i : Fin 3) : Q.upper i - Q.lower i = Q.width := by unfold Cube.upper; ring
  simp only [h, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.ofReal_pow Q.width_pos.le]

private theorem volume_level (Q : Cube) (n : ℕ) :
    volume (level Q n) = ENNReal.ofReal (((2 : ℝ) ^ n * width Q n) ^ 3) := by
  classical
  unfold level
  rw [measure_iUnion (disjoint Q n) (fun i => (cell Q n i).isCompact_carrier.measurableSet)]
  simp only [volume_cube, cell_width, tsum_fintype, Finset.sum_const, Finset.card_univ, card_index,
    nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1
  push_cast
  rw [mul_pow, ← pow_mul, Nat.mul_comm n 3, pow_mul]
  norm_num

theorem volume_permanent_pos (Q : Cube) : 0 < volume (permanent Q) := by
  have hprod (n : ℕ) : (2 : ℝ) ^ n * Iteration.budget n = 1 := by
    rw [Iteration.budget, ← mul_pow]
    norm_num
  have hwidth (n : ℕ) : Q.width / 2 ≤ (2 : ℝ) ^ n * width Q n := by
    unfold width
    have he : (2 : ℝ) ^ n * (Q.width * Iteration.budget n * (1 + Iteration.budget n) / 2) =
        Q.width * ((2 : ℝ) ^ n * Iteration.budget n) * (1 + Iteration.budget n) / 2 := by ring
    rw [he, hprod, mul_one]
    nlinarith only [mul_nonneg Q.width_pos.le (Iteration.budget_pos n).le]
  have hlevel (n : ℕ) : ENNReal.ofReal ((Q.width / 2) ^ 3) ≤ volume (level Q n) := by
    rw [volume_level]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (half_pos Q.width_pos).le (hwidth n) _)
  have hinf : ENNReal.ofReal ((Q.width / 2) ^ 3) ≤ volume (permanent Q) := by
    unfold permanent
    rw [(level_antitone Q).measure_iInter
      (fun n => (compact_level Q n).measurableSet.nullMeasurableSet)
      ⟨0, (compact_level Q 0).measure_lt_top.ne⟩]
    exact le_iInf hlevel
  exact (ENNReal.ofReal_pos.mpr (pow_pos (half_pos Q.width_pos) _)).trans_le hinf

private def standard (C : Cube) : CollaredCube :=
  ⟨C, Homeomorph.refl Space, AffineCover.identity⟩

private theorem standard_carrier (C : Cube) : (standard C).carrier = C.carrier := by
  change id '' C.carrier = _
  exact image_id _

/-- The cubical positive-volume set is an instance of the relative matching tower. -/
def rooted (Q : Cube) : TowerMatching.RootedCells where
  Index := Index
  finite := indexFintype
  uniqueRoot := inferInstanceAs (Subsingleton Unit)
  root := standard Q
  cell n i := standard (cell Q n i)
  root_eq _ := rfl
  parent := parent
  nested n i := by
    simp only [standard_carrier, Cube.interior_carrier]
    exact nested Q n i
  disjoint n := by simpa only [standard_carrier] using disjoint Q n
  bound n := 3 * Q.width * Iteration.budget n
  bound_nonneg n := mul_nonneg (mul_nonneg (by norm_num) Q.width_pos.le) (Iteration.budget_pos n).le
  summable := (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  cell_dist n i x hx y hy := by
    rw [standard_carrier] at hx hy
    refine ((cell Q n i).dist_le hx hy).trans ?_
    rw [cell_width, mul_assoc]
    exact mul_le_mul_of_nonneg_left (width_le Q n) (by norm_num)

theorem rooted_root_carrier (Q : Cube) : (rooted Q).root.carrier = Q.carrier :=
  standard_carrier Q

theorem rooted_intersection (Q : Cube) :
    (⋂ n, ⋃ i, ((rooted Q).cell n i).carrier) = permanent Q := by
  unfold permanent level
  simp only [rooted, standard_carrier]

end
end CookBorromean.PermanentCubes
