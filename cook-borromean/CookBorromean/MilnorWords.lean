module

public import CookBorromean.BorromeanModel
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public section

set_option backward.isDefEq.respectTransparency false


/-! The signed-word calculation in the geometric formula of Mellor and Melvin.
The arithmetic here is for recorded surface intersections. The topological
invariance of the expression under a link homotopy is a separate assertion. -/

open Set

namespace CookBorromean.Borromean

/-- A crossing with a labeled disk, positive when `positive` is true. -/
structure Letter where
  disk : Fin 3
  positive : Bool

def Letter.weight (a : Fin 3) (x : Letter) : ℤ :=
  if a = x.disk then (if x.positive then 1 else -1) else 0

def Letter.reverse (x : Letter) : Letter := ⟨x.disk, !x.positive⟩

@[simp] theorem Letter.weight_reverse (a : Fin 3) (x : Letter) :
    x.reverse.weight a = -x.weight a := by
  rcases x with ⟨i, p⟩
  cases p <;> simp [Letter.reverse, Letter.weight] <;> split <;> simp_all

def exponent (a : Fin 3) : List Letter → ℤ
  | [] => 0
  | x :: xs => x.weight a + exponent a xs

/-- The degree-two Magnus coefficient with two distinct labels. -/
def pairCoefficient (a b : Fin 3) : List Letter → ℤ
  | [] => 0
  | x :: xs => x.weight a * exponent b xs + pairCoefficient a b xs

@[simp] theorem exponent_append (a : Fin 3) (u v : List Letter) :
    exponent a (u ++ v) = exponent a u + exponent a v := by
  induction u with
  | nil => simp [exponent]
  | cons x xs ih => simp only [List.cons_append, exponent, ih]; ring

theorem pairCoefficient_append (a b : Fin 3) (u v : List Letter) :
    pairCoefficient a b (u ++ v) = pairCoefficient a b u + pairCoefficient a b v +
      exponent a u * exponent b v := by
  induction u with
  | nil => simp [exponent, pairCoefficient]
  | cons x xs ih => simp only [List.cons_append, pairCoefficient, exponent_append, exponent, ih]; ring

/-- Changing the basepoint leaves the mixed coefficient unchanged when both
total exponents vanish. -/
theorem pairCoefficient_rotate {a b : Fin 3} {u v : List Letter}
    (ha : exponent a (u ++ v) = 0) (hb : exponent b (u ++ v) = 0) :
    pairCoefficient a b (u ++ v) = pairCoefficient a b (v ++ u) := by
  rw [exponent_append, add_eq_zero_iff_eq_neg] at ha hb
  rw [pairCoefficient_append, pairCoefficient_append, ha, hb]
  ring

private theorem weight_mul_weight_eq_zero {a b : Fin 3} (hab : a ≠ b) (x : Letter) :
    x.weight a * x.weight b = 0 := by
  by_cases ha : a = x.disk
  · have hb : b ≠ x.disk := fun he => hab (ha.trans he.symm)
    simp [Letter.weight, hb]
  · simp [Letter.weight, ha]

/-- An adjacent pair of inverse letters has zero effect on the mixed coefficient. -/
theorem pairCoefficient_insert_cancel {a b : Fin 3} (hab : a ≠ b)
    (u v : List Letter) (x : Letter) :
    pairCoefficient a b (u ++ [x, x.reverse] ++ v) = pairCoefficient a b (u ++ v) := by
  simp only [pairCoefficient_append, exponent_append, exponent, pairCoefficient,
    Letter.weight_reverse, mul_zero, add_zero, add_neg_cancel]
  nlinarith only [weight_mul_weight_eq_zero hab x]

/-- Transposing two adjacent letters changes the mixed coefficient by their
signed contributions in the two orders. -/
theorem pairCoefficient_swap (a b : Fin 3) (u v : List Letter) (x y : Letter) :
    pairCoefficient a b (u ++ [x, y] ++ v) - pairCoefficient a b (u ++ [y, x] ++ v) =
      x.weight a * y.weight b - y.weight a * x.weight b := by
  simp only [pairCoefficient_append, exponent_append, exponent, pairCoefficient, mul_zero, add_zero]
  ring

/-- Conjugating a letter by a second letter has the corresponding signed effect. -/
theorem pairCoefficient_conjugate {a b : Fin 3} (hab : a ≠ b)
    (u v : List Letter) (x y : Letter) :
    pairCoefficient a b (u ++ [x, y, x.reverse] ++ v) - pairCoefficient a b (u ++ [y] ++ v) =
      x.weight a * y.weight b - y.weight a * x.weight b := by
  simp only [pairCoefficient_append, exponent_append, exponent, pairCoefficient,
    Letter.weight_reverse, mul_zero, add_zero]
  nlinarith only [weight_mul_weight_eq_zero hab x]

/-- The word contribution minus the signed triple-point count for three surfaces. -/
def surfaceExpression (w : Fin 3 → List Letter) (triplePoints : ℤ) : ℤ :=
  pairCoefficient 0 1 (w 2) + pairCoefficient 1 2 (w 0) + pairCoefficient 2 0 (w 1) - triplePoints

private theorem normal_piercedDisk (i : Fin 3) : normalAxis (piercedDisk i) = majorAxis i := by
  fin_cases i <;> rfl

private theorem exp_re (t : ℝ) : ((Circle.exp t : Circle) : ℂ).re = Real.cos t := by
  rw [Circle.coe_exp, Complex.exp_mul_I]
  simp
  rfl

/-- The angular velocity normal to the only other disk the boundary meets. -/
theorem model_crossing_velocity (i : Fin 3) (t : ℝ) :
    HasDerivAt (fun s => model i (Circle.exp s) (normalAxis (piercedDisk i)))
      (2 * -Real.sin t) t := by
  have he : (fun s : ℝ => model i (Circle.exp s) (normalAxis (piercedDisk i))) =
      fun s => 2 * Real.cos s := by
    funext s
    rw [normal_piercedDisk, model_major, exp_re]
  rw [he]
  exact (Real.hasDerivAt_cos t).const_mul 2

private theorem exp_pi_div_two : (Circle.exp (Real.pi / 2) : ℂ) = Complex.I := by
  apply Complex.ext <;> simp

private theorem exp_three_pi_div_two : (Circle.exp (3 * Real.pi / 2) : ℂ) = -Complex.I := by
  have he : 3 * Real.pi / 2 = Real.pi + Real.pi / 2 := by ring
  apply Complex.ext <;> simp [he]

/-- Both boundary crossings are transverse and have opposite signs, in the
order encountered from angle zero. -/
theorem model_crossings (i : Fin 3) :
    model i (Circle.exp (Real.pi / 2)) ∈ disk (piercedDisk i) ∧
    model i (Circle.exp (3 * Real.pi / 2)) ∈ disk (piercedDisk i) ∧
    HasDerivAt (fun s => model i (Circle.exp s) (normalAxis (piercedDisk i)))
      (-2) (Real.pi / 2) ∧
    HasDerivAt (fun s => model i (Circle.exp s) (normalAxis (piercedDisk i)))
      2 (3 * Real.pi / 2) := by
  refine ⟨(model_pierces_disk i _).mpr (Or.inl exp_pi_div_two),
    (model_pierces_disk i _).mpr (Or.inr exp_three_pi_div_two), ?_, ?_⟩
  · simpa using model_crossing_velocity i (Real.pi / 2)
  · have he : 3 * Real.pi / 2 = Real.pi + Real.pi / 2 := by ring
    simpa [he, Real.sin_add] using model_crossing_velocity i (3 * Real.pi / 2)

def modelWords (i : Fin 3) : List Letter := [⟨piercedDisk i, false⟩, ⟨piercedDisk i, true⟩]

theorem modelWords_exponent_zero (i a : Fin 3) : exponent a (modelWords i) = 0 := by
  simp [modelWords, exponent, Letter.weight]
  split <;> simp

/-- The geometric formula evaluated on the signed crossing words and the
one positively oriented triple point of the model disks. -/
theorem model_surfaceExpression :
    surfaceExpression modelWords (Matrix.det (!![0, 0, 1; 1, 0, 0; 0, 1, 0] :
      Matrix (Fin 3) (Fin 3) ℤ)) = -1 := by
  rw [disk_triple_sign]
  decide

/-- Disjoint spanning disks have empty words and no triple points. -/
theorem disjoint_disks_surfaceExpression : surfaceExpression (fun _ => []) 0 = 0 := rfl

/-- The round unlink has spanning disks contained in its separating balls.
Consequently there are no boundary crossings or triple intersections. -/
theorem splitRoundUnlink_disjoint_disks {U : Fin 3 → Loop} (hU : IsSplitRoundUnlink U) :
    ∃ c : Fin 3 → Space, ∃ r : Fin 3 → ℝ,
      let D (i : Fin 3) := Metric.closedBall (c i) (r i) ∩ {p | p 2 = c i 2}
      (∀ i, range (U i) ⊆ D i) ∧
      (∀ i j, i ≠ j → Disjoint (range (U i)) (D j)) ∧ (⋂ i, D i) = ∅ := by
  obtain ⟨c, r, h, hd⟩ := hU
  refine ⟨c, r, ?_, ?_, ?_⟩
  · intro i p hp
    rw [(h i).2.2] at hp
    exact ⟨Metric.mem_closedBall.mpr hp.1.le, hp.2⟩
  · intro i j hij
    apply (hd hij).mono ?_ inter_subset_left
    intro p hp
    rw [(h i).2.2] at hp
    exact Metric.mem_closedBall.mpr hp.1.le
  · apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    exact disjoint_left.mp (hd (show (0 : Fin 3) ≠ 1 by decide))
      (mem_iInter.mp hp 0).1 (mem_iInter.mp hp 1).1

end CookBorromean.Borromean
