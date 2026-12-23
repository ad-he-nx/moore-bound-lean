module

public import CookBorromean.Round0
public import Mathlib.Tactic.FinCases

@[expose] public section

set_option backward.isDefEq.respectTransparency false


namespace CookBorromean

/-- A point written in the three Euclidean coordinates of the manuscript. -/
def point (x y z : ℝ) : Space := !₂[x, y, z]

@[simp] theorem point_x (x y z : ℝ) : point x y z 0 = x := rfl
@[simp] theorem point_y (x y z : ℝ) : point x y z 1 = y := rfl
@[simp] theorem point_z (x y z : ℝ) : point x y z 2 = z := rfl

theorem point_ext {p q : Space} (hx : p 0 = q 0) (hy : p 1 = q 1) (hz : p 2 = q 2) :
    p = q := by
  apply PiLp.ext
  intro i
  fin_cases i
  · exact hx
  · exact hy
  · exact hz

@[simp] theorem point_coordinates (p : Space) : point (p 0) (p 1) (p 2) = p :=
  point_ext (by simp) (by simp) (by simp)

theorem continuous_coordinate (i : Fin 3) : Continuous (fun p : Space => p i) :=
  (EuclideanSpace.proj i).continuous

theorem continuous_point {X : Type*} [TopologicalSpace X] {f g h : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    Continuous (fun p => point (f p) (g p) (h p)) := by
  refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi ?_)
  intro i
  fin_cases i
  · exact hf
  · exact hg
  · exact hh

theorem dist_point_x (x x' y z : ℝ) :
    dist (point x y z) (point x' y z) = |x - x'| := by
  simp [EuclideanSpace.dist_eq, Fin.sum_univ_three, Real.dist_eq, Real.sqrt_sq_eq_abs]

theorem dist_point_y (x y y' z : ℝ) :
    dist (point x y z) (point x y' z) = |y - y'| := by
  simp [EuclideanSpace.dist_eq, Fin.sum_univ_three, Real.dist_eq, Real.sqrt_sq_eq_abs]

end CookBorromean
