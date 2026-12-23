module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.LiminfLimsup

@[expose] public section

set_option backward.isDefEq.respectTransparency false


namespace Moore

universe u

/-- The degree–diameter Moore bound at diameter three. -/
def mooreBound (d : ℕ) : ℕ :=
  1 + d * (1 + (d - 1) + (d - 1)^2)

/-- A short walk between every pair witnesses both connectedness and the diameter cap. -/
def DiameterAtMostThree {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ u v, ∃ p : G.Walk u v, p.length ≤ 3

/-- The subtraction takes place in the reals, before any proof of the Moore bound. -/
def deficit (d n : ℕ) : ℝ :=
  (mooreBound d : ℝ) - (n : ℝ)

/-- A degree cap phrased using neighbor-set cardinalities. It is independent of the
choice of an adjacency decision procedure. -/
def DegreeAtMost {V : Type*} [Fintype V] (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∀ v, Nat.card (G.neighborSet v) ≤ d

theorem degreeAtMost_iff {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) : DegreeAtMost G d ↔ ∀ v, G.degree v ≤ d := by
  unfold DegreeAtMost
  simp only [Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree]

/-- The explicit per-graph bound proved in Section 3 of the preprint. -/
def CutoffBound : Prop :=
  ∀ (d : ℕ), 1025 ≤ d →
    ∀ (V : Type u) [Fintype V] [Nonempty V] (G : SimpleGraph V),
      DegreeAtMost G d → DiameterAtMostThree G →
      Real.sqrt ((d : ℝ) - 1) / 8 < deficit d (Fintype.card V)

/-- The uniform eventual per-graph bound underlying Theorem 1. -/
def EventualBound : Prop :=
  ∀ c : ℝ, 0 < c → c < 1 / (2 * Real.sqrt 2) →
    ∃ D : ℕ, 3 ≤ D ∧ ∀ d : ℕ, D ≤ d →
      ∀ (V : Type u) [Fintype V] [Nonempty V] (G : SimpleGraph V),
        DegreeAtMost G d → DiameterAtMostThree G →
        c * Real.sqrt ((d : ℝ) - 1) < deficit d (Fintype.card V)

/-- Feasible positive orders at degree cap `d` and diameter at most three. -/
def FeasibleOrder (d n : ℕ) : Prop :=
  0 < n ∧ ∃ G : SimpleGraph (Fin n), DegreeAtMost G d ∧ DiameterAtMostThree G

/-- The extremal order. The Moore bound and a singleton witness make this an attained maximum. -/
noncomputable def extremalOrder (d : ℕ) : ℕ :=
  sSup {n | FeasibleOrder d n}

/-- The liminf inequality in Theorem 1 of the preprint. -/
def NormalizedDefectLiminfBound : Prop :=
  ((1 / (2 * Real.sqrt 2) : ℝ) : EReal) ≤
    Filter.liminf (fun d : ℕ =>
      ((deficit d (extremalOrder d) / Real.sqrt ((d : ℝ) - 1) : ℝ) : EReal))
      Filter.atTop

end Moore
