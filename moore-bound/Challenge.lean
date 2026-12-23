module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Walk.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Order.LiminfLimsup

/-! # The Moore deficit at diameter three -/

@[expose] public section

namespace Moore

universe u

def mooreBound (d : ℕ) : ℕ :=
  1 + d * (1 + (d - 1) + (d - 1)^2)

def DiameterAtMostThree {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ u v, ∃ p : G.Walk u v, p.length ≤ 3

def deficit (d n : ℕ) : ℝ :=
  (mooreBound d : ℝ) - (n : ℝ)

def DegreeAtMost {V : Type*} [Fintype V] (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∀ v, Nat.card (G.neighborSet v) ≤ d

def CutoffBound : Prop :=
  ∀ (d : ℕ), 1025 ≤ d →
    ∀ (V : Type u) [Fintype V] [Nonempty V] (G : SimpleGraph V),
      DegreeAtMost G d → DiameterAtMostThree G →
      Real.sqrt ((d : ℝ) - 1) / 8 < deficit d (Fintype.card V)

def EventualBound : Prop :=
  ∀ c : ℝ, 0 < c → c < 1 / (2 * Real.sqrt 2) →
    ∃ D : ℕ, 3 ≤ D ∧ ∀ d : ℕ, D ≤ d →
      ∀ (V : Type u) [Fintype V] [Nonempty V] (G : SimpleGraph V),
        DegreeAtMost G d → DiameterAtMostThree G →
        c * Real.sqrt ((d : ℝ) - 1) < deficit d (Fintype.card V)

def FeasibleOrder (d n : ℕ) : Prop :=
  0 < n ∧ ∃ G : SimpleGraph (Fin n), DegreeAtMost G d ∧ DiameterAtMostThree G

noncomputable def extremalOrder (d : ℕ) : ℕ :=
  sSup {n | FeasibleOrder d n}

def NormalizedDefectLiminfBound : Prop :=
  ((1 / (2 * Real.sqrt 2) : ℝ) : EReal) ≤
    Filter.liminf (fun d : ℕ =>
      ((deficit d (extremalOrder d) / Real.sqrt ((d : ℝ) - 1) : ℝ) : EReal))
      Filter.atTop

def mooreBoundAt (d k : ℕ) : ℕ :=
  1 + d * ∑ j ∈ Finset.range k, (d - 1)^j

def FeasibleOrderAt (d k n : ℕ) : Prop :=
  0 < n ∧ ∃ G : SimpleGraph (Fin n), DegreeAtMost G d ∧
    ∀ u v, ∃ p : G.Walk u v, p.length ≤ k

noncomputable def extremalOrderAt (d k : ℕ) : ℕ :=
  sSup {n | FeasibleOrderAt d k n}

theorem theorem_one : NormalizedDefectLiminfBound ∧
    (⨆ (d : {d : ℕ // 3 ≤ d}) (k : {k : ℕ // 2 ≤ k}),
      (((mooreBoundAt d k : ℝ) - (extremalOrderAt d k : ℝ) : ℝ) : EReal)) = ⊤ := by sorry

theorem extremal_cutoff_bound {d : ℕ} (hd : 1025 ≤ d) :
    Real.sqrt ((d : ℝ) - 1) / 8 < deficit d (extremalOrder d) := by sorry

theorem cutoff_bound : CutoffBound := by sorry

theorem eventual_bound : EventualBound := by sorry

end Moore
