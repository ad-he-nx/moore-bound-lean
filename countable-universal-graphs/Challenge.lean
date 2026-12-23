module

public import Mathlib.Basic.Countable.Small
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Computability.PartrecCode
public import Mathlib.Computability.Primrec.List
public import Mathlib.Computability.Reduce
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Logic.Encodable.Basic
public import Mathlib.Tactic

/-! # Countable universal graphs and the size of universal families -/

@[expose] public section

namespace FiniteDiagrams

structure Graph where
  V : Nat → Prop
  E : Nat → Nat → Prop
  ends : ∀ {x y}, E x y → V x ∧ V y
  sym : ∀ {x y}, E x y → E y x
  loop : ∀ x, ¬ E x x

def Finite (G : Graph) := ∃ l : List Nat, ∀ x, G.V x ↔ x ∈ l

structure FinGraph where
  g : Graph
  fin : Finite g

abbrev Constraints := List FinGraph

structure Weak (G H : Graph) (f : Nat → Nat) : Prop where
  vert : ∀ {x}, G.V x → H.V (f x)
  inj : ∀ {x y}, G.V x → G.V y → f x = f y → x = y
  edges : ∀ {x y}, G.E x y → H.E (f x) (f y)

structure Emb (G H : Graph) (f : Nat → Nat) : Prop extends Weak G H f where
  reflect : ∀ {x y}, G.V x → G.V y → H.E (f x) (f y) → G.E x y

def Free (C : Constraints) (G : Graph) := ∀ F, F ∈ C → ∀ f, ¬ Weak F.g G f

def Universal (C : Constraints) (U : Graph) :=
  Free C U ∧ ∀ G, Free C G → ∃ f, Emb G U f

def HasUniversal (C : Constraints) := ∃ U, Universal C U

def empty : Graph where
  V := fun _ => False
  E := fun _ _ => False
  ends := fun e => e.elim
  sym := fun e => e.elim
  loop := fun _ e => e

structure Point (C : Constraints) where
  g : Graph
  free : Free C g
  a : List Nat
  live : ∀ x, x ∈ a → g.V x
  unique : a.Nodup

structure Diagram (C : Constraints) extends Point C where
  fin : Finite g

variable {C : Constraints} {α : Type}

def Point.bare (G : Graph) (ok : Free C G) : Point C :=
  ⟨G, ok, [], fun _ h => False.elim (List.not_mem_nil h), List.nodup_nil⟩

def Over (P Q : Point C) := ∃ f, Emb P.g Q.g f ∧ P.a.map f = Q.a

def Joint (P Q : Point C) := ∃ R, Over P R ∧ Over Q R

def Mark (D B : Diagram C) :=
  ¬ ∃ A : Diagram C, Over D.toPoint A.toPoint ∧ Over B.toPoint A.toPoint

def JointEmbedding (C : Constraints) :=
  ∀ D B : Diagram C, D.a = [] → B.a = [] → ¬ Mark D B

def Split (C : Constraints) :=
  ∃ T : List Bool → Diagram C, ∀ w,
    (∀ b, Over (T w).toPoint (T (b :: w)).toPoint) ∧ Mark (T (false :: w)) (T (true :: w))

def age (P : Point C) (D : Diagram C) := Over D.toPoint P

def Strong (C : Constraints) (U : Graph) :=
  ∀ P Q : Point C, Q.g = U → Joint P Q → Over P Q

def Covers (C : Constraints) (F : α → Graph) :=
  (∀ i, Free C (F i)) ∧ ∀ G, Free C G → ∃ i f, Emb G (F i) f

def Injective {X Y : Type} (f : X → Y) := ∀ ⦃x y⦄, f x = f y → x = y

abbrev Bits := Nat → Bool

structure Ideal (I : Diagram C → Prop) : Prop where
  inhabited : ∃ D, I D
  lower : ∀ D B, I D → Over B.toPoint D.toPoint → I B
  directed : ∀ D B, I D → I B →
    ∃ A, I A ∧ Over D.toPoint A.toPoint ∧ Over B.toPoint A.toPoint

def MaxIdeal (I : Diagram C → Prop) :=
  Ideal I ∧ ∀ J, Ideal J → (∀ D, I D → J D) → ∀ D, J D → I D

def RootIdeal (C : Constraints) :=
  {I : Diagram C → Prop // MaxIdeal I ∧ ∀ D, I D → D.a = []}

def HostFor (a : RootIdeal C) (U : Graph) :=
  (∃ h : Free C U, age (Point.bare U h) = a.val) ∧ Strong C U

theorem universal_iff (C : Constraints) :
    HasUniversal C ↔ Free C empty ∧ JointEmbedding C ∧ ¬ Split C := by sorry

theorem theorem5 (no : ¬ Split C) :
    (∃ U : RootIdeal C → Graph, Covers C U ∧ ∀ a, HostFor a (U a)) ∧
    (∀ (α : Type) (F : α → Graph), Covers C F → ∃ f : RootIdeal C → α, Injective f) := by sorry

theorem continuum_case (sp : Split C) :
    (∃ U : Bits → Graph, Covers C U) ∧
    ∀ (α : Type) (F : α → Graph), Covers C F → ∃ f : Bits → α, Injective f := by sorry

namespace Thresholds

def Packing (C : Constraints) (n : Nat) :=
  ∃ D : Fin n → Diagram C, (∀ i, (D i).a = []) ∧
    ∀ i j, i ≠ j → Mark (D i) (D j)

def AtMost (C : Constraints) (n : Nat) :=
  ∃ (α : Type) (U : α → Graph) (c : α → Fin n), Covers C U ∧ Injective c

theorem threshold (C : Constraints) (n : Nat) :
    AtMost C n ↔ ¬ Split C ∧ ¬ Packing C (n+1) := by sorry

theorem finite_exact (C : Constraints) (n : Nat) :
    (AtMost C (n+1) ∧ ¬ AtMost C n) ↔
      (¬ Split C ∧ Packing C (n+1) ∧ ¬ Packing C (n+2)) := by sorry

theorem infinite_exact (C : Constraints) :
    ((∃ (α : Type) (U : α → Graph) (c : α → Nat), Covers C U ∧ Injective c)
      ∧ ∀ n, ¬ AtMost C n) ↔
    (¬ Split C ∧ ∀ n, Packing C (n+1)) := by sorry

end Thresholds

structure Raw where
  vs : List Nat
  arcs : List (Nat × Nat)
  labels : List Nat := []
  deriving Repr, DecidableEq

namespace Raw

def edge (A : Raw) (x y : Nat) : Bool :=
  decide (x ∈ A.vs ∧ y ∈ A.vs ∧ x ≠ y ∧ ((x,y) ∈ A.arcs ∨ (y,x) ∈ A.arcs))

def graph (A : Raw) : Graph where
  V x := x ∈ A.vs
  E x y := A.edge x y = true
  ends := by
    intro x y e
    simp only [edge, decide_eq_true_eq] at e
    exact ⟨e.1, e.2.1⟩
  sym := by
    intro x y e
    simp only [edge, decide_eq_true_eq] at e ⊢
    exact ⟨e.2.1, e.1, Ne.symm e.2.2.1, e.2.2.2.symm⟩
  loop := by simp [edge]

def finite (A : Raw) : FinGraph := ⟨A.graph, A.vs, fun _ => Iff.rfl⟩

def constraints (C : List Raw) : Constraints := C.map finite

end Raw
end FiniteDiagrams

/- Finite graph encodings from Qiyuan Gu’s CFree development. -/
section
universe u v

namespace CFree

open SimpleGraph

/-- A concrete finite simple graph on `Fin n`, suitable for decidable computations
and `Primcodable` encodings. -/
structure FinGraph where
  n : ℕ
  adj : Fin n → Fin n → Bool
  symm : ∀ i j, adj i j = adj j i
  loopless : ∀ i, adj i i = false

namespace FinGraph

/-- The `SimpleGraph (Fin G.n)` associated to a concrete `FinGraph`. -/
def toSimpleGraph (G : FinGraph) : SimpleGraph (Fin G.n) where
  Adj i j := G.adj i j = true
  symm := ⟨fun i j h => by rw [G.symm]; exact h⟩
  loopless := ⟨fun i h => by rw [G.loopless] at h; exact Bool.false_ne_true h⟩

instance (G : FinGraph) : DecidableRel G.toSimpleGraph.Adj :=
  fun i j => inferInstanceAs (Decidable (G.adj i j = true))

/-- Convert a `FinGraph` to a flat raw representation `(n, list of n*n booleans)`. -/
def toRaw (G : FinGraph) : ℕ × List Bool :=
  (G.n, (List.ofFn fun i : Fin G.n => List.ofFn fun j : Fin G.n => G.adj i j).flatten)

/-- Validity predicate for a raw representation `(n, bs)`. -/
def validRaw (p : ℕ × List Bool) : Bool :=
  let n := p.1
  let bs := p.2
  (bs.length == n * n) &&
  (List.range n).all fun i =>
    (bs.getD (i * n + i) true == false) &&
    (List.range n).all fun j =>
      bs.getD (i * n + j) false == bs.getD (j * n + i) false

/-- A `FinGraph` is connected if its underlying `SimpleGraph` is connected (nonempty and
preconnected). -/
def Connected (G : FinGraph) : Prop := G.toSimpleGraph.Connected

/-- A `FinGraph` has at least one edge. -/
def HasEdge (G : FinGraph) : Prop := ∃ i j : Fin G.n, G.toSimpleGraph.Adj i j

end FinGraph

def AvoidsFin {V : Type*} (C : List FinGraph) (G : SimpleGraph V) : Prop :=
  ∀ F ∈ C, F.toSimpleGraph.Free G

def IsStrongUniversal (C : List FinGraph) (U_V : Type) (U : SimpleGraph U_V) : Prop :=
  Countable U_V ∧ AvoidsFin C U ∧
    ∀ (V : Type) [Countable V] (G : SimpleGraph V), AvoidsFin C G → Nonempty (G ↪g U)

def HasStrongUniversal (C : List FinGraph) : Prop :=
  ∃ (U_V : Type) (U : SimpleGraph U_V), IsStrongUniversal C U_V U

end CFree
end

namespace CFree

/-! ### First-Order Arithmetic with a Function Oracle -/

/-- Terms in first-order Peano arithmetic with a unary function oracle `f : ℕ → ℕ`
and `k` free number variables. -/
inductive ArithTerm (k : ℕ) : Type
  | var (i : Fin k) : ArithTerm k
  | zero : ArithTerm k
  | one : ArithTerm k
  | add (t₁ t₂ : ArithTerm k) : ArithTerm k
  | mul (t₁ t₂ : ArithTerm k) : ArithTerm k
  | oracle (t : ArithTerm k) : ArithTerm k

/-- Evaluate an `ArithTerm k` given oracle `f : ℕ → ℕ` and variable assignment `env : Fin k → ℕ`. -/
def ArithTerm.eval {k : ℕ} (f : ℕ → ℕ) (env : Fin k → ℕ) : ArithTerm k → ℕ
  | .var i => env i
  | .zero => 0
  | .one => 1
  | .add t₁ t₂ => t₁.eval f env + t₂.eval f env
  | .mul t₁ t₂ => t₁.eval f env * t₂.eval f env
  | .oracle t => f (t.eval f env)

/-- First-order arithmetic formulas with a unary function oracle `f : ℕ → ℕ`
and `k` free number variables. -/
inductive ArithFormula : ℕ → Type
  | eq {k : ℕ} (t₁ t₂ : ArithTerm k) : ArithFormula k
  | lt {k : ℕ} (t₁ t₂ : ArithTerm k) : ArithFormula k
  | not {k : ℕ} (φ : ArithFormula k) : ArithFormula k
  | and {k : ℕ} (φ ψ : ArithFormula k) : ArithFormula k
  | or {k : ℕ} (φ ψ : ArithFormula k) : ArithFormula k
  | all {k : ℕ} (φ : ArithFormula (k + 1)) : ArithFormula k
  | ex {k : ℕ} (φ : ArithFormula (k + 1)) : ArithFormula k

/-- Evaluate an `ArithFormula k` in `(ℕ, 0, 1, +, *, f)`. -/
def ArithFormula.eval (f : ℕ → ℕ) : ∀ {k : ℕ}, (Fin k → ℕ) → ArithFormula k → Prop
  | _, env, .eq t₁ t₂ => t₁.eval f env = t₂.eval f env
  | _, env, .lt t₁ t₂ => t₁.eval f env < t₂.eval f env
  | _, env, .not φ => ¬ φ.eval f env
  | _, env, .and φ ψ => φ.eval f env ∧ ψ.eval f env
  | _, env, .or φ ψ => φ.eval f env ∨ ψ.eval f env
  | _, env, .all φ => ∀ x : ℕ, φ.eval f (Fin.cons x env)
  | _, env, .ex φ => ∃ x : ℕ, φ.eval f (Fin.cons x env)

/-- An index set `A : ℕ → Prop` belongs to `Π¹₁` if it is definable by a universal function
quantifier followed by an arithmetic formula. -/
def IsPi11 (A : ℕ → Prop) : Prop :=
  ∃ φ : ArithFormula 1, ∀ e : ℕ, A e ↔ ∀ f : ℕ → ℕ, φ.eval f ![e]

end CFree

namespace UP0533

open SimpleGraph CFree

abbrev Family := List CFree.FinGraph

def diagram (F : CFree.FinGraph) : FiniteDiagrams.Raw where
  vs := List.range F.n
  arcs := (List.finRange F.n).flatMap fun i =>
    ((List.finRange F.n).filter (F.adj i)).map fun j => (i.val, j.val)

def translate (C : Family) := FiniteDiagrams.Raw.constraints (C.map diagram)

def Passes (C : Family) : Prop :=
  FiniteDiagrams.Free (translate C) FiniteDiagrams.empty ∧
  FiniteDiagrams.JointEmbedding (translate C) ∧ ¬ FiniteDiagrams.Split (translate C)

def HasClique (F : CFree.FinGraph) (s : ℕ) :=
  ∃ f : Fin s ↪ Fin F.n, ∀ i j, i ≠ j → F.toSimpleGraph.Adj (f i) (f j)

def Restricted (s : ℕ) (F : CFree.FinGraph) :=
  F.Connected ∧ F.HasEdge ∧ HasClique F s ∧
    F.toSimpleGraph.radius ≤ 3 ∧ F.toSimpleGraph.ediam ≤ 6

def Promise (s : ℕ) (C : Family) : Prop := ∀ F ∈ C, Restricted s F

open FiniteDiagrams

def NeedsContinuum (C : Family) : Prop :=
  (∃ U : Bits → FiniteDiagrams.Graph, Covers (translate C) U) ∧
  ∀ (ι : Type) (U : ι → FiniteDiagrams.Graph), Covers (translate C) U →
    ∃ f : Bits → ι, FiniteDiagrams.Injective f

theorem criterion_iff (C : Family) : CFree.HasStrongUniversal C ↔ Passes C := by sorry

namespace Matrix

/-- The code is the order followed by the flattened Boolean adjacency matrix.
Decoding is specified on all natural numbers, including invalid codes. -/
def MatrixCode (c : Primcodable CFree.FinGraph) : Prop :=
  (∀ G, c.toEncodable.encode G = Encodable.encode G.toRaw) ∧
  ∀ n, (c.toEncodable.decode n).map CFree.FinGraph.toRaw =
    (Encodable.decode n : Option {p : ℕ × List Bool // CFree.FinGraph.validRaw p = true}).map Subtype.val

def Index [Primcodable CFree.FinGraph] (n : ℕ) : Prop :=
  ∃ C : Family, Encodable.decode n = some C ∧ Passes C

theorem pi11_complete (s : ℕ) :
    ∃ c : Primcodable CFree.FinGraph, MatrixCode c ∧
      (letI := c
       IsPi11 Index ∧
       ∀ A : ℕ → Prop, IsPi11 A →
         ∃ f : ℕ → Family, Primrec f ∧ (∀ n, Promise s (f n)) ∧
           (∀ n, A n ↔ Index (Encodable.encode (f n))) ∧
           (∀ n, ¬ A n ↔ NeedsContinuum (f n)) ∧
           ManyOneReducible A Index) := by sorry

theorem undecidable_restricted (s : ℕ) :
    ∃ c : Primcodable CFree.FinGraph, MatrixCode c ∧
      (letI := c
       ¬ ∃ d : Family → Bool, Computable d ∧
         ∀ C, Promise s C → (d C = true ↔ HasStrongUniversal C)) := by sorry

end Matrix
end UP0533
