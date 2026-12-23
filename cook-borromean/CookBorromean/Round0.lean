module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Topology.Homotopy.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

@[expose] public section

set_option backward.isDefEq.respectTransparency false


/-!
# Statement of the geometric part of Theorem 1

`Theorem1Geometric` is the proposition to be proved by the construction.
-/

open MeasureTheory

namespace CookBorromean

abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev Loop := C(Circle, Space)
abbrev RigidMotion := Space ≃ᵢ Space

/-- A parametrized topological embedding of the unit circle into Euclidean space. -/
structure EmbeddedCircle where
  toLoop : Loop
  isEmbedding : Topology.IsEmbedding toLoop

def EmbeddedCircle.carrier (K : EmbeddedCircle) : Set Space := Set.range K.toLoop

/-- The minimum point-to-point distance for nonempty compact sets, distinct from `Metric.hausdorffDist`. -/
noncomputable def minSeparation (A B : Set Space) : ℝ :=
  sInf {d : ℝ | ∃ x ∈ A, ∃ y ∈ B, dist x y = d}

def IsPolygonal (K : EmbeddedCircle) : Prop :=
  ∃ (n : ℕ) (a b : Fin n → Space), K.carrier = ⋃ i, segment ℝ (a i) (b i)

def IsTame (K : EmbeddedCircle) : Prop :=
  ∃ (P : EmbeddedCircle) (h : Space ≃ₜ Space), IsPolygonal P ∧ h '' P.carrier = K.carrier

/-- A round circle of radius `r` in the plane through `center` parallel to the first two axes. -/
def roundCircle (center : Space) (r : ℝ) : Set Space :=
  {x | dist x center = r ∧ x.ofLp 2 = center.ofLp 2}

/-- An ambient isotopy is a time-preserving homeomorphism of the cylinder starting at the identity. -/
structure AmbientIsotopy where
  toHomeomorph : (unitInterval × Space) ≃ₜ (unitInterval × Space)
  preservesTime (t : unitInterval) (x : Space) : (toHomeomorph (t, x)).1 = t
  startsAtIdentity (x : Space) : (toHomeomorph (0, x)).2 = x

def AmbientIsotopy.imageAtEnd (H : AmbientIsotopy) (A : Set Space) : Set Space :=
  (fun x => (H.toHomeomorph (1, x)).2) '' A

def IsUnknot (K : EmbeddedCircle) : Prop :=
  ∃ H : AmbientIsotopy, H.imageAtEnd (roundCircle 0 1) = K.carrier

def PairwiseDisjointComponents {ι : Type*} (L : ι → Loop) : Prop :=
  Pairwise fun i j => Disjoint (Set.range (L i)) (Set.range (L j))

/-- Components remain disjoint at each time. Each component may cross itself. -/
structure LinkHomotopy {ι : Type*} (L₀ L₁ : ι → Loop) where
  component (i : ι) : ContinuousMap.Homotopy (L₀ i) (L₁ i)
  disjointAt (t : unitInterval) : Pairwise fun i j =>
    Disjoint (Set.range fun s => component i (t, s)) (Set.range fun s => component j (t, s))

/-- A split round representative of the unlink, with embedded component parametrizations. -/
def IsSplitRoundUnlink {ι : Type*} (L : ι → Loop) : Prop :=
  ∃ (center : ι → Space) (r : ι → ℝ),
    (∀ i, 0 < r i ∧ Topology.IsEmbedding (L i) ∧
      Set.range (L i) = roundCircle (center i) (r i)) ∧
    Pairwise fun i j => Disjoint (Metric.closedBall (center i) (r i))
      (Metric.closedBall (center j) (r j))

def LinkHomotopicToUnlink {ι : Type*} (L : ι → Loop) : Prop :=
  ∃ U : ι → Loop, IsSplitRoundUnlink U ∧ Nonempty (LinkHomotopy L U)

/-- Isometric equivalences include reflections as well as rotations and translations. -/
noncomputable def rigidPlacement {ι : Type*} (K : EmbeddedCircle) (g : ι → RigidMotion) : ι → Loop :=
  fun i => (⟨g i, (g i).continuous⟩ : C(Space, Space)).comp K.toLoop

/-- There is a positive-volume tame unknot whose finite disjoint rigid placements unlink. -/
def Theorem1Geometric : Prop :=
  ∃ K : EmbeddedCircle, IsTame K ∧ IsUnknot K ∧ 0 < volume K.carrier ∧
    ∀ (n : ℕ) (g : Fin n → RigidMotion),
      PairwiseDisjointComponents (rigidPlacement K g) →
        LinkHomotopicToUnlink (rigidPlacement K g)

end CookBorromean
