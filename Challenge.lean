module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Tactic.FinCases
public import Mathlib.Topology.Homotopy.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! # Rigid copies and prescribed companions -/

@[expose] public section

noncomputable section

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

def point (x y z : ℝ) : Space := !₂[x, y, z]

theorem continuous_point {X : Type*} [TopologicalSpace X] {f g h : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    Continuous (fun p => point (f p) (g p) (h p)) := by
  refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi ?_)
  intro i
  fin_cases i
  · exact hf
  · exact hg
  · exact hh

namespace Borromean

def ellipseMap (i : Fin 3) (z : ℂ) : Space :=
  ![point (((2 : ℕ) : ℝ) * z.re) z.im 0, point 0 (((2 : ℕ) : ℝ) * z.re) z.im, point z.im 0 (((2 : ℕ) : ℝ) * z.re)] i

def model (i : Fin 3) : Loop := by
  refine ⟨fun z => ellipseMap i z, ?_⟩
  have hx : Continuous (fun z : Circle => (z : ℂ).re) :=
    Complex.continuous_re.comp continuous_subtype_val
  have hy : Continuous (fun z : Circle => (z : ℂ).im) :=
    Complex.continuous_im.comp continuous_subtype_val
  have h₂ : Continuous (fun z : Circle => ((2 : ℕ) : ℝ) * (z : ℂ).re) := continuous_const.mul hx
  fin_cases i
  · exact continuous_point h₂ hy continuous_const
  · exact continuous_point continuous_const h₂ hy
  · exact continuous_point hy continuous_const h₂

def IsModelPlacement (L : Fin 3 → Loop) : Prop :=
  ∃ (A : AmbientIsotopy) (g : RigidMotion) (σ : Fin 3 ≃ Fin 3)
    (e : Fin 3 → Circle ≃ₜ Circle), ∀ i s,
      (A.toHomeomorph (1, L i s)).2 = g (model (σ i) (e i s))

end Borromean

def Nonplanar (S : Set Space) : Prop :=
  ∀ (f : Space →ₗ[ℝ] ℝ) (c : ℝ), (∀ x ∈ S, f x = c) → f = 0

def companionPlacement (K A B : EmbeddedCircle) (g : Fin 3 → RigidMotion) : Fin 3 → Loop :=
  fun i => (⟨g i, (g i).continuous⟩ : C(Space, Space)).comp (![K, A, B] i).toLoop

theorem theorem1Geometric : Theorem1Geometric := by sorry

namespace Borromean

theorem rigid_counterexample :
    ∃ K : EmbeddedCircle, IsTame K ∧ IsUnknot K ∧ 0 < volume K.carrier ∧
      ∀ g : Fin 3 → RigidMotion, PairwiseDisjointComponents (rigidPlacement K g) →
        ¬ IsModelPlacement (rigidPlacement K g) := by sorry

end Borromean

theorem corollary3_prescribed_counterexample (A B : EmbeddedCircle) :
    ∃ K : EmbeddedCircle, IsTame K ∧ IsUnknot K ∧ Nonplanar K.carrier ∧
      ∀ g : Fin 3 → RigidMotion, PairwiseDisjointComponents (companionPlacement K A B g) →
        ¬ Borromean.IsModelPlacement (companionPlacement K A B g) := by sorry

end CookBorromean
