module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Prod

/-! # Crossing minimizers and halving lines on thirty points -/

@[expose] public section

namespace HalvingLines

abbrev Point (R : Type) := R × R
abbrev Configuration (n : ℕ) := Fin n → Point ℝ
abbrev Edge (n : ℕ) := Fin n × Fin n

/-- Twice the signed area of the triangle `abc`. -/
def orientation {R : Type} [Ring R] (a b c : Point R) : R :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

/-- An enumeration of distinct planar points with no collinear triple. -/
def GeneralPosition {n : ℕ} (S : Configuration n) : Prop :=
  Function.Injective S ∧
    ∀ i j k : Fin n, i ≠ j → i ≠ k → j ≠ k → orientation (S i) (S j) (S k) ≠ 0

/-- Open segment from `a` to `b`, expressed in coordinates. -/
def InOpenSegment (x a b : Point ℝ) : Prop :=
  ∃ t : ℝ, 0 < t ∧ t < 1 ∧
    x = ((1 - t) * a.1 + t * b.1, (1 - t) * a.2 + t * b.2)

/-- One representative of each unordered pair of distinct labels. -/
def edges (n : ℕ) : Finset (Edge n) :=
  Finset.univ.filter fun e => e.1 < e.2

/-- Count unordered pairs of edges with intersecting open segments. The first
endpoint orders the two disjoint edges. Shared endpoints cannot produce an
open-segment intersection in a configuration in general position. -/
noncomputable def crossingCount {n : ℕ} (S : Configuration n) : ℕ := by
  classical
  exact ((edges n).product (edges n) |>.filter fun (ab, cd) =>
    ab.1 < cd.1 ∧ ab.2 ≠ cd.1 ∧ ab.2 ≠ cd.2 ∧
      ∃ x : Point ℝ, InOpenSegment x (S ab.1) (S ab.2) ∧
        InOpenSegment x (S cd.1) (S cd.2)).card

/-- Count edges whose supporting line splits the remaining points as evenly as
possible. General position gives each such line a unique edge. -/
noncomputable def halvingCount {n : ℕ} (S : Configuration n) : ℕ := by
  classical
  exact ((edges n).filter fun e =>
    let signedArea := fun k : Fin n => orientation (S e.1) (S e.2) (S k)
    let left := (Finset.univ.filter fun k => 0 < signedArea k).card
    let right := (Finset.univ.filter fun k => signedArea k < 0).card
    left ≤ right + 1 ∧ right ≤ left + 1).card

/-- Configuration P from Appendix A, in table order. -/
def pCoordinates : Vector (Point ℤ) 30 := #v[
  (590, 1274),
  (651, 1222),
  (671, 1247),
  (706, 1225),
  (771, 1243),
  (974, 1232),
  (1391, 1234),
  (720, 1230),
  (1474, 1234),
  (1190, 1236),
  (613, 1173),
  (622, 1268),
  (590, 1281),
  (585, 1329),
  (540, 1388),
  (504, 1467),
  (465, 1536),
  (580, 1334),
  (454, 1556),
  (473, 1521),
  (667, 1250),
  (599, 1218),
  (607, 1168),
  (544, 1102),
  (442, 852),
  (149, 295),
  (31, 60),
  (532, 1067),
  (0, 0),
  (74, 143)]

/-- Configuration Q from Appendix A, in table order. -/
def qCoordinates : Vector (Point ℤ) 30 := #v[
  (387681678, 837215129),
  (213895655, 1342564097),
  (232278465, 1230963233),
  (1094903336, 631016955),
  (214881513, 1338032129),
  (240326393, 1304067595),
  (-15537544, 1676694082),
  (-19554696, 1682589705),
  (496210384, 522885660),
  (172740348, 459232569),
  (-38071127, 77897739),
  (-18949230, 1681705401),
  (-590294206, -1067751738),
  (-864759151, -1403870280),
  (-949235394, -1511858095),
  (-1755191872, -2921440780),
  (-3893924657, -6569011013),
  (-5170244677, -8760686337),
  (-3089903111, -5188304876),
  (659905413, 762534361),
  (745702343, 568109804),
  (789281519, 595554016),
  (-16218297, 1677726344),
  (1080589436, 671297299),
  (1035716110, 657501849),
  (1221940360, 645761755),
  (9639406828, 1615628784),
  (1248429450, 648794106),
  (1222027907, 645751937),
  (466111004, 975266951)]

/-- Regard the exact integer data as points in the real plane. -/
def realConfiguration {n : ℕ} (coordinates : Vector (Point ℤ) n) : Configuration n :=
  fun i =>
    let p := coordinates.get i
    ((p.1 : ℝ), (p.2 : ℝ))

def witnessP : Configuration 30 := realConfiguration pCoordinates

def witnessQ : Configuration 30 := realConfiguration qCoordinates

theorem no_simultaneous_optimizer30 :
    ¬ ∃ S : Configuration 30, GeneralPosition S ∧
      (∀ T : Configuration 30, GeneralPosition T → crossingCount S ≤ crossingCount T) ∧
      (∀ T : Configuration 30, GeneralPosition T → halvingCount T ≤ halvingCount S) := by sorry

theorem crossing_minimizer_halving_eq_69 (S : Configuration 30)
    (general : GeneralPosition S)
    (minimal : ∀ T : Configuration 30, GeneralPosition T →
      crossingCount S ≤ crossingCount T) : halvingCount S = 69 := by sorry

theorem halving_bounds30 :
    (∃ S : Configuration 30, GeneralPosition S ∧ halvingCount S = 70) ∧
    (∀ S : Configuration 30, GeneralPosition S → halvingCount S ≤ 72) := by sorry

theorem crossing_lower_bound_9726 (S : Configuration 30) (general : GeneralPosition S) :
    9726 ≤ crossingCount S := by sorry

theorem witnessP_generalPosition : GeneralPosition witnessP := by sorry

theorem witnessP_crossingCount : crossingCount witnessP = 9726 := by sorry

theorem witnessP_halvingCount : halvingCount witnessP = 69 := by sorry

theorem witnessQ_generalPosition : GeneralPosition witnessQ := by sorry

theorem witnessQ_crossingCount : crossingCount witnessQ = 9865 := by sorry

theorem witnessQ_halvingCount : halvingCount witnessQ = 70 := by sorry

end HalvingLines
