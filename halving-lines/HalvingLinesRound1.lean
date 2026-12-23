module

public import HalvingLinesEnumeration

@[expose] public section


namespace HalvingLines

def integerHalvingWeight {n : ℕ} (coordinates : Vector (Point ℤ) n) (i j : Fin n) : ℕ :=
  let labels := List.finRange n
  let area := fun k => orientation (coordinates.get i) (coordinates.get j) (coordinates.get k)
  let left := labels.countP fun k => decide (0 < area k)
  let right := labels.countP fun k => decide (area k < 0)
  if left ≤ right + 1 ∧ right ≤ left + 1 then 1 else 0

/-- Count balanced lines using exact integer orientations and increasing labels. -/
def integerHalvingCount {n : ℕ} (coordinates : Vector (Point ℤ) n) : ℕ :=
  sumPairs (integerHalvingWeight coordinates) (List.finRange n)

/-- The two endpoint pairs lie on strictly opposite sides of each other's
supporting lines. -/
def determinantCrosses (a b c d : Point ℤ) : Bool :=
  decide (orientation a b c * orientation a b d < 0) &&
    decide (orientation c d a * orientation c d b < 0)

/-- Test the three pairings of each increasing quadruple of labels. -/
def integerCrossingCount {n : ℕ} (coordinates : Vector (Point ℤ) n) : ℕ :=
  sumQuadruples (fun a b c d =>
    (determinantCrosses a b c d).toNat +
      (determinantCrosses a c b d).toNat + (determinantCrosses a d b c).toNat) coordinates.toList

theorem orientation_realConfiguration {n : ℕ}
    (coordinates : Vector (Point ℤ) n) (i j k : Fin n) :
    orientation (realConfiguration coordinates i) (realConfiguration coordinates j)
      (realConfiguration coordinates k) =
        (orientation (R := ℤ) (coordinates.get i) (coordinates.get j) (coordinates.get k) : ℝ) := by
  simp only [realConfiguration, orientation, Int.cast_sub, Int.cast_mul]

private theorem generalPosition_of_integer {n : ℕ} (coordinates : Vector (Point ℤ) n)
    (distinct : ∀ i j : Fin n, coordinates.get i = coordinates.get j → i = j)
    (noncollinear : ∀ i j k : Fin n, i ≠ j → i ≠ k → j ≠ k →
      orientation (coordinates.get i) (coordinates.get j) (coordinates.get k) ≠ 0) :
    GeneralPosition (realConfiguration coordinates) := by
  refine ⟨?_, ?_⟩
  · intro i j eq
    apply distinct i j
    exact Prod.ext (Int.cast_injective (α := ℝ) (congrArg Prod.fst eq))
      (Int.cast_injective (α := ℝ) (congrArg Prod.snd eq))
  · intro i j k hij hik hjk collinear
    rw [orientation_realConfiguration] at collinear
    apply noncollinear i j k hij hik hjk
    apply Int.cast_injective (α := ℝ)
    simpa only [Int.cast_zero] using collinear

section Certificates

-- Check the closed computations sequentially to limit peak memory.
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem witnessP_generalPosition : GeneralPosition witnessP := by
  apply generalPosition_of_integer
  · decide +kernel
  · decide +kernel

theorem witnessQ_generalPosition : GeneralPosition witnessQ := by
  apply generalPosition_of_integer
  · decide +kernel
  · decide +kernel

theorem p_integerHalvingCount : integerHalvingCount pCoordinates = 69 := by
  decide +kernel

theorem q_integerHalvingCount : integerHalvingCount qCoordinates = 70 := by
  decide +kernel

theorem p_integerCrossingCount : integerCrossingCount pCoordinates = 9726 := by
  decide +kernel

theorem q_integerCrossingCount : integerCrossingCount qCoordinates = 9865 := by
  decide +kernel

end Certificates

end HalvingLines
