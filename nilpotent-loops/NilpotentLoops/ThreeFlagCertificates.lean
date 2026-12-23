module

public import NilpotentLoops.ThreeFlagPairs

/-! Witness matrices for the four actions on pairs. Each table row covers
all second vectors for one first vector. Lean checks every matrix and image. -/

@[expose] public section

namespace NilpotentLoops.RoundFour.ThreeFlagPairs

set_option maxHeartbeats 1000000
set_option maxRecDepth 12000

private def plainReps : List PairCode := [(0, 0), (0, 1), (1, 1), (1, 2)]

private def plainWitness : Fin 8 → Fin 8 → Fin 4 × (Fin 512 × Bool) :=
  ![
    ![(0, 84, false), (1, 161, false), (1, 98, false), (1, 99, false), (1, 84, false), (1, 85, false), (1, 86, false), (1, 87, false)],
    ![(1, 161, true), (2, 161, false), (3, 266, true), (3, 267, true), (3, 140, true), (3, 141, true), (3, 142, true), (3, 143, true)],
    ![(1, 98, true), (3, 266, false), (2, 98, false), (3, 275, true), (3, 84, true), (3, 85, true), (3, 86, true), (3, 87, true)],
    ![(1, 99, true), (3, 267, false), (3, 275, false), (2, 99, false), (3, 92, true), (3, 93, true), (3, 94, true), (3, 95, true)],
    ![(1, 84, true), (3, 140, false), (3, 84, false), (3, 92, false), (2, 84, false), (3, 165, true), (3, 102, true), (3, 103, true)],
    ![(1, 85, true), (3, 141, false), (3, 85, false), (3, 93, false), (3, 165, false), (2, 85, false), (3, 110, true), (3, 111, true)],
    ![(1, 86, true), (3, 142, false), (3, 86, false), (3, 94, false), (3, 102, false), (3, 110, false), (2, 86, false), (3, 183, true)],
    ![(1, 87, true), (3, 143, false), (3, 87, false), (3, 95, false), (3, 103, false), (3, 111, false), (3, 183, false), (2, 87, false)]
  ]

private theorem plainCheck0 (j : Fin 8) :
    hits [] (plainReps.get (plainWitness 0 j).1) (0,j) (plainWitness 0 j).2 :=
  (by decide +kernel : ∀ k : Fin 8,
    hits [] (plainReps.get (plainWitness 0 k).1) (0,k) (plainWitness 0 k).2) j

private theorem plainCheck1 (j : Fin 8) :
    hits [] (plainReps.get (plainWitness 1 j).1) (1,j) (plainWitness 1 j).2 :=
  (by decide +kernel : ∀ k : Fin 8,
    hits [] (plainReps.get (plainWitness 1 k).1) (1,k) (plainWitness 1 k).2) j

private theorem plainCheck2 (j : Fin 8) :
    hits [] (plainReps.get (plainWitness 2 j).1) (2,j) (plainWitness 2 j).2 :=
  (by decide +kernel : ∀ k : Fin 8,
    hits [] (plainReps.get (plainWitness 2 k).1) (2,k) (plainWitness 2 k).2) j

private theorem plainCheck3 (j : Fin 8) :
    hits [] (plainReps.get (plainWitness 3 j).1) (3,j) (plainWitness 3 j).2 :=
  (by decide +kernel : ∀ k : Fin 8,
    hits [] (plainReps.get (plainWitness 3 k).1) (3,k) (plainWitness 3 k).2) j

private theorem plainCheck4 (j : Fin 8) :
    hits [] (plainReps.get (plainWitness 4 j).1) (4,j) (plainWitness 4 j).2 :=
  (by decide +kernel : ∀ k : Fin 8,
    hits [] (plainReps.get (plainWitness 4 k).1) (4,k) (plainWitness 4 k).2) j

private theorem plainCheck5 (j : Fin 8) :
    hits [] (plainReps.get (plainWitness 5 j).1) (5,j) (plainWitness 5 j).2 :=
  (by decide +kernel : ∀ k : Fin 8,
    hits [] (plainReps.get (plainWitness 5 k).1) (5,k) (plainWitness 5 k).2) j

private theorem plainCheck6 (j : Fin 8) :
    hits [] (plainReps.get (plainWitness 6 j).1) (6,j) (plainWitness 6 j).2 :=
  (by decide +kernel : ∀ k : Fin 8,
    hits [] (plainReps.get (plainWitness 6 k).1) (6,k) (plainWitness 6 k).2) j

private theorem plainCheck7 (j : Fin 8) :
    hits [] (plainReps.get (plainWitness 7 j).1) (7,j) (plainWitness 7 j).2 :=
  (by decide +kernel : ∀ k : Fin 8,
    hits [] (plainReps.get (plainWitness 7 k).1) (7,k) (plainWitness 7 k).2) j

theorem plain_value : threeBinary 3 [] = 4 := by
  refine count_of_reps [] plainReps (by decide +kernel) ?_
  rintro ⟨i,j⟩
  let w := plainWitness i j
  refine ⟨plainReps.get w.1, List.get_mem _ _, w.2, ?_⟩
  fin_cases i
  · exact plainCheck0 j
  · exact plainCheck1 j
  · exact plainCheck2 j
  · exact plainCheck3 j
  · exact plainCheck4 j
  · exact plainCheck5 j
  · exact plainCheck6 j
  · exact plainCheck7 j

private def lineReps : List PairCode := [(0, 0), (0, 1), (0, 4), (1, 1), (1, 2), (1, 4), (1, 5), (4, 4)]

private def lineWitness : Fin 8 → Fin 8 → Fin 8 × (Fin 512 × Bool) :=
  ![
    ![(0, 266, false), (1, 273, false), (1, 266, false), (1, 267, false), (2, 266, false), (1, 277, false), (1, 270, false), (1, 271, false)],
    ![(1, 273, true), (3, 273, false), (4, 266, true), (4, 267, true), (5, 273, false), (6, 273, false), (4, 270, true), (4, 271, true)],
    ![(1, 266, true), (4, 266, false), (3, 266, false), (4, 275, true), (5, 266, false), (4, 277, true), (6, 266, false), (4, 279, true)],
    ![(1, 267, true), (4, 267, false), (4, 275, false), (3, 267, false), (5, 267, false), (4, 285, true), (4, 286, true), (6, 267, false)],
    ![(2, 266, true), (5, 273, true), (5, 266, true), (5, 267, true), (7, 266, false), (5, 277, true), (5, 270, true), (5, 271, true)],
    ![(1, 277, true), (6, 273, true), (4, 277, false), (4, 285, false), (5, 277, false), (3, 277, false), (4, 302, true), (4, 303, true)],
    ![(1, 270, true), (4, 270, false), (6, 266, true), (4, 286, false), (5, 270, false), (4, 302, false), (3, 270, false), (4, 311, true)],
    ![(1, 271, true), (4, 271, false), (4, 279, false), (6, 267, true), (5, 271, false), (4, 303, false), (4, 311, false), (3, 271, false)]
  ]

private theorem lineCheck0 (j : Fin 8) :
    hits [1] (lineReps.get (lineWitness 0 j).1) (0,j) (lineWitness 0 j).2 :=
  (by decide +kernel : ∀ k : Fin 8,
    hits [1] (lineReps.get (lineWitness 0 k).1) (0,k) (lineWitness 0 k).2) j

private theorem lineCheck1 (j : Fin 8) :
    hits [1] (lineReps.get (lineWitness 1 j).1) (1,j) (lineWitness 1 j).2 :=
  (by decide +kernel : ∀ k : Fin 8,
    hits [1] (lineReps.get (lineWitness 1 k).1) (1,k) (lineWitness 1 k).2) j

private theorem lineCheck2 (j : Fin 8) :
    hits [1] (lineReps.get (lineWitness 2 j).1) (2,j) (lineWitness 2 j).2 :=
  (by decide +kernel : ∀ k : Fin 8,
    hits [1] (lineReps.get (lineWitness 2 k).1) (2,k) (lineWitness 2 k).2) j

private theorem lineCheck3 (j : Fin 8) :
    hits [1] (lineReps.get (lineWitness 3 j).1) (3,j) (lineWitness 3 j).2 :=
  (by decide +kernel : ∀ k : Fin 8,
    hits [1] (lineReps.get (lineWitness 3 k).1) (3,k) (lineWitness 3 k).2) j

private theorem lineCheck4 (j : Fin 8) :
    hits [1] (lineReps.get (lineWitness 4 j).1) (4,j) (lineWitness 4 j).2 :=
  (by decide +kernel : ∀ k : Fin 8,
    hits [1] (lineReps.get (lineWitness 4 k).1) (4,k) (lineWitness 4 k).2) j

private theorem lineCheck5 (j : Fin 8) :
    hits [1] (lineReps.get (lineWitness 5 j).1) (5,j) (lineWitness 5 j).2 :=
  (by decide +kernel : ∀ k : Fin 8,
    hits [1] (lineReps.get (lineWitness 5 k).1) (5,k) (lineWitness 5 k).2) j

private theorem lineCheck6 (j : Fin 8) :
    hits [1] (lineReps.get (lineWitness 6 j).1) (6,j) (lineWitness 6 j).2 :=
  (by decide +kernel : ∀ k : Fin 8,
    hits [1] (lineReps.get (lineWitness 6 k).1) (6,k) (lineWitness 6 k).2) j

private theorem lineCheck7 (j : Fin 8) :
    hits [1] (lineReps.get (lineWitness 7 j).1) (7,j) (lineWitness 7 j).2 :=
  (by decide +kernel : ∀ k : Fin 8,
    hits [1] (lineReps.get (lineWitness 7 k).1) (7,k) (lineWitness 7 k).2) j

theorem line_value : threeBinary 3 [1] = 8 := by
  refine count_of_reps [1] lineReps (by decide +kernel) ?_
  rintro ⟨i,j⟩
  let w := lineWitness i j
  refine ⟨lineReps.get w.1, List.get_mem _ _, w.2, ?_⟩
  fin_cases i
  · exact lineCheck0 j
  · exact lineCheck1 j
  · exact lineCheck2 j
  · exact lineCheck3 j
  · exact lineCheck4 j
  · exact lineCheck5 j
  · exact lineCheck6 j
  · exact lineCheck7 j

private def planeReps : List PairCode := [(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (1, 3), (2, 2), (2, 4)]

private def planeWitness : Fin 8 → Fin 8 → Fin 8 × (Fin 512 × Bool) :=
  ![
    ![(0, 161, false), (1, 161, false), (2, 273, false), (1, 163, false), (2, 161, false), (1, 165, false), (2, 177, false), (1, 167, false)],
    ![(1, 161, true), (3, 161, false), (4, 273, false), (5, 273, false), (4, 161, false), (5, 161, false), (4, 177, false), (5, 177, false)],
    ![(2, 273, true), (4, 273, true), (6, 273, false), (4, 275, true), (7, 161, true), (4, 277, true), (7, 177, true), (4, 279, true)],
    ![(1, 163, true), (5, 273, true), (4, 275, false), (3, 163, false), (4, 163, false), (5, 179, false), (4, 179, false), (5, 163, false)],
    ![(2, 161, true), (4, 161, true), (7, 161, false), (4, 163, true), (6, 161, false), (4, 165, true), (7, 305, true), (4, 167, true)],
    ![(1, 165, true), (5, 161, true), (4, 277, false), (5, 179, true), (4, 165, false), (3, 165, false), (4, 181, false), (5, 277, false)],
    ![(2, 177, true), (4, 177, true), (7, 177, false), (4, 179, true), (7, 305, false), (4, 181, true), (6, 177, false), (4, 183, true)],
    ![(1, 167, true), (5, 177, true), (4, 279, false), (5, 163, true), (4, 167, false), (5, 277, true), (4, 183, false), (3, 167, false)]
  ]

private theorem planeCheck0 (j : Fin 8) :
    hits [2] (planeReps.get (planeWitness 0 j).1) (0,j) (planeWitness 0 j).2 :=
  (by decide +kernel : ∀ k : Fin 8,
    hits [2] (planeReps.get (planeWitness 0 k).1) (0,k) (planeWitness 0 k).2) j

private theorem planeCheck1 (j : Fin 8) :
    hits [2] (planeReps.get (planeWitness 1 j).1) (1,j) (planeWitness 1 j).2 :=
  (by decide +kernel : ∀ k : Fin 8,
    hits [2] (planeReps.get (planeWitness 1 k).1) (1,k) (planeWitness 1 k).2) j

private theorem planeCheck2 (j : Fin 8) :
    hits [2] (planeReps.get (planeWitness 2 j).1) (2,j) (planeWitness 2 j).2 :=
  (by decide +kernel : ∀ k : Fin 8,
    hits [2] (planeReps.get (planeWitness 2 k).1) (2,k) (planeWitness 2 k).2) j

private theorem planeCheck3 (j : Fin 8) :
    hits [2] (planeReps.get (planeWitness 3 j).1) (3,j) (planeWitness 3 j).2 :=
  (by decide +kernel : ∀ k : Fin 8,
    hits [2] (planeReps.get (planeWitness 3 k).1) (3,k) (planeWitness 3 k).2) j

private theorem planeCheck4 (j : Fin 8) :
    hits [2] (planeReps.get (planeWitness 4 j).1) (4,j) (planeWitness 4 j).2 :=
  (by decide +kernel : ∀ k : Fin 8,
    hits [2] (planeReps.get (planeWitness 4 k).1) (4,k) (planeWitness 4 k).2) j

private theorem planeCheck5 (j : Fin 8) :
    hits [2] (planeReps.get (planeWitness 5 j).1) (5,j) (planeWitness 5 j).2 :=
  (by decide +kernel : ∀ k : Fin 8,
    hits [2] (planeReps.get (planeWitness 5 k).1) (5,k) (planeWitness 5 k).2) j

private theorem planeCheck6 (j : Fin 8) :
    hits [2] (planeReps.get (planeWitness 6 j).1) (6,j) (planeWitness 6 j).2 :=
  (by decide +kernel : ∀ k : Fin 8,
    hits [2] (planeReps.get (planeWitness 6 k).1) (6,k) (planeWitness 6 k).2) j

private theorem planeCheck7 (j : Fin 8) :
    hits [2] (planeReps.get (planeWitness 7 j).1) (7,j) (planeWitness 7 j).2 :=
  (by decide +kernel : ∀ k : Fin 8,
    hits [2] (planeReps.get (planeWitness 7 k).1) (7,k) (planeWitness 7 k).2) j

theorem plane_value : threeBinary 3 [2] = 8 := by
  refine count_of_reps [2] planeReps (by decide +kernel) ?_
  rintro ⟨i,j⟩
  let w := planeWitness i j
  refine ⟨planeReps.get w.1, List.get_mem _ _, w.2, ?_⟩
  fin_cases i
  · exact planeCheck0 j
  · exact planeCheck1 j
  · exact planeCheck2 j
  · exact planeCheck3 j
  · exact planeCheck4 j
  · exact planeCheck5 j
  · exact planeCheck6 j
  · exact planeCheck7 j

private def fullReps : List PairCode := [(0, 0), (0, 1), (0, 2), (0, 4), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (2, 2), (2, 4), (2, 6), (4, 4)]

private def fullWitness : Fin 8 → Fin 8 → Fin 13 × (Fin 512 × Bool) :=
  ![
    ![(0, 273, false), (1, 273, false), (2, 273, false), (1, 275, false), (3, 273, false), (1, 277, false), (2, 305, false), (1, 279, false)],
    ![(1, 273, true), (4, 273, false), (5, 273, false), (6, 273, false), (7, 273, false), (8, 273, false), (5, 305, false), (6, 305, false)],
    ![(2, 273, true), (5, 273, true), (9, 273, false), (5, 275, true), (10, 273, false), (5, 277, true), (11, 273, false), (5, 279, true)],
    ![(1, 275, true), (6, 273, true), (5, 275, false), (4, 275, false), (7, 275, false), (6, 307, false), (5, 307, false), (8, 275, false)],
    ![(3, 273, true), (7, 273, true), (10, 273, true), (7, 275, true), (12, 273, false), (7, 277, true), (10, 305, true), (7, 279, true)],
    ![(1, 277, true), (8, 273, true), (5, 277, false), (6, 307, true), (7, 277, false), (4, 277, false), (5, 309, false), (6, 277, false)],
    ![(2, 305, true), (5, 305, true), (11, 273, true), (5, 307, true), (10, 305, false), (5, 309, true), (9, 305, false), (5, 311, true)],
    ![(1, 279, true), (6, 305, true), (5, 279, false), (8, 275, true), (7, 279, false), (6, 277, true), (5, 311, false), (4, 279, false)]
  ]

private theorem fullCheck0 (j : Fin 8) :
    hits [1, 2] (fullReps.get (fullWitness 0 j).1) (0,j) (fullWitness 0 j).2 :=
  (by decide +kernel : ∀ k : Fin 8,
    hits [1, 2] (fullReps.get (fullWitness 0 k).1) (0,k) (fullWitness 0 k).2) j

private theorem fullCheck1 (j : Fin 8) :
    hits [1, 2] (fullReps.get (fullWitness 1 j).1) (1,j) (fullWitness 1 j).2 :=
  (by decide +kernel : ∀ k : Fin 8,
    hits [1, 2] (fullReps.get (fullWitness 1 k).1) (1,k) (fullWitness 1 k).2) j

private theorem fullCheck2 (j : Fin 8) :
    hits [1, 2] (fullReps.get (fullWitness 2 j).1) (2,j) (fullWitness 2 j).2 :=
  (by decide +kernel : ∀ k : Fin 8,
    hits [1, 2] (fullReps.get (fullWitness 2 k).1) (2,k) (fullWitness 2 k).2) j

private theorem fullCheck3 (j : Fin 8) :
    hits [1, 2] (fullReps.get (fullWitness 3 j).1) (3,j) (fullWitness 3 j).2 :=
  (by decide +kernel : ∀ k : Fin 8,
    hits [1, 2] (fullReps.get (fullWitness 3 k).1) (3,k) (fullWitness 3 k).2) j

private theorem fullCheck4 (j : Fin 8) :
    hits [1, 2] (fullReps.get (fullWitness 4 j).1) (4,j) (fullWitness 4 j).2 :=
  (by decide +kernel : ∀ k : Fin 8,
    hits [1, 2] (fullReps.get (fullWitness 4 k).1) (4,k) (fullWitness 4 k).2) j

private theorem fullCheck5 (j : Fin 8) :
    hits [1, 2] (fullReps.get (fullWitness 5 j).1) (5,j) (fullWitness 5 j).2 :=
  (by decide +kernel : ∀ k : Fin 8,
    hits [1, 2] (fullReps.get (fullWitness 5 k).1) (5,k) (fullWitness 5 k).2) j

private theorem fullCheck6 (j : Fin 8) :
    hits [1, 2] (fullReps.get (fullWitness 6 j).1) (6,j) (fullWitness 6 j).2 :=
  (by decide +kernel : ∀ k : Fin 8,
    hits [1, 2] (fullReps.get (fullWitness 6 k).1) (6,k) (fullWitness 6 k).2) j

private theorem fullCheck7 (j : Fin 8) :
    hits [1, 2] (fullReps.get (fullWitness 7 j).1) (7,j) (fullWitness 7 j).2 :=
  (by decide +kernel : ∀ k : Fin 8,
    hits [1, 2] (fullReps.get (fullWitness 7 k).1) (7,k) (fullWitness 7 k).2) j

theorem full_value : threeBinary 3 [1, 2] = 13 := by
  refine count_of_reps [1, 2] fullReps (by decide +kernel) ?_
  rintro ⟨i,j⟩
  let w := fullWitness i j
  refine ⟨fullReps.get w.1, List.get_mem _ _, w.2, ?_⟩
  fin_cases i
  · exact fullCheck0 j
  · exact fullCheck1 j
  · exact fullCheck2 j
  · exact fullCheck3 j
  · exact fullCheck4 j
  · exact fullCheck5 j
  · exact fullCheck6 j
  · exact fullCheck7 j

end NilpotentLoops.RoundFour.ThreeFlagPairs
