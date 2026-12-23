module

public import NilpotentLoops.TowerCycleCount

/-! Materialize the constant part of all upper consistency equations.
Certification of the matrices and certification of the ranks can then be
performed in small separate pieces. -/

@[expose] public section

namespace NilpotentLoops.Tower

open Affine FixedSystem

structure ShiftAtom (m : Nat) where
  x : Fin (m+1)
  y : Fin (m+1)
  product : Fin (m+1)
  alternate : Fin (m+1)
  cell : Nat
  deriving DecidableEq,Repr

def ShiftAtom.form {m n : Nat} (a : ShiftAtom m) (t : Fin (m+1) → Bit) : Form n :=
  (if t a.product + t a.alternate = 0 then 0 else a.cell,
    t a.product + t a.x + t a.y)

def atomForm {m n : Nat} (as : List (ShiftAtom m)) (t : Fin (m+1) → Bit) : Form n :=
  Form.sum (as.map fun a => a.form t)

variable {X : Type} {Q : Loop X} [DecidableEq X] {n m : Nat}

def prepareAtom (l : PointLabels Q.one n) (p : PointLabels (Q.one,(0 : Bit)) m)
    (xy : Points X × Points X) : ShiftAtom m :=
  let x := xy.1
  let y := xy.2
  let w := (Q.mul x.1 y.1,x.2 + y.2)
  let w' := (w.1,w.2 + 1)
  ⟨p.equiv x,p.equiv y,p.equiv w,p.equiv w',(cell l x.1 y.1).1⟩

private theorem cell_zeroBit (l : PointLabels Q.one n) (x y : X) : (cell l x y).2 = 0 := rfl

theorem prepareAtom_spec (l : PointLabels Q.one n) (p : PointLabels (Q.one,(0 : Bit)) m)
    (xy : Points X × Points X) (t : Fin (m+1) → Bit) :
    (prepareAtom l p xy).form t = upperForm l (fun x => t (p.equiv x)) xy := by
  unfold prepareAtom ShiftAtom.form upperForm
  dsimp only
  unfold Form.scale Form.add
  split <;> simp [cell_zeroBit]

def prepareCycles (l : PointLabels Q.one n) (p : PointLabels (Q.one,(0 : Bit)) m)
    (cs : List (List (Points X × Points X))) : List (List (ShiftAtom m)) :=
  cs.map (List.map (prepareAtom l p))

theorem prepareCycles_spec (l : PointLabels Q.one n) (p : PointLabels (Q.one,(0 : Bit)) m)
    (cs : List (List (Points X × Points X))) (t : Fin (m+1) → Bit) :
    ((prepareCycles l p cs).map (fun as => atomForm (n := n*n) as t)) =
      consistencyRows l (fun x => t (p.equiv x)) cs := by
  simp only [prepareCycles,consistencyRows,atomForm,List.map_map,Function.comp_def,prepareAtom_spec]

def tableOfShift (p : PointLabels (Q.one,(0 : Bit)) m) (t : UpperShifts Q) : Vector Bit (m+1) :=
  shiftTable p t.1

omit [DecidableEq X] in
private theorem tableOfShift_spec (p : PointLabels (Q.one,(0 : Bit)) m) (t : UpperShifts Q) :
    (fun x => (tableOfShift p t)[p.equiv x]) = t.1 := by
  funext x
  simp [tableOfShift,shiftTable]

def sliceRank (n : Nat) {m : Nat} (low : List (Form n)) (events : List (List (Form n)))
    (cs : List (List (ShiftAtom m))) (t : Vector Bit (m+1)) : Nat :=
  countAvoiding n (low ++ cs.map (fun as => atomForm as (fun i => t[i]))) events

variable [Fintype X]

theorem upperMass_of_tables (l : PointLabels Q.one n) (p : PointLabels (Q.one,(0 : Bit)) m)
    (r : Relabel.All Q Bit) (c : ShiftSplit r) {k : Nat} (d : CycleData (Fin m × Fin m) k)
    (hd : d.Valid (pairPerm p r)) :
    upperMass l p r = 2 ^ c.redundant * (2 ^ k *
      (((List.finRange (2 ^ c.retained)).map fun i => tableOfShift p (c.representative i)).map
        (sliceRank (n*n) (lowerRows l r) (pruneEvents (n*n) (centerEvents l))
          (prepareCycles l p (cycleWords p r d)))).sum) := by
  unfold upperMass
  rw [← compressedUpperMass_eq l p r c]
  unfold compressedUpperMass
  simp only [List.map_map,Function.comp_def]
  refine congrArg (fun z : Nat => 2 ^ c.redundant * z) ?_
  rw [← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  let s := c.representative i
  let r' : Relabeling Q := ⟨r,s.1,s.2⟩
  have hh := fixedCountCycles_eq l p r' d hd
  change fixedCount l p r' = 2 ^ k * _
  apply hh.symm.trans
  unfold fixedCountCycles sliceRank
  rw [prepareCycles_spec,tableOfShift_spec]

/-- Assemble a checked block without unfolding its cycle equations or shift basis. -/
theorem upperMass_of_tables_check (l : PointLabels Q.one n) (p : PointLabels (Q.one,(0 : Bit)) m)
    (r : Relabel.All Q Bit) (c : ShiftSplit r) {k : Nat} (d : CycleData (Fin m × Fin m) k)
    (hd : d.Valid (pairPerm p r)) {N : Nat} (hn : 2 ^ c.retained = N)
    (samples : Fin N → Vector Bit (m+1)) (low : List (Form (n*n)))
    (events : List (List (Form (n*n)))) (atoms : List (List (ShiftAtom m)))
    (ht : ∀ i, tableOfShift p (c.representative i) = samples (Fin.cast hn i))
    (hl : lowerRows l r = low) (he : pruneEvents (n*n) (centerEvents l) = events)
    (ha : prepareCycles l p (cycleWords p r d) = atoms)
    {v : Nat} (hv : (((List.finRange N).map samples).map (sliceRank (n*n) low events atoms)).sum = v)
    {j : Nat} (hj : 2 ^ c.redundant * (2 ^ k * v) = j) : upperMass l p r = j := by
  subst N
  have ht' : (fun i => tableOfShift p (c.representative i)) = samples := funext ht
  rw [upperMass_of_tables l p r c d hd, ht', hl, he, ha, hv]
  exact hj

end NilpotentLoops.Tower
