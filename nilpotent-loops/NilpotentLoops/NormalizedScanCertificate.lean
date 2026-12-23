module

public import NilpotentLoops.ChunkedCatalogue
public import NilpotentLoops.ExceptionalNormalized

/-! A row-normalized catalogue is a scan over the free row coordinates.
The certificate retains the same order as the free-coordinate enumeration. -/

@[expose] public section

namespace NilpotentLoops.OrbitCatalog

structure IndexedBatch (k s : Nat) where
  indices : List (Fin s)
  target : ScanState k

def IndexedBatch.decode {k s : Nat} (f : Fin s → Fin k) (b : IndexedBatch k s) : Batch k :=
  ⟨b.indices.map f,b.target⟩

theorem indexedBatch_inputs {k s : Nat} (f : Fin s → Fin k) (bs : List (IndexedBatch k s)) :
    (bs.map (IndexedBatch.decode f)).flatMap Batch.input = (bs.flatMap IndexedBatch.indices).map f := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons,List.flatMap_cons,List.map_append,IndexedBatch.decode,ih]

end NilpotentLoops.OrbitCatalog

namespace NilpotentLoops.RoundFour

open OrbitCatalog FixedSystem Cochain

variable {X A : Type} {Q : Loop X} [DecidableEq X] [Fintype X] [AddCommGroup A] [DecidableEq A] [Fintype A]
variable {n k : Nat}

def encodeNormalized (q : PointLabels Q.one (n+1)) (a : PointLabels (0 : A) k) :
    Fin ((k+1)^((n+1)*n)) → Fin ((k+1)^((n+1)*(n+1))) :=
  fun i => code q a.equiv (fromRowCells q ((rowCellsCode a.equiv).symm i))

theorem reducedCatalogue_eq_codes (q : PointLabels Q.one (n+1)) (a : PointLabels (0 : A) k)
    (good : Cochain Q A → Bool) (bs : List (IndexedBatch ((k+1)^((n+1)*(n+1))) ((k+1)^((n+1)*n))))
    (result : ScanState ((k+1)^((n+1)*(n+1))))
    (hRange : bs.flatMap IndexedBatch.indices = List.finRange _)
    (h : ScanTrace (code q a.equiv) (Relabel.zeroShiftList (⊤ : Allowed A)
      (Q.isoList Q q) (fullKernelAutos a).values) good ⟨0,[]⟩
      (bs.map (IndexedBatch.decode (encodeNormalized q a))) result) :
    reducedCatalogue q a good = result.reps.map (code q a.equiv).symm := by
  have ht := h.sound
  rw [indexedBatch_inputs,hRange] at ht
  have he := runFast_eq_codes (code q a.equiv) _ good _ result ht
  unfold reducedCatalogue normalizedCatalogue
  convert he using 2
  unfold rowNormalizedArrays
  simp only [List.map_map,Function.comp_def,encodeNormalized,Equiv.symm_apply_apply]

end NilpotentLoops.RoundFour
