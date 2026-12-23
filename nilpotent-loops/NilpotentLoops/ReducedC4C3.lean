module

public import NilpotentLoops.NormalizedScanCertificate

/-! A certified scan of the normalized exceptional C4C3 catalogue. -/

@[expose] public section

namespace NilpotentLoops.RoundFour.ReducedC4C3

open Loop OrbitCatalog FixedSystem

set_option maxRecDepth 30000
set_option maxHeartbeats 1200000

def q : PointLabels (cyc 3).one 2 := (PointLabels.zmod 2)
def a : PointLabels (0 : ZMod 4) 3 := (PointLabels.zmod 3)
def test : Cochain (cyc 3) (ZMod 4) → Bool := Cochain.fullCenterIsKernel
private def group := Relabel.zeroShiftList (⊤ : Allowed (ZMod 4)) ((cyc 3).isoList (cyc 3) q) (fullKernelAutos a).values

private def batch0 : IndexedBatch 256 16 := ⟨[0, 1, 2, 3, 4, 5, 6, 7],⟨0x24810000000020810000000024810000000000000000000000002480,[215, 218, 221, 10, 13]⟩⟩
private theorem check0 : (batch0.decode (encodeNormalized q a)).correct
    (Cochain.code q a.equiv) group test ⟨0,[]⟩ := by decide +kernel

private def batch1 : IndexedBatch 256 16 := ⟨[8, 9, 10, 11, 12, 13, 14, 15],⟨0x24810000000024810000000024810000000000000000000000002480,[170, 215, 218, 221, 10, 13]⟩⟩
private theorem check1 : (batch1.decode (encodeNormalized q a)).correct
    (Cochain.code q a.equiv) group test batch0.target := by decide +kernel

private def batches : List (IndexedBatch 256 16) := [batch0, batch1]

private theorem completeInputs : batches.flatMap IndexedBatch.indices = List.finRange 16 := by decide +kernel

private theorem checked : ScanTrace (Cochain.code q a.equiv) group test ⟨0,[]⟩
    (batches.map (IndexedBatch.decode (encodeNormalized q a))) batch1.target :=
  .cons check0 ( .cons check1 (
  .nil _))

def representatives : List (Fin 256) := [170, 215, 218, 221, 10, 13]

theorem verified : reducedCatalogue q a test = representatives.map (Cochain.code q a.equiv).symm :=
  reducedCatalogue_eq_codes q a test batches batch1.target completeInputs checked

end NilpotentLoops.RoundFour.ReducedC4C3
