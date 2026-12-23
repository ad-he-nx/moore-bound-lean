module

public import NilpotentLoops.Computation

/-! Catalogue data are generated in Lean from the small base operations. -/

@[expose] public section

namespace NilpotentLoops.CatalogData

open Loop

def order6 : List (Cochain (cyc 3) (ZMod 2)) :=
  Cochain.catalogue (PointLabels.zmod 2) (PointLabels.zmod 1) (fun _ => true)

def order8C4 : List (Cochain (cyc 4) (ZMod 2)) :=
  Cochain.catalogue (PointLabels.zmod 3) (PointLabels.zmod 1) (fun _ => true)

def order8V4 : List (Cochain klein (ZMod 2)) :=
  Cochain.catalogue PointLabels.v4 (PointLabels.zmod 1) (fun _ => true)

def order12C3C4 : List (Cochain (cyc 4) (ZMod 3)) :=
  Cochain.catalogue (PointLabels.zmod 3) (PointLabels.zmod 2) (fun _ => true)

def order12C3V4 : List (Cochain klein (ZMod 3)) :=
  Cochain.catalogue PointLabels.v4 (PointLabels.zmod 2) (fun _ => true)

def order12C4C3 : List (Cochain (cyc 3) (ZMod 4)) :=
  Cochain.catalogue (PointLabels.zmod 2) (PointLabels.zmod 3) Cochain.fullCenterIsKernel

def order12V4C3 : List (Cochain (cyc 3) (ZMod 2 × ZMod 2)) :=
  Cochain.catalogue (PointLabels.zmod 2) PointLabels.v4 Cochain.fullCenterIsKernel

end NilpotentLoops.CatalogData
