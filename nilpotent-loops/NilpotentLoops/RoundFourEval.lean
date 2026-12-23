module

public import NilpotentLoops.MixedFixed

/-! The executable small rows of the order-24 census. -/

@[expose] public section

namespace NilpotentLoops.RoundFour

open Loop CatalogData FixedSystem

def sixBinary (r : Nat) (ranks : List Nat) : Nat :=
  let labels := PointLabels.zmod 5
  binaryCount labels (AutEnumeration.literal (cyc 6) labels) r ranks +
    binaryCount labels (AutEnumeration.literal k2 labels) r ranks +
    binaryCount labels (AutEnumeration.literal k3 labels) r ranks

def threeBinary (r : Nat) (ranks : List Nat) : Nat :=
  let l := PointLabels.zmod 2
  binaryCount l (AutEnumeration.literal (cyc 3) l) r ranks

def fourMixed (r : Nat) (ranks : List Nat) : Nat :=
  mixedCount (PointLabels.zmod 3) (AutEnumeration.literal (cyc 4) (PointLabels.zmod 3)) r ranks +
    mixedCount PointLabels.v4 (AutEnumeration.literal klein PointLabels.v4) r ranks

def twoMixed (r : Nat) (ranks : List Nat) : Nat :=
  let l := PointLabels.zmod 1
  mixedCount l (AutEnumeration.literal (cyc 2) l) r ranks

def oneMixed (r : Nat) (ranks : List Nat) : Nat :=
  let l : PointLabels triv.one 0 := ⟨Equiv.refl _, rfl⟩
  mixedCount l (AutEnumeration.literal triv l) r ranks

def pureFlags : List Nat :=
  [sixBinary 2 [], sixBinary 2 [1], threeBinary 3 [], threeBinary 3 [1],
    threeBinary 3 [2], threeBinary 3 [1,2]]

def mixedFlags : List Nat :=
  [fourMixed 1 [], twoMixed 2 [], twoMixed 2 [1], oneMixed 3 [],
    oneMixed 3 [1], oneMixed 3 [2], oneMixed 3 [1,2]]

structure BaseSpec {m : Nat} (r : Representative m) (n : Nat) where
  decEq : DecidableEq r.Carrier
  fintype : Fintype r.Carrier
  labels : PointLabels r.law.one n

def BaseSpec.ofLabels {m n : Nat} {r : Representative m} (l : PointLabels r.law.one n) :
    BaseSpec r n :=
  ⟨fun x y => decidable_of_iff (l.equiv x = l.equiv y) l.equiv.injective.eq_iff,
    Fintype.ofEquiv _ l.equiv.symm, l⟩

abbrev EightSpec (i : OrderEightIndex) := BaseSpec (orderEightRep i) 7

def eightSpec : (i : OrderEightIndex) → EightSpec i
  | .inl (.inl h) => BaseSpec.ofLabels (r := orderEightRep (.inl (.inl h)))
      (PointLabels.prod (PointLabels.zmod 3) (PointLabels.zmod 1) (k := 7) (by decide))
  | .inl (.inr h) => BaseSpec.ofLabels (r := orderEightRep (.inl (.inr h)))
      (PointLabels.prod PointLabels.v4 (PointLabels.zmod 1) (k := 7) (by decide))
  | .inr j => Fin.cases (motive := fun j => EightSpec (.inr j))
      (BaseSpec.ofLabels (r := orderEightRep (.inr 0)) (PointLabels.zmod 7))
      (Fin.cases (motive := fun j => EightSpec (.inr j.succ))
        (BaseSpec.ofLabels (r := orderEightRep (.inr 1)) (PointLabels.prod
          (PointLabels.zmod 3) (PointLabels.zmod 1) (k := 7) (by decide)))
        (fun i => BaseSpec.ofLabels (r := orderEightRep (.inr i.succ.succ)) (PointLabels.prod
          PointLabels.v4 (PointLabels.zmod 1) (k := 7) (by decide))))
      j

def eightTerm (i : OrderEightIndex) : Nat :=
  let spec := eightSpec i
  let _ := spec.decEq
  let _ := spec.fintype
  ternaryCount spec.labels (orderEightAutEnumeration i)

def orderEightEnumeration : Enumeration OrderEightIndex := by
  have hC4 := (Cochain.catalogue_spec (Q := cyc 4) (A := ZMod 2)
    (PointLabels.zmod 3) (PointLabels.zmod 1) (fun _ => true)).2.1
  have hV4 := (Cochain.catalogue_spec (Q := klein) (A := ZMod 2)
    PointLabels.v4 (PointLabels.zmod 1) (fun _ => true)).2.1
  exact ((Enumeration.ofMembers order8C4Exact
    (nodup_of_orbit_pairwise (hC4.filter _))).sum
    (Enumeration.ofMembers order8V4Exact (nodup_of_orbit_pairwise (hV4.filter _)))).sum
    (Enumeration.fin 3)

def centralThree : Nat := (orderEightEnumeration.values.map eightTerm).sum

def exceptionalSpec : (i : ExceptionalIndex) → BaseSpec (exceptionalRep i) 11
  | .inl (.inl h) => BaseSpec.ofLabels (r := exceptionalRep (.inl (.inl h)))
    (PointLabels.prod (PointLabels.zmod 3) (PointLabels.zmod 2) (k := 11) (by decide))
  | .inl (.inr h) => BaseSpec.ofLabels (r := exceptionalRep (.inl (.inr h)))
    (PointLabels.prod PointLabels.v4 (PointLabels.zmod 2) (k := 11) (by decide))
  | .inr (.inl h) => BaseSpec.ofLabels (r := exceptionalRep (.inr (.inl h)))
    (PointLabels.prod (PointLabels.zmod 2) (PointLabels.zmod 3) (k := 11) (by decide))
  | .inr (.inr h) => BaseSpec.ofLabels (r := exceptionalRep (.inr (.inr h)))
    (PointLabels.prod (PointLabels.zmod 2) PointLabels.v4 (k := 11) (by decide))

def exceptionalTerm (i : ExceptionalIndex) : Nat × Nat :=
  let spec := exceptionalSpec i
  let _ := spec.decEq
  let _ := spec.fintype
  ((exceptionalRep i).law.centerSize, binaryCount spec.labels (exceptionalAutEnumeration i) 1 [])


def exceptionalTerms : List (Nat × Nat) :=
  (order12C3C4.attach.map fun h => exceptionalTerm (.inl (.inl h))) ++
  (order12C3V4.attach.map fun h => exceptionalTerm (.inl (.inr h))) ++
  (order12C4C3.attach.map fun h => exceptionalTerm (.inr (.inl h))) ++
  (order12V4C3.attach.map fun h => exceptionalTerm (.inr (.inr h)))

def byCenter (rows : List (Nat × Nat)) (z : Nat) : Nat :=
  ((rows.filter (fun r => r.1 == z)).map Prod.snd).sum

def exceptionalRows : List Nat :=
  let terms := exceptionalTerms
  [byCenter terms 3, byCenter terms 4, byCenter terms 12]

def correction (t : Nat) (pure mixed : List Nat) : Int :=
  (t : Int) + (pure.zipWith (fun (x : Nat) (sgn : Int) => (x : Int) * sgn)
    [1,-1,1,-1,-1,1]).sum -
    (mixed.zipWith (fun (x : Nat) (sgn : Int) => (x : Int) * sgn)
      [1,1,-1,1,-1,-1,1]).sum

end NilpotentLoops.RoundFour
