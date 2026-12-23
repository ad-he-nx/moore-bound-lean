module

public import NilpotentLoops.TowerRankClaims
public import NilpotentLoops.SumCertificates
public import NilpotentLoops.CycSixCenter
public import NilpotentLoops.SixLowerReduction

/-! Certified upper contribution of one lower relabeling. -/

@[expose] public section

namespace NilpotentLoops.RoundFive.SliceC6A

open Tower FixedSystem Loop

set_option maxRecDepth 40000
set_option maxHeartbeats 1200000

def l : PointLabels (cyc 6).one 5 := baseLabels 0
def p : PointLabels ((cyc 6).one, (0 : Bit)) 11 := productLabels 0
def lower := sixRelabel (Iso.refl (cyc 6)) l 21

private def chart : List (List (Fin 11 × Fin 11)) := [
  [(9, 10), (10, 9)], [(9, 9), (10, 10)], [(9, 8), (10, 8)],
  [(9, 7), (10, 7)], [(9, 6), (10, 5)], [(9, 5), (10, 6)],
  [(9, 4), (10, 4)], [(9, 3), (10, 3)], [(9, 2), (10, 1)],
  [(9, 1), (10, 2)], [(9, 0), (10, 0)], [(8, 9), (8, 10)],
  [(8, 8)], [(8, 7)], [(8, 5), (8, 6)],
  [(8, 4)], [(8, 3)], [(8, 1), (8, 2)],
  [(8, 0)], [(7, 9), (7, 10)], [(7, 8)],
  [(7, 7)], [(7, 5), (7, 6)], [(7, 4)],
  [(7, 3)], [(7, 1), (7, 2)], [(7, 0)],
  [(5, 10), (6, 9)], [(5, 9), (6, 10)], [(5, 8), (6, 8)],
  [(5, 7), (6, 7)], [(5, 6), (6, 5)], [(5, 5), (6, 6)],
  [(5, 4), (6, 4)], [(5, 3), (6, 3)], [(5, 2), (6, 1)],
  [(5, 1), (6, 2)], [(5, 0), (6, 0)], [(4, 9), (4, 10)],
  [(4, 8)], [(4, 7)], [(4, 5), (4, 6)],
  [(4, 4)], [(4, 3)], [(4, 1), (4, 2)],
  [(4, 0)], [(3, 9), (3, 10)], [(3, 8)],
  [(3, 7)], [(3, 5), (3, 6)], [(3, 4)],
  [(3, 3)], [(3, 1), (3, 2)], [(3, 0)],
  [(1, 10), (2, 9)], [(1, 9), (2, 10)], [(1, 8), (2, 8)],
  [(1, 7), (2, 7)], [(1, 6), (2, 5)], [(1, 5), (2, 6)],
  [(1, 4), (2, 4)], [(1, 3), (2, 3)], [(1, 2), (2, 1)],
  [(1, 1), (2, 2)], [(1, 0), (2, 0)], [(0, 9), (0, 10)],
  [(0, 8)], [(0, 7)], [(0, 5), (0, 6)],
  [(0, 4)], [(0, 3)], [(0, 1), (0, 2)],
  [(0, 0)]
]

private def blockCode : Vector (Fin 73) 121 := #v[72, 71, 71, 70, 69, 68, 68, 67, 66, 65, 65, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54, 64, 62, 63, 61, 60, 58, 59, 57, 56, 54, 55, 53, 52, 52, 51, 50, 49, 49, 48, 47, 46, 46, 45, 44, 44, 43, 42, 41, 41, 40, 39, 38, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 37, 35, 36, 34, 33, 31, 32, 30, 29, 27, 28, 26, 25, 25, 24, 23, 22, 22, 21, 20, 19, 19, 18, 17, 17, 16, 15, 14, 14, 13, 12, 11, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 10, 8, 9, 7, 6, 4, 5, 3, 2, 0, 1]
private def offsetCode : Vector Nat 121 := #v[0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
private def seedCode : Vector (Fin 11 × Fin 11) 73 := #v[(9, 10), (9, 9), (9, 8), (9, 7), (9, 6), (9, 5), (9, 4), (9, 3), (9, 2), (9, 1), (9, 0), (8, 9), (8, 8), (8, 7), (8, 5), (8, 4), (8, 3), (8, 1), (8, 0), (7, 9), (7, 8), (7, 7), (7, 5), (7, 4), (7, 3), (7, 1), (7, 0), (5, 10), (5, 9), (5, 8), (5, 7), (5, 6), (5, 5), (5, 4), (5, 3), (5, 2), (5, 1), (5, 0), (4, 9), (4, 8), (4, 7), (4, 5), (4, 4), (4, 3), (4, 1), (4, 0), (3, 9), (3, 8), (3, 7), (3, 5), (3, 4), (3, 3), (3, 1), (3, 0), (1, 10), (1, 9), (1, 8), (1, 7), (1, 6), (1, 5), (1, 4), (1, 3), (1, 2), (1, 1), (1, 0), (0, 9), (0, 8), (0, 7), (0, 5), (0, 4), (0, 3), (0, 1), (0, 0)]
private def periodCode : Vector Nat 73 := #v[2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 2, 1, 1, 2, 1, 2, 1, 1, 2, 1, 1, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 2, 1, 1, 2, 1, 2, 1, 1, 2, 1, 1, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 2, 1, 1, 2, 1]
private def cycleData : CycleData (Fin 11 × Fin 11) 73 :=
  ⟨fun xy => blockCode[finProdFinEquiv xy], fun i => seedCode[i],
    fun i => periodCode[i], fun xy => offsetCode[finProdFinEquiv xy]⟩
private def perm : Fin 11 → Fin 11 := ![0, 2, 1, 3, 4, 6, 5, 7, 8, 10, 9]

private theorem perm_eq : upperMod p lower = perm :=
  funext (by decide +kernel : ∀ i : Fin 11, upperMod p lower i = perm i)

private theorem pair_eq : (pairPerm p lower).toFun = (fun x : Fin 11 × Fin 11 => (perm x.1,perm x.2)) := by
  have he := (nonidentityPerm_eq p lower).trans perm_eq
  funext x
  exact Prod.ext (congrFun he x.1) (congrFun he x.2)

private theorem chart_check : cycleData.Check (fun x : Fin 11 × Fin 11 => (perm x.1,perm x.2)) :=
  by decide +kernel

private theorem chart_valid : cycleData.Valid (pairPerm p lower) :=
  CycleData.check_valid (Eq.mpr (congrArg (fun f => cycleData.Check f) pair_eq) chart_check)

private def repr : BitVecOf 8 →+ BitVecOf 11 := binaryMatrix ![unitVector 0, unitVector 1, unitVector 3, unitVector 4, unitVector 5, unitVector 7, unitVector 8, unitVector 9]
private def conj : BitVecOf 3 →+ BitVecOf 11 := binaryMatrix ![unitVector 2, unitVector 6, unitVector 10]
private def backward : BitVecOf 11 →+ (BitVecOf 8 × BitVecOf 3) :=
  (binaryMatrix ![![1, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 1]]).prod (binaryMatrix ![![0, 0, 0], ![0, 0, 0], ![1, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 1, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 0], ![0, 0, 1]])

private theorem repr_check : ∀ i : Fin 8, backward (repr (unitVector i)) = (unitVector i,0) :=
  by decide +kernel
private def rawDifference (w : BitVecOf 11) : BitVecOf 11 := fun j => w j + w (perm j)
private theorem raw_check : ∀ i : Fin 3, backward (rawDifference (conj (unitVector i))) = (0,unitVector i) :=
  by decide +kernel
private theorem conj_check : ∀ i : Fin 3, backward (upperDifference p lower (conj (unitVector i))) = (0,unitVector i) := by
  intro i
  have he (w : BitVecOf 11) : upperDifference p lower w = rawDifference w := by
    funext j
    change w j + w (upperMod p lower j) = w j + w (perm j)
    rw [perm_eq]
  rw [he]
  exact raw_check i

private noncomputable def split : ShiftSplit lower :=
  splitFromLeftInverse p lower repr conj backward rfl repr_check conj_check

private def sample (i : Fin 256) : Vector Bit 12 :=
  tableOfShift p ((upperVec p).symm (repr ((digits 2 8).symm i)))

private def low : List (Form 25) := [
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)
]
def events : List (List (Form 25)) := [[(0, 0), (1028, 0), (2176, 0), (139264, 0), (4210688, 0), (35841, 0), (33804, 0), (141, 0), (70658, 0), (67604, 0), (4242, 0), (140292, 0), (135172, 0), (279560, 0), (270341, 0), (4325385, 0), (525328, 0), (540678, 0), (4194322, 0), (1054752, 0), (1049984, 0), (4388, 0), (2107456, 0), (2099840, 0), (131776, 0), (4212864, 0), (4198528, 0), (8390912, 0), (8396960, 0), (131360, 0), (16780800, 0), (16793792, 0), (4194884, 0), (13312, 0), (22528, 0), (57345, 0), (394241, 0), (4489220, 0), (73730, 0), (657410, 0), (589952, 0), (272392, 0), (172040, 0), (426112, 0), (536592, 0), (213008, 0), (4788224, 0), (1064992, 0), (12583968, 0), (9437188, 0), (2114624, 0), (20973632, 0), (18874500, 0), (8409344, 0), (5251328, 0), (9572352, 0), (16802304, 0), (6308352, 0), (23199744, 0)]]
private def atoms : List (List (ShiftAtom 11)) := [
  [⟨10, 11, 9, 8, 16777216⟩, ⟨11, 10, 9, 8, 16777216⟩], [⟨10, 10, 8, 9, 16777216⟩, ⟨11, 11, 8, 9, 16777216⟩],
  [⟨10, 9, 7, 6, 8388608⟩, ⟨11, 9, 6, 7, 8388608⟩], [⟨10, 8, 6, 7, 8388608⟩, ⟨11, 8, 7, 6, 8388608⟩],
  [⟨10, 7, 5, 4, 4194304⟩, ⟨11, 6, 5, 4, 4194304⟩], [⟨10, 6, 4, 5, 4194304⟩, ⟨11, 7, 4, 5, 4194304⟩],
  [⟨10, 5, 3, 2, 2097152⟩, ⟨11, 5, 2, 3, 2097152⟩], [⟨10, 4, 2, 3, 2097152⟩, ⟨11, 4, 3, 2, 2097152⟩],
  [⟨10, 3, 1, 0, 1048576⟩, ⟨11, 2, 1, 0, 1048576⟩], [⟨10, 2, 0, 1, 1048576⟩, ⟨11, 3, 0, 1, 1048576⟩],
  [⟨10, 1, 11, 10, 0⟩, ⟨11, 1, 10, 11, 0⟩], [⟨9, 10, 7, 6, 524288⟩, ⟨9, 11, 6, 7, 524288⟩],
  [⟨9, 9, 4, 5, 262144⟩], [⟨9, 8, 5, 4, 262144⟩],
  [⟨9, 6, 3, 2, 131072⟩, ⟨9, 7, 2, 3, 131072⟩], [⟨9, 5, 0, 1, 65536⟩],
  [⟨9, 4, 1, 0, 65536⟩], [⟨9, 2, 11, 10, 32768⟩, ⟨9, 3, 10, 11, 32768⟩],
  [⟨9, 1, 8, 9, 0⟩], [⟨8, 10, 6, 7, 524288⟩, ⟨8, 11, 7, 6, 524288⟩],
  [⟨8, 9, 5, 4, 262144⟩], [⟨8, 8, 4, 5, 262144⟩],
  [⟨8, 6, 2, 3, 131072⟩, ⟨8, 7, 3, 2, 131072⟩], [⟨8, 5, 1, 0, 65536⟩],
  [⟨8, 4, 0, 1, 65536⟩], [⟨8, 2, 10, 11, 32768⟩, ⟨8, 3, 11, 10, 32768⟩],
  [⟨8, 1, 9, 8, 0⟩], [⟨6, 11, 5, 4, 16384⟩, ⟨7, 10, 5, 4, 16384⟩],
  [⟨6, 10, 4, 5, 16384⟩, ⟨7, 11, 4, 5, 16384⟩], [⟨6, 9, 3, 2, 8192⟩, ⟨7, 9, 2, 3, 8192⟩],
  [⟨6, 8, 2, 3, 8192⟩, ⟨7, 8, 3, 2, 8192⟩], [⟨6, 7, 1, 0, 4096⟩, ⟨7, 6, 1, 0, 4096⟩],
  [⟨6, 6, 0, 1, 4096⟩, ⟨7, 7, 0, 1, 4096⟩], [⟨6, 5, 11, 10, 2048⟩, ⟨7, 5, 10, 11, 2048⟩],
  [⟨6, 4, 10, 11, 2048⟩, ⟨7, 4, 11, 10, 2048⟩], [⟨6, 3, 9, 8, 1024⟩, ⟨7, 2, 9, 8, 1024⟩],
  [⟨6, 2, 8, 9, 1024⟩, ⟨7, 3, 8, 9, 1024⟩], [⟨6, 1, 7, 6, 0⟩, ⟨7, 1, 6, 7, 0⟩],
  [⟨5, 10, 3, 2, 512⟩, ⟨5, 11, 2, 3, 512⟩], [⟨5, 9, 0, 1, 256⟩],
  [⟨5, 8, 1, 0, 256⟩], [⟨5, 6, 11, 10, 128⟩, ⟨5, 7, 10, 11, 128⟩],
  [⟨5, 5, 8, 9, 64⟩], [⟨5, 4, 9, 8, 64⟩],
  [⟨5, 2, 7, 6, 32⟩, ⟨5, 3, 6, 7, 32⟩], [⟨5, 1, 4, 5, 0⟩],
  [⟨4, 10, 2, 3, 512⟩, ⟨4, 11, 3, 2, 512⟩], [⟨4, 9, 1, 0, 256⟩],
  [⟨4, 8, 0, 1, 256⟩], [⟨4, 6, 10, 11, 128⟩, ⟨4, 7, 11, 10, 128⟩],
  [⟨4, 5, 9, 8, 64⟩], [⟨4, 4, 8, 9, 64⟩],
  [⟨4, 2, 6, 7, 32⟩, ⟨4, 3, 7, 6, 32⟩], [⟨4, 1, 5, 4, 0⟩],
  [⟨2, 11, 1, 0, 16⟩, ⟨3, 10, 1, 0, 16⟩], [⟨2, 10, 0, 1, 16⟩, ⟨3, 11, 0, 1, 16⟩],
  [⟨2, 9, 11, 10, 8⟩, ⟨3, 9, 10, 11, 8⟩], [⟨2, 8, 10, 11, 8⟩, ⟨3, 8, 11, 10, 8⟩],
  [⟨2, 7, 9, 8, 4⟩, ⟨3, 6, 9, 8, 4⟩], [⟨2, 6, 8, 9, 4⟩, ⟨3, 7, 8, 9, 4⟩],
  [⟨2, 5, 7, 6, 2⟩, ⟨3, 5, 6, 7, 2⟩], [⟨2, 4, 6, 7, 2⟩, ⟨3, 4, 7, 6, 2⟩],
  [⟨2, 3, 5, 4, 1⟩, ⟨3, 2, 5, 4, 1⟩], [⟨2, 2, 4, 5, 1⟩, ⟨3, 3, 4, 5, 1⟩],
  [⟨2, 1, 3, 2, 0⟩, ⟨3, 1, 2, 3, 0⟩], [⟨1, 10, 11, 10, 0⟩, ⟨1, 11, 10, 11, 0⟩],
  [⟨1, 9, 8, 9, 0⟩], [⟨1, 8, 9, 8, 0⟩],
  [⟨1, 6, 7, 6, 0⟩, ⟨1, 7, 6, 7, 0⟩], [⟨1, 5, 4, 5, 0⟩],
  [⟨1, 4, 5, 4, 0⟩], [⟨1, 2, 3, 2, 0⟩, ⟨1, 3, 2, 3, 0⟩],
  [⟨1, 1, 0, 1, 0⟩]
]

private theorem low_eq : Tower.lowerRows l lower = low := by decide +kernel
theorem events_eq : pruneEvents 25 (centerEvents l) = events := CycSixCenter.prune
private theorem chart_walks : ((List.finRange 73).map
    (fun i => rawOrbitWord (fun x : Fin 11 × Fin 11 => (perm x.1,perm x.2)) (cycleData.seed i) (cycleData.period i))) = chart :=
  by decide +kernel
private theorem atoms_materialized : prepareCycles l p (chart.map (List.map (labelledPair p))) = atoms :=
  by decide +kernel
private theorem atoms_eq : prepareCycles l p (cycleWords p lower cycleData) = atoms := by
  rw [cycleWords_raw p lower cycleData _ pair_eq,chart_walks,atoms_materialized]

private def score (i : Fin 256) : Nat := sliceRank 25 low events atoms (sample i)

private def indices0 : List (Fin 256) := [0, 1]
private def claims0 : List (Vector Bit 12 × RankClaim) := [
  (#v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], .evaluate 33554304), (#v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], .impossible 2)
]
private theorem points0 : indices0.map sample = claims0.map Prod.fst := by decide +kernel
private theorem check0 : rankClaimsCheck 25 low events atoms claims0 = true := by decide +kernel
private theorem subtotal0 : (indices0.map score).sum = 33554304 := by
  have hshape (xs : List (Fin 256)) : xs.map score = (xs.map sample).map (sliceRank 25 low events atoms) := by
    rw [List.map_map]
    rfl
  rw [hshape,points0,rankClaimsCheck_sound 25 low events atoms claims0 check0]
  all_goals decide +kernel

private def indices1 : List (Fin 256) := [2, 3]
private def claims1 : List (Vector Bit 12 × RankClaim) := [
  (#v[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], .impossible 13), (#v[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0], .impossible 2)
]
private theorem points1 : indices1.map sample = claims1.map Prod.fst := by decide +kernel
private theorem check1 : rankClaimsCheck 25 low events atoms claims1 = true := by decide +kernel
private theorem subtotal1 : (indices1.map score).sum = 0 := by
  have hshape (xs : List (Fin 256)) : xs.map score = (xs.map sample).map (sliceRank 25 low events atoms) := by
    rw [List.map_map]
    rfl
  rw [hshape,points1,rankClaimsCheck_sound 25 low events atoms claims1 check1]
  all_goals decide +kernel

private def indices2 : List (Fin 256) := [4, 5]
private def claims2 : List (Vector Bit 12 × RankClaim) := [
  (#v[0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], .impossible 13), (#v[0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0], .impossible 2)
]
private theorem points2 : indices2.map sample = claims2.map Prod.fst := by decide +kernel
private theorem check2 : rankClaimsCheck 25 low events atoms claims2 = true := by decide +kernel
private theorem subtotal2 : (indices2.map score).sum = 0 := by
  have hshape (xs : List (Fin 256)) : xs.map score = (xs.map sample).map (sliceRank 25 low events atoms) := by
    rw [List.map_map]
    rfl
  rw [hshape,points2,rankClaimsCheck_sound 25 low events atoms claims2 check2]
  all_goals decide +kernel

private def indices3 : List (Fin 256) := [6, 7]
private def claims3 : List (Vector Bit 12 × RankClaim) := [
  (#v[0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0], .impossible 15), (#v[0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0], .impossible 2)
]
private theorem points3 : indices3.map sample = claims3.map Prod.fst := by decide +kernel
private theorem check3 : rankClaimsCheck 25 low events atoms claims3 = true := by decide +kernel
private theorem subtotal3 : (indices3.map score).sum = 0 := by
  have hshape (xs : List (Fin 256)) : xs.map score = (xs.map sample).map (sliceRank 25 low events atoms) := by
    rw [List.map_map]
    rfl
  rw [hshape,points3,rankClaimsCheck_sound 25 low events atoms claims3 check3]
  all_goals decide +kernel

private def indices4 : List (Fin 256) := [8, 9, 10, 11, 12, 13, 14, 15]
private def claims4 : List (Vector Bit 12 × RankClaim) := [
  (#v[0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], .impossible 2), (#v[0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0], .impossible 6),
  (#v[0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0], .impossible 2), (#v[0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0], .impossible 6),
  (#v[0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0], .impossible 2), (#v[0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0], .impossible 6),
  (#v[0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0], .impossible 2), (#v[0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 0], .impossible 6)
]
private theorem points4 : indices4.map sample = claims4.map Prod.fst := by decide +kernel
private theorem check4 : rankClaimsCheck 25 low events atoms claims4 = true := by decide +kernel
private theorem subtotal4 : (indices4.map score).sum = 0 := by
  have hshape (xs : List (Fin 256)) : xs.map score = (xs.map sample).map (sliceRank 25 low events atoms) := by
    rw [List.map_map]
    rfl
  rw [hshape,points4,rankClaimsCheck_sound 25 low events atoms claims4 check4]
  all_goals decide +kernel

private def indices5 : List (Fin 256) := [16, 17, 18, 19, 20, 21, 22, 23]
private def claims5 : List (Vector Bit 12 × RankClaim) := [
  (#v[0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], .impossible 15), (#v[0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0], .impossible 2),
  (#v[0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0], .impossible 16), (#v[0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0], .impossible 2),
  (#v[0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0], .impossible 15), (#v[0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0], .impossible 2),
  (#v[0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0], .impossible 16), (#v[0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 1, 0], .impossible 2)
]
private theorem points5 : indices5.map sample = claims5.map Prod.fst := by decide +kernel
private theorem check5 : rankClaimsCheck 25 low events atoms claims5 = true := by decide +kernel
private theorem subtotal5 : (indices5.map score).sum = 0 := by
  have hshape (xs : List (Fin 256)) : xs.map score = (xs.map sample).map (sliceRank 25 low events atoms) := by
    rw [List.map_map]
    rfl
  rw [hshape,points5,rankClaimsCheck_sound 25 low events atoms claims5 check5]
  all_goals decide +kernel

private def indices6 : List (Fin 256) := [24, 25, 26, 27, 28, 29, 30, 31]
private def claims6 : List (Vector Bit 12 × RankClaim) := [
  (#v[0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0], .impossible 2), (#v[0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0], .impossible 6),
  (#v[0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0], .impossible 2), (#v[0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0], .impossible 6),
  (#v[0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0], .impossible 2), (#v[0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1, 0], .impossible 6),
  (#v[0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 0, 0], .impossible 2), (#v[0, 0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0], .impossible 6)
]
private theorem points6 : indices6.map sample = claims6.map Prod.fst := by decide +kernel
private theorem check6 : rankClaimsCheck 25 low events atoms claims6 = true := by decide +kernel
private theorem subtotal6 : (indices6.map score).sum = 0 := by
  have hshape (xs : List (Fin 256)) : xs.map score = (xs.map sample).map (sliceRank 25 low events atoms) := by
    rw [List.map_map]
    rfl
  rw [hshape,points6,rankClaimsCheck_sound 25 low events atoms claims6 check6]
  all_goals decide +kernel

private def indices7 : List (Fin 256) := [32, 33, 34, 35, 36, 37, 38, 39]
private def claims7 : List (Vector Bit 12 × RankClaim) := [
  (#v[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], .impossible 16), (#v[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0], .impossible 2),
  (#v[0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0], .impossible 15), (#v[0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0], .impossible 2),
  (#v[0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0], .impossible 16), (#v[0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0], .impossible 2),
  (#v[0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0], .impossible 15), (#v[0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 1, 0], .impossible 2)
]
private theorem points7 : indices7.map sample = claims7.map Prod.fst := by decide +kernel
private theorem check7 : rankClaimsCheck 25 low events atoms claims7 = true := by decide +kernel
private theorem subtotal7 : (indices7.map score).sum = 0 := by
  have hshape (xs : List (Fin 256)) : xs.map score = (xs.map sample).map (sliceRank 25 low events atoms) := by
    rw [List.map_map]
    rfl
  rw [hshape,points7,rankClaimsCheck_sound 25 low events atoms claims7 check7]
  all_goals decide +kernel

private def indices8 : List (Fin 256) := [40, 41, 42, 43, 44, 45, 46, 47]
private def claims8 : List (Vector Bit 12 × RankClaim) := [
  (#v[0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0], .impossible 2), (#v[0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0], .impossible 6),
  (#v[0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0], .impossible 2), (#v[0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 1, 0], .impossible 6),
  (#v[0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0], .impossible 2), (#v[0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0], .impossible 6),
  (#v[0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0], .impossible 2), (#v[0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0], .impossible 6)
]
private theorem points8 : indices8.map sample = claims8.map Prod.fst := by decide +kernel
private theorem check8 : rankClaimsCheck 25 low events atoms claims8 = true := by decide +kernel
private theorem subtotal8 : (indices8.map score).sum = 0 := by
  have hshape (xs : List (Fin 256)) : xs.map score = (xs.map sample).map (sliceRank 25 low events atoms) := by
    rw [List.map_map]
    rfl
  rw [hshape,points8,rankClaimsCheck_sound 25 low events atoms claims8 check8]
  all_goals decide +kernel

private def indices9 : List (Fin 256) := [48, 49, 50, 51, 52, 53, 54, 55]
private def claims9 : List (Vector Bit 12 × RankClaim) := [
  (#v[0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0], .impossible 12), (#v[0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0], .impossible 2),
  (#v[0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0], .impossible 12), (#v[0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0], .impossible 2),
  (#v[0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0], .impossible 12), (#v[0, 0, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0], .impossible 2),
  (#v[0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0], .impossible 12), (#v[0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 1, 0], .impossible 2)
]
private theorem points9 : indices9.map sample = claims9.map Prod.fst := by decide +kernel
private theorem check9 : rankClaimsCheck 25 low events atoms claims9 = true := by decide +kernel
private theorem subtotal9 : (indices9.map score).sum = 0 := by
  have hshape (xs : List (Fin 256)) : xs.map score = (xs.map sample).map (sliceRank 25 low events atoms) := by
    rw [List.map_map]
    rfl
  rw [hshape,points9,rankClaimsCheck_sound 25 low events atoms claims9 check9]
  all_goals decide +kernel

private def indices10 : List (Fin 256) := [56, 57, 58, 59, 60, 61, 62, 63]
private def claims10 : List (Vector Bit 12 × RankClaim) := [
  (#v[0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0], .impossible 2), (#v[0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 1, 0], .impossible 6),
  (#v[0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 0, 0], .impossible 2), (#v[0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 1, 0], .impossible 6),
  (#v[0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0], .impossible 2), (#v[0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 1, 0], .impossible 6),
  (#v[0, 0, 0, 0, 1, 1, 1, 0, 1, 1, 0, 0], .impossible 2), (#v[0, 0, 0, 0, 1, 1, 1, 0, 1, 1, 1, 0], .impossible 6)
]
private theorem points10 : indices10.map sample = claims10.map Prod.fst := by decide +kernel
private theorem check10 : rankClaimsCheck 25 low events atoms claims10 = true := by decide +kernel
private theorem subtotal10 : (indices10.map score).sum = 0 := by
  have hshape (xs : List (Fin 256)) : xs.map score = (xs.map sample).map (sliceRank 25 low events atoms) := by
    rw [List.map_map]
    rfl
  rw [hshape,points10,rankClaimsCheck_sound 25 low events atoms claims10 check10]
  all_goals decide +kernel

private def indices11 : List (Fin 256) := [64, 65, 66, 67, 68, 69, 70, 71]
private def claims11 : List (Vector Bit 12 × RankClaim) := [
  (#v[0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], .impossible 6), (#v[0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0], .impossible 2),
  (#v[0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0], .impossible 6), (#v[0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0], .impossible 2),
  (#v[0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0], .impossible 6), (#v[0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0], .impossible 2),
  (#v[0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0], .impossible 6), (#v[0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0], .impossible 2)
]
private theorem points11 : indices11.map sample = claims11.map Prod.fst := by decide +kernel
private theorem check11 : rankClaimsCheck 25 low events atoms claims11 = true := by decide +kernel
private theorem subtotal11 : (indices11.map score).sum = 0 := by
  have hshape (xs : List (Fin 256)) : xs.map score = (xs.map sample).map (sliceRank 25 low events atoms) := by
    rw [List.map_map]
    rfl
  rw [hshape,points11,rankClaimsCheck_sound 25 low events atoms claims11 check11]
  all_goals decide +kernel

private def indices12 : List (Fin 256) := [72, 73]
private def claims12 : List (Vector Bit 12 × RankClaim) := [
  (#v[0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0], .impossible 2), (#v[0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0], .evaluate 33554304)
]
private theorem points12 : indices12.map sample = claims12.map Prod.fst := by decide +kernel
private theorem check12 : rankClaimsCheck 25 low events atoms claims12 = true := by decide +kernel
private theorem subtotal12 : (indices12.map score).sum = 33554304 := by
  have hshape (xs : List (Fin 256)) : xs.map score = (xs.map sample).map (sliceRank 25 low events atoms) := by
    rw [List.map_map]
    rfl
  rw [hshape,points12,rankClaimsCheck_sound 25 low events atoms claims12 check12]
  all_goals decide +kernel

private def indices13 : List (Fin 256) := [74, 75]
private def claims13 : List (Vector Bit 12 × RankClaim) := [
  (#v[0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0], .impossible 2), (#v[0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0], .impossible 13)
]
private theorem points13 : indices13.map sample = claims13.map Prod.fst := by decide +kernel
private theorem check13 : rankClaimsCheck 25 low events atoms claims13 = true := by decide +kernel
private theorem subtotal13 : (indices13.map score).sum = 0 := by
  have hshape (xs : List (Fin 256)) : xs.map score = (xs.map sample).map (sliceRank 25 low events atoms) := by
    rw [List.map_map]
    rfl
  rw [hshape,points13,rankClaimsCheck_sound 25 low events atoms claims13 check13]
  all_goals decide +kernel

private def indices14 : List (Fin 256) := [76, 77]
private def claims14 : List (Vector Bit 12 × RankClaim) := [
  (#v[0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0], .impossible 2), (#v[0, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0], .impossible 13)
]
private theorem points14 : indices14.map sample = claims14.map Prod.fst := by decide +kernel
private theorem check14 : rankClaimsCheck 25 low events atoms claims14 = true := by decide +kernel
private theorem subtotal14 : (indices14.map score).sum = 0 := by
  have hshape (xs : List (Fin 256)) : xs.map score = (xs.map sample).map (sliceRank 25 low events atoms) := by
    rw [List.map_map]
    rfl
  rw [hshape,points14,rankClaimsCheck_sound 25 low events atoms claims14 check14]
  all_goals decide +kernel

private def indices15 : List (Fin 256) := [78, 79]
private def claims15 : List (Vector Bit 12 × RankClaim) := [
  (#v[0, 0, 1, 0, 0, 0, 1, 0, 1, 1, 0, 0], .impossible 2), (#v[0, 0, 1, 0, 0, 0, 1, 0, 1, 1, 1, 0], .impossible 15)
]
private theorem points15 : indices15.map sample = claims15.map Prod.fst := by decide +kernel
private theorem check15 : rankClaimsCheck 25 low events atoms claims15 = true := by decide +kernel
private theorem subtotal15 : (indices15.map score).sum = 0 := by
  have hshape (xs : List (Fin 256)) : xs.map score = (xs.map sample).map (sliceRank 25 low events atoms) := by
    rw [List.map_map]
    rfl
  rw [hshape,points15,rankClaimsCheck_sound 25 low events atoms claims15 check15]
  all_goals decide +kernel

private def indices16 : List (Fin 256) := [80, 81, 82, 83, 84, 85, 86, 87]
private def claims16 : List (Vector Bit 12 × RankClaim) := [
  (#v[0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0], .impossible 6), (#v[0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0], .impossible 2),
  (#v[0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0], .impossible 6), (#v[0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 1, 0], .impossible 2),
  (#v[0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0], .impossible 6), (#v[0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0], .impossible 2),
  (#v[0, 0, 1, 0, 0, 1, 0, 0, 1, 1, 0, 0], .impossible 6), (#v[0, 0, 1, 0, 0, 1, 0, 0, 1, 1, 1, 0], .impossible 2)
]
private theorem points16 : indices16.map sample = claims16.map Prod.fst := by decide +kernel
private theorem check16 : rankClaimsCheck 25 low events atoms claims16 = true := by decide +kernel
private theorem subtotal16 : (indices16.map score).sum = 0 := by
  have hshape (xs : List (Fin 256)) : xs.map score = (xs.map sample).map (sliceRank 25 low events atoms) := by
    rw [List.map_map]
    rfl
  rw [hshape,points16,rankClaimsCheck_sound 25 low events atoms claims16 check16]
  all_goals decide +kernel

private def indices17 : List (Fin 256) := [88, 89, 90, 91, 92, 93, 94, 95]
private def claims17 : List (Vector Bit 12 × RankClaim) := [
  (#v[0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0], .impossible 2), (#v[0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0], .impossible 15),
  (#v[0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0], .impossible 2), (#v[0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0], .impossible 16),
  (#v[0, 0, 1, 0, 0, 1, 1, 0, 1, 0, 0, 0], .impossible 2), (#v[0, 0, 1, 0, 0, 1, 1, 0, 1, 0, 1, 0], .impossible 15),
  (#v[0, 0, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0], .impossible 2), (#v[0, 0, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0], .impossible 16)
]
private theorem points17 : indices17.map sample = claims17.map Prod.fst := by decide +kernel
private theorem check17 : rankClaimsCheck 25 low events atoms claims17 = true := by decide +kernel
private theorem subtotal17 : (indices17.map score).sum = 0 := by
  have hshape (xs : List (Fin 256)) : xs.map score = (xs.map sample).map (sliceRank 25 low events atoms) := by
    rw [List.map_map]
    rfl
  rw [hshape,points17,rankClaimsCheck_sound 25 low events atoms claims17 check17]
  all_goals decide +kernel

private def indices18 : List (Fin 256) := [96, 97, 98, 99, 100, 101, 102, 103]
private def claims18 : List (Vector Bit 12 × RankClaim) := [
  (#v[0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0], .impossible 6), (#v[0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0], .impossible 2),
  (#v[0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0], .impossible 6), (#v[0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0], .impossible 2),
  (#v[0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0], .impossible 6), (#v[0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0], .impossible 2),
  (#v[0, 0, 1, 0, 1, 0, 0, 0, 1, 1, 0, 0], .impossible 6), (#v[0, 0, 1, 0, 1, 0, 0, 0, 1, 1, 1, 0], .impossible 2)
]
private theorem points18 : indices18.map sample = claims18.map Prod.fst := by decide +kernel
private theorem check18 : rankClaimsCheck 25 low events atoms claims18 = true := by decide +kernel
private theorem subtotal18 : (indices18.map score).sum = 0 := by
  have hshape (xs : List (Fin 256)) : xs.map score = (xs.map sample).map (sliceRank 25 low events atoms) := by
    rw [List.map_map]
    rfl
  rw [hshape,points18,rankClaimsCheck_sound 25 low events atoms claims18 check18]
  all_goals decide +kernel

private def indices19 : List (Fin 256) := [104, 105, 106, 107, 108, 109, 110, 111]
private def claims19 : List (Vector Bit 12 × RankClaim) := [
  (#v[0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0], .impossible 2), (#v[0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0], .impossible 16),
  (#v[0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 0, 0], .impossible 2), (#v[0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 1, 0], .impossible 15),
  (#v[0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0], .impossible 2), (#v[0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0], .impossible 16),
  (#v[0, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0], .impossible 2), (#v[0, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 0], .impossible 15)
]
private theorem points19 : indices19.map sample = claims19.map Prod.fst := by decide +kernel
private theorem check19 : rankClaimsCheck 25 low events atoms claims19 = true := by decide +kernel
private theorem subtotal19 : (indices19.map score).sum = 0 := by
  have hshape (xs : List (Fin 256)) : xs.map score = (xs.map sample).map (sliceRank 25 low events atoms) := by
    rw [List.map_map]
    rfl
  rw [hshape,points19,rankClaimsCheck_sound 25 low events atoms claims19 check19]
  all_goals decide +kernel

private def indices20 : List (Fin 256) := [112, 113, 114, 115, 116, 117, 118, 119]
private def claims20 : List (Vector Bit 12 × RankClaim) := [
  (#v[0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0], .impossible 6), (#v[0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 1, 0], .impossible 2),
  (#v[0, 0, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0], .impossible 6), (#v[0, 0, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0], .impossible 2),
  (#v[0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 0, 0], .impossible 6), (#v[0, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 0], .impossible 2),
  (#v[0, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0], .impossible 6), (#v[0, 0, 1, 0, 1, 1, 0, 0, 1, 1, 1, 0], .impossible 2)
]
private theorem points20 : indices20.map sample = claims20.map Prod.fst := by decide +kernel
private theorem check20 : rankClaimsCheck 25 low events atoms claims20 = true := by decide +kernel
private theorem subtotal20 : (indices20.map score).sum = 0 := by
  have hshape (xs : List (Fin 256)) : xs.map score = (xs.map sample).map (sliceRank 25 low events atoms) := by
    rw [List.map_map]
    rfl
  rw [hshape,points20,rankClaimsCheck_sound 25 low events atoms claims20 check20]
  all_goals decide +kernel

private def indices21 : List (Fin 256) := [120, 121, 122, 123, 124, 125, 126, 127]
private def claims21 : List (Vector Bit 12 × RankClaim) := [
  (#v[0, 0, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0], .impossible 2), (#v[0, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 0], .impossible 12),
  (#v[0, 0, 1, 0, 1, 1, 1, 0, 0, 1, 0, 0], .impossible 2), (#v[0, 0, 1, 0, 1, 1, 1, 0, 0, 1, 1, 0], .impossible 12),
  (#v[0, 0, 1, 0, 1, 1, 1, 0, 1, 0, 0, 0], .impossible 2), (#v[0, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0], .impossible 12),
  (#v[0, 0, 1, 0, 1, 1, 1, 0, 1, 1, 0, 0], .impossible 2), (#v[0, 0, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0], .impossible 12)
]
private theorem points21 : indices21.map sample = claims21.map Prod.fst := by decide +kernel
private theorem check21 : rankClaimsCheck 25 low events atoms claims21 = true := by decide +kernel
private theorem subtotal21 : (indices21.map score).sum = 0 := by
  have hshape (xs : List (Fin 256)) : xs.map score = (xs.map sample).map (sliceRank 25 low events atoms) := by
    rw [List.map_map]
    rfl
  rw [hshape,points21,rankClaimsCheck_sound 25 low events atoms claims21 check21]
  all_goals decide +kernel

private def indices22 : List (Fin 256) := [128, 129, 130, 131, 132, 133, 134, 135]
private def claims22 : List (Vector Bit 12 × RankClaim) := [
  (#v[0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], .impossible 18), (#v[0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], .impossible 2),
  (#v[0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], .impossible 13), (#v[0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0], .impossible 2),
  (#v[0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], .impossible 13), (#v[0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0], .impossible 2),
  (#v[0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0], .impossible 18), (#v[0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0], .impossible 2)
]
private theorem points22 : indices22.map sample = claims22.map Prod.fst := by decide +kernel
private theorem check22 : rankClaimsCheck 25 low events atoms claims22 = true := by decide +kernel
private theorem subtotal22 : (indices22.map score).sum = 0 := by
  have hshape (xs : List (Fin 256)) : xs.map score = (xs.map sample).map (sliceRank 25 low events atoms) := by
    rw [List.map_map]
    rfl
  rw [hshape,points22,rankClaimsCheck_sound 25 low events atoms claims22 check22]
  all_goals decide +kernel

private def indices23 : List (Fin 256) := [136, 137, 138, 139, 140, 141, 142, 143]
private def claims23 : List (Vector Bit 12 × RankClaim) := [
  (#v[0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], .impossible 2), (#v[0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0], .impossible 6),
  (#v[0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0], .impossible 2), (#v[0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0], .impossible 6),
  (#v[0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0], .impossible 2), (#v[0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0], .impossible 6),
  (#v[0, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0], .impossible 2), (#v[0, 1, 0, 0, 0, 0, 1, 0, 1, 1, 1, 0], .impossible 6)
]
private theorem points23 : indices23.map sample = claims23.map Prod.fst := by decide +kernel
private theorem check23 : rankClaimsCheck 25 low events atoms claims23 = true := by decide +kernel
private theorem subtotal23 : (indices23.map score).sum = 0 := by
  have hshape (xs : List (Fin 256)) : xs.map score = (xs.map sample).map (sliceRank 25 low events atoms) := by
    rw [List.map_map]
    rfl
  rw [hshape,points23,rankClaimsCheck_sound 25 low events atoms claims23 check23]
  all_goals decide +kernel

private def indices24 : List (Fin 256) := [144, 145]
private def claims24 : List (Vector Bit 12 × RankClaim) := [
  (#v[0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], .impossible 18), (#v[0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0], .impossible 2)
]
private theorem points24 : indices24.map sample = claims24.map Prod.fst := by decide +kernel
private theorem check24 : rankClaimsCheck 25 low events atoms claims24 = true := by decide +kernel
private theorem subtotal24 : (indices24.map score).sum = 0 := by
  have hshape (xs : List (Fin 256)) : xs.map score = (xs.map sample).map (sliceRank 25 low events atoms) := by
    rw [List.map_map]
    rfl
  rw [hshape,points24,rankClaimsCheck_sound 25 low events atoms claims24 check24]
  all_goals decide +kernel

private def indices25 : List (Fin 256) := [146, 147]
private def claims25 : List (Vector Bit 12 × RankClaim) := [
  (#v[0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0], .evaluate 2097144), (#v[0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0], .impossible 2)
]
private theorem points25 : indices25.map sample = claims25.map Prod.fst := by decide +kernel
private theorem check25 : rankClaimsCheck 25 low events atoms claims25 = true := by decide +kernel
private theorem subtotal25 : (indices25.map score).sum = 2097144 := by
  have hshape (xs : List (Fin 256)) : xs.map score = (xs.map sample).map (sliceRank 25 low events atoms) := by
    rw [List.map_map]
    rfl
  rw [hshape,points25,rankClaimsCheck_sound 25 low events atoms claims25 check25]
  all_goals decide +kernel

private def indices26 : List (Fin 256) := [148, 149]
private def claims26 : List (Vector Bit 12 × RankClaim) := [
  (#v[0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0], .evaluate 2097144), (#v[0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0], .impossible 2)
]
private theorem points26 : indices26.map sample = claims26.map Prod.fst := by decide +kernel
private theorem check26 : rankClaimsCheck 25 low events atoms claims26 = true := by decide +kernel
private theorem subtotal26 : (indices26.map score).sum = 2097144 := by
  have hshape (xs : List (Fin 256)) : xs.map score = (xs.map sample).map (sliceRank 25 low events atoms) := by
    rw [List.map_map]
    rfl
  rw [hshape,points26,rankClaimsCheck_sound 25 low events atoms claims26 check26]
  all_goals decide +kernel

private def indices27 : List (Fin 256) := [150, 151]
private def claims27 : List (Vector Bit 12 × RankClaim) := [
  (#v[0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0], .impossible 18), (#v[0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 1, 0], .impossible 2)
]
private theorem points27 : indices27.map sample = claims27.map Prod.fst := by decide +kernel
private theorem check27 : rankClaimsCheck 25 low events atoms claims27 = true := by decide +kernel
private theorem subtotal27 : (indices27.map score).sum = 0 := by
  have hshape (xs : List (Fin 256)) : xs.map score = (xs.map sample).map (sliceRank 25 low events atoms) := by
    rw [List.map_map]
    rfl
  rw [hshape,points27,rankClaimsCheck_sound 25 low events atoms claims27 check27]
  all_goals decide +kernel

private def indices28 : List (Fin 256) := [152, 153, 154, 155, 156, 157, 158, 159]
private def claims28 : List (Vector Bit 12 × RankClaim) := [
  (#v[0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0], .impossible 2), (#v[0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 1, 0], .impossible 6),
  (#v[0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 0, 0], .impossible 2), (#v[0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0], .impossible 6),
  (#v[0, 1, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0], .impossible 2), (#v[0, 1, 0, 0, 0, 1, 1, 0, 1, 0, 1, 0], .impossible 6),
  (#v[0, 1, 0, 0, 0, 1, 1, 0, 1, 1, 0, 0], .impossible 2), (#v[0, 1, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0], .impossible 6)
]
private theorem points28 : indices28.map sample = claims28.map Prod.fst := by decide +kernel
private theorem check28 : rankClaimsCheck 25 low events atoms claims28 = true := by decide +kernel
private theorem subtotal28 : (indices28.map score).sum = 0 := by
  have hshape (xs : List (Fin 256)) : xs.map score = (xs.map sample).map (sliceRank 25 low events atoms) := by
    rw [List.map_map]
    rfl
  rw [hshape,points28,rankClaimsCheck_sound 25 low events atoms claims28 check28]
  all_goals decide +kernel

private def indices29 : List (Fin 256) := [160, 161]
private def claims29 : List (Vector Bit 12 × RankClaim) := [
  (#v[0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], .impossible 18), (#v[0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0], .impossible 2)
]
private theorem points29 : indices29.map sample = claims29.map Prod.fst := by decide +kernel
private theorem check29 : rankClaimsCheck 25 low events atoms claims29 = true := by decide +kernel
private theorem subtotal29 : (indices29.map score).sum = 0 := by
  have hshape (xs : List (Fin 256)) : xs.map score = (xs.map sample).map (sliceRank 25 low events atoms) := by
    rw [List.map_map]
    rfl
  rw [hshape,points29,rankClaimsCheck_sound 25 low events atoms claims29 check29]
  all_goals decide +kernel

private def indices30 : List (Fin 256) := [162, 163]
private def claims30 : List (Vector Bit 12 × RankClaim) := [
  (#v[0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0], .evaluate 2097144), (#v[0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0], .impossible 2)
]
private theorem points30 : indices30.map sample = claims30.map Prod.fst := by decide +kernel
private theorem check30 : rankClaimsCheck 25 low events atoms claims30 = true := by decide +kernel
private theorem subtotal30 : (indices30.map score).sum = 2097144 := by
  have hshape (xs : List (Fin 256)) : xs.map score = (xs.map sample).map (sliceRank 25 low events atoms) := by
    rw [List.map_map]
    rfl
  rw [hshape,points30,rankClaimsCheck_sound 25 low events atoms claims30 check30]
  all_goals decide +kernel

private def indices31 : List (Fin 256) := [164, 165]
private def claims31 : List (Vector Bit 12 × RankClaim) := [
  (#v[0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0], .evaluate 2097144), (#v[0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 1, 0], .impossible 2)
]
private theorem points31 : indices31.map sample = claims31.map Prod.fst := by decide +kernel
private theorem check31 : rankClaimsCheck 25 low events atoms claims31 = true := by decide +kernel
private theorem subtotal31 : (indices31.map score).sum = 2097144 := by
  have hshape (xs : List (Fin 256)) : xs.map score = (xs.map sample).map (sliceRank 25 low events atoms) := by
    rw [List.map_map]
    rfl
  rw [hshape,points31,rankClaimsCheck_sound 25 low events atoms claims31 check31]
  all_goals decide +kernel

private def indices32 : List (Fin 256) := [166, 167]
private def claims32 : List (Vector Bit 12 × RankClaim) := [
  (#v[0, 1, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0], .impossible 18), (#v[0, 1, 0, 0, 1, 0, 0, 0, 1, 1, 1, 0], .impossible 2)
]
private theorem points32 : indices32.map sample = claims32.map Prod.fst := by decide +kernel
private theorem check32 : rankClaimsCheck 25 low events atoms claims32 = true := by decide +kernel
private theorem subtotal32 : (indices32.map score).sum = 0 := by
  have hshape (xs : List (Fin 256)) : xs.map score = (xs.map sample).map (sliceRank 25 low events atoms) := by
    rw [List.map_map]
    rfl
  rw [hshape,points32,rankClaimsCheck_sound 25 low events atoms claims32 check32]
  all_goals decide +kernel

private def indices33 : List (Fin 256) := [168, 169, 170, 171, 172, 173, 174, 175]
private def claims33 : List (Vector Bit 12 × RankClaim) := [
  (#v[0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0], .impossible 2), (#v[0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0], .impossible 6),
  (#v[0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0], .impossible 2), (#v[0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 1, 0], .impossible 6),
  (#v[0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0], .impossible 2), (#v[0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0], .impossible 6),
  (#v[0, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0], .impossible 2), (#v[0, 1, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0], .impossible 6)
]
private theorem points33 : indices33.map sample = claims33.map Prod.fst := by decide +kernel
private theorem check33 : rankClaimsCheck 25 low events atoms claims33 = true := by decide +kernel
private theorem subtotal33 : (indices33.map score).sum = 0 := by
  have hshape (xs : List (Fin 256)) : xs.map score = (xs.map sample).map (sliceRank 25 low events atoms) := by
    rw [List.map_map]
    rfl
  rw [hshape,points33,rankClaimsCheck_sound 25 low events atoms claims33 check33]
  all_goals decide +kernel

private def indices34 : List (Fin 256) := [176, 177, 178, 179, 180, 181, 182, 183]
private def claims34 : List (Vector Bit 12 × RankClaim) := [
  (#v[0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0], .impossible 12), (#v[0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 1, 0], .impossible 2),
  (#v[0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0, 0], .impossible 12), (#v[0, 1, 0, 0, 1, 1, 0, 0, 0, 1, 1, 0], .impossible 2),
  (#v[0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0], .impossible 12), (#v[0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 0], .impossible 2),
  (#v[0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0], .impossible 12), (#v[0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 1, 0], .impossible 2)
]
private theorem points34 : indices34.map sample = claims34.map Prod.fst := by decide +kernel
private theorem check34 : rankClaimsCheck 25 low events atoms claims34 = true := by decide +kernel
private theorem subtotal34 : (indices34.map score).sum = 0 := by
  have hshape (xs : List (Fin 256)) : xs.map score = (xs.map sample).map (sliceRank 25 low events atoms) := by
    rw [List.map_map]
    rfl
  rw [hshape,points34,rankClaimsCheck_sound 25 low events atoms claims34 check34]
  all_goals decide +kernel

private def indices35 : List (Fin 256) := [184, 185, 186, 187, 188, 189, 190, 191]
private def claims35 : List (Vector Bit 12 × RankClaim) := [
  (#v[0, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0], .impossible 2), (#v[0, 1, 0, 0, 1, 1, 1, 0, 0, 0, 1, 0], .impossible 6),
  (#v[0, 1, 0, 0, 1, 1, 1, 0, 0, 1, 0, 0], .impossible 2), (#v[0, 1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 0], .impossible 6),
  (#v[0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0], .impossible 2), (#v[0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 1, 0], .impossible 6),
  (#v[0, 1, 0, 0, 1, 1, 1, 0, 1, 1, 0, 0], .impossible 2), (#v[0, 1, 0, 0, 1, 1, 1, 0, 1, 1, 1, 0], .impossible 6)
]
private theorem points35 : indices35.map sample = claims35.map Prod.fst := by decide +kernel
private theorem check35 : rankClaimsCheck 25 low events atoms claims35 = true := by decide +kernel
private theorem subtotal35 : (indices35.map score).sum = 0 := by
  have hshape (xs : List (Fin 256)) : xs.map score = (xs.map sample).map (sliceRank 25 low events atoms) := by
    rw [List.map_map]
    rfl
  rw [hshape,points35,rankClaimsCheck_sound 25 low events atoms claims35 check35]
  all_goals decide +kernel

private def indices36 : List (Fin 256) := [192, 193, 194, 195, 196, 197, 198, 199]
private def claims36 : List (Vector Bit 12 × RankClaim) := [
  (#v[0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], .impossible 6), (#v[0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0], .impossible 2),
  (#v[0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0], .impossible 6), (#v[0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0], .impossible 2),
  (#v[0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0], .impossible 6), (#v[0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0], .impossible 2),
  (#v[0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0], .impossible 6), (#v[0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 0], .impossible 2)
]
private theorem points36 : indices36.map sample = claims36.map Prod.fst := by decide +kernel
private theorem check36 : rankClaimsCheck 25 low events atoms claims36 = true := by decide +kernel
private theorem subtotal36 : (indices36.map score).sum = 0 := by
  have hshape (xs : List (Fin 256)) : xs.map score = (xs.map sample).map (sliceRank 25 low events atoms) := by
    rw [List.map_map]
    rfl
  rw [hshape,points36,rankClaimsCheck_sound 25 low events atoms claims36 check36]
  all_goals decide +kernel

private def indices37 : List (Fin 256) := [200, 201, 202, 203, 204, 205, 206, 207]
private def claims37 : List (Vector Bit 12 × RankClaim) := [
  (#v[0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0], .impossible 2), (#v[0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0], .impossible 18),
  (#v[0, 1, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0], .impossible 2), (#v[0, 1, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0], .impossible 13),
  (#v[0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0], .impossible 2), (#v[0, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0], .impossible 13),
  (#v[0, 1, 1, 0, 0, 0, 1, 0, 1, 1, 0, 0], .impossible 2), (#v[0, 1, 1, 0, 0, 0, 1, 0, 1, 1, 1, 0], .impossible 18)
]
private theorem points37 : indices37.map sample = claims37.map Prod.fst := by decide +kernel
private theorem check37 : rankClaimsCheck 25 low events atoms claims37 = true := by decide +kernel
private theorem subtotal37 : (indices37.map score).sum = 0 := by
  have hshape (xs : List (Fin 256)) : xs.map score = (xs.map sample).map (sliceRank 25 low events atoms) := by
    rw [List.map_map]
    rfl
  rw [hshape,points37,rankClaimsCheck_sound 25 low events atoms claims37 check37]
  all_goals decide +kernel

private def indices38 : List (Fin 256) := [208, 209, 210, 211, 212, 213, 214, 215]
private def claims38 : List (Vector Bit 12 × RankClaim) := [
  (#v[0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0], .impossible 6), (#v[0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0], .impossible 2),
  (#v[0, 1, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0], .impossible 6), (#v[0, 1, 1, 0, 0, 1, 0, 0, 0, 1, 1, 0], .impossible 2),
  (#v[0, 1, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0], .impossible 6), (#v[0, 1, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0], .impossible 2),
  (#v[0, 1, 1, 0, 0, 1, 0, 0, 1, 1, 0, 0], .impossible 6), (#v[0, 1, 1, 0, 0, 1, 0, 0, 1, 1, 1, 0], .impossible 2)
]
private theorem points38 : indices38.map sample = claims38.map Prod.fst := by decide +kernel
private theorem check38 : rankClaimsCheck 25 low events atoms claims38 = true := by decide +kernel
private theorem subtotal38 : (indices38.map score).sum = 0 := by
  have hshape (xs : List (Fin 256)) : xs.map score = (xs.map sample).map (sliceRank 25 low events atoms) := by
    rw [List.map_map]
    rfl
  rw [hshape,points38,rankClaimsCheck_sound 25 low events atoms claims38 check38]
  all_goals decide +kernel

private def indices39 : List (Fin 256) := [216, 217]
private def claims39 : List (Vector Bit 12 × RankClaim) := [
  (#v[0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0], .impossible 2), (#v[0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 1, 0], .impossible 18)
]
private theorem points39 : indices39.map sample = claims39.map Prod.fst := by decide +kernel
private theorem check39 : rankClaimsCheck 25 low events atoms claims39 = true := by decide +kernel
private theorem subtotal39 : (indices39.map score).sum = 0 := by
  have hshape (xs : List (Fin 256)) : xs.map score = (xs.map sample).map (sliceRank 25 low events atoms) := by
    rw [List.map_map]
    rfl
  rw [hshape,points39,rankClaimsCheck_sound 25 low events atoms claims39 check39]
  all_goals decide +kernel

private def indices40 : List (Fin 256) := [218, 219]
private def claims40 : List (Vector Bit 12 × RankClaim) := [
  (#v[0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 0, 0], .impossible 2), (#v[0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0], .evaluate 2097144)
]
private theorem points40 : indices40.map sample = claims40.map Prod.fst := by decide +kernel
private theorem check40 : rankClaimsCheck 25 low events atoms claims40 = true := by decide +kernel
private theorem subtotal40 : (indices40.map score).sum = 2097144 := by
  have hshape (xs : List (Fin 256)) : xs.map score = (xs.map sample).map (sliceRank 25 low events atoms) := by
    rw [List.map_map]
    rfl
  rw [hshape,points40,rankClaimsCheck_sound 25 low events atoms claims40 check40]
  all_goals decide +kernel

private def indices41 : List (Fin 256) := [220, 221]
private def claims41 : List (Vector Bit 12 × RankClaim) := [
  (#v[0, 1, 1, 0, 0, 1, 1, 0, 1, 0, 0, 0], .impossible 2), (#v[0, 1, 1, 0, 0, 1, 1, 0, 1, 0, 1, 0], .evaluate 2097144)
]
private theorem points41 : indices41.map sample = claims41.map Prod.fst := by decide +kernel
private theorem check41 : rankClaimsCheck 25 low events atoms claims41 = true := by decide +kernel
private theorem subtotal41 : (indices41.map score).sum = 2097144 := by
  have hshape (xs : List (Fin 256)) : xs.map score = (xs.map sample).map (sliceRank 25 low events atoms) := by
    rw [List.map_map]
    rfl
  rw [hshape,points41,rankClaimsCheck_sound 25 low events atoms claims41 check41]
  all_goals decide +kernel

private def indices42 : List (Fin 256) := [222, 223]
private def claims42 : List (Vector Bit 12 × RankClaim) := [
  (#v[0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 0, 0], .impossible 2), (#v[0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0], .impossible 18)
]
private theorem points42 : indices42.map sample = claims42.map Prod.fst := by decide +kernel
private theorem check42 : rankClaimsCheck 25 low events atoms claims42 = true := by decide +kernel
private theorem subtotal42 : (indices42.map score).sum = 0 := by
  have hshape (xs : List (Fin 256)) : xs.map score = (xs.map sample).map (sliceRank 25 low events atoms) := by
    rw [List.map_map]
    rfl
  rw [hshape,points42,rankClaimsCheck_sound 25 low events atoms claims42 check42]
  all_goals decide +kernel

private def indices43 : List (Fin 256) := [224, 225, 226, 227, 228, 229, 230, 231]
private def claims43 : List (Vector Bit 12 × RankClaim) := [
  (#v[0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0], .impossible 6), (#v[0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0], .impossible 2),
  (#v[0, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0], .impossible 6), (#v[0, 1, 1, 0, 1, 0, 0, 0, 0, 1, 1, 0], .impossible 2),
  (#v[0, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0], .impossible 6), (#v[0, 1, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0], .impossible 2),
  (#v[0, 1, 1, 0, 1, 0, 0, 0, 1, 1, 0, 0], .impossible 6), (#v[0, 1, 1, 0, 1, 0, 0, 0, 1, 1, 1, 0], .impossible 2)
]
private theorem points43 : indices43.map sample = claims43.map Prod.fst := by decide +kernel
private theorem check43 : rankClaimsCheck 25 low events atoms claims43 = true := by decide +kernel
private theorem subtotal43 : (indices43.map score).sum = 0 := by
  have hshape (xs : List (Fin 256)) : xs.map score = (xs.map sample).map (sliceRank 25 low events atoms) := by
    rw [List.map_map]
    rfl
  rw [hshape,points43,rankClaimsCheck_sound 25 low events atoms claims43 check43]
  all_goals decide +kernel

private def indices44 : List (Fin 256) := [232, 233]
private def claims44 : List (Vector Bit 12 × RankClaim) := [
  (#v[0, 1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0], .impossible 2), (#v[0, 1, 1, 0, 1, 0, 1, 0, 0, 0, 1, 0], .impossible 18)
]
private theorem points44 : indices44.map sample = claims44.map Prod.fst := by decide +kernel
private theorem check44 : rankClaimsCheck 25 low events atoms claims44 = true := by decide +kernel
private theorem subtotal44 : (indices44.map score).sum = 0 := by
  have hshape (xs : List (Fin 256)) : xs.map score = (xs.map sample).map (sliceRank 25 low events atoms) := by
    rw [List.map_map]
    rfl
  rw [hshape,points44,rankClaimsCheck_sound 25 low events atoms claims44 check44]
  all_goals decide +kernel

private def indices45 : List (Fin 256) := [234, 235]
private def claims45 : List (Vector Bit 12 × RankClaim) := [
  (#v[0, 1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 0], .impossible 2), (#v[0, 1, 1, 0, 1, 0, 1, 0, 0, 1, 1, 0], .evaluate 2097144)
]
private theorem points45 : indices45.map sample = claims45.map Prod.fst := by decide +kernel
private theorem check45 : rankClaimsCheck 25 low events atoms claims45 = true := by decide +kernel
private theorem subtotal45 : (indices45.map score).sum = 2097144 := by
  have hshape (xs : List (Fin 256)) : xs.map score = (xs.map sample).map (sliceRank 25 low events atoms) := by
    rw [List.map_map]
    rfl
  rw [hshape,points45,rankClaimsCheck_sound 25 low events atoms claims45 check45]
  all_goals decide +kernel

private def indices46 : List (Fin 256) := [236, 237]
private def claims46 : List (Vector Bit 12 × RankClaim) := [
  (#v[0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0], .impossible 2), (#v[0, 1, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0], .evaluate 2097144)
]
private theorem points46 : indices46.map sample = claims46.map Prod.fst := by decide +kernel
private theorem check46 : rankClaimsCheck 25 low events atoms claims46 = true := by decide +kernel
private theorem subtotal46 : (indices46.map score).sum = 2097144 := by
  have hshape (xs : List (Fin 256)) : xs.map score = (xs.map sample).map (sliceRank 25 low events atoms) := by
    rw [List.map_map]
    rfl
  rw [hshape,points46,rankClaimsCheck_sound 25 low events atoms claims46 check46]
  all_goals decide +kernel

private def indices47 : List (Fin 256) := [238, 239]
private def claims47 : List (Vector Bit 12 × RankClaim) := [
  (#v[0, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0], .impossible 2), (#v[0, 1, 1, 0, 1, 0, 1, 0, 1, 1, 1, 0], .impossible 18)
]
private theorem points47 : indices47.map sample = claims47.map Prod.fst := by decide +kernel
private theorem check47 : rankClaimsCheck 25 low events atoms claims47 = true := by decide +kernel
private theorem subtotal47 : (indices47.map score).sum = 0 := by
  have hshape (xs : List (Fin 256)) : xs.map score = (xs.map sample).map (sliceRank 25 low events atoms) := by
    rw [List.map_map]
    rfl
  rw [hshape,points47,rankClaimsCheck_sound 25 low events atoms claims47 check47]
  all_goals decide +kernel

private def indices48 : List (Fin 256) := [240, 241, 242, 243, 244, 245, 246, 247]
private def claims48 : List (Vector Bit 12 × RankClaim) := [
  (#v[0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0], .impossible 6), (#v[0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 1, 0], .impossible 2),
  (#v[0, 1, 1, 0, 1, 1, 0, 0, 0, 1, 0, 0], .impossible 6), (#v[0, 1, 1, 0, 1, 1, 0, 0, 0, 1, 1, 0], .impossible 2),
  (#v[0, 1, 1, 0, 1, 1, 0, 0, 1, 0, 0, 0], .impossible 6), (#v[0, 1, 1, 0, 1, 1, 0, 0, 1, 0, 1, 0], .impossible 2),
  (#v[0, 1, 1, 0, 1, 1, 0, 0, 1, 1, 0, 0], .impossible 6), (#v[0, 1, 1, 0, 1, 1, 0, 0, 1, 1, 1, 0], .impossible 2)
]
private theorem points48 : indices48.map sample = claims48.map Prod.fst := by decide +kernel
private theorem check48 : rankClaimsCheck 25 low events atoms claims48 = true := by decide +kernel
private theorem subtotal48 : (indices48.map score).sum = 0 := by
  have hshape (xs : List (Fin 256)) : xs.map score = (xs.map sample).map (sliceRank 25 low events atoms) := by
    rw [List.map_map]
    rfl
  rw [hshape,points48,rankClaimsCheck_sound 25 low events atoms claims48 check48]
  all_goals decide +kernel

private def indices49 : List (Fin 256) := [248, 249, 250, 251, 252, 253, 254, 255]
private def claims49 : List (Vector Bit 12 × RankClaim) := [
  (#v[0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0], .impossible 2), (#v[0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 1, 0], .impossible 12),
  (#v[0, 1, 1, 0, 1, 1, 1, 0, 0, 1, 0, 0], .impossible 2), (#v[0, 1, 1, 0, 1, 1, 1, 0, 0, 1, 1, 0], .impossible 12),
  (#v[0, 1, 1, 0, 1, 1, 1, 0, 1, 0, 0, 0], .impossible 2), (#v[0, 1, 1, 0, 1, 1, 1, 0, 1, 0, 1, 0], .impossible 12),
  (#v[0, 1, 1, 0, 1, 1, 1, 0, 1, 1, 0, 0], .impossible 2), (#v[0, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0], .impossible 12)
]
private theorem points49 : indices49.map sample = claims49.map Prod.fst := by decide +kernel
private theorem check49 : rankClaimsCheck 25 low events atoms claims49 = true := by decide +kernel
private theorem subtotal49 : (indices49.map score).sum = 0 := by
  have hshape (xs : List (Fin 256)) : xs.map score = (xs.map sample).map (sliceRank 25 low events atoms) := by
    rw [List.map_map]
    rfl
  rw [hshape,points49,rankClaimsCheck_sound 25 low events atoms claims49 check49]
  all_goals decide +kernel

private def blocks : List (List (Fin 256)) := [indices0, indices1, indices2, indices3, indices4, indices5, indices6, indices7, indices8, indices9, indices10, indices11, indices12, indices13, indices14, indices15, indices16, indices17, indices18, indices19, indices20, indices21, indices22, indices23, indices24, indices25, indices26, indices27, indices28, indices29, indices30, indices31, indices32, indices33, indices34, indices35, indices36, indices37, indices38, indices39, indices40, indices41, indices42, indices43, indices44, indices45, indices46, indices47, indices48, indices49]
private theorem allIndices : List.finRange 256 = blocks.flatten := by decide +kernel
private theorem ranks : SumCertificate score blocks 83885760 :=
  .cons subtotal0 ( .cons subtotal1 ( .cons subtotal2 ( .cons subtotal3 (
  .cons subtotal4 ( .cons subtotal5 ( .cons subtotal6 ( .cons subtotal7 (
  .cons subtotal8 ( .cons subtotal9 ( .cons subtotal10 ( .cons subtotal11 (
  .cons subtotal12 ( .cons subtotal13 ( .cons subtotal14 ( .cons subtotal15 (
  .cons subtotal16 ( .cons subtotal17 ( .cons subtotal18 ( .cons subtotal19 (
  .cons subtotal20 ( .cons subtotal21 ( .cons subtotal22 ( .cons subtotal23 (
  .cons subtotal24 ( .cons subtotal25 ( .cons subtotal26 ( .cons subtotal27 (
  .cons subtotal28 ( .cons subtotal29 ( .cons subtotal30 ( .cons subtotal31 (
  .cons subtotal32 ( .cons subtotal33 ( .cons subtotal34 ( .cons subtotal35 (
  .cons subtotal36 ( .cons subtotal37 ( .cons subtotal38 ( .cons subtotal39 (
  .cons subtotal40 ( .cons subtotal41 ( .cons subtotal42 ( .cons subtotal43 (
  .cons subtotal44 ( .cons subtotal45 ( .cons subtotal46 ( .cons subtotal47 (
  .cons subtotal48 ( .cons subtotal49 (
  .nil))))))))))))))))))))))))))))))))))))))))))))))))))

attribute [local irreducible] upperMass sliceRank prepareCycles cycleWords Tower.lowerRows pruneEvents centerEvents in
theorem mass : upperMass l p lower = 6338228822624754714900021903360 := by
  have hr : ((((List.finRange 256).map sample).map (sliceRank 25 low events atoms)).sum) = 83885760 := by
    rw [List.map_map]
    have h : (List.finRange 256).map (sliceRank 25 low events atoms ∘ sample) =
        (List.finRange 256).map score := rfl
    rw [h,allIndices,ranks.sound]
  exact upperMass_of_tables_check l p lower split cycleData chart_valid (N := 256) rfl
    sample low events atoms (fun _ => rfl) low_eq events_eq atoms_eq hr
    (show 2 ^ 3 * (2 ^ 73 * 83885760) = 6338228822624754714900021903360 by decide +kernel)

end NilpotentLoops.RoundFive.SliceC6A
