module

public import NilpotentLoops.TowerRankClaims
public import NilpotentLoops.SumCertificates
public import NilpotentLoops.CycSixCenter
public import NilpotentLoops.SixLowerReduction

/-! Certified upper contribution of one lower relabeling. -/

@[expose] public section

namespace NilpotentLoops.RoundFive.SliceC6B

open Tower FixedSystem Loop

set_option maxRecDepth 40000
set_option maxHeartbeats 1200000

def l : PointLabels (cyc 6).one 5 := baseLabels 0
def p : PointLabels ((cyc 6).one, (0 : Bit)) 11 := productLabels 0
def lower := sixRelabel cycSixInversion l 0

private def chart : List (List (Fin 11 × Fin 11)) := [
  [(6, 6)], [(6, 5)], [(6, 4), (6, 8)],
  [(6, 3), (6, 7)], [(6, 2), (6, 10)], [(6, 1), (6, 9)],
  [(6, 0)], [(5, 6)], [(5, 5)],
  [(5, 4), (5, 8)], [(5, 3), (5, 7)], [(5, 2), (5, 10)],
  [(5, 1), (5, 9)], [(5, 0)], [(4, 10), (8, 2)],
  [(4, 9), (8, 1)], [(4, 8), (8, 4)], [(4, 7), (8, 3)],
  [(4, 6), (8, 6)], [(4, 5), (8, 5)], [(4, 4), (8, 8)],
  [(4, 3), (8, 7)], [(4, 2), (8, 10)], [(4, 1), (8, 9)],
  [(4, 0), (8, 0)], [(3, 10), (7, 2)], [(3, 9), (7, 1)],
  [(3, 8), (7, 4)], [(3, 7), (7, 3)], [(3, 6), (7, 6)],
  [(3, 5), (7, 5)], [(3, 4), (7, 8)], [(3, 3), (7, 7)],
  [(3, 2), (7, 10)], [(3, 1), (7, 9)], [(3, 0), (7, 0)],
  [(2, 10), (10, 2)], [(2, 9), (10, 1)], [(2, 8), (10, 4)],
  [(2, 7), (10, 3)], [(2, 6), (10, 6)], [(2, 5), (10, 5)],
  [(2, 4), (10, 8)], [(2, 3), (10, 7)], [(2, 2), (10, 10)],
  [(2, 1), (10, 9)], [(2, 0), (10, 0)], [(1, 10), (9, 2)],
  [(1, 9), (9, 1)], [(1, 8), (9, 4)], [(1, 7), (9, 3)],
  [(1, 6), (9, 6)], [(1, 5), (9, 5)], [(1, 4), (9, 8)],
  [(1, 3), (9, 7)], [(1, 2), (9, 10)], [(1, 1), (9, 9)],
  [(1, 0), (9, 0)], [(0, 6)], [(0, 5)],
  [(0, 4), (0, 8)], [(0, 3), (0, 7)], [(0, 2), (0, 10)],
  [(0, 1), (0, 9)], [(0, 0)]
]

private def blockCode : Vector (Fin 65) 121 := #v[64, 63, 62, 61, 60, 59, 58, 61, 60, 63, 62, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 24, 23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 10, 9, 12, 11, 6, 5, 4, 3, 2, 1, 0, 3, 2, 5, 4, 35, 26, 25, 28, 27, 30, 29, 32, 31, 34, 33, 24, 15, 14, 17, 16, 19, 18, 21, 20, 23, 22, 57, 48, 47, 50, 49, 52, 51, 54, 53, 56, 55, 46, 37, 36, 39, 38, 41, 40, 43, 42, 45, 44]
private def offsetCode : Vector Nat 121 := #v[0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
private def seedCode : Vector (Fin 11 × Fin 11) 65 := #v[(6, 6), (6, 5), (6, 4), (6, 3), (6, 2), (6, 1), (6, 0), (5, 6), (5, 5), (5, 4), (5, 3), (5, 2), (5, 1), (5, 0), (4, 10), (4, 9), (4, 8), (4, 7), (4, 6), (4, 5), (4, 4), (4, 3), (4, 2), (4, 1), (4, 0), (3, 10), (3, 9), (3, 8), (3, 7), (3, 6), (3, 5), (3, 4), (3, 3), (3, 2), (3, 1), (3, 0), (2, 10), (2, 9), (2, 8), (2, 7), (2, 6), (2, 5), (2, 4), (2, 3), (2, 2), (2, 1), (2, 0), (1, 10), (1, 9), (1, 8), (1, 7), (1, 6), (1, 5), (1, 4), (1, 3), (1, 2), (1, 1), (1, 0), (0, 6), (0, 5), (0, 4), (0, 3), (0, 2), (0, 1), (0, 0)]
private def periodCode : Vector Nat 65 := #v[1, 1, 2, 2, 2, 2, 1, 1, 1, 2, 2, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 2, 2, 2, 2, 1]
private def cycleData : CycleData (Fin 11 × Fin 11) 65 :=
  ⟨fun xy => blockCode[finProdFinEquiv xy], fun i => seedCode[i],
    fun i => periodCode[i], fun xy => offsetCode[finProdFinEquiv xy]⟩
private def perm : Fin 11 → Fin 11 := ![0, 9, 10, 7, 8, 5, 6, 3, 4, 1, 2]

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

private def repr : BitVecOf 7 →+ BitVecOf 11 := binaryMatrix ![unitVector 0, unitVector 1, unitVector 2, unitVector 3, unitVector 4, unitVector 5, unitVector 6]
private def conj : BitVecOf 4 →+ BitVecOf 11 := binaryMatrix ![unitVector 7, unitVector 8, unitVector 9, unitVector 10]
private def backward : BitVecOf 11 →+ (BitVecOf 7 × BitVecOf 4) :=
  (binaryMatrix ![![1, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0], ![0, 1, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0]]).prod (binaryMatrix ![![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]])

private theorem repr_check : ∀ i : Fin 7, backward (repr (unitVector i)) = (unitVector i,0) :=
  by decide +kernel
private def rawDifference (w : BitVecOf 11) : BitVecOf 11 := fun j => w j + w (perm j)
private theorem raw_check : ∀ i : Fin 4, backward (rawDifference (conj (unitVector i))) = (0,unitVector i) :=
  by decide +kernel
private theorem conj_check : ∀ i : Fin 4, backward (upperDifference p lower (conj (unitVector i))) = (0,unitVector i) := by
  intro i
  have he (w : BitVecOf 11) : upperDifference p lower w = rawDifference w := by
    funext j
    change w j + w (upperMod p lower j) = w j + w (perm j)
    rw [perm_eq]
  rw [he]
  exact raw_check i

private noncomputable def split : ShiftSplit lower :=
  splitFromLeftInverse p lower repr conj backward rfl repr_check conj_check

private def sample (i : Fin 128) : Vector Bit 12 :=
  tableOfShift p ((upperVec p).symm (repr ((digits 2 7).symm i)))

private def low : List (Form 25) := [
  (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0),
  (0, 0), (16777217, 0), (8388610, 0), (4194308, 0), (2097160, 0), (1048592, 0),
  (0, 0), (524320, 0), (262208, 0), (131200, 0), (65792, 0), (33280, 0),
  (0, 0), (17408, 0), (10240, 0), (0, 0), (10240, 0), (17408, 0),
  (0, 0), (33280, 0), (65792, 0), (131200, 0), (262208, 0), (524320, 0),
  (0, 0), (1048592, 0), (2097160, 0), (4194308, 0), (8388610, 0), (16777217, 0)
]
def events : List (List (Form 25)) := [[(0, 0), (1028, 0), (2176, 0), (139264, 0), (4210688, 0), (35841, 0), (33804, 0), (141, 0), (70658, 0), (67604, 0), (4242, 0), (140292, 0), (135172, 0), (279560, 0), (270341, 0), (4325385, 0), (525328, 0), (540678, 0), (4194322, 0), (1054752, 0), (1049984, 0), (4388, 0), (2107456, 0), (2099840, 0), (131776, 0), (4212864, 0), (4198528, 0), (8390912, 0), (8396960, 0), (131360, 0), (16780800, 0), (16793792, 0), (4194884, 0), (13312, 0), (22528, 0), (57345, 0), (394241, 0), (4489220, 0), (73730, 0), (657410, 0), (589952, 0), (272392, 0), (172040, 0), (426112, 0), (536592, 0), (213008, 0), (4788224, 0), (1064992, 0), (12583968, 0), (9437188, 0), (2114624, 0), (20973632, 0), (18874500, 0), (8409344, 0), (5251328, 0), (9572352, 0), (16802304, 0), (6308352, 0), (23199744, 0)]]
private def atoms : List (List (ShiftAtom 11)) := [
  [⟨7, 7, 0, 1, 4096⟩], [⟨7, 6, 1, 0, 4096⟩],
  [⟨7, 5, 10, 11, 2048⟩, ⟨7, 9, 2, 3, 8192⟩], [⟨7, 4, 11, 10, 2048⟩, ⟨7, 8, 3, 2, 8192⟩],
  [⟨7, 3, 8, 9, 1024⟩, ⟨7, 11, 4, 5, 16384⟩], [⟨7, 2, 9, 8, 1024⟩, ⟨7, 10, 5, 4, 16384⟩],
  [⟨7, 1, 6, 7, 0⟩], [⟨6, 7, 1, 0, 4096⟩],
  [⟨6, 6, 0, 1, 4096⟩], [⟨6, 5, 11, 10, 2048⟩, ⟨6, 9, 3, 2, 8192⟩],
  [⟨6, 4, 10, 11, 2048⟩, ⟨6, 8, 2, 3, 8192⟩], [⟨6, 3, 9, 8, 1024⟩, ⟨6, 11, 5, 4, 16384⟩],
  [⟨6, 2, 8, 9, 1024⟩, ⟨6, 10, 4, 5, 16384⟩], [⟨6, 1, 7, 6, 0⟩],
  [⟨5, 11, 2, 3, 512⟩, ⟨9, 3, 10, 11, 32768⟩], [⟨5, 10, 3, 2, 512⟩, ⟨9, 2, 11, 10, 32768⟩],
  [⟨5, 9, 0, 1, 256⟩, ⟨9, 5, 0, 1, 65536⟩], [⟨5, 8, 1, 0, 256⟩, ⟨9, 4, 1, 0, 65536⟩],
  [⟨5, 7, 10, 11, 128⟩, ⟨9, 7, 2, 3, 131072⟩], [⟨5, 6, 11, 10, 128⟩, ⟨9, 6, 3, 2, 131072⟩],
  [⟨5, 5, 8, 9, 64⟩, ⟨9, 9, 4, 5, 262144⟩], [⟨5, 4, 9, 8, 64⟩, ⟨9, 8, 5, 4, 262144⟩],
  [⟨5, 3, 6, 7, 32⟩, ⟨9, 11, 6, 7, 524288⟩], [⟨5, 2, 7, 6, 32⟩, ⟨9, 10, 7, 6, 524288⟩],
  [⟨5, 1, 4, 5, 0⟩, ⟨9, 1, 8, 9, 0⟩], [⟨4, 11, 3, 2, 512⟩, ⟨8, 3, 11, 10, 32768⟩],
  [⟨4, 10, 2, 3, 512⟩, ⟨8, 2, 10, 11, 32768⟩], [⟨4, 9, 1, 0, 256⟩, ⟨8, 5, 1, 0, 65536⟩],
  [⟨4, 8, 0, 1, 256⟩, ⟨8, 4, 0, 1, 65536⟩], [⟨4, 7, 11, 10, 128⟩, ⟨8, 7, 3, 2, 131072⟩],
  [⟨4, 6, 10, 11, 128⟩, ⟨8, 6, 2, 3, 131072⟩], [⟨4, 5, 9, 8, 64⟩, ⟨8, 9, 5, 4, 262144⟩],
  [⟨4, 4, 8, 9, 64⟩, ⟨8, 8, 4, 5, 262144⟩], [⟨4, 3, 7, 6, 32⟩, ⟨8, 11, 7, 6, 524288⟩],
  [⟨4, 2, 6, 7, 32⟩, ⟨8, 10, 6, 7, 524288⟩], [⟨4, 1, 5, 4, 0⟩, ⟨8, 1, 9, 8, 0⟩],
  [⟨3, 11, 0, 1, 16⟩, ⟨11, 3, 0, 1, 1048576⟩], [⟨3, 10, 1, 0, 16⟩, ⟨11, 2, 1, 0, 1048576⟩],
  [⟨3, 9, 10, 11, 8⟩, ⟨11, 5, 2, 3, 2097152⟩], [⟨3, 8, 11, 10, 8⟩, ⟨11, 4, 3, 2, 2097152⟩],
  [⟨3, 7, 8, 9, 4⟩, ⟨11, 7, 4, 5, 4194304⟩], [⟨3, 6, 9, 8, 4⟩, ⟨11, 6, 5, 4, 4194304⟩],
  [⟨3, 5, 6, 7, 2⟩, ⟨11, 9, 6, 7, 8388608⟩], [⟨3, 4, 7, 6, 2⟩, ⟨11, 8, 7, 6, 8388608⟩],
  [⟨3, 3, 4, 5, 1⟩, ⟨11, 11, 8, 9, 16777216⟩], [⟨3, 2, 5, 4, 1⟩, ⟨11, 10, 9, 8, 16777216⟩],
  [⟨3, 1, 2, 3, 0⟩, ⟨11, 1, 10, 11, 0⟩], [⟨2, 11, 1, 0, 16⟩, ⟨10, 3, 1, 0, 1048576⟩],
  [⟨2, 10, 0, 1, 16⟩, ⟨10, 2, 0, 1, 1048576⟩], [⟨2, 9, 11, 10, 8⟩, ⟨10, 5, 3, 2, 2097152⟩],
  [⟨2, 8, 10, 11, 8⟩, ⟨10, 4, 2, 3, 2097152⟩], [⟨2, 7, 9, 8, 4⟩, ⟨10, 7, 5, 4, 4194304⟩],
  [⟨2, 6, 8, 9, 4⟩, ⟨10, 6, 4, 5, 4194304⟩], [⟨2, 5, 7, 6, 2⟩, ⟨10, 9, 7, 6, 8388608⟩],
  [⟨2, 4, 6, 7, 2⟩, ⟨10, 8, 6, 7, 8388608⟩], [⟨2, 3, 5, 4, 1⟩, ⟨10, 11, 9, 8, 16777216⟩],
  [⟨2, 2, 4, 5, 1⟩, ⟨10, 10, 8, 9, 16777216⟩], [⟨2, 1, 3, 2, 0⟩, ⟨10, 1, 11, 10, 0⟩],
  [⟨1, 7, 6, 7, 0⟩], [⟨1, 6, 7, 6, 0⟩],
  [⟨1, 5, 4, 5, 0⟩, ⟨1, 9, 8, 9, 0⟩], [⟨1, 4, 5, 4, 0⟩, ⟨1, 8, 9, 8, 0⟩],
  [⟨1, 3, 2, 3, 0⟩, ⟨1, 11, 10, 11, 0⟩], [⟨1, 2, 3, 2, 0⟩, ⟨1, 10, 11, 10, 0⟩],
  [⟨1, 1, 0, 1, 0⟩]
]

private theorem low_eq : Tower.lowerRows l lower = low := by decide +kernel
theorem events_eq : pruneEvents 25 (centerEvents l) = events := CycSixCenter.prune
private theorem chart_walks : ((List.finRange 65).map
    (fun i => rawOrbitWord (fun x : Fin 11 × Fin 11 => (perm x.1,perm x.2)) (cycleData.seed i) (cycleData.period i))) = chart :=
  by decide +kernel
private theorem atoms_materialized : prepareCycles l p (chart.map (List.map (labelledPair p))) = atoms :=
  by decide +kernel
private theorem atoms_eq : prepareCycles l p (cycleWords p lower cycleData) = atoms := by
  rw [cycleWords_raw p lower cycleData _ pair_eq,chart_walks,atoms_materialized]

private def score (i : Fin 128) : Nat := sliceRank 25 low events atoms (sample i)

private def indices0 : List (Fin 128) := [0, 1]
private def claims0 : List (Vector Bit 12 × RankClaim) := [
  (#v[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], .evaluate 8176), (#v[0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], .impossible 1)
]
private theorem points0 : indices0.map sample = claims0.map Prod.fst := by decide +kernel
private theorem check0 : rankClaimsCheck 25 low events atoms claims0 = true := by decide +kernel
private theorem subtotal0 : (indices0.map score).sum = 8176 := by
  have hshape (xs : List (Fin 128)) : xs.map score = (xs.map sample).map (sliceRank 25 low events atoms) := by
    rw [List.map_map]
    rfl
  rw [hshape,points0,rankClaimsCheck_sound 25 low events atoms claims0 check0]
  all_goals decide +kernel

private def indices1 : List (Fin 128) := [2, 3]
private def claims1 : List (Vector Bit 12 × RankClaim) := [
  (#v[0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], .impossible 1), (#v[0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0], .evaluate 8176)
]
private theorem points1 : indices1.map sample = claims1.map Prod.fst := by decide +kernel
private theorem check1 : rankClaimsCheck 25 low events atoms claims1 = true := by decide +kernel
private theorem subtotal1 : (indices1.map score).sum = 8176 := by
  have hshape (xs : List (Fin 128)) : xs.map score = (xs.map sample).map (sliceRank 25 low events atoms) := by
    rw [List.map_map]
    rfl
  rw [hshape,points1,rankClaimsCheck_sound 25 low events atoms claims1 check1]
  all_goals decide +kernel

private def indices2 : List (Fin 128) := [4, 5]
private def claims2 : List (Vector Bit 12 × RankClaim) := [
  (#v[0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], .impossible 2), (#v[0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0], .impossible 1)
]
private theorem points2 : indices2.map sample = claims2.map Prod.fst := by decide +kernel
private theorem check2 : rankClaimsCheck 25 low events atoms claims2 = true := by decide +kernel
private theorem subtotal2 : (indices2.map score).sum = 0 := by
  have hshape (xs : List (Fin 128)) : xs.map score = (xs.map sample).map (sliceRank 25 low events atoms) := by
    rw [List.map_map]
    rfl
  rw [hshape,points2,rankClaimsCheck_sound 25 low events atoms claims2 check2]
  all_goals decide +kernel

private def indices3 : List (Fin 128) := [6, 7]
private def claims3 : List (Vector Bit 12 × RankClaim) := [
  (#v[0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0], .impossible 1), (#v[0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0], .impossible 2)
]
private theorem points3 : indices3.map sample = claims3.map Prod.fst := by decide +kernel
private theorem check3 : rankClaimsCheck 25 low events atoms claims3 = true := by decide +kernel
private theorem subtotal3 : (indices3.map score).sum = 0 := by
  have hshape (xs : List (Fin 128)) : xs.map score = (xs.map sample).map (sliceRank 25 low events atoms) := by
    rw [List.map_map]
    rfl
  rw [hshape,points3,rankClaimsCheck_sound 25 low events atoms claims3 check3]
  all_goals decide +kernel

private def indices4 : List (Fin 128) := [8, 9, 10, 11, 12, 13, 14, 15]
private def claims4 : List (Vector Bit 12 × RankClaim) := [
  (#v[0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], .impossible 3), (#v[0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0], .impossible 1),
  (#v[0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0], .impossible 1), (#v[0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0], .impossible 3),
  (#v[0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0], .impossible 2), (#v[0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0], .impossible 1),
  (#v[0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0], .impossible 1), (#v[0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0], .impossible 2)
]
private theorem points4 : indices4.map sample = claims4.map Prod.fst := by decide +kernel
private theorem check4 : rankClaimsCheck 25 low events atoms claims4 = true := by decide +kernel
private theorem subtotal4 : (indices4.map score).sum = 0 := by
  have hshape (xs : List (Fin 128)) : xs.map score = (xs.map sample).map (sliceRank 25 low events atoms) := by
    rw [List.map_map]
    rfl
  rw [hshape,points4,rankClaimsCheck_sound 25 low events atoms claims4 check4]
  all_goals decide +kernel

private def indices5 : List (Fin 128) := [16, 17, 18, 19, 20, 21, 22, 23]
private def claims5 : List (Vector Bit 12 × RankClaim) := [
  (#v[0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], .impossible 4), (#v[0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0], .impossible 1),
  (#v[0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0], .impossible 1), (#v[0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0], .impossible 4),
  (#v[0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0], .impossible 17), (#v[0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0], .impossible 1),
  (#v[0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0], .impossible 1), (#v[0, 0, 0, 1, 0, 1, 1, 1, 0, 0, 0, 0], .impossible 17)
]
private theorem points5 : indices5.map sample = claims5.map Prod.fst := by decide +kernel
private theorem check5 : rankClaimsCheck 25 low events atoms claims5 = true := by decide +kernel
private theorem subtotal5 : (indices5.map score).sum = 0 := by
  have hshape (xs : List (Fin 128)) : xs.map score = (xs.map sample).map (sliceRank 25 low events atoms) := by
    rw [List.map_map]
    rfl
  rw [hshape,points5,rankClaimsCheck_sound 25 low events atoms claims5 check5]
  all_goals decide +kernel

private def indices6 : List (Fin 128) := [24, 25, 26, 27, 28, 29, 30, 31]
private def claims6 : List (Vector Bit 12 × RankClaim) := [
  (#v[0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0], .impossible 17), (#v[0, 0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0], .impossible 1),
  (#v[0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0], .impossible 1), (#v[0, 0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0], .impossible 17),
  (#v[0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0], .impossible 5), (#v[0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0], .impossible 1),
  (#v[0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0], .impossible 1), (#v[0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0], .impossible 5)
]
private theorem points6 : indices6.map sample = claims6.map Prod.fst := by decide +kernel
private theorem check6 : rankClaimsCheck 25 low events atoms claims6 = true := by decide +kernel
private theorem subtotal6 : (indices6.map score).sum = 0 := by
  have hshape (xs : List (Fin 128)) : xs.map score = (xs.map sample).map (sliceRank 25 low events atoms) := by
    rw [List.map_map]
    rfl
  rw [hshape,points6,rankClaimsCheck_sound 25 low events atoms claims6 check6]
  all_goals decide +kernel

private def indices7 : List (Fin 128) := [32, 33, 34, 35, 36, 37, 38, 39]
private def claims7 : List (Vector Bit 12 × RankClaim) := [
  (#v[0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], .impossible 5), (#v[0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0], .impossible 1),
  (#v[0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0], .impossible 1), (#v[0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0], .impossible 5),
  (#v[0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0], .impossible 17), (#v[0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0], .impossible 1),
  (#v[0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0], .impossible 1), (#v[0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0], .impossible 17)
]
private theorem points7 : indices7.map sample = claims7.map Prod.fst := by decide +kernel
private theorem check7 : rankClaimsCheck 25 low events atoms claims7 = true := by decide +kernel
private theorem subtotal7 : (indices7.map score).sum = 0 := by
  have hshape (xs : List (Fin 128)) : xs.map score = (xs.map sample).map (sliceRank 25 low events atoms) := by
    rw [List.map_map]
    rfl
  rw [hshape,points7,rankClaimsCheck_sound 25 low events atoms claims7 check7]
  all_goals decide +kernel

private def indices8 : List (Fin 128) := [40, 41, 42, 43, 44, 45, 46, 47]
private def claims8 : List (Vector Bit 12 × RankClaim) := [
  (#v[0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0], .impossible 17), (#v[0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0], .impossible 1),
  (#v[0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0], .impossible 1), (#v[0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0], .impossible 17),
  (#v[0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0], .impossible 4), (#v[0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0], .impossible 1),
  (#v[0, 0, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0], .impossible 1), (#v[0, 0, 1, 0, 1, 1, 1, 1, 0, 0, 0, 0], .impossible 4)
]
private theorem points8 : indices8.map sample = claims8.map Prod.fst := by decide +kernel
private theorem check8 : rankClaimsCheck 25 low events atoms claims8 = true := by decide +kernel
private theorem subtotal8 : (indices8.map score).sum = 0 := by
  have hshape (xs : List (Fin 128)) : xs.map score = (xs.map sample).map (sliceRank 25 low events atoms) := by
    rw [List.map_map]
    rfl
  rw [hshape,points8,rankClaimsCheck_sound 25 low events atoms claims8 check8]
  all_goals decide +kernel

private def indices9 : List (Fin 128) := [48, 49, 50, 51, 52, 53, 54, 55]
private def claims9 : List (Vector Bit 12 × RankClaim) := [
  (#v[0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0], .impossible 2), (#v[0, 0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0], .impossible 1),
  (#v[0, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0], .impossible 1), (#v[0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0], .impossible 2),
  (#v[0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0], .impossible 3), (#v[0, 0, 1, 1, 0, 1, 0, 1, 0, 0, 0, 0], .impossible 1),
  (#v[0, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0], .impossible 1), (#v[0, 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0], .impossible 3)
]
private theorem points9 : indices9.map sample = claims9.map Prod.fst := by decide +kernel
private theorem check9 : rankClaimsCheck 25 low events atoms claims9 = true := by decide +kernel
private theorem subtotal9 : (indices9.map score).sum = 0 := by
  have hshape (xs : List (Fin 128)) : xs.map score = (xs.map sample).map (sliceRank 25 low events atoms) := by
    rw [List.map_map]
    rfl
  rw [hshape,points9,rankClaimsCheck_sound 25 low events atoms claims9 check9]
  all_goals decide +kernel

private def indices10 : List (Fin 128) := [56, 57, 58, 59, 60, 61, 62, 63]
private def claims10 : List (Vector Bit 12 × RankClaim) := [
  (#v[0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0], .impossible 2), (#v[0, 0, 1, 1, 1, 0, 0, 1, 0, 0, 0, 0], .impossible 1),
  (#v[0, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0], .impossible 1), (#v[0, 0, 1, 1, 1, 0, 1, 1, 0, 0, 0, 0], .impossible 2),
  (#v[0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0], .impossible 14), (#v[0, 0, 1, 1, 1, 1, 0, 1, 0, 0, 0, 0], .impossible 1),
  (#v[0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0], .impossible 1), (#v[0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0], .impossible 14)
]
private theorem points10 : indices10.map sample = claims10.map Prod.fst := by decide +kernel
private theorem check10 : rankClaimsCheck 25 low events atoms claims10 = true := by decide +kernel
private theorem subtotal10 : (indices10.map score).sum = 0 := by
  have hshape (xs : List (Fin 128)) : xs.map score = (xs.map sample).map (sliceRank 25 low events atoms) := by
    rw [List.map_map]
    rfl
  rw [hshape,points10,rankClaimsCheck_sound 25 low events atoms claims10 check10]
  all_goals decide +kernel

private def indices11 : List (Fin 128) := [64, 65]
private def claims11 : List (Vector Bit 12 × RankClaim) := [
  (#v[0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], .impossible 6), (#v[0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], .evaluate 4088)
]
private theorem points11 : indices11.map sample = claims11.map Prod.fst := by decide +kernel
private theorem check11 : rankClaimsCheck 25 low events atoms claims11 = true := by decide +kernel
private theorem subtotal11 : (indices11.map score).sum = 4088 := by
  have hshape (xs : List (Fin 128)) : xs.map score = (xs.map sample).map (sliceRank 25 low events atoms) := by
    rw [List.map_map]
    rfl
  rw [hshape,points11,rankClaimsCheck_sound 25 low events atoms claims11 check11]
  all_goals decide +kernel

private def indices12 : List (Fin 128) := [66, 67]
private def claims12 : List (Vector Bit 12 × RankClaim) := [
  (#v[0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], .evaluate 4088), (#v[0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0], .impossible 6)
]
private theorem points12 : indices12.map sample = claims12.map Prod.fst := by decide +kernel
private theorem check12 : rankClaimsCheck 25 low events atoms claims12 = true := by decide +kernel
private theorem subtotal12 : (indices12.map score).sum = 4088 := by
  have hshape (xs : List (Fin 128)) : xs.map score = (xs.map sample).map (sliceRank 25 low events atoms) := by
    rw [List.map_map]
    rfl
  rw [hshape,points12,rankClaimsCheck_sound 25 low events atoms claims12 check12]
  all_goals decide +kernel

private def indices13 : List (Fin 128) := [68, 69]
private def claims13 : List (Vector Bit 12 × RankClaim) := [
  (#v[0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], .impossible 2), (#v[0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0], .impossible 2)
]
private theorem points13 : indices13.map sample = claims13.map Prod.fst := by decide +kernel
private theorem check13 : rankClaimsCheck 25 low events atoms claims13 = true := by decide +kernel
private theorem subtotal13 : (indices13.map score).sum = 0 := by
  have hshape (xs : List (Fin 128)) : xs.map score = (xs.map sample).map (sliceRank 25 low events atoms) := by
    rw [List.map_map]
    rfl
  rw [hshape,points13,rankClaimsCheck_sound 25 low events atoms claims13 check13]
  all_goals decide +kernel

private def indices14 : List (Fin 128) := [70, 71]
private def claims14 : List (Vector Bit 12 × RankClaim) := [
  (#v[0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0], .impossible 2), (#v[0, 1, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0], .impossible 2)
]
private theorem points14 : indices14.map sample = claims14.map Prod.fst := by decide +kernel
private theorem check14 : rankClaimsCheck 25 low events atoms claims14 = true := by decide +kernel
private theorem subtotal14 : (indices14.map score).sum = 0 := by
  have hshape (xs : List (Fin 128)) : xs.map score = (xs.map sample).map (sliceRank 25 low events atoms) := by
    rw [List.map_map]
    rfl
  rw [hshape,points14,rankClaimsCheck_sound 25 low events atoms claims14 check14]
  all_goals decide +kernel

private def indices15 : List (Fin 128) := [72, 73, 74, 75, 76, 77, 78, 79]
private def claims15 : List (Vector Bit 12 × RankClaim) := [
  (#v[0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], .impossible 3), (#v[0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0], .impossible 3),
  (#v[0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0], .impossible 3), (#v[0, 1, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0], .impossible 3),
  (#v[0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0], .impossible 2), (#v[0, 1, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0], .impossible 2),
  (#v[0, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0], .impossible 2), (#v[0, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0], .impossible 2)
]
private theorem points15 : indices15.map sample = claims15.map Prod.fst := by decide +kernel
private theorem check15 : rankClaimsCheck 25 low events atoms claims15 = true := by decide +kernel
private theorem subtotal15 : (indices15.map score).sum = 0 := by
  have hshape (xs : List (Fin 128)) : xs.map score = (xs.map sample).map (sliceRank 25 low events atoms) := by
    rw [List.map_map]
    rfl
  rw [hshape,points15,rankClaimsCheck_sound 25 low events atoms claims15 check15]
  all_goals decide +kernel

private def indices16 : List (Fin 128) := [80, 81, 82, 83, 84, 85, 86, 87]
private def claims16 : List (Vector Bit 12 × RankClaim) := [
  (#v[0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], .impossible 4), (#v[0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0], .impossible 4),
  (#v[0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0], .impossible 4), (#v[0, 1, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0], .impossible 4),
  (#v[0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0], .impossible 6), (#v[0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0], .impossible 24),
  (#v[0, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0], .impossible 24), (#v[0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 0], .impossible 6)
]
private theorem points16 : indices16.map sample = claims16.map Prod.fst := by decide +kernel
private theorem check16 : rankClaimsCheck 25 low events atoms claims16 = true := by decide +kernel
private theorem subtotal16 : (indices16.map score).sum = 0 := by
  have hshape (xs : List (Fin 128)) : xs.map score = (xs.map sample).map (sliceRank 25 low events atoms) := by
    rw [List.map_map]
    rfl
  rw [hshape,points16,rankClaimsCheck_sound 25 low events atoms claims16 check16]
  all_goals decide +kernel

private def indices17 : List (Fin 128) := [88, 89, 90, 91, 92, 93, 94, 95]
private def claims17 : List (Vector Bit 12 × RankClaim) := [
  (#v[0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0], .impossible 6), (#v[0, 1, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0], .impossible 24),
  (#v[0, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0], .impossible 24), (#v[0, 1, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0], .impossible 6),
  (#v[0, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0], .impossible 5), (#v[0, 1, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0], .impossible 5),
  (#v[0, 1, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0], .impossible 5), (#v[0, 1, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0], .impossible 5)
]
private theorem points17 : indices17.map sample = claims17.map Prod.fst := by decide +kernel
private theorem check17 : rankClaimsCheck 25 low events atoms claims17 = true := by decide +kernel
private theorem subtotal17 : (indices17.map score).sum = 0 := by
  have hshape (xs : List (Fin 128)) : xs.map score = (xs.map sample).map (sliceRank 25 low events atoms) := by
    rw [List.map_map]
    rfl
  rw [hshape,points17,rankClaimsCheck_sound 25 low events atoms claims17 check17]
  all_goals decide +kernel

private def indices18 : List (Fin 128) := [96, 97, 98, 99, 100, 101, 102, 103]
private def claims18 : List (Vector Bit 12 × RankClaim) := [
  (#v[0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], .impossible 5), (#v[0, 1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0], .impossible 5),
  (#v[0, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0], .impossible 5), (#v[0, 1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0], .impossible 5),
  (#v[0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0], .impossible 6), (#v[0, 1, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0], .impossible 24),
  (#v[0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0], .impossible 24), (#v[0, 1, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0], .impossible 6)
]
private theorem points18 : indices18.map sample = claims18.map Prod.fst := by decide +kernel
private theorem check18 : rankClaimsCheck 25 low events atoms claims18 = true := by decide +kernel
private theorem subtotal18 : (indices18.map score).sum = 0 := by
  have hshape (xs : List (Fin 128)) : xs.map score = (xs.map sample).map (sliceRank 25 low events atoms) := by
    rw [List.map_map]
    rfl
  rw [hshape,points18,rankClaimsCheck_sound 25 low events atoms claims18 check18]
  all_goals decide +kernel

private def indices19 : List (Fin 128) := [104, 105, 106, 107, 108, 109, 110, 111]
private def claims19 : List (Vector Bit 12 × RankClaim) := [
  (#v[0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0], .impossible 6), (#v[0, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0], .impossible 24),
  (#v[0, 1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0], .impossible 24), (#v[0, 1, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0], .impossible 6),
  (#v[0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0], .impossible 4), (#v[0, 1, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0], .impossible 4),
  (#v[0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0], .impossible 4), (#v[0, 1, 1, 0, 1, 1, 1, 1, 0, 0, 0, 0], .impossible 4)
]
private theorem points19 : indices19.map sample = claims19.map Prod.fst := by decide +kernel
private theorem check19 : rankClaimsCheck 25 low events atoms claims19 = true := by decide +kernel
private theorem subtotal19 : (indices19.map score).sum = 0 := by
  have hshape (xs : List (Fin 128)) : xs.map score = (xs.map sample).map (sliceRank 25 low events atoms) := by
    rw [List.map_map]
    rfl
  rw [hshape,points19,rankClaimsCheck_sound 25 low events atoms claims19 check19]
  all_goals decide +kernel

private def indices20 : List (Fin 128) := [112, 113, 114, 115, 116, 117, 118, 119]
private def claims20 : List (Vector Bit 12 × RankClaim) := [
  (#v[0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0], .impossible 2), (#v[0, 1, 1, 1, 0, 0, 0, 1, 0, 0, 0, 0], .impossible 2),
  (#v[0, 1, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0], .impossible 2), (#v[0, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0], .impossible 2),
  (#v[0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0], .impossible 3), (#v[0, 1, 1, 1, 0, 1, 0, 1, 0, 0, 0, 0], .impossible 3),
  (#v[0, 1, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0], .impossible 3), (#v[0, 1, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0], .impossible 3)
]
private theorem points20 : indices20.map sample = claims20.map Prod.fst := by decide +kernel
private theorem check20 : rankClaimsCheck 25 low events atoms claims20 = true := by decide +kernel
private theorem subtotal20 : (indices20.map score).sum = 0 := by
  have hshape (xs : List (Fin 128)) : xs.map score = (xs.map sample).map (sliceRank 25 low events atoms) := by
    rw [List.map_map]
    rfl
  rw [hshape,points20,rankClaimsCheck_sound 25 low events atoms claims20 check20]
  all_goals decide +kernel

private def indices21 : List (Fin 128) := [120, 121, 122, 123, 124, 125, 126, 127]
private def claims21 : List (Vector Bit 12 × RankClaim) := [
  (#v[0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0], .impossible 2), (#v[0, 1, 1, 1, 1, 0, 0, 1, 0, 0, 0, 0], .impossible 2),
  (#v[0, 1, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0], .impossible 2), (#v[0, 1, 1, 1, 1, 0, 1, 1, 0, 0, 0, 0], .impossible 2),
  (#v[0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0], .impossible 6), (#v[0, 1, 1, 1, 1, 1, 0, 1, 0, 0, 0, 0], .impossible 14),
  (#v[0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0], .impossible 14), (#v[0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0], .impossible 6)
]
private theorem points21 : indices21.map sample = claims21.map Prod.fst := by decide +kernel
private theorem check21 : rankClaimsCheck 25 low events atoms claims21 = true := by decide +kernel
private theorem subtotal21 : (indices21.map score).sum = 0 := by
  have hshape (xs : List (Fin 128)) : xs.map score = (xs.map sample).map (sliceRank 25 low events atoms) := by
    rw [List.map_map]
    rfl
  rw [hshape,points21,rankClaimsCheck_sound 25 low events atoms claims21 check21]
  all_goals decide +kernel

private def blocks : List (List (Fin 128)) := [indices0, indices1, indices2, indices3, indices4, indices5, indices6, indices7, indices8, indices9, indices10, indices11, indices12, indices13, indices14, indices15, indices16, indices17, indices18, indices19, indices20, indices21]
private theorem allIndices : List.finRange 128 = blocks.flatten := by decide +kernel
private theorem ranks : SumCertificate score blocks 24528 :=
  .cons subtotal0 ( .cons subtotal1 ( .cons subtotal2 ( .cons subtotal3 (
  .cons subtotal4 ( .cons subtotal5 ( .cons subtotal6 ( .cons subtotal7 (
  .cons subtotal8 ( .cons subtotal9 ( .cons subtotal10 ( .cons subtotal11 (
  .cons subtotal12 ( .cons subtotal13 ( .cons subtotal14 ( .cons subtotal15 (
  .cons subtotal16 ( .cons subtotal17 ( .cons subtotal18 ( .cons subtotal19 (
  .cons subtotal20 ( .cons subtotal21 (
  .nil))))))))))))))))))))))

attribute [local irreducible] upperMass sliceRank prepareCycles cycleWords Tower.lowerRows pruneEvents centerEvents in
theorem mass : upperMass l p lower = 14478775636478332225191936 := by
  have hr : ((((List.finRange 128).map sample).map (sliceRank 25 low events atoms)).sum) = 24528 := by
    rw [List.map_map]
    have h : (List.finRange 128).map (sliceRank 25 low events atoms ∘ sample) =
        (List.finRange 128).map score := rfl
    rw [h,allIndices,ranks.sound]
  exact upperMass_of_tables_check l p lower split cycleData chart_valid (N := 128) rfl
    sample low events atoms (fun _ => rfl) low_eq events_eq atoms_eq hr
    (show 2 ^ 4 * (2 ^ 65 * 24528) = 14478775636478332225191936 by decide +kernel)

end NilpotentLoops.RoundFive.SliceC6B
