module

public import NilpotentLoops.SixLowerEnumeration
public import NilpotentLoops.TowerSliceK3A
public import NilpotentLoops.TowerSliceK3B

/-! Assemble the lower relabelings into the certified conjugacy classes. -/

@[expose] public section

namespace NilpotentLoops.RoundFive

open Tower Loop FixedSystem

set_option maxRecDepth 35000
set_option maxHeartbeats 1200000
attribute [local instance] bitHomDecidable
attribute [local irreducible] upperMass

namespace CensusK3

private def l : PointLabels k3.one 5 := baseLabels 2
private def p : PointLabels (k3.one, (0 : Bit)) 11 := productLabels 2
private def triv := Iso.refl k3
private def inv := k3Inversion
private def shift (a : Iso k3 k3) (s : Fin 32) : Relabel.All k3 Bit := sixRelabel a l s

private local instance symDec (r : Relabel.All k3 Bit) : Decidable (LowerSymmetric r) :=
  inferInstanceAs (Decidable (∀ x y, lowerRhs r (r.p x) (r.p y) = lowerRhs r x y))

private def rankTrace : List (List Nat) := [
  [
  68, 2056, 65552, 2097184, 2124, 60, 2162736, 2124, 4244, 4420, 65984, 8484,
  8392, 2099584, 16900, 17488, 67072, 33800, 33376, 2098700, 4264, 10372, 2109504, 8472,
  6408, 79872, 16900, 35344, 114700, 33800, 19488, 2146304, 2162700, 4325392, 4521988, 393280,
  8650780, 8585224, 395276, 17301528, 17891344, 1640448, 34603028, 34144288, 3670080, 4325420, 10616836, 12582988,
  8650784, 6553608, 12584960, 17301540, 36175888, 50397248, 34603048, 19922976, 52430848
],
  [
  2056, 65552, 2097184, 2056, 120, 2162736, 2056, 4304, 4352, 65984, 8544, 8392,
  2099584, 16960, 17488, 67072, 33800, 33376, 2098760, 4264, 10432, 2109504, 8472, 6408,
  79872, 16960, 35344, 114760, 33800, 19488, 2146304, 2162760, 4325392, 4522048, 393280, 8650840,
  8585224, 395336, 17301528, 17891344, 1640448, 34603088, 34144288, 3670080, 4325480, 10616896, 12582920, 8650784,
  6553608, 12584960, 17301600, 36175888, 50397248, 34603048, 19922976, 52430848
],
  [
  65552, 2097184, 2160, 2162736, 4304, 4352, 65984, 8544, 10432, 2099584, 16960, 17488,
  67072, 35840, 33376, 2100800, 6304, 10432, 2109504, 10512, 4352, 79872, 16960, 35344,
  116800, 35840, 19488, 2146304, 2164800, 4325392, 4522048, 393280, 8652880, 8587264, 393280, 17303568,
  17891344, 1640448, 34603088, 34144288, 3670080, 4327520, 10616896, 12584960, 8650784, 6555648, 12584960, 17301600,
  36175888, 50397248, 34605088, 19922976, 52430848
],
  [
  2097184, 67680, 2097184, 69824, 4352, 65984, 8544, 10432, 2099584, 16960, 83008, 67072,
  35840, 33376, 2100800, 6304, 10432, 2109504, 76032, 4352, 79872, 16960, 100864, 116800,
  35840, 19488, 2146304, 2164800, 4390912, 4522048, 393280, 8718400, 8587264, 393280, 17369088, 17825792,
  1640448, 34668608, 34144288, 3670080, 4327520, 10616896, 12584960, 8650784, 6555648, 12584960, 17301600, 36241408,
  50397248, 34605088, 19922976, 52430848
],
  [
  2164800, 69824, 4352, 65984, 2105664, 10432, 2099584, 16960, 83008, 67072, 35840, 2130496,
  2100800, 2103424, 10432, 2109504, 76032, 4352, 79872, 16960, 100864, 116800, 35840, 2116608,
  2146304, 2164800, 4390912, 4522048, 393280, 8718400, 8587264, 393280, 17369088, 17825792, 1640448, 34668608,
  36241408, 3670080, 6424640, 10616896, 12584960, 10747904, 6555648, 12584960, 19398720, 36241408, 50397248, 36702208,
  17825792, 52430848
],
  [
  2103424, 4352, 2099584, 76032, 2171008, 2099584, 2181632, 2116608, 67072, 35840, 100864, 67072,
  2103424, 2171008, 79872, 76032, 4352, 79872, 2181632, 100864, 2146304, 35840, 2116608, 2146304,
  4390912, 6555648, 2557952, 10747904, 8587264, 2557952, 17369088, 17825792, 1640448, 36702208, 36241408, 1640448,
  4390912, 8587264, 12584960, 10747904, 6555648, 12584960, 17369088, 36241408, 52430848, 36702208, 17825792, 52430848
],
  [
  4352, 4352, 76032, 79872, 4352, 2181632, 2116608, 67072, 35840, 100864, 67072, 79872,
  79872, 76032, 4352, 79872, 2181632, 100864, 2146304, 35840, 2116608, 2146304, 4390912, 6555648,
  2557952, 10747904, 8587264, 2557952, 17369088, 17825792, 1640448, 36702208, 36241408, 1640448, 4390912, 8587264,
  12584960, 10747904, 6555648, 12584960, 17369088, 36241408, 52430848, 36702208, 17825792, 52430848
],
  [
  79872, 79872, 2181632, 2116608, 67072, 35840, 100864, 67072, 79872, 79872, 79872, 79872,
  2181632, 100864, 2146304, 35840, 2116608, 2146304, 4390912, 6555648, 2557952, 10747904, 8587264, 2557952,
  17369088, 17825792, 1640448, 36702208, 36241408, 1640448, 4390912, 8587264, 12584960, 10747904, 6555648, 12584960,
  17369088, 36241408, 52430848, 36702208, 17825792, 52430848
],
  [
  79872, 79872, 2116608, 2116608, 35840, 2146304, 2116608, 79872, 79872, 79872, 79872, 2146304,
  2146304, 35840, 2116608, 2146304, 4390912, 6555648, 2557952, 10747904, 8587264, 2557952, 17369088, 17825792,
  1640448, 36702208, 36241408, 1640448, 4390912, 8587264, 12584960, 10747904, 6555648, 12584960, 17369088, 36241408,
  52430848, 36702208, 17825792, 52430848
],
  [
  79872, 79872, 2146304, 2146304, 79872, 79872, 79872, 79872, 2146304, 2146304, 2146304, 2146304,
  4390912, 6555648, 2557952, 10747904, 8587264, 2557952, 17369088, 17825792, 1640448, 36702208, 36241408, 1640448,
  4390912, 8587264, 12584960, 10747904, 6555648, 12584960, 17369088, 36241408, 52430848, 36702208, 17825792, 52430848
],
  [
  2146304, 2146304, 2146304, 2146304, 2146304, 2146304, 4390912, 6631424, 2502656, 10747904, 8531968, 2502656,
  17313792, 17825792, 1585152, 36777984, 36241408, 1585152, 4390912, 8531968, 12660736, 10747904, 6631424, 12660736,
  17313792, 36241408, 52506624, 36777984, 17825792, 52506624
],
  [
  2146304, 2146304, 2146304, 2146304, 2146304, 2146304, 4390912, 4390912, 10747904, 15138816, 4390912, 23920640,
  17825792, 8192000, 39059456, 36241408, 8192000, 4390912, 15138816, 10747904, 10747904, 10747904, 23920640, 36241408,
  54788096, 39059456, 17825792, 54788096
],
  [
  4390912, 4390912, 10747904, 15138816, 4390912, 23920640, 17825792, 8192000, 39059456, 36241408, 8192000, 4390912,
  15138816, 10747904, 10747904, 10747904, 23920640, 36241408, 54788096, 39059456, 17825792, 54788096
],
  [
  10747904, 10747904, 19791872, 17825792, 4063232, 39059456, 40501248, 4063232, 10747904, 10747904, 10747904, 10747904,
  19791872, 40501248, 54788096, 39059456, 17825792, 54788096
],
  [
  10747904, 10747904, 17825792, 17825792, 39059456, 54788096, 17825792, 10747904, 10747904, 10747904, 10747904, 54788096,
  54788096, 39059456, 17825792, 54788096
],
  [
  17825792, 17825792, 49283072, 65011712, 17825792, 65011712, 65011712, 49283072, 17825792, 65011712
],
  [
  65011712, 65011712, 65011712, 65011712, 65011712, 65011712
],
  [
  
]
]
private def centerRows : List (Tower.Form 25) := [(0, 0), (34, 0), (1028, 0), (32776, 0), (1048592, 0), (7, 0), (1062, 0), (25, 0), (1081368, 0), (1057, 0), (2122, 0), (2210, 0), (32992, 0), (4242, 0), (4196, 0), (1049792, 0), (8450, 0), (8744, 0), (33536, 0), (16899, 0), (16688, 0), (1049345, 0), (2132, 0), (5186, 0), (1054752, 0), (4236, 0), (3204, 0), (39936, 0), (8453, 0), (17672, 0), (57345, 0), (16900, 0), (9744, 0), (1073152, 0), (1081345, 0), (2162696, 0), (2260994, 0), (196640, 0), (4325385, 0), (4292612, 0), (197633, 0), (8650764, 0), (8945672, 0), (820224, 0), (17301514, 0), (17072144, 0), (1835040, 0), (2162705, 0), (5308418, 0), (6291489, 0), (4325392, 0), (3276804, 0), (6292480, 0), (8650770, 0), (18087944, 0), (25198624, 0), (17301524, 0), (9961488, 0), (26215424, 0)]

private theorem centerRank : Affine.PackedBinary.count 25 centerRows = 128 :=
  Affine.PackedBinary.validateCount_sound 25 centerRows rankTrace 128 (by decide +kernel)

private theorem lowerCard : Nat.card (Lower k3) = 33554304 := by
  have he : pruneEvents 25 (centerEvents l) = [centerRows] := SliceK3A.events_eq
  rw [cardLower_eq_count l, he]
  change Affine.PackedBinary.count 25 [] - Affine.PackedBinary.count 25 centerRows = _
  rw [centerRank]
  all_goals decide +kernel

private theorem homCard : Nat.card (BitHom k3) = 1 := by
  exact (sixHomCard 2).trans (by decide +kernel)

private theorem identity : upperMass l p (shift triv 0) = 89202640511755571627679409715986014255710208 := by
  have he : shift triv 0 = 1 := by
    apply Relabel.apply_injective
    exact funext (by decide +kernel : ∀ x : Fin 6 × Bit, (shift triv 0).apply x = (1 : Relabel.All k3 Bit).apply x)
  rw [he]
  rw [upperMass_eq_identity l p 1 (by decide +kernel) (by decide +kernel)]
  rw [homCard,cardData_eq_cardLower p,lowerCard]
  all_goals decide +kernel

private theorem triv_point (s : Fin 32) (x : Fin 6) : (shift triv s).p x = x := rfl
private theorem inv_sq (s : Fin 32) (x : Fin 6) : (shift inv s).p ((shift inv s).p x) = x :=
  (by decide +kernel : ∀ z : Fin 6, inv (inv z) = z) x

private theorem caseId0 : upperMass l p (shift triv 0) = 89202640511755571627679409715986014255710208 :=
  identity

private theorem caseId1 : upperMass l p (shift triv 1) = 0 :=
  upperMass_zero_of_nonhom l p (shift triv 1) (triv_point 1) (by decide +kernel)

private theorem caseId2 : upperMass l p (shift triv 2) = 0 :=
  upperMass_zero_of_nonhom l p (shift triv 2) (triv_point 2) (by decide +kernel)

private theorem caseId3 : upperMass l p (shift triv 3) = 0 :=
  upperMass_zero_of_nonhom l p (shift triv 3) (triv_point 3) (by decide +kernel)

private theorem caseId4 : upperMass l p (shift triv 4) = 0 :=
  upperMass_zero_of_nonhom l p (shift triv 4) (triv_point 4) (by decide +kernel)

private theorem caseId5 : upperMass l p (shift triv 5) = 0 :=
  upperMass_zero_of_nonhom l p (shift triv 5) (triv_point 5) (by decide +kernel)

private theorem caseId6 : upperMass l p (shift triv 6) = 0 :=
  upperMass_zero_of_nonhom l p (shift triv 6) (triv_point 6) (by decide +kernel)

private theorem caseId7 : upperMass l p (shift triv 7) = 0 :=
  upperMass_zero_of_nonhom l p (shift triv 7) (triv_point 7) (by decide +kernel)

private theorem caseId8 : upperMass l p (shift triv 8) = 0 :=
  upperMass_zero_of_nonhom l p (shift triv 8) (triv_point 8) (by decide +kernel)

private theorem caseId9 : upperMass l p (shift triv 9) = 0 :=
  upperMass_zero_of_nonhom l p (shift triv 9) (triv_point 9) (by decide +kernel)

private theorem caseId10 : upperMass l p (shift triv 10) = 0 :=
  upperMass_zero_of_nonhom l p (shift triv 10) (triv_point 10) (by decide +kernel)

private theorem caseId11 : upperMass l p (shift triv 11) = 0 :=
  upperMass_zero_of_nonhom l p (shift triv 11) (triv_point 11) (by decide +kernel)

private theorem caseId12 : upperMass l p (shift triv 12) = 0 :=
  upperMass_zero_of_nonhom l p (shift triv 12) (triv_point 12) (by decide +kernel)

private theorem caseId13 : upperMass l p (shift triv 13) = 0 :=
  upperMass_zero_of_nonhom l p (shift triv 13) (triv_point 13) (by decide +kernel)

private theorem caseId14 : upperMass l p (shift triv 14) = 0 :=
  upperMass_zero_of_nonhom l p (shift triv 14) (triv_point 14) (by decide +kernel)

private theorem caseId15 : upperMass l p (shift triv 15) = 0 :=
  upperMass_zero_of_nonhom l p (shift triv 15) (triv_point 15) (by decide +kernel)

private theorem caseId16 : upperMass l p (shift triv 16) = 0 :=
  upperMass_zero_of_nonhom l p (shift triv 16) (triv_point 16) (by decide +kernel)

private theorem caseId17 : upperMass l p (shift triv 17) = 0 :=
  upperMass_zero_of_nonhom l p (shift triv 17) (triv_point 17) (by decide +kernel)

private theorem caseId18 : upperMass l p (shift triv 18) = 0 :=
  upperMass_zero_of_nonhom l p (shift triv 18) (triv_point 18) (by decide +kernel)

private theorem caseId19 : upperMass l p (shift triv 19) = 0 :=
  upperMass_zero_of_nonhom l p (shift triv 19) (triv_point 19) (by decide +kernel)

private theorem caseId20 : upperMass l p (shift triv 20) = 0 :=
  upperMass_zero_of_nonhom l p (shift triv 20) (triv_point 20) (by decide +kernel)

private theorem caseId21 : upperMass l p (shift triv 21) = 0 :=
  upperMass_zero_of_nonhom l p (shift triv 21) (triv_point 21) (by decide +kernel)

private theorem caseId22 : upperMass l p (shift triv 22) = 0 :=
  upperMass_zero_of_nonhom l p (shift triv 22) (triv_point 22) (by decide +kernel)

private theorem caseId23 : upperMass l p (shift triv 23) = 0 :=
  upperMass_zero_of_nonhom l p (shift triv 23) (triv_point 23) (by decide +kernel)

private theorem caseId24 : upperMass l p (shift triv 24) = 0 :=
  upperMass_zero_of_nonhom l p (shift triv 24) (triv_point 24) (by decide +kernel)

private theorem caseId25 : upperMass l p (shift triv 25) = 0 :=
  upperMass_zero_of_nonhom l p (shift triv 25) (triv_point 25) (by decide +kernel)

private theorem caseId26 : upperMass l p (shift triv 26) = 0 :=
  upperMass_zero_of_nonhom l p (shift triv 26) (triv_point 26) (by decide +kernel)

private theorem caseId27 : upperMass l p (shift triv 27) = 0 :=
  upperMass_zero_of_nonhom l p (shift triv 27) (triv_point 27) (by decide +kernel)

private theorem caseId28 : upperMass l p (shift triv 28) = 0 :=
  upperMass_zero_of_nonhom l p (shift triv 28) (triv_point 28) (by decide +kernel)

private theorem caseId29 : upperMass l p (shift triv 29) = 0 :=
  upperMass_zero_of_nonhom l p (shift triv 29) (triv_point 29) (by decide +kernel)

private theorem caseId30 : upperMass l p (shift triv 30) = 0 :=
  upperMass_zero_of_nonhom l p (shift triv 30) (triv_point 30) (by decide +kernel)

private theorem caseId31 : upperMass l p (shift triv 31) = 0 :=
  upperMass_zero_of_nonhom l p (shift triv 31) (triv_point 31) (by decide +kernel)

private def numsId : Vector Nat 32 := #v[89202640511755571627679409715986014255710208, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private theorem tableId (s : Fin 32) : upperMass l p (shift triv s) = numsId[s] := by
  fin_cases s
  · exact caseId0
  · exact caseId1
  · exact caseId2
  · exact caseId3
  · exact caseId4
  · exact caseId5
  · exact caseId6
  · exact caseId7
  · exact caseId8
  · exact caseId9
  · exact caseId10
  · exact caseId11
  · exact caseId12
  · exact caseId13
  · exact caseId14
  · exact caseId15
  · exact caseId16
  · exact caseId17
  · exact caseId18
  · exact caseId19
  · exact caseId20
  · exact caseId21
  · exact caseId22
  · exact caseId23
  · exact caseId24
  · exact caseId25
  · exact caseId26
  · exact caseId27
  · exact caseId28
  · exact caseId29
  · exact caseId30
  · exact caseId31

private theorem subtotalId : ((List.finRange 32).map fun s => upperMass l p (shift triv s)).sum = 89202640511755571627679409715986014255710208 := by
  have hm : ((List.finRange 32).map fun s => upperMass l p (shift triv s)) =
      ((List.finRange 32).map fun s => numsId[s]) :=
    List.map_congr_left (fun s _ => tableId s)
  exact (congrArg List.sum hm).trans (by decide +kernel)

private theorem caseInv0 : upperMass l p (shift inv 0) = 14478775636478332225191936 :=
  SliceK3A.mass

private theorem caseInv1 : upperMass l p (shift inv 1) = 0 :=
  upperMass_zero_of_asymmetric l p (shift inv 1) (inv_sq 1) (by decide +kernel)

private theorem caseInv2 : upperMass l p (shift inv 2) = 0 :=
  upperMass_zero_of_asymmetric l p (shift inv 2) (inv_sq 2) (by decide +kernel)

private theorem caseInv3 : upperMass l p (shift inv 3) = 0 :=
  upperMass_zero_of_asymmetric l p (shift inv 3) (inv_sq 3) (by decide +kernel)

private theorem caseInv4 : upperMass l p (shift inv 4) = 0 :=
  upperMass_zero_of_asymmetric l p (shift inv 4) (inv_sq 4) (by decide +kernel)

private theorem caseInv5 : upperMass l p (shift inv 5) = 0 :=
  upperMass_zero_of_asymmetric l p (shift inv 5) (inv_sq 5) (by decide +kernel)

private theorem caseInv6 : upperMass l p (shift inv 6) = 14478775636478332225191936 :=
  by
    let c := shift triv 4
    let d := SliceK3A.lower
    have hd : c * d * c⁻¹ = shift inv 6 := by
      apply Relabel.apply_injective
      exact funext (by decide +kernel : ∀ x : Fin 6 × Bit, (c * d * c⁻¹).apply x = (shift inv 6).apply x)
    rw [← hd,upperMass_conj]
    exact SliceK3A.mass

private theorem caseInv7 : upperMass l p (shift inv 7) = 0 :=
  upperMass_zero_of_asymmetric l p (shift inv 7) (inv_sq 7) (by decide +kernel)

private theorem caseInv8 : upperMass l p (shift inv 8) = 0 :=
  upperMass_zero_of_asymmetric l p (shift inv 8) (inv_sq 8) (by decide +kernel)

private theorem caseInv9 : upperMass l p (shift inv 9) = 14478775636478332225191936 :=
  by
    let c := shift triv 8
    let d := SliceK3A.lower
    have hd : c * d * c⁻¹ = shift inv 9 := by
      apply Relabel.apply_injective
      exact funext (by decide +kernel : ∀ x : Fin 6 × Bit, (c * d * c⁻¹).apply x = (shift inv 9).apply x)
    rw [← hd,upperMass_conj]
    exact SliceK3A.mass

private theorem caseInv10 : upperMass l p (shift inv 10) = 0 :=
  upperMass_zero_of_asymmetric l p (shift inv 10) (inv_sq 10) (by decide +kernel)

private theorem caseInv11 : upperMass l p (shift inv 11) = 0 :=
  upperMass_zero_of_asymmetric l p (shift inv 11) (inv_sq 11) (by decide +kernel)

private theorem caseInv12 : upperMass l p (shift inv 12) = 0 :=
  upperMass_zero_of_asymmetric l p (shift inv 12) (inv_sq 12) (by decide +kernel)

private theorem caseInv13 : upperMass l p (shift inv 13) = 0 :=
  upperMass_zero_of_asymmetric l p (shift inv 13) (inv_sq 13) (by decide +kernel)

private theorem caseInv14 : upperMass l p (shift inv 14) = 0 :=
  upperMass_zero_of_asymmetric l p (shift inv 14) (inv_sq 14) (by decide +kernel)

private theorem caseInv15 : upperMass l p (shift inv 15) = 14478775636478332225191936 :=
  by
    let c := shift triv 12
    let d := SliceK3A.lower
    have hd : c * d * c⁻¹ = shift inv 15 := by
      apply Relabel.apply_injective
      exact funext (by decide +kernel : ∀ x : Fin 6 × Bit, (c * d * c⁻¹).apply x = (shift inv 15).apply x)
    rw [← hd,upperMass_conj]
    exact SliceK3A.mass

private theorem caseInv16 : upperMass l p (shift inv 16) = 1206564636373194352099328 :=
  SliceK3B.mass

private theorem caseInv17 : upperMass l p (shift inv 17) = 0 :=
  upperMass_zero_of_asymmetric l p (shift inv 17) (inv_sq 17) (by decide +kernel)

private theorem caseInv18 : upperMass l p (shift inv 18) = 0 :=
  upperMass_zero_of_asymmetric l p (shift inv 18) (inv_sq 18) (by decide +kernel)

private theorem caseInv19 : upperMass l p (shift inv 19) = 0 :=
  upperMass_zero_of_asymmetric l p (shift inv 19) (inv_sq 19) (by decide +kernel)

private theorem caseInv20 : upperMass l p (shift inv 20) = 0 :=
  upperMass_zero_of_asymmetric l p (shift inv 20) (inv_sq 20) (by decide +kernel)

private theorem caseInv21 : upperMass l p (shift inv 21) = 0 :=
  upperMass_zero_of_asymmetric l p (shift inv 21) (inv_sq 21) (by decide +kernel)

private theorem caseInv22 : upperMass l p (shift inv 22) = 1206564636373194352099328 :=
  by
    let c := shift triv 4
    let d := SliceK3B.lower
    have hd : c * d * c⁻¹ = shift inv 22 := by
      apply Relabel.apply_injective
      exact funext (by decide +kernel : ∀ x : Fin 6 × Bit, (c * d * c⁻¹).apply x = (shift inv 22).apply x)
    rw [← hd,upperMass_conj]
    exact SliceK3B.mass

private theorem caseInv23 : upperMass l p (shift inv 23) = 0 :=
  upperMass_zero_of_asymmetric l p (shift inv 23) (inv_sq 23) (by decide +kernel)

private theorem caseInv24 : upperMass l p (shift inv 24) = 0 :=
  upperMass_zero_of_asymmetric l p (shift inv 24) (inv_sq 24) (by decide +kernel)

private theorem caseInv25 : upperMass l p (shift inv 25) = 1206564636373194352099328 :=
  by
    let c := shift triv 8
    let d := SliceK3B.lower
    have hd : c * d * c⁻¹ = shift inv 25 := by
      apply Relabel.apply_injective
      exact funext (by decide +kernel : ∀ x : Fin 6 × Bit, (c * d * c⁻¹).apply x = (shift inv 25).apply x)
    rw [← hd,upperMass_conj]
    exact SliceK3B.mass

private theorem caseInv26 : upperMass l p (shift inv 26) = 0 :=
  upperMass_zero_of_asymmetric l p (shift inv 26) (inv_sq 26) (by decide +kernel)

private theorem caseInv27 : upperMass l p (shift inv 27) = 0 :=
  upperMass_zero_of_asymmetric l p (shift inv 27) (inv_sq 27) (by decide +kernel)

private theorem caseInv28 : upperMass l p (shift inv 28) = 0 :=
  upperMass_zero_of_asymmetric l p (shift inv 28) (inv_sq 28) (by decide +kernel)

private theorem caseInv29 : upperMass l p (shift inv 29) = 0 :=
  upperMass_zero_of_asymmetric l p (shift inv 29) (inv_sq 29) (by decide +kernel)

private theorem caseInv30 : upperMass l p (shift inv 30) = 0 :=
  upperMass_zero_of_asymmetric l p (shift inv 30) (inv_sq 30) (by decide +kernel)

private theorem caseInv31 : upperMass l p (shift inv 31) = 1206564636373194352099328 :=
  by
    let c := shift triv 12
    let d := SliceK3B.lower
    have hd : c * d * c⁻¹ = shift inv 31 := by
      apply Relabel.apply_injective
      exact funext (by decide +kernel : ∀ x : Fin 6 × Bit, (c * d * c⁻¹).apply x = (shift inv 31).apply x)
    rw [← hd,upperMass_conj]
    exact SliceK3B.mass

private def numsInv : Vector Nat 32 := #v[14478775636478332225191936, 0, 0, 0, 0, 0, 14478775636478332225191936, 0, 0, 14478775636478332225191936, 0, 0, 0, 0, 0, 14478775636478332225191936, 1206564636373194352099328, 0, 0, 0, 0, 0, 1206564636373194352099328, 0, 0, 1206564636373194352099328, 0, 0, 0, 0, 0, 1206564636373194352099328]

private theorem tableInv (s : Fin 32) : upperMass l p (shift inv s) = numsInv[s] := by
  fin_cases s
  · exact caseInv0
  · exact caseInv1
  · exact caseInv2
  · exact caseInv3
  · exact caseInv4
  · exact caseInv5
  · exact caseInv6
  · exact caseInv7
  · exact caseInv8
  · exact caseInv9
  · exact caseInv10
  · exact caseInv11
  · exact caseInv12
  · exact caseInv13
  · exact caseInv14
  · exact caseInv15
  · exact caseInv16
  · exact caseInv17
  · exact caseInv18
  · exact caseInv19
  · exact caseInv20
  · exact caseInv21
  · exact caseInv22
  · exact caseInv23
  · exact caseInv24
  · exact caseInv25
  · exact caseInv26
  · exact caseInv27
  · exact caseInv28
  · exact caseInv29
  · exact caseInv30
  · exact caseInv31

private theorem subtotalInv : ((List.finRange 32).map fun s => upperMass l p (shift inv s)).sum = 62741361091406106309165056 := by
  have hm : ((List.finRange 32).map fun s => upperMass l p (shift inv s)) =
      ((List.finRange 32).map fun s => numsInv[s]) :=
    List.map_congr_left (fun s _ => tableInv s)
  exact (congrArg List.sum hm).trans (by decide +kernel)

theorem value : towerTerm 2 = 680562137693447659991613546809327091712 := by
  change Tower.count l p = _
  have hl : (lowerLabels l).values = (k3.isoList k3 l).flatMap
      (fun a => (List.finRange 32).map (shift a)) := lowerList 2
  have ha : k3.isoList k3 l = [triv, inv] := k3Autos
  rw [count_eq_upperMass,hl,ha]
  have hs : (shifts p).values.length = 2048 := by
    simp only [shifts, Enumeration.map, Enumeration.fin, List.length_map, List.length_finRange]
    decide
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.map_append,List.map_map,
    List.sum_append,List.length_append,List.length_map,List.length_finRange,Function.comp_def]
  rw [hs,subtotalId,subtotalInv]
  all_goals decide +kernel

end CensusK3
end NilpotentLoops.RoundFive
