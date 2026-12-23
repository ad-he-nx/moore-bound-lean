module

public import NilpotentLoops.SixLowerEnumeration
public import NilpotentLoops.TowerSliceC6A
public import NilpotentLoops.TowerSliceC6B
public import NilpotentLoops.TowerSliceC6C

/-! Assemble the lower relabelings into the certified conjugacy classes. -/

@[expose] public section

namespace NilpotentLoops.RoundFive

open Tower Loop FixedSystem

set_option maxRecDepth 35000
set_option maxHeartbeats 1200000
attribute [local instance] bitHomDecidable
attribute [local irreducible] upperMass

namespace CensusC6

private def l : PointLabels (cyc 6).one 5 := baseLabels 0
private def p : PointLabels ((cyc 6).one, (0 : Bit)) 11 := productLabels 0
private def triv := Iso.refl (cyc 6)
private def inv := cycSixInversion
private def shift (a : Iso (cyc 6) (cyc 6)) (s : Fin 32) : Relabel.All (cyc 6) Bit := sixRelabel a l s

private local instance symDec (r : Relabel.All (cyc 6) Bit) : Decidable (LowerSymmetric r) :=
  inferInstanceAs (Decidable (∀ x y, lowerRhs r (r.p x) (r.p y) = lowerRhs r x y))

private def rankTrace : List (List Nat) := [
  [
  2056, 4352, 278528, 8421376, 67608, 71960, 141316, 135208, 8484, 280584, 270344, 559120,
  612360, 8722448, 1050656, 1081356, 8388644, 2109504, 2099968, 8776, 4214912, 4199680, 263552, 8425728,
  8397056, 16781824, 16793920, 262720, 33561600, 33587584, 8389768, 26624, 45056, 55296, 856064, 8978440,
  147460, 1314820, 1179904, 544784, 344080, 852224, 1073184, 426016, 9576448, 2129984, 25167936, 18874376,
  4229248, 41947264, 37749000, 16818688, 10502656, 19144704, 33604608, 12616704, 46399488
],
  [
  2056, 4352, 278528, 8421376, 67608, 71960, 135208, 133408, 280584, 270344, 559120, 612360,
  8722448, 1050656, 1222664, 8529952, 2109504, 2099968, 8776, 4214912, 4199680, 263552, 8425728, 8397056,
  16781824, 16793920, 262720, 33561600, 33587584, 8389768, 26624, 45056, 55296, 856064, 8978440, 26624,
  1456128, 1179904, 544784, 344080, 852224, 1073184, 426016, 9576448, 2129984, 25167936, 18874376, 4229248,
  41947264, 37749000, 16818688, 10502656, 19144704, 33604608, 12616704, 46399488
],
  [
  4352, 278528, 8421376, 65552, 69904, 137248, 133408, 278528, 272384, 559120, 610304, 8722448,
  1050656, 1220608, 8529952, 2109504, 2099968, 10816, 4214912, 4199680, 263552, 8425728, 8397056, 16781824,
  16793920, 262720, 33561600, 33587584, 8391808, 26624, 45056, 55296, 856064, 8980480, 26624, 1456128,
  1179904, 544784, 344080, 852224, 1073184, 426016, 9576448, 2129984, 25167936, 18876416, 4229248, 41947264,
  37751040, 16818688, 10502656, 19144704, 33604608, 12616704, 46399488
],
  [
  4352, 278528, 8421376, 4352, 137248, 133408, 278528, 272384, 624640, 610304, 8656896, 1050656,
  1220608, 8529952, 2109504, 2099968, 10816, 4214912, 4199680, 263552, 8425728, 8397056, 16781824, 16793920,
  262720, 33561600, 33587584, 8391808, 26624, 45056, 55296, 856064, 8980480, 26624, 1456128, 1179904,
  610304, 278528, 852224, 1073184, 426016, 9576448, 2129984, 25167936, 18876416, 4229248, 41947264, 37751040,
  16818688, 10502656, 19144704, 33604608, 12616704, 46399488
],
  [
  4352, 278528, 8421376, 4352, 4352, 278528, 272384, 624640, 610304, 8656896, 1183744, 1220608,
  8400896, 2109504, 2099968, 10816, 4214912, 4199680, 263552, 8425728, 8397056, 16781824, 16793920, 262720,
  33561600, 33587584, 8391808, 26624, 45056, 55296, 856064, 8980480, 26624, 1456128, 1179904, 610304,
  278528, 852224, 1210368, 301056, 9576448, 2129984, 25167936, 18876416, 4229248, 41947264, 37751040, 16818688,
  10502656, 19144704, 33604608, 12616704, 46399488
],
  [
  4352, 278528, 8421376, 4352, 4352, 278528, 272384, 624640, 610304, 8656896, 1183744, 1220608,
  8400896, 2099968, 2103808, 4214912, 4199680, 263552, 8425728, 8397056, 16781824, 18903296, 2372096, 33561600,
  33587584, 8391808, 26624, 45056, 55296, 856064, 8980480, 26624, 1456128, 1179904, 610304, 278528,
  852224, 1210368, 301056, 9576448, 45056, 27277312, 18876416, 4229248, 41947264, 37751040, 16818688, 10502656,
  19144704, 33604608, 12616704, 46399488
],
  [
  4352, 278528, 8421376, 4352, 4352, 278528, 272384, 624640, 610304, 8656896, 1183744, 1220608,
  8400896, 2099968, 2103808, 4199680, 4478208, 8425728, 8397056, 16781824, 18903296, 2372096, 33561600, 37802240,
  12606464, 26624, 45056, 55296, 856064, 8980480, 26624, 1456128, 1179904, 610304, 278528, 852224,
  1210368, 301056, 9576448, 45056, 27277312, 18876416, 55296, 46153728, 37751040, 16818688, 10502656, 19144704,
  33604608, 12616704, 46399488
],
  [
  278528, 8421376, 278528, 272384, 624640, 610304, 8656896, 1183744, 1220608, 8400896, 2103808, 2103808,
  4195328, 4473856, 8421376, 8400896, 16781824, 18898944, 2372096, 33561600, 37797888, 12606464, 26624, 45056,
  55296, 856064, 8980480, 26624, 1456128, 1183744, 610304, 278528, 856064, 1210368, 301056, 9576448,
  45056, 27277312, 18876416, 55296, 46153728, 37754880, 16818688, 10502656, 19144704, 33604608, 12616704, 46399488
],
  [
  278528, 8421376, 278528, 272384, 624640, 610304, 8656896, 1183744, 1220608, 8400896, 4195328, 4473856,
  8421376, 8400896, 18876416, 18898944, 272384, 33561600, 37797888, 12606464, 26624, 45056, 55296, 856064,
  8980480, 26624, 1456128, 1183744, 610304, 278528, 856064, 1210368, 301056, 9576448, 45056, 27277312,
  18876416, 55296, 46153728, 37754880, 18921472, 8411136, 19144704, 33604608, 12616704, 46399488
],
  [
  278528, 8421376, 278528, 272384, 624640, 610304, 8656896, 1183744, 1220608, 8400896, 278528, 8421376,
  8400896, 18876416, 18898944, 272384, 37754880, 37797888, 8411136, 26624, 45056, 55296, 856064, 8980480,
  26624, 1456128, 1183744, 610304, 278528, 856064, 1210368, 301056, 9576448, 45056, 27277312, 18876416,
  55296, 46153728, 37754880, 18921472, 8411136, 19144704, 37797888, 8421376, 46399488
],
  [
  278528, 8421376, 278528, 892928, 610304, 8400896, 1183744, 1220608, 8400896, 278528, 8421376, 8400896,
  19144704, 18898944, 38023168, 37797888, 8679424, 278528, 45056, 323584, 856064, 9248768, 278528, 1183744,
  1183744, 610304, 278528, 856064, 1462272, 45056, 9576448, 45056, 27529216, 19144704, 323584, 46153728,
  38023168, 19173376, 8679424, 19144704, 37797888, 8421376, 46399488
],
  [
  278528, 8421376, 278528, 892928, 9003008, 1785856, 1220608, 9003008, 278528, 8421376, 9003008, 19144704,
  18898944, 38625280, 37797888, 9248768, 278528, 647168, 892928, 278528, 9248768, 278528, 1785856, 1785856,
  278528, 278528, 2031616, 647168, 9576448, 647168, 28131328, 19144704, 892928, 46153728, 38625280, 19775488,
  9248768, 19144704, 37797888, 8421376, 46399488
],
  [
  278528, 8421376, 278528, 8699904, 1785856, 2031616, 8699904, 278528, 8421376, 8699904, 19496960, 19775488,
  37797888, 37797888, 8421376, 278528, 278528, 278528, 8421376, 278528, 1785856, 1785856, 278528, 278528,
  2031616, 278528, 10452992, 278528, 28131328, 19496960, 46153728, 37797888, 19775488, 8421376, 19496960, 37797888,
  8421376, 46399488
],
  [
  8421376, 8421376, 2031616, 2031616, 8421376, 8421376, 8421376, 19496960, 19496960, 38043648, 38043648, 8421376,
  8421376, 2031616, 2031616, 2031616, 10452992, 27852800, 19496960, 46399488, 38043648, 19496960, 8421376, 19496960,
  38043648, 8421376, 46399488
],
  [
  2031616, 2031616, 27852800, 27852800, 46399488, 46399488, 2031616, 2031616, 2031616, 2031616, 27852800, 27852800,
  46399488, 46399488, 27852800, 27852800, 46399488, 46399488
],
  [
  28704768, 28704768, 46399488, 46399488, 28704768, 28704768, 46399488, 46399488, 28704768, 28704768, 46399488, 46399488
],
  [
  46399488, 46399488, 46399488, 46399488, 46399488, 46399488
],
  [
  
]
]
private def centerRows : List (Tower.Form 25) := [(0, 0), (1028, 0), (2176, 0), (139264, 0), (4210688, 0), (35841, 0), (33804, 0), (141, 0), (70658, 0), (67604, 0), (4242, 0), (140292, 0), (135172, 0), (279560, 0), (270341, 0), (4325385, 0), (525328, 0), (540678, 0), (4194322, 0), (1054752, 0), (1049984, 0), (4388, 0), (2107456, 0), (2099840, 0), (131776, 0), (4212864, 0), (4198528, 0), (8390912, 0), (8396960, 0), (131360, 0), (16780800, 0), (16793792, 0), (4194884, 0), (13312, 0), (22528, 0), (57345, 0), (394241, 0), (4489220, 0), (73730, 0), (657410, 0), (589952, 0), (272392, 0), (172040, 0), (426112, 0), (536592, 0), (213008, 0), (4788224, 0), (1064992, 0), (12583968, 0), (9437188, 0), (2114624, 0), (20973632, 0), (18874500, 0), (8409344, 0), (5251328, 0), (9572352, 0), (16802304, 0), (6308352, 0), (23199744, 0)]

private theorem centerRank : Affine.PackedBinary.count 25 centerRows = 128 :=
  Affine.PackedBinary.validateCount_sound 25 centerRows rankTrace 128 (by decide +kernel)

private theorem lowerCard : Nat.card (Lower (cyc 6)) = 33554304 := by
  have he : pruneEvents 25 (centerEvents l) = [centerRows] := SliceC6A.events_eq
  rw [cardLower_eq_count l, he]
  change Affine.PackedBinary.count 25 [] - Affine.PackedBinary.count 25 centerRows = _
  rw [centerRank]
  all_goals decide +kernel

private theorem homCard : Nat.card (BitHom (cyc 6)) = 2 := by
  exact (sixHomCard 0).trans (by decide +kernel)

private theorem identity : upperMass l p (shift triv 0) = 178405281023511143255358819431972028511420416 := by
  have he : shift triv 0 = 1 := by
    apply Relabel.apply_injective
    exact funext (by decide +kernel : ∀ x : ZMod 6 × Bit, (shift triv 0).apply x = (1 : Relabel.All (cyc 6) Bit).apply x)
  rw [he]
  rw [upperMass_eq_identity l p 3 (by decide +kernel) (by decide +kernel)]
  rw [homCard,cardData_eq_cardLower p,lowerCard]
  all_goals decide +kernel

private theorem triv_point (s : Fin 32) (x : ZMod 6) : (shift triv s).p x = x := rfl
private theorem inv_sq (s : Fin 32) (x : ZMod 6) : (shift inv s).p ((shift inv s).p x) = x :=
  (by decide +kernel : ∀ z : ZMod 6, inv (inv z) = z) x

private theorem caseId0 : upperMass l p (shift triv 0) = 178405281023511143255358819431972028511420416 :=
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

private theorem caseId21 : upperMass l p (shift triv 21) = 6338228822624754714900021903360 :=
  SliceC6A.mass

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

private def numsId : Vector Nat 32 := #v[178405281023511143255358819431972028511420416, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6338228822624754714900021903360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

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

private theorem subtotalId : ((List.finRange 32).map fun s => upperMass l p (shift triv s)).sum = 178405281023517481484181444186686928533323776 := by
  have hm : ((List.finRange 32).map fun s => upperMass l p (shift triv s)) =
      ((List.finRange 32).map fun s => numsId[s]) :=
    List.map_congr_left (fun s _ => tableId s)
  exact (congrArg List.sum hm).trans (by decide +kernel)

private theorem caseInv0 : upperMass l p (shift inv 0) = 14478775636478332225191936 :=
  SliceC6B.mass

private theorem caseInv1 : upperMass l p (shift inv 1) = 0 :=
  upperMass_zero_of_asymmetric l p (shift inv 1) (inv_sq 1) (by decide +kernel)

private theorem caseInv2 : upperMass l p (shift inv 2) = 0 :=
  upperMass_zero_of_asymmetric l p (shift inv 2) (inv_sq 2) (by decide +kernel)

private theorem caseInv3 : upperMass l p (shift inv 3) = 0 :=
  upperMass_zero_of_asymmetric l p (shift inv 3) (inv_sq 3) (by decide +kernel)

private theorem caseInv4 : upperMass l p (shift inv 4) = 2413129272746388704198656 :=
  SliceC6C.mass

private theorem caseInv5 : upperMass l p (shift inv 5) = 0 :=
  upperMass_zero_of_asymmetric l p (shift inv 5) (inv_sq 5) (by decide +kernel)

private theorem caseInv6 : upperMass l p (shift inv 6) = 0 :=
  upperMass_zero_of_asymmetric l p (shift inv 6) (inv_sq 6) (by decide +kernel)

private theorem caseInv7 : upperMass l p (shift inv 7) = 0 :=
  upperMass_zero_of_asymmetric l p (shift inv 7) (inv_sq 7) (by decide +kernel)

private theorem caseInv8 : upperMass l p (shift inv 8) = 0 :=
  upperMass_zero_of_asymmetric l p (shift inv 8) (inv_sq 8) (by decide +kernel)

private theorem caseInv9 : upperMass l p (shift inv 9) = 0 :=
  upperMass_zero_of_asymmetric l p (shift inv 9) (inv_sq 9) (by decide +kernel)

private theorem caseInv10 : upperMass l p (shift inv 10) = 14478775636478332225191936 :=
  by
    let c := shift triv 8
    let d : Relabel.All (cyc 6) Bit := SliceC6B.lower
    have hd : c * d * c⁻¹ = shift inv 10 := by
      apply Relabel.apply_injective
      exact funext (by decide +kernel : ∀ x : ZMod 6 × Bit, (c * d * c⁻¹).apply x = (shift inv 10).apply x)
    rw [← hd,upperMass_conj]
    exact SliceC6B.mass

private theorem caseInv11 : upperMass l p (shift inv 11) = 0 :=
  upperMass_zero_of_asymmetric l p (shift inv 11) (inv_sq 11) (by decide +kernel)

private theorem caseInv12 : upperMass l p (shift inv 12) = 0 :=
  upperMass_zero_of_asymmetric l p (shift inv 12) (inv_sq 12) (by decide +kernel)

private theorem caseInv13 : upperMass l p (shift inv 13) = 0 :=
  upperMass_zero_of_asymmetric l p (shift inv 13) (inv_sq 13) (by decide +kernel)

private theorem caseInv14 : upperMass l p (shift inv 14) = 2413129272746388704198656 :=
  by
    let c := shift triv 8
    let d : Relabel.All (cyc 6) Bit := SliceC6C.lower
    have hd : c * d * c⁻¹ = shift inv 14 := by
      apply Relabel.apply_injective
      exact funext (by decide +kernel : ∀ x : ZMod 6 × Bit, (c * d * c⁻¹).apply x = (shift inv 14).apply x)
    rw [← hd,upperMass_conj]
    exact SliceC6C.mass

private theorem caseInv15 : upperMass l p (shift inv 15) = 0 :=
  upperMass_zero_of_asymmetric l p (shift inv 15) (inv_sq 15) (by decide +kernel)

private theorem caseInv16 : upperMass l p (shift inv 16) = 0 :=
  upperMass_zero_of_asymmetric l p (shift inv 16) (inv_sq 16) (by decide +kernel)

private theorem caseInv17 : upperMass l p (shift inv 17) = 14478775636478332225191936 :=
  by
    let c := shift triv 16
    let d : Relabel.All (cyc 6) Bit := SliceC6B.lower
    have hd : c * d * c⁻¹ = shift inv 17 := by
      apply Relabel.apply_injective
      exact funext (by decide +kernel : ∀ x : ZMod 6 × Bit, (c * d * c⁻¹).apply x = (shift inv 17).apply x)
    rw [← hd,upperMass_conj]
    exact SliceC6B.mass

private theorem caseInv18 : upperMass l p (shift inv 18) = 0 :=
  upperMass_zero_of_asymmetric l p (shift inv 18) (inv_sq 18) (by decide +kernel)

private theorem caseInv19 : upperMass l p (shift inv 19) = 0 :=
  upperMass_zero_of_asymmetric l p (shift inv 19) (inv_sq 19) (by decide +kernel)

private theorem caseInv20 : upperMass l p (shift inv 20) = 0 :=
  upperMass_zero_of_asymmetric l p (shift inv 20) (inv_sq 20) (by decide +kernel)

private theorem caseInv21 : upperMass l p (shift inv 21) = 2413129272746388704198656 :=
  by
    let c := shift triv 16
    let d : Relabel.All (cyc 6) Bit := SliceC6C.lower
    have hd : c * d * c⁻¹ = shift inv 21 := by
      apply Relabel.apply_injective
      exact funext (by decide +kernel : ∀ x : ZMod 6 × Bit, (c * d * c⁻¹).apply x = (shift inv 21).apply x)
    rw [← hd,upperMass_conj]
    exact SliceC6C.mass

private theorem caseInv22 : upperMass l p (shift inv 22) = 0 :=
  upperMass_zero_of_asymmetric l p (shift inv 22) (inv_sq 22) (by decide +kernel)

private theorem caseInv23 : upperMass l p (shift inv 23) = 0 :=
  upperMass_zero_of_asymmetric l p (shift inv 23) (inv_sq 23) (by decide +kernel)

private theorem caseInv24 : upperMass l p (shift inv 24) = 0 :=
  upperMass_zero_of_asymmetric l p (shift inv 24) (inv_sq 24) (by decide +kernel)

private theorem caseInv25 : upperMass l p (shift inv 25) = 0 :=
  upperMass_zero_of_asymmetric l p (shift inv 25) (inv_sq 25) (by decide +kernel)

private theorem caseInv26 : upperMass l p (shift inv 26) = 0 :=
  upperMass_zero_of_asymmetric l p (shift inv 26) (inv_sq 26) (by decide +kernel)

private theorem caseInv27 : upperMass l p (shift inv 27) = 14478775636478332225191936 :=
  by
    let c := shift triv 24
    let d : Relabel.All (cyc 6) Bit := SliceC6B.lower
    have hd : c * d * c⁻¹ = shift inv 27 := by
      apply Relabel.apply_injective
      exact funext (by decide +kernel : ∀ x : ZMod 6 × Bit, (c * d * c⁻¹).apply x = (shift inv 27).apply x)
    rw [← hd,upperMass_conj]
    exact SliceC6B.mass

private theorem caseInv28 : upperMass l p (shift inv 28) = 0 :=
  upperMass_zero_of_asymmetric l p (shift inv 28) (inv_sq 28) (by decide +kernel)

private theorem caseInv29 : upperMass l p (shift inv 29) = 0 :=
  upperMass_zero_of_asymmetric l p (shift inv 29) (inv_sq 29) (by decide +kernel)

private theorem caseInv30 : upperMass l p (shift inv 30) = 0 :=
  upperMass_zero_of_asymmetric l p (shift inv 30) (inv_sq 30) (by decide +kernel)

private theorem caseInv31 : upperMass l p (shift inv 31) = 2413129272746388704198656 :=
  by
    let c := shift triv 24
    let d : Relabel.All (cyc 6) Bit := SliceC6C.lower
    have hd : c * d * c⁻¹ = shift inv 31 := by
      apply Relabel.apply_injective
      exact funext (by decide +kernel : ∀ x : ZMod 6 × Bit, (c * d * c⁻¹).apply x = (shift inv 31).apply x)
    rw [← hd,upperMass_conj]
    exact SliceC6C.mass

private def numsInv : Vector Nat 32 := #v[14478775636478332225191936, 0, 0, 0, 2413129272746388704198656, 0, 0, 0, 0, 0, 14478775636478332225191936, 0, 0, 0, 2413129272746388704198656, 0, 0, 14478775636478332225191936, 0, 0, 0, 2413129272746388704198656, 0, 0, 0, 0, 0, 14478775636478332225191936, 0, 0, 0, 2413129272746388704198656]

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

private theorem subtotalInv : ((List.finRange 32).map fun s => upperMass l p (shift inv s)).sum = 67567619636898883717562368 := by
  have hm : ((List.finRange 32).map fun s => upperMass l p (shift inv s)) =
      ((List.finRange 32).map fun s => numsInv[s]) :=
    List.map_congr_left (fun s _ => tableInv s)
  exact (congrArg List.sum hm).trans (by decide +kernel)

theorem value : towerTerm 0 = 1361124275386943676389687071407972810752 := by
  change Tower.count l p = _
  have hl : (lowerLabels l).values = ((cyc 6).isoList (cyc 6) l).flatMap
      (fun a => (List.finRange 32).map (shift a)) := lowerList 0
  have ha : (cyc 6).isoList (cyc 6) l = [triv, inv] := cycSixAutos
  rw [count_eq_upperMass,hl,ha]
  have hs : (shifts p).values.length = 2048 := by
    simp only [shifts, Enumeration.map, Enumeration.fin, List.length_map, List.length_finRange]
    decide
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.map_append,List.map_map,
    List.sum_append,List.length_append,List.length_map,List.length_finRange,Function.comp_def]
  rw [hs,subtotalId,subtotalInv]
  all_goals decide +kernel

end CensusC6
end NilpotentLoops.RoundFive
