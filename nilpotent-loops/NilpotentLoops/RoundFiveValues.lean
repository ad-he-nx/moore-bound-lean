module

public import NilpotentLoops.TowerCensusK3
public import NilpotentLoops.TowerCensusC6

public import NilpotentLoops.RigidTower
public meta import NilpotentLoops.RoundFiveEval

/-! Numerical values for the exact-center-two quotient families. -/

@[expose] public section

namespace NilpotentLoops.RoundFive

set_option maxRecDepth 12000

theorem lower_values : lowerRows = [1049594, 1048572, 525308] := by native_decide

theorem k2_value : towerTerm 1 = 1361124275386895319025869899230743625728 := k2_value_kernel

theorem k3_value : towerTerm 2 = 680562137693447659991613546809327091712 := CensusK3.value

theorem c6_value : towerTerm 0 = 1361124275386943676389687071407972810752 := CensusC6.value

theorem tower_values : towerRows =
    [1361124275386943676389687071407972810752,
      1361124275386895319025869899230743625728,
      680562137693447659991613546809327091712] :=
  congrArg₂ List.cons c6_value (congrArg₂ List.cons k2_value (congrArg (fun n => [n]) k3_value))

theorem centerTwo_value :
    Nat.card {f : Tower.BinaryMarked // Tower.centerTwo f} =
      3402810688467286655407170517448043528192 :=
  towerSum_spec.symm.trans ((congrArg List.sum tower_values).trans (by decide))

end NilpotentLoops.RoundFive
