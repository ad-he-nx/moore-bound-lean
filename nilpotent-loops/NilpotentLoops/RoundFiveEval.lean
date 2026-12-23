module

public import NilpotentLoops.TowerCount
public import NilpotentLoops.TowerFamilies

/-! The three executable center-two tower rows. -/

@[expose] public section

namespace NilpotentLoops.RoundFive

open Tower RoundFour
open scoped BigOperators

def baseLabels (i : Fin 3) : PointLabels (sixLaw i).one 5 := by
  refine ⟨Equiv.refl _, ?_⟩
  fin_cases i <;> rfl

def productLabels (i : Fin 3) : PointLabels ((sixLaw i).one, (0 : Bit)) 11 :=
  (baseLabels i).prod (PointLabels.zmod 1) rfl

def lowerTerm (i : Fin 3) : Nat := Tower.lowerCount (Q := sixLaw i) (baseLabels i)

theorem lowerTerm_spec (i : Fin 3) :
    lowerTerm i = Nat.card (Tower.LowerClasses (sixBase i).law) :=
  Tower.lowerCount_eq_card (Q := sixLaw i) (baseLabels i)

def lowerRows : List Nat := [lowerTerm 0, lowerTerm 1, lowerTerm 2]

def towerTerm (i : Fin 3) : Nat := Tower.count (Q := sixLaw i) (baseLabels i) (productLabels i)

theorem towerTerm_spec (i : Fin 3) :
    towerTerm i = Nat.card (Tower.Classes (sixBase i).law) :=
  Tower.count_eq_card (Q := sixLaw i) (baseLabels i) (productLabels i)

def towerRows : List Nat := [towerTerm 0, towerTerm 1, towerTerm 2]

private theorem sum_three (a b c : Nat) : [a,b,c].sum = a + b + c := by
  simp only [List.sum_cons, List.sum_nil, add_zero, Nat.add_assoc]

theorem towerSum_spec :
    towerRows.sum = Nat.card {f : BinaryMarked // centerTwo f} := by
  have (i : Fin 3) : Finite (Tower.Classes (sixBase i).law) := by
    have : Finite (Tower.Data (sixBase i).law) := Tower.data_finite (Q := sixLaw i)
    infer_instance
  let n (i : Fin 3) := Nat.card (Tower.Classes (sixBase i).law)
  calc
    towerRows.sum = towerTerm 0 + towerTerm 1 + towerTerm 2 := sum_three (towerTerm 0) (towerTerm 1) (towerTerm 2)
    _ = n 0 + n 1 + n 2 := congrArg₂ (· + ·)
      (congrArg₂ (· + ·) (towerTerm_spec 0) (towerTerm_spec 1)) (towerTerm_spec 2)
    _ = ∑ i : Fin 3, n i := (Fin.sum_univ_three n).symm
    _ = Nat.card ThreeFamilies := Nat.card_sigma.symm
    _ = _ := Nat.card_congr centerTwoEquiv

end NilpotentLoops.RoundFive
