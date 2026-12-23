module

public import NilpotentLoops.ExceptionalFamilyBridge
public import NilpotentLoops.ReducedValuesC3C4
public import NilpotentLoops.ReducedValuesC3V4
public import NilpotentLoops.ReducedValuesC4C3
public import NilpotentLoops.ReducedValuesV4C3

/-! The three exceptional subtotals of marked extensions. -/

@[expose] public section

namespace NilpotentLoops.RoundFour

open Loop FixedSystem

private theorem add_four {a b c d A B C D M : Nat}
    (ha : a = A) (hb : b = B) (hc : c = C) (hd : d = D)
    (hm : A + B + C + D = M) : a + b + c + d = M := by
  subst a b c d
  exact hm

attribute [local irreducible] byCenter exceptionalTerms checkedFamilyWeights compiledExceptionalWeight

private theorem row3 :
    byCenter exceptionalTerms 3 = 787498356877784110662006753881751552 :=
  (exceptionalByCenter_split 3).trans <|
    add_four
      ((checkC3C4 _ (congrFun ReducedC3C4.plans_correct) 3).trans (congrArg Prod.fst ReducedC3C4.subtotal))
      ((checkC3V4 _ (congrFun ReducedC3V4.plans_correct) 3).trans (congrArg Prod.fst ReducedC3V4.subtotal))
      ((checkC4C3 _ (congrFun ReducedC4C3.plans_correct) 3).trans (congrArg Prod.fst ReducedC4C3.subtotal))
      ((checkV4C3 _ (congrFun ReducedV4C3.plans_correct) 3).trans (congrArg Prod.fst ReducedV4C3.subtotal))
      (by decide +kernel)

private theorem row4 :
    byCenter exceptionalTerms 4 = 8437482395119206441517627247427584 :=
  (exceptionalByCenter_split 4).trans <|
    add_four
      ((checkC3C4 _ (congrFun ReducedC3C4.plans_correct) 4).trans (congrArg (fun v => v.2.1) ReducedC3C4.subtotal))
      ((checkC3V4 _ (congrFun ReducedC3V4.plans_correct) 4).trans (congrArg (fun v => v.2.1) ReducedC3V4.subtotal))
      ((checkC4C3 _ (congrFun ReducedC4C3.plans_correct) 4).trans (congrArg (fun v => v.2.1) ReducedC4C3.subtotal))
      ((checkV4C3 _ (congrFun ReducedV4C3.plans_correct) 4).trans (congrArg (fun v => v.2.1) ReducedV4C3.subtotal))
      (by decide +kernel)

private theorem row12 :
    byCenter exceptionalTerms 12 = 1081728512194829855169768217640960 :=
  (exceptionalByCenter_split 12).trans <|
    add_four
      ((checkC3C4 _ (congrFun ReducedC3C4.plans_correct) 12).trans (congrArg (fun v => v.2.2) ReducedC3C4.subtotal))
      ((checkC3V4 _ (congrFun ReducedC3V4.plans_correct) 12).trans (congrArg (fun v => v.2.2) ReducedC3V4.subtotal))
      ((checkC4C3 _ (congrFun ReducedC4C3.plans_correct) 12).trans (congrArg (fun v => v.2.2) ReducedC4C3.subtotal))
      ((checkV4C3 _ (congrFun ReducedV4C3.plans_correct) 12).trans (congrArg (fun v => v.2.2) ReducedV4C3.subtotal))
      (by decide +kernel)

private theorem list_three {a b c A B C : Nat}
    (ha : a = A) (hb : b = B) (hc : c = C) : [a,b,c] = [A,B,C] := by
  subst a b c
  rfl

theorem exceptional_values_kernel : exceptionalRows =
    [787498356877784110662006753881751552,8437482395119206441517627247427584,
      1081728512194829855169768217640960] :=
  list_three row3 row4 row12

end NilpotentLoops.RoundFour
