module

public import NilpotentLoops.MarkedInvolutionCensus
public import NilpotentLoops.RoundFiveValues

/-! The marked total and the final unmarked order-24 count. -/

@[expose] public section

namespace NilpotentLoops

private theorem markedTotal (t e : Nat)
    (ht : t = 3402810688467286655407170517448043528192)
    (he : e = 797017567785098146958694149346820096) :
    ((t + e : Nat) : Int) = 3403607706035071753554129211597390348288 := by
  rw [ht, he]
  decide

theorem markedInvolutionCount_value :
    FlagProfile.markedInvolutionCount = 3403607706035071753554129211597390348288 :=
  MarkedInvolutionCensus.markedInvolutionCount_spec.trans
    (markedTotal RoundFive.towerRows.sum RoundFour.exceptionalRows.sum
      (RoundFive.towerSum_spec.trans RoundFive.centerTwo_value) RoundFour.exceptional_value)

/-- The number of ordinary isomorphism classes of centrally nilpotent loops
of order 24, including groups, is the integer in `Order24Claim`. -/
theorem order24 : Order24Claim :=
  Int.ofNat.inj <|
    calc
      (nilpotentClassCount 24 : Int) =
          FlagProfile.markedInvolutionCount + 2318640492818270416126 :=
        RoundFour.order24_from_markedInvolutionCount
      _ = 3403607706035071753554129211597390348288 + 2318640492818270416126 :=
        congrArg (fun n : Int => n + 2318640492818270416126) markedInvolutionCount_value
      _ = ((3403607706035071755872769704415660764414 : Nat) : Int) := by decide

end NilpotentLoops
