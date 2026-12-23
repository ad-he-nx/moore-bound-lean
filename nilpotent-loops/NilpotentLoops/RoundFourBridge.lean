module

public import NilpotentLoops.FlagProfiles
public import NilpotentLoops.ThreeMarkCensus

/-! Signed arithmetic for the seven geometrically defined flag profiles. -/

@[expose] public section

namespace NilpotentLoops.RoundFour

/-- The only remaining interface in the signed arithmetic is identifying the
coordinate-kernel orbit counts with the corresponding geometric flag counts. -/
structure FlagIdentification : Prop where
  pure_4 : FlagProfile.pure {4} = (sixBinary 2 [] : Int)
  pure_24 : FlagProfile.pure {2,4} = (sixBinary 2 [1] : Int)
  pure_8 : FlagProfile.pure {8} = (threeBinary 3 [] : Int)
  pure_28 : FlagProfile.pure {2,8} = (threeBinary 3 [1] : Int)
  pure_48 : FlagProfile.pure {4,8} = (threeBinary 3 [2] : Int)
  pure_248 : FlagProfile.pure {2,4,8} = (threeBinary 3 [1,2] : Int)
  mixed_2 : FlagProfile.mixed {2} = (fourMixed 1 [] : Int)
  mixed_4 : FlagProfile.mixed {4} = (twoMixed 2 [] : Int)
  mixed_24 : FlagProfile.mixed {2,4} = (twoMixed 2 [1] : Int)
  mixed_8 : FlagProfile.mixed {8} = (oneMixed 3 [] : Int)
  mixed_28 : FlagProfile.mixed {2,8} = (oneMixed 3 [1] : Int)
  mixed_48 : FlagProfile.mixed {4,8} = (oneMixed 3 [2] : Int)
  mixed_248 : FlagProfile.mixed {2,4,8} = (oneMixed 3 [1,2] : Int)

open scoped BigOperators

theorem seven_row_sum (f : Finset Nat → Int) :
    (∑ p ∈ FlagProfile.allowed, (-1 : Int) ^ (p.card-1) * f p) =
      f {2} + f {4} - f {2,4} + f {8} - f {2,8} - f {4,8} + f {2,4,8} := by
  have h₂ : ({2} : Finset Nat) ∉ ({{4},{2,4},{8},{2,8},{4,8},{2,4,8}} : Finset (Finset Nat)) := by decide
  have h₄ : ({4} : Finset Nat) ∉ ({{2,4},{8},{2,8},{4,8},{2,4,8}} : Finset (Finset Nat)) := by decide
  have h₂₄ : ({2,4} : Finset Nat) ∉ ({{8},{2,8},{4,8},{2,4,8}} : Finset (Finset Nat)) := by decide
  have h₈ : ({8} : Finset Nat) ∉ ({{2,8},{4,8},{2,4,8}} : Finset (Finset Nat)) := by decide
  have h₂₈ : ({2,8} : Finset Nat) ∉ ({{4,8},{2,4,8}} : Finset (Finset Nat)) := by decide
  have h₄₈ : ({4,8} : Finset Nat) ∉ ({{2,4,8}} : Finset (Finset Nat)) := by decide
  have c₂ : ({2} : Finset Nat).card = 1 := by decide
  have c₄ : ({4} : Finset Nat).card = 1 := by decide
  have c₂₄ : ({2,4} : Finset Nat).card = 2 := by decide
  have c₈ : ({8} : Finset Nat).card = 1 := by decide
  have c₂₈ : ({2,8} : Finset Nat).card = 2 := by decide
  have c₄₈ : ({4,8} : Finset Nat).card = 2 := by decide
  have c₂₄₈ : ({2,4,8} : Finset Nat).card = 3 := by decide
  simp only [FlagProfile.seven, Finset.sum_insert h₂, Finset.sum_insert h₄,
    Finset.sum_insert h₂₄, Finset.sum_insert h₈, Finset.sum_insert h₂₈,
    Finset.sum_insert h₄₈, Finset.sum_singleton, c₂,c₄,c₂₄,c₈,c₂₈,c₄₈,c₂₄₈]
  norm_num
  ring

private theorem correction_linear (m : Int) (t p₄ p₂₄ p₈ p₂₈ p₄₈ p₂₄₈
    m₂ m₄ m₂₄ m₈ m₂₈ m₄₈ m₂₄₈ : Nat) :
    (t : Int) + (m + p₄ - p₂₄ + p₈ - p₂₈ - p₄₈ + p₂₄₈) -
      ((m₂ : Int) + m₄ - m₂₄ + m₈ - m₂₈ - m₄₈ + m₂₄₈) =
        m + correction t [p₄,p₂₄,p₈,p₂₈,p₄₈,p₂₄₈] [m₂,m₄,m₂₄,m₈,m₂₈,m₄₈,m₂₄₈] := by
  simp only [correction, List.zipWith_cons_cons, List.zipWith_nil_left, List.sum_cons, List.sum_nil]
  ring

theorem unmark_with_correction (h : FlagIdentification) :
    (nilpotentClassCount 24 : Int) = FlagProfile.markedInvolutionCount +
      correction centralThree pureFlags mixedFlags := by
  rw [FlagProfile.unmark_by_profiles, seven_row_sum, seven_row_sum, centralThree_eq,
    h.pure_4, h.pure_24, h.pure_8, h.pure_28, h.pure_48, h.pure_248,
    h.mixed_2, h.mixed_4, h.mixed_24, h.mixed_8, h.mixed_28, h.mixed_48, h.mixed_248,
    ← show FlagProfile.markedInvolutionCount = FlagProfile.pure {2} from rfl]
  exact correction_linear _ centralThree
    (sixBinary 2 []) (sixBinary 2 [1]) (threeBinary 3 []) (threeBinary 3 [1])
    (threeBinary 3 [2]) (threeBinary 3 [1,2])
    (fourMixed 1 []) (twoMixed 2 []) (twoMixed 2 [1]) (oneMixed 3 []) (oneMixed 3 [1])
    (oneMixed 3 [2]) (oneMixed 3 [1,2])


end NilpotentLoops.RoundFour
