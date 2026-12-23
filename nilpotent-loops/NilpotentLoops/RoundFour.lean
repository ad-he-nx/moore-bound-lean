module

public import NilpotentLoops.RoundFourBridge
public import NilpotentLoops.RoundFourValues
public import NilpotentLoops.MixedFlagCensus
public import NilpotentLoops.ExceptionalBurnside

@[expose] public section

namespace NilpotentLoops.RoundFour

open FlagProfile

private def shape₂ : Shape := ⟨1,[],by decide,by decide⟩
private def shape₄ : Shape := ⟨2,[],by decide,by decide⟩
private def shape₂₄ : Shape := ⟨2,[1],by decide,by decide⟩
private def shape₈ : Shape := ⟨3,[],by decide,by decide⟩
private def shape₂₈ : Shape := ⟨3,[1],by decide,by decide⟩
private def shape₄₈ : Shape := ⟨3,[2],by decide,by decide⟩
private def shape₂₄₈ : Shape := ⟨3,[1,2],by decide,by decide⟩

theorem flagIdentification : FlagIdentification where
  pure_4 := by
    simpa only [show shape₄.orders = {4} by decide,
      show shape₄.ranks = [] from rfl] using pure_small shape₄ rfl
  pure_24 := by
    simpa only [show shape₂₄.orders = {2,4} by decide,
      show shape₂₄.ranks = [1] from rfl] using pure_small shape₂₄ rfl
  pure_8 := by
    simpa only [show shape₈.orders = {8} by decide,
      show shape₈.ranks = [] from rfl] using pure_large shape₈ rfl
  pure_28 := by
    simpa only [show shape₂₈.orders = {2,8} by decide,
      show shape₂₈.ranks = [1] from rfl] using pure_large shape₂₈ rfl
  pure_48 := by
    simpa only [show shape₄₈.orders = {4,8} by decide,
      show shape₄₈.ranks = [2] from rfl] using pure_large shape₄₈ rfl
  pure_248 := by
    simpa only [show shape₂₄₈.orders = {2,4,8} by decide,
      show shape₂₄₈.ranks = [1,2] from rfl] using pure_large shape₂₄₈ rfl
  mixed_2 := by
    simpa only [show shape₂.orders = {2} by decide,
      show shape₂.ranks = [] from rfl] using mixed_small shape₂ rfl
  mixed_4 := by
    simpa only [show shape₄.orders = {4} by decide,
      show shape₄.ranks = [] from rfl] using mixed_middle shape₄ rfl
  mixed_24 := by
    simpa only [show shape₂₄.orders = {2,4} by decide,
      show shape₂₄.ranks = [1] from rfl] using mixed_middle shape₂₄ rfl
  mixed_8 := by
    simpa only [show shape₈.orders = {8} by decide,
      show shape₈.ranks = [] from rfl] using mixed_large shape₈ rfl
  mixed_28 := by
    simpa only [show shape₂₈.orders = {2,8} by decide,
      show shape₂₈.ranks = [1] from rfl] using mixed_large shape₂₈ rfl
  mixed_48 := by
    simpa only [show shape₄₈.orders = {4,8} by decide,
      show shape₄₈.ranks = [2] from rfl] using mixed_large shape₄₈ rfl
  mixed_248 := by
    simpa only [show shape₂₄₈.orders = {2,4,8} by decide,
      show shape₂₄₈.ranks = [1,2] from rfl] using mixed_large shape₂₄₈ rfl

/-- The ordinary order-24 count is the marked involution count plus the
verified signed correction. -/
theorem order24_from_markedInvolutionCount :
    (nilpotentClassCount 24 : Int) = markedInvolutionCount + 2318640492818270416126 := by
  rw [unmark_with_correction flagIdentification, correction_value]

end NilpotentLoops.RoundFour
