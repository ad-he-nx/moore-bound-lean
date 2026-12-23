module

public import NilpotentLoops.Exceptional
public meta import NilpotentLoops.CatalogData
public meta import NilpotentLoops.Computation
public meta import Mathlib.Data.ZMod.Defs

/-! Finite evaluations for the four exceptional order-twelve catalogues. -/

@[expose] public section

namespace NilpotentLoops

open Loop CatalogData

theorem order12C3C4_length : order12C3C4.length = 196 := by native_decide
theorem order12C3V4_length : order12C3V4.length = 76 := by native_decide
theorem order12C4C3_length : order12C4C3.length = 6 := by native_decide
theorem order12V4C3_length : order12V4C3.length = 3 := by native_decide

theorem order12C3C4_center_rows :
    (order12C3C4.filter (fun h => h.extension.centerSize == 3)).length = 195 ∧
    (order12C3C4.filter (fun h => h.extension.centerSize == 12)).length = 1 := by
  native_decide

theorem order12C3V4_center_rows :
    (order12C3V4.filter (fun h => h.extension.centerSize == 3)).length = 75 ∧
    (order12C3V4.filter (fun h => h.extension.centerSize == 12)).length = 1 := by
  native_decide

theorem exceptionalClassCount : Nat.card ExceptionalClasses = 281 := by
  have h₁ : Nat.card (Member order12C3C4) = 196 :=
    (card_member_of_orbit_pairwise (Cochain.catalogue_spec (Q := cyc 4) (A := ZMod 3)
      (PointLabels.zmod 3) (PointLabels.zmod 2) (fun _ => true)).2.1).trans order12C3C4_length
  have h₂ : Nat.card (Member order12C3V4) = 76 :=
    (card_member_of_orbit_pairwise (Cochain.catalogue_spec (Q := klein) (A := ZMod 3)
      PointLabels.v4 (PointLabels.zmod 2) (fun _ => true)).2.1).trans order12C3V4_length
  have h₃ : Nat.card (Member order12C4C3) = 6 :=
    (card_member_of_orbit_pairwise (Cochain.catalogue_spec (Q := cyc 3) (A := ZMod 4)
      (PointLabels.zmod 2) (PointLabels.zmod 3) Cochain.fullCenterIsKernel).2.1).trans order12C4C3_length
  have h₄ : Nat.card (Member order12V4C3) = 3 :=
    (card_member_of_orbit_pairwise (Cochain.catalogue_spec (Q := cyc 3) (A := ZMod 2 × ZMod 2)
      (PointLabels.zmod 2) PointLabels.v4 Cochain.fullCenterIsKernel).2.1).trans order12V4C3_length
  rw [← Nat.card_congr exceptionalEquiv, ExceptionalIndex, Nat.card_sum, Nat.card_sum,
    Nat.card_sum, h₁, h₂, h₃, h₄]

end NilpotentLoops
