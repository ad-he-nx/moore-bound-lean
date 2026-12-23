module

public import NilpotentLoops.ExceptionalRowsTransfer
public import NilpotentLoops.ReducedC4C3
public import NilpotentLoops.ReducedV4C3

/-! Link the exceptional evaluation to reduced family counts. -/

@[expose] public section

namespace NilpotentLoops.RoundFour

open Loop FixedSystem CatalogData

set_option maxRecDepth 10000
set_option maxHeartbeats 1400000

private theorem byCenter_four (xs ys zs ws : List (Nat × Nat)) (z : Nat) :
    byCenter (xs ++ ys ++ zs ++ ws) z =
    byCenter xs z + byCenter ys z + byCenter zs z + byCenter ws z := by
  rw [byCenter_append,byCenter_append,byCenter_append]

theorem exceptionalByCenter_split (z : Nat) :
    byCenter exceptionalTerms z =
      byCenter (order12C3C4.attach.map fun h => exceptionalTerm (.inl (.inl h))) z +
      byCenter (order12C3V4.attach.map fun h => exceptionalTerm (.inl (.inr h))) z +
      byCenter (order12C4C3.attach.map fun h => exceptionalTerm (.inr (.inl h))) z +
      byCenter (order12V4C3.attach.map fun h => exceptionalTerm (.inr (.inr h))) z :=
  byCenter_four _ _ _ _ z

private theorem sourceC3C4 (z : Nat) :
    byCenter (order12C3C4.attach.map fun h => exceptionalTerm (.inl (.inl h))) z =
      (order12C3C4.map (markedAtCenter z)).sum :=
  terms_byCenter order12C3C4 (fun h => exceptionalTerm (.inl (.inl h))) (fun h => exceptionalTerm_spec (.inl (.inl h))) z

private theorem coprimeC3C4 : (Nat.card (ZMod 3)).Coprime (Fintype.card (ZMod 4)) := by
  have hx : Fintype.card (ZMod 4) = 4 := by decide
  have ha : Nat.card (ZMod 3) = 3 := by simp
  rw [hx,ha]
  decide

private theorem normalizedC3C4 (z : Nat) :
    byCenter (familyWeights (Q := (cyc 4)) (A := (ZMod 3)) (PointLabels.zmod 3) (PointLabels.zmod 2) rfl (fun _ => true)) z =
      (order12C3C4.map (markedAtCenter z)).sum :=
  familyWeights_spec (Q := (cyc 4)) (A := (ZMod 3)) (PointLabels.zmod 3) (PointLabels.zmod 2) rfl (fun _ => true) (fun _ _ _ => rfl)
    coprimeC3C4.nsmul_right_bijective (by
      intro h _ f
      exact Cochain.preserves_prime_kernel f Nat.prime_three (by simp) (by simp)
        (by simp [Nat.card_prod,Nat.card_zmod]) (by simp [Nat.card_prod,Nat.card_zmod])) z

theorem checkC3C4
    (count : Cochain (cyc 4) (ZMod 3) → Nat)
    (hc : ∀ h, count h = exceptionalWeight ((PointLabels.zmod 3).prod (PointLabels.zmod 2) (k := 11) rfl)
      (normalizedAutList (PointLabels.zmod 3) (PointLabels.zmod 2) h)) (z : Nat) :
    byCenter (order12C3C4.attach.map fun h => exceptionalTerm (.inl (.inl h))) z =
      byCenter (checkedFamilyWeights (PointLabels.zmod 3) (PointLabels.zmod 2) (fun _ => true) count) z :=
  (sourceC3C4 z).trans <| (normalizedC3C4 z).symm.trans <|
    congrArg (fun rows : List (Nat × Nat) => byCenter rows z)
      (checkedFamilyWeights_eq (Q := (cyc 4)) (A := (ZMod 3)) (PointLabels.zmod 3) (PointLabels.zmod 2) rfl (fun _ => true) count hc).symm

private theorem sourceC3V4 (z : Nat) :
    byCenter (order12C3V4.attach.map fun h => exceptionalTerm (.inl (.inr h))) z =
      (order12C3V4.map (markedAtCenter z)).sum :=
  terms_byCenter order12C3V4 (fun h => exceptionalTerm (.inl (.inr h))) (fun h => exceptionalTerm_spec (.inl (.inr h))) z

private theorem coprimeC3V4 : (Nat.card (ZMod 3)).Coprime (Fintype.card (ZMod 2 × ZMod 2)) := by
  have hx : Fintype.card (ZMod 2 × ZMod 2) = 4 := by decide
  have ha : Nat.card (ZMod 3) = 3 := by simp
  rw [hx,ha]
  decide

private theorem normalizedC3V4 (z : Nat) :
    byCenter (familyWeights (Q := klein) (A := (ZMod 3)) PointLabels.v4 (PointLabels.zmod 2) rfl (fun _ => true)) z =
      (order12C3V4.map (markedAtCenter z)).sum :=
  familyWeights_spec (Q := klein) (A := (ZMod 3)) PointLabels.v4 (PointLabels.zmod 2) rfl (fun _ => true) (fun _ _ _ => rfl)
    coprimeC3V4.nsmul_right_bijective (by
      intro h _ f
      exact Cochain.preserves_prime_kernel f Nat.prime_three (by simp) (by simp)
        (by simp [Nat.card_prod,Nat.card_zmod]) (by simp [Nat.card_prod,Nat.card_zmod])) z

theorem checkC3V4
    (count : Cochain klein (ZMod 3) → Nat)
    (hc : ∀ h, count h = exceptionalWeight (PointLabels.v4.prod (PointLabels.zmod 2) (k := 11) rfl)
      (normalizedAutList PointLabels.v4 (PointLabels.zmod 2) h)) (z : Nat) :
    byCenter (order12C3V4.attach.map fun h => exceptionalTerm (.inl (.inr h))) z =
      byCenter (checkedFamilyWeights PointLabels.v4 (PointLabels.zmod 2) (fun _ => true) count) z :=
  (sourceC3V4 z).trans <| (normalizedC3V4 z).symm.trans <|
    congrArg (fun rows : List (Nat × Nat) => byCenter rows z)
      (checkedFamilyWeights_eq (Q := klein) (A := (ZMod 3)) PointLabels.v4 (PointLabels.zmod 2) rfl (fun _ => true) count hc).symm

private theorem sourceC4C3 (z : Nat) :
    byCenter (order12C4C3.attach.map fun h => exceptionalTerm (.inr (.inl h))) z =
      (order12C4C3.map (markedAtCenter z)).sum :=
  terms_byCenter order12C4C3 (fun h => exceptionalTerm (.inr (.inl h))) (fun h => exceptionalTerm_spec (.inr (.inl h))) z

private theorem coprimeC4C3 : (Nat.card (ZMod 4)).Coprime (Fintype.card (ZMod 3)) := by
  have hx : Fintype.card (ZMod 3) = 3 := by decide
  have ha : Nat.card (ZMod 4) = 4 := by simp
  rw [hx,ha]
  decide

private theorem normalizedC4C3 (z : Nat) :
    byCenter (familyWeights (Q := (cyc 3)) (A := (ZMod 4)) (PointLabels.zmod 2) (PointLabels.zmod 3) rfl Cochain.fullCenterIsKernel) z =
      (order12C4C3.map (markedAtCenter z)).sum :=
  familyWeights_spec (Q := (cyc 3)) (A := (ZMod 4)) (PointLabels.zmod 2) (PointLabels.zmod 3) rfl Cochain.fullCenterIsKernel Cochain.fullCenterIsKernel_stable
    coprimeC4C3.nsmul_right_bijective (by
      intro h hh f
      have hz := (Cochain.fullCenterIsKernel_iff h).mp hh
      exact Cochain.preserves_full_kernel f hz hz) z

theorem checkC4C3
    (count : Cochain (cyc 3) (ZMod 4) → Nat)
    (hc : ∀ h, count h = exceptionalWeight ((PointLabels.zmod 2).prod (PointLabels.zmod 3) (k := 11) rfl)
      (normalizedAutList (PointLabels.zmod 2) (PointLabels.zmod 3) h)) (z : Nat) :
    byCenter (order12C4C3.attach.map fun h => exceptionalTerm (.inr (.inl h))) z =
      byCenter (checkedFamilyWeights (PointLabels.zmod 2) (PointLabels.zmod 3) Cochain.fullCenterIsKernel count) z :=
  (sourceC4C3 z).trans <| (normalizedC4C3 z).symm.trans <|
    congrArg (fun rows : List (Nat × Nat) => byCenter rows z)
      (checkedFamilyWeights_eq (Q := (cyc 3)) (A := (ZMod 4)) (PointLabels.zmod 2) (PointLabels.zmod 3) rfl Cochain.fullCenterIsKernel count hc).symm

private theorem sourceV4C3 (z : Nat) :
    byCenter (order12V4C3.attach.map fun h => exceptionalTerm (.inr (.inr h))) z =
      (order12V4C3.map (markedAtCenter z)).sum :=
  terms_byCenter order12V4C3 (fun h => exceptionalTerm (.inr (.inr h))) (fun h => exceptionalTerm_spec (.inr (.inr h))) z

private theorem coprimeV4C3 : (Nat.card (ZMod 2 × ZMod 2)).Coprime (Fintype.card (ZMod 3)) := by
  have hx : Fintype.card (ZMod 3) = 3 := by decide
  have ha : Nat.card (ZMod 2 × ZMod 2) = 4 := by simp
  rw [hx,ha]
  decide

private theorem normalizedV4C3 (z : Nat) :
    byCenter (familyWeights (Q := (cyc 3)) (A := (ZMod 2 × ZMod 2)) (PointLabels.zmod 2) PointLabels.v4 rfl Cochain.fullCenterIsKernel) z =
      (order12V4C3.map (markedAtCenter z)).sum :=
  familyWeights_spec (Q := (cyc 3)) (A := (ZMod 2 × ZMod 2)) (PointLabels.zmod 2) PointLabels.v4 rfl Cochain.fullCenterIsKernel Cochain.fullCenterIsKernel_stable
    coprimeV4C3.nsmul_right_bijective (by
      intro h hh f
      have hz := (Cochain.fullCenterIsKernel_iff h).mp hh
      exact Cochain.preserves_full_kernel f hz hz) z

theorem checkV4C3
    (count : Cochain (cyc 3) (ZMod 2 × ZMod 2) → Nat)
    (hc : ∀ h, count h = exceptionalWeight ((PointLabels.zmod 2).prod PointLabels.v4 (k := 11) rfl)
      (normalizedAutList (PointLabels.zmod 2) PointLabels.v4 h)) (z : Nat) :
    byCenter (order12V4C3.attach.map fun h => exceptionalTerm (.inr (.inr h))) z =
      byCenter (checkedFamilyWeights (PointLabels.zmod 2) PointLabels.v4 Cochain.fullCenterIsKernel count) z :=
  (sourceV4C3 z).trans <| (normalizedV4C3 z).symm.trans <|
    congrArg (fun rows : List (Nat × Nat) => byCenter rows z)
      (checkedFamilyWeights_eq (Q := (cyc 3)) (A := (ZMod 2 × ZMod 2)) (PointLabels.zmod 2) PointLabels.v4 rfl Cochain.fullCenterIsKernel count hc).symm

end NilpotentLoops.RoundFour
