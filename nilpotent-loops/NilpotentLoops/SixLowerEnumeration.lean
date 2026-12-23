module

public import NilpotentLoops.SixLowerReduction
public import NilpotentLoops.TowerBaseCards

/-! The two order-six bases have the indicated two bottom automorphisms.
The full lower relabeling list is a product with the normalized shifts. -/

@[expose] public section

namespace NilpotentLoops.RoundFive

open Tower FixedSystem Loop RoundFour

private def autoCode {n : Nat} {Q : Loop (Fin n)} (f : Iso Q Q) : Vector (Fin n) n :=
  Vector.ofFn f

private theorem code_inj {n : Nat} {Q : Loop (Fin n)} : Function.Injective (autoCode (Q := Q)) := by
  intro p q he
  apply Relabel.iso_ext
  intro z
  have hk (a : Iso Q Q) : (autoCode a)[z.val]'z.isLt = a z := by
    simp [autoCode]
  exact (hk p).symm.trans ((congrArg (fun t : Vector (Fin n) n => t[z.val]'z.isLt) he).trans (hk q))

theorem cycSixAutos : (cyc 6).isoList (cyc 6) (baseLabels 0) = [Iso.refl _,cycSixInversion] := by
  apply List.map_injective_iff.mpr code_inj
  decide +kernel

theorem k3Autos : k3.isoList k3 (baseLabels 2) = [Iso.refl _,k3Inversion] := by
  apply List.map_injective_iff.mpr code_inj
  decide +kernel

private theorem bitAutos : (ofAddGroup Bit).isoList (ofAddGroup Bit) (PointLabels.zmod 1) = [Iso.refl _] := by
  apply List.map_injective_iff.mpr code_inj
  decide +kernel

theorem lowerList (i : Fin 3) : (lowerLabels (baseLabels i)).values =
    ((sixLaw i).isoList (sixLaw i) (baseLabels i)).flatMap fun a =>
      (List.finRange 32).map (sixRelabel a (baseLabels i)) := by
  simp only [lowerLabels, Relabel.enum,bitAutos,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  rfl

theorem sixHomCard (i : Fin 3) : Nat.card (BitHom (sixLaw i)) =
    (((Enumeration.fin 64).map (digits 2 6).symm).values.filter
      (fun s => @decide _ (bitHomDecidable (Q := sixLaw i) s))).length :=
  bitHom_card_filter _ ((Enumeration.fin 64).map (digits 2 6).symm).nodup
    ((Enumeration.fin 64).map (digits 2 6).symm).complete

instance lowerSymmetricDec (i : Fin 3) (r : Relabel.All (sixLaw i) Bit) :
    Decidable (LowerSymmetric r) := inferInstanceAs (Decidable (∀ x y, lowerRhs r (r.p x) (r.p y) = lowerRhs r x y))

end NilpotentLoops.RoundFive
