module

public import NilpotentLoops.RoundFourEval
public import NilpotentLoops.GeometricFlags
public import NilpotentLoops.SmallCounts

/-! The pure flag census by extending the complete order-six and order-three catalogues. -/

@[expose] public section

namespace NilpotentLoops

open scoped BigOperators

namespace KernelFrame

variable {A : Type} [AddCommGroup A]

theorem range_card (f : KernelFrame L A) : Nat.card f.hom.range = Nat.card A :=
  (Nat.card_congr f.frameEquiv.toEquiv).symm

theorem quotient_card {m : Nat} (hA : 0 < Nat.card A) (hn : m * Nat.card A = 24)
    (f : Tables 24 A) : Nat.card (Congruence.centralOrbit f.2.hom.range).Carrier = m := by
  have hm := f.1.1.1.card_central_quotient f.2.hom.range
  rw [Nat.card_fin, range_card f.2] at hm
  exact Nat.eq_of_mul_eq_mul_right hA (hm.symm.trans hn.symm)

theorem quotient_nilpotent (f : Tables 24 A) :
    (Congruence.centralOrbit f.2.hom.range).quotient.CentrallyNilpotent :=
  (f.1.1.1.nilpotent_central_quotient_iff f.2.hom.range).mpr f.1.2

theorem family_card {ι : Type} [Fintype ι] {n m : Nat} [NeZero n]
    (B : FixedSystem.Allowed A) (bases : ι → Representative m)
    (hA : Finite A) (hn : m * Nat.card A = n)
    (hd : ∀ i j, Nonempty (Iso (bases i).law (bases j).law) → i = j)
    (hc : ∀ f : Tables n A, ∃ i, Nonempty (Iso (Congruence.centralOrbit f.2.hom.range).quotient
      (bases i).law)) :
    Nat.card (Classes B n) = ∑ i : ι, Nat.card (Cochain.MarkedClasses (Q := (bases i).law) B) := by
  have (i : ι) : Finite (Cochain.MarkedClasses (Q := (bases i).law) B) := by
    let _ := hA
    let _ := (bases i).finite
    have : Finite (Cochain (bases i).law A) := Finite.of_injective Cochain.eval
      (fun _ _ he => Cochain.ext _ _ (fun x y => congrFun (congrFun he x) y))
    infer_instance
  rw [← Nat.card_congr (Family.equiv B bases hA hn hd hc), Nat.card_sigma]

end KernelFrame

namespace RoundFour

open Loop FixedSystem FlagProfile

def sixLaw (i : Fin 3) : Loop (Fin 6) :=
  Fin.cases (cyc 6) (Fin.cases k2 (fun _ => k3)) i

theorem sixLaw_nilpotent (i : Fin 3) : (sixLaw i).CentrallyNilpotent := by
  fin_cases i
  · exact cyc_nilpotent 6
  · exact orderSixK2.nilpotent_iff.mp (orderSixRep (orderSixIndex 0)).nilpotent
  · exact orderSixK3.nilpotent_iff.mp (orderSixRep (orderSixIndex 1)).nilpotent

def sixBase (i : Fin 3) : Representative 6 :=
  ⟨Fin 6, sixLaw i, Nat.card_fin _, inferInstance, sixLaw_nilpotent i⟩

def threeBase (_ : Fin 1) : Representative 3 :=
  ⟨ZMod 3, cyc 3, Nat.card_zmod _, inferInstance, cyc_nilpotent 3⟩

theorem sixBase_distinct (i j : Fin 3) (h : Nonempty (Iso (sixBase i).law (sixBase j).law)) :
    i = j := by
  obtain ⟨h23,h26,h36⟩ := orderSix_three_distinct
  fin_cases i <;> fin_cases j
  · rfl
  · exact (h26 (by obtain ⟨e⟩ := h; exact ⟨e.symm⟩)).elim
  · exact (h36 (by obtain ⟨e⟩ := h; exact ⟨e.symm⟩)).elim
  · exact (h26 h).elim
  · rfl
  · exact (h23 h).elim
  · exact (h36 h).elim
  · exact (h23 (by obtain ⟨e⟩ := h; exact ⟨e.symm⟩)).elim
  · rfl

theorem sixBase_covers {X : Type} [Finite X] (Q : Loop X) (hQ : Nat.card X = 6)
    (hn : Q.CentrallyNilpotent) : ∃ i : Fin 3, Nonempty (Iso Q (sixBase i).law) := by
  rcases orderSix_bases Q hQ hn with h | h | h
  · exact ⟨0,h⟩
  · exact ⟨1,h⟩
  · exact ⟨2,h⟩

theorem binary_kernel_card (r : Nat) : Nat.card (Kernel 2 r) = 2 ^ r := by
  rw [Nat.card_fun, Nat.card_fin, Nat.card_zmod]

theorem pure_small (s : Shape) (hs : s.rank = 2) :
    pure s.orders = (sixBinary 2 s.ranks : Int) := by
  have hn : 6 * Nat.card (Kernel 2 s.rank) = 24 := by simp [hs]
  have hp : 0 < Nat.card (Kernel 2 s.rank) := by simp [hs]
  rw [pure_eq_frames, KernelFrame.family_card _ sixBase inferInstance hn sixBase_distinct
    (fun f => sixBase_covers _ (KernelFrame.quotient_card hp hn f) (KernelFrame.quotient_nilpotent f))]
  have H : (∑ i : Fin 3, Nat.card (Cochain.MarkedClasses (Q := (sixBase i).law)
      (flagGroup s.rank s.ranks))) = sixBinary 2 s.ranks := by
    rw [Fin.sum_univ_three, hs]
    let l := PointLabels.zmod 5
    exact congrArg₂ (· + ·)
      (congrArg₂ (· + ·)
        (binaryCount_eq_card (Q := cyc 6) l (AutEnumeration.literal (cyc 6) l) 2 s.ranks).symm
        (binaryCount_eq_card (Q := k2) l (AutEnumeration.literal k2 l) 2 s.ranks).symm)
      (binaryCount_eq_card (Q := k3) l (AutEnumeration.literal k3 l) 2 s.ranks).symm
  rw [H]

theorem pure_large (s : Shape) (hs : s.rank = 3) :
    pure s.orders = (threeBinary 3 s.ranks : Int) := by
  have hn : 3 * Nat.card (Kernel 2 s.rank) = 24 := by simp [hs]
  have hp : 0 < Nat.card (Kernel 2 s.rank) := by simp [hs]
  rw [pure_eq_frames, KernelFrame.family_card _ threeBase inferInstance hn
    (fun _ _ _ => Subsingleton.elim _ _)
    (fun f => ⟨0, Loop.card_three_iso _ (KernelFrame.quotient_card hp hn f)⟩)]
  have H : (∑ i : Fin 1, Nat.card (Cochain.MarkedClasses (Q := (threeBase i).law)
      (flagGroup s.rank s.ranks))) = threeBinary 3 s.ranks := by
    rw [Fin.sum_univ_one, hs]
    let l := PointLabels.zmod 2
    exact (binaryCount_eq_card (Q := cyc 3) l (AutEnumeration.literal (cyc 3) l) 3 s.ranks).symm
  rw [H]

end RoundFour
end NilpotentLoops
