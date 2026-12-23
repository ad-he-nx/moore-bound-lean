module

public import NilpotentLoops.PureFlagCensus
public import NilpotentLoops.ThreeMarkCensus

/-! Mixed flags add the unique central subgroup of order three to a pure flag. -/

@[expose] public section

namespace NilpotentLoops.FlagProfile

open FixedSystem
open scoped BigOperators

abbrev MixedKernel (s : Shape) := Kernel 2 s.rank × Kernel 3 1
abbrev MixedAllowed (s : Shape) :=
  productKernel (flagGroup s.rank s.ranks) (⊤ : Allowed (Kernel 3 1))

variable {X : Type} (L : Loop X) (s : Shape)

noncomputable def restrictTwo (f : KernelFrame L (MixedKernel s)) : KernelFrame L (Kernel 2 s.rank) :=
  ⟨f.hom.comp (AddMonoidHom.inl _ _), fun x y h =>
    congrArg Prod.fst (f.injective (show f.hom (x,0) = f.hom (y,0) from h))⟩

noncomputable def restrictThree (f : KernelFrame L (MixedKernel s)) : KernelFrame L (Kernel 3 1) :=
  ⟨f.hom.comp (AddMonoidHom.inr _ _), fun x y h =>
    congrArg Prod.snd (f.injective (show f.hom (0,x) = f.hom (0,y) from h))⟩

theorem restrictThree_card (f : KernelFrame L (MixedKernel s)) :
    Nat.card (restrictThree L s f).hom.range = 3 :=
  (KernelFrame.range_card _).trans RoundFour.card_threeKernel

theorem kernel_two_torsion (x : Kernel 2 s.rank) : 2 • x = 0 :=
  funext (fun i => (by decide : ∀ v : ZMod 2, 2 • v = 0) (x i))

theorem kernel_three_torsion (x : Kernel 3 1) : 3 • x = 0 :=
  funext (fun i => (by decide : ∀ v : ZMod 3, 3 • v = 0) (x i))

noncomputable def joinFrames (f : KernelFrame L (Kernel 2 s.rank)) (g : KernelFrame L (Kernel 3 1)) :
    KernelFrame L (MixedKernel s) := by
  refine ⟨f.hom.coprod g.hom,?_⟩
  rintro ⟨x,y⟩ ⟨u,v⟩ h
  change f.hom x + g.hom y = f.hom u + g.hom v at h
  have hh : f.hom (x-u) = g.hom (v-y) := by
    rw [map_sub,map_sub]
    calc
      f.hom x - f.hom u = (f.hom x + g.hom y) - (f.hom u + g.hom y) := by abel
      _ = (f.hom u + g.hom v) - (f.hom u + g.hom y) := by rw [h]
      _ = g.hom v - g.hom y := by abel
  have h₂ : 2 • f.hom (x-u) = 0 := by rw [← map_nsmul,kernel_two_torsion s,map_zero]
  have h₃ : 3 • f.hom (x-u) = 0 := by rw [hh,← map_nsmul,kernel_three_torsion,map_zero]
  have hz : f.hom (x-u) = 0 := by
    have he : 3 • f.hom (x-u) = 2 • f.hom (x-u) + f.hom (x-u) := succ_nsmul _ _
    rw [h₃,h₂,zero_add] at he
    exact he.symm
  apply Prod.ext
  · exact sub_eq_zero.mp (f.injective (hz.trans (map_zero f.hom).symm))
  · exact (sub_eq_zero.mp (g.injective (hh.symm.trans (hz.trans (map_zero g.hom).symm)))).symm

theorem exists_threeFrame (h : L.HasThreeMark) : Nonempty (KernelFrame L (Kernel 3 1)) := by
  obtain ⟨H,hH⟩ := h
  have : Finite H := Nat.finite_of_card_ne_zero (by rw [hH]; decide)
  obtain ⟨e⟩ := (Loop.ofAddGroup H).card_three_iso hH
  let a := RoundFour.evalOnlyCoordinate.trans e.toAddEquiv.symm
  exact ⟨⟨H.subtype.comp a.toAddMonoidHom, Subtype.val_injective.comp a.injective⟩⟩

theorem join_restrictTwo (f : KernelFrame L (Kernel 2 s.rank)) (g : KernelFrame L (Kernel 3 1)) :
    restrictTwo L s (joinFrames L s f g) = f := by
  have he : (restrictTwo L s (joinFrames L s f g)).hom = f.hom := by
    apply AddMonoidHom.ext
    intro x
    change f.hom x + g.hom 0 = f.hom x
    rw [map_zero,add_zero]
  have ext (p q : KernelFrame L (Kernel 2 s.rank)) (h : p.hom = q.hom) : p = q := by
    rcases p with ⟨_,_⟩
    rcases q with ⟨_,_⟩
    cases h
    rfl
  exact ext _ _ he

theorem mixed_frame_match [Finite X] (hX : Nat.card X = 24)
    (f g : KernelFrame L (MixedKernel s)) :
    KernelFrame.Matched (MixedAllowed s) f g ↔
      KernelFrame.Matched (flagGroup s.rank s.ranks) (restrictTwo L s f) (restrictTwo L s g) := by
  constructor
  · rintro ⟨e,⟨_,⟨⟨b,c⟩,rfl⟩⟩,h⟩
    refine ⟨e,b,fun x => ?_⟩
    have hh := h (x,0)
    change e (f.hom (x,0)).val =
      (g.hom ((Multiplicative.toAdd b.val) x,(Multiplicative.toAdd c.val) 0)).val at hh
    rw [map_zero] at hh
    exact hh
  · rintro ⟨e,b,h⟩
    let p := (restrictThree L s f).map e
    let q := restrictThree L s g
    have hP : Nat.card p.hom.range = 3 := (KernelFrame.range_card _).trans RoundFour.card_threeKernel
    have hQ : Nat.card q.hom.range = 3 := restrictThree_card L s g
    have hPQ := L.central_three_unique_order24 hX hP hQ
    let congr : p.hom.range ≃+ q.hom.range :=
      { toFun := fun x => ⟨x.val,hPQ ▸ x.property⟩
        invFun := fun x => ⟨x.val,hPQ.symm ▸ x.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl }
    let c := p.frameEquiv.trans (congr.trans q.frameEquiv.symm)
    have hc (y : Kernel 3 1) : e (f.hom (0,y)).val = (g.hom (0,c y)).val := by
      have he := congrArg Subtype.val (q.frameEquiv.apply_symm_apply (congr (p.frameEquiv y)))
      exact congrArg Subtype.val he.symm
    let z : flagGroup s.rank s.ranks × (⊤ : Allowed (Kernel 3 1)) :=
      (b,⟨Multiplicative.ofAdd c,Subgroup.mem_top _⟩)
    refine ⟨e,⟨productKernelHom _ _ z,⟨z,rfl⟩⟩,?_⟩
    rintro ⟨x,y⟩
    let β := Multiplicative.toAdd b.val
    change e (f.hom (x,y)).val = (g.hom (β x,c y)).val
    have h₁ : (x,y) = (x,0) + (0,y) := Prod.ext (add_zero _).symm (zero_add _).symm
    have h₂ : (β x,c y) = (β x,0) + (0,c y) := Prod.ext (add_zero _).symm (zero_add _).symm
    rw [h₁,h₂,map_add,map_add]
    change e (L.mul (f.hom (x,0)).val (f.hom (0,y)).val) =
      L.mul (g.hom (β x,0)).val (g.hom (0,c y)).val
    rw [e.map_mul,hc]
    exact congrArg (fun t => L.mul t (g.hom (0,c y)).val) (h x)

end NilpotentLoops.FlagProfile

namespace NilpotentLoops.FlagProfile

open FixedSystem
open scoped BigOperators

variable {X : Type} (L : Loop X) (s : Shape)

abbrev MixedProfile := {_q : ProfileClasses L s // L.HasThreeMark}

noncomputable def mixedFlagClassOf (f : KernelFrame L (MixedKernel s)) :
    MixedProfile L s :=
  ⟨flagClassOf L s (restrictTwo L s f),
    ⟨(restrictThree L s f).hom.range, restrictThree_card L s f⟩⟩

theorem mixedFlagClassOf_eq_iff [Finite X] (hX : Nat.card X = 24)
    (f g : KernelFrame L (MixedKernel s)) :
    mixedFlagClassOf L s f = mixedFlagClassOf L s g ↔ KernelFrame.Matched (MixedAllowed s) f g := by
  rw [mixed_frame_match L s hX, ← flagClassOf_eq_iff]
  exact Subtype.ext_iff

noncomputable def localMixedFlagEquiv [Finite X] (hX : Nat.card X = 24) :
    KernelFrame.LocalClasses (MixedAllowed s) L ≃ MixedProfile L s := by
  let f : KernelFrame.LocalClasses (MixedAllowed s) L → MixedProfile L s :=
    Quotient.lift (mixedFlagClassOf L s)
      (fun p q h => (mixedFlagClassOf_eq_iff L s hX p q).mpr h)
  apply Equiv.ofBijective f
  refine ⟨?_,?_⟩
  · intro a b
    exact Quotient.inductionOn₂ a b fun p q h =>
      Quotient.sound ((mixedFlagClassOf_eq_iff L s hX p q).mp h)
  · rintro ⟨⟨q,hq⟩,h₃⟩
    induction q using Quotient.inductionOn
    rename_i c
    obtain ⟨x,hx⟩ := exists_fromFrame L s c hq
    obtain ⟨y⟩ := exists_threeFrame L h₃
    refine ⟨Quotient.mk _ (joinFrames L s x y), Subtype.ext (Subtype.ext ?_)⟩
    change Quotient.mk _ (fromFrame L s (restrictTwo L s (joinFrames L s x y))) = Quotient.mk _ c
    rw [join_restrictTwo,hx]

theorem coefficient_mixed_eq [Finite X] [Decidable L.HasThreeMark] (P : Shape) :
    (if L.HasThreeMark then coefficient L P.orders else 0) =
      (Nat.card (MixedProfile L P) : Int) := by
  classical
  by_cases h : L.HasThreeMark
  · rw [ite_eq_left h, coefficient_eq_card,
      Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ : ProfileClasses L P => h))]
  · rw [ite_eq_right h]
    have : IsEmpty (MixedProfile L P) := ⟨fun q => h q.2⟩
    simp

theorem mixed_eq_frames (s : Shape) :
    mixed s.orders = (Nat.card (KernelFrame.Classes (MixedAllowed s) 24) : Int) := by
  classical
  let e := KernelFrame.localEquiv (MixedAllowed s) (n := 24)
  let f := Equiv.sigmaCongrRight (fun q : UnmarkedClasses 24 =>
    localMixedFlagEquiv (representative q) s (Nat.card_fin 24))
  rw [← Nat.card_congr (f.symm.trans e), Nat.card_sigma]
  simp only [mixed, coefficient_mixed_eq, Nat.cast_sum]

end NilpotentLoops.FlagProfile

namespace NilpotentLoops.RoundFour

open Loop FixedSystem FlagProfile
open scoped BigOperators

def oneBase (_ : Fin 1) : Representative 1 :=
  ⟨Fin 1, triv, Nat.card_fin _, inferInstance, ⟨0,fun x y => Subsingleton.elim x y⟩⟩

def twoBase (_ : Fin 1) : Representative 2 :=
  ⟨ZMod 2, cyc 2, Nat.card_zmod _, inferInstance, cyc_nilpotent 2⟩

theorem fourBase_distinct (i j : Fin 2)
    (h : Nonempty (Iso (orderFourRep i).law (orderFourRep j).law)) : i = j := by
  fin_cases i <;> fin_cases j
  · rfl
  · exact (no_iso_cyclic4_klein h).elim
  · exact (no_iso_cyclic4_klein (by obtain ⟨e⟩ := h; exact ⟨e.symm⟩)).elim
  · rfl

theorem fourBase_covers {X : Type} [Finite X] (Q : Loop X) (hQ : Nat.card X = 4)
    (hn : Q.CentrallyNilpotent) : ∃ i : Fin 2, Nonempty (Iso Q (orderFourRep i).law) := by
  rcases Q.order_four_iso hQ hn with h | h
  · exact ⟨0,h⟩
  · exact ⟨1,h⟩

theorem mixed_kernel_card (s : Shape) : Nat.card (MixedKernel s) = 2 ^ s.rank * 3 := by
  rw [Nat.card_prod, binary_kernel_card, card_threeKernel]

theorem mixed_small (s : Shape) (hs : s.rank = 1) :
    mixed s.orders = (fourMixed 1 s.ranks : Int) := by
  have hn : 4 * Nat.card (MixedKernel s) = 24 := by simp [hs]
  have hp : 0 < Nat.card (MixedKernel s) := by simp [hs]
  rw [mixed_eq_frames, KernelFrame.family_card _ orderFourRep inferInstance hn fourBase_distinct
    (fun f => fourBase_covers _ (KernelFrame.quotient_card hp hn f) (KernelFrame.quotient_nilpotent f))]
  have H : (∑ i : Fin 2, Nat.card (Cochain.MarkedClasses (Q := (orderFourRep i).law)
      (MixedAllowed s))) = fourMixed 1 s.ranks := by
    rw [Fin.sum_univ_two]
    unfold MixedAllowed
    rw [hs]
    exact congrArg₂ (· + ·)
      (mixedCount_eq_card (Q := cyc 4) (PointLabels.zmod 3)
        (AutEnumeration.literal (cyc 4) (PointLabels.zmod 3)) 1 s.ranks).symm
      (mixedCount_eq_card (Q := klein) PointLabels.v4
        (AutEnumeration.literal klein PointLabels.v4) 1 s.ranks).symm
  rw [H]

theorem mixed_middle (s : Shape) (hs : s.rank = 2) :
    mixed s.orders = (twoMixed 2 s.ranks : Int) := by
  have hn : 2 * Nat.card (MixedKernel s) = 24 := by simp [hs]
  have hp : 0 < Nat.card (MixedKernel s) := by simp [hs]
  rw [mixed_eq_frames, KernelFrame.family_card _ twoBase inferInstance hn
    (fun _ _ _ => Subsingleton.elim _ _)
    (fun f => ⟨0, Loop.card_two_iso _ (KernelFrame.quotient_card hp hn f)⟩)]
  have H : (∑ i : Fin 1, Nat.card (Cochain.MarkedClasses (Q := (twoBase i).law)
      (MixedAllowed s))) = twoMixed 2 s.ranks := by
    rw [Fin.sum_univ_one]
    unfold MixedAllowed
    rw [hs]
    let l := PointLabels.zmod 1
    exact (mixedCount_eq_card (Q := cyc 2) l (AutEnumeration.literal (cyc 2) l) 2 s.ranks).symm
  rw [H]

theorem mixed_large (s : Shape) (hs : s.rank = 3) :
    mixed s.orders = (oneMixed 3 s.ranks : Int) := by
  have hn : 1 * Nat.card (MixedKernel s) = 24 := by simp [hs]
  have hp : 0 < Nat.card (MixedKernel s) := by simp [hs]
  rw [mixed_eq_frames, KernelFrame.family_card _ oneBase inferInstance hn
    (fun _ _ _ => Subsingleton.elim _ _)
    (fun f => ⟨0, Loop.card_one_iso _ (KernelFrame.quotient_card hp hn f)⟩)]
  have H : (∑ i : Fin 1, Nat.card (Cochain.MarkedClasses (Q := (oneBase i).law)
      (MixedAllowed s))) = oneMixed 3 s.ranks := by
    rw [Fin.sum_univ_one]
    unfold MixedAllowed
    rw [hs]
    let l : PointLabels triv.one 0 := ⟨Equiv.refl _, rfl⟩
    exact (mixedCount_eq_card (Q := triv) l (AutEnumeration.literal triv l) 3 s.ranks).symm
  rw [H]

end NilpotentLoops.RoundFour
