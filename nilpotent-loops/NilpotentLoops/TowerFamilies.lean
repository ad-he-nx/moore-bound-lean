module

public import NilpotentLoops.Tower

/-! The three tower families are precisely the marked classes with
center of order two in their order-twelve quotient. -/

@[expose] public section

namespace NilpotentLoops

namespace Cochain

variable {X : Type} {Q : Loop X} {A : Type} [AddCommGroup A]

noncomputable def quotientKernelIso (h : Cochain Q A) :
    Iso (Congruence.centralOrbit h.kernelSubgroup).quotient Q := by
  let C := Congruence.centralOrbit h.kernelSubgroup
  have hrel (x y : X × A) : C.r x y ↔ x.1 = y.1 := by
    rw [Congruence.centralOrbit_rel]
    constructor
    · rintro ⟨z,hz,he⟩
      have hf := (h.in_kernelSubgroup_iff z).mp hz
      have hh := congrArg Prod.fst he
      change Q.mul z.1.1 x.1 = y.1 at hh
      rwa [hf, Q.one_mul] at hh
    · intro he
      refine ⟨h.kernelHom (y.2 - x.2), ⟨_,rfl⟩, ?_⟩
      change (Q.mul Q.one x.1, (y.2 - x.2) + x.2 + h.eval Q.one x.1) = y
      rw [Q.one_mul, h.eval_one_left, add_zero, sub_add_cancel, he, Prod.eta]
  let f : C.Carrier → X := Quotient.lift Prod.fst (fun x y hx => (hrel x y).mp hx)
  let e : C.Carrier ≃ X :=
    ⟨f, fun x => C.classOf (x,0),
      fun y => Quotient.inductionOn y (fun x => C.mk_eq_mk.mpr ((hrel _ _).mpr rfl)),
      fun _ => rfl⟩
  refine ⟨e, rfl, ?_⟩
  intro x y
  obtain ⟨x,rfl⟩ := C.mk_surjective x
  obtain ⟨y,rfl⟩ := C.mk_surjective y
  rfl

end Cochain

namespace KernelFrame

open FixedSystem

variable {A : Type} [AddCommGroup A] {X Y : Type} {L : Loop X} {K : Loop Y}

theorem matched_quotient (B : Allowed A) {f : KernelFrame L A} {g : KernelFrame K A}
    (h : Matched B f g) :
    Nonempty (Iso (Congruence.centralOrbit f.hom.range).quotient
      (Congruence.centralOrbit g.hom.range).quotient) :=
  canonical_base B <| matched_trans B (recovered_matched B f (Iso.refl _)) <|
    matched_trans B h (matched_symm B (recovered_matched B g (Iso.refl _)))

end KernelFrame

namespace Tower

open FixedSystem Function RoundFour

abbrev BinaryMarked := KernelFrame.Classes (⊤ : Allowed Bit) 24

def IsCenterTwo (f : KernelFrame.Tables 24 Bit) : Prop :=
  Nat.card (Congruence.centralOrbit f.2.hom.range).quotient.Center = 2

def centerTwo : BinaryMarked → Prop :=
  Quotient.lift IsCenterTwo (fun f g he => by
    obtain ⟨e⟩ := KernelFrame.matched_quotient (⊤ : Allowed Bit) he
    exact propext (by unfold IsCenterTwo; rw [finiteCard_of_centerIso e]))

abbrev ThreeFamilies := Σ i : Fin 3, Classes (sixBase i).law

theorem lower_center_card (h : Lower Q) : Nat.card h.1.extension.Center = 2 := by
  let e : h.1.extension.Center ≃ Bit :=
    ⟨fun z => z.1.2, fun a => h.1.kernelHom a,
      fun z => Subtype.ext (Prod.ext ((h.2 z.val).mp z.2).symm rfl), fun _ => rfl⟩
  rw [Nat.card_congr e, Nat.card_zmod]

def lowerRep (i : Fin 3) (h : Lower (sixBase i).law) : Representative 12 :=
  KernelFrame.extensionRep (sixBase i) h.1 inferInstance (by rw [Nat.card_zmod])

def upperRep (i : Fin 3) (a : Data (sixBase i).law) : Representative 24 :=
  KernelFrame.extensionRep (lowerRep i a.1) a.2 inferInstance (by rw [Nat.card_zmod])

theorem classOf_centerTwo (i : Fin 3) (a : Data (sixBase i).law) :
    centerTwo (KernelFrame.classOf (⊤ : Allowed Bit) (upperRep i a) (frame a)) := by
  change IsCenterTwo ⟨(upperRep i a).normalized, (frame a).map (upperRep i a).normalizedIso⟩
  obtain ⟨e⟩ := KernelFrame.matched_quotient (⊤ : Allowed Bit)
    (KernelFrame.matched_map _ (frame a) (upperRep i a).normalizedIso)
  unfold IsCenterTwo
  rw [← finiteCard_of_centerIso e]
  change Nat.card (Congruence.centralOrbit a.2.kernelSubgroup).quotient.Center = 2
  rw [finiteCard_of_centerIso a.2.quotientKernelIso, lower_center_card]

noncomputable def toCenterTwo (f : ThreeFamilies) : {f : BinaryMarked // centerTwo f} :=
  Quotient.lift
    (fun a => ⟨KernelFrame.classOf (⊤ : Allowed Bit) (upperRep f.1 a) (frame a),
      classOf_centerTwo f.1 a⟩)
    (fun a b he => Subtype.ext <| (KernelFrame.classOf_eq _ _ _ _ _).mpr <|
      (matched_iff_orbit a b).mpr ((MulAction.orbitRel _ _).symm he))
    f.2

theorem toCenterTwo_injective : Injective toCenterTwo := by
  rintro ⟨i,a⟩ ⟨j,b⟩
  refine Quotient.inductionOn₂ a b (fun a b he => ?_)
  have hm := (KernelFrame.classOf_eq (⊤ : Allowed Bit) (upperRep i a) (upperRep j b)
      (frame a) (frame b)).mp (congrArg Subtype.val he)
  have hij := sixBase_distinct i j (matched_base hm)
  subst j
  apply congrArg (Sigma.mk i)
  exact Quotient.sound ((MulAction.orbitRel _ _).symm ((matched_iff_orbit _ _).mp hm))

theorem recover_centerTwo (f : KernelFrame.Tables 24 Bit) (hc : IsCenterTwo f) :
    ∃ (i : Fin 3) (a : Data (sixBase i).law),
      KernelFrame.Matched (⊤ : Allowed Bit) (frame a) f.2 := by
  let F := (Congruence.centralOrbit f.2.hom.range).quotient
  let H : AddSubgroup F.Center := ⊤
  have hcard : Nat.card (Congruence.centralOrbit f.2.hom.range).Carrier = 12 :=
    KernelFrame.quotient_card (by rw [Nat.card_zmod]; decide) (by rw [Nat.card_zmod]) f
  have hcenter : Nat.card F.Center = 2 := hc
  have hH : Nat.card H = 2 :=
    (Nat.card_congr (AddSubgroup.topEquiv (G := F.Center)).toEquiv).trans hcenter
  have hQ := F.card_central_quotient H
  rw [hcard, hH] at hQ
  obtain ⟨i,⟨q⟩⟩ := sixBase_covers (Congruence.centralOrbit H).quotient
    (by omega) ((F.nilpotent_central_quotient_iff H).mpr (KernelFrame.quotient_nilpotent f))
  obtain ⟨b⟩ := (Loop.ofAddGroup H).card_two_iso hH
  let _ := (sixBase i).finite
  let c := Congruence.sectionArray H
  let h := c.rebase q b.toAddEquiv
  let e : Iso h.extension F := (c.rebaseIso q b.toAddEquiv).symm.trans (Congruence.sectionIso H)
  have he : ExactCenter h := h.fullKernel_of_card_center
    ((finiteCard_of_centerIso e).trans (hcenter.trans (Nat.card_zmod 2).symm))
  let k := f.2.recover e.symm
  exact ⟨i, ⟨⟨h,he⟩,k⟩, KernelFrame.recovered_matched _ f.2 e.symm⟩

theorem toCenterTwo_surjective : Surjective toCenterTwo := by
  rintro ⟨f,hf⟩
  revert hf
  refine Quotient.inductionOn f (fun f hf => ?_)
  obtain ⟨i,a,he⟩ := recover_centerTwo f hf
  refine ⟨⟨i,Quotient.mk _ a⟩,Subtype.ext ?_⟩
  apply Quotient.sound
  exact KernelFrame.matched_trans _ (KernelFrame.matched_symm _
    (KernelFrame.matched_map _ (frame a) (upperRep i a).normalizedIso)) he

noncomputable def centerTwoEquiv : ThreeFamilies ≃ {f : BinaryMarked // centerTwo f} :=
  Equiv.ofBijective _ ⟨toCenterTwo_injective,toCenterTwo_surjective⟩

end Tower
end NilpotentLoops
