module

public import NilpotentLoops.RoundFourEval

/-! The unique central subgroup of order three identifies the C3 Burnside
rows with ordinary loop classes eligible for the central-three term. -/

@[expose] public section

set_option maxRecDepth 2500

namespace NilpotentLoops.RoundFour

open Loop CatalogData FixedSystem

abbrev ThreeKernel := Kernel 3 1
abbrev ThreeAllowed : Allowed ThreeKernel := ⊤
abbrev ThreeClasses := {q : UnmarkedClasses 24 // (representative q).HasThreeMark}
abbrev ThreeFamilies :=
  Σ i : OrderEightIndex, Cochain.MarkedClasses (Q := (orderEightRep i).law) ThreeAllowed

def evalOnlyCoordinate : ThreeKernel ≃+ ZMod 3 where
  toEquiv := ternaryLabels.equiv
  map_add' _ _ := rfl

theorem card_threeKernel : Nat.card ThreeKernel = 3 := by
  rw [Nat.card_congr evalOnlyCoordinate.toEquiv, Nat.card_zmod]

theorem extension_has_three {X : Type*} {Q : Loop X} (h : Cochain Q ThreeKernel) :
    h.extension.HasThreeMark :=
  ⟨h.kernelSubgroup, h.card_kernel.trans card_threeKernel⟩

theorem hasThree_iso {X Y : Type*} {L : Loop X} {K : Loop Y} (e : Iso L K) :
    L.HasThreeMark → K.HasThreeMark := by
  rintro ⟨H,hH⟩
  refine ⟨H.map e.centerEquiv.toAddMonoidHom, ?_⟩
  exact (Nat.card_congr (H.equivMapOfInjective _ e.centerEquiv.injective).toEquiv).symm.trans hH

def threeExtensionRep (i : OrderEightIndex) (h : Cochain (orderEightRep i).law ThreeKernel) :
    Representative 24 where
  Carrier := (orderEightRep i).Carrier × ThreeKernel
  law := h.extension
  card := by rw [Nat.card_prod, (orderEightRep i).card, card_threeKernel]
  finite := by
    let _ := (orderEightRep i).finite
    infer_instance
  nilpotent := h.extension_nilpotent_iff.mpr (orderEightRep i).nilpotent

noncomputable def threeClassOf (i : OrderEightIndex)
    (h : Cochain (orderEightRep i).law ThreeKernel) : ThreeClasses := by
  let r := threeExtensionRep i h
  let q : UnmarkedClasses 24 := Quotient.mk (isoSetoid 24) r.normalized
  refine ⟨q, ?_⟩
  obtain ⟨e⟩ : Nonempty (Iso r.normalized.1.1 (representative q)) :=
    @Quotient.exact _ (isoSetoid 24) _ _ q.out_eq.symm
  exact hasThree_iso (r.normalizedIso.trans e) (extension_has_three h)

theorem threeClass_eq_iff (i j : OrderEightIndex)
    (h : Cochain (orderEightRep i).law ThreeKernel) (k : Cochain (orderEightRep j).law ThreeKernel) :
    threeClassOf i h = threeClassOf j k ↔ Nonempty (Iso h.extension k.extension) := by
  constructor
  · intro he
    obtain ⟨e⟩ : Nonempty (Iso (threeExtensionRep i h).normalized.1.1
        (threeExtensionRep j k).normalized.1.1) := @Quotient.exact _ (isoSetoid 24) _ _ (congrArg Subtype.val he)
    exact ⟨(threeExtensionRep i h).normalizedIso.trans
      (e.trans (threeExtensionRep j k).normalizedIso.symm)⟩
  · rintro ⟨e⟩
    apply Subtype.ext
    exact @Quotient.sound _ (isoSetoid 24) _ _ ⟨(threeExtensionRep i h).normalizedIso.symm.trans
      (e.trans (threeExtensionRep j k).normalizedIso)⟩

noncomputable def toThreeClass (a : ThreeFamilies) : ThreeClasses :=
  Quotient.lift (threeClassOf a.1) (fun h k hm => by
    obtain ⟨e,_⟩ := (Cochain.marked_iso_iff_orbit ThreeAllowed h k).mpr
      ((MulAction.orbitRel_apply).mp ((MulAction.orbitRel _ _).symm hm))
    exact (threeClass_eq_iff a.1 a.1 h k).mpr ⟨e⟩) a.2

theorem threeClass_inj : Function.Injective toThreeClass := by
  rintro ⟨i,a⟩ ⟨j,b⟩
  refine Quotient.inductionOn₂ a b fun h k he => ?_
  obtain ⟨e⟩ := (threeClass_eq_iff i j h k).mp he
  let _ := (orderEightRep i).finite
  let _ := (orderEightRep j).finite
  have hL : ¬ 3 ^ 2 ∣ Nat.card ((orderEightRep i).Carrier × ThreeKernel) := by
    rw [Nat.card_prod, (orderEightRep i).card, card_threeKernel]
    decide
  have hR : ¬ 3 ^ 2 ∣ Nat.card ((orderEightRep j).Carrier × ThreeKernel) := by
    rw [Nat.card_prod, (orderEightRep j).card, card_threeKernel]
    decide
  have hp := Cochain.preserves_prime_kernel e Nat.prime_three card_threeKernel card_threeKernel hL hR
  obtain ⟨p,_⟩ := Cochain.iso_factors e hp
  have hij := orderEight_distinct i j ⟨p⟩
  subst j
  apply congrArg (Sigma.mk i)
  apply Quotient.sound
  exact (Cochain.orbits_iff_iso_of_characteristic
    (fun f => Cochain.preserves_prime_kernel f Nat.prime_three card_threeKernel card_threeKernel hL hL)).mpr ⟨e⟩

theorem threeClass_surj : Function.Surjective toThreeClass := by
  rintro ⟨q,⟨H,hH⟩⟩
  let L := representative q
  let C := Congruence.centralOrbit H
  have hX : Nat.card (Fin 24) = 24 := Nat.card_fin _
  have hC : Nat.card C.Carrier = 8 := by
    have hmul := L.card_central_quotient H
    rw [hX,hH] at hmul
    change _ = Nat.card C.Carrier * 3 at hmul
    omega
  have hn : C.quotient.CentrallyNilpotent :=
    (L.nilpotent_central_quotient_iff H).mpr (representative_nilpotent q)
  let _ := Fintype.ofFinite C.Carrier
  obtain ⟨T,⟨u⟩⟩ := C.quotient.nilpotentTable_of_card (Nat.card_eq_fintype_card.symm.trans hC) hn
  obtain ⟨i,⟨v⟩⟩ := orderEight_complete T
  obtain ⟨a⟩ := (ofAddGroup H).card_three_iso hH
  let p := u.trans v.symm
  let b := a.toAddEquiv.trans evalOnlyCoordinate.symm
  let h := (Congruence.sectionArray H).rebase p b
  let e := ((Congruence.sectionArray H).rebaseIso p b).symm.trans (Congruence.sectionIso H)
  refine ⟨⟨i,Quotient.mk _ h⟩, Subtype.ext ?_⟩
  change (threeClassOf i h).val = q
  rw [← q.out_eq]
  exact @Quotient.sound _ (isoSetoid 24) _ _ ⟨(threeExtensionRep i h).normalizedIso.symm.trans e⟩

noncomputable def threeClassEquiv : ThreeFamilies ≃ ThreeClasses :=
  Equiv.ofBijective toThreeClass ⟨threeClass_inj,threeClass_surj⟩

theorem threeMarkCount_card : threeMarkCount = (Nat.card ThreeClasses : Int) := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp [threeMarkCount]

theorem threeClass_finite (i : OrderEightIndex) :
    Finite (Cochain.MarkedClasses (Q := (orderEightRep i).law) ThreeAllowed) := by
  let _ := (orderEightRep i).finite
  have : Finite (Cochain (orderEightRep i).law ThreeKernel) :=
    Finite.of_injective Cochain.eval
      (fun _ _ h => Cochain.ext _ _ (fun x y => congrFun (congrFun h x) y))
  infer_instance

theorem eightTerm_eq_card (i : OrderEightIndex) :
    eightTerm i = Nat.card (Cochain.MarkedClasses (Q := (orderEightRep i).law) ThreeAllowed) := by
  let spec := eightSpec i
  let _ := spec.decEq
  let _ := spec.fintype
  exact ternaryCount_eq_card spec.labels (orderEightAutEnumeration i)

theorem centralThree_nat_eq :
    Nat.card ThreeFamilies = centralThree := by
  let _ (i : OrderEightIndex) : Finite
      (Cochain.MarkedClasses (Q := (orderEightRep i).law) ThreeAllowed) := threeClass_finite i
  calc
    Nat.card ThreeFamilies = (orderEightEnumeration.values.map (fun i =>
      Nat.card (Cochain.MarkedClasses (Q := (orderEightRep i).law) ThreeAllowed))).sum :=
      orderEightEnumeration.sigma_card (fun i =>
        Cochain.MarkedClasses (Q := (orderEightRep i).law) ThreeAllowed)
    _ = (orderEightEnumeration.values.map eightTerm).sum :=
      congrArg List.sum (List.map_congr_left (fun i _ => (eightTerm_eq_card i).symm))
    _ = centralThree := rfl

theorem centralThree_eq : threeMarkCount = (centralThree : Int) :=
  threeMarkCount_card.trans (congrArg (fun n : Nat => (n : Int))
    ((Nat.card_congr threeClassEquiv.symm).trans centralThree_nat_eq))

end NilpotentLoops.RoundFour
