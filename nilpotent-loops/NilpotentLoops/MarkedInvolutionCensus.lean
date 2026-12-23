module

public import NilpotentLoops.RoundFour
public import NilpotentLoops.RoundFiveEval

/-! The two quotient families account for every central-involution marking. -/

@[expose] public section

namespace NilpotentLoops.KernelFrame

open FixedSystem

variable {X Y : Type} {L : Loop X} {K : Loop Y}
variable {A D : Type} [AddCommGroup A] [AddCommGroup D]

/-- Use an additive equivalence to change the coordinates on a fixed central subgroup. -/
noncomputable def changeCoordinates (f : KernelFrame L A) (e : A ≃+ D) : KernelFrame L D :=
  ⟨f.hom.comp e.symm.toAddMonoidHom, f.injective.comp e.symm.injective⟩

theorem changeCoordinates_range (f : KernelFrame L A) (e : A ≃+ D) :
    (f.changeCoordinates e).hom.range = f.hom.range := by
  ext z
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨e.symm a, ha⟩
  · rintro ⟨a, ha⟩
    refine ⟨e a, ?_⟩
    change f.hom (e.symm (e a)) = z
    rwa [e.symm_apply_apply]

theorem changeCoordinates_symm (f : KernelFrame L A) (e : A ≃+ D) :
    (f.changeCoordinates e).changeCoordinates e.symm = f := by
  have he : ((f.changeCoordinates e).changeCoordinates e.symm).hom = f.hom := by
    apply AddMonoidHom.ext
    intro a
    change f.hom (e.symm (e a)) = f.hom a
    rw [e.symm_apply_apply]
  generalize (f.changeCoordinates e).changeCoordinates e.symm = g at he ⊢
  cases f
  cases g
  cases he
  rfl

noncomputable def coordinatesEquiv (L : Loop X) (e : A ≃+ D) : KernelFrame L A ≃ KernelFrame L D :=
  ⟨fun f => f.changeCoordinates e, fun g => g.changeCoordinates e.symm,
    fun f => changeCoordinates_symm f e, fun g => changeCoordinates_symm g e.symm⟩

theorem matched_top_changeCoordinates (e : A ≃+ D) {f : KernelFrame L A} {g : KernelFrame K A}
    (h : Matched (⊤ : Allowed A) f g) :
    Matched (⊤ : Allowed D) (f.changeCoordinates e) (g.changeCoordinates e) := by
  obtain ⟨q,b,hq⟩ := h
  let b' : AddAut D := (e.symm.trans (Multiplicative.toAdd b.val)).trans e
  refine ⟨q,⟨Multiplicative.ofAdd b',Subgroup.mem_top _⟩,fun d => ?_⟩
  change q (f.hom (e.symm d)).val =
    (g.hom (e.symm (e ((Multiplicative.toAdd b.val) (e.symm d))))).val
  rw [e.symm_apply_apply]
  exact hq (e.symm d)

theorem matched_top_changeCoordinates_iff (e : A ≃+ D) (f : KernelFrame L A) (g : KernelFrame K A) :
    Matched (⊤ : Allowed D) (f.changeCoordinates e) (g.changeCoordinates e) ↔ Matched (⊤ : Allowed A) f g := by
  constructor
  · intro h
    simpa only [changeCoordinates_symm] using matched_top_changeCoordinates e.symm h
  · exact matched_top_changeCoordinates e

variable {n : Nat} [NeZero n]

/-- The order of the quotient center is intrinsic to the marked class. -/
noncomputable def quotientCenterSize (B : Allowed A) : Classes B n → Nat :=
  Quotient.lift (fun f : Tables n A =>
    Nat.card (Congruence.centralOrbit f.2.hom.range).quotient.Center)
    (fun _ _ h => by
      obtain ⟨e⟩ := matched_quotient B h
      exact finiteCard_of_centerIso e)

theorem quotientCenterSize_classOf (B : Allowed A) (r : Representative n)
    (f : KernelFrame r.law A) :
    quotientCenterSize B (classOf B r f) =
      Nat.card (Congruence.centralOrbit f.hom.range).quotient.Center := by
  obtain ⟨e⟩ := matched_quotient B (matched_map B f r.normalizedIso)
  exact (finiteCard_of_centerIso e).symm

theorem classes_finite [Finite A] (B : Allowed A) : Finite (Classes B n) := by
  have (T : nilpotentTables n) : Finite (KernelFrame T.1.1 A) :=
    Finite.of_injective (fun f : KernelFrame T.1.1 A => (f.hom : A → T.1.1.Center))
      (fun f g he => by
        have h : f.hom = g.hom := AddMonoidHom.ext (congrFun he)
        cases f
        cases g
        cases h
        rfl)
  infer_instance

end NilpotentLoops.KernelFrame

namespace NilpotentLoops.MarkedInvolutionCensus

open FixedSystem KernelFrame Loop CatalogData RoundFour

abbrev RankOneKernel := Kernel 2 1
abbrev RankOneGroup := flagGroup 1 []
abbrev RankOneMarked := KernelFrame.Classes RankOneGroup 24

def bitsToRankOne : Tower.Bit ≃+ RankOneKernel where
  toFun b _ := b
  invFun f := f 0
  left_inv _ := rfl
  right_inv f := funext fun i => congrArg f (Subsingleton.elim (0 : Fin 1) i)
  map_add' _ _ := rfl

theorem rankOneGroup_top : RankOneGroup = (⊤ : Allowed RankOneKernel) := by
  ext b
  constructor
  · intro _
    exact Subgroup.mem_top _
  · intro _ i
    exact Fin.elim0 i

noncomputable def rankOneTables : KernelFrame.Tables 24 Tower.Bit ≃ KernelFrame.Tables 24 RankOneKernel :=
  Equiv.sigmaCongrRight fun T => coordinatesEquiv T.1.1 bitsToRankOne

noncomputable def rankOneMarkedEquiv : Tower.BinaryMarked ≃ RankOneMarked :=
  Quotient.congr rankOneTables (fun f g => by
    change Matched (⊤ : Allowed Tower.Bit) f.2 g.2 ↔
      Matched RankOneGroup (f.2.changeCoordinates bitsToRankOne) (g.2.changeCoordinates bitsToRankOne)
    rw [rankOneGroup_top, matched_top_changeCoordinates_iff])

def centerTwo (f : RankOneMarked) : Prop :=
  quotientCenterSize RankOneGroup f = 2

theorem rankOneMarked_centerTwo (f : Tower.BinaryMarked) :
    Tower.centerTwo f ↔ centerTwo (rankOneMarkedEquiv f) := by
  refine Quotient.inductionOn f fun ⟨T,g⟩ => ?_
  change (Nat.card (Congruence.centralOrbit g.hom.range).quotient.Center = 2) ↔
    Nat.card (Congruence.centralOrbit (g.changeCoordinates bitsToRankOne).hom.range).quotient.Center = 2
  rw [changeCoordinates_range]

theorem markedInvolutionCount_eq : FlagProfile.markedInvolutionCount = (Nat.card RankOneMarked : Int) := by
  let s : FlagProfile.Shape := ⟨1,[],by decide,by decide⟩
  have ho : s.orders = {2} := by decide
  have he := FlagProfile.pure_eq_frames s
  rw [ho] at he
  exact he

abbrev ExceptionalFamily := KernelFrame.Family RankOneGroup exceptionalRep
abbrev ExceptionalClasses := {f : RankOneMarked // ¬ centerTwo f}

theorem rankOne_card : Nat.card RankOneKernel = 2 := by
  rw [binary_kernel_card, pow_one]

theorem rankOne_extension_card : 12 * Nat.card RankOneKernel = 24 := by
  rw [rankOne_card]

noncomputable def exceptionalToMarked (a : ExceptionalFamily) : ExceptionalClasses := by
  refine ⟨Family.toClasses RankOneGroup exceptionalRep inferInstance rankOne_extension_card a, ?_⟩
  obtain ⟨i,f⟩ := a
  refine Quotient.inductionOn f fun h => ?_
  change ¬ centerTwo (classOf RankOneGroup
    (extensionRep (exceptionalRep i) h inferInstance rankOne_extension_card) (canonical h))
  intro hc
  have he := quotientCenterSize_classOf RankOneGroup
    (extensionRep (exceptionalRep i) h inferInstance rankOne_extension_card) (canonical h)
  have hz : Nat.card (Congruence.centralOrbit h.kernelSubgroup).quotient.Center = 2 :=
    he.symm.trans hc
  rw [finiteCard_of_centerIso h.quotientKernelIso] at hz
  exact Nat.ne_of_gt (exceptional_valid i) hz

theorem exceptionalToMarked_bijective : Function.Bijective exceptionalToMarked := by
  constructor
  · intro f g he
    exact Family.injective RankOneGroup exceptionalRep inferInstance rankOne_extension_card
      exceptionalFamilies_distinct (congrArg Subtype.val he)
  · rintro ⟨f,hf⟩
    revert hf
    refine Quotient.inductionOn f fun a ha => ?_
    let Q := (Congruence.centralOrbit a.2.hom.range).quotient
    have hn : Q.CentrallyNilpotent := quotient_nilpotent a
    have hc : Nat.card (Congruence.centralOrbit a.2.hom.range).Carrier = 12 :=
      quotient_card (by rw [rankOne_card]; decide) rankOne_extension_card a
    have hz : Nat.card Q.Center ≠ 2 := ha
    have hb : 2 < Nat.card Q.Center := by
      rcases Q.center_card_order12 hc hn with he | he | he | he
      · exact (hz he).elim
      · omega
      · omega
      · omega
    obtain ⟨i,⟨q⟩⟩ := exceptionalBases_cover Q hc hn hb
    let h := a.2.recover q
    let r := extensionRep (exceptionalRep i) h inferInstance rankOne_extension_card
    refine ⟨⟨i,Quotient.mk _ h⟩,Subtype.ext ?_⟩
    change classOf RankOneGroup r (canonical h) = Quotient.mk _ a
    apply Quotient.sound
    exact matched_trans _ (matched_symm _ (matched_map _ (canonical h) r.normalizedIso))
      (recovered_matched _ a.2 q)

noncomputable def exceptionalMarkedEquiv : ExceptionalFamily ≃ ExceptionalClasses :=
  Equiv.ofBijective exceptionalToMarked exceptionalToMarked_bijective

def exceptionalEnumeration : Enumeration ExceptionalIndex := by
  have c₁ := (Cochain.catalogue_spec (Q := cyc 4) (A := ZMod 3)
    (PointLabels.zmod 3) (PointLabels.zmod 2) (fun _ => true)).2.1
  have c₂ := (Cochain.catalogue_spec (Q := klein) (A := ZMod 3)
    PointLabels.v4 (PointLabels.zmod 2) (fun _ => true)).2.1
  have c₃ := (Cochain.catalogue_spec (Q := cyc 3) (A := ZMod 4)
    (PointLabels.zmod 2) (PointLabels.zmod 3) Cochain.fullCenterIsKernel).2.1
  have c₄ := (Cochain.catalogue_spec (Q := cyc 3) (A := ZMod 2 × ZMod 2)
    (PointLabels.zmod 2) PointLabels.v4 Cochain.fullCenterIsKernel).2.1
  exact ((Enumeration.ofMembers order12C3C4 (nodup_of_orbit_pairwise c₁)).sum
    (Enumeration.ofMembers order12C3V4 (nodup_of_orbit_pairwise c₂))).sum
    ((Enumeration.ofMembers order12C4C3 (nodup_of_orbit_pairwise c₃)).sum
      (Enumeration.ofMembers order12V4C3 (nodup_of_orbit_pairwise c₄)))

theorem exceptionalTerms_eq_map :
    exceptionalTerms = exceptionalEnumeration.values.map exceptionalTerm := by
  simp only [exceptionalTerms, exceptionalEnumeration, Enumeration.sum, Enumeration.ofMembers,
    List.map_append, List.map_map, Function.comp_def, List.append_assoc]

theorem exceptionalTerm_center (i : ExceptionalIndex) :
    (exceptionalTerm i).1 = 3 ∨ (exceptionalTerm i).1 = 4 ∨ (exceptionalTerm i).1 = 12 := by
  have := (exceptionalRep i).finite
  rw [exceptionalTerm_spec]
  rcases (exceptionalRep i).law.center_card_order12 (exceptionalRep i).card
      (exceptionalRep i).nilpotent with h | h | h | h
  · exact (Nat.ne_of_gt (exceptional_valid i) h).elim
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

private theorem sum_by_center (rows : List (Nat × Nat))
    (h : ∀ r ∈ rows, r.1 = 3 ∨ r.1 = 4 ∨ r.1 = 12) :
    [byCenter rows 3, byCenter rows 4, byCenter rows 12].sum = (rows.map Prod.snd).sum := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨z,v⟩ := r
    have hh := h (z,v) (List.mem_cons_self ..)
    have he := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    simp only [List.sum_cons, List.sum_nil, add_zero] at he ⊢
    change _ = v + (rs.map Prod.snd).sum
    rw [← he]
    rcases hh with hz | hz | hz <;> change z = _ at hz <;> subst z <;>
      simp [byCenter, Nat.add_assoc, Nat.add_left_comm]

theorem exceptionalRows_sum :
    exceptionalRows.sum = (exceptionalEnumeration.values.map (fun i => (exceptionalTerm i).2)).sum := by
  calc
    exceptionalRows.sum = (exceptionalTerms.map Prod.snd).sum := by
      apply sum_by_center
      intro r hr
      rw [exceptionalTerms_eq_map] at hr
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
      exact exceptionalTerm_center i
    _ = _ := by rw [exceptionalTerms_eq_map, List.map_map]; rfl

theorem exceptionalRows_spec : exceptionalRows.sum = Nat.card ExceptionalClasses := by
  have (i : ExceptionalIndex) : Finite (ExceptionalMarked i) := by
    have := (exceptionalRep i).finite
    have : Finite (Cochain (exceptionalRep i).law RankOneKernel) :=
      Finite.of_injective Cochain.eval (fun _ _ h =>
        Cochain.ext _ _ (fun x y => congrFun (congrFun h x) y))
    infer_instance
  calc
    exceptionalRows.sum = (exceptionalEnumeration.values.map
        (fun i => (exceptionalTerm i).2)).sum := exceptionalRows_sum
    _ = (exceptionalEnumeration.values.map (fun i => Nat.card (ExceptionalMarked i))).sum :=
      congrArg List.sum (List.map_congr_left fun i _ => congrArg Prod.snd (exceptionalTerm_spec i))
    _ = Nat.card ExceptionalFamily :=
      (exceptionalEnumeration.sigma_card ExceptionalMarked).symm
    _ = Nat.card ExceptionalClasses := Nat.card_congr exceptionalMarkedEquiv

theorem markedInvolutionCount_spec :
    FlagProfile.markedInvolutionCount = ((RoundFive.towerRows.sum + exceptionalRows.sum : Nat) : Int) := by
  classical
  have : Finite RankOneMarked := classes_finite RankOneGroup
  have ht : RoundFive.towerRows.sum = Nat.card {f : RankOneMarked // centerTwo f} :=
    RoundFive.towerSum_spec.trans
      (Nat.card_congr (rankOneMarkedEquiv.subtypeEquiv rankOneMarked_centerTwo))
  rw [markedInvolutionCount_eq, ht, exceptionalRows_spec,
    ← Nat.card_sum, Nat.card_congr (Equiv.sumCompl centerTwo)]

end NilpotentLoops.MarkedInvolutionCensus
