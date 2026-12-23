module

public import NilpotentLoops.MixedFixed

/-! Classifying central extensions with a parameterized marked kernel.
Here the kernel coordinate changes form the prescribed subgroup B. -/

@[expose] public section

namespace NilpotentLoops

open Function

variable {A : Type*} [AddCommGroup A]
variable {X Y Z : Type*} {L : Loop X} {K : Loop Y} {M : Loop Z}

structure KernelFrame (L : Loop X) (A : Type*) [AddCommGroup A] where
  hom : A →+ L.Center
  injective : Injective hom

namespace KernelFrame

variable (B : FixedSystem.Allowed A)

noncomputable def map (f : KernelFrame L A) (e : Iso L K) : KernelFrame K A :=
  ⟨e.centerEquiv.toAddMonoidHom.comp f.hom, e.centerEquiv.injective.comp f.injective⟩

def Matched (f : KernelFrame L A) (g : KernelFrame K A) : Prop :=
  ∃ e : Iso L K, ∃ b : B, ∀ a, e (f.hom a).val = (g.hom ((Multiplicative.toAdd b.val) a)).val

theorem matched_refl (f : KernelFrame L A) : Matched B f f :=
  ⟨Iso.refl L,1,fun _ => rfl⟩

theorem matched_symm {f : KernelFrame L A} {g : KernelFrame K A} :
    Matched B f g → Matched B g f := by
  rintro ⟨e,b,h⟩
  refine ⟨e.symm,b⁻¹,fun a => ?_⟩
  let β := Multiplicative.toAdd b.val
  have he : e (f.hom (β.symm a)).val = (g.hom a).val := by
    simpa only [β, AddEquiv.apply_symm_apply] using h (β.symm a)
  exact congrArg e.toEquiv.symm he |>.symm.trans (e.toEquiv.symm_apply_apply _)

theorem matched_trans {f : KernelFrame L A} {g : KernelFrame K A} {k : KernelFrame M A} :
    Matched B f g → Matched B g k → Matched B f k := by
  rintro ⟨e,b,hb⟩ ⟨e',c,hc⟩
  refine ⟨e.trans e',c*b,fun a => ?_⟩
  change e' (e (f.hom a).val) = _
  rw [hb, hc]
  rfl

theorem matched_map (f : KernelFrame L A) (e : Iso L K) : Matched B f (f.map e) :=
  ⟨e,1,fun _ => rfl⟩

def canonical {Q : Loop X} (h : Cochain Q A) : KernelFrame h.extension A :=
  ⟨h.kernelHom,h.kernelHom_injective⟩

theorem canonical_iff {Q : Loop X} (h k : Cochain Q A) :
    Matched B (canonical h) (canonical k) ↔
      ∃ r : Relabel Q B, r • h = k :=
  Cochain.marked_iso_iff_orbit B h k

theorem canonical_base {Q : Loop X} {R : Loop Y} {h : Cochain Q A} {k : Cochain R A}
    (hm : Matched B (canonical h) (canonical k)) : Nonempty (Iso Q R) := by
  obtain ⟨e,b,hb⟩ := hm
  have he (z : X × A) : (e z).1 = R.one ↔ z.1 = Q.one := by
    rcases z with ⟨q,a⟩
    constructor
    · intro hq
      obtain ⟨x,hx⟩ := (Multiplicative.toAdd b.val).surjective (e (q,a)).2
      have hh := hb x
      change e (Q.one,x) = (R.one,(Multiplicative.toAdd b.val) x) at hh
      rw [hx] at hh
      exact congrArg Prod.fst (e.toEquiv.injective ((show e.toEquiv (q,a) = (R.one,(e.toEquiv (q,a)).2) from Prod.ext hq rfl).trans hh.symm))
    · intro hh
      change q = Q.one at hh
      subst q
      exact congrArg Prod.fst (hb a)
  obtain ⟨q,_⟩ := Cochain.iso_factors e he
  exact ⟨q⟩

noncomputable def frameEquiv (f : KernelFrame L A) : A ≃+ f.hom.range :=
  AddEquiv.ofBijective (f.hom.rangeRestrict) ⟨fun _ _ he => f.injective (congrArg Subtype.val he),
    fun ⟨_,⟨x, hx⟩⟩ => ⟨x, Subtype.ext hx⟩⟩

noncomputable def recover (f : KernelFrame L A) {Q : Loop Y}
    (q : Iso (Congruence.centralOrbit f.hom.range).quotient Q) : Cochain Q A :=
  (Congruence.sectionArray f.hom.range).rebase q f.frameEquiv.symm

theorem recovered_matched (f : KernelFrame L A) {Q : Loop Y}
    (q : Iso (Congruence.centralOrbit f.hom.range).quotient Q) :
    Matched B (canonical (f.recover q)) f := by
  let a := f.frameEquiv
  let H := f.hom.range
  let r := Congruence.sectionArray H
  refine ⟨(r.rebaseIso q a.symm).symm.trans (Congruence.sectionIso H), 1, ?_⟩
  intro x
  change Congruence.sectionIso H (q.toEquiv.symm Q.one, a x) = (f.hom x).val
  rw [show q.toEquiv.symm Q.one = _ from q.symm.map_one, Congruence.sectionIso_kernel]
  rfl

end KernelFrame
end NilpotentLoops

namespace NilpotentLoops.KernelFrame

open Function

variable {A : Type} [AddCommGroup A] {n : Nat} [NeZero n]

abbrev Tables (n : Nat) [NeZero n] (A : Type*) [AddCommGroup A] :=
  Σ T : nilpotentTables n, KernelFrame T.1.1 A

def setoid (B : FixedSystem.Allowed A) (n : Nat) [NeZero n] : Setoid (Tables n A) where
  r f g := Matched B f.2 g.2
  iseqv := ⟨fun f => matched_refl B f.2, matched_symm B, matched_trans B⟩

abbrev Classes (B : FixedSystem.Allowed A) (n : Nat) [NeZero n] := Quotient (setoid B n)

noncomputable def classOf (B : FixedSystem.Allowed A) (r : Representative n)
    (f : KernelFrame r.law A) : Classes B n :=
  Quotient.mk _ ⟨r.normalized,f.map r.normalizedIso⟩

theorem classOf_eq (B : FixedSystem.Allowed A) (r s : Representative n)
    (f : KernelFrame r.law A) (g : KernelFrame s.law A) :
    classOf B r f = classOf B s g ↔ Matched B f g := by
  constructor
  · intro h
    have he := Quotient.exact h
    exact matched_trans B (matched_map B f r.normalizedIso)
      (matched_trans B he (matched_symm B (matched_map B g s.normalizedIso)))
  · intro h
    apply Quotient.sound
    exact matched_trans B (matched_symm B (matched_map B f r.normalizedIso))
      (matched_trans B h (matched_map B g s.normalizedIso))

def extensionRep {m : Nat} (q : Representative m) (h : Cochain q.law A)
    (hA : Finite A) (hn : m * Nat.card A = n) : Representative n where
  Carrier := q.Carrier × A
  law := h.extension
  card := by rw [Nat.card_prod, q.card, hn]
  finite := by
    let _ := q.finite
    let _ := hA
    infer_instance
  nilpotent := h.extension_nilpotent_iff.mpr q.nilpotent

variable {ι : Type*} {m : Nat} (B : FixedSystem.Allowed A) (bases : ι → Representative m)

abbrev Family := Σ i : ι, Cochain.MarkedClasses (Q := (bases i).law) B

noncomputable def Family.toClasses (hA : Finite A) (hn : m * Nat.card A = n)
    (f : Family B bases) : Classes B n :=
  Quotient.lift (fun h => classOf B (extensionRep (bases f.1) h hA hn) (canonical h))
    (fun h k he => by
      apply (classOf_eq B _ _ _ _).mpr
      exact (canonical_iff B h k).mpr ((MulAction.orbitRel _ _).symm he)) f.2

theorem Family.injective (hA : Finite A) (hn : m * Nat.card A = n)
    (hd : ∀ i j, Nonempty (Iso (bases i).law (bases j).law) → i = j) :
    Injective (Family.toClasses B bases hA hn) := by
  rintro ⟨i,x⟩ ⟨j,y⟩
  refine Quotient.inductionOn₂ x y fun h k he => ?_
  have hh := (classOf_eq B (extensionRep (bases i) h hA hn)
    (extensionRep (bases j) k hA hn) (canonical h) (canonical k)).mp he
  have hij := hd i j (canonical_base B hh)
  subst j
  apply congrArg (Sigma.mk i)
  apply Quotient.sound
  exact (MulAction.orbitRel _ _).symm ((canonical_iff B h k).mp hh)

theorem Family.surjective (hA : Finite A) (hn : m * Nat.card A = n)
    (hc : ∀ f : Tables n A, ∃ i, Nonempty (Iso (Congruence.centralOrbit f.2.hom.range).quotient
      (bases i).law)) : Surjective (Family.toClasses B bases hA hn) := by
  intro x
  refine Quotient.inductionOn x fun ⟨T,f⟩ => ?_
  obtain ⟨i,⟨q⟩⟩ := hc ⟨T,f⟩
  let h := f.recover q
  let r := extensionRep (bases i) h hA hn
  refine ⟨⟨i,Quotient.mk _ h⟩,?_⟩
  change classOf B r (canonical h) = Quotient.mk (setoid B n) ⟨T,f⟩
  apply Quotient.sound
  exact matched_trans B (matched_symm B (matched_map B (canonical h) r.normalizedIso))
    (recovered_matched B f q)

noncomputable def Family.equiv (hA : Finite A) (hn : m * Nat.card A = n)
    (hd : ∀ i j, Nonempty (Iso (bases i).law (bases j).law) → i = j)
    (hc : ∀ f : Tables n A, ∃ i, Nonempty (Iso (Congruence.centralOrbit f.2.hom.range).quotient
      (bases i).law)) : Family B bases ≃ Classes B n :=
  Equiv.ofBijective _ ⟨Family.injective B bases hA hn hd,Family.surjective B bases hA hn hc⟩

end NilpotentLoops.KernelFrame

namespace NilpotentLoops.KernelFrame

variable {A : Type} [AddCommGroup A] {X : Type*} {L : Loop X} {n : Nat} [NeZero n]

def localSetoid (B : FixedSystem.Allowed A) (L : Loop X) : Setoid (KernelFrame L A) where
  r := Matched B
  iseqv := ⟨matched_refl B, matched_symm B, matched_trans B⟩

abbrev LocalClasses (B : FixedSystem.Allowed A) (L : Loop X) :=
  Quotient (localSetoid B L)

variable (B : FixedSystem.Allowed A)

def forget : Classes B n → UnmarkedClasses n :=
  Quotient.lift (fun f : Tables n A => Quotient.mk (isoSetoid n) f.1) (fun _ _ h =>
    Quotient.sound (by obtain ⟨e,_⟩ := h; exact ⟨e⟩))

abbrev LocalFamily (n : Nat) [NeZero n] :=
  Σ q : UnmarkedClasses n, LocalClasses B (representative q)

noncomputable def fromLocal (f : LocalFamily B n) : Classes B n :=
  Quotient.lift (fun g => Quotient.mk (setoid B n) ⟨f.1.out,g⟩)
    (fun _ _ h => Quotient.sound h) f.2

theorem forget_fromLocal (f : LocalFamily B n) : forget B (fromLocal B f) = f.1 := by
  obtain ⟨q,f⟩ := f
  refine Quotient.inductionOn f fun _ => ?_
  exact q.out_eq

noncomputable def localEquiv : LocalFamily B n ≃ Classes B n := by
  apply Equiv.ofBijective (fromLocal B)
  constructor
  · rintro ⟨i,f⟩ ⟨j,g⟩ h
    have he : i = j := by
      simpa only [forget_fromLocal] using congrArg (forget B) h
    subst j
    apply congrArg (Sigma.mk i)
    refine Quotient.inductionOn₂ f g (fun _ _ hz => Quotient.sound (@Quotient.exact _ (setoid B n) _ _ hz)) h
  · intro x
    refine Quotient.inductionOn x fun ⟨T,f⟩ => ?_
    let q := Quotient.mk (isoSetoid n) T
    obtain ⟨p⟩ : Nonempty (Iso T.1.1 (representative q)) :=
      @Quotient.exact _ (isoSetoid n) _ _ q.out_eq.symm
    exact ⟨⟨q,Quotient.mk _ (f.map p)⟩, Quotient.sound (matched_symm B (matched_map B f p))⟩

end NilpotentLoops.KernelFrame
