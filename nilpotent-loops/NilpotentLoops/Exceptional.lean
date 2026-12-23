module

public import NilpotentLoops.SmallCatalogues

/-! The exceptional order-twelve quotients with center larger than two. -/

@[expose] public section

namespace NilpotentLoops

open Loop CatalogData

set_option maxRecDepth 4000

namespace Cochain

theorem center_card_of_full {X A : Type*} {Q : Loop X} [AddCommGroup A]
    (h : Cochain Q A) (hf : ∀ z, h.extension.Central z ↔ z.1 = Q.one) :
    Nat.card h.extension.Center = Nat.card A := by
  have he : h.kernelSubgroup = ⊤ := by
    apply le_antisymm le_top
    intro z _
    exact (h.in_kernelSubgroup_iff _).mpr ((hf z.1).mp z.2)
  rw [← Nat.card_congr (AddSubgroup.topEquiv (G := h.extension.Center)).toEquiv,
    ← he, h.card_kernel]

theorem card_kernel_dvd_center {X A : Type*} {Q : Loop X} [AddCommGroup A]
    (h : Cochain Q A) : Nat.card A ∣ Nat.card h.extension.Center := by
  rw [← h.card_kernel]
  exact AddSubgroup.card_addSubgroup_dvd_card _

theorem catalogue_separates {X A : Type*} [DecidableEq X] [Fintype X]
    [AddCommGroup A] [DecidableEq A] [Fintype A]
    {Q : Loop X} {n l : Nat} (q : PointLabels Q.one n) (a : PointLabels (0 : A) l)
    (good : Cochain Q A → Bool) (i j : Member (catalogue q a good))
    (h : Nonempty (Iso i.1.extension
      j.1.extension))
    (hh : ∀ e : Iso i.1.extension
      j.1.extension, ∀ z : X × A,
      (e z).1 = Q.one ↔ z.1 = Q.one) : i = j := by
  apply pairwise_member_eq (fun {_ _} hr =>
    (MulAction.orbitRel (Relabel.All Q A) _).iseqv.symm hr) (catalogue_spec q a good).2.1 i j
  exact (orbits_iff_iso_of_characteristic hh).mpr h

theorem catalogue_full_kernel {X A : Type*} [DecidableEq X] [Fintype X]
    [AddCommGroup A] [DecidableEq A] [Fintype A]
    {Q : Loop X} {n l : Nat} (q : PointLabels Q.one n) (a : PointLabels (0 : A) l)
    (i : Member (catalogue q a fullCenterIsKernel)) :
    ∀ z, i.1.extension.Central z ↔ z.1 = Q.one := by
  apply (fullCenterIsKernel_iff i.1).mp
  exact (catalogue_spec q a fullCenterIsKernel).1 _ i.2

end Cochain

theorem no_iso_cyclic4_klein : ¬ Nonempty (Iso (cyc 4) klein) := by
  rintro ⟨e⟩
  have hklein : ∀ a : ZMod 2 × ZMod 2, a + a = 0 := by decide
  have he : e (2 : ZMod 4) = e 0 :=
    calc
      e (2 : ZMod 4) = e 1 + e 1 := e.map_mul 1 1
      _ = 0 := hklein _
      _ = e 0 := e.map_one.symm
  exact (by decide : (2 : ZMod 4) ≠ 0) (e.toEquiv.injective he)

theorem no_addEquiv_cyclic4_klein : ¬ Nonempty (ZMod 4 ≃+ (ZMod 2 × ZMod 2)) := by
  rintro ⟨e⟩
  exact no_iso_cyclic4_klein ⟨⟨e.toEquiv, map_zero e, map_add e⟩⟩

abbrev ExceptionalIndex :=
  (Member order12C3C4 ⊕ Member order12C3V4) ⊕
    (Member order12C4C3 ⊕ Member order12V4C3)

def exceptionalRep : ExceptionalIndex → Representative 12
  | .inl (.inl i) => ⟨_, i.1.extension, by simp, inferInstance,
      i.1.extension_nilpotent_iff.mpr (cyc_nilpotent 4)⟩
  | .inl (.inr i) => ⟨_, i.1.extension, by simp, inferInstance,
      i.1.extension_nilpotent_iff.mpr klein_nilpotent⟩
  | .inr (.inl i) => ⟨_, i.1.extension, by simp, inferInstance,
      i.1.extension_nilpotent_iff.mpr (cyc_nilpotent 3)⟩
  | .inr (.inr i) => ⟨_, i.1.extension, by simp, inferInstance,
      i.1.extension_nilpotent_iff.mpr (cyc_nilpotent 3)⟩

theorem exceptional_three_divides (i : Member order12C3C4 ⊕ Member order12C3V4) :
    3 ∣ Nat.card (exceptionalRep (.inl i)).law.Center := by
  cases i with
  | inl i =>
    change 3 ∣ Nat.card i.1.extension.Center
    simpa only [Nat.card_zmod] using i.1.card_kernel_dvd_center
  | inr i =>
    change 3 ∣ Nat.card i.1.extension.Center
    simpa only [Nat.card_zmod] using i.1.card_kernel_dvd_center

theorem exceptional_four_center (i : Member order12C4C3 ⊕ Member order12V4C3) :
    Nat.card (exceptionalRep (.inr i)).law.Center = 4 := by
  cases i with
  | inl i =>
    change Nat.card i.1.extension.Center = 4
    simpa only [Nat.card_zmod, Nat.card_prod] using i.1.center_card_of_full
      (Cochain.catalogue_full_kernel (Q := cyc 3) (A := ZMod 4)
        (PointLabels.zmod 2) (PointLabels.zmod 3) i)
  | inr i =>
    change Nat.card i.1.extension.Center = 4
    simpa only [Nat.card_zmod, Nat.card_prod] using i.1.center_card_of_full
      (Cochain.catalogue_full_kernel (Q := cyc 3) (A := ZMod 2 × ZMod 2)
        (PointLabels.zmod 2) PointLabels.v4 i)

theorem exceptional_valid (i : ExceptionalIndex) :
    2 < Nat.card (exceptionalRep i).law.Center := by
  cases i with
  | inl i =>
    have := (exceptionalRep (.inl i)).finite
    have hp := exceptional_three_divides i
    have hc : 0 < Nat.card (exceptionalRep (.inl i)).law.Center := Finite.card_pos
    have he := Nat.le_of_dvd hc hp
    omega
  | inr i => rw [exceptional_four_center]; decide

theorem exceptional_complete (T : nilpotentTables 12) (hT : 2 < Nat.card T.1.1.Center) :
    ∃ i : ExceptionalIndex, Nonempty (Iso (exceptionalRep i).law T.1.1) := by
  let L := T.1.1
  have hcard : Nat.card (Fin 12) = 12 := by simp
  rcases L.quotient_partition_twelve hcard T.2 with ⟨hc, _⟩ | ⟨hc, hq⟩ | ⟨_, hk, hq⟩
  · change 2 < Nat.card L.Center at hT
    omega
  · let H : AddSubgroup L.Center := ⊤
    have hk : Nat.card H = 4 := (Nat.card_congr AddSubgroup.topEquiv.toEquiv).trans hc
    obtain ⟨q⟩ := (Congruence.centralOrbit H).quotient.card_three_iso hq
    rcases (ofAddGroup H).order_four_iso hk (nilpotent_of_abelian (ofAddCommGroup_abelian H))
      with ⟨⟨a⟩⟩ | ⟨⟨a⟩⟩
    · let h := (Congruence.sectionArray H).rebase q a.toAddEquiv
      let e := (Congruence.sectionIso H).symm.trans ((Congruence.sectionArray H).rebaseIso q a.toAddEquiv)
      have hfull := h.fullKernel_of_card_center ((finiteCard_of_centerIso e).symm.trans (by simpa using hc))
      obtain ⟨r, hr, ⟨f⟩⟩ := Cochain.catalogue_iso (PointLabels.zmod 2) (PointLabels.zmod 3)
        Cochain.fullCenterIsKernel (h.fullCenterIsKernel_iff.mpr hfull)
      change r ∈ order12C4C3 at hr
      exact ⟨.inr (.inl ⟨r, hr⟩), ⟨(e.trans f).symm⟩⟩
    · let h := (Congruence.sectionArray H).rebase q a.toAddEquiv
      let e := (Congruence.sectionIso H).symm.trans ((Congruence.sectionArray H).rebaseIso q a.toAddEquiv)
      have hfull := h.fullKernel_of_card_center ((finiteCard_of_centerIso e).symm.trans (by simpa using hc))
      obtain ⟨r, hr, ⟨f⟩⟩ := Cochain.catalogue_iso (PointLabels.zmod 2) PointLabels.v4
        Cochain.fullCenterIsKernel (h.fullCenterIsKernel_iff.mpr hfull)
      change r ∈ order12V4C3 at hr
      exact ⟨.inr (.inr ⟨r, hr⟩), ⟨(e.trans f).symm⟩⟩
  · let H := L.centralTorsion 3
    let C := Congruence.centralOrbit H
    obtain ⟨a⟩ := (ofAddGroup H).card_three_iso hk
    have hn := (L.nilpotent_central_quotient_iff H).mpr T.2
    rcases C.quotient.order_four_iso hq hn with ⟨⟨q⟩⟩ | ⟨⟨q⟩⟩
    · let h := (Congruence.sectionArray H).rebase q a.toAddEquiv
      let e := (Congruence.sectionIso H).symm.trans ((Congruence.sectionArray H).rebaseIso q a.toAddEquiv)
      obtain ⟨r, hr, ⟨f⟩⟩ := Cochain.catalogue_iso (PointLabels.zmod 3) (PointLabels.zmod 2)
        (fun _ => true) (h := h) rfl
      change r ∈ order12C3C4 at hr
      exact ⟨.inl (.inl ⟨r, hr⟩), ⟨(e.trans f).symm⟩⟩
    · let h := (Congruence.sectionArray H).rebase q a.toAddEquiv
      let e := (Congruence.sectionIso H).symm.trans ((Congruence.sectionArray H).rebaseIso q a.toAddEquiv)
      obtain ⟨r, hr, ⟨f⟩⟩ := Cochain.catalogue_iso PointLabels.v4 (PointLabels.zmod 2)
        (fun _ => true) (h := h) rfl
      change r ∈ order12C3V4 at hr
      exact ⟨.inl (.inr ⟨r, hr⟩), ⟨(e.trans f).symm⟩⟩

theorem no_iso_exceptional_cross (i : Member order12C3C4 ⊕ Member order12C3V4)
    (j : Member order12C4C3 ⊕ Member order12V4C3) :
    ¬ Nonempty (Iso (exceptionalRep (.inl i)).law (exceptionalRep (.inr j)).law) := by
  rintro ⟨e⟩
  have h := exceptional_three_divides i
  rw [finiteCard_of_centerIso e, exceptional_four_center] at h
  exact (by decide : ¬ 3 ∣ 4) h

theorem exceptional_distinct (i j : ExceptionalIndex)
    (h : Nonempty (Iso (exceptionalRep i).law (exceptionalRep j).law)) : i = j := by
  cases i with
  | inl i =>
    cases j with
    | inr j => exact (no_iso_exceptional_cross i j h).elim
    | inl j =>
      cases i with
      | inl i =>
        cases j with
        | inl j =>
          congr 2
          exact Cochain.catalogue_separates (Q := cyc 4) (A := ZMod 3)
            (PointLabels.zmod 3) (PointLabels.zmod 2) (fun _ => true) i j h
            (fun e => Cochain.preserves_prime_kernel e Nat.prime_three
              (by simp) (by simp) (by simp) (by simp))
        | inr j =>
          obtain ⟨e⟩ := h
          have hk := Cochain.preserves_prime_kernel e Nat.prime_three
            (by simp) (by simp) (by simp) (by simp)
          obtain ⟨q, _⟩ := Cochain.iso_factors e hk
          exact (no_iso_cyclic4_klein ⟨q⟩).elim
      | inr i =>
        cases j with
        | inl j =>
          obtain ⟨e⟩ := h
          have hk := Cochain.preserves_prime_kernel e.symm Nat.prime_three
            (by simp) (by simp) (by simp) (by simp)
          obtain ⟨q, _⟩ := Cochain.iso_factors e.symm hk
          exact (no_iso_cyclic4_klein ⟨q⟩).elim
        | inr j =>
          congr 2
          exact Cochain.catalogue_separates (Q := klein) (A := ZMod 3)
            PointLabels.v4 (PointLabels.zmod 2) (fun _ => true) i j h
            (fun e => Cochain.preserves_prime_kernel e Nat.prime_three
              (by simp) (by simp) (by simp) (by simp))
  | inr i =>
    cases j with
    | inl j =>
      obtain ⟨e⟩ := h
      exact (no_iso_exceptional_cross j i ⟨e.symm⟩).elim
    | inr j =>
      cases i with
      | inl i =>
        have hi := Cochain.catalogue_full_kernel (Q := cyc 3) (A := ZMod 4)
          (PointLabels.zmod 2) (PointLabels.zmod 3) i
        cases j with
        | inl j =>
          congr 2
          exact Cochain.catalogue_separates (Q := cyc 3) (A := ZMod 4)
            (PointLabels.zmod 2) (PointLabels.zmod 3) Cochain.fullCenterIsKernel i j h
            (fun e => Cochain.preserves_full_kernel e hi (Cochain.catalogue_full_kernel
              (Q := cyc 3) (A := ZMod 4) (PointLabels.zmod 2) (PointLabels.zmod 3) j))
        | inr j =>
          obtain ⟨e⟩ := h
          have hj := Cochain.catalogue_full_kernel (Q := cyc 3) (A := ZMod 2 × ZMod 2)
            (PointLabels.zmod 2) PointLabels.v4 j
          obtain ⟨_, a, _⟩ := Cochain.iso_factors e (Cochain.preserves_full_kernel e hi hj)
          exact (no_addEquiv_cyclic4_klein ⟨a⟩).elim
      | inr i =>
        have hi := Cochain.catalogue_full_kernel (Q := cyc 3) (A := ZMod 2 × ZMod 2)
          (PointLabels.zmod 2) PointLabels.v4 i
        cases j with
        | inl j =>
          obtain ⟨e⟩ := h
          have hj := Cochain.catalogue_full_kernel (Q := cyc 3) (A := ZMod 4)
            (PointLabels.zmod 2) (PointLabels.zmod 3) j
          obtain ⟨_, a, _⟩ := Cochain.iso_factors e.symm (Cochain.preserves_full_kernel e.symm hj hi)
          exact (no_addEquiv_cyclic4_klein ⟨a⟩).elim
        | inr j =>
          congr 2
          exact Cochain.catalogue_separates (Q := cyc 3) (A := ZMod 2 × ZMod 2)
            (PointLabels.zmod 2) PointLabels.v4 Cochain.fullCenterIsKernel i j h
            (fun e => Cochain.preserves_full_kernel e hi (Cochain.catalogue_full_kernel
              (Q := cyc 3) (A := ZMod 2 × ZMod 2) (PointLabels.zmod 2) PointLabels.v4 j))

def exceptionalCondition (T : nilpotentTables 12) : Prop := 2 < Nat.card T.1.1.Center

abbrev ExceptionalClasses := Quotient ((isoSetoid 12).comap
  (Subtype.val : {T : nilpotentTables 12 // exceptionalCondition T} → nilpotentTables 12))

noncomputable def exceptionalEquiv : ExceptionalIndex ≃ ExceptionalClasses :=
  Representative.classesEquiv exceptionalRep exceptionalCondition
    (fun i => by
      change 2 < Nat.card (exceptionalRep i).normalized.1.1.Center
      rw [← finiteCard_of_centerIso (exceptionalRep i).normalizedIso]
      exact exceptional_valid i)
    exceptional_complete exceptional_distinct

end NilpotentLoops
