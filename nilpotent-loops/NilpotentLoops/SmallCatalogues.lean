module

public import NilpotentLoops.CatalogueProofs
public import NilpotentLoops.CatalogData

/-! From extension catalogues to unmarked small-order loop catalogues. -/

@[expose] public section

namespace NilpotentLoops

open Loop
set_option maxRecDepth 20000

/-- A representative may use the product labels most convenient for its extension. -/
structure Representative (n : Nat) where
  Carrier : Type
  law : Loop Carrier
  card : Nat.card Carrier = n
  finite : Finite Carrier
  nilpotent : law.CentrallyNilpotent

namespace Representative

variable {n : Nat} [NeZero n]

theorem normalized_exists (r : Representative n) :
    ∃ T : nilpotentTables n, Nonempty (Iso r.law T.1.1) := by
  let _ := r.finite
  let _ := Fintype.ofFinite r.Carrier
  exact r.law.nilpotentTable_of_card (Nat.card_eq_fintype_card.symm.trans r.card) r.nilpotent

noncomputable def normalized (r : Representative n) : nilpotentTables n :=
  Classical.choose r.normalized_exists

noncomputable def normalizedIso (r : Representative n) : Iso r.law r.normalized.1.1 :=
  Classical.choice (Classical.choose_spec r.normalized_exists)

/-- Classify the eligible ordinary classes by indices into a catalogue. -/
noncomputable def classesEquiv {ι : Type} (l : ι → Representative n)
    (P : nilpotentTables n → Prop) (hvalid : ∀ i, P (l i).normalized)
    (hcover : ∀ T : nilpotentTables n, P T → ∃ i, Nonempty (Iso (l i).law T.1.1))
    (hdist : ∀ i j, Nonempty (Iso (l i).law (l j).law) → i = j) :
    ι ≃ Quotient ((isoSetoid n).comap (Subtype.val : {T : nilpotentTables n // P T} → _)) := by
  let s := (isoSetoid n).comap (Subtype.val : {T : nilpotentTables n // P T} → _)
  let f (i : ι) : Quotient s := Quotient.mk s ⟨(l i).normalized, hvalid i⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro i j he
    have hh := Quotient.exact he
    obtain ⟨e⟩ : Nonempty (Iso (l i).normalized.1.1 (l j).normalized.1.1) := hh
    exact hdist i j ⟨(l i).normalizedIso.trans (e.trans (l j).normalizedIso.symm)⟩
  · intro q
    refine Quotient.inductionOn q fun T => ?_
    obtain ⟨i, ⟨e⟩⟩ := hcover T.1 T.2
    exact ⟨i, Quotient.sound ⟨(l i).normalizedIso.symm.trans e⟩⟩

noncomputable def allClassesEquiv {ι : Type} (l : ι → Representative n)
    (hcover : ∀ T : nilpotentTables n, ∃ i, Nonempty (Iso (l i).law T.1.1))
    (hdist : ∀ i j, Nonempty (Iso (l i).law (l j).law) → i = j) :
    ι ≃ UnmarkedClasses n := by
  let s := isoSetoid n
  let f (i : ι) : UnmarkedClasses n := Quotient.mk s (l i).normalized
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro i j he
    obtain ⟨e⟩ : Nonempty (Iso (l i).normalized.1.1 (l j).normalized.1.1) :=
      Quotient.exact he
    exact hdist i j ⟨(l i).normalizedIso.trans (e.trans (l j).normalizedIso.symm)⟩
  · intro q
    refine Quotient.inductionOn q fun T => ?_
    obtain ⟨i, ⟨e⟩⟩ := hcover T
    exact ⟨i, Quotient.sound ⟨(l i).normalizedIso.symm.trans e⟩⟩

end Representative

theorem finiteCard_of_centerIso {X Y : Type*} {L : Loop X} {K : Loop Y} (e : Iso L K) :
    Nat.card L.Center = Nat.card K.Center :=
  Nat.card_congr e.centerEquiv.toEquiv

theorem pairwise_index_eq {X : Type*} {R : X → X → Prop}
    (symm : ∀ ⦃x y⦄, R x y → R y x) {l : List X}
    (h : l.Pairwise (fun x y => ¬ R x y))
    {i j : Fin l.length} (hr : R (l.get i) (l.get j)) : i = j := by
  have hn := List.pairwise_iff_get.mp h
  apply Fin.ext
  rcases lt_trichotomy i.val j.val with hlt | he | hgt
  · exact (hn i j hlt hr).elim
  · exact he
  · exact (hn j i hgt (symm hr)).elim

/-- An entry of a computed catalogue, with membership as a proof field. -/
abbrev Member {X : Type*} (l : List X) := {x : X // x ∈ l}

instance memberFinite {X : Type*} (l : List X) : Finite (Member l) :=
  Finite.of_surjective (fun i : Fin l.length => (⟨l.get i, List.get_mem _ _⟩ : Member l))
    (fun x => by
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp x.2
      exact ⟨i, Subtype.ext hi⟩)

theorem pairwise_member_eq {X : Type*} {R : X → X → Prop}
    (hs : ∀ ⦃x y⦄, R x y → R y x) {l : List X}
    (hd : l.Pairwise (fun x y => ¬ R x y))
    (x y : Member l) (h : R x.1 y.1) : x = y := by
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp x.2
  obtain ⟨j, hj⟩ := List.mem_iff_get.mp y.2
  have he := pairwise_index_eq hs hd (hi ▸ hj ▸ h)
  exact Subtype.ext (hi.symm.trans (congrArg l.get he |>.trans hj))

noncomputable def memberFinEquiv {X : Type*} (l : List X) (h : l.Nodup) :
    Fin l.length ≃ Member l := by
  refine Equiv.ofBijective (fun i => ⟨l.get i, List.get_mem _ _⟩) ⟨?_, ?_⟩
  · intro i j he
    exact pairwise_index_eq (fun {_ _} h' => h'.symm) h (congrArg Subtype.val he)
  · intro x
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp x.2
    exact ⟨i, Subtype.ext hi⟩

theorem nodup_of_orbit_pairwise {G X : Type*} [Group G] [MulAction G X] {l : List X}
    (h : l.Pairwise (fun a b => ¬ OrbitCatalog.SameOrbit (G := G) a b)) : l.Nodup := by
  apply h.imp
  intro a b hn he
  subst b
  exact hn ((MulAction.orbitRel G X).refl a)

theorem card_member_of_orbit_pairwise {G X : Type*} [Group G] [MulAction G X] {l : List X}
    (h : l.Pairwise (fun a b => ¬ OrbitCatalog.SameOrbit (G := G) a b)) :
    Nat.card (Member l) = l.length := by
  rw [← Nat.card_congr (memberFinEquiv l (nodup_of_orbit_pairwise h)), Nat.card_fin]

section OrderSix

open CatalogData

/-- Every centrally nilpotent loop of order six is an extension of (C_3) by (C_2). -/
theorem order_six_extension {X : Type*} [Finite X] (L : Loop X) (hcard : Nat.card X = 6)
    (hnil : L.CentrallyNilpotent) : ∃ h : Cochain (cyc 3) (ZMod 2), Nonempty (Iso L h.extension) := by
  obtain ⟨H, hH⟩ := L.central_two_of_card_six hcard hnil
  let C := Congruence.centralOrbit H
  have hc : Nat.card C.Carrier = 3 := by
    have hm : Nat.card X = Nat.card C.Carrier * Nat.card H := L.card_central_quotient H
    rw [hcard, hH] at hm
    omega
  obtain ⟨q⟩ := C.quotient.card_three_iso hc
  obtain ⟨a⟩ := (ofAddGroup H).card_two_iso hH
  exact ⟨_, ⟨(Congruence.sectionIso H).symm.trans
    ((Congruence.sectionArray H).rebaseIso q a.toAddEquiv)⟩⟩

def orderSixRep (i : Fin order6.length) : Representative 6 where
  Carrier := ZMod 3 × ZMod 2
  law := (order6.get i).extension
  card := by simp
  finite := inferInstance
  nilpotent := (order6.get i).extension_nilpotent_iff.mpr (cyc_nilpotent 3)

theorem orderSix_complete (T : nilpotentTables 6) :
    ∃ i : Fin order6.length, Nonempty (Iso (orderSixRep i).law T.1.1) := by
  obtain ⟨h, ⟨e⟩⟩ := order_six_extension T.1.1 (by simp) T.2
  obtain ⟨r, hr, ⟨f⟩⟩ := Cochain.catalogue_iso (PointLabels.zmod 2) (PointLabels.zmod 1)
    (fun _ => true) (h := h) rfl
  change r ∈ order6 at hr
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hr
  exact ⟨i, ⟨(e.trans f).symm⟩⟩

theorem orderSix_distinct (i j : Fin order6.length)
    (he : Nonempty (Iso (orderSixRep i).law (orderSixRep j).law)) : i = j := by
  have hp := (Cochain.catalogue_spec (Q := cyc 3) (A := ZMod 2) (PointLabels.zmod 2) (PointLabels.zmod 1) (fun _ => true)).2.1
  apply pairwise_index_eq (fun {_ _} h => (MulAction.orbitRel (Relabel.All (cyc 3) (ZMod 2)) _).iseqv.symm h) hp
  apply (Cochain.orbits_iff_iso_of_characteristic ?_).mpr he
  intro e
  exact Cochain.preserves_prime_kernel e Nat.prime_two (by simp) (by simp) (by simp) (by simp)

noncomputable def orderSixEquiv : Fin order6.length ≃ UnmarkedClasses 6 :=
  Representative.allClassesEquiv orderSixRep orderSix_complete orderSix_distinct

theorem orderSix_length : order6.length = 3 := by decide

theorem orderSix_count : nilpotentClassCount 6 = 3 := by
  have he := Fintype.card_congr orderSixEquiv.symm
  simpa [nilpotentClassCount, orderSix_length] using he

end OrderSix

end NilpotentLoops
