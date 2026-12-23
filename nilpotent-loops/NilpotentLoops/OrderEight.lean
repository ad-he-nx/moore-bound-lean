module

public import NilpotentLoops.AbelianEight
public import Mathlib.Data.Fin.VecNotation
public meta import NilpotentLoops.CatalogData
public meta import NilpotentLoops.Computation
public meta import Mathlib.Data.ZMod.Defs

/-! The order-eight catalogue, with the one duplicated marked abelian type removed. -/

@[expose] public section

namespace NilpotentLoops

open Loop CatalogData

set_option maxRecDepth 4000

def order8C4Exact : List (Cochain (cyc 4) (ZMod 2)) :=
  order8C4.filter Cochain.fullCenterIsKernel

def order8V4Exact : List (Cochain klein (ZMod 2)) :=
  order8V4.filter Cochain.fullCenterIsKernel

def codeC4 : Cochain (cyc 4) (ZMod 2) ≃ Fin 512 :=
  Cochain.code (Q := cyc 4) (PointLabels.zmod 3) (PointLabels.zmod 1).equiv

def codeV4 : Cochain klein (ZMod 2) ≃ Fin 512 :=
  Cochain.code (Q := klein) PointLabels.v4 (PointLabels.zmod 1).equiv

theorem order8C4_nonexact_codes :
    (order8C4.filter (fun h => !h.fullCenterIsKernel)).map codeC4 = [95, 0] := by
  native_decide

theorem order8V4_nonexact_codes :
    (order8V4.filter (fun h => !h.fullCenterIsKernel)).map codeV4 = [27, 0] := by
  native_decide

theorem order8C4Exact_length : order8C4Exact.length = 78 := by native_decide
theorem order8V4Exact_length : order8V4Exact.length = 58 := by native_decide

def c4c2 := Loop.ofAddGroup (ZMod 4 × ZMod 2)
def v8 := Loop.ofAddGroup ((ZMod 2 × ZMod 2) × ZMod 2)

/-- The three abelian order-eight loop laws. -/
def orderEightAbelianRep (i : Fin 3) : Representative 8 :=
  Fin.cases
    ⟨_, cyc 8, by simp, inferInstance, cyc_nilpotent 8⟩
    (Fin.cases
      ⟨_, c4c2, by simp, inferInstance,
        nilpotent_of_abelian (ofAddCommGroup_abelian _)⟩
      (fun _ => ⟨_, v8, by simp, inferInstance,
        nilpotent_of_abelian (ofAddCommGroup_abelian _)⟩))
    i

def permTable {n : Nat} (v : Fin n → Fin n) (w : Fin n → Fin n)
    (h₁ : ∀ x, w (v x) = x) (h₂ : ∀ x, v (w x) = x) : Equiv.Perm (Fin n) :=
  ⟨v, w, h₁, h₂⟩

def eightMove : Equiv.Perm (Fin 8) :=
  permTable ![0,4,1,5,2,6,3,7] ![0,2,4,6,1,3,5,7] (by decide) (by decide)

def order8C4_95_cyclic : Iso (codeC4.symm 95).extension (cyc 8) := by
  let e : ZMod 4 × ZMod 2 ≃ ZMod 8 := finProdFinEquiv.trans eightMove
  have h : ∀ x y, e ((codeC4.symm 95).extension.mul x y) = (cyc 8).mul (e x) (e y) := by
    decide
  exact ⟨e, rfl, h⟩

def order8C4_zero_split : Iso (codeC4.symm 0).extension c4c2 := by
  have h : ∀ x y, (codeC4.symm 0).extension.mul x y = c4c2.mul x y := by decide
  exact ⟨Equiv.refl _, rfl, h⟩

def order8V4_27_c4c2 : Iso (codeV4.symm 27).extension c4c2 := by
  let e : (ZMod 2 × ZMod 2) × ZMod 2 ≃ ZMod 4 × ZMod 2 :=
    ((finProdFinEquiv.prodCongr (Equiv.refl (Fin 2))).trans finProdFinEquiv).trans
      (eightMove.trans (finProdFinEquiv (m := 4) (n := 2)).symm)
  have h : ∀ x y, e ((codeV4.symm 27).extension.mul x y) = c4c2.mul (e x) (e y) := by
    decide
  exact ⟨e, rfl, h⟩

def order8V4_zero_split : Iso (codeV4.symm 0).extension v8 := by
  have h : ∀ x y, (codeV4.symm 0).extension.mul x y = v8.mul x y := by decide
  exact ⟨Equiv.refl _, rfl, h⟩

theorem order8_abelian_center (i : Fin 3) :
    Nat.card (orderEightAbelianRep i).law.Center = 8 := by
  fin_cases i
  · exact ((cyc 8).center_card_eq_of_abelian (ofAddCommGroup_abelian _)).trans (by simp)
  · exact (c4c2.center_card_eq_of_abelian (ofAddCommGroup_abelian _)).trans (by simp)
  · exact (v8.center_card_eq_of_abelian (ofAddCommGroup_abelian _)).trans (by simp)

inductive Above
  | two
  | four

def Above.test {X : Type*} (k : Above) (L : Loop X) (x : X) : X :=
  let xx := L.mul x x
  match k with
  | .two => xx
  | .four => L.mul xx xx

theorem above_iso {X Y : Type*} {L : Loop X} {K : Loop Y} (e : Iso L K)
    (k : Above) :
    (∃ x, k.test L x ≠ L.one) → ∃ y, k.test K y ≠ K.one := by
  rintro ⟨x, hx⟩
  refine ⟨e x, fun hy => hx (e.toEquiv.injective ?_)⟩
  cases k <;> simpa [Above.test, e.map_mul, e.map_one] using hy

theorem no_iso_eight_four_two : ¬ Nonempty (Iso (cyc 8) c4c2) := by
  rintro ⟨e⟩
  have h : ∃ x, Above.four.test (cyc 8) x ≠ (cyc 8).one := by decide
  exact (by decide : ¬ ∃ x, Above.four.test c4c2 x ≠ c4c2.one) (above_iso e .four h)

theorem no_iso_eight_v8 : ¬ Nonempty (Iso (cyc 8) v8) := by
  rintro ⟨e⟩
  have h : ∃ x, Above.four.test (cyc 8) x ≠ (cyc 8).one := by decide
  exact (by decide : ¬ ∃ x, Above.four.test v8 x ≠ v8.one) (above_iso e .four h)

theorem no_iso_four_two_v8 : ¬ Nonempty (Iso c4c2 v8) := by
  rintro ⟨e⟩
  have h : ∃ x, Above.two.test c4c2 x ≠ c4c2.one := by decide
  exact (by decide : ¬ ∃ x, Above.two.test v8 x ≠ v8.one) (above_iso e .two h)

theorem order8_abelian_separate (i j : Fin 3)
    (h : Nonempty (Iso (orderEightAbelianRep i).law (orderEightAbelianRep j).law)) : i = j := by
  fin_cases i <;> fin_cases j
  · rfl
  · exact (no_iso_eight_four_two h).elim
  · exact (no_iso_eight_v8 h).elim
  · obtain ⟨e⟩ := h
    exact (no_iso_eight_four_two ⟨e.symm⟩).elim
  · rfl
  · exact (no_iso_four_two_v8 h).elim
  · obtain ⟨e⟩ := h
    exact (no_iso_eight_v8 ⟨e.symm⟩).elim
  · obtain ⟨e⟩ := h
    exact (no_iso_four_two_v8 ⟨e.symm⟩).elim
  · rfl

abbrev OrderEightIndex := (Member order8C4Exact ⊕ Member order8V4Exact) ⊕ Fin 3

def orderEightRep : OrderEightIndex → Representative 8
  | .inl (.inl i) => ⟨_, i.1.extension, by simp, inferInstance,
      i.1.extension_nilpotent_iff.mpr (cyc_nilpotent 4)⟩
  | .inl (.inr i) => ⟨_, i.1.extension, by simp, inferInstance,
      i.1.extension_nilpotent_iff.mpr klein_nilpotent⟩
  | .inr i => orderEightAbelianRep i

theorem order8_full_c4 (i : Member order8C4Exact) :
    ∀ z, i.1.extension.Central z ↔ z.1 = (cyc 4).one :=
  Cochain.fullCenterIsKernel_iff _ |>.mp
    (List.mem_filter.mp i.2).2

theorem order8_full_v4 (i : Member order8V4Exact) :
    ∀ z, i.1.extension.Central z ↔ z.1 = klein.one :=
  Cochain.fullCenterIsKernel_iff _ |>.mp
    (List.mem_filter.mp i.2).2

theorem order8_exact_center (i : Member order8C4Exact ⊕ Member order8V4Exact) :
    Nat.card (orderEightRep (.inl i)).law.Center = 2 := by
  cases i with
  | inl i =>
    change Nat.card i.1.extension.Center = 2
    simpa only [Nat.card_zmod] using i.1.center_card_of_full (order8_full_c4 i)
  | inr i =>
    change Nat.card i.1.extension.Center = 2
    simpa only [Nat.card_zmod] using i.1.center_card_of_full (order8_full_v4 i)

theorem orderEight_nonexact_coverage {X : Type} {Q : Loop X} [Fintype X] [DecidableEq X]
    (h : Cochain Q (ZMod 2)) (hc : Nat.card (X × ZMod 2) = 8)
    (hne : h.fullCenterIsKernel ≠ true) :
    ∃ i : Fin 3, Nonempty (Iso (orderEightAbelianRep i).law h.extension) := by
  have hz := h.nonexact_center_eight hc hne
  let e := h.extension.centerIsoOfCard (hz.trans hc.symm)
  rcases addCommGroup_card_eight h.extension.Center hz with f | f | f
  · obtain ⟨g⟩ := f
    let p : Iso (ofAddGroup h.extension.Center) (ofAddGroup (ZMod 8)) :=
      ⟨g.toEquiv, g.map_zero, g.map_add⟩
    exact ⟨0, ⟨p.symm.trans e⟩⟩
  · obtain ⟨g⟩ := f
    let p : Iso (ofAddGroup h.extension.Center) c4c2 :=
      ⟨g.toEquiv, g.map_zero, g.map_add⟩
    exact ⟨1, ⟨p.symm.trans e⟩⟩
  · obtain ⟨g⟩ := f
    let p : Iso (ofAddGroup h.extension.Center) v8 :=
      ⟨g.toEquiv, g.map_zero, g.map_add⟩
    exact ⟨2, ⟨p.symm.trans e⟩⟩

theorem order8_c4_coverage {h : Cochain (cyc 4) (ZMod 2)} (hr : h ∈ order8C4) :
    ∃ i : OrderEightIndex, Nonempty (Iso (orderEightRep i).law h.extension) := by
  by_cases he : h.fullCenterIsKernel = true
  · have hm : h ∈ order8C4Exact := List.mem_filter.mpr ⟨hr, he⟩
    exact ⟨.inl (.inl ⟨h, hm⟩), ⟨Iso.refl _⟩⟩
  · obtain ⟨i,hi⟩ := orderEight_nonexact_coverage h (by simp) he
    exact ⟨.inr i,hi⟩

theorem order8_v4_coverage {h : Cochain klein (ZMod 2)} (hr : h ∈ order8V4) :
    ∃ i : OrderEightIndex, Nonempty (Iso (orderEightRep i).law h.extension) := by
  by_cases he : h.fullCenterIsKernel = true
  · have hm : h ∈ order8V4Exact := List.mem_filter.mpr ⟨hr, he⟩
    exact ⟨.inl (.inr ⟨h, hm⟩), ⟨Iso.refl _⟩⟩
  · obtain ⟨i,hi⟩ := orderEight_nonexact_coverage h (by simp) he
    exact ⟨.inr i,hi⟩

theorem orderEight_complete (T : nilpotentTables 8) :
    ∃ i : OrderEightIndex, Nonempty (Iso (orderEightRep i).law T.1.1) := by
  let L := T.1.1
  have hcard : Nat.card (Fin 8) = 8 := by simp
  obtain ⟨H, hH⟩ := L.central_two_of_prime_power (k := 3) hcard (by simp) T.2
  let C := Congruence.centralOrbit H
  have hc : Nat.card C.Carrier = 4 := by
    have hm : Nat.card (Fin 8) = Nat.card C.Carrier * Nat.card H := L.card_central_quotient H
    rw [hcard, hH] at hm
    omega
  have hnil := (L.nilpotent_central_quotient_iff H).mpr T.2
  obtain ⟨a⟩ := (ofAddGroup H).card_two_iso hH
  rcases C.quotient.order_four_iso hc hnil with ⟨⟨p⟩⟩ | ⟨⟨p⟩⟩
  · let h := (Congruence.sectionArray H).rebase p a.toAddEquiv
    let e := (Congruence.sectionIso H).symm.trans ((Congruence.sectionArray H).rebaseIso p a.toAddEquiv)
    obtain ⟨r, hr, ⟨f⟩⟩ := Cochain.catalogue_iso (PointLabels.zmod 3) (PointLabels.zmod 1)
      (fun _ => true) (h := h) rfl
    obtain ⟨i, ⟨g⟩⟩ := order8_c4_coverage hr
    exact ⟨i, ⟨g.trans (e.trans f).symm⟩⟩
  · let h := (Congruence.sectionArray H).rebase p a.toAddEquiv
    let e := (Congruence.sectionIso H).symm.trans ((Congruence.sectionArray H).rebaseIso p a.toAddEquiv)
    obtain ⟨r, hr, ⟨f⟩⟩ := Cochain.catalogue_iso PointLabels.v4 (PointLabels.zmod 1)
      (fun _ => true) (h := h) rfl
    obtain ⟨i, ⟨g⟩⟩ := order8_v4_coverage hr
    exact ⟨i, ⟨g.trans (e.trans f).symm⟩⟩

theorem order8_cross (i : Member order8C4Exact ⊕ Member order8V4Exact) (j : Fin 3) :
    ¬ Nonempty (Iso (orderEightRep (.inl i)).law (orderEightRep (.inr j)).law) := by
  rintro ⟨e⟩
  have h := order8_exact_center i
  rw [finiteCard_of_centerIso e] at h
  have h8 := order8_abelian_center j
  change Nat.card (orderEightAbelianRep j).law.Center = 2 at h
  omega

theorem orderEight_distinct (i j : OrderEightIndex)
    (h : Nonempty (Iso (orderEightRep i).law (orderEightRep j).law)) : i = j := by
  cases i with
  | inr i =>
    cases j with
    | inr j => exact congrArg Sum.inr (order8_abelian_separate i j h)
    | inl j =>
      obtain ⟨e⟩ := h
      exact (order8_cross j i ⟨e.symm⟩).elim
  | inl i =>
    cases j with
    | inr j => exact (order8_cross i j h).elim
    | inl j =>
      cases i with
      | inl i =>
        cases j with
        | inr j =>
          obtain ⟨e⟩ := h
          obtain ⟨p, _⟩ := Cochain.iso_factors e (Cochain.preserves_full_kernel e
            (order8_full_c4 i) (order8_full_v4 j))
          exact (no_iso_cyclic4_klein ⟨p⟩).elim
        | inl j =>
          congr 2
          have hp := (Cochain.catalogue_spec (Q := cyc 4) (A := ZMod 2)
            (PointLabels.zmod 3) (PointLabels.zmod 1) (fun _ => true)).2.1
          have hf : order8C4Exact.Pairwise
              (fun x y => ¬ OrbitCatalog.SameOrbit (G := Relabel.All (cyc 4) (ZMod 2)) x y) :=
            List.Pairwise.filter Cochain.fullCenterIsKernel hp
          apply pairwise_member_eq (fun {_ _} hr =>
            (MulAction.orbitRel (Relabel.All (cyc 4) (ZMod 2)) _).iseqv.symm hr) hf i j
          exact (Cochain.orbits_iff_iso_of_characteristic (h := i.1) (k := j.1) (fun e =>
            Cochain.preserves_full_kernel e (order8_full_c4 i) (order8_full_c4 j))).mpr h
      | inr i =>
        cases j with
        | inl j =>
          obtain ⟨e⟩ := h
          obtain ⟨p, _⟩ := Cochain.iso_factors e.symm (Cochain.preserves_full_kernel e.symm
            (order8_full_c4 j) (order8_full_v4 i))
          exact (no_iso_cyclic4_klein ⟨p⟩).elim
        | inr j =>
          congr 2
          have hp := (Cochain.catalogue_spec (Q := klein) (A := ZMod 2)
            PointLabels.v4 (PointLabels.zmod 1) (fun _ => true)).2.1
          have hf : order8V4Exact.Pairwise
              (fun x y => ¬ OrbitCatalog.SameOrbit (G := Relabel.All klein (ZMod 2)) x y) :=
            List.Pairwise.filter Cochain.fullCenterIsKernel hp
          apply pairwise_member_eq (fun {_ _} hr =>
            (MulAction.orbitRel (Relabel.All klein (ZMod 2)) _).iseqv.symm hr) hf i j
          exact (Cochain.orbits_iff_iso_of_characteristic (h := i.1) (k := j.1) (fun e =>
            Cochain.preserves_full_kernel e (order8_full_v4 i) (order8_full_v4 j))).mpr h

noncomputable def orderEightEquiv : OrderEightIndex ≃ UnmarkedClasses 8 :=
  Representative.allClassesEquiv orderEightRep orderEight_complete orderEight_distinct

theorem orderEight_count : nilpotentClassCount 8 = 139 := by
  have hC4 := (Cochain.catalogue_spec (Q := cyc 4) (A := ZMod 2)
    (PointLabels.zmod 3) (PointLabels.zmod 1) (fun _ => true)).2.1
  have hV4 := (Cochain.catalogue_spec (Q := klein) (A := ZMod 2)
    PointLabels.v4 (PointLabels.zmod 1) (fun _ => true)).2.1
  have hc : Nat.card (Member order8C4Exact) = 78 :=
    (card_member_of_orbit_pairwise (hC4.filter _)).trans order8C4Exact_length
  have hv : Nat.card (Member order8V4Exact) = 58 :=
    (card_member_of_orbit_pairwise (hV4.filter _)).trans order8V4Exact_length
  change Fintype.card (UnmarkedClasses 8) = 139
  rw [← Nat.card_eq_fintype_card, ← Nat.card_congr orderEightEquiv, OrderEightIndex,
    Nat.card_sum, Nat.card_sum, hc, hv, Nat.card_fin]

end NilpotentLoops
