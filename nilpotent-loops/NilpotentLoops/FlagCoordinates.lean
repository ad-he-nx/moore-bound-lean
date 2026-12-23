module

public import NilpotentLoops.FramedExtensions
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Pi

/-! An adapted coordinate system can be extended along each inclusion in a flag. -/

@[expose] public section

namespace NilpotentLoops.FixedSystem

open scoped BigOperators

abbrev F₂ := ZMod 2

section Coordinates

variable {V : Type*} [AddCommGroup V] [Module F₂ V] [Finite V]

noncomputable def coordinates (V : Type*) [AddCommGroup V] [Module F₂ V] [Finite V] :
    Kernel 2 (Module.finrank F₂ V) ≃+ V := by
  letI := Module.finite_of_finite F₂ (M := V)
  exact (Module.finBasis F₂ V).equivFun.symm.toAddEquiv

theorem card_eq_pow_finrank : Nat.card V = 2 ^ Module.finrank F₂ V := by
  rw [← Nat.card_congr (coordinates V).toEquiv, Nat.card_fun, Nat.card_fin, Nat.card_zmod]

noncomputable def coordinatesOfCard {r : Nat} (h : Nat.card V = 2 ^ r) :
    Kernel 2 r ≃+ V := by
  have he : Module.finrank F₂ V = r :=
    (Nat.pow_right_injective (by decide : 1 < 2)) (card_eq_pow_finrank.symm.trans h)
  subst r
  exact coordinates V

end Coordinates

def splitCoordinates (d e : Nat) : Kernel 2 (d+e) ≃+ Kernel 2 d × Kernel 2 e :=
  { toEquiv := (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl F₂)).trans
      (Equiv.sumArrowEquivProdArrow _ _ _)
    map_add' _ _ := rfl }

@[simp] theorem split_left {d e : Nat} (x : Kernel 2 (d+e)) (i : Fin d) :
    (splitCoordinates d e x).1 i = x (i.castAdd e) := by
  change x (finSumFinEquiv (.inl i)) = _
  rw [finSumFinEquiv_apply_left]

@[simp] theorem split_right {d e : Nat} (x : Kernel 2 (d+e)) (i : Fin e) :
    (splitCoordinates d e x).2 i = x (i.natAdd d) := by
  change x (finSumFinEquiv (.inr i)) = _
  rw [finSumFinEquiv_apply_right]

theorem prefix_split {d e k : Nat} (h : k ≤ d) (x : Kernel 2 (d+e)) :
    x ∈ coordinatePrefix (d+e) k ↔
      (splitCoordinates d e x).1 ∈ coordinatePrefix d k ∧ (splitCoordinates d e x).2 = 0 := by
  constructor
  · intro hp
    refine ⟨fun i hi => ?_, funext fun i => ?_⟩
    · rw [split_left]
      exact hp _ hi
    · rw [split_right]
      exact hp _ (by simp only [Fin.val_natAdd]; omega)
  · rintro ⟨hp,hq⟩ i hi
    obtain ⟨s,rfl⟩ := (@finSumFinEquiv d e).surjective i
    cases s with
    | inl j =>
      rw [finSumFinEquiv_apply_left] at hi ⊢
      exact (split_left x j).symm.trans (hp j hi)
    | inr j =>
      rw [finSumFinEquiv_apply_right]
      exact (split_right x j).symm.trans (congrFun hq j)

theorem mem_full_prefix {d : Nat} (f : Kernel 2 d) : f ∈ coordinatePrefix d d :=
  fun j hj => (Nat.not_le_of_lt j.isLt hj).elim

theorem coordinatePrefix_le {r d e : Nat} (h : d ≤ e) : coordinatePrefix r d ≤ coordinatePrefix r e :=
  fun _ hx j hj => hx j (h.trans hj)

theorem coordinatePrefix_card (r d : Nat) (hd : d ≤ r) :
    Nat.card (coordinatePrefix r d) = 2 ^ d := by
  obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le hd
  let equiv : coordinatePrefix (d+e) d ≃ Kernel 2 d :=
    { toFun := fun x => (splitCoordinates d e x.val).1
      invFun := fun y => ⟨(splitCoordinates d e).symm (y,0), by
        apply (prefix_split (le_refl d) _).mpr
        rw [AddEquiv.apply_symm_apply]
        exact ⟨mem_full_prefix _,rfl⟩⟩
      left_inv := fun x => by
        apply Subtype.ext
        change (splitCoordinates d e).symm ((splitCoordinates d e x.val).1,0) = x.val
        have hx := ((prefix_split (le_refl d) x.val).mp x.2).2
        rw [← hx, Prod.mk.eta, AddEquiv.symm_apply_apply]
      right_inv := fun y => by
        change (splitCoordinates d e ((splitCoordinates d e).symm (y,0))).1 = y
        rw [AddEquiv.apply_symm_apply] }
  rw [Nat.card_congr equiv, Nat.card_fun, Nat.card_zmod, Nat.card_fin]


section Extend

variable {V : Type*} [AddCommGroup V] [Module F₂ V]
variable {d e : Nat} (P S : Submodule F₂ V) (h : IsCompl P S)

noncomputable def extendChart (p : Kernel 2 d ≃+ P) (s : Kernel 2 e ≃+ S) :
    Kernel 2 (d+e) ≃+ V :=
  (splitCoordinates d e).trans ((p.prodCongr s).trans (Submodule.prodEquivOfIsCompl P S h).toAddEquiv)

theorem extendChart_mem (p : Kernel 2 d ≃+ P) (s : Kernel 2 e ≃+ S) (x : Kernel 2 (d+e)) :
    extendChart P S h p s x ∈ P ↔ (splitCoordinates d e x).2 = 0 := by
  let a := p (splitCoordinates d e x).1
  let b := s (splitCoordinates d e x).2
  change (a.val + b.val) ∈ P ↔ _
  constructor
  · intro hmem
    have hb : b.val ∈ P := (P.add_mem_iff_right a.property).mp hmem
    have hz : b.val = 0 := by
      have hm : b.val ∈ P ⊓ S := ⟨hb,b.property⟩
      rw [h.inf_eq_bot, Submodule.mem_bot] at hm
      exact hm
    apply s.injective
    rw [map_zero]
    exact Subtype.ext hz
  · intro he
    change (a.val + (s ((splitCoordinates d e x).2)).val) ∈ P
    simpa only [he, map_zero, Submodule.coe_zero, add_zero] using a.property

theorem extendChart_prefix (p : Kernel 2 d ≃+ P) (s : Kernel 2 e ≃+ S)
    {H : Submodule F₂ V} (hHP : H ≤ P) {k : Nat} (hk : k ≤ d)
    (hp : ∀ x, (p x).val ∈ H ↔ x ∈ coordinatePrefix d k) (x : Kernel 2 (d+e)) :
    extendChart P S h p s x ∈ H ↔ x ∈ coordinatePrefix (d+e) k := by
  rw [prefix_split hk]
  constructor
  · intro hn
    have ht := (extendChart_mem P S h p s x).mp (hHP hn)
    refine ⟨(hp _).mp ?_,ht⟩
    change ((p (splitCoordinates d e x).1).val + (s (splitCoordinates d e x).2).val) ∈ H at hn
    simpa only [ht, map_zero, Submodule.coe_zero, add_zero] using hn
  · rintro ⟨hn,ht⟩
    change ((p (splitCoordinates d e x).1).val + (s (splitCoordinates d e x).2).val) ∈ H
    simpa only [ht, map_zero, Submodule.coe_zero, add_zero] using (hp _).mpr hn

end Extend

/-- A descending list of subspaces, with each subspace labeled by its rank. -/
abbrev Descending {V : Type} [AddCommGroup V] [Module F₂ V]
    (cs : List (Nat × Submodule F₂ V)) :=
  cs.Pairwise (fun a b => b.1 ≤ a.1 ∧ b.2 ≤ a.2)

theorem exists_adapted_chart
    (m : Nat) {V : Type} [AddCommGroup V] [Module F₂ V] [Finite V]
    (cs : List (Nat × Submodule F₂ V)) (hm : cs.length ≤ m)
    (r : Nat) (hV : Nat.card V = 2 ^ r) (hd : Descending cs)
    (hs : ∀ p ∈ cs, p.1 ≤ r ∧ Nat.card p.2 = 2 ^ p.1) :
    ∃ a : Kernel 2 r ≃+ V, ∀ p ∈ cs, ∀ x, a x ∈ p.2 ↔ x ∈ coordinatePrefix r p.1 := by
  induction m generalizing V r with
  | zero =>
    have he : cs = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hm)
    subst cs
    exact ⟨coordinatesOfCard hV,fun _ hp => (List.not_mem_nil hp).elim⟩
  | succ m ih =>
    rcases cs with _ | ⟨⟨d,P⟩,cs⟩
    · exact ⟨coordinatesOfCard hV,fun _ hp => (List.not_mem_nil hp).elim⟩
    · rw [Descending, List.pairwise_cons] at hd
      obtain ⟨hdr,hP⟩ := hs (d,P) (List.mem_cons_self)
      let rest := cs.map (fun p => (p.1,p.2.comap P.subtype))
      have hrest : rest.length ≤ m := by
        simp only [rest, List.length_map, List.length_cons] at hm ⊢
        omega
      have hchain : Descending rest := by
        unfold Descending rest
        rw [List.pairwise_map]
        exact hd.2.imp fun hp =>
          ⟨hp.1,Submodule.comap_mono hp.2⟩
      have hsize : ∀ p ∈ rest, p.1 ≤ d ∧ Nat.card p.2 = 2 ^ p.1 := by
        intro p hp
        obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
        have hle := hd.1 q hq
        exact ⟨hle.1,(Nat.card_congr (Submodule.comapSubtypeEquivOfLe hle.2).toEquiv).trans
          (hs q (List.mem_cons_of_mem _ hq)).2⟩
      obtain ⟨p,hp⟩ := ih rest hrest d hP hchain hsize
      obtain ⟨S,hS⟩ := P.exists_isCompl
      let e := Module.finrank F₂ S
      have hS_card : Nat.card S = 2 ^ e := card_eq_pow_finrank
      have heq : 2 ^ (d+e) = 2 ^ r := by
        rw [pow_add, ← hP, ← hS_card, ← Nat.card_prod,
          Nat.card_congr (Submodule.prodEquivOfIsCompl P S hS).toEquiv, hV]
      have he : d+e = r := (Nat.pow_right_injective (by decide : 1 < 2)) heq
      subst r
      let s := coordinates S
      refine ⟨extendChart P S hS p s,?_⟩
      intro H hH x
      rcases List.mem_cons.mp hH with rfl | hH
      · rw [extendChart_mem, prefix_split (le_refl d)]
        exact ⟨fun hz => ⟨mem_full_prefix _,hz⟩, And.right⟩
      · obtain ⟨hk,hsub⟩ := hd.1 H hH
        exact extendChart_prefix P S hS p s hsub hk
          (hp (H.1,H.2.comap P.subtype) (List.mem_map.mpr ⟨H,hH,rfl⟩)) x


end NilpotentLoops.FixedSystem
