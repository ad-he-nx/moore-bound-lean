module

public import NilpotentLoops.Exceptional
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.Algebra.BigOperators.Fin

/-! The three abelian types of order eight, from the finite abelian group
structure theorem. -/

@[expose] public section

namespace NilpotentLoops

open scoped BigOperators
open Loop

private theorem factor_le_eight {m : Nat} (d : Fin m → Nat)
    (hprod : (∏ j, d j) = 8) (i : Fin m) : d i ≤ 8 := by
  have h := Finset.dvd_prod_of_mem d (Finset.mem_univ i)
  rw [hprod] at h
  exact Nat.le_of_dvd (by decide) h

private def threeBinaryFactors :
    (Fin 3 → ZMod 2) ≃+ ((ZMod 2 × ZMod 2) × ZMod 2) where
  toFun f := ((f 0, f 1), f 2)
  invFun z := Fin.cases z.1.1 (Fin.cases z.1.2 (fun _ => z.2))
  left_inv f := funext fun i => by fin_cases i <;> rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

private theorem classifyEightFactors {m : Nat} (hm : m ≤ 3) (d : Fin m → Nat)
    (hd : ∀ i, 1 < d i) (hp : (∏ j, d j) = 8) :
    Nonempty (((i : Fin m) → ZMod (d i)) ≃+ ZMod 8) ∨
    Nonempty (((i : Fin m) → ZMod (d i)) ≃+ (ZMod 4 × ZMod 2)) ∨
    Nonempty (((i : Fin m) → ZMod (d i)) ≃+ ((ZMod 2 × ZMod 2) × ZMod 2)) := by
  have hb := factor_le_eight d hp
  obtain rfl | rfl | rfl | rfl : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
  · simp at hp
  · rw [Fin.prod_univ_one] at hp
    let e : ((i : Fin 1) → ZMod (d i)) ≃+ ZMod (d 0) :=
      ⟨Equiv.piUnique _, fun _ _ => rfl⟩
    rw [hp] at e
    exact Or.inl ⟨e⟩
  · rw [Fin.prod_univ_two] at hp
    have key : ∀ x y : Fin 9, 1 < x.val → 1 < y.val → x.val * y.val = 8 →
        (x.val = 4 ∧ y.val = 2) ∨ (x.val = 2 ∧ y.val = 4) := by decide
    have h := key ⟨d 0, Nat.lt_succ_of_le (hb 0)⟩ ⟨d 1, Nat.lt_succ_of_le (hb 1)⟩
      (hd 0) (hd 1) hp
    let e : ((i : Fin 2) → ZMod (d i)) ≃+ (ZMod (d 0) × ZMod (d 1)) :=
      ⟨piFinTwoEquiv _, fun _ _ => rfl⟩
    rcases h with ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩
    · change d 0 = 4 at h₀
      change d 1 = 2 at h₁
      rw [h₀,h₁] at e
      exact Or.inr (Or.inl ⟨e⟩)
    · change d 0 = 2 at h₀
      change d 1 = 4 at h₁
      rw [h₀,h₁] at e
      exact Or.inr (Or.inl ⟨e.trans AddEquiv.prodComm⟩)
  · rw [Fin.prod_univ_three] at hp
    have key : ∀ x y z : Fin 9, 1 < x.val → 1 < y.val → 1 < z.val →
        x.val * y.val * z.val = 8 → x.val = 2 ∧ y.val = 2 ∧ z.val = 2 := by decide
    have h := key ⟨d 0, Nat.lt_succ_of_le (hb 0)⟩ ⟨d 1, Nat.lt_succ_of_le (hb 1)⟩
      ⟨d 2, Nat.lt_succ_of_le (hb 2)⟩ (hd 0) (hd 1) (hd 2) hp
    have hf : d = fun _ => 2 := by
      funext i
      fin_cases i
      · exact h.1
      · exact h.2.1
      · exact h.2.2
    subst d
    exact Or.inr (Or.inr ⟨threeBinaryFactors⟩)

theorem addCommGroup_card_eight (G : Type) [AddCommGroup G] [Finite G]
    (hc : Nat.card G = 8) :
    Nonempty (G ≃+ ZMod 8) ∨ Nonempty (G ≃+ (ZMod 4 × ZMod 2)) ∨
    Nonempty (G ≃+ ((ZMod 2 × ZMod 2) × ZMod 2)) := by
  classical
  obtain ⟨ι, inst, n, hn, ⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' G
  let j := Fintype.equivFin ι
  let d := n ∘ j.symm
  let f : G ≃+ ((i : Fin (Fintype.card ι)) → ZMod (d i)) :=
    (e.trans (DirectSum.addEquivProd _)).trans ⟨Equiv.piCongrLeft' (fun i => ZMod (n i)) j,
      fun _ _ => rfl⟩
  have hp : (∏ i, d i) = 8 := by
    have h := (Nat.card_congr f.toEquiv).symm.trans hc
    simpa only [Nat.card_pi, Nat.card_zmod] using h
  have hd (i : Fin (Fintype.card ι)) : 1 < d i := hn (j.symm i)
  have hpow : 2 ^ Fintype.card ι ≤ 2 ^ 3 := calc
    _ = ∏ _i : Fin (Fintype.card ι), (2 : Nat) := by simp
    _ ≤ ∏ i, d i := Finset.prod_le_prod (fun i _ => hd i)
    _ = _ := hp
  have hm := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow
  rcases classifyEightFactors hm d hd hp with h | h | h
  · obtain ⟨g⟩ := h
    exact Or.inl ⟨f.trans g⟩
  · obtain ⟨g⟩ := h
    exact Or.inr (Or.inl ⟨f.trans g⟩)
  · obtain ⟨g⟩ := h
    exact Or.inr (Or.inr ⟨f.trans g⟩)

namespace Cochain

theorem nonexact_center_eight {X : Type} {Q : Loop X} [Fintype X] [DecidableEq X]
    (h : Cochain Q (ZMod 2)) (hc : Nat.card (X × ZMod 2) = 8)
    (hne : h.fullCenterIsKernel ≠ true) : Nat.card h.extension.Center = 8 := by
  have hd := h.extension.center_card_dvd
  rw [hc] at hd
  have hb := Nat.le_of_dvd (by decide : 0 < 8) hd
  have htwo : 2 ∣ Nat.card h.extension.Center := by
    simpa only [Nat.card_zmod] using h.card_kernel_dvd_center
  have key : ∀ i : Fin 9, i.val ∣ 8 → 2 ∣ i.val →
      i.val = 2 ∨ i.val = 4 ∨ i.val = 8 := by decide
  rcases key ⟨Nat.card h.extension.Center, by omega⟩ hd htwo with hs | hs | hs
  · have hz : Nat.card h.extension.Center = Nat.card (ZMod 2) :=
      hs.trans (Nat.card_zmod 2).symm
    exact (hne ((fullCenterIsKernel_iff h).mpr (h.fullKernel_of_card_center hz))).elim
  · exact (h.extension.center_card_ne_of_index_two (n := 4) hc (by decide) hs).elim
  · exact hs

end Cochain

/-- If the center has full cardinality, its additive group gives the loop law. -/
noncomputable def Loop.centerIsoOfCard {X : Type} [Finite X] (L : Loop X)
    (h : Nat.card L.Center = Nat.card X) : Iso (ofAddGroup L.Center) L := by
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite L.Center
  have hc := h
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hc
  let e : L.Center ≃ X := Equiv.ofBijective Subtype.val
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨Subtype.val_injective,hc⟩)
  exact ⟨e,rfl,fun _ _ => rfl⟩

end NilpotentLoops
