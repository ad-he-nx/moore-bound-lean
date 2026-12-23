module

public import NilpotentLoops.Unmark

/-! The disjoint structural partition of the order-twelve quotients. -/

@[expose] public section

namespace NilpotentLoops

universe u v

namespace Loop

variable {X : Type u} (L : Loop X)

/-- Commutative and associative loop. -/
def Abelian : Prop :=
  (∀ x y, L.mul x y = L.mul y x) ∧
  (∀ x y z, L.mul (L.mul x y) z = L.mul x (L.mul y z))

theorem center_card_eq_of_abelian (h : L.Abelian) :
    Nat.card L.Center = Nat.card X := by
  let e : L.Center ≃ X := {
    toFun := Subtype.val
    invFun := fun x => ⟨x, ⟨h.1 x, h.2 x, fun y z => h.2 y x z, fun y z => h.2 y z x⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  exact Nat.card_congr e

theorem abelian_of_iso {Y : Type v} {K : Loop Y} (e : Iso K L) (h : K.Abelian) :
    L.Abelian := by
  constructor
  · intro x y
    obtain ⟨x, rfl⟩ := e.toEquiv.surjective x
    obtain ⟨y, rfl⟩ := e.toEquiv.surjective y
    simpa only [e.map_mul] using congrArg e (h.1 x y)
  · intro x y z
    obtain ⟨x, rfl⟩ := e.toEquiv.surjective x
    obtain ⟨y, rfl⟩ := e.toEquiv.surjective y
    obtain ⟨z, rfl⟩ := e.toEquiv.surjective z
    simpa only [e.map_mul] using congrArg e (h.2 x y z)

theorem exists_two_elements (h : Nat.card X = 2) :
    ∃ a, a ≠ L.one ∧ (∀ x, x = L.one ∨ x = a) ∧ L.mul a a = L.one := by
  classical
  obtain ⟨a, hne, hu⟩ := (Nat.card_eq_two_iff' L.one).mp h
  have all (x : X) : x = L.one ∨ x = a := by
    by_cases hx : x = L.one
    · exact Or.inl hx
    · exact Or.inr (hu x hx)
  refine ⟨a, hne, all, ?_⟩
  rcases all (L.mul a a) with ha | ha
  · exact ha
  · exact (hne (L.left_cancel (ha.trans (L.mul_one a).symm))).elim

theorem card_center_quotient :
    Nat.card X = Nat.card (Congruence.centralOrbit (⊤ : AddSubgroup L.Center)).Carrier *
      Nat.card L.Center := by
  rw [← Nat.card_congr (AddSubgroup.topEquiv (G := L.Center)).toEquiv]
  exact L.card_central_quotient ⊤

end Loop

namespace Cochain

variable {X : Type u} {Q : Loop X} {A : Type v} [AddCommGroup A]

theorem abelian_of_base_two (h : Cochain Q A) (hcard : Nat.card X = 2) :
    h.extension.Abelian := by
  obtain ⟨a, _, all, haa⟩ := Q.exists_two_elements hcard
  constructor
  · rintro ⟨x, r⟩ ⟨y, s⟩
    rcases all x with rfl | rfl <;> rcases all y with rfl | rfl <;>
      simp only [extension_mul, Q.one_mul, Q.mul_one, eval_one_left, eval_one_right,
        add_zero, Prod.mk.injEq, true_and] <;> abel
  · rintro ⟨x, r⟩ ⟨y, s⟩ ⟨z, t⟩
    rcases all x with rfl | rfl <;> rcases all y with rfl | rfl <;>
      rcases all z with rfl | rfl <;>
      simp only [extension_mul, Q.one_mul, Q.mul_one, haa, eval_one_left, eval_one_right,
        add_zero, Prod.mk.injEq, true_and] <;> abel

end Cochain

namespace Loop

variable {X : Type u} (L : Loop X)

theorem abelian_of_central_quotient_two (H : AddSubgroup L.Center)
    (h : Nat.card (Congruence.centralOrbit H).Carrier = 2) : L.Abelian :=
  L.abelian_of_iso (Congruence.sectionIso H) ((Congruence.sectionArray H).abelian_of_base_two h)

theorem center_card_ne_of_index_two {n : Nat} (h : Nat.card X = n * 2)
    (hn : n ≠ 0) : Nat.card L.Center ≠ n := by
  intro hc
  have hmul := L.card_center_quotient
  rw [h, hc, Nat.mul_comm n 2] at hmul
  have hq := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hn) hmul
  have ha := L.abelian_of_central_quotient_two (⊤ : AddSubgroup L.Center) hq.symm
  have he := L.center_card_eq_of_abelian ha
  rw [h, hc] at he
  omega

theorem central_two_of_prime_power [Finite X] {k : Nat} (hcard : Nat.card X = 2 ^ k)
    (hsize : 1 < Nat.card X) (hnil : L.CentrallyNilpotent) :
    ∃ H : AddSubgroup L.Center, Nat.card H = 2 := by
  have hd := L.center_card_dvd
  rw [hcard] at hd
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  have hz := L.one_lt_center_card hsize hnil
  rw [hj] at hz
  have hj0 : j ≠ 0 := by rintro rfl; simp at hz
  exact L.exists_central_subgroup_of_prime_dvd Nat.prime_two
    (hj ▸ dvd_pow_self 2 hj0)

theorem central_two_of_card_six [Finite X] (hcard : Nat.card X = 6)
    (hnil : L.CentrallyNilpotent) :
    ∃ H : AddSubgroup L.Center, Nat.card H = 2 := by
  have hd := L.center_card_dvd
  rw [hcard] at hd
  have hb := Nat.le_of_dvd (by decide : 0 < 6) hd
  have hl := L.one_lt_center_card (by omega) hnil
  have hc : Nat.card L.Center ≠ 3 := L.center_card_ne_of_index_two hcard (by decide)
  have key : ∀ n : Fin 7, 1 < n.val → n.val ∣ 6 → n.val ≠ 3 → 2 ∣ n.val := by decide
  exact L.exists_central_subgroup_of_prime_dvd Nat.prime_two
    (key ⟨Nat.card L.Center, by omega⟩ hl hd hc)

theorem center_card_order12 [Finite X] (hcard : Nat.card X = 12)
    (hnil : L.CentrallyNilpotent) :
    Nat.card L.Center = 2 ∨ Nat.card L.Center = 3 ∨
      Nat.card L.Center = 4 ∨ Nat.card L.Center = 12 := by
  have hd := L.center_card_dvd
  rw [hcard] at hd
  have hb := Nat.le_of_dvd (by decide : 0 < 12) hd
  have hl := L.one_lt_center_card (by omega) hnil
  have hc : Nat.card L.Center ≠ 6 := L.center_card_ne_of_index_two hcard (by decide)
  have key : ∀ n : Fin 13, 1 < n.val → n.val ∣ 12 → n.val ≠ 6 →
      n.val = 2 ∨ n.val = 3 ∨ n.val = 4 ∨ n.val = 12 := by decide
  exact key ⟨Nat.card L.Center, by omega⟩ hl hd hc

/-- The structural split of section 2. All three alternatives are distinguished
by the cardinality of the intrinsic center. In the third alternative the kernel
is the entire central 3-torsion and hence is characteristic. -/
theorem quotient_partition_twelve [Finite X] (hcard : Nat.card X = 12)
    (hnil : L.CentrallyNilpotent) :
    (Nat.card L.Center = 2 ∧
      Nat.card (Congruence.centralOrbit (⊤ : AddSubgroup L.Center)).Carrier = 6) ∨
    (Nat.card L.Center = 4 ∧
      Nat.card (Congruence.centralOrbit (⊤ : AddSubgroup L.Center)).Carrier = 3) ∨
    ((Nat.card L.Center = 3 ∨ Nat.card L.Center = 12) ∧
      Nat.card (L.centralTorsion 3) = 3 ∧
      Nat.card (Congruence.centralOrbit (L.centralTorsion 3)).Carrier = 4) := by
  have primeCase (hc : Nat.card L.Center = 3 ∨ Nat.card L.Center = 12) :
      Nat.card (L.centralTorsion 3) = 3 ∧
      Nat.card (Congruence.centralOrbit (L.centralTorsion 3)).Carrier = 4 := by
    have hd : 3 ∣ Nat.card L.Center := by rcases hc with hc | hc <;> simp [hc]
    have ht := L.centralTorsion_card_of_prime_dvd Nat.prime_three hd (by rw [hcard]; decide)
    have hmul := L.card_central_quotient (L.centralTorsion 3)
    rw [hcard, ht] at hmul
    exact ⟨ht, by omega⟩
  have hmul := L.card_center_quotient
  rw [hcard] at hmul
  rcases L.center_card_order12 hcard hnil with hc | hc | hc | hc
  · rw [hc] at hmul
    exact Or.inl ⟨hc, by omega⟩
  · exact Or.inr (Or.inr ⟨Or.inl hc, primeCase (Or.inl hc)⟩)
  · rw [hc] at hmul
    exact Or.inr (Or.inl ⟨hc, by omega⟩)
  · exact Or.inr (Or.inr ⟨Or.inr hc, primeCase (Or.inr hc)⟩)

theorem marked_quotient_of_order24 [Finite X] (hcard : Nat.card X = 24)
    (hnil : L.CentrallyNilpotent) (H : AddSubgroup L.Center) (hH : Nat.card H = 2) :
    Nat.card (Congruence.centralOrbit H).Carrier = 12 ∧
      (Congruence.centralOrbit H).quotient.CentrallyNilpotent := by
  have hmul := L.card_central_quotient H
  rw [hcard, hH] at hmul
  exact ⟨by omega, (L.nilpotent_central_quotient_iff H).mpr hnil⟩

end Loop
end NilpotentLoops
