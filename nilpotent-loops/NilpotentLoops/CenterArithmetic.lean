module

public import NilpotentLoops.Extensions
public import Mathlib.GroupTheory.PGroup
public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.SetTheory.Cardinal.NatCard
public import Mathlib.GroupTheory.Coset.Card

@[expose] public section

namespace NilpotentLoops

universe u

namespace Loop

variable {X : Type u} (L : Loop X)

/-- Cardinality of the original loop as quotient size times central-kernel size. -/
theorem card_central_quotient (H : AddSubgroup L.Center) :
    Nat.card X = Nat.card (Congruence.centralOrbit H).Carrier * Nat.card H := by
  rw [← Nat.card_prod]
  exact (Nat.card_congr (Congruence.fiberEquiv H)).symm

theorem central_subgroup_card_dvd (H : AddSubgroup L.Center) : Nat.card H ∣ Nat.card X := by
  rw [L.card_central_quotient H]
  exact dvd_mul_left _ _

theorem center_card_dvd : Nat.card L.Center ∣ Nat.card X := by
  rw [← Nat.card_congr (AddSubgroup.topEquiv (G := L.Center)).toEquiv]
  exact L.central_subgroup_card_dvd ⊤

theorem one_lt_center_card [Finite X] (hn : 1 < Nat.card X)
    (h : L.CentrallyNilpotent) : 1 < Nat.card L.Center := by
  have : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp hn
  obtain ⟨x, hx⟩ := exists_ne L.one
  obtain ⟨z, hz, hne⟩ := L.central_nontrivial h ⟨x, hx⟩
  have : Nontrivial L.Center := ⟨⟨⟨z, hz⟩, 0, fun he => hne (congrArg Subtype.val he)⟩⟩
  exact Finite.one_lt_card

/-- The subgroup of the center killed by multiplication by (p). -/
noncomputable def centralTorsion (p : Nat) : AddSubgroup L.Center :=
  (nsmulAddMonoidHom p).ker

theorem centralTorsion_card_pow [Finite X] {p : Nat} (hp : p.Prime) :
    ∃ n : Nat, Nat.card (L.centralTorsion p) = p ^ n := by
  have pg : IsPGroup p (Multiplicative (L.centralTorsion p)) := by
    intro x
    refine ⟨1, ?_⟩
    change (p ^ 1) • Multiplicative.toAdd x = (0 : L.centralTorsion p)
    rw [pow_one]
    exact Subtype.ext (Multiplicative.toAdd x).2
  obtain ⟨n, hn⟩ := pg.exists_card_dvd_pow
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp hn
  exact ⟨k, hk⟩

theorem exists_central_subgroup_of_prime_dvd [Finite X] {p : Nat} (hp : p.Prime)
    (h : p ∣ Nat.card L.Center) : ∃ H : AddSubgroup L.Center, Nat.card H = p := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨z, hz⟩ := exists_prime_addOrderOf_dvd_card' p h
  exact ⟨AddSubgroup.zmultiples z, (Nat.card_zmultiples z).trans hz⟩

theorem le_centralTorsion_of_card {p : Nat} (H : AddSubgroup L.Center)
    (h : Nat.card H = p) : H ≤ L.centralTorsion p := by
  intro x hx
  have he := addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_natCard (⟨x, hx⟩ : H))
  change p • x = 0
  rw [← h]
  exact congrArg Subtype.val he

theorem centralTorsion_card_of_prime_dvd [Finite X] {p : Nat} (hp : p.Prime)
    (hd : p ∣ Nat.card L.Center) (hnd : ¬ p ^ 2 ∣ Nat.card X) :
    Nat.card (L.centralTorsion p) = p := by
  obtain ⟨H, hH⟩ := L.exists_central_subgroup_of_prime_dvd hp hd
  let hle := L.le_centralTorsion_of_card H hH
  have hp_le : p ≤ Nat.card (L.centralTorsion p) :=
    hH.symm.le.trans (Nat.card_le_card_of_injective (AddSubgroup.inclusion hle)
      (AddSubgroup.inclusion_injective hle))
  obtain ⟨n, hn⟩ := L.centralTorsion_card_pow hp
  have nlt : n < 2 := by
    by_contra h
    have hpow : p ^ 2 ∣ p ^ n := pow_dvd_pow _ (by omega)
    exact hnd (hpow.trans (hn ▸ L.central_subgroup_card_dvd (L.centralTorsion p)))
  have hne : n ≠ 0 := by
    rintro rfl
    rw [hn, pow_zero] at hp_le
    exact (Nat.not_lt_of_ge hp_le) hp.one_lt
  have he : n = 1 := by omega
  simpa [he] using hn

theorem unique_central_subgroup_of_prime_dvd [Finite X] {p : Nat} (hp : p.Prime)
    (hnd : ¬ p ^ 2 ∣ Nat.card X) {H : AddSubgroup L.Center} (h : Nat.card H = p) :
    H = L.centralTorsion p := by
  have hd : p ∣ Nat.card L.Center := by
    rw [← h]
    exact AddSubgroup.card_addSubgroup_dvd_card H
  apply AddSubgroup.eq_of_le_of_card_ge (L.le_centralTorsion_of_card H h)
  rw [L.centralTorsion_card_of_prime_dvd hp hd hnd, h]

theorem central_prime_order24 [Finite X] (hcard : Nat.card X = 24)
    (hnil : L.CentrallyNilpotent) :
    (∃ H : AddSubgroup L.Center, Nat.card H = 2) ∨
    (∃ H : AddSubgroup L.Center, Nat.card H = 3) := by
  have hd := L.center_card_dvd
  rw [hcard] at hd
  have hg := L.one_lt_center_card (by omega) hnil
  have hb := Nat.le_of_dvd (by decide : 0 < 24) hd
  have key : ∀ k : Fin 25, 1 < k.val → k.val ∣ 24 → 2 ∣ k.val ∨ 3 ∣ k.val := by decide
  rcases key ⟨Nat.card L.Center, by omega⟩ hg hd with ha | ha
  · exact Or.inl (L.exists_central_subgroup_of_prime_dvd Nat.prime_two ha)
  · exact Or.inr (L.exists_central_subgroup_of_prime_dvd Nat.prime_three ha)

theorem central_three_unique_order24 [Finite X] (hcard : Nat.card X = 24)
    {H K : AddSubgroup L.Center} (hh : Nat.card H = 3) (hk : Nat.card K = 3) :
    H = K := by
  have hnd : ¬ 3 ^ 2 ∣ Nat.card X := by rw [hcard]; decide
  exact (L.unique_central_subgroup_of_prime_dvd Nat.prime_three hnd hh).trans
    (L.unique_central_subgroup_of_prime_dvd Nat.prime_three hnd hk).symm

theorem central_two_rank_le_three [Finite X] (hcard : Nat.card X = 24) :
    ∃ n ≤ 3, Nat.card (L.centralTorsion 2) = 2 ^ n := by
  obtain ⟨n, hn⟩ := L.centralTorsion_card_pow Nat.prime_two
  refine ⟨n, ?_, hn⟩
  by_contra h
  have hpow : 2 ^ 4 ∣ 2 ^ n := pow_dvd_pow _ (by omega)
  have hd := L.central_subgroup_card_dvd (L.centralTorsion 2)
  rw [hcard, hn] at hd
  exact (by decide : ¬ 2 ^ 4 ∣ 24) (hpow.trans hd)

end Loop
end NilpotentLoops
