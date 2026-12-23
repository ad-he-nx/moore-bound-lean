module

public import NilpotentLoops.Automorphisms

/-! Index the previously proved flag inversion by the orders of the
subgroups in each flag. These are the seven rows of the paper. -/

@[expose] public section

namespace NilpotentLoops

open scoped BigOperators

namespace FlagProfile

variable {X : Type*} (L : Loop X)

abbrev Subgroups := AddSubgroup (L.centralTorsion 2)
abbrev Chain := Flag (Subgroups L)

noncomputable def orders (r : Chain L) : Finset Nat :=
  r.val.image (fun H : Subgroups L => Nat.card ↥H)

theorem card_preserved (g : Iso L L) (H : Subgroups L) :
    Nat.card ↥(g • H : Subgroups L) = Nat.card ↥H := by
  change Nat.card (H.map (g.torsionEquiv 2).toAddMonoidHom) = _
  exact (Nat.card_congr (H.equivMapOfInjective (g.torsionEquiv 2).toAddMonoidHom
    (g.torsionEquiv 2).injective).toEquiv).symm

theorem orders_map (g : Iso L L) (r : Chain L) :
    orders L (Flag.map (Flag.orderPerm (L.torsionSubgroup_mono 2) g) r) = orders L r := by
  classical
  ext k
  unfold orders
  simp only [Flag.map, Finset.mem_image, Finset.mem_map]
  constructor
  · rintro ⟨W, ⟨H,hH,rfl⟩,hk⟩
    exact ⟨H, hH, (card_preserved L g H).symm.trans hk⟩
  · rintro ⟨H,hH,hk⟩
    exact ⟨_, ⟨H,hH,rfl⟩, (card_preserved L g H).trans hk⟩

noncomputable def profile : L.TwoFlagOrbits → Finset Nat :=
  Quotient.lift (orders L) (fun a b h => by
    obtain ⟨g,rfl⟩ := (Flag.orbitRel_iff (L.torsionSubgroup_mono 2) a b).mp h
    exact (orders_map L g a).symm)

theorem orders_card [Finite X] (s : Chain L) : (orders L s).card = s.val.card := by
  classical
  apply Finset.card_image_of_injOn
  intro H hH K hK hc
  by_contra hn
  rcases s.2.2.2 hH hK hn with hle | hle
  · exact hn (AddSubgroup.eq_of_le_of_card_ge hle hc.ge)
  · exact hn (AddSubgroup.eq_of_le_of_card_ge hle hc.le).symm

theorem sign_eq [Finite X] (q : L.TwoFlagOrbits) :
    Flag.orbitSign (L.torsionSubgroup_mono 2) q = (-1 : Int) ^ ((profile L q).card - 1) := by
  refine Quotient.inductionOn q fun s => ?_
  change (-1 : Int) ^ (s.val.card - 1) = (-1 : Int) ^ ((orders L s).card - 1)
  rw [orders_card]

def allowed : Finset (Finset Nat) := ({2,4,8} : Finset Nat).powerset.erase ∅

theorem seven : allowed = {{2},{4},{2,4},{8},{2,8},{4,8},{2,4,8}} := by decide

theorem profile_mem [Finite X] (hcard : Nat.card X = 24) (q : L.TwoFlagOrbits) :
    profile L q ∈ allowed := by
  classical
  refine Quotient.inductionOn q fun s => ?_
  change orders L s ∈ allowed
  have hn : (orders L s).Nonempty := s.2.1.image _
  rw [allowed, Finset.mem_erase, Finset.mem_powerset]
  refine ⟨hn.ne_empty, ?_⟩
  intro j hj
  obtain ⟨H,hH,rfl⟩ := Finset.mem_image.mp hj
  obtain ⟨k,hk,hv⟩ := L.central_two_rank_le_three hcard
  have hd := AddSubgroup.card_addSubgroup_dvd_card H
  rw [hv] at hd
  obtain ⟨r,hr,hrr⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  have hp : 1 < Nat.card ↥H := (AddSubgroup.one_lt_card_iff_ne_bot H).mpr
    (fun h => s.2.2.1 (h ▸ hH))
  have h0 : r ≠ 0 := by rintro rfl; simp [hrr] at hp
  have hr' : r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases hr' with h | h | h <;> (rw [hrr, h]; decide)

noncomputable def coefficient [Finite X] (p : Finset Nat) : Int := by
  classical
  exact ∑ q : L.TwoFlagOrbits, if profile L q = p then 1 else 0

theorem weight [Finite X] (hcard : Nat.card X = 24) :
    L.twoFlagWeight = ∑ p ∈ allowed, (-1 : Int) ^ (p.card-1) * coefficient L p := by
  classical
  simp only [coefficient, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  rw [sign_eq]
  have hc := profile_mem L hcard q
  rw [Finset.sum_eq_single (profile L q)]
  · simp
  · intro p _ hp
    simp [Ne.symm hp]
  · exact fun h => (h hc).elim

noncomputable def pure (R : Finset Nat) : Int :=
  ∑ q : UnmarkedClasses 24, coefficient (representative q) R

noncomputable def mixed (R : Finset Nat) : Int := by
  classical
  exact ∑ q : UnmarkedClasses 24, if (representative q).HasThreeMark then
    coefficient (representative q) R else 0

noncomputable def markedInvolutionCount : Int := pure {2}

theorem pure_eq : pureFlagSignedCount =
    ∑ p ∈ allowed, (-1 : Int) ^ (p.card-1) * pure p := by
  classical
  simp only [pureFlagSignedCount, pure, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  exact weight (representative q) (by simp)

theorem mixed_eq : mixedFlagSignedCount =
    ∑ p ∈ allowed, (-1 : Int) ^ (p.card-1) * mixed p := by
  classical
  simp only [mixedFlagSignedCount, mixed, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  by_cases h : (representative q).HasThreeMark
  · simp only [h, ite_true]
    exact weight (representative q) (by simp)
  · simp [h]

theorem unmark_by_profiles :
    (nilpotentClassCount 24 : Int) =
      threeMarkCount +
        (∑ p ∈ allowed, (-1 : Int) ^ (p.card-1) * pure p) -
        (∑ p ∈ allowed, (-1 : Int) ^ (p.card-1) * mixed p) := by
  rw [order24_unmark, pure_eq, mixed_eq]

end FlagProfile
end NilpotentLoops
