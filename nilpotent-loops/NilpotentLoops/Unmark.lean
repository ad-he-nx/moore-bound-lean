module

public import NilpotentLoops.CenterArithmetic
public import NilpotentLoops.Flags
public import Mathlib.Algebra.Group.Subgroup.Map

/-! The signed flag count on ordinary loop classes. -/

@[expose] public section

namespace NilpotentLoops

open scoped BigOperators

universe u v

namespace Iso

variable {X : Type u} {Y : Type v} {L : Loop X} {K : Loop Y}

def centerEquiv (e : Iso L K) : L.Center ≃+ K.Center where
  toFun x := ⟨e x, (e.central_iff _).mpr x.2⟩
  invFun y := ⟨e.symm y, (e.symm.central_iff _).mpr y.2⟩
  left_inv x := Subtype.ext (e.toEquiv.symm_apply_apply x)
  right_inv y := Subtype.ext (e.toEquiv.apply_symm_apply y)
  map_add' x y := Subtype.ext (e.map_mul x y)

theorem maps_torsion (e : Iso L K) (p : Nat) {x : L.Center}
    (h : x ∈ L.centralTorsion p) : e.centerEquiv x ∈ K.centralTorsion p := by
  change p • x = 0 at h
  change p • (e.centerEquiv x) = 0
  rw [← map_nsmul, h, map_zero]

noncomputable def torsionEquiv (e : Iso L K) (p : Nat) :
    L.centralTorsion p ≃+ K.centralTorsion p where
  toFun x := ⟨e.centerEquiv x.1, e.maps_torsion p x.2⟩
  invFun y := ⟨e.symm.centerEquiv y.1, e.symm.maps_torsion p y.2⟩
  left_inv x := Subtype.ext (Subtype.ext (e.toEquiv.symm_apply_apply x.1))
  right_inv y := Subtype.ext (Subtype.ext (e.toEquiv.apply_symm_apply y.1))
  map_add' x y := Subtype.ext (e.centerEquiv.map_add x.1 y.1)

instance : One (Iso L L) := ⟨Iso.refl L⟩
instance : Mul (Iso L L) := ⟨fun g h => h.trans g⟩
instance : Inv (Iso L L) := ⟨Iso.symm⟩

@[simp] theorem one_apply (x : X) : (1 : Iso L L) x = x := rfl
@[simp] theorem mul_apply (g h : Iso L L) (x : X) : (g * h) x = g (h x) := rfl
@[simp] theorem inv_apply_apply (g : Iso L L) (x : X) : g⁻¹ (g x) = x :=
  g.toEquiv.symm_apply_apply x

instance : Group (Iso L L) :=
  Group.ofLeftAxioms
    (fun _ _ _ => Relabel.iso_ext (fun _ => rfl))
    (fun _ => Relabel.iso_ext (fun _ => rfl))
    (fun g => Relabel.iso_ext (inv_apply_apply g))

end Iso

namespace Loop

variable {X : Type u} (L : Loop X)

noncomputable instance torsionSubgroupAction (p : Nat) :
    MulAction (Iso L L) (AddSubgroup (L.centralTorsion p)) where
  smul g H := H.map (g.torsionEquiv p).toAddMonoidHom
  one_smul H := by
    change H.map ((1 : Iso L L).torsionEquiv p).toAddMonoidHom = H
    have h : ((1 : Iso L L).torsionEquiv p).toAddMonoidHom = AddMonoidHom.id _ :=
      AddMonoidHom.ext fun _ => rfl
    rw [h, AddSubgroup.map_id]
  mul_smul g h H := by
    change H.map ((g * h).torsionEquiv p).toAddMonoidHom =
      (H.map (h.torsionEquiv p).toAddMonoidHom).map (g.torsionEquiv p).toAddMonoidHom
    rw [AddSubgroup.map_map]
    congr 1

theorem torsionSubgroup_mono (p : Nat) (g : Iso L L) :
    Monotone (fun H : AddSubgroup (L.centralTorsion p) => g • H) :=
  fun _ _ h => AddSubgroup.map_mono h

abbrev TwoFlagOrbits := Flag.Orbits (L.torsionSubgroup_mono 2)

noncomputable instance [Finite X] : Fintype L.TwoFlagOrbits := by
  classical
  have : Finite (AddSubgroup (L.centralTorsion 2)) :=
    Finite.of_injective (fun H : AddSubgroup (L.centralTorsion 2) =>
      (H : Set (L.centralTorsion 2))) SetLike.coe_injective
  let _ := Fintype.ofFinite (AddSubgroup (L.centralTorsion 2))
  exact Quotient.fintype _

noncomputable def twoFlagWeight [Finite X] : Int :=
  ∑ q : L.TwoFlagOrbits, Flag.orbitSign (L.torsionSubgroup_mono 2) q

theorem twoFlagWeight_eq_of_mark [Finite X] {H : AddSubgroup L.Center}
    (hH : Nat.card H = 2) : L.twoFlagWeight = 1 := by
  apply Flag.signed_orbits_of_nonzero
  intro h
  have hcard : Nat.card (L.centralTorsion 2) = 1 := by
    have hc := (AddSubgroup.eq_bot_iff_card (⊤ : AddSubgroup (L.centralTorsion 2))).mp h
    rw [← Nat.card_congr (AddSubgroup.topEquiv (G := L.centralTorsion 2)).toEquiv]
    exact hc
  let hle := L.le_centralTorsion_of_card H hH
  have hc := Nat.card_le_card_of_injective (AddSubgroup.inclusion hle)
      (AddSubgroup.inclusion_injective hle)
  rw [hH, hcard] at hc
  exact (by decide : ¬ 2 ≤ 1) hc

def HasThreeMark : Prop := ∃ H : AddSubgroup L.Center, Nat.card H = 3

end Loop

abbrev UnmarkedClasses (n : Nat) [NeZero n] := Quotient (isoSetoid n)

noncomputable instance (n : Nat) [NeZero n] : Fintype (UnmarkedClasses n) := by
  classical
  exact Quotient.fintype _

/-- The least amount of data needed from a representative of an unmarked class. -/
noncomputable def representative {n : Nat} [NeZero n] (q : UnmarkedClasses n) : Loop (Fin n) :=
  q.out.1.1

theorem representative_nilpotent {n : Nat} [NeZero n] (q : UnmarkedClasses n) :
    (representative q).CentrallyNilpotent :=
  q.out.2

noncomputable def threeMarkCount : Int := by
  classical
  exact ∑ q : UnmarkedClasses 24, if (representative q).HasThreeMark then 1 else 0

noncomputable def pureFlagSignedCount : Int :=
  ∑ q : UnmarkedClasses 24, (representative q).twoFlagWeight

noncomputable def mixedFlagSignedCount : Int := by
  classical
  exact ∑ q : UnmarkedClasses 24, if (representative q).HasThreeMark
    then (representative q).twoFlagWeight else 0

/-- Equation (4) in signed flag form. The central 3-mark is unique, so attaching
it contributes one copy of the same flag-orbit set for each eligible loop. -/
theorem order24_unmark :
    (nilpotentClassCount 24 : Int) =
      threeMarkCount + pureFlagSignedCount - mixedFlagSignedCount := by
  classical
  have hc : (nilpotentClassCount 24 : Int) = ∑ _q : UnmarkedClasses 24, (1 : Int) := by
    simp [nilpotentClassCount, UnmarkedClasses]
  rw [hc, threeMarkCount, pureFlagSignedCount, mixedFlagSignedCount,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro q _
  by_cases h3 : (representative q).HasThreeMark
  · simp [h3]
  · have hcard : Nat.card (Fin 24) = 24 := by simp
    have hcover := (representative q).central_prime_order24 hcard (representative_nilpotent q)
    obtain ⟨H, hH⟩ := hcover.resolve_right h3
    simp [h3, (representative q).twoFlagWeight_eq_of_mark hH]

end NilpotentLoops
