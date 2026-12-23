module

public import NilpotentLoops.RigidTower
public import NilpotentLoops.TowerConjugacy

/-! The identity lower relabeling has a closed contribution. Its permissible
upper shifts are exactly the binary homomorphisms from the bottom loop. -/

@[expose] public section

namespace NilpotentLoops.Tower

open FixedSystem

variable {X : Type} {Q : Loop X}

abbrev BitHom (Q : Loop X) := {s : X → Bit // AdditiveBit Q s}

theorem bitHom_one (s : BitHom Q) : s.1 Q.one = 0 := by
  have h := s.2 Q.one Q.one
  rw [Q.one_mul,bit_add_self] at h
  exact h

def identityShift (s : BitHom Q) : UpperShifts Q :=
  ⟨fun x => s.1 x.1, bitHom_one s⟩

theorem identity_shift_fixed (h : Data Q) (s : BitHom Q) : pureUpper (identityShift s) • h = h := by
  apply (fixed_iff _ _).mpr
  constructor
  · exact (lower_push_eq_iff _ _).mp (one_smul (Relabel.All Q Bit) h.1.1)
  · intro x y
    change h.2.eval ((1 : Relabel.All Q Bit).apply x) ((1 : Relabel.All Q Bit).apply y) -
      h.2.eval x y = s.1 (Q.mul x.1 y.1) - s.1 x.1 - s.1 y.1
    rw [Relabel.one_apply,Relabel.one_apply,sub_self,s.2,add_sub_cancel_left,sub_self]

theorem fixed_identityShift (z : X) (hz : Q.Central z) (hnz : z ≠ Q.one) (h : Data Q)
    (t : UpperShifts Q) (hf : pureUpper t • h = h) : ∃ s : BitHom Q, identityShift s = t := by
  have hu := ((fixed_iff _ _).mp hf).2
  have ht : AdditiveBit h.1.1.extension t.1 := by
    intro x y
    have he := hu x y
    change h.2.eval ((1 : Relabel.All Q Bit).apply x) ((1 : Relabel.All Q Bit).apply y) -
      h.2.eval x y = t.1 (h.1.1.extension.mul x y) - t.1 x - t.1 y at he
    rw [Relabel.one_apply, Relabel.one_apply, sub_self] at he
    linear_combination -he
  obtain ⟨hf,hs⟩ := extensionBit_factors h.1 z hz hnz t.1 t.2 ht
  refine ⟨⟨fun x => t.1 (x,0),hs⟩, Subtype.ext (funext fun ⟨x,a⟩ => ?_)⟩
  exact (hf x a).symm

noncomputable def identityMassEquiv (z : X) (hz : Q.Central z) (hnz : z ≠ Q.one) :
    (Σ t : UpperShifts Q, MulAction.fixedBy (Data Q) (pureUpper t)) ≃ BitHom Q × Data Q := by
  let forward (s : BitHom Q × Data Q) : Σ t : UpperShifts Q, MulAction.fixedBy (Data Q) (pureUpper t) :=
    ⟨identityShift s.1,⟨s.2,identity_shift_fixed s.2 s.1⟩⟩
  refine (Equiv.ofBijective forward ⟨?_,?_⟩).symm
  · intro a b he
    have ht := congrArg (fun u : Σ t : UpperShifts Q, MulAction.fixedBy (Data Q) (pureUpper t) => u.1.1) he
    have hh := congrArg (fun u : Σ t : UpperShifts Q, MulAction.fixedBy (Data Q) (pureUpper t) => u.2.1) he
    exact Prod.ext (Subtype.ext (funext fun x => congrFun ht (x,0))) hh
  · rintro ⟨t,h,hf⟩
    obtain ⟨s,hs⟩ := fixed_identityShift z hz hnz h t hf
    refine ⟨(s,h),?_⟩
    subst t
    rfl

variable [Fintype X] [DecidableEq X] {n m : Nat}

theorem identity_mass (l : PointLabels Q.one n) (p : PointLabels (Q.one,(0 : Bit)) m)
    (z : X) (hz : Q.Central z) (hnz : z ≠ Q.one) :
    ((shifts p).values.map fun s => fixedCount l p (pureUpper s)).sum =
      Nat.card (BitHom Q) * Nat.card (Data Q) := by
  have : Finite (Data Q) := data_finite
  simp_rw [fixedCount_eq_card]
  rw [← (shifts p).sigma_card (fun s => MulAction.fixedBy (Data Q) (pureUpper s)),
    Nat.card_congr (identityMassEquiv z hz hnz),Nat.card_prod]

end NilpotentLoops.Tower
