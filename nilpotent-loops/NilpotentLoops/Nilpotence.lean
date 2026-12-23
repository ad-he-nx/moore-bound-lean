module

public import NilpotentLoops.Quotient
public import Mathlib.Data.Fintype.Pi

@[expose] public section

namespace NilpotentLoops

open Function

universe u v

namespace Loop

variable {X : Type u} {Y : Type v} (L : Loop X) {K : Loop Y}

/-- Congruence of the (n)-th term of the upper central series. Its identity
class is the preimage of the center of the previous quotient. -/
noncomputable def upper : Nat → Congruence L
  | 0 => Congruence.diagonal L
  | n + 1 => (upper n).next

/-- The upper central series reaches the whole loop in finitely many steps. -/
def CentrallyNilpotent : Prop := ∃ n : Nat, ∀ x y : X, (L.upper n).r x y

theorem upper_le_comap (f : Hom L K) (hf : Surjective f) (n : Nat) :
    L.upper n ≤ (K.upper n).comap f := by
  induction n with
  | zero => exact Congruence.diagonal_le _
  | succ n ih =>
    intro x y h
    exact ((K.upper n).next_comap_rel f hf x y).mp (Congruence.next_mono ih h)

theorem nilpotent_image (f : Hom L K) (hf : Surjective f) :
    L.CentrallyNilpotent → K.CentrallyNilpotent := by
  rintro ⟨n, hn⟩
  refine ⟨n, fun a b => ?_⟩
  obtain ⟨x, rfl⟩ := hf a
  obtain ⟨y, rfl⟩ := hf b
  exact L.upper_le_comap f hf n (hn x y)

theorem comap_upper_le (f : Hom L K) (hf : Surjective f) (m : Nat)
    (hker : (Congruence.diagonal K).comap f ≤ L.upper m) (n : Nat) :
    (K.upper n).comap f ≤ L.upper (m + n) := by
  induction n with
  | zero => exact hker
  | succ n ih =>
    intro x y h
    exact Congruence.next_mono ih (((K.upper n).next_comap_rel f hf x y).mpr h)

theorem nilpotent_of_image (f : Hom L K) (hf : Surjective f) (m : Nat)
    (hker : (Congruence.diagonal K).comap f ≤ L.upper m) :
    K.CentrallyNilpotent → L.CentrallyNilpotent := by
  rintro ⟨n, hn⟩
  exact ⟨m + n, fun x y => L.comap_upper_le f hf m hker n (hn (f x) (f y))⟩

theorem nilpotent_central_quotient_iff (H : AddSubgroup L.Center) :
    (Congruence.centralOrbit H).quotient.CentrallyNilpotent ↔ L.CentrallyNilpotent := by
  let C := Congruence.centralOrbit H
  exact ⟨L.nilpotent_of_image C.proj C.proj_surjective 1
    (fun {_ _} h => Congruence.centralOrbit_le_first H (C.mk_eq_mk.mp h)),
    L.nilpotent_image C.proj C.proj_surjective⟩

theorem central_nontrivial (hnil : L.CentrallyNilpotent) (hn : ∃ x : X, x ≠ L.one) :
    ∃ z : X, L.Central z ∧ z ≠ L.one := by
  classical
  by_contra h
  have only (z : X) (hz : L.Central z) : z = L.one := by
    by_contra hne
    exact h ⟨z, hz, hne⟩
  have upper_eq (n : Nat) : ∀ x y, (L.upper n).r x y → x = y := by
    induction n with
    | zero => exact fun _ _ hxy => hxy
    | succ n ih =>
      intro x y hxy
      obtain ⟨z, hz, hr⟩ := ((L.upper n).next_rel_iff x y).mp hxy
      have hc : L.Central z := ⟨fun a => ih _ _ (hz.commute a),
        fun a b => ih _ _ (hz.left_assoc a b), fun a b => ih _ _ (hz.mid_assoc a b),
        fun a b => ih _ _ (hz.right_assoc a b)⟩
      have he := ih _ _ hr
      simpa only [only z hc, L.one_mul] using he
  obtain ⟨x, hx⟩ := hn
  obtain ⟨n, hn⟩ := hnil
  exact hx (upper_eq n x L.one (hn x L.one))

end Loop

namespace Iso

variable {X : Type u} {Y : Type v} {L : Loop X} {K : Loop Y}

theorem nilpotent_iff (f : Iso L K) : L.CentrallyNilpotent ↔ K.CentrallyNilpotent :=
  ⟨L.nilpotent_image f.toHom f.toEquiv.surjective, K.nilpotent_image f.symm.toHom
    f.toEquiv.symm.surjective⟩

end Iso

/-- The thin type of all identity-normalized (n)-element loop laws. -/
abbrev NormalizedLoop (n : Nat) [NeZero n] := { L : Loop (Fin n) // L.one = 0 }

def nilpotentTables (n : Nat) [NeZero n] :=
  {L : NormalizedLoop n // L.1.CentrallyNilpotent}

def isoSetoid (n : Nat) [NeZero n] : Setoid (nilpotentTables n) where
  r A B := Nonempty (Iso A.1.1 B.1.1)
  iseqv := ⟨fun A => ⟨Iso.refl A.1.1⟩,
    fun ⟨f⟩ => ⟨f.symm⟩, fun ⟨f⟩ ⟨g⟩ => ⟨f.trans g⟩⟩

theorem normalized_mul_injective (n : Nat) [NeZero n] :
    Injective (fun L : NormalizedLoop n => L.1.mul) := by
  rintro ⟨⟨one, mul, hol, hor, hl, hr⟩, ho⟩
    ⟨⟨one', mul', hol', hor', hl', hr'⟩, ho'⟩ h
  cases h
  change one = 0 at ho
  change one' = 0 at ho'
  subst one
  subst one'
  rfl

noncomputable instance (n : Nat) [NeZero n] : Fintype (NormalizedLoop n) :=
  Fintype.ofInjective _ (normalized_mul_injective n)

noncomputable instance (n : Nat) [NeZero n] : Fintype (nilpotentTables n) := by
  classical
  exact Subtype.fintype _

noncomputable def nilpotentClassCount (n : Nat) [NeZero n] : Nat := by
  classical
  exact Fintype.card (Quotient (isoSetoid n))

/-- The order-24 statement of the preprint. This is the goal of the project. -/
def Order24Claim : Prop :=
  nilpotentClassCount 24 = 3403607706035071755872769704415660764414

end NilpotentLoops
