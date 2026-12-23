module

public import PreprintProofs.Pollock.Forms
public import PreprintProofs.Chen.RegularTransfer

@[expose] public section


/-!
§5. For each of 2, 3, 5 and 7 use the all-lifts test of Chen's
PrecisionLift in place of a recursive search for nonsingular lifts.
Only the four residue classes of the actual target are needed.
-/
namespace Pollock
open Octahedral

def Form.Regular (F : Form) := DiagonalRegular F.a F.b F.c

def AllLifts (F : Form) (δ p t : ℕ) (u : ℤ) : Prop :=
  let d := p^(t+1+eps p)
  ∀ r : ℕ, r < d → u ≡ (r:ℤ) [ZMOD (p:ℤ)^t] →
    ∃ x y z : ℕ, x < d ∧ y < d ∧ z < d ∧
      (δ*(F.a*x^2+F.b*y^2+F.c*z^2)) % d = r

/-- Only divisibility and bounded residue tests. Each exponent in the
prime support of δabc must be ≤ 32, a sufficient, explicit bound. -/
structure Local (F : Form) (δ : ℕ) (r : Residues) : Prop where
  pos : 0 < δ
  factors : (δ*F.a)*(δ*F.b)*(δ*F.c) ∣ 210^32
  two : AllLifts F δ 2 5 r.binary
  three : AllLifts F δ 3 2 r.ternary
  five : AllLifts F δ 5 1 r.aux
  seven : AllLifts F δ 7 1 r.aux

theorem AllLifts.sound {F : Form} {δ p t m : ℕ} {u : ℤ}
    (h : AllLifts F δ p t u) (hp : Nat.Prime p)
    (hu : u ≡ m [ZMOD (p:ℤ)^t]) (k : ℕ) :
    HasMod (δ*F.a) (δ*F.b) (δ*F.c) m (p^k) := by
  apply finite_lifts (t:=t) hp _ k
  intro r hr he
  have hc : (m:ℤ) ≡ r [ZMOD (p:ℤ)^t] := by
    rw [← Nat.cast_pow]
    exact Int.natCast_modEq_iff.mpr (show m ≡ r [MOD p^t] from he.symm)
  exact h r hr (hu.trans hc)

theorem Local.represent {F : Form} {δ : ℕ} {r : Residues} {T : ℤ}
    (h : Local F δ r) (reg : F.Regular) (ht : 0 ≤ T) (hr : r.accepts T) :
    ∃ x y z : ℤ, 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧
      T = δ * quad F.a F.b F.c x y z := by
  obtain ⟨m,rfl⟩ : ∃ m : ℕ, T = m := ⟨T.toNat,(Int.toNat_of_nonneg ht).symm⟩
  have loc : ∀ d : ℕ, 0 < d → HasMod (δ*F.a) (δ*F.b) (δ*F.c) m d := by
    apply all_moduli
    intro p hp k
    by_cases h2 : p = 2
    · subst p
      exact h.two.sound (by decide) hr.1 k
    by_cases h3 : p = 3
    · subst p
      exact h.three.sound (by decide) hr.2.1 k
    by_cases h5 : p = 5
    · subst p
      exact h.five.sound (by decide) (Int.ModEq.of_dvd (by decide) hr.2.2) k
    by_cases h7 : p = 7
    · subst p
      exact h.seven.sound (by decide) (Int.ModEq.of_dvd (by decide) hr.2.2) k
    have nd : ¬ p ∣ 210 := by
      rw [show 210 = 2*3*5*7 by rfl, hp.dvd_mul, hp.dvd_mul, hp.dvd_mul,
        Nat.prime_dvd_prime_iff_eq hp Nat.prime_two,
        Nat.prime_dvd_prime_iff_eq hp Nat.prime_three,
        Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5),
        Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7)]
      exact fun he => he.elim (fun x => x.elim (fun y => y.elim h2 h3) h5) h7
    have nf : ¬p ∣ (δ*F.a)*(δ*F.b)*(δ*F.c) :=
      fun he => nd (hp.dvd_of_dvd_pow (he.trans h.factors))
    rw [hp.dvd_mul, hp.dvd_mul] at nf
    exact good_prime hp h2 (fun e => nf (.inl (.inl e)))
      (fun e => nf (.inl (.inr e))) (fun e => nf (.inr e)) m k
  obtain ⟨x,y,z,eq⟩ := scale_regular reg h.pos loc
  refine ⟨x,y,z,by positivity,by positivity,by positivity,?_⟩
  unfold quad
  exact_mod_cast eq

end Pollock
