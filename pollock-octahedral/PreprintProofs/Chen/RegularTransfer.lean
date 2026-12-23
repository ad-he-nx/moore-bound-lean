module

/- Adapted from Chen Yanxi, pollock-octahedral-conjecture, Apache-2.0.
Local changes include qualified imports for the combined Lean project. -/
public import PreprintProofs.Chen.PrecisionLift
public import PreprintProofs.Chen.OctahedralLarge
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.Nat.Factorization.Induction

@[expose] public section


set_option autoImplicit false

namespace Octahedral

open Polynomial in
/-- At an odd prime where all the coefficients are units, use two
quadratics over the residue field and the third variable to lift. -/
theorem good_prime {A B C p : ℕ} (hp : Nat.Prime p) (h2 : p ≠ 2)
    (ha : ¬p ∣ A) (hb : ¬p ∣ B) (hc : ¬p ∣ C) (m n : ℕ) :
    HasMod A B C m (p^n) := by
  let : Fact p.Prime := ⟨hp⟩
  have aa : (A : ZMod p) ≠ 0 := by simpa only [Ne, ZMod.natCast_eq_zero_iff] using ha
  have bb : (B : ZMod p) ≠ 0 := by simpa only [Ne, ZMod.natCast_eq_zero_iff] using hb
  let f := Polynomial.C (A : ZMod p) * X^2
  let g := Polynomial.C (B : ZMod p) * X^2 - Polynomial.C ((m:ZMod p)-C)
  have hf : f.degree = 2 := degree_C_mul_X_pow 2 aa
  have hg : g.degree = 2 := by
    unfold g
    rw [degree_sub_C, degree_C_mul_X_pow 2 bb]
    · rfl
    rw [degree_C_mul_X_pow 2 bb]
    decide
  have hodd : Fintype.card (ZMod p) % 2 = 1 := by
    rw [ZMod.card]
    exact hp.eq_two_or_odd.resolve_left h2
  obtain ⟨x,y,he⟩ := FiniteField.exists_root_sum_quadratic hf hg hodd
  have hval : A*x.val^2+B*y.val^2+C ≡ m [MOD p^eps p] := by
    rw [show eps p = 1 by simp [eps,h2],pow_one]
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,ZMod.natCast_zmod_val]
    simp only [f,g,eval_sub,eval_C,eval_mul,eval_pow,eval_X] at he
    rw [← add_sub_assoc, sub_eq_zero] at he
    exact (eq_sub_iff_add_eq.mp he)
  obtain ⟨z,hz⟩ := square_lift hp hc hval n
  exact ⟨x.val,y.val,z,hz⟩

theorem crt_form {A B C m r s : ℕ} (hp : Nat.Coprime r s)
    (hr : HasMod A B C m r) (hs : HasMod A B C m s) : HasMod A B C m (r*s) := by
  obtain ⟨a,b,c,he⟩ := hr
  obtain ⟨d,e,f,hf⟩ := hs
  obtain ⟨x,hx,hx'⟩ := Nat.chineseRemainder hp a d
  obtain ⟨y,hy,hy'⟩ := Nat.chineseRemainder hp b e
  obtain ⟨z,hz,hz'⟩ := Nat.chineseRemainder hp c f
  refine ⟨x,y,z,(Nat.modEq_and_modEq_iff_modEq_mul hp).mp ?_⟩
  constructor
  · exact ((((hx.pow 2).mul_left A).add ((hy.pow 2).mul_left B)).add
      ((hz.pow 2).mul_left C)).trans he
  · exact ((((hx'.pow 2).mul_left A).add ((hy'.pow 2).mul_left B)).add
      ((hz'.pow 2).mul_left C)).trans hf

theorem all_moduli {A B C m : ℕ} (h : ∀ p : ℕ, Nat.Prime p → ∀ k, HasMod A B C m (p^k)) :
    ∀ d : ℕ, 0 < d → HasMod A B C m d := by
  refine Nat.recOnPrimeCoprime (motive := fun d => 0 < d → HasMod A B C m d)
    (by intro he; omega) (fun p k hp _ => h p hp k) ?_
  intro a b ha hb co xa xb _
  exact crt_form co (xa (by omega)) (xb (by omega))

/-- Regularity in its elementary congruence formulation. -/
def DiagonalRegular (A B C : ℕ) : Prop :=
  ∀ t : ℕ, (∀ d : ℕ, 0 < d → HasMod A B C t d) →
    ∃ X Y Z : ℕ, t = A*X^2+B*Y^2+C*Z^2

theorem scale_regular {A B C h m : ℕ} (reg : DiagonalRegular A B C) (hh : 0 < h)
    (loc : ∀ d : ℕ, 0 < d → HasMod (h*A) (h*B) (h*C) m d) :
    ∃ X Y Z : ℕ, m = h*(A*X^2+B*Y^2+C*Z^2) := by
  have hd : h ∣ m := by
    obtain ⟨x,y,z,he⟩ := loc h hh
    apply (he.dvd_iff (dvd_refl h)).mp
    exact ⟨A*x^2+B*y^2+C*z^2,by ring⟩
  obtain ⟨t,ht⟩ := hd
  have small (d : ℕ) (hpos : 0 < d) : HasMod A B C t d := by
    obtain ⟨x,y,z,he⟩ := loc (h*d) (Nat.mul_pos hh hpos)
    refine ⟨x,y,z,Nat.ModEq.mul_left_cancel' hh.ne' ?_⟩
    rw [← ht, show h*(A*x^2+B*y^2+C*z^2) = h*A*x^2+h*B*y^2+h*C*z^2 by ring]
    exact he
  obtain ⟨X,Y,Z,e⟩ := reg t small
  exact ⟨X,Y,Z,ht.trans (congrArg (h*·) e)⟩

/-- The 95 diagonal triples used by the computation. -/
def listed : List (ℕ × ℕ × ℕ) :=
    [
      (1,1,1),(1,1,2),(1,1,3),(1,1,4),(1,1,5),(1,1,6),(1,1,8),
      (1,1,9),(1,1,12),(1,1,16),(1,1,24),(1,2,2),(1,2,3),(1,2,4),
      (1,2,5),(1,2,6),(1,2,8),(1,2,10),(1,2,16),(1,2,32),(1,3,3),
      (1,3,4),(1,3,6),(1,3,9),(1,3,10),(1,3,12),(1,3,18),(1,3,30),
      (1,3,36),(1,4,4),(1,4,6),(1,4,8),(1,4,12),(1,4,16),(1,4,24),
      (1,4,36),(1,5,5),(1,5,8),(1,5,10),(1,5,25),(1,5,40),(1,6,6),
      (1,6,9),(1,6,16),(1,6,18),(1,6,24),(1,8,8),(1,8,16),(1,8,24),
      (1,8,32),(1,8,40),(1,8,64),(1,9,9),(1,9,12),(1,9,24),(1,10,30),
      (1,12,12),(1,16,16),(1,16,24),(1,16,48),(1,24,24),(1,24,72),(1,40,120),
      (1,48,144),(2,2,3),(2,3,3),(2,3,6),(2,3,8),(2,3,9),(2,3,12),
      (2,3,18),(2,3,48),(2,5,6),(2,5,10),(2,5,15),(2,6,9),(2,6,15),
      (3,3,4),(3,3,8),(3,4,4),(3,4,12),(3,4,36),(3,8,8),(3,8,12),
      (3,8,24),(3,8,48),(3,8,72),(3,10,30),(3,16,48),(3,40,120),(5,6,15),
      (5,8,24),(5,8,40),(8,9,24),(8,15,24)]

/-- The sole local-to-global input for the proof of H2, a restriction of
Jones and Pall, Acta Mathematica 70 (1939), Table I, p. 190. -/
def JonesPall : Prop :=
  ∀ A B C : ℕ, (A,B,C) ∈ listed → DiagonalRegular A B C

theorem listed_factors (A B C : ℕ) (h : (A,B,C) ∈ listed) :
    A*B*C ∣ 30^16 := by
  have exact_list : listed.all
      (fun t => decide (t.1*t.2.1*t.2.2 ∣ (30:ℕ)^16)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp exact_list _ h)

/-- A finite test for the scaled form, separating the precision from the
choice of list, scale and witness. -/
theorem finite_lifts {A B C h m p t : ℕ} (hp : Nat.Prime p)
    (check : ∀ r : ℕ, r < p^(t+1+eps p) → r%p^t = m%p^t →
      ∃ X Y Z : ℕ, X < p^(t+1+eps p) ∧ Y < p^(t+1+eps p) ∧ Z < p^(t+1+eps p) ∧
      (h*(A*X^2+B*Y^2+C*Z^2))%p^(t+1+eps p) = r) (n : ℕ) :
    HasMod (h*A) (h*B) (h*C) m (p^n) := by
  refine all_precision (t:=t) hp ?_ n
  intro r hr he
  obtain ⟨x,y,z,_,_,_,e⟩ := check r hr he
  refine ⟨x,y,z,?_⟩
  rw [show h*A*x^2+h*B*y^2+h*C*z^2 = h*(A*x^2+B*y^2+C*z^2) by ring]
  exact e.trans (Nat.mod_eq_of_lt hr).symm

theorem away_from_thirty {p : ℕ} (hp : Nat.Prime p)
    (h2 : p ≠ 2) (h3 : p ≠ 3) (h5 : p ≠ 5) {A B C h : ℕ}
    (ha : A*B*C ∣ 30^16) (hh : h ∣ 62208) (m n : ℕ) :
    HasMod (h*A) (h*B) (h*C) m (p^n) := by
  have h30 : ¬p ∣ 30 := by
    rw [show 30=2*3*5 by rfl, hp.dvd_mul, hp.dvd_mul,
        Nat.prime_dvd_prime_iff_eq hp Nat.prime_two,
        Nat.prime_dvd_prime_iff_eq hp Nat.prime_three,
        Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)]
    exact fun e => e.elim (fun z => z.elim h2 h3) h5
  have nh : ¬p ∣ h := fun e =>
    h30 (hp.dvd_of_dvd_pow (e.trans (hh.trans (by decide : 62208 ∣ (30:ℕ)^16))))
  have nu : ¬p ∣ A*B*C := fun e => h30 (hp.dvd_of_dvd_pow (e.trans ha))
  rw [hp.dvd_mul, hp.dvd_mul] at nu
  refine good_prime hp h2 ?_ ?_ ?_ m n
  · exact fun e => (hp.dvd_mul.mp e).elim nh (fun z => nu (.inl (.inl z)))
  · exact fun e => (hp.dvd_mul.mp e).elim nh (fun z => nu (.inl (.inr z)))
  · exact fun e => (hp.dvd_mul.mp e).elim nh (fun z => nu (.inr z))

theorem regular_input (reg : JonesPall) : H2 := by
  intro A B C h m hg hh two three five
  apply scale_regular (reg A B C hg) (Nat.pos_of_dvd_of_pos hh (by decide))
  apply all_moduli
  intro p hp n
  by_cases h2 : p = 2
  · subst p
    exact finite_lifts (t:=8) (h:=h) (A:=A) (B:=B) (C:=C) (m:=m) hp two n
  by_cases h3 : p = 3
  · subst p
    exact finite_lifts (t:=5) (h:=h) (A:=A) (B:=B) (C:=C) (m:=m) hp three n
  by_cases h5 : p = 5
  · subst p
    exact finite_lifts (t:=1) (h:=h) (A:=A) (B:=B) (C:=C) (m:=m) hp five n
  exact away_from_thirty hp h2 h3 h5 (listed_factors A B C hg) hh m n

end Octahedral
