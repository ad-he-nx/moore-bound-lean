module

/- Adapted from Chen Yanxi, pollock-octahedral-conjecture, Apache-2.0.
Local changes include qualified imports for the combined Lean project. -/
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Tactic.Positivity

@[expose] public section


set_option autoImplicit false

namespace Octahedral

/-- One linear correction when the derivative is a unit. -/
theorem adjust {p D u m a : ℕ} (hp : Nat.Prime p) (ha : ¬ p ∣ a) (h : u ≡ m [MOD D]) :
    ∃ t : ℕ, u + D * (a * t) ≡ m [MOD D*p] := by
  let : Fact p.Prime := ⟨hp⟩
  let v : ZMod p := (↑(m / D) - ↑(u / D) : ZMod p) / a
  have hna : (a : ZMod p) ≠ 0 := by
    simpa only [Ne, ZMod.natCast_eq_zero_iff] using ha
  have hd : u / D + a * v.val ≡ m / D [MOD p] := by
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]
    dsimp [v]
    rw [mul_div_cancel₀ _ hna, add_sub_cancel]
  refine ⟨v.val,?_⟩
  have hh := (hd.mul_left' D).add_left (u % D)
  rw [mul_add, ← add_assoc, Nat.mod_add_div] at hh
  rwa [show u % D = m % D from h, Nat.mod_add_div] at hh

def eps (p : ℕ) := if p = 2 then 3 else 1

/-- Lift a single square term. At two the change to the variable uses
one fewer power of the prime than the change to its square. -/
theorem step_square {p k z m a x : ℕ} (hp : Nat.Prime p) (hk : eps p ≤ k)
    (ha : ¬ p ∣ a) (hx : ¬ p ∣ x) (h : z+a*x^2 ≡ m [MOD p^k]) :
    ∃ y : ℕ, (¬ p ∣ y) ∧ z+a*y^2 ≡ m [MOD p^(k+1)] := by
  have choice : ∃ r b : ℕ, p ∣ r ∧ p^(k+1) ∣ r^2 ∧ 2*r = p^k*b ∧ ¬ p ∣ b := by
    by_cases h2 : p = 2
    · subst p
      have h3 : 3 ≤ k := hk
      refine ⟨2^(k-1),1,dvd_pow_self _ (by omega),?_,?_,by decide⟩
      · rw [← pow_mul]
        exact pow_dvd_pow _ (by omega)
      · rw [mul_one, ← pow_succ', Nat.sub_add_cancel (by omega)]
    · have h1 : 1 ≤ k := by simpa [eps,h2] using hk
      refine ⟨p^k,2,dvd_pow_self _ (by omega),?_,mul_comm ..,?_⟩
      · rw [← pow_mul]
        exact pow_dvd_pow _ (by omega)
      · intro he
        exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp he)
  obtain ⟨r,b,hr,hr2,hb,hu⟩ := choice
  have hax : ¬p ∣ b*(a*x) := by
    rw [hp.dvd_mul, hp.dvd_mul]
    exact fun he => he.elim hu (fun hh => hh.elim ha hx)
  obtain ⟨t,ht⟩ := adjust hp hax h
  refine ⟨x+r*t,?_,?_⟩
  · intro h'
    exact hx ((Nat.dvd_add_iff_left (dvd_mul_of_dvd_left hr t)).mpr h')
  · rw [pow_succ] at hr2 ⊢
    rw [show z+a*(x+r*t)^2 = z+a*x^2+(2*r)*(a*x*t)+r^2*(a*t^2) by ring, hb,
        show p^k*b*(a*x*t) = p^k*(b*(a*x)*t) by ring]
    exact (Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left hr2 _)).trans ht

/-- A square root modulo the small initial power lifts to any precision
when the starting root and multiplier are both units. -/
theorem square_lift {p z m a : ℕ} (hp : Nat.Prime p) (ha : ¬ p ∣ a)
    (h : z+a ≡ m [MOD p^eps p]) (n : ℕ) :
    ∃ y : ℕ, z+a*y^2 ≡ m [MOD p^n] := by
  have aux (k : ℕ) : ∃ x : ℕ, (¬p ∣ x) ∧ z+a*x^2 ≡ m [MOD p^(eps p + k)] := by
    induction k with
    | zero =>
      refine ⟨1,hp.not_dvd_one,?_⟩
      simpa only [one_pow, mul_one, Nat.add_zero] using h
    | succ k ih =>
      obtain ⟨x,hx,he⟩ := ih
      exact step_square hp (Nat.le_add_right _ _) ha hx he
  obtain ⟨x,_,hx⟩ := aux n
  exact ⟨x,hx.of_dvd (pow_dvd_pow p (Nat.le_add_left n _))⟩

/-- A ternary diagonal congruence. -/
def HasMod (A B C m d : ℕ) : Prop :=
  ∃ x y z : ℕ, A*x^2+B*y^2+C*z^2 ≡ m [MOD d]

theorem scale_mod {A B C m d : ℕ} (h : HasMod A B C m d) (t : ℕ) :
    HasMod A B C (m*t^2) d := by
  obtain ⟨x,y,z,e⟩ := h
  refine ⟨x*t,y*t,z*t,?_⟩
  convert e.mul_right (t^2) using 1
  ring

/-- A solution at precision k + eps p suffices for a target of order k.
Scale all coordinates by one unit, after factoring p^k from the value. -/
theorem unit_lift {A B C p m k : ℕ} (hp : Nat.Prime p)
    (hm : ¬p ∣ m) (h : HasMod A B C (p^k*m) (p^(k+eps p))) (n : ℕ) :
    HasMod A B C (p^k*m) (p^n) := by
  obtain ⟨x,y,z,he⟩ := h
  rw [pow_add] at he
  have hd := (he.dvd_iff (dvd_mul_right (p^k) (p^eps p))).mpr (dvd_mul_right _ _)
  obtain ⟨a,ha⟩ := hd
  rw [ha] at he
  have h1 := Nat.ModEq.mul_left_cancel' (pow_ne_zero k hp.ne_zero) he
  have pos : 0 < eps p := by unfold eps; split <;> decide
  have hu : ¬p ∣ a := fun e => hm ((h1.dvd_iff (dvd_pow_self p (by omega))).mp e)
  obtain ⟨u,eu⟩ := square_lift (z:=0) hp hu (by simpa using h1) n
  rw [zero_add] at eu
  refine ⟨x*u,y*u,z*u,?_⟩
  rw [show A*(x*u)^2+B*(y*u)^2+C*(z*u)^2 =
      (A*x^2+B*y^2+C*z^2)*u^2 by ring, ha, mul_assoc]
  exact eu.mul_left _

/-- Consecutive valuations in the large-order case are brought back to
the tested range by removing squares. -/
theorem all_precision {A B C p t m : ℕ} (hp : Nat.Prime p)
    (check : ∀ r : ℕ, r < p^(t+1+eps p) → r%p^t = m%p^t →
      HasMod A B C r (p^(t+1+eps p))) (n : ℕ) :
    HasMod A B C m (p^n) := by
  by_cases hz : m = 0
  · exact ⟨0,0,0,by simp [hz,Nat.ModEq]⟩
  obtain ⟨k,u,hu,hm⟩ := Nat.exists_eq_pow_mul_and_not_dvd hz p hp.ne_one
  let e := (k-t)/2
  let l := k-2*e
  have lower : k ≤ t ∨ t ≤ l := by unfold l e; omega
  have upper : l ≤ t+1 := by unfold l e; omega
  have eq : m = p^l*u*(p^e)^2 := by
    rw [hm, ← pow_mul, mul_right_comm, ← pow_add, mul_comm e 2,
      show l+2*e = k by unfold l e; omega]
  have hclass : (p^l*u)%p^t = m%p^t := by
    rcases lower with h | h
    · have le : l = k := by unfold l e; omega
      rw [le,hm]
    · have hd : p^t ∣ p^l*u := dvd_mul_of_dvd_left (pow_dvd_pow _ h) _
      rw [eq, Nat.mod_eq_zero_of_dvd hd,
          Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hd _)]
  let d := p^(t+1+eps p)
  have hl : p^t ∣ d := pow_dvd_pow _ (by omega)
  have hfull : HasMod A B C (p^l*u) d := by
    obtain ⟨x,y,z,hx⟩ := check ((p^l*u)%d) (Nat.mod_lt _ (pow_pos hp.pos _))
      ((Nat.mod_mod_of_dvd _ hl).trans hclass)
    exact ⟨x,y,z,hx.trans (Nat.mod_modEq _ _)⟩
  have hlow : HasMod A B C (p^l*u) (p^(l+eps p)) := by
    obtain ⟨x,y,z,hx⟩ := hfull
    exact ⟨x,y,z,hx.of_dvd (pow_dvd_pow _ (by omega))⟩
  rw [eq]
  exact scale_mod (unit_lift hp hu hlow n) (p^e)

end Octahedral
