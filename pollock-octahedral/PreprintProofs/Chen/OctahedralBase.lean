module

/- Adapted from Chen Yanxi, pollock-octahedral-conjecture, Apache-2.0.
Local changes include qualified imports for the combined Lean project. -/
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section


set_option autoImplicit false

namespace Octahedral

def octahedral (n : ℕ) := n * (2*n^2+1) / 3

theorem oct_step (i : ℕ) :
    octahedral (i+1) = octahedral i + (2*i*(i+1)+1) := by
  unfold octahedral
  have eq : (i+1) * (2*(i+1)^2+1) = i*(2*i^2+1) + 3*(2*i*(i+1)+1) := by ring
  rw [eq, Nat.add_mul_div_left _ _ (by decide : 0 < 3)]

theorem oct_scale (i : ℕ) : 3*octahedral i = 2*i^3+i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [oct_step,mul_add,ih]; ring

theorem oct_pair (a x : ℕ) (h : x ≤ a) :
    octahedral (a+x) + octahedral (a-x) = 2*octahedral a + 4*a*x^2 := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left]
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
  rw [mul_add,oct_scale,oct_scale,mul_add 3 (2*octahedral _),mul_left_comm 3 2,oct_scale]
  ring

theorem pos_cons {k n : ℕ} (h : ∃ f : Fin k → ℕ,
    (∀ j, 0 < f j) ∧ n = ∑ j, octahedral (f j)) (i : ℕ) (hi : 0 < i) :
    ∃ f : Fin (k+1) → ℕ, (∀ j, 0 < f j) ∧ octahedral i+n = ∑ j, octahedral (f j) := by
  obtain ⟨f,hf,rfl⟩ := h
  refine ⟨Fin.cons i f, ?_, ?_⟩
  · intro j
    cases j using Fin.cases with
    | zero => simpa using hi
    | succ t => simpa using hf t
  · rw [Fin.sum_univ_succ]
    simp

theorem pos_pairs (u a b c x y z : ℕ)
    (hu : 0 < u) (hx : x < a) (hy : y < b) (hz : z < c) :
    ∃ f : Fin 7 → ℕ, (∀ j, 0 < f j) ∧
      octahedral u + 2*(octahedral a + octahedral b + octahedral c) +
        4*(a*x^2+b*y^2+c*z^2) = ∑ j, octahedral (f j) := by
  have h0 : ∃ f : Fin 0 → ℕ, (∀ j, 0 < f j) ∧ 0 = ∑ j, octahedral (f j) :=
    ⟨fun _ => 1, fun _ => Nat.zero_lt_one, by simp⟩
  have h := pos_cons (pos_cons (pos_cons (pos_cons (pos_cons (pos_cons (pos_cons h0 u hu)
    (a-x) (by omega)) (a+x) (by omega)) (b-y) (by omega)) (b+y) (by omega))
    (c-z) (by omega)) (c+z) (by omega)
  obtain ⟨f,hf,he⟩ := h
  refine ⟨f,hf,?_⟩
  rw [← he]
  linarith only [oct_pair a x hx.le, oct_pair b y hy.le, oct_pair c z hz.le]

theorem force_coord {f a x m t : ℕ} (hf : a ≤ f) (hx : f*x^2 ≤ m) (hm : m < a^3*t^2) :
    x < f*t := by
  by_contra! h
  apply not_le_of_gt hm
  calc
    a^3*t^2 = a*(a*t)^2 := by ring
    _ ≤ f*x^2 := Nat.mul_le_mul hf (Nat.pow_le_pow_left ((Nat.mul_le_mul_right t hf).trans h) 2)
    _ ≤ m := hx

theorem from_form {n u f g i t a x y z m : ℕ}
    (hu : 0 < u) (hf : a ≤ f) (hg : a ≤ g) (hi : a ≤ i)
    (he : m = f*x^2 + g*y^2 + i*z^2)
    (hn : n = octahedral u + 2*(octahedral (f*t) + octahedral (g*t) +
        octahedral (i*t)) + 4*t*m)
    (hh : n < octahedral u + 2*(octahedral (f*t) + octahedral (g*t) +
        octahedral (i*t)) + 4*a^3*t^3) :
    ∃ k : Fin 7 → ℕ, (∀ j, 0 < k j) ∧ n = ∑ j, octahedral (k j) := by
  have hm : m < a^3*t^2 := by
    by_contra! h
    linarith only [hh,hn,Nat.mul_le_mul_left (4*t) h]
  have h1 : x < f*t := force_coord hf (by omega) hm
  have h2 : y < g*t := force_coord hg (by omega) hm
  have h3 : z < i*t := force_coord hi (by omega) hm
  obtain ⟨k,hk,hs⟩ := pos_pairs u (f*t) (g*t) (i*t) x y z hu h1 h2 h3
  refine ⟨k,hk,?_⟩
  rw [← hs,hn,he]
  ring

end Octahedral
