module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

@[expose] public section


/-! Octahedral numbers and sums with zero allowed. -/
namespace Pollock

def oct (n : ℕ) : ℕ := (2*n^3+n)/3

def Rep (k N : ℕ) : Prop := ∃ x : Fin k → ℕ, N = ∑ i, oct (x i)

def Band (k A D : ℕ) : Prop := ∀ n : ℕ, A ≤ n → n ≤ D → Rep k n

theorem add {k n : ℕ} (h : Rep k n) (x : ℕ) : Rep (k+1) (oct x + n) := by
  obtain ⟨f,rfl⟩ := h
  refine ⟨Fin.cons x f, ?_⟩
  rw [Fin.sum_univ_succ]
  simp

theorem three_oct (n : ℕ) : 3 * oct n = 2*n^3+n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : 2*(n+1)^3+(n+1) = 3 * (oct n + (2*n^2+2*n+1)) := by
      rw [mul_add,ih]
      ring
    change 3 * ((2*(n+1)^3+(n+1))/3) = _
    rw [e,Nat.mul_div_cancel_left _ (by decide : 0 < 3)]

theorem step (n : ℕ) : oct (n+1) = oct n + (2*n^2+2*n+1) := by
  have hn := three_oct n
  have hs := three_oct (n+1)
  nlinarith only [hn, hs]

/-- Every gap between successive translates is bounded by the size of the
starting interval. The hypothesis is written without truncated subtraction. -/
theorem extend {k A D : ℕ} (h : Band k A D) (t : ℕ)
    (gap : 2*t^2 + A ≤ D + 2*t) : Band (k+1) A (D + oct t) := by
  induction t with
  | zero =>
    intro n lo hi
    have ho : oct 0 = 0 := rfl
    rw [ho,Nat.add_zero] at hi
    simpa only [ho,zero_add] using add (h n lo hi) 0
  | succ t ih =>
    intro n lo hi
    by_cases small : n ≤ D + oct t
    · exact ih (by nlinarith only [gap]) n lo small
    · have hstep := step t
      have g : 2*t^2 + 2*t + A ≤ D := by nlinarith only [gap]
      have hres : Rep k (n - oct (t+1)) := h _ (by omega) (by omega)
      have := add hres (t+1)
      rwa [Nat.add_sub_of_le (by omega : oct (t+1) ≤ n)] at this

theorem join {k a b c d : ℕ} (u : Band k a b) (v : Band k c d)
    (touch : c ≤ b+1) : Band k a d := by
  intro n lo hi
  by_cases hn : n ≤ b
  · exact u _ lo hn
  · exact v _ (by omega) hi

/-- The arithmetic of all three extensions, with the three *different*
lower endpoints from §2. -/
theorem draft_interval
    (four : Band 4 65285684 999999999999)
    (five : Band 5 11580 65285683)
    (six : Band 6 310 11579)
    (seven : Band 7 0 309) :
    Band 7 0 33009390397108264302240685243572420944 := by
  have a : Band 5 11580 235680479943148163 :=
    join five (extend four 707084 (by decide)) (by decide)
  have b : Band 6 310 26968026797671043314650069 :=
    join six (extend a 343278662 (by decide)) (by decide)
  exact join seven (extend b 3672058468875 (by decide)) (by decide)

/-- Sharpness at 17, without assuming the seven-term conjecture. -/
theorem six_impossible : ¬ Rep 6 17 := by
  have choices : ∀ n, oct n ≤ 17 → oct n = 0 ∨ oct n = 1 ∨ oct n = 6 := by
    intro n h
    have h3 : n < 3 := by
      by_contra! hge
      have hpow : 3^3 ≤ n^3 := Nat.pow_le_pow_left hge 3
      have := three_oct n
      omega
    have : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    rcases this with rfl | rfl | rfl <;> decide
  rintro ⟨f,h⟩
  have all (i : Fin 6) := choices (f i) (by
    rw [h]
    exact Finset.single_le_sum (f := fun j => oct (f j)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))
  have a := all 0
  have b := all 1
  have c := all 2
  have d := all 3
  have e := all 4
  have g := all 5
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, Nat.add_zero,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two] at h
  change 17 = oct (f 0) + (oct (f 1) + (oct (f 2) + (oct (f 3) + (oct (f 4) + oct (f 5))))) at h
  omega

end Pollock
