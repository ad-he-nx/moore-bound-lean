module

public import PreprintProofs.Pollock.Forms
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Data.Nat.Log

@[expose] public section


/-! Scale normalization. The common factor is 3 times a power of
two. All ratios and cells can then be checked by integral inequalities. -/
namespace Pollock

def base : ℕ := 256 * 3^20
def unit (i : ℕ) : ℤ := 2^i*3
def top : ℤ := 2^80 * 3^20

structure Scale where
  two : Fin 81
  three : Fin 21
  lower : 4 ≤ two.val
deriving Repr

def Scale.factor (r : Scale) : ℤ := 2^r.two.val * 3^r.three.val

lemma unit_pos (i : ℕ) : 0 < unit i := by unfold unit; positivity
lemma top_pos : 0 < top := by unfold top; positivity
lemma Scale.pos (r : Scale) : 0 < r.factor := by unfold factor; positivity

theorem Scale.divides (r : Scale) : r.factor ∣ top :=
  mul_dvd_mul (pow_dvd_pow _ (Nat.le_of_lt_succ r.two.isLt))
    (pow_dvd_pow _ (Nat.le_of_lt_succ r.three.isLt))

theorem Scale.factorization (r : Scale) (i : ℕ) :
    unit i * r.factor = 2^(i+r.two.val)*3^(r.three.val+1) := by
  unfold unit factor
  rw [pow_add,pow_add]
  ring

theorem Scale.mult48 (r : Scale) (i : ℕ) : 48 ∣ unit i*r.factor := by
  rw [r.factorization]
  have h : 4 ≤ i+r.two.val := by have := r.lower; omega
  exact mul_dvd_mul (pow_dvd_pow (2:ℤ) h)
    (pow_dvd_pow (3:ℤ) (show 1 ≤ r.three.val+1 by omega))

lemma co2 : IsCoprime (35:ℤ) 2 := ⟨1,-17,by decide⟩
lemma co3 : IsCoprime (35:ℤ) 3 := ⟨-1,12,by decide⟩

lemma unit_coprime (i : ℕ) : IsCoprime 35 (unit i) := co2.pow_right.mul_right co3

lemma Scale.coprime (r : Scale) (i : ℕ) : IsCoprime 35 (12*(unit i*r.factor)) := by
  have h : IsCoprime (35:ℤ) 12 := ⟨-1,3,by decide⟩
  rw [r.factorization]
  exact h.mul_right (co2.pow_right.mul_right co3.pow_right)

/-- The choice of i₀ in the preprint is i+8. The proof uses log base 8
on the cube, including at the exact powers of two. -/
theorem normalize_scale {N : ℕ} (hn : endpoint < N) :
    ∃ i : ℕ, 4*(unit i)^3*(base:ℤ)^3 ≤ 3*(N:ℤ) ∧
      3*(N:ℤ) < 4*(unit i)^3*(8*(base:ℤ)^3) := by
  let d := 4*(3*base)^3
  have hd : 0 < d := by decide
  have hmin : d ≤ 3*N := by
    exact le_trans (show d ≤ 3*endpoint by decide) (Nat.mul_le_mul_left 3 hn.le)
  let i := Nat.log 8 (3*N/d)
  have hlo : 8^i*d ≤ 3*N :=
    (Nat.le_div_iff_mul_le hd).mp (Nat.pow_log_le_self 8 (Nat.div_pos hmin hd).ne')
  have hhi : 3*N < 8^(i+1)*d :=
    (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_pow_succ_log_self (by decide : 1 < 8) _)
  rw [pow_succ] at hhi
  have he : (8:ℕ)^i = (2^i)^3 := by
    rw [← pow_mul,Nat.mul_comm i 3,pow_mul]
    rfl
  rw [he] at hlo hhi
  refine ⟨i,?_,?_⟩
  · have hlo' : 4*((2:ℕ)^i*3)^3*base^3 ≤ 3*N := by
      unfold d at hlo
      linarith only [hlo]
    unfold unit
    exact_mod_cast hlo'
  · have hhi' : 3*N < 4*((2:ℕ)^i*3)^3*(8*base^3) := by
      unfold d at hhi
      linarith only [hhi]
    unfold unit
    exact_mod_cast hhi'

/-- The same reduced integer z works at every allowed scale. Reducing
modulo the largest modulus preserves all the smaller congruences. -/
theorem common_root (N : ℤ) (i : ℕ) :
    ∃ z : ℤ, 0 ≤ z ∧ z < 3456*unit i*top ∧ 3 ∣ z ∧
      ∀ r : Scale, 3456*(unit i*r.factor) ∣ 3*N - cubic z := by
  obtain ⟨Z,hZ,e⟩ := simultaneous N (i+87)
  let m := 3456*unit i*top
  have hm : 0 < m := mul_pos (mul_pos (by decide) (unit_pos i)) top_pos
  have em : Z%m ≡ Z [ZMOD m] := by simp [Int.ModEq]
  have div3 : (3:ℤ) ∣ m :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : (3:ℤ) ∣ 3456) _) _
  refine ⟨Z%m,Int.emod_nonneg _ hm.ne',Int.emod_lt_of_pos _ hm,
    Int.modEq_zero_iff_dvd.mp ((em.of_dvd div3).trans (Int.modEq_zero_iff_dvd.mpr hZ)),?_⟩
  intro r
  have d : 3456*(unit i*r.factor) ∣ m := by
    rw [← mul_assoc]
    exact mul_dvd_mul_left _ r.divides
  have ev := em.of_dvd d
  have ec : cubic (Z%m) ≡ cubic Z [ZMOD 3456*(unit i*r.factor)] :=
    ((ev.pow 3).mul_left 2).add ev
  apply Int.modEq_iff_dvd.mp
  apply ec.trans
  rw [r.factorization]
  exact Int.modEq_iff_dvd.mpr (e _ _ (by have := r.two.isLt; omega)
    (by have := r.three.isLt; omega))

end Pollock
