module

public import PreprintProofs.Pollock.Reduction
public import Mathlib.RingTheory.Coprime.Basic

@[expose] public section


/-!
Simultaneous lifting and congruences. A single elementary
Newton step gains a factor of six, avoiding any completion of ℤ.
-/
namespace Pollock

theorem cube_mod_three (x : ℤ) : 3 ∣ x^3-x := by
  let k := x / 3
  have hh : x = 3*k ∨ x = 3*k+1 ∨ x = 3*k+2 := by dsimp [k]; omega
  rcases hh with hh | hh | hh
  · refine ⟨9*k^3-k, ?_⟩
    rw [hh]
    ring
  · refine ⟨9*k^3+9*k^2+2*k, ?_⟩
    rw [hh]
    ring
  · refine ⟨9*k^3+18*k^2+11*k+2, ?_⟩
    rw [hh]
    ring

theorem joint_lift (N : ℤ) (s : ℕ) :
    ∃ Z : ℤ, 3 ∣ Z ∧ 3*6^s ∣ 3*N - cubic Z := by
  induction s with
  | zero => exact ⟨0,dvd_zero _,N,by simp [cubic]⟩
  | succ s ih =>
    obtain ⟨Z,hZ,q,hq⟩ := ih
    refine ⟨Z + 3*6^s*q, dvd_add hZ ⟨6^s*q, by ring⟩, ?_⟩
    refine ⟨-(Z^2*q + 3*6^s*Z*q^2 + 3*(6^s)^2*q^3), ?_⟩
    rw [pow_succ]
    unfold cubic at hq ⊢
    linear_combination hq

/-- The extra seven bits and three ternary digits work simultaneously
for every scale with the indicated bounds. -/
theorem simultaneous (N : ℤ) (s : ℕ) :
    ∃ Z : ℤ, 3 ∣ Z ∧ ∀ i j : ℕ, i+7 ≤ s → j+3 ≤ s →
      3456*(2^i*3^j) ∣ 3*N - cubic Z := by
  obtain ⟨Z,hZ,h⟩ := joint_lift N s
  refine ⟨Z,hZ,?_⟩
  intro i j hi hj
  apply dvd_trans _ h
  have d₂ : (2:ℤ)^(i+7) ∣ 2^s := pow_dvd_pow _ hi
  have d₃ : (3:ℤ)^(j+3) ∣ 3^s := pow_dvd_pow _ hj
  have h₆ := mul_dvd_mul d₂ d₃
  rw [← mul_pow,pow_add,pow_add] at h₆
  have h' : (3456:ℤ)*(2^i*3^j) ∣ 6^s := by
    rw [show (3456:ℤ)*(2^i*3^j) = (2^i*2^7)*(3^j*3^3) by ring]
    exact h₆
  exact dvd_mul_of_dvd_right h' _

def SquareClass (g : ℤ) : Prop :=
  g = 0 ∨ g = 1 ∨ g = 4 ∨ g = 9 ∨ g = 16 ∨ g = 17 ∨ g = 25

theorem square_class (Z : ℤ) : SquareClass (Z^2 % 32) := by
  rw [pow_two,Int.mul_emod]
  have hl := Int.emod_nonneg Z (by decide : (32:ℤ) ≠ 0)
  have hu := Int.emod_lt_of_pos Z (by decide : (0:ℤ) < 32)
  unfold SquareClass
  interval_cases Z % 32 <;> decide

lemma cube_trace (a b c t : ℤ) :
    3 ∣ (2*(a+b+c+6*t))^3 - 2*cubes a b c := by
  have ha := cube_mod_three a
  have hb := cube_mod_three b
  have hc := cube_mod_three c
  have hd := cube_mod_three (2*(a+b+c+6*t))
  unfold cubes
  omega

/-- The exact correction term before reducing modulo 32 and 9.
The representative of y can differ by any multiple of 3456 M. -/
theorem integral_target {N Z M a b c t y : ℤ}
    (hm : 48 ∣ M) (hz : 3 ∣ Z) (hr : 3456*M ∣ 3*N-cubic Z)
    (hy : 3456*M ∣ Z - M*(2*(a+b+c)+12*t) - y) :
    ∃ T : ℤ, Target N y M a b c T ∧
      32 ∣ T - (t + (a+b+c+6*t)*(Z^2 % 32)) ∧ 9 ∣ T-t := by
  obtain ⟨m,rfl⟩ := hm
  obtain ⟨z,rfl⟩ := hz
  obtain ⟨h,hh⟩ := hr
  obtain ⟨q,hq⟩ := hy
  let u := t + 288*q
  let v := a+b+c+6*u
  have ey : y = 3*z - 48*m*(2*v) := by
    dsimp [v,u]
    linear_combination -hq
  obtain ⟨l,hl⟩ := cube_trace a b c u
  change (2*v)^3 - 2*cubes a b c = 3*l at hl
  let d := h - z*m*v^2 + 4*m^2*l
  refine ⟨u + v*(3*z)^2 + 288*d, ?_, ?_, ?_⟩
  · unfold Target
    rw [ey]
    unfold cubic at hh ⊢
    dsimp [d]
    have hv : a+b+c = v-6*u := by dsimp [v]; ring
    rw [hv]
    linear_combination hh + 2*(48*m)^3 * hl
  · have hr' : (3*z)^2 = (3*z)^2 % 32 + 32*((3*z)^2 / 32) := by omega
    let r := (3*z)^2 % 32
    let k := (3*z)^2 / 32
    refine ⟨9*q + v*k + 54*q*r + 9*d,?_⟩
    change (3*z)^2 = r + 32*k at hr'
    change u + v*(3*z)^2 + 288*d - (t+(a+b+c+6*t)*r) = _
    rw [hr']
    dsimp only [v,u]
    ring
  · refine ⟨32*q+v*z^2+32*d,?_⟩
    dsimp only [u]
    ring

/-- The modular formula at any extra prime, in denominator-free form.
Here y equals M times the local residue z modulo p, and W encodes 3N/M. -/
theorem extra_residue {N y M a b c T z V W p : ℤ}
    (target : Target N y M a b c T)
    (hy : p ∣ y-M*z) (hv : p ∣ M^2 - V) (hw : p ∣ 3*N-M*W)
    (unit : IsCoprime p M) :
    p ∣ 12*T - (W-z-2*V*z^3-4*V*cubes a b c-2*(a+b+c)) := by
  apply unit.dvd_of_dvd_mul_left
  obtain ⟨u,hu⟩ := hy
  obtain ⟨v,hv⟩ := hv
  obtain ⟨w,hw⟩ := hw
  refine ⟨w - u*(1 + 2*(y^2+y*M*z+(M*z)^2)) - v*M*(2*z^3+4*cubes a b c), ?_⟩
  unfold Target cubic at target
  linear_combination -target + hw - (1+2*(y^2+y*M*z+(M*z)^2))*hu -
    M*(2*z^3+4*cubes a b c)*hv

end Pollock
