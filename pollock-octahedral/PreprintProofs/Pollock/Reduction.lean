module

public import PreprintProofs.Pollock.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.IntervalCases

@[expose] public section


/-! Pairing and the length test. All quantities are integers.
The output is the original existential statement over natural indices. -/
namespace Pollock

def cubic (x : ℤ) := 2*x^3+x

theorem cubic_nat (x : ℤ) (hx : 0 ≤ x) : cubic x = 3 * (oct x.toNat : ℤ) := by
  have eq : (3:ℤ) * (oct x.toNat : ℤ) = 2*(x.toNat : ℤ)^3 + (x.toNat : ℤ) := by
    exact_mod_cast three_oct x.toNat
  rw [Int.toNat_of_nonneg hx] at eq
  exact eq.symm

theorem pairing (K w : ℤ) :
    cubic (K+w) + cubic (K-w) = 2*cubic K + 12*K*w^2 := by
  unfold cubic
  ring

def quad (a b c x y z : ℤ) := a*x^2+b*y^2+c*z^2
def cubes (a b c : ℤ) := a^3+b^3+c^3

def Length (a b c T ℓ : ℤ) : Prop :=
  ∃ x y z : ℤ, quad a b c x y z = T ∧
    ℓ*x^2 ≤ a^2*T ∧ ℓ*y^2 ≤ b^2*T ∧ ℓ*z^2 ≤ c^2*T

def Target (N y M a b c T : ℤ) : Prop :=
  3*N = cubic y + 4*M^3*cubes a b c + 2*M*(a+b+c) + 12*M*T

lemma clip {a w T M ℓ : ℤ} (ha : 0 ≤ a) (hm : 0 ≤ M) (hl : 0 < ℓ)
    (ht : T ≤ M^2*ℓ) (hw : ℓ*w^2 ≤ a^2*T) :
    0 ≤ M*a+w ∧ 0 ≤ M*a-w := by
  have h : w^2 ≤ (M*a)^2 := by
    apply le_of_mul_le_mul_left _ hl
    calc
      ℓ*w^2 ≤ a^2*T := hw
      _ ≤ a^2*(M^2*ℓ) := mul_le_mul_of_nonneg_left ht (sq_nonneg _)
      _ = _ := by ring
  have hp := mul_nonneg hm ha
  constructor <;> by_contra! hbad
  · have hh : M*a < -w := by omega
    nlinarith only [h, mul_pos (sub_pos.mpr hh) (show 0 < -w + M*a by omega)]
  · have hh : M*a < w := by omega
    nlinarith only [h, mul_pos (sub_pos.mpr hh) (show 0 < w + M*a by omega)]

theorem assemble {N : ℕ} {u v w x y z t : ℤ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (ht : 0 ≤ t)
    (eq : 3*(N:ℤ) = cubic u + cubic v + cubic w + cubic x + cubic y + cubic z + cubic t) :
    Rep 7 N := by
  rw [cubic_nat u hu,cubic_nat v hv,cubic_nat w hw,cubic_nat x hx,
    cubic_nat y hy,cubic_nat z hz,cubic_nat t ht] at eq
  have e : N = oct u.toNat + (oct v.toNat + (oct w.toNat + (oct x.toNat +
      (oct y.toNat + (oct z.toNat + (oct t.toNat + 0)))))) := by omega
  rw [e]
  have zero : Rep 0 0 := ⟨fun _ ↦ 0, by simp⟩
  exact add (add (add (add (add (add (add zero _) _) _) _) _) _) _

theorem reduction {N : ℕ} {a b c T ℓ M y : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hm : 0 ≤ M) (hy : 0 ≤ y) (hl : 0 < ℓ) (ht : T ≤ M^2*ℓ)
    (he : Target N y M a b c T) (rep : Length a b c T ℓ) : Rep 7 N := by
  obtain ⟨x₁,x₂,x₃,hq,h₁,h₂,h₃⟩ := rep
  obtain ⟨u,v⟩ := clip ha hm hl ht h₁
  obtain ⟨w,x⟩ := clip hb hm hl ht h₂
  obtain ⟨z,t⟩ := clip hc hm hl ht h₃
  apply assemble hy u v w x z t
  unfold Target at he
  rw [he,← hq]
  unfold quad cubes cubic
  ring

end Pollock
