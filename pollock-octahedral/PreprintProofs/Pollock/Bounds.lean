module

public import PreprintProofs.Pollock.Adic

@[expose] public section


/-! The interval test (1) without floating point numbers. Cubing the endpoints
and clearing positive denominators leaves the three inequalities in Room. -/
namespace Pollock

def endpoint : ℕ := 33009390397108264302240685243572420944

structure Room (N y M a b c ℓ : ℤ) : Prop where
  y_nonneg : 0 ≤ y
  scaled : 3*N ≤ 4*1024^3*M^3
  low : 3*N - 4*M^3*cubes a b c - 2*y^3 ≤ 12*M^3*ℓ
  high : 4*M^3 < 1048576*(3*N - 4*M^3*cubes a b c - 2*y^3)

lemma scale_large {N : ℕ} {M : ℤ} (hn : endpoint < N) (hm : 0 ≤ M)
    (hu : 3*(N:ℤ) ≤ 4*1024^3*M^3) : 1000000000 ≤ M := by
  by_contra! h
  have hp := pow_le_pow_left₀ hm h.le 3
  unfold endpoint at hn
  norm_num at hp hu
  omega

lemma length_test {N : ℕ} {y M a b c ℓ T : ℤ} (hn : endpoint < N)
    (hm : 0 < M) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hs : a+b+c ≤ 384) (cell : Room N y M a b c ℓ)
    (eq : Target N y M a b c T) : 0 < T ∧ T ≤ M^2*ℓ := by
  obtain ⟨hy,hu,low,high⟩ := cell
  have hm' := scale_large hn hm.le hu
  have hd : 0 ≤ 4*M^3*cubes a b c := by unfold cubes; positivity
  have hy' : y ≤ 2048*M := by
    by_contra! h
    have hcub := pow_le_pow_left₀ (by positivity : 0 ≤ 2048*M) h.le 3
    have hm3 : 0 < M^3 := by positivity
    linarith only [hu,high,hd,hcub,hm3]
  have hlin : 1048576*(y+2*M*(a+b+c)) < 4*M^3 := by
    have hm2 := pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 1000000000) hm' 2
    have hp := mul_le_mul_of_nonneg_left hm2 hm.le
    have hs' := mul_le_mul_of_nonneg_left hs hm.le
    linarith only [hp,hs',hy',hm]
  unfold Target cubic at eq
  have hmc : 0 ≤ 2*M*(a+b+c) := by positivity
  constructor
  · apply pos_of_mul_pos_right (a := 12*M) _ (by positivity)
    linarith only [high,eq,hlin]
  · apply le_of_mul_le_mul_left _ (show 0 < 12*M by positivity)
    linarith only [low,eq,hy,hmc]

/-- A grid cell in u³ and x. If M = B R, the two continuous coordinates
are 3N/(4B³) and z/B. Integer U,V round both down in units of 1/H.
The lower bound for y uses V while its upper bound uses V+1. -/
structure Window (H U V R s D ℓ : ℤ) : Prop where
  starts : 0 ≤ V - H*R*s
  scaled : U+1 ≤ 1024^3*R^3*H
  low : 4*(U+1)*H^2 - 4*R^3*D*H^3 - 2*(V-H*R*s)^3 ≤ 12*R^3*ℓ*H^3
  high : 4*R^3*H^3 < 1048576*(4*U*H^2 - 4*R^3*D*H^3 - 2*(V+1-H*R*s)^3)

set_option maxHeartbeats 800000 in
theorem window_room {H U V R B z N s a b c ℓ : ℤ} (hh : 0 < H) (hb : 0 < B)
    (hl : 4*B^3*U ≤ 3*N*H) (hu : 3*N*H < 4*B^3*(U+1))
    (hvl : B*V ≤ z*H) (hvu : z*H < B*(V+1))
    (w : Window H U V R s (cubes a b c) ℓ) :
    Room N (z-B*R*s) (B*R) a b c ℓ := by
  obtain ⟨st,sc,low,high⟩ := w
  have lo : B*(V-H*R*s) ≤ (z-B*R*s)*H := by linarith only [hvl]
  have hi : (z-B*R*s)*H ≤ B*(V+1-H*R*s) := by linarith only [hvu]
  have hy := mul_nonneg hb.le st
  have pp : 0 < H^3 := by positivity
  have bp : 0 < B^3 := by positivity
  constructor
  · exact nonneg_of_mul_nonneg_left (hy.trans lo) hh
  · apply le_of_mul_le_mul_right _ hh
    linarith only [hu, mul_le_mul_of_nonneg_left sc bp.le]
  · apply le_of_mul_le_mul_right _ pp
    linarith only [pow_le_pow_left₀ hy lo 3, mul_le_mul_of_nonneg_right hu.le (sq_nonneg H),
      mul_le_mul_of_nonneg_left low bp.le]
  · apply lt_of_mul_lt_mul_right _ pp.le
    linarith only [pow_le_pow_left₀ (hy.trans lo) hi 3,
      mul_le_mul_of_nonneg_right hl (sq_nonneg H),mul_lt_mul_of_pos_left high bp]

end Pollock
