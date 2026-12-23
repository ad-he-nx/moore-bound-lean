module

public import PreprintProofs.Pollock.Transfer

@[expose] public section


/-! Sorting the coordinates attached to equal coefficients gives the
extra multiplicities in the diagonal length test. -/
namespace Pollock

def Form.m₁ (B : Form) : ℤ :=
  1 + (if B.a = B.b then 1 else 0) + (if B.a = B.c then 1 else 0)
def Form.m₂ (B : Form) : ℤ := 1 + (if B.b = B.c then 1 else 0)

def SortedSquares (B : Form) (u : Vec) : Prop :=
  (B.a = B.b → u.x^2 ≤ u.y^2) ∧ (B.a = B.c → u.x^2 ≤ u.z^2) ∧
  (B.b = B.c → u.y^2 ≤ u.z^2)

theorem sort_three (x y z : ℤ) :
    ∃ a b c : ℤ, a^2 ≤ b^2 ∧ b^2 ≤ c^2 ∧
      a^2+b^2+c^2 = x^2+y^2+z^2 := by
  rcases le_total (x^2) (y^2) with xy | yx
  · rcases le_total (y^2) (z^2) with yz | zy
    · exact ⟨x,y,z,xy,yz,rfl⟩
    rcases le_total (x^2) (z^2) with xz | zx
    · exact ⟨x,z,y,xz,zy,by ring⟩
    · exact ⟨z,x,y,zx,xy,by ring⟩
  rcases le_total (x^2) (z^2) with xz | zx
  · exact ⟨y,x,z,yx,xz,by ring⟩
  rcases le_total (y^2) (z^2) with yz | zy
  · exact ⟨y,z,x,yz,zx,by ring⟩
  · exact ⟨z,y,x,zy,yx,by ring⟩

theorem arrange (B : Form) (v : Vec) :
    ∃ u : Vec, B.q u = B.q v ∧ SortedSquares B u := by
  by_cases ab : B.a = B.b
  · by_cases ac : B.a = B.c
    · obtain ⟨x,y,z,h,k,e⟩ := sort_three v.x v.y v.z
      refine ⟨⟨x,y,z⟩,?_,fun _ => h,fun _ => h.trans k,fun _ => k⟩
      simp only [Form.q,quad,← ab,← ac]
      linear_combination (B.a:ℤ)*e
    have bc : B.b ≠ B.c := fun e => ac (ab.trans e)
    rcases le_total (v.x^2) (v.y^2) with h | h
    · exact ⟨v,rfl,fun _ => h,fun e => (ac e).elim,fun e => (bc e).elim⟩
    refine ⟨⟨v.y,v.x,v.z⟩,?_,fun _ => h,fun e => (ac e).elim,fun e => (bc e).elim⟩
    simp only [Form.q,quad,ab]
    ring
  by_cases ac : B.a = B.c
  · have bc : B.b ≠ B.c := fun e => ab (ac.trans e.symm)
    rcases le_total (v.x^2) (v.z^2) with h | h
    · exact ⟨v,rfl,fun e => (ab e).elim,fun _ => h,fun e => (bc e).elim⟩
    refine ⟨⟨v.z,v.y,v.x⟩,?_,fun e => (ab e).elim,fun _ => h,fun e => (bc e).elim⟩
    simp only [Form.q,quad,ac]
    ring
  by_cases bc : B.b = B.c
  · rcases le_total (v.y^2) (v.z^2) with h | h
    · exact ⟨v,rfl,fun e => (ab e).elim,fun e => (ac e).elim,fun _ => h⟩
    refine ⟨⟨v.x,v.z,v.y⟩,?_,fun e => (ab e).elim,fun e => (ac e).elim,fun _ => h⟩
    simp only [Form.q,quad,bc]
    ring
  exact ⟨v,rfl,fun e => (ab e).elim,fun e => (ac e).elim,fun e => (bc e).elim⟩

theorem SortedSquares.bounds {B : Form} {u : Vec} (h : SortedSquares B u) :
    B.m₁*B.a*u.x^2 ≤ B.q u ∧ B.m₂*B.b*u.y^2 ≤ B.q u ∧ (1:ℤ)*B.c*u.z^2 ≤ B.q u := by
  have aux {a b : ℕ} {x y : ℤ} (e : a = b → x^2 ≤ y^2) :
      (if a=b then 1 else 0 : ℤ)*a*x^2 ≤ b*y^2 := by
    split
    · next eq =>
      rw [one_mul,eq]
      exact mul_le_mul_of_nonneg_left (e eq) (by positivity)
    · simp only [zero_mul]; positivity
  have ha : 0 ≤ (B.a:ℤ)*u.x^2 := by positivity
  have hb : 0 ≤ (B.b:ℤ)*u.y^2 := by positivity
  unfold Form.m₁ Form.m₂ Form.q quad
  refine ⟨?_,?_,?_⟩
  · linarith only [aux h.1,aux h.2.1]
  · linarith only [ha,aux h.2.2]
  · linarith only [ha,hb]

structure Diagonal (A B : Form) (δ : ℕ) (ℓ : ℤ) (k : Vec) : Prop where
  x : (δ:ℤ)*B.a = A.a*k.x^2
  y : (δ:ℤ)*B.b = A.b*k.y^2
  z : (δ:ℤ)*B.c = A.c*k.z^2
  lx : ℓ ≤ B.m₁ * (A.a:ℤ)^3
  ly : ℓ ≤ B.m₂ * (A.b:ℤ)^3
  lz : ℓ ≤ 1 * (A.c:ℤ)^3

theorem diagonal_bound {a b δ : ℕ} {ℓ k w m T : ℤ}
    (h : (δ:ℤ)*b = a*k^2) (hl : ℓ ≤ m*(a:ℤ)^3) (ht : m*b*w^2 ≤ T) :
    ℓ*(k*w)^2 ≤ (a:ℤ)^2*(δ*T) := by
  calc
    _ ≤ m*(a:ℤ)^3*(k*w)^2 := mul_le_mul_of_nonneg_right hl (sq_nonneg _)
    _ = (a:ℤ)^2*((δ:ℤ)*(m*b*w^2)) := by linear_combination -m*(a:ℤ)^2*w^2*h
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht (by positivity))
      (sq_nonneg _)

theorem Diagonal.sound {A B : Form} {δ : ℕ} {ℓ : ℤ} {r : Residues} {k : Vec}
    (h : Diagonal A B δ ℓ k) : Transfer A B δ ℓ r := by
  intro v _ _
  obtain ⟨u,eu,hs⟩ := arrange B v
  obtain ⟨x,y,z⟩ := hs.bounds
  rw [← eu]
  refine ⟨k.x*u.x,k.y*u.y,k.z*u.z,?_,diagonal_bound h.x h.lx x,
    diagonal_bound h.y h.ly y,diagonal_bound h.z h.lz z⟩
  unfold Form.q quad
  linear_combination -u.x^2*h.x - u.y^2*h.y - u.z^2*h.z

end Pollock
