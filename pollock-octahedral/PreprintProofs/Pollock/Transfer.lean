module

public import PreprintProofs.Pollock.Forms

@[expose] public section


/-! Gram certificates, the short-length test and rational transfers. -/
namespace Pollock

@[ext] structure Vec where
  x : ℤ
  y : ℤ
  z : ℤ
deriving DecidableEq, Repr

namespace Vec
def nn (v : Vec) : Prop := 0 ≤ v.x ∧ 0 ≤ v.y ∧ 0 ≤ v.z

def dot (u v : Vec) := u.x*v.x+u.y*v.y+u.z*v.z

def modEq (m : ℤ) (u v : Vec) : Prop :=
  u.x ≡ v.x [ZMOD m] ∧ u.y ≡ v.y [ZMOD m] ∧ u.z ≡ v.z [ZMOD m]

def residue (v : Vec) (m : ℤ) : Vec := ⟨v.x%m,v.y%m,v.z%m⟩

def below (m : ℤ) (v : Vec) : Prop := v.nn ∧ v.x < m ∧ v.y < m ∧ v.z < m

theorem residue_spec (v : Vec) {m : ℤ} (hm : 0 < m) :
    below m (v.residue m) ∧ modEq m (v.residue m) v := by
  refine ⟨⟨⟨Int.emod_nonneg _ hm.ne',Int.emod_nonneg _ hm.ne',Int.emod_nonneg _ hm.ne'⟩,
    Int.emod_lt_of_pos _ hm,Int.emod_lt_of_pos _ hm,Int.emod_lt_of_pos _ hm⟩,?_⟩
  simp [modEq,residue,Int.ModEq]

theorem modEq.of_dvd {m n : ℤ} {u v : Vec} (e : modEq n u v) (d : m ∣ n) :
    modEq m u v :=
  ⟨e.1.of_dvd d,e.2.1.of_dvd d,e.2.2.of_dvd d⟩

theorem modEq.dot {m : ℤ} {u v : Vec} (e : modEq m u v) (l : Vec) :
    l.dot u ≡ l.dot v [ZMOD m] :=
  ((e.1.mul_left l.x).add (e.2.1.mul_left l.y)).add (e.2.2.mul_left l.z)

end Vec

def Form.q (A : Form) (u : Vec) : ℤ := quad A.a A.b A.c u.x u.y u.z
def Form.pair (A : Form) (u v : Vec) : ℤ :=
  A.a*u.x*v.x+A.b*u.y*v.y+A.c*u.z*v.z

theorem Form.congr {u v : Vec} {m : ℤ} (A : Form) (e : Vec.modEq m u v) :
    A.q u ≡ A.q v [ZMOD m] :=
  (((e.1.pow 2).mul_left A.a).add ((e.2.1.pow 2).mul_left A.b)).add
    ((e.2.2.pow 2).mul_left A.c)

theorem Residues.congr {r : Residues} {S T : ℤ} (e : S ≡ T [ZMOD 10080])
    (h : r.accepts T) : r.accepts S :=
  ⟨h.1.trans (e.symm.of_dvd (by decide)),h.2.1.trans (e.symm.of_dvd (by decide)),
    h.2.2.trans (e.symm.of_dvd (by decide))⟩

/-- F is stored by rows. -/
structure Mat where
  l : Vec
  m : Vec
  n : Vec
deriving DecidableEq, Repr

def Mat.act (F : Mat) (v : Vec) : Vec := ⟨F.l.dot v,F.m.dot v,F.n.dot v⟩
def Mat.col₁ (F : Mat) : Vec := ⟨F.l.x,F.m.x,F.n.x⟩
def Mat.col₂ (F : Mat) : Vec := ⟨F.l.y,F.m.y,F.n.y⟩
def Mat.col₃ (F : Mat) : Vec := ⟨F.l.z,F.m.z,F.n.z⟩

structure Gram (A B : Form) (d : ℤ) (F : Mat) : Prop where
  xx : A.q F.col₁ = d*B.a
  yy : A.q F.col₂ = d*B.b
  zz : A.q F.col₃ = d*B.c
  xy : A.pair F.col₁ F.col₂ = 0
  xz : A.pair F.col₁ F.col₃ = 0
  yz : A.pair F.col₂ F.col₃ = 0

theorem Gram.sound {A B : Form} {d : ℤ} {F : Mat} (h : Gram A B d F) (v : Vec) :
    A.q (F.act v) = d*B.q v := by
  obtain ⟨xx,yy,zz,xy,xz,yz⟩ := h
  simp only [Form.q,quad,Mat.act,Vec.dot,Form.pair,Mat.col₁,Mat.col₂,Mat.col₃] at *
  linear_combination v.x^2*xx + v.y^2*yy + v.z^2*zz +
    2*v.x*v.y*xy + 2*v.x*v.z*xz + 2*v.y*v.z*yz

def Transfer (A B : Form) (δ : ℕ) (ℓ : ℤ) (r : Residues) : Prop :=
  ∀ v : Vec, v.nn → r.accepts (δ*B.q v) → Length A.a A.b A.c (δ*B.q v) ℓ

def Short (A : Form) (ℓ : ℤ) : Prop :=
  ℓ ≤ (A.a:ℤ)^3 ∧ ℓ ≤ (A.b:ℤ)^3 ∧ ℓ ≤ (A.c:ℤ)^3

theorem short_bound {a w T ℓ : ℤ} (hb : ℓ ≤ a^3) (ht : a*w^2 ≤ T) :
    ℓ*w^2 ≤ a^2*T := by
  calc
    _ ≤ a^3*w^2 := mul_le_mul_of_nonneg_right hb (sq_nonneg _)
    _ = a^2*(a*w^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ht (sq_nonneg _)

theorem Short.sound {A : Form} {v : Vec} {T ℓ : ℤ} (h : Short A ℓ) (he : A.q v = T) :
    Length A.a A.b A.c T ℓ := by
  refine ⟨v.x,v.y,v.z,he,short_bound h.1 ?_,short_bound h.2.1 ?_,short_bound h.2.2 ?_⟩
  all_goals
    rw [← he]
    unfold Form.q quad
    have ax : 0 ≤ (A.a:ℤ)*v.x^2 := by positivity
    have by' : 0 ≤ (A.b:ℤ)*v.y^2 := by positivity
    have cz : 0 ≤ (A.c:ℤ)*v.z^2 := by positivity
    omega

theorem integral_transfer {A B : Form} {δ : ℕ} {ℓ : ℤ} {r : Residues} {F : Mat}
    (h : Short A ℓ) (hg : Gram A B δ F) : Transfer A B δ ℓ r :=
  fun v _ _ => h.sound (hg.sound v)

def Divisible (k : ℤ) (v : Vec) := k ∣ v.x ∧ k ∣ v.y ∧ k ∣ v.z

theorem divide_gram {A B : Form} {k δ : ℤ} {F : Mat} (hk : 0 < k)
    (hg : Gram A B (k^2*δ) F) {v : Vec} (dv : Divisible k (F.act v)) :
    ∃ w : Vec, A.q w = δ*B.q v := by
  obtain ⟨⟨x,ex⟩,⟨y,ey⟩,⟨z,ez⟩⟩ := dv
  refine ⟨⟨x,y,z⟩,mul_left_cancel₀ (show k^2 ≠ 0 by positivity) ?_⟩
  have e := hg.sound v
  unfold Form.q quad at e ⊢
  rw [ex,ey,ez] at e
  dsimp only
  linear_combination e

/-- Test representatives modulo 10080k. This slightly longer finite test
allows the matrix and its signs to vary with the residue triple. -/
def RationalTest (A B : Form) (δ : ℕ) (ℓ : ℤ) (r : Residues)
    (k : ℤ) (pool : List Mat) : Prop :=
  Short A ℓ ∧ 0 < k ∧ ∀ u : Vec, Vec.below (10080*k) u → r.accepts (δ*B.q u) →
    ∃ F ∈ pool, Gram A B (k^2*δ) F ∧ Divisible k (F.act u)

theorem RationalTest.sound {A B : Form} {δ : ℕ} {ℓ k : ℤ} {r : Residues} {pool : List Mat}
    (h : RationalTest A B δ ℓ r k pool) : Transfer A B δ ℓ r := by
  intro v _ hr
  obtain ⟨sh,hk,chk⟩ := h
  obtain ⟨bd,me⟩ := v.residue_spec (show 0 < 10080*k by positivity)
  have he := (B.congr (me.of_dvd (dvd_mul_right 10080 k))).mul_left (δ:ℤ)
  obtain ⟨F,_,gram,dx,dy,dz⟩ := chk _ bd (Residues.congr he hr)
  have hmod := me.of_dvd (dvd_mul_left k 10080)
  have dv : Divisible k (F.act v) := by
    refine ⟨Int.modEq_zero_iff_dvd.mp ?_, Int.modEq_zero_iff_dvd.mp ?_,
      Int.modEq_zero_iff_dvd.mp ?_⟩
    · exact (hmod.dot F.l).symm.trans (Int.modEq_zero_iff_dvd.mpr dx)
    · exact (hmod.dot F.m).symm.trans (Int.modEq_zero_iff_dvd.mpr dy)
    · exact (hmod.dot F.n).symm.trans (Int.modEq_zero_iff_dvd.mpr dz)
  obtain ⟨w,hw⟩ := divide_gram hk gram dv
  exact sh.sound hw

end Pollock
