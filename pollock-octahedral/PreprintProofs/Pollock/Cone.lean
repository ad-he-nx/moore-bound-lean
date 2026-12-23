module

public import PreprintProofs.Pollock.Transfer

@[expose] public section


/-! A finite recursive certificate for the subdivision argument.
All conical combinations have integral weights after clearing a denominator.
The central subtriangle doubles that denominator. -/
namespace Pollock
namespace Vec

def scale (d : ℤ) (u : Vec) : Vec := ⟨d*u.x,d*u.y,d*u.z⟩
def plus (u v : Vec) : Vec := ⟨u.x+v.x,u.y+v.y,u.z+v.z⟩
def mix (u v w : Vec) (a b c : ℤ) : Vec :=
  ⟨a*u.x+b*v.x+c*w.x,a*u.y+b*v.y+c*w.y,a*u.z+b*v.z+c*w.z⟩

def InCone (u v w x : Vec) : Prop :=
  ∃ d a b c : ℤ, 0 < d ∧ 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧
    scale d x = mix u v w a b c

theorem in_octant {x : Vec} (h : x.nn) :
    InCone ⟨1,0,0⟩ ⟨0,1,0⟩ ⟨0,0,1⟩ x := by
  refine ⟨1,x.x,x.y,x.z,by decide,h.1,h.2.1,h.2.2,?_⟩
  simp [scale,mix]

theorem split_cone {u v w x : Vec} (h : InCone u v w x) :
    InCone u (u.plus v) (u.plus w) x ∨
    InCone (u.plus v) v (v.plus w) x ∨
    InCone (u.plus w) (v.plus w) w x ∨
    InCone (u.plus v) (u.plus w) (v.plus w) x := by
  obtain ⟨d,a,b,c,hd,ha,hb,hc,e⟩ := h
  by_cases ia : b+c ≤ a
  · left
    refine ⟨d,a-b-c,b,c,hd,by omega,hb,hc,?_⟩
    rw [e]
    ext <;> simp only [mix,plus] <;> ring
  right
  by_cases ib : a+c ≤ b
  · left
    refine ⟨d,a,b-a-c,c,hd,ha,by omega,hc,?_⟩
    rw [e]
    ext <;> simp only [mix,plus] <;> ring
  right
  by_cases ic : a+b ≤ c
  · left
    refine ⟨d,a,b,c-a-b,hd,ha,hb,by omega,?_⟩
    rw [e]
    ext <;> simp only [mix,plus] <;> ring
  right
  refine ⟨2*d,a+b-c,a+c-b,b+c-a,by omega,by omega,by omega,by omega,?_⟩
  rw [show scale (2*d) x = scale 2 (scale d x) by ext <;> simp [scale,mul_assoc],e]
  ext <;> simp only [scale,mix,plus] <;> ring

end Vec

open Vec

/-- One bilinear inequality, for a single output coordinate. -/
def Good (B : Form) (ℓ factor : ℤ) (l u v : Vec) : Prop :=
  ℓ*l.dot u*l.dot v ≤ factor*B.pair u v

namespace Good
variable {B : Form} {ℓ factor : ℤ} {l u v w x y : Vec}

theorem flip (h : Good B ℓ factor l u v) : Good B ℓ factor l v u := by
  unfold Good Form.pair at *
  convert h using 1 <;> ring

theorem mix_left (hu : Good B ℓ factor l u y) (hv : Good B ℓ factor l v y)
    (hw : Good B ℓ factor l w y) {a b c : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    Good B ℓ factor l (mix u v w a b c) y := by
  unfold Good at *
  rw [show l.dot (mix u v w a b c) = a*l.dot u+b*l.dot v+c*l.dot w by
        simp only [dot,mix]; ring,
      show B.pair (mix u v w a b c) y =
        a*B.pair u y+b*B.pair v y+c*B.pair w y by simp only [Form.pair,mix]; ring]
  linarith only [mul_le_mul_of_nonneg_left hu ha,mul_le_mul_of_nonneg_left hv hb,
    mul_le_mul_of_nonneg_left hw hc]

theorem cone_left (h : InCone u v w x)
    (hu : Good B ℓ factor l u y) (hv : Good B ℓ factor l v y) (hw : Good B ℓ factor l w y) :
    Good B ℓ factor l x y := by
  obtain ⟨d,a,b,c,hd,ha,hb,hc,eq⟩ := h
  have he := mix_left hu hv hw ha hb hc
  rw [← eq] at he
  unfold Good at he ⊢
  rw [show l.dot (scale d x) = d*l.dot x by simp only [dot,scale]; ring,
      show B.pair (scale d x) y = d*B.pair x y by simp only [Form.pair,scale]; ring] at he
  apply le_of_mul_le_mul_left _ hd
  linarith only [he]

end Good

/-- A symmetric three-by-three array needs only six comparisons. -/
structure RayTest (B : Form) (ℓ factor : ℤ) (l u v w : Vec) : Prop where
  uu : Good B ℓ factor l u u
  vv : Good B ℓ factor l v v
  ww : Good B ℓ factor l w w
  uv : Good B ℓ factor l u v
  uw : Good B ℓ factor l u w
  vw : Good B ℓ factor l v w

theorem RayTest.sound {B : Form} {ℓ d a : ℤ} {l u v w x : Vec}
    (h : RayTest B ℓ (a^2*d) l u v w) (hx : InCone u v w x) :
    ℓ*(l.dot x)^2 ≤ a^2*(d*B.q x) := by
  have ok : Good B ℓ (a^2*d) l x x :=
    Good.cone_left hx
      (Good.cone_left hx h.uu h.uv.flip h.uw.flip).flip
      (Good.cone_left hx h.uv h.vv h.vw.flip).flip
      (Good.cone_left hx h.uw h.vw h.ww).flip
  unfold Good Form.pair at ok
  unfold Form.q quad
  convert ok using 1 <;> ring

inductive Fan where
  | leaf (F : Mat)
  | split (a b c d : Fan)
deriving Repr

def Fan.check (A B : Form) (δ ℓ : ℤ) (u v w : Vec) : Fan → Prop
  | .leaf F => Gram A B δ F ∧
      RayTest B ℓ ((A.a:ℤ)^2*δ) F.l u v w ∧
      RayTest B ℓ ((A.b:ℤ)^2*δ) F.m u v w ∧
      RayTest B ℓ ((A.c:ℤ)^2*δ) F.n u v w
  | .split a b c d =>
      a.check A B δ ℓ u (u.plus v) (u.plus w) ∧
      b.check A B δ ℓ (u.plus v) v (v.plus w) ∧
      c.check A B δ ℓ (u.plus w) (v.plus w) w ∧
      d.check A B δ ℓ (u.plus v) (u.plus w) (v.plus w)

theorem Fan.sound {A B : Form} {δ ℓ : ℤ} {u v w x : Vec} {f : Fan}
    (h : f.check A B δ ℓ u v w) (hx : InCone u v w x) :
    Length A.a A.b A.c (δ*B.q x) ℓ := by
  induction f generalizing u v w with
  | leaf F =>
    obtain ⟨hg,ha,hb,hc⟩ := h
    exact ⟨F.l.dot x,F.m.dot x,F.n.dot x,hg.sound x,ha.sound hx,hb.sound hx,hc.sound hx⟩
  | split _ _ _ _ ia ib ic id =>
    obtain ⟨ha,hb,hc,hd⟩ := h
    rcases split_cone hx with ka | kb | kc | kd
    · exact ia ha ka
    · exact ib hb kb
    · exact ic hc kc
    · exact id hd kd

theorem cone_transfer {A B : Form} {δ : ℕ} {ℓ : ℤ} {r : Residues} {f : Fan}
    (h : f.check A B δ ℓ ⟨1,0,0⟩ ⟨0,1,0⟩ ⟨0,0,1⟩) : Transfer A B δ ℓ r :=
  fun _ hx _ => Fan.sound h (in_octant hx)

end Pollock
