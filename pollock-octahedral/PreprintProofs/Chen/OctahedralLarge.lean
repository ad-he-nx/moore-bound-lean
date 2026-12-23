module

/- Adapted from Chen Yanxi, pollock-octahedral-conjecture, Apache-2.0.
Local changes include qualified imports for the combined Lean project. -/
public import PreprintProofs.Chen.OctahedralBase

@[expose] public section


set_option autoImplicit false

namespace Octahedral

/-- The regularity input. These triples are from Table I of Jones and Pall,
Acta Math. 70 (1939), 190. The local tests require *every* residue in
the indicated class. For a nonzero target of p-adic order k, precision
k+3 at 2 and k+1 at odd primes allows a square-unit lift. Two successive
orders suffice in the tail, by scaling all three variables by p. -/
def H2 : Prop :=
  ∀ A B C h m : ℕ,
    (A,B,C) ∈ [
      (1,1,1),(1,1,2),(1,1,3),(1,1,4),(1,1,5),(1,1,6),(1,1,8),
      (1,1,9),(1,1,12),(1,1,16),(1,1,24),(1,2,2),(1,2,3),(1,2,4),
      (1,2,5),(1,2,6),(1,2,8),(1,2,10),(1,2,16),(1,2,32),(1,3,3),
      (1,3,4),(1,3,6),(1,3,9),(1,3,10),(1,3,12),(1,3,18),(1,3,30),
      (1,3,36),(1,4,4),(1,4,6),(1,4,8),(1,4,12),(1,4,16),(1,4,24),
      (1,4,36),(1,5,5),(1,5,8),(1,5,10),(1,5,25),(1,5,40),(1,6,6),
      (1,6,9),(1,6,16),(1,6,18),(1,6,24),(1,8,8),(1,8,16),(1,8,24),
      (1,8,32),(1,8,40),(1,8,64),(1,9,9),(1,9,12),(1,9,24),(1,10,30),
      (1,12,12),(1,16,16),(1,16,24),(1,16,48),(1,24,24),(1,24,72),(1,40,120),
      (1,48,144),(2,2,3),(2,3,3),(2,3,6),(2,3,8),(2,3,9),(2,3,12),
      (2,3,18),(2,3,48),(2,5,6),(2,5,10),(2,5,15),(2,6,9),(2,6,15),
      (3,3,4),(3,3,8),(3,4,4),(3,4,12),(3,4,36),(3,8,8),(3,8,12),
      (3,8,24),(3,8,48),(3,8,72),(3,10,30),(3,16,48),(3,40,120),(5,6,15),
      (5,8,24),(5,8,40),(8,9,24),(8,15,24)] →
    h ∣ 62208 →
    (∀ t : ℕ, t < 4096 → t%256 = m%256 →
        ∃ X Y Z : ℕ, X < 4096 ∧ Y < 4096 ∧ Z < 4096 ∧
          (h*(A*X^2+B*Y^2+C*Z^2))%4096 = t) →
    (∀ t : ℕ, t < 2187 → t%243 = m%243 →
        ∃ X Y Z : ℕ, X < 2187 ∧ Y < 2187 ∧ Z < 2187 ∧
          (h*(A*X^2+B*Y^2+C*Z^2))%2187 = t) →
    (∀ t : ℕ, t < 125 → t%5 = m%5 →
        ∃ X Y Z : ℕ, X < 125 ∧ Y < 125 ∧ Z < 125 ∧
          (h*(A*X^2+B*Y^2+C*Z^2))%125 = t) →
    ∃ X Y Z : ℕ, m = h*(A*X^2+B*Y^2+C*Z^2)

/-- A finite covering problem. The grid scale is R = 2^25, with
60817408 = 29R/16, 122683392 = 117R/32, 268435456 = 8R.
The modular parameter range is 12 * 311040 * (R * 3^13).
The witness bounds follow also from w dividing R*3^13, h dividing
2^8*3^5, the positive coefficients, J+c=y+z and the square identities. -/
def H3 : Prop :=
  ∀ y z S X E : ℕ, 60817408 ≤ y → y<122683392 → z<268435456 →
    S<199674999606639329280 → X<199674999606639329280 →
    E<199674999606639329280 → S%2=0 → S%3 ≠ 0 → S%5 ≠ 0 →
    ∃ w J c f g i a r A B C h p q l : ℕ,
    0<w ∧ w ∣ 53496602689536 ∧ z+1 ≤ J ∧ J+c=y+z ∧
    0<a ∧ a ≤ f ∧ a ≤ g ∧ a ≤ i ∧
    f*w ≤ 122683392 ∧ g*w ≤ 122683392 ∧ i*w ≤ 122683392 ∧
    (c+1)^3+2*(f^3+g^3+i^3)*w^3+536870912 ≤ y^3 ∧
    (y+1)^3 ≤ (c+1)^3+(2*(f^3+g^3+i^3)+6*a^3)*w^3 ∧
    r<311040 ∧
    J*(6*X^2+1)+2*J^3*S^2 ≡
      805306368*E+6*X*J^2*S+4*(f^3+g^3+i^3)*w^3*S^2+
      2*(f+g+i)*w+12*w*r [MOD 12*w*311040] ∧
    (A,B,C) ∈ [
      (1,1,1),(1,1,2),(1,1,3),(1,1,4),(1,1,5),(1,1,6),(1,1,8),
      (1,1,9),(1,1,12),(1,1,16),(1,1,24),(1,2,2),(1,2,3),(1,2,4),
      (1,2,5),(1,2,6),(1,2,8),(1,2,10),(1,2,16),(1,2,32),(1,3,3),
      (1,3,4),(1,3,6),(1,3,9),(1,3,10),(1,3,12),(1,3,18),(1,3,30),
      (1,3,36),(1,4,4),(1,4,6),(1,4,8),(1,4,12),(1,4,16),(1,4,24),
      (1,4,36),(1,5,5),(1,5,8),(1,5,10),(1,5,25),(1,5,40),(1,6,6),
      (1,6,9),(1,6,16),(1,6,18),(1,6,24),(1,8,8),(1,8,16),(1,8,24),
      (1,8,32),(1,8,40),(1,8,64),(1,9,9),(1,9,12),(1,9,24),(1,10,30),
      (1,12,12),(1,16,16),(1,16,24),(1,16,48),(1,24,24),(1,24,72),(1,40,120),
      (1,48,144),(2,2,3),(2,3,3),(2,3,6),(2,3,8),(2,3,9),(2,3,12),
      (2,3,18),(2,3,48),(2,5,6),(2,5,10),(2,5,15),(2,6,9),(2,6,15),
      (3,3,4),(3,3,8),(3,4,4),(3,4,12),(3,4,36),(3,8,8),(3,8,12),
      (3,8,24),(3,8,48),(3,8,72),(3,10,30),(3,16,48),(3,40,120),(5,6,15),
      (5,8,24),(5,8,40),(8,9,24),(8,15,24)] ∧
    h ∣ 62208 ∧
    f*p^2=h*A ∧ g*q^2=h*B ∧ i*l^2=h*C ∧
    (∀ t : ℕ, t<4096 → t%256=r%256 →
        ∃ U V W : ℕ, U<4096 ∧ V<4096 ∧ W<4096 ∧
          (h*(A*U^2+B*V^2+C*W^2))%4096=t) ∧
    (∀ t : ℕ, t<2187 → t%243=r%243 →
        ∃ U V W : ℕ, U<2187 ∧ V<2187 ∧ W<2187 ∧
          (h*(A*U^2+B*V^2+C*W^2))%2187=t) ∧
    (∀ t : ℕ, t<125 → t%5=r%5 →
        ∃ U V W : ℕ, U<125 ∧ V<125 ∧ W<125 ∧
          (h*(A*U^2+B*V^2+C*W^2))%125=t)

/-- In any consecutive block of length 2^k starting sufficiently far to
the right, solve 2*x^3+x = 3*n modulo 2^k by lifting a bit at a time. -/
theorem shift_lift (n a k : ℕ) (ha : 3*n ≤ 2*a^3) :
    ∃ x e : ℕ, a ≤ x ∧ x < a+2^k ∧ 2*x^3+x = 3*n+2^k*e := by
  induction k with
  | zero =>
    refine ⟨a, 2*a^3+a-3*n, le_rfl, ?_, ?_⟩ <;> rw [pow_zero] <;> omega
  | succ k ih =>
    obtain ⟨x,e,lo,hi,eq⟩ := ih
    rw [pow_succ]
    by_cases h : e%2=0
    · refine ⟨x, e/2, lo, by omega, ?_⟩
      have he : e = 2*(e/2) := by omega
      rw [eq, mul_assoc (2^k) 2, ← he]
    · refine ⟨x+2^k, e/2+1+3*x^2+3*x*2^k+(2^k)^2, by omega, by omega, ?_⟩
      have he : e = 2*(e/2)+1 := by omega
      rw [he] at eq
      linarith only [eq]

/-- Reduce to a scale s that is a positive power of two. -/
theorem choose_scale (n : ℕ) (hn : 1208925819614629174706176 ≤ n) :
    ∃ k : ℕ, 1 ≤ k ∧ 4*(33554432*2^k)^3 ≤ n ∧ n < 32*(33554432*2^k)^3 := by
  let L := Nat.log 8 (n / 4)
  have hl : 8^L ≤ n/4 := Nat.pow_log_le_self 8 (by omega)
  have hh : n/4 < 8^(L+1) := Nat.lt_pow_succ_log_self (by decide) _
  have hL : 26 ≤ L := by
    by_contra! h
    have hp : 8^(L+1) ≤ 8^26 := Nat.pow_le_pow_right (by decide) h
    norm_num at hp
    omega
  refine ⟨L-25, by omega, ?_⟩
  have es : 33554432 * 2^(L-25) = (2:ℕ)^L := by
    change 2^25 * 2^(L-25) = (2:ℕ)^L
    rw [← pow_add, Nat.add_sub_of_le (by omega : 25 ≤ L)]
  have ep : ((2:ℕ)^L)^3 = 8^L := by rw [← pow_mul,mul_comm,pow_mul]; rfl
  rw [es,ep]
  rw [pow_succ] at hh
  omega

/-- An all-integer replacement for rounding a cube root. -/
theorem choose_cut (n : ℕ) (hn : 0 < n) :
    ∃ a : ℕ, 2*a^3 < 3*n ∧ 3*n ≤ 2*(a+1)^3 := by
  have he : ∃ r : ℕ, 3*n ≤ 2*r^3 := by
    refine ⟨3*n, ?_⟩
    have h : 3*n ≤ (3*n)^3 := Nat.le_self_pow (by decide) _
    omega
  have h := Nat.find_spec he
  cases heq : Nat.find he with
  | zero => rw [heq] at h; norm_num at h; omega
  | succ a =>
    rw [heq] at h
    exact ⟨a,lt_of_not_ge (Nat.find_min he (by rw [heq]; exact Nat.lt_succ_self a)),h⟩

theorem normalized (n k : ℕ)
    (lo : 4*(33554432*2^k)^3 ≤ n) (hi : n < 32*(33554432*2^k)^3) :
    ∃ a x E y z : ℕ,
      2*a^3 < 3*n ∧ 3*n ≤ 2*(a+1)^3 ∧
      octahedral x = n + 268435456*2^k*E ∧
      60817408 ≤ y ∧ y < 122683392 ∧ z < 268435456 ∧
      y*2^k ≤ a ∧ a+1 ≤ (y+1)*2^k ∧
      a+1 + z*2^k ≤ x ∧ x ≤ a+(z+1)*2^k := by
  have hs : 0 < (2:ℕ)^k := by positivity
  obtain ⟨a,ha,hA⟩ := choose_cut n (lt_of_lt_of_le (by positivity) lo)
  obtain ⟨x,e,hx,hX,he⟩ := shift_lift n (a+1) (28+k) hA
  rw [pow_add, ← oct_scale] at he
  rw [pow_add] at hX
  have h3 : 3 ∣ 2^(28+k)*e := by
    rw [pow_add]
    exact (Nat.dvd_add_iff_right (dvd_mul_right 3 n)).mpr (he ▸ dvd_mul_right 3 (octahedral x))
  have hd : 3 ∣ e := (show Nat.Coprime 3 (2^(28+k)) from
    (by decide : Nat.Coprime 3 2).pow_right _).dvd_of_dvd_mul_left h3
  obtain ⟨E,rfl⟩ := hd
  have eq : octahedral x = n+268435456*2^k*E := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<3)
    rw [he]
    norm_num
    ring
  let y := a/2^k
  let z := (x-(a+1))/2^k
  have h1 : y*2^k ≤ a := Nat.div_mul_le_self _ _
  have h2 : a+1 ≤ (y+1)*2^k := by
    have hh := Nat.lt_mul_div_succ a hs
    dsimp [y]
    rw [mul_comm]
    exact hh
  have h3 : a+1+z*2^k ≤ x := by
    have hh : z*2^k ≤ x-(a+1) := Nat.div_mul_le_self _ _
    omega
  have h4 : x ≤ a+(z+1)*2^k := by
    have hh : x-(a+1) < 2^k*(z+1) := Nat.lt_mul_div_succ _ hs
    rw [mul_comm (2^k)] at hh
    omega
  refine ⟨a,x,E,y,z,ha,hA,eq,?_,?_,?_,h1,h2,h3,h4⟩
  · by_contra! h
    have le := Nat.pow_le_pow_left (h2.trans (Nat.mul_le_mul_right _ h)) 3
    have hp : 0 < (2^k)^3 := by positivity
    linarith only [lo,hA,le,hp]
  · by_contra! h
    have le := Nat.pow_le_pow_left ((Nat.mul_le_mul_right _ h).trans h1) 3
    linarith only [hi,ha,le]
  · by_contra! h
    have h5 := Nat.mul_le_mul_right (2^k) h
    norm_num at hX
    omega

theorem cube_dif (p q d : ℕ) (hp : p ≤ q) :
    (p+d)^3 + q^3 ≤ (q+d)^3 + p^3 := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hp
  calc
    _ ≤ (p+d)^3 + (p+r)^3 + 3*r*d*(2*p+r+d) := Nat.le_add_right _ _
    _ = _ := by ring

/-- The rectangle test, applied using two rounded integer coordinates.
Both extrema contain (c+1)^3, since the changes in y and z have opposite effects. -/
theorem cube_box {n s A x y z J c : ℕ}
    (ha : 2*A^3 < 3*n) (hA : 3*n ≤ 2*(A+1)^3)
    (hy : y*s ≤ A) (hY : A+1 ≤ (y+1)*s)
    (hz : A+1+z*s ≤ x) (hZ : x ≤ A+(z+1)*s)
    (hj : z+1 ≤ J) (hc : J+c = y+z) :
    ∃ u : ℕ, 0 < u ∧ u ≤ A ∧ x = u+J*s ∧
      2*u^3 + 2*y^3*s^3 < 3*n+2*(c+1)^3*s^3 ∧
      3*n+2*(c+1)^3*s^3 ≤ 2*u^3+2*(y+1)^3*s^3 := by
  have he := congrArg (fun t : ℕ => t*s) hc
  change (J+c)*s = (y+z)*s at he
  rw [add_mul,add_mul] at he
  have ej := Nat.mul_le_mul_right s hj
  obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le (show J*s ≤ x by omega)
  have hup : 0 < u := by omega
  have hua : u ≤ A := by omega
  refine ⟨u,hup,hua,hu.trans (add_comm _ _),?_,?_⟩
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hy
    rw [add_mul,one_mul] at hZ
    have hb : (c+1)*s ≤ y*s := Nat.mul_le_mul_right s (by omega)
    have h1 : u^3 ≤ ((c+1)*s+d)^3 :=
      Nat.pow_le_pow_left (by rw [add_mul,one_mul]; omega) _
    have h2 := cube_dif _ _ d hb
    rw [← hd] at h2
    linarith only [ha,h1,h2]
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hY
    have he' : y*s+s = A+1+d := by simpa [add_mul] using hd
    have h1 : ((c+1)*s)^3 ≤ (u+d)^3 :=
      Nat.pow_le_pow_left (by rw [add_mul,one_mul]; omega) _
    have h2 := cube_dif u (A+1) d (by omega)
    rw [← hd] at h2
    linarith only [hA,h1,h2]

theorem scaled_centres (u w s f g i : ℕ) :
    3*(octahedral u + 2*(octahedral (f*(w*s)) + octahedral (g*(w*s)) +
      octahedral (i*(w*s)))) =
    2*u^3 + 4*(f^3+g^3+i^3)*w^3*s^3 + (u+2*(f+g+i)*w*s) := by
  rw [mul_add,oct_scale,mul_left_comm 3 2, mul_add 3, mul_add 3,oct_scale,oct_scale,oct_scale]
  ring

theorem size_box {n s A y c u f g i w a : ℕ}
    (hA : A+1 ≤ (y+1)*s) (hy : y < 122683392)
    (hu : 0 < u) (hua : u ≤ A)
    (hlo : 2*u^3+2*y^3*s^3 < 3*n+2*(c+1)^3*s^3)
    (hhi : 3*n+2*(c+1)^3*s^3 ≤ 2*u^3+2*(y+1)^3*s^3)
    (hf : f*w ≤ 122683392) (hg : g*w ≤ 122683392) (hi : i*w ≤ 122683392)
    (hb : (c+1)^3+2*(f^3+g^3+i^3)*w^3+536870912 ≤ y^3)
    (ht : (y+1)^3 ≤ (c+1)^3+(2*(f^3+g^3+i^3)+6*a^3)*w^3) :
    let b := octahedral u + 2*(octahedral (f*(w*s)) + octahedral (g*(w*s)) +
      octahedral (i*(w*s)))
    b < n ∧ n < b + 4*a^3*(w*s)^3 := by
  let b := octahedral u + 2*(octahedral (f*(w*s)) + octahedral (g*(w*s)) +
    octahedral (i*(w*s)))
  have eq : 3*b = _ := scaled_centres u w s f g i
  change b < n ∧ n < b + 4*a^3*(w*s)^3
  constructor
  · have hya := Nat.mul_le_mul_right s (show y+1 ≤ 122683392 from hy)
    have hfs := Nat.mul_le_mul_right s hf
    have hgs := Nat.mul_le_mul_right s hg
    have his := Nat.mul_le_mul_right s hi
    have he : s ≤ s^3 := Nat.le_self_pow (by decide) _
    linarith only [Nat.mul_le_mul_right (s^3) hb, hya, hA, hua, hfs, hgs, his, he, eq, hlo]
  · linarith only [Nat.mul_le_mul_right (s^3) ht,hhi,eq,hu,Nat.zero_le ((f+g+i)*w*s)]

theorem lift_chart {s x e J f g i w r : ℕ} (hw : w ∣ 53496602689536)
    (h :
    let S := s%199674999606639329280
    let X := x%199674999606639329280
    let E := e%199674999606639329280
    J*(6*X^2+1)+2*J^3*S^2 ≡
      805306368*E+6*X*J^2*S+4*(f^3+g^3+i^3)*w^3*S^2+
      2*(f+g+i)*w+12*w*r [MOD 12*w*311040]) :
    J*(6*x^2+1)+2*J^3*s^2 ≡
      805306368*e+6*x*J^2*s+4*(f^3+g^3+i^3)*w^3*s^2+
      2*(f+g+i)*w+12*w*r [MOD 12*w*311040] := by
  have hd : 12*w*311040 ∣ 199674999606639329280 := by
    obtain ⟨k,hk⟩ := hw
    refine ⟨k, ?_⟩
    change 12*53496602689536*311040 = _
    rw [hk]; ring
  have hx := (Nat.mod_modEq x _).of_dvd hd
  have he := (Nat.mod_modEq e _).of_dvd hd
  have hs := (Nat.mod_modEq s _).of_dvd hd
  have hl := ((((hx.pow 2).mul_left 6).add (Nat.ModEq.refl 1)).mul_left J).add
    ((hs.pow 2).mul_left (2*J^3))
  have hm := (((hx.mul_left 6).mul_right (J^2)).mul hs)
  have hr := ((((he.mul_left 805306368).add hm).add
    ((hs.pow 2).mul_left (4*(f^3+g^3+i^3)*w^3))).add
    (Nat.ModEq.refl (2*(f+g+i)*w))).add (Nat.ModEq.refl (12*w*r))
  exact hl.symm.trans (Nat.ModEq.trans h hr)

/-- Use the congruence only at its actual modulus. The integer multiplier
is determined by its least nonnegative residue and the quotient. -/
theorem quotient_from_residue {p r d : ℕ} (hp : 0 < p) (hr : r < 311040)
    (he : 3*d ≡ p*r [MOD p*311040]) :
    ∃ m : ℕ, m%311040 = r ∧ 3*d = p*m := by
  have hl := Nat.mul_lt_mul_of_pos_left hr hp
  unfold Nat.ModEq at he
  rw [Nat.mod_eq_of_lt hl] at he
  refine ⟨r+311040*(3*d/(p*311040)),?_,?_⟩
  · rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr]
  · have h := Nat.mod_add_div (3*d) (p*311040)
    rw [he] at h
    rw [mul_add, ← mul_assoc p 311040]
    exact h.symm

theorem transfer {n s x e J u f g i w r : ℕ}
    (hs : 0 < s) (hw : 0 < w) (hr : r < 311040)
    (he : octahedral x = n+268435456*s*e) (hx : x = u+J*s)
    (hc : J*(6*x^2+1)+2*J^3*s^2 ≡
      805306368*e+6*x*J^2*s+4*(f^3+g^3+i^3)*w^3*s^2+
      2*(f+g+i)*w+12*w*r [MOD 12*w*311040])
    (hlo : octahedral u + 2*(octahedral (f*(w*s)) + octahedral (g*(w*s)) +
      octahedral (i*(w*s))) < n) :
    ∃ m : ℕ, m%311040 = r ∧
      n = octahedral u + 2*(octahedral (f*(w*s)) + octahedral (g*(w*s)) +
        octahedral (i*(w*s))) + 4*(w*s)*m := by
  let b := octahedral u + 2*(octahedral (f*(w*s)) + octahedral (g*(w*s)) +
    octahedral (i*(w*s)))
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show b ≤ n from hlo.le)
  have hb : 3*b = _ := scaled_centres u w s f g i
  let a := s*(805306368*e+6*x*J^2*s+4*(f^3+g^3+i^3)*w^3*s^2+2*(f+g+i)*w)
  have hl : s*(J*(6*x^2+1)+2*J^3*s^2) = a+3*d := by
    have h := oct_scale x
    rw [he,hd] at h
    dsimp [a]
    rw [hx] at h ⊢
    linarith only [h,hb]
  have hh := hc.mul_left' s
  rw [hl, mul_add s _ (12*w*r)] at hh
  have h := hh.add_left_cancel' a
  rw [show s*(12*w*r) = 12*(w*s)*r by ring,
      show s*(12*w*311040) = 12*(w*s)*311040 by ring] at h
  obtain ⟨m,hm,hq⟩ := quotient_from_residue (by positivity) hr h
  refine ⟨m,hm,?_⟩
  change n = b + _
  linarith only [hd,hq]

theorem pow_unit (k : ℕ) (hk : 1 ≤ k) :
    2^k%2 = 0 ∧ 2^k%3 ≠ 0 ∧ 2^k%5 ≠ 0 := by
  constructor
  · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hk
    rw [ht,pow_add,pow_one,Nat.mul_mod_right]
  · constructor
    · intro h
      exact (by decide : ¬ 3 ∣ 2)
        ((by decide : Nat.Prime 3).dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero h))
    · intro h
      exact (by decide : ¬ 5 ∣ 2)
        ((by decide : Nat.Prime 5).dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero h))

theorem large_pos (regular : H2) (cover : H3) (n : ℕ)
    (hn : 1208925819614629174706176 ≤ n) :
    ∃ k : Fin 7 → ℕ, (∀ j, 0 < k j) ∧ n = ∑ j, octahedral (k j) := by
  obtain ⟨k,hk,lo,hi⟩ := choose_scale n hn
  obtain ⟨a,x,e,y,z,h1,h2,hx,hl,hh,hz,y1,y2,z1,z2⟩ := normalized n k lo hi
  obtain ⟨p2,p3,p5⟩ := pow_unit k hk
  let L : ℕ := 199674999606639329280
  have hL : 0 < L := by decide
  obtain ⟨w,J,c,f,g,i,b,r,A,B,C,h,p,q,l,hw,hw',hj,hc,_,hf,hg,hi',
    hfw,hgw,hiw,hb,ht,hr,hmod,hg3,hh',hp,hq,hl',t2,t3,t5⟩ :=
    cover y z (2^k%L) (x%L) (e%L) hl hh hz (Nat.mod_lt _ hL) (Nat.mod_lt _ hL)
      (Nat.mod_lt _ hL)
      (by rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ L)]; exact p2)
      (by rw [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ L)]; exact p3)
      (by rw [Nat.mod_mod_of_dvd _ (by decide : 5 ∣ L)]; exact p5)
  obtain ⟨u,hu,hua,hxu,cl,ch⟩ := cube_box h1 h2 y1 y2 z1 z2 hj hc
  obtain ⟨low,high⟩ := size_box y2 hh hu hua cl ch hfw hgw hiw hb ht
  have he := lift_chart (s := 2^k) (x := x) (e := e) (J := J)
    (f := f) (g := g) (i := i) (r := r) hw' hmod
  obtain ⟨m,hm,hnm⟩ := transfer (by positivity) hw hr hx hxu he low
  have ht2 := congrArg (·%256) hm
  have ht3 := congrArg (·%243) hm
  have ht5 := congrArg (·%5) hm
  change m%311040%256 = r%256 at ht2
  change m%311040%243 = r%243 at ht3
  change m%311040%5 = r%5 at ht5
  rw [Nat.mod_mod_of_dvd _ (by decide : 256 ∣ 311040)] at ht2
  rw [Nat.mod_mod_of_dvd _ (by decide : 243 ∣ 311040)] at ht3
  rw [Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 311040)] at ht5
  obtain ⟨X,Y,Z,hm'⟩ := regular A B C h m hg3 hh'
    (fun t ht heq => t2 t ht (heq.trans ht2))
    (fun t ht heq => t3 t ht (heq.trans ht3))
    (fun t ht heq => t5 t ht (heq.trans ht5))
  have eq : m = f*(p*X)^2+g*(q*Y)^2+i*(l*Z)^2 := by
    rw [hm',mul_add h,mul_add h,← mul_assoc h A,← mul_assoc h B,← mul_assoc h C,
        ← hp,← hq,← hl']
    ring
  exact from_form hu hf hg hi' eq hnm high

end Octahedral
