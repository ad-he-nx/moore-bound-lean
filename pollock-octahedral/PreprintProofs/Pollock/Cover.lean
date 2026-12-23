module

public import PreprintProofs.Pollock.Rows
public import PreprintProofs.Pollock.Scale

@[expose] public section


/-!
A finite sufficient certificate for the tail. This is a common refinement
of the coordinates, avoiding rounded roots and survivor bookkeeping.
M = B R with B = 3·2^i. U and V are the lower integer endpoints of
cells for 3N/(4B³) and z/B in units of 1/H. An integer t absorbs a multiple
of 288, so z need not be reduced separately for each chosen scale.
The two auxiliary primes are encoded together by residues modulo 35.
-/
namespace Pollock

structure Cell where
  U : ℤ
  V : ℤ
  g : ℤ
  b : ℤ
  n : ℤ
  z : ℤ
deriving Repr

structure InGrid (H : ℤ) (c : Cell) : Prop where
  u_lo : (base:ℤ)^3*H ≤ c.U
  u_hi : c.U < 8*(base:ℤ)^3*H
  v_lo : 0 ≤ c.V
  v_hi : c.V < 3456*top*H
  square : SquareClass c.g
  b_range : 0 ≤ c.b ∧ c.b < 35
  b_unit : IsCoprime 35 c.b
  n_range : 0 ≤ c.n ∧ c.n < 35
  z_range : 0 ≤ c.z ∧ c.z < 35

structure Contains (H B N z : ℤ) (c : Cell) : Prop where
  u_lo : 4*B^3*c.U ≤ 3*N*H
  u_hi : 3*N*H < 4*B^3*(c.U+1)
  v_lo : B*c.V ≤ z*H
  v_hi : z*H < B*(c.V+1)
  square : c.g = z^2 % 32
  b_eq : c.b ≡ B [ZMOD 35]
  n_eq : c.n ≡ N [ZMOD 35]
  z_eq : c.z ≡ z [ZMOD 35]

def Row.value (w : Row) (M y t : ℤ) :=
  cubic y + 4*M^3*w.A.volume + 2*M*w.A.total + 12*M*t

lemma Row.value_congr (w : Row) {M m y z t : ℤ}
    (hm : m ≡ M [ZMOD 35]) (hy : z ≡ y [ZMOD 35]) :
    w.value m z t ≡ w.value M y t [ZMOD 35] := by
  have ec : cubic z ≡ cubic y [ZMOD 35] := ((hy.pow 3).mul_left 2).add hy
  exact ((ec.add (((hm.pow 3).mul_left 4).mul_right w.A.volume)).add
    ((hm.mul_left 2).mul_right w.A.total)).add ((hm.mul_left 12).mul_right t)

structure Choice where
  row : Row
  scale : Scale
  t : ℤ
deriving Repr

def Choice.hits (q : Choice) (H : ℤ) (c : Cell) : Prop :=
  let w := q.row
  let R := q.scale.factor
  let m := c.b*R
  let y := c.z-m*w.shift q.t
  Window H c.U c.V R (w.shift q.t) w.A.volume w.ℓ ∧
  w.r.binary ≡ q.t+(w.A.total+6*q.t)*c.g [ZMOD 32] ∧
  w.r.ternary ≡ q.t [ZMOD 9] ∧
  3*c.n ≡ w.value m y w.r.aux [ZMOD 35]

/-- Every variable in the grid ranges over an explicitly bounded set.
The list is data. In particular no condition here assumes Rep or Length. -/
structure Grid (H : ℤ) (choices : List Choice) : Prop where
  precision : 0 < H
  rows : ∀ q ∈ choices, Checked q.row
  cover : ∀ c : Cell, InGrid H c → ∃ q ∈ choices, q.hits H c

lemma aux_class {w : Row} {N M y T : ℤ} (hm : IsCoprime 35 (12*M))
    (eq : Target N y M w.A.a w.A.b w.A.c T)
    (test : 3*N ≡ w.value M y w.r.aux [ZMOD 35]) :
    w.r.aux ≡ T [ZMOD 35] := by
  have e : 3*N = w.value M y T := eq
  rw [e] at test
  apply Int.modEq_iff_dvd.mpr
  apply hm.dvd_of_dvd_mul_left
  rw [show 12*M*(T-w.r.aux) = w.value M y T - w.value M y w.r.aux by
    unfold Row.value; ring]
  exact Int.modEq_iff_dvd.mp test.symm

theorem Choice.apply {q : Choice} {H : ℤ} (hh : 0 < H) (hw : Checked q.row)
    (reg : q.row.B.Regular) {N : ℕ} (hn : endpoint < N) {i : ℕ} {z : ℤ}
    (hz : 3 ∣ z) (hr : 3456*(unit i*q.scale.factor) ∣ 3*(N:ℤ) - cubic z)
    {c : Cell} (mem : Contains H (unit i) N z c) (hit : q.hits H c) : Rep 7 N := by
  let M := unit i*q.scale.factor
  let y := z-M*q.row.shift q.t
  obtain ⟨win,two,three,aux⟩ := hit
  rw [mem.square] at two
  obtain ⟨T,eq,ht,hu⟩ := integral_target (a:=q.row.A.a) (b:=q.row.A.b)
    (c:=q.row.A.c) (t:=q.t) (y:=y) (q.scale.mult48 i) hz hr (by change 3456*M ∣ y-y; simp)
  have hc := window_room (a:=q.row.A.a) (b:=q.row.A.b) (c:=q.row.A.c)
    hh (unit_pos i) mem.u_lo mem.u_hi mem.v_lo mem.v_hi win
  apply hw.seven reg hn (mul_pos (unit_pos i) q.scale.pos) hc eq
  refine ⟨two.trans (Int.modEq_iff_dvd.mpr ht),three.trans (Int.modEq_iff_dvd.mpr hu),?_⟩
  apply aux_class (q.scale.coprime i) eq
  have em := mem.b_eq.mul_right q.scale.factor
  exact (mem.n_eq.mul_left 3).symm.trans (aux.trans
    (q.row.value_congr em (mem.z_eq.sub (em.mul_right (q.row.shift q.t)))))

lemma mod35 (x : ℤ) : 0 ≤ x%35 ∧ x%35 < 35 := by omega

theorem place {H B N z : ℤ} (hh : 0 < H) (hb : 0 < B) (co : IsCoprime 35 B)
    (lo : 4*B^3*(base:ℤ)^3 ≤ 3*N) (hi : 3*N < 4*B^3*(8*(base:ℤ)^3))
    (zl : 0 ≤ z) (zu : z < 3456*B*top) :
    ∃ c : Cell, InGrid H c ∧ Contains H B N z c := by
  let d := 4*B^3
  have hd : 0 < d := by unfold d; positivity
  let U := 3*N*H/d
  let V := z*H/B
  have hco : IsCoprime 35 (B%35) := by
    apply IsCoprime.of_add_mul_left_right (z:=B/35)
    rw [Int.emod_add_mul_ediv]
    exact co
  refine ⟨⟨U,V,z^2%32,B%35,N%35,z%35⟩,
    ⟨?_,?_,?_,?_,square_class z,mod35 B,hco,mod35 N,mod35 z⟩,
    ⟨?_,?_,?_,?_,rfl,?_,?_,?_⟩⟩
  · apply Int.le_ediv_of_mul_le hd
    unfold d
    linarith only [mul_le_mul_of_nonneg_right lo hh.le]
  · apply Int.ediv_lt_of_lt_mul hd
    unfold d
    linarith only [mul_lt_mul_of_pos_right hi hh]
  · exact Int.ediv_nonneg (mul_nonneg zl hh.le) hb.le
  · apply Int.ediv_lt_of_lt_mul hb
    linarith only [mul_lt_mul_of_pos_right zu hh]
  · exact (mul_comm _ _).le.trans (Int.ediv_mul_le _ hd.ne')
  · exact (Int.lt_ediv_add_one_mul_self _ hd).trans_eq (mul_comm _ _)
  · exact (mul_comm _ _).le.trans (Int.ediv_mul_le _ hb.ne')
  · exact (Int.lt_ediv_add_one_mul_self _ hb).trans_eq (mul_comm _ _)
  all_goals simp [Int.ModEq]

/-- The arithmetic tail, conditional on regularity and a finite covering.
This conclusion has no remaining quantifier over approximation precision. -/
theorem tail {H : ℤ} {choices : List Choice} (grid : Grid H choices)
    (reg : ∀ q ∈ choices, q.row.B.Regular) {N : ℕ} (hn : endpoint < N) :
    Rep 7 N := by
  obtain ⟨i,lo,hi⟩ := normalize_scale hn
  obtain ⟨z,zl,zu,hz,hr⟩ := common_root N i
  obtain ⟨c,hc,mem⟩ := place grid.precision (unit_pos i) (unit_coprime i) lo hi zl zu
  obtain ⟨q,hq,hit⟩ := grid.cover c hc
  exact q.apply grid.precision (grid.rows q hq) (reg q hq) hn hz (hr q.scale) mem hit

end Pollock
