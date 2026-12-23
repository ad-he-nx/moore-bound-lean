module

public import PreprintProofs.Pollock.Local
public import PreprintProofs.Pollock.Cone
public import PreprintProofs.Pollock.Diagonal

@[expose] public section


/-! Numerical rows and their arithmetic conditions.
A row supplies actual matrices or a fan. No representation is stored in it. -/
namespace Pollock

inductive Method where
  | integral (F : Mat)
  | diagonal (k : Vec)
  | cones (f : Fan)
  | rational (k : ℤ) (pool : List Mat)
deriving Repr

structure Row where
  A : Form
  B : Form
  δ : ℕ
  ℓ : ℤ
  r : Residues
  method : Method
deriving Repr

def Row.embedding (w : Row) : Prop :=
  match w.method with
  | .integral F => Short w.A w.ℓ ∧ Gram w.A w.B w.δ F
  | .diagonal k => Diagonal w.A w.B w.δ w.ℓ k
  | .cones f => f.check w.A w.B w.δ w.ℓ ⟨1,0,0⟩ ⟨0,1,0⟩ ⟨0,0,1⟩
  | .rational k pool => RationalTest w.A w.B w.δ w.ℓ w.r k pool

theorem Row.transfer {w : Row} (h : w.embedding) :
    Transfer w.A w.B w.δ w.ℓ w.r := by
  unfold embedding at h
  split at h
  · exact integral_transfer h.1 h.2
  · exact h.sound
  · exact cone_transfer h
  · exact h.sound

def Form.total (A : Form) : ℤ := (A.a:ℤ)+A.b+A.c
def Form.volume (A : Form) := cubes A.a A.b A.c
def Row.shift (w : Row) (t : ℤ) : ℤ := 2*w.A.total+12*t

structure Checked (w : Row) : Prop where
  length : 0 < w.ℓ
  size : w.A.total ≤ 384
  localTest : Local w.B w.δ w.r
  embedding : w.embedding

theorem Checked.length_exists {w : Row} (h : Checked w) (reg : w.B.Regular)
    {T : ℤ} (ht : 0 ≤ T) (hr : w.r.accepts T) :
    Length w.A.a w.A.b w.A.c T w.ℓ := by
  obtain ⟨x,y,z,hx,hy,hz,e⟩ := h.localTest.represent reg ht hr
  rw [e] at hr ⊢
  exact Row.transfer h.embedding ⟨x,y,z⟩ ⟨hx,hy,hz⟩ hr

theorem Checked.seven {w : Row} (h : Checked w) (reg : w.B.Regular)
    {N : ℕ} (hn : endpoint < N) {y M T : ℤ} (hm : 0 < M)
    (cell : Room N y M w.A.a w.A.b w.A.c w.ℓ)
    (eq : Target N y M w.A.a w.A.b w.A.c T)
    (hr : w.r.accepts T) : Rep 7 N := by
  obtain ⟨ht,hl⟩ := length_test hn hm (by positivity) (by positivity) (by positivity)
    h.size cell eq
  exact reduction (by positivity) (by positivity) (by positivity) hm.le cell.y_nonneg
    h.length hl eq (h.length_exists reg ht.le hr)

end Pollock
