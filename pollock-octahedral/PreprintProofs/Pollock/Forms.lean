module

public import PreprintProofs.Pollock.Bounds
public import Mathlib.Data.Int.ModEq

@[expose] public section


namespace Pollock

structure Form where
  a : ℕ
  b : ℕ
  c : ℕ
deriving DecidableEq, Repr

structure Residues where
  binary : ℤ
  ternary : ℤ
  aux : ℤ
deriving DecidableEq, Repr

def Residues.accepts (r : Residues) (T : ℤ) : Prop :=
  r.binary ≡ T [ZMOD 32] ∧ r.ternary ≡ T [ZMOD 9] ∧ r.aux ≡ T [ZMOD 35]

end Pollock
