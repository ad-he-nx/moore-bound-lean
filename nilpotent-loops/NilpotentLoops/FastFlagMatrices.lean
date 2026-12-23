module

public import NilpotentLoops.FlagKernels

/-! Injectivity of a binary matrix can be checked at zero. -/

@[expose] public section

namespace NilpotentLoops.FixedSystem

open Function

theorem matrix_bijective_iff {r : Nat} (v : Fin r → Kernel 2 r) :
    Bijective (matrixHom v) ↔ ∀ x, matrixHom v x = 0 → x = 0 :=
  (Finite.injective_iff_bijective).symm.trans (injective_iff_map_eq_zero (matrixHom v))

def matrixCandidateFast {r : Nat} (s : List Nat) (v : Fin r → Kernel 2 r) :
    Option (flagGroup r s) :=
  if h : ∀ x, matrixHom v x = 0 → x = 0 then
    let b := Multiplicative.ofAdd (matrixAut v ((matrix_bijective_iff v).mpr h))
    if hb : b ∈ flagGroup r s then some ⟨b,hb⟩ else none
  else none

end NilpotentLoops.FixedSystem
