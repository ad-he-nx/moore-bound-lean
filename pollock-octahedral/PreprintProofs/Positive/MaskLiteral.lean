module

public import Lean.Elab.Term
public meta import Lean.Elab.Term

@[expose] public section


/-! The elaborator proposes bitsets as balanced trees of shifts and bitwise ORs.
The bounded leaves keep the decimal representation of each literal small on
export. Each tile still proves equality with the shift computation in Lean. -/
namespace Pollock.PositiveDraft.Tiles
open Lean Elab Term

meta def generate (L w : Nat) (sources : List (Nat × Nat × Nat × Nat)) : Nat := Id.run do
  let mut result := 0
  for (a,m,first,count) in sources do
    for j in [first:first+count] do
      let i := j+1
      let s := a + (2*i*i*i+i)/3
      if s < L then
        result := result ||| (m >>> (L-s))
      else if s < L+w then
        result := result ||| (m <<< (s-L))
  return result &&& ((1 <<< w)-1)

/-- Use binary concatenation to keep the depth logarithmic in the tile width. -/
private meta partial def packBits (n w offset : Nat) : Expr :=
  if n == 0 then mkRawNatLit 0
  else if w ≤ 12288 then
    -- Sparse chunks often have the same low bits. Including the position
    -- distinguishes their hashes during term sharing and export. The shift
    -- discards this index before any bitset calculation.
    let chunk := (n <<< 32) + offset % (1 <<< 32)
    mkApp2 (mkConst ``Nat.shiftRight) (mkRawNatLit chunk) (mkRawNatLit 32)
  else
    let k := w / 2
    let high := packBits (n >>> k) (w - k) (offset + k)
    let low := packBits (n &&& ((1 <<< k) - 1)) k offset
    mkApp2 (mkConst ``Nat.lor)
      (mkApp2 (mkConst ``Nat.shiftLeft) high (mkRawNatLit k)) low

/-- Recover the candidate from a previous tile for the next shift calculation. -/
private meta partial def unpackBits : Expr → Option Nat
  | .lit (.natVal n) => some n
  | .app (.app (.const ``Nat.shiftRight _) (.lit (.natVal n))) (.lit (.natVal k)) =>
    some (n >>> k)
  | .app (.app (.const ``Nat.lor _) (.app (.app (.const ``Nat.shiftLeft _) h)
      (.lit (.natVal k)))) l => do
    return ((← unpackBits h) <<< k) ||| (← unpackBits l)
  | _ => none

syntax "bitLiteral " num num " [" (ident num num num),* "]" : term

elab_rules : term
  | `(bitLiteral $l:num $w:num [ $[$names:ident $offsets:num $starts:num $counts:num],* ]) => do
    let mut tasks := []
    for nm in names, a in offsets, s in starts, n in counts do
      let id ← resolveGlobalConstNoOverload nm
      let info ← getConstInfo id
      let some m := info.value?.bind unpackBits | throwErrorAt nm "expected a tile bitset"
      tasks := (a.getNat,m,s.getNat,n.getNat) :: tasks
    return packBits (generate l.getNat w.getNat tasks) w.getNat l.getNat

end Pollock.PositiveDraft.Tiles

