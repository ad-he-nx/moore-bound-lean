module

public import NilpotentLoops.Computation
public import Init.Data.BitVec.Bitblast

/-! Catalogue scans with arithmetic on the visited mask. A single lookup or
update uses division by a power of two and avoids bit-by-bit recursion. -/

@[expose] public section

namespace NilpotentLoops.OrbitCatalog

def readMask (mask i : Nat) : Bool :=
  decide ((mask / 2 ^ i) % 2 = 1)

theorem readMask_eq (mask i : Nat) : readMask mask i = mask.testBit i :=
  Nat.testBit_eq_decide_div_mod_eq.symm

def setMask (mask i : Nat) : Nat :=
  if readMask mask i then mask else mask + 2 ^ i

private theorem add_eq_or_of_and_zero (a b : Nat) (h : a &&& b = 0) :
    a + b = a ||| b := by
  let w := max (a+1) (b+1)
  have ha : a < 2 ^ w :=
    (Nat.lt_two_pow_self (n := a)).trans_le (Nat.pow_le_pow_right (by decide) (by
      exact (Nat.le_succ a).trans (le_max_left _ _)))
  have hb : b < 2 ^ w :=
    (Nat.lt_two_pow_self (n := b)).trans_le (Nat.pow_le_pow_right (by decide) (by
      exact (Nat.le_succ b).trans (le_max_right _ _)))
  let x := BitVec.ofNat w a
  let y := BitVec.ofNat w b
  have hx : x.toNat = a := (BitVec.toNat_ofNat a w).trans (Nat.mod_eq_of_lt ha)
  have hy : y.toNat = b := (BitVec.toNat_ofNat b w).trans (Nat.mod_eq_of_lt hb)
  have hxy : x &&& y = 0 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, hx, hy, h]
    exact ((BitVec.toNat_ofNat 0 w).trans (Nat.zero_mod _)).symm
  have he := congrArg BitVec.toNat (BitVec.add_eq_or_of_and_eq_zero x y hxy)
  simpa only [BitVec.toNat_add_of_and_eq_zero hxy, BitVec.toNat_or, hx, hy] using he

theorem setMask_eq (mask i : Nat) : setMask mask i = mask ||| (1 <<< i) := by
  rw [setMask, readMask_eq, Nat.shiftLeft_eq, one_mul]
  cases h : mask.testBit i
  · simp only [Bool.false_eq_true, ite_false]
    apply add_eq_or_of_and_zero
    simp [Nat.and_two_pow, h]
  · simp only [ite_true]
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_or, Nat.testBit_two_pow]
    by_cases hj : i = j
    · subst j
      simp [h]
    · simp [hj]

universe u v

variable {G : Type u} [Group G] {X : Type v} [MulAction G X]

def markFast (key : X → Nat) (gs : List G) (x : X) (mask : Nat) : Nat :=
  gs.foldl (fun m g => setMask m (key (g • x))) mask

theorem markFast_eq (key : X → Nat) (gs : List G) (x : X) (mask : Nat) :
    markFast key gs x mask = mark key gs x mask := by
  simp only [markFast, mark, setMask_eq]

def stepFast (key : X → Nat) (gs : List G) (good : X → Bool) (s : State X) (x : X) : State X :=
  if good x && !readMask s.mask (key x) then ⟨markFast key gs x s.mask, x :: s.reps⟩ else s

theorem stepFast_eq (key : X → Nat) (gs : List G) (good : X → Bool) :
    stepFast key gs good = step key gs good := by
  funext s x
  simp only [stepFast, step, readMask_eq, markFast_eq]

def runFast (key : X → Nat) (gs : List G) (good : X → Bool) (xs : List X) : List X :=
  (xs.foldl (stepFast key gs good) ⟨0, []⟩).reps

theorem runFast_eq (key : X → Nat) (gs : List G) (good : X → Bool) (xs : List X) :
    runFast key gs good xs = run key gs good xs := by
  simp only [runFast, run, stepFast_eq]

end NilpotentLoops.OrbitCatalog

namespace NilpotentLoops.Cochain

variable {X A : Type} {Q : Loop X} [DecidableEq X] [Fintype X]
variable [AddCommGroup A] [DecidableEq A] [Fintype A]

def catalogueFast {n l : Nat} (q : PointLabels Q.one n) (a : PointLabels (0 : A) l)
    (good : Cochain Q A → Bool) : List (Cochain Q A) :=
  let enc := code q a.equiv
  OrbitCatalog.runFast (fun h => (enc h).val) (Relabel.enum q a) good
    ((List.finRange ((l + 1) ^ (n * n))).map enc.symm)

theorem catalogueFast_eq {n l : Nat} (q : PointLabels Q.one n) (a : PointLabels (0 : A) l)
    (good : Cochain Q A → Bool) : catalogueFast q a good = catalogue q a good := by
  simp only [catalogueFast, catalogue, OrbitCatalog.runFast_eq]

end NilpotentLoops.Cochain
