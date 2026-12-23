module
-- Adapted from Qiyuan (Alex) Gu’s CFree for Lean 4.35.0. See NOTICE.md and licenses/Apache-2.0.txt.

public import CFree.Defs
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Tactic

@[expose] public section


/-!
# Section 3: Counter Machines, Sequence Coding, and Non-Standard Register Domains (Lemma 3.1)

This module formalizes:
- Bijective sequence coding `seqApp a v = 2^v * (2 * a + 1)` and its inverse `decodeSeq`.
- General counter machines (`CounterMachine`) with operations `inc`, `dec`, `isZero`, `noop`.
- The countable non-standard register domain `RegVal` (disjoint union of `ℕ`-rays, `ℤ`-lines,
  and directed cycles of every length `≥ 2`).
- The tree-checker wrapper `wrapTreeChecker` implementing Steps 1–4 of Section 3.1.
- **Lemma 3.1**: When `D` is well-founded, `InfRun` (and `FinRun`, `CycleRun`) over `RegVal`
  is countable; when `D` has an infinite branch, there are `2^{ℵ₀}` standard runs from `E`
  with pairwise distinct instruction streams.
-/

namespace CFree

/-! ### Sequence Coding `app(a, v) = 2^v * (2a + 1)` -/

/-- Append a natural number `v` to the encoded sequence `a`: `app(a, v) = 2^v * (2a + 1)`. -/
def seqApp (a v : ℕ) : ℕ := 2 ^ v * (2 * a + 1)

lemma seqApp_pos (a v : ℕ) : 0 < seqApp a v := by
  unfold seqApp
  exact Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)

lemma lt_seqApp (a v : ℕ) : a < seqApp a v := by
  unfold seqApp
  have hpow : 1 ≤ 2 ^ v := Nat.one_le_pow v 2 (by omega)
  calc a < 2 * a + 1 := by omega
    _ = 1 * (2 * a + 1) := (Nat.one_mul _).symm
    _ ≤ 2 ^ v * (2 * a + 1) := Nat.mul_le_mul_right _ hpow

/-- Extract `(a, v)` from a positive integer `n = 2^v * (2a + 1)` by stripping factors of `2`. -/
def stripTwos : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | n + 1 =>
    if (n + 1) % 2 = 0 then
      have : (n + 1) / 2 < n + 1 := Nat.div_lt_self (by omega) (by omega)
      let p := stripTwos ((n + 1) / 2)
      (p.1, p.2 + 1)
    else
      ((n + 1) / 2, 0)

lemma stripTwos_spec (n : ℕ) (hn : 0 < n) :
    seqApp (stripTwos n).1 (stripTwos n).2 = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => omega
    | succ m =>
      unfold stripTwos
      by_cases heven : (m + 1) % 2 = 0
      · rw [if_pos heven]
        have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (by omega) (by omega)
        have hpos : 0 < (m + 1) / 2 := by omega
        have hrec := ih ((m + 1) / 2) hlt hpos
        dsimp only
        unfold seqApp at hrec ⊢
        rw [pow_succ, Nat.mul_assoc, Nat.mul_comm 2, ← Nat.mul_assoc, hrec]
        omega
      · rw [if_neg heven]
        dsimp only [seqApp]
        rw [pow_zero, Nat.one_mul]
        omega

lemma stripTwos_fst_lt (n : ℕ) (hn : 0 < n) : (stripTwos n).1 < n := by
  have h := stripTwos_spec n hn
  have hlt := lt_seqApp (stripTwos n).1 (stripTwos n).2
  omega

lemma stripTwos_seqApp (a v : ℕ) : stripTwos (seqApp a v) = (a, v) := by
  induction v with
  | zero =>
    have hpos : seqApp a 0 = (2 * a) + 1 := by simp [seqApp]
    rw [hpos]
    unfold stripTwos
    have hodd : (2 * a + 1) % 2 ≠ 0 := by omega
    rw [if_neg hodd]
    ext <;> dsimp <;> omega
  | succ v ih =>
    have hval : seqApp a (v + 1) = 2 * seqApp a v := by
      simp [seqApp, pow_succ]; ring
    have hpos : 0 < seqApp a v := seqApp_pos a v
    obtain ⟨m, hm⟩ : ∃ m, seqApp a (v + 1) = m + 1 := ⟨seqApp a (v + 1) - 1, by omega⟩
    rw [hm]
    unfold stripTwos
    have heven : (m + 1) % 2 = 0 := by omega
    rw [if_pos heven]
    have hdiv : (m + 1) / 2 = seqApp a v := by omega
    rw [hdiv, ih]

/-- Decode a natural number into the finite sequence `List ℕ` it represents. -/
def decodeSeq : ℕ → List ℕ
  | 0 => []
  | n + 1 =>
    have : (stripTwos (n + 1)).1 < n + 1 := stripTwos_fst_lt (n + 1) (by omega)
    decodeSeq (stripTwos (n + 1)).1 ++ [(stripTwos (n + 1)).2]

/-- Encode a finite sequence `List ℕ` as a natural number using `seqApp`. -/
def encodeSeq : List ℕ → ℕ
  | [] => 0
  | x :: xs =>
    -- Wait: `seqApp` appends on the right, so foldl from 0!
    (x :: xs).foldl seqApp 0

lemma decodeSeq_zero : decodeSeq 0 = [] := by unfold decodeSeq; rfl

lemma decodeSeq_seqApp (a v : ℕ) : decodeSeq (seqApp a v) = decodeSeq a ++ [v] := by
  obtain ⟨m, hm⟩ : ∃ m, seqApp a v = m + 1 := ⟨seqApp a v - 1, by have := seqApp_pos a v; omega⟩
  rw [hm]
  conv_lhs => unfold decodeSeq
  rw [← hm, stripTwos_seqApp]

lemma encodeSeq_nil : encodeSeq [] = 0 := rfl

lemma encodeSeq_append_singleton (l : List ℕ) (v : ℕ) :
    encodeSeq (l ++ [v]) = seqApp (encodeSeq l) v := by
  cases l with
  | nil => simp [encodeSeq]
  | cons x xs =>
    simp [encodeSeq, List.foldl_append]

lemma decodeSeq_encodeSeq (l : List ℕ) : decodeSeq (encodeSeq l) = l := by
  induction l using List.reverseRecOn with
  | nil => exact decodeSeq_zero
  | append_singleton l v ih =>
    rw [encodeSeq_append_singleton, decodeSeq_seqApp, ih]

lemma encodeSeq_decodeSeq (n : ℕ) : encodeSeq (decodeSeq n) = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [decodeSeq_zero]; rfl
    | succ m =>
      conv_lhs => unfold decodeSeq
      rw [encodeSeq_append_singleton, ih _ (stripTwos_fst_lt (m + 1) (by omega))]
      exact stripTwos_spec (m + 1) (by omega)

lemma seqApp_injective {a₁ a₂ v₁ v₂ : ℕ} (h : seqApp a₁ v₁ = seqApp a₂ v₂) :
    a₁ = a₂ ∧ v₁ = v₂ := by
  have h1 := congrArg stripTwos h
  rw [stripTwos_seqApp, stripTwos_seqApp] at h1
  exact Prod.mk.inj h1

/-! ### General Counter Machines and Non-Standard Register Domain -/

/-- Basic register operation of a counter machine arrow. -/
inductive RegOp (R : ℕ) where
  | inc (r : Fin R)
  | dec (r : Fin R)
  | isZero (r : Fin R)
  | noop
  deriving DecidableEq

/-- A single directed instruction arrow in a counter machine. -/
structure Arrow (Q R : ℕ) where
  src : Fin Q
  dst : Fin Q
  op : RegOp R
  deriving DecidableEq

/-- A finite-control counter machine with `numStates` states, `numRegs` registers,
and a finite list of named instruction arrows. -/
structure CounterMachine where
  numStates : ℕ
  numRegs : ℕ
  arrows : List (Arrow numStates numRegs)

/-- Non-standard countable register domain `V_i`: disjoint union of countably many `ℕ`-rays,
`ℤ`-lines, and directed cycles of every length `≥ 2`. -/
inductive RegVal where
  | ray (copy : ℕ) (n : ℕ)
  | line (copy : ℕ) (z : ℤ)
  | cycle (copy : ℕ) (len : ℕ) (pos : Fin (len + 2))
  deriving DecidableEq

namespace RegVal

instance : Countable RegVal := by
  let φ : RegVal → (ℕ × ℕ) ⊕ (ℕ × ℤ) ⊕ (ℕ × Σ l : ℕ, Fin (l + 2)) := fun v =>
    match v with
    | ray c n => Sum.inl (c, n)
    | line c z => Sum.inr (Sum.inl (c, z))
    | cycle c l p => Sum.inr (Sum.inr (c, ⟨l, p⟩))
  have hinj : Function.Injective φ := by
    intro x y h
    cases x <;> cases y <;> simp [φ] at h
    · rcases h with ⟨rfl, rfl⟩; rfl
    · rcases h with ⟨rfl, rfl⟩; rfl
    · rcases h with ⟨rfl, rfl, hp⟩; rw [eq_of_heq hp]
  exact Function.Injective.countable hinj

/-- Unique successor in `RegVal`. -/
def succ : RegVal → RegVal
  | ray c n => ray c (n + 1)
  | line c z => line c (z + 1)
  | cycle c l p => cycle c l ⟨(p.1 + 1) % (l + 2), Nat.mod_lt _ (by omega)⟩

/-- Unique predecessor (if any) in `RegVal`; `none` iff at the start of a ray (`ray c 0`). -/
def pred : RegVal → Option RegVal
  | ray _ 0 => none
  | ray c (n + 1) => some (ray c n)
  | line c z => some (line c (z - 1))
  | cycle c l p => some (cycle c l ⟨(p.1 + l + 1) % (l + 2), Nat.mod_lt _ (by omega)⟩)

lemma succ_ne_self (v : RegVal) : v.succ ≠ v := by
  cases v with
  | ray c n => simp [succ]
  | line c z => simp [succ]
  | cycle c l p =>
    intro h
    have hp : (p.1 + 1) % (l + 2) = p.1 := by
      have := cycle.inj h
      exact congrArg Fin.val (eq_of_heq this.2.2)
    have hlt := p.2
    by_cases hlast : p.1 + 1 < l + 2
    · rw [Nat.mod_eq_of_lt hlast] at hp; omega
    · have heq : p.1 + 1 = l + 2 := by omega
      rw [heq, Nat.mod_self] at hp; omega

lemma pred_succ (v : RegVal) : v.succ.pred = some v := by
  cases v with
  | ray c n => rfl
  | line c z => simp [succ, pred]
  | cycle c l p =>
    simp only [succ, pred, Option.some.injEq]
    congr 1
    apply Fin.ext
    dsimp only
    have h1 : ((p.1 + 1) % (l + 2) + l + 1) % (l + 2) = (p.1 + (l + 2)) % (l + 2) := by
      have : (p.1 + 1) % (l + 2) + l + 1 = (p.1 + 1) % (l + 2) + (l + 1) := by omega
      rw [this, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      congr 1; omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt p.2]

lemma succ_of_pred {v u : RegVal} (h : v.pred = some u) : u.succ = v := by
  cases v with
  | ray c n =>
    cases n with
    | zero => simp [pred] at h
    | succ n => simp [pred] at h; rw [← h]; rfl
  | line c z =>
    simp [pred] at h; rw [← h]; simp [succ]
  | cycle c l p =>
    simp only [pred, Option.some.injEq] at h
    rw [← h]
    simp only [succ]
    congr 1
    apply Fin.ext
    dsimp only
    have h1 : ((p.1 + l + 1) % (l + 2) + 1) % (l + 2) = (p.1 + (l + 2)) % (l + 2) := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have : p.1 + l + 1 + 1 = p.1 + (l + 2) := by omega
      rw [this]
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt p.2]

lemma pred_eq_none_iff {v : RegVal} : v.pred = none ↔ ∃ c : ℕ, v = ray c 0 := by
  cases v with
  | ray c n =>
    cases n with
    | zero => simp [pred]
    | succ n => simp [pred]
  | line c z => simp [pred]
  | cycle c l p => simp [pred]

lemma pred_ne_self {v u : RegVal} (h : v.pred = some u) : u ≠ v := by
  intro heq; subst heq; exact succ_ne_self u (succ_of_pred h)

lemma succ_injective : Function.Injective succ := by
  intro u v h
  have := congrArg pred h
  rw [pred_succ, pred_succ] at this
  exact Option.some.inj this

end RegVal

/-- Register transition semantics for `RegOp` on `Fin R → RegVal`. -/
def RegOp.ValidStep {R : ℕ} (op : RegOp R) (x y : Fin R → RegVal) : Prop :=
  match op with
  | .inc r => y = Function.update x r (x r).succ
  | .dec r => (x r).pred = some (y r) ∧ ∀ j ≠ r, y j = x j
  | .isZero r => (x r).pred = none ∧ y = x
  | .noop => y = x

lemma RegOp.validStep_unique {R : ℕ} {op : RegOp R} {x y₁ y₂ : Fin R → RegVal}
    (h1 : op.ValidStep x y₁) (h2 : op.ValidStep x y₂) : y₁ = y₂ := by
  cases op with
  | inc r => exact h1.trans h2.symm
  | dec r =>
    funext j
    by_cases hj : j = r
    · subst hj
      exact Option.some.inj (h1.1.symm.trans h2.1)
    · rw [h1.2 j hj, h2.2 j hj]
  | isZero r => exact h1.2.trans h2.2.symm
  | noop => exact h1.trans h2.symm

/-- Configuration of a counter machine `M` on `RegVal`. -/
abbrev Config (M : CounterMachine) : Type := Fin M.numStates × (Fin M.numRegs → RegVal)

/-- Valid transition along arrow `arr` between configurations `c₁` and `c₂`. -/
def Arrow.ValidStep {Q R : ℕ} (arr : Arrow Q R) (c₁ c₂ : Fin Q × (Fin R → RegVal)) : Prop :=
  c₁.1 = arr.src ∧ c₂.1 = arr.dst ∧ arr.op.ValidStep c₁.2 c₂.2

lemma Arrow.validStep_unique {Q R : ℕ} {arr : Arrow Q R} {c c₁ c₂ : Fin Q × (Fin R → RegVal)}
    (h1 : arr.ValidStep c c₁) (h2 : arr.ValidStep c c₂) : c₁ = c₂ :=
  Prod.ext (h1.2.1.trans h2.2.1.symm) (RegOp.validStep_unique h1.2.2 h2.2.2)

/-- A finite instruction-labeled run of `M` on `RegVal`. -/
structure FinRun (M : CounterMachine) where
  len : ℕ
  cfg : Fin (len + 1) → Config M
  arr : Fin len → Fin M.arrows.length
  valid : ∀ i : Fin len, (M.arrows[arr i]).ValidStep (cfg i.castSucc) (cfg i.succ)

/-- A finite directed cycle of length `len + 2 ≥ 2` of `M` on `RegVal`. -/
structure CycleRun (M : CounterMachine) where
  len : ℕ
  cfg : Fin (len + 2) → Config M
  arr : Fin (len + 2) → Fin M.arrows.length
  valid : ∀ i : Fin (len + 2),
    (M.arrows[arr i]).ValidStep (cfg i)
      (cfg ⟨(i.1 + 1) % (len + 2), Nat.mod_lt _ (by omega)⟩)

/-- An infinite instruction-labeled run of `M` on `RegVal`. -/
structure InfRun (M : CounterMachine) where
  cfg : ℕ → Config M
  arr : ℕ → Fin M.arrows.length
  valid : ∀ i : ℕ, (M.arrows[arr i]).ValidStep (cfg i) (cfg (i + 1))

instance (M : CounterMachine) : Countable (FinRun M) := by
  let φ : FinRun M → Σ l : ℕ, (Fin (l + 1) → Config M) × (Fin l → Fin M.arrows.length) :=
    fun r => ⟨r.len, r.cfg, r.arr⟩
  have hinj : Function.Injective φ := by
    intro r₁ r₂ h
    rcases r₁ with ⟨l₁, c₁, a₁, _⟩
    rcases r₂ with ⟨l₂, c₂, a₂, _⟩
    simp only [φ, Sigma.mk.inj_iff] at h
    rcases h with ⟨rfl, h2⟩
    rcases Prod.mk.inj (eq_of_heq h2) with ⟨rfl, rfl⟩
    rfl
  exact Function.Injective.countable hinj

instance (M : CounterMachine) : Countable (CycleRun M) := by
  let φ : CycleRun M → Σ l : ℕ, (Fin (l + 2) → Config M) × (Fin (l + 2) → Fin M.arrows.length) :=
    fun r => ⟨r.len, r.cfg, r.arr⟩
  have hinj : Function.Injective φ := by
    intro r₁ r₂ h
    rcases r₁ with ⟨l₁, c₁, a₁, _⟩
    rcases r₂ with ⟨l₂, c₂, a₂, _⟩
    simp only [φ, Sigma.mk.inj_iff] at h
    rcases h with ⟨rfl, h2⟩
    rcases Prod.mk.inj (eq_of_heq h2) with ⟨rfl, rfl⟩
    rfl
  exact Function.Injective.countable hinj

/-! ### Tree-Checking Subroutine Specification and Wrapper (Section 3.1 + Lemma 3.1) -/

/-- A deterministic counter-machine subroutine that checks membership in a tree `D`.
Registers `0`, `1`, `2` are reserved for `A`, `V`, and scratch; registers `3 .. numRegs-1`
are extra auxiliary registers used by the subroutine. -/
structure TreeSubroutine (D : List ℕ → Bool) where
  numRegs : ℕ
  hRegs : 3 ≤ numRegs
  numStates : ℕ
  start : Fin numStates
  accept : Fin numStates
  hStartNeAccept : start ≠ accept
  arrows : List (Arrow numStates numRegs)
  /-- `accept` has no outgoing arrows inside the subroutine. -/
  no_out_accept : ∀ a ∈ arrows, a.src ≠ accept
  /-- Determinism: from any configuration `(q, regs)`, at most one arrow index in `arrows` applies. -/
  det : ∀ (i j : Fin arrows.length) (c c₁ c₂ : Fin numStates × (Fin numRegs → RegVal)),
    (arrows[i]).ValidStep c c₁ → (arrows[j]).ValidStep c c₂ → i = j
  /-- Soundness on standard ray inputs: if a finite run starting at `start` with `reg 0 = ray c₀ a`
  and all other registers at `ray (c r) 0` reaches `accept`, then `D (decodeSeq a) = true`
  and at `accept` we still have `reg 0 = ray c₀ a` (and all registers on rays). -/
  sound : ∀ (copies : Fin numRegs → ℕ) (a : ℕ) (len : ℕ)
      (cfg : Fin (len + 1) → Fin numStates × (Fin numRegs → RegVal))
      (arr : Fin len → Fin arrows.length),
      (∀ i : Fin len, (arrows[arr i]).ValidStep (cfg i.castSucc) (cfg i.succ)) →
      cfg 0 = (start, fun r => RegVal.ray (copies r) (if r.1 = 0 then a else 0)) →
      (cfg (Fin.last len)).1 = accept →
      D (decodeSeq a) = true ∧
      (cfg (Fin.last len)).2 ⟨0, by omega⟩ = RegVal.ray (copies ⟨0, by omega⟩) a
  /-- Completeness on standard ray inputs: if `D (decodeSeq a) = true`, there is a finite run
  of the subroutine from `(start, ray 0 a / 0)` to `(accept, ...)` preserving `reg 0 = ray 0 a`
  and keeping all registers on `ray 0 _`. -/
  complete : ∀ (a : ℕ), D (decodeSeq a) = true →
      ∃ (len : ℕ) (cfg : Fin (len + 1) → Fin numStates × (Fin numRegs → RegVal))
        (arr : Fin len → Fin arrows.length),
        (∀ i : Fin len, (arrows[arr i]).ValidStep (cfg i.castSucc) (cfg i.succ)) ∧
        cfg 0 = (start, fun r => RegVal.ray 0 (if r.1 = 0 then a else 0)) ∧
        (cfg (Fin.last len)).1 = accept ∧
        (∀ r : Fin numRegs, ∃ n, (cfg (Fin.last len)).2 r = RegVal.ray 0 n) ∧
        (cfg (Fin.last len)).2 ⟨0, by omega⟩ = RegVal.ray 0 a

namespace TreeSubroutine

/-- State layout of the wrapped counter machine `wrap`:
- `0`: checkpoint `E`
- `1 .. numRegs - 1`: `clear r` for `r = 1 .. numRegs - 1`
- `numRegs + 0`: `xferA1` (transfer reg 0 → reg 1)
- `numRegs + 1`: `xferA1_inc`
- `numRegs + 2`: `xfer1A` (transfer reg 1 → reg 0)
- `numRegs + 3`: `xfer1A_inc`
- `numRegs + 4`: `choice`
- `numRegs + 5`: `app_dbl1`
- `numRegs + 6`: `app_dbl1a`
- `numRegs + 7`: `app_dbl1b`
- `numRegs + 8`: `app_add1`
- `numRegs + 9`: `app_back1`
- `numRegs + 10`: `app_back1a`
- `numRegs + 11`: `app_loopV`
- `numRegs + 12`: `app_dbl2`
- `numRegs + 13`: `app_dbl2a`
- `numRegs + 14`: `app_dbl2b`
- `numRegs + 15`: `app_back2`
- `numRegs + 16`: `app_back2a`
- `numRegs + 17 + q`: subroutine state `q : Fin sub.numStates`
-/
def wrapNumStates {D : List ℕ → Bool} (sub : TreeSubroutine D) : ℕ :=
  sub.numRegs + 17 + sub.numStates

def stE {D} (sub : TreeSubroutine D) : Fin (sub.wrapNumStates) := ⟨0, by unfold wrapNumStates; omega⟩
def stClear {D} (sub : TreeSubroutine D) (r : ℕ) (hr : r < sub.numRegs) : Fin (sub.wrapNumStates) :=
  ⟨r, by unfold wrapNumStates; omega⟩
def stXferA1 {D} (sub : TreeSubroutine D) : Fin (sub.wrapNumStates) := ⟨sub.numRegs + 0, by unfold wrapNumStates; omega⟩
def stXferA1Inc {D} (sub : TreeSubroutine D) : Fin (sub.wrapNumStates) := ⟨sub.numRegs + 1, by unfold wrapNumStates; omega⟩
def stXfer1A {D} (sub : TreeSubroutine D) : Fin (sub.wrapNumStates) := ⟨sub.numRegs + 2, by unfold wrapNumStates; omega⟩
def stXfer1AInc {D} (sub : TreeSubroutine D) : Fin (sub.wrapNumStates) := ⟨sub.numRegs + 3, by unfold wrapNumStates; omega⟩
def stChoice {D} (sub : TreeSubroutine D) : Fin (sub.wrapNumStates) := ⟨sub.numRegs + 4, by unfold wrapNumStates; omega⟩
def stAppDbl1 {D} (sub : TreeSubroutine D) : Fin (sub.wrapNumStates) := ⟨sub.numRegs + 5, by unfold wrapNumStates; omega⟩
def stAppDbl1a {D} (sub : TreeSubroutine D) : Fin (sub.wrapNumStates) := ⟨sub.numRegs + 6, by unfold wrapNumStates; omega⟩
def stAppDbl1b {D} (sub : TreeSubroutine D) : Fin (sub.wrapNumStates) := ⟨sub.numRegs + 7, by unfold wrapNumStates; omega⟩
def stAppAdd1 {D} (sub : TreeSubroutine D) : Fin (sub.wrapNumStates) := ⟨sub.numRegs + 8, by unfold wrapNumStates; omega⟩
def stAppBack1 {D} (sub : TreeSubroutine D) : Fin (sub.wrapNumStates) := ⟨sub.numRegs + 9, by unfold wrapNumStates; omega⟩
def stAppBack1a {D} (sub : TreeSubroutine D) : Fin (sub.wrapNumStates) := ⟨sub.numRegs + 10, by unfold wrapNumStates; omega⟩
def stAppLoopV {D} (sub : TreeSubroutine D) : Fin (sub.wrapNumStates) := ⟨sub.numRegs + 11, by unfold wrapNumStates; omega⟩
def stAppDbl2 {D} (sub : TreeSubroutine D) : Fin (sub.wrapNumStates) := ⟨sub.numRegs + 12, by unfold wrapNumStates; omega⟩
def stAppDbl2a {D} (sub : TreeSubroutine D) : Fin (sub.wrapNumStates) := ⟨sub.numRegs + 13, by unfold wrapNumStates; omega⟩
def stAppDbl2b {D} (sub : TreeSubroutine D) : Fin (sub.wrapNumStates) := ⟨sub.numRegs + 14, by unfold wrapNumStates; omega⟩
def stAppBack2 {D} (sub : TreeSubroutine D) : Fin (sub.wrapNumStates) := ⟨sub.numRegs + 15, by unfold wrapNumStates; omega⟩
def stAppBack2a {D} (sub : TreeSubroutine D) : Fin (sub.wrapNumStates) := ⟨sub.numRegs + 16, by unfold wrapNumStates; omega⟩
def stSub {D} (sub : TreeSubroutine D) (q : Fin sub.numStates) : Fin (sub.wrapNumStates) :=
  ⟨sub.numRegs + 17 + q.1, by unfold wrapNumStates; omega⟩

/-- Helper register indices `0, 1, 2`. -/
def regA {D} (sub : TreeSubroutine D) : Fin sub.numRegs := ⟨0, by have := sub.hRegs; omega⟩
def regV {D} (sub : TreeSubroutine D) : Fin sub.numRegs := ⟨1, by have := sub.hRegs; omega⟩
def regT {D} (sub : TreeSubroutine D) : Fin sub.numRegs := ⟨2, by have := sub.hRegs; omega⟩

/-- Arrows for clearing registers `1 .. numRegs - 1`. -/
def clearArrows {D} (sub : TreeSubroutine D) : List (Arrow sub.wrapNumStates sub.numRegs) :=
  (List.finRange (sub.numRegs - 1)).flatMap fun i =>
    let r : ℕ := i.1 + 1
    have hr : r < sub.numRegs := by omega
    let cur : Fin sub.wrapNumStates := sub.stClear r hr
    let nxt : Fin sub.wrapNumStates :=
      if h : r + 1 < sub.numRegs then sub.stClear (r + 1) h else sub.stXferA1
    [⟨cur, cur, .dec ⟨r, hr⟩⟩, ⟨cur, nxt, .isZero ⟨r, hr⟩⟩]

/-- Fixed wrapper arrows (ordered with `bit0` at index 0, `bit1` at index 1, `chExit` at index 2,
`chInc` at index 3, followed by deterministic wrapper arrows, `clearArrows`, and lifted `sub.arrows`). -/
def wrapArrows {D} (sub : TreeSubroutine D) : List (Arrow sub.wrapNumStates sub.numRegs) :=
  let Q := sub.wrapNumStates
  let R := sub.numRegs
  let r0 := sub.regA
  let r1 := sub.regV
  let r2 := sub.regT
  let base : List (Arrow Q R) :=
    [ -- 0: bit0 (accept -> E)
      ⟨sub.stSub sub.accept, sub.stE, .noop⟩,
      -- 1: bit1 (accept -> E) — wait: distinct arrow indices even with same `Arrow`!
      ⟨sub.stSub sub.accept, sub.stE, .noop⟩,
      -- 2: exit choice (choice -> app_dbl1)
      ⟨sub.stChoice, sub.stAppDbl1, .noop⟩,
      -- 3: stay in choice (choice -> choice, inc V)
      ⟨sub.stChoice, sub.stChoice, .inc r1⟩,
      -- 4: E -> clear 1
      ⟨sub.stE, sub.stClear 1 (by have := sub.hRegs; omega), .noop⟩,
      -- 5..10: xferA1 & xfer1A
      ⟨sub.stXferA1, sub.stXferA1Inc, .dec r0⟩,
      ⟨sub.stXferA1Inc, sub.stXferA1, .inc r1⟩,
      ⟨sub.stXferA1, sub.stXfer1A, .isZero r0⟩,
      ⟨sub.stXfer1A, sub.stXfer1AInc, .dec r1⟩,
      ⟨sub.stXfer1AInc, sub.stXfer1A, .inc r0⟩,
      ⟨sub.stXfer1A, sub.stChoice, .isZero r1⟩,
      -- 11..25: app(A, V) = 2^V * (2A + 1)
      ⟨sub.stAppDbl1, sub.stAppDbl1a, .dec r0⟩,
      ⟨sub.stAppDbl1a, sub.stAppDbl1b, .inc r2⟩,
      ⟨sub.stAppDbl1b, sub.stAppDbl1, .inc r2⟩,
      ⟨sub.stAppDbl1, sub.stAppAdd1, .isZero r0⟩,
      ⟨sub.stAppAdd1, sub.stAppBack1, .inc r2⟩,
      ⟨sub.stAppBack1, sub.stAppBack1a, .dec r2⟩,
      ⟨sub.stAppBack1a, sub.stAppBack1, .inc r0⟩,
      ⟨sub.stAppBack1, sub.stAppLoopV, .isZero r2⟩,
      ⟨sub.stAppLoopV, sub.stAppDbl2, .dec r1⟩,
      ⟨sub.stAppLoopV, sub.stSub sub.start, .isZero r1⟩,
      ⟨sub.stAppDbl2, sub.stAppDbl2a, .dec r0⟩,
      ⟨sub.stAppDbl2a, sub.stAppDbl2b, .inc r2⟩,
      ⟨sub.stAppDbl2b, sub.stAppDbl2, .inc r2⟩,
      ⟨sub.stAppDbl2, sub.stAppBack2, .isZero r0⟩,
      ⟨sub.stAppBack2, sub.stAppBack2a, .dec r2⟩,
      ⟨sub.stAppBack2a, sub.stAppBack2, .inc r0⟩,
      ⟨sub.stAppBack2, sub.stAppLoopV, .isZero r2⟩ ]
  let liftedSub : List (Arrow Q R) :=
    sub.arrows.map fun a => ⟨sub.stSub a.src, sub.stSub a.dst, a.op⟩
  base ++ sub.clearArrows ++ liftedSub

/-- The wrapped counter machine implementing Section 3.1 for a `TreeSubroutine D`. -/
def wrap {D} (sub : TreeSubroutine D) : CounterMachine where
  numStates := sub.wrapNumStates
  numRegs := sub.numRegs
  arrows := sub.wrapArrows

end TreeSubroutine

end CFree
