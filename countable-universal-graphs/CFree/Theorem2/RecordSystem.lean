module
-- Adapted from Qiyuan (Alex) Gu’s CFree for Lean 4.35.0. See NOTICE.md and licenses/Apache-2.0.txt.

public import CFree.Theorem2.CounterMachine
public import Mathlib.Logic.Equiv.List
public import Mathlib.Tactic

@[expose] public section

set_option backward.privateInPublic true


/-!
# Section 4: Compatible Record Systems, Universal Record System (Lemma 4.1), and Obstruction (4.3)

This module formalizes Section 4 of the proof:
- Record arities `recArity`, field roles (`fieldKind`, `timeIdx`, `timeRegIdx`, `succIndices`,
  `zeroIndex`), record systems `RecordSystem`, compatibility `Compatible`, and record-preserving
  injections `RecordEmb`.
- **Lemma 4.1** (`exists_universal_recordSystem`): when `InfRun M` is countable, there is a
  countable compatible record system embedding every countable compatible record system.
- **Section 4.3 obstruction** (`infRunRecordSystem`, `no_universal_recordSystem_of_runs`):
  when `2^{ℵ₀}` infinite runs have pairwise distinct arrow streams, no countable compatible
  record system embeds all of them.
-/

namespace CFree

/-! ### Record Arities and Field Indexing -/

/-- Whether a register operation modifies a register and therefore requires an extra target-value
field in its record tuple. -/
def RegOp.hasDstVal {R : ℕ} : RegOp R → Bool
  | .inc _ => true
  | .dec _ => true
  | .isZero _ => false
  | .noop => false

/-- The modified register of an `inc` or `dec` operation, if any. -/
def RegOp.modReg {R : ℕ} : RegOp R → Option (Fin R)
  | .inc r => some r
  | .dec r => some r
  | .isZero _ => none
  | .noop => none

/-- Arity of a record with label `j`: `numRegs + 3` for `inc`/`dec`, `numRegs + 2` otherwise. -/
def recArity (M : CounterMachine) (j : Fin M.arrows.length) : ℕ :=
  if (M.arrows[j.1]).op.hasDstVal then M.numRegs + 3 else M.numRegs + 2

lemma two_le_recArity (M : CounterMachine) (j : Fin M.arrows.length) : 2 ≤ recArity M j := by
  unfold recArity
  split <;> omega

lemma recArity_le (M : CounterMachine) (j : Fin M.arrows.length) :
    recArity M j ≤ M.numRegs + 3 := by
  unfold recArity
  split <;> omega

lemma recArity_of_hasDstVal {M : CounterMachine} {j : Fin M.arrows.length}
    (h : (M.arrows[j.1]).op.hasDstVal = true) : recArity M j = M.numRegs + 3 := by
  simp [recArity, h]

lemma recArity_of_not_hasDstVal {M : CounterMachine} {j : Fin M.arrows.length}
    (h : (M.arrows[j.1]).op.hasDstVal = false) : recArity M j = M.numRegs + 2 := by
  simp [recArity, h]

lemma hasDstVal_of_ge {M : CounterMachine} {j : Fin M.arrows.length} {k : Fin (recArity M j)}
    (hge : ¬ k.1 < M.numRegs + 2) : (M.arrows[j.1]).op.hasDstVal = true := by
  have hk := k.2
  unfold recArity at hk
  cases hb : (M.arrows[j.1]).op.hasDstVal
  · simp [hb] at hk; omega
  · rfl

/-- Source time field index (`0`). -/
def srcTimeIdx (M : CounterMachine) (j : Fin M.arrows.length) : Fin (recArity M j) :=
  ⟨0, by have := two_le_recArity M j; omega⟩

/-- Target time field index (`1`). -/
def dstTimeIdx (M : CounterMachine) (j : Fin M.arrows.length) : Fin (recArity M j) :=
  ⟨1, by have := two_le_recArity M j; omega⟩

/-- Time field index: `false` for source time (`0`), `true` for target time (`1`). -/
def timeIdx (M : CounterMachine) (j : Fin M.arrows.length) (isDst : Bool) : Fin (recArity M j) :=
  if isDst then dstTimeIdx M j else srcTimeIdx M j

/-- Control state declared at the source (`false`) or target (`true`) time of arrow `j`. -/
def timeState (M : CounterMachine) (j : Fin M.arrows.length) (isDst : Bool) : Fin M.numStates :=
  if isDst then (M.arrows[j.1]).dst else (M.arrows[j.1]).src

/-- Source register value field index (`2 + r`). -/
def srcRegIdx (M : CounterMachine) (j : Fin M.arrows.length) (r : Fin M.numRegs) :
    Fin (recArity M j) :=
  ⟨2 + r.1, by unfold recArity; split <;> omega⟩

/-- Target register value field index: `M.numRegs + 2` if arrow `j` modifies `r`, else `2 + r`. -/
def dstRegIdx (M : CounterMachine) (j : Fin M.arrows.length) (r : Fin M.numRegs) :
    Fin (recArity M j) :=
  if h : (M.arrows[j.1]).op.modReg = some r then
    ⟨M.numRegs + 2, by
      have hdst : (M.arrows[j.1]).op.hasDstVal = true := by
        cases hop : (M.arrows[j.1]).op <;> simp [RegOp.modReg, RegOp.hasDstVal, hop] at h ⊢
      rw [recArity_of_hasDstVal hdst]; omega⟩
  else
    srcRegIdx M j r

/-- Register value field index at source (`false`) or target (`true`) time of arrow `j`. -/
def timeRegIdx (M : CounterMachine) (j : Fin M.arrows.length) (isDst : Bool)
    (r : Fin M.numRegs) : Fin (recArity M j) :=
  if isDst then dstRegIdx M j r else srcRegIdx M j r

/-- Kind of field `k` in a record for arrow `j`: `none` for time, `some r` for register `r`. -/
def fieldKind (M : CounterMachine) (j : Fin M.arrows.length) (k : Fin (recArity M j)) :
    Option (Fin M.numRegs) :=
  if h0 : k.1 < 2 then
    none
  else if h1 : k.1 < M.numRegs + 2 then
    some ⟨k.1 - 2, by omega⟩
  else
    (M.arrows[j.1]).op.modReg

lemma fieldKind_srcTimeIdx (M : CounterMachine) (j : Fin M.arrows.length) :
    fieldKind M j (srcTimeIdx M j) = none := by
  simp [fieldKind, srcTimeIdx]

lemma fieldKind_dstTimeIdx (M : CounterMachine) (j : Fin M.arrows.length) :
    fieldKind M j (dstTimeIdx M j) = none := by
  simp [fieldKind, dstTimeIdx]

lemma fieldKind_timeIdx (M : CounterMachine) (j : Fin M.arrows.length) (b : Bool) :
    fieldKind M j (timeIdx M j b) = none := by
  cases b <;> simp [timeIdx, fieldKind_srcTimeIdx, fieldKind_dstTimeIdx]

lemma fieldKind_srcRegIdx (M : CounterMachine) (j : Fin M.arrows.length) (r : Fin M.numRegs) :
    fieldKind M j (srcRegIdx M j r) = some r := by
  unfold fieldKind srcRegIdx
  have h1 : ¬ (2 + r.1 < 2) := by omega
  have h2 : 2 + r.1 < M.numRegs + 2 := by omega
  simp [h1, h2]

lemma fieldKind_dstRegIdx (M : CounterMachine) (j : Fin M.arrows.length) (r : Fin M.numRegs) :
    fieldKind M j (dstRegIdx M j r) = some r := by
  unfold dstRegIdx
  split_ifs with h
  · unfold fieldKind
    have h1 : ¬ (M.numRegs + 2 < 2) := by omega
    simp [h1, h]
  · exact fieldKind_srcRegIdx M j r

lemma fieldKind_timeRegIdx (M : CounterMachine) (j : Fin M.arrows.length) (b : Bool)
    (r : Fin M.numRegs) : fieldKind M j (timeRegIdx M j b r) = some r := by
  cases b <;> simp [timeRegIdx, fieldKind_srcRegIdx, fieldKind_dstRegIdx]

lemma fieldKind_eq_none_iff {M : CounterMachine} {j : Fin M.arrows.length}
    {k : Fin (recArity M j)} :
    fieldKind M j k = none ↔ ∃ b : Bool, k = timeIdx M j b := by
  constructor
  · intro hk
    unfold fieldKind at hk
    by_cases h0 : k.1 < 2
    · by_cases hz : k.1 = 0
      · exact ⟨false, Fin.ext (by simpa [timeIdx, srcTimeIdx] using hz)⟩
      · exact ⟨true, Fin.ext (by simp [timeIdx, dstTimeIdx]; omega)⟩
    · by_cases h1 : k.1 < M.numRegs + 2
      · simp [h0, h1] at hk
      · simp [h0, h1] at hk
        have hdst : (M.arrows[j.1]).op.hasDstVal = true := hasDstVal_of_ge h1
        cases hop : (M.arrows[j.1]).op <;> simp [RegOp.hasDstVal, RegOp.modReg, hop] at hdst hk
  · rintro ⟨b, rfl⟩
    exact fieldKind_timeIdx M j b

/-- Pair of field indices `(fromIdx, toIdx)` declaring a successor edge on register `r`
(`inc r` declares `src → dst`, `dec r` declares `dst → src`). -/
def succIndices (M : CounterMachine) (j : Fin M.arrows.length) (r : Fin M.numRegs) :
    Option (Fin (recArity M j) × Fin (recArity M j)) :=
  match (M.arrows[j.1]).op with
  | .inc r' => if r' = r then some (srcRegIdx M j r, dstRegIdx M j r) else none
  | .dec r' => if r' = r then some (dstRegIdx M j r, srcRegIdx M j r) else none
  | _ => none

/-- Field index declaring register `r` to be zero (`isZero r`). -/
def zeroIndex (M : CounterMachine) (j : Fin M.arrows.length) (r : Fin M.numRegs) :
    Option (Fin (recArity M j)) :=
  match (M.arrows[j.1]).op with
  | .isZero r' => if r' = r then some (srcRegIdx M j r) else none
  | _ => none

lemma succIndices_ne {M : CounterMachine} {j : Fin M.arrows.length} {r : Fin M.numRegs}
    {a b : Fin (recArity M j)} (h : succIndices M j r = some (a, b)) : a ≠ b := by
  unfold succIndices at h
  cases hop : (M.arrows[j.1]).op <;> simp [hop] at h
  · rcases h with ⟨rfl, rfl, rfl⟩
    intro heq
    have hval := congrArg Fin.val heq
    simp [srcRegIdx, dstRegIdx, RegOp.modReg, hop] at hval
    omega
  · rcases h with ⟨rfl, rfl, rfl⟩
    intro heq
    have hval := congrArg Fin.val heq
    simp [srcRegIdx, dstRegIdx, RegOp.modReg, hop] at hval
    omega

lemma succIndices_fieldKind {M : CounterMachine} {j : Fin M.arrows.length} {r : Fin M.numRegs}
    {a b : Fin (recArity M j)} (h : succIndices M j r = some (a, b)) :
    fieldKind M j a = some r ∧ fieldKind M j b = some r := by
  unfold succIndices at h
  cases hop : (M.arrows[j.1]).op <;> simp [hop] at h
  · rcases h with ⟨hrr, rfl, rfl⟩
    exact ⟨fieldKind_srcRegIdx M j r, fieldKind_dstRegIdx M j r⟩
  · rcases h with ⟨hrr, rfl, rfl⟩
    exact ⟨fieldKind_dstRegIdx M j r, fieldKind_srcRegIdx M j r⟩

lemma zeroIndex_fieldKind {M : CounterMachine} {j : Fin M.arrows.length} {r : Fin M.numRegs}
    {a : Fin (recArity M j)} (h : zeroIndex M j r = some a) :
    fieldKind M j a = some r := by
  unfold zeroIndex at h
  cases hop : (M.arrows[j.1]).op <;> simp [hop] at h
  rcases h with ⟨_, rfl⟩
  exact fieldKind_srcRegIdx M j r

/-! ### Record Systems, Compatibility, and Embeddings -/

/-- A record system for counter machine `M` on vertex set `V`: a family of labeled tuples of
pairwise distinct vertices. -/
structure RecordSystem (M : CounterMachine) (V : Type*) where
  hasRec : ∀ j : Fin M.arrows.length, (Fin (recArity M j) → V) → Prop
  inj : ∀ j tup, hasRec j tup → Function.Injective tup

namespace RecordSystem

/-- Successor declaration `x → y` on register `r` in record system `S`. -/
def RegSucc {M : CounterMachine} {V : Type*} (S : RecordSystem M V) (r : Fin M.numRegs)
    (x y : V) : Prop :=
  ∃ (j : Fin M.arrows.length) (tup : Fin (recArity M j) → V) (a b : Fin (recArity M j)),
    S.hasRec j tup ∧ succIndices M j r = some (a, b) ∧ tup a = x ∧ tup b = y

/-- Zero declaration on register `r` in record system `S`. -/
def RegZero {M : CounterMachine} {V : Type*} (S : RecordSystem M V) (r : Fin M.numRegs)
    (x : V) : Prop :=
  ∃ (j : Fin M.arrows.length) (tup : Fin (recArity M j) → V) (a : Fin (recArity M j)),
    S.hasRec j tup ∧ zeroIndex M j r = some a ∧ tup a = x

lemma regSucc_ne {M : CounterMachine} {V : Type*} {S : RecordSystem M V} {r : Fin M.numRegs}
    {x y : V} (h : S.RegSucc r x y) : x ≠ y := by
  rcases h with ⟨j, tup, a, b, hrec, hidx, rfl, rfl⟩
  exact fun heq => succIndices_ne hidx (S.inj j tup hrec heq)

end RecordSystem

/-- Compatibility of a record system `S` with counter machine `M` (Section 4.1, conditions 1–3). -/
def Compatible (M : CounterMachine) {V : Type*} (S : RecordSystem M V) : Prop :=
  -- Condition 1: A point cannot be both a time and a register value, nor belong to two registers.
  (∀ (j₁ j₂ : Fin M.arrows.length) (tup₁ : Fin (recArity M j₁) → V)
      (tup₂ : Fin (recArity M j₂) → V) (k₁ : Fin (recArity M j₁)) (k₂ : Fin (recArity M j₂)),
      S.hasRec j₁ tup₁ → S.hasRec j₂ tup₂ → tup₁ k₁ = tup₂ k₂ →
      fieldKind M j₁ k₁ = fieldKind M j₂ k₂) ∧
  -- Condition 2a: Any time appearing in two records declares the same state and register values.
  (∀ (j₁ j₂ : Fin M.arrows.length) (tup₁ : Fin (recArity M j₁) → V)
      (tup₂ : Fin (recArity M j₂) → V) (b₁ b₂ : Bool),
      S.hasRec j₁ tup₁ → S.hasRec j₂ tup₂ →
      tup₁ (timeIdx M j₁ b₁) = tup₂ (timeIdx M j₂ b₂) →
      timeState M j₁ b₁ = timeState M j₂ b₂ ∧
      ∀ r : Fin M.numRegs, tup₁ (timeRegIdx M j₁ b₁ r) = tup₂ (timeRegIdx M j₂ b₂ r)) ∧
  -- Condition 2b: Two records with the same source time have the same label and entire tuple.
  (∀ (j₁ j₂ : Fin M.arrows.length) (tup₁ : Fin (recArity M j₁) → V)
      (tup₂ : Fin (recArity M j₂) → V),
      S.hasRec j₁ tup₁ → S.hasRec j₂ tup₂ →
      tup₁ (srcTimeIdx M j₁) = tup₂ (srcTimeIdx M j₂) →
      ∃ h : j₁ = j₂, ∀ k : Fin (recArity M j₁),
        tup₁ k = tup₂ (k.cast (congrArg (recArity M) h))) ∧
  -- Condition 3: For each register, declared successor pairs form a partial injection and zeros
  -- have no declared predecessor.
  (∀ r : Fin M.numRegs,
      (∀ x y₁ y₂, S.RegSucc r x y₁ → S.RegSucc r x y₂ → y₁ = y₂) ∧
      (∀ x₁ x₂ y, S.RegSucc r x₁ y → S.RegSucc r x₂ y → x₁ = x₂) ∧
      (∀ x y, S.RegZero r y → ¬ S.RegSucc r x y))

/-- A record-preserving injection between record systems. -/
structure RecordEmb (M : CounterMachine) {V W : Type*}
    (S₁ : RecordSystem M V) (S₂ : RecordSystem M W) where
  toEmbedding : V ↪ W
  map_rec : ∀ j tup, S₁.hasRec j tup → S₂.hasRec j (toEmbedding ∘ tup)

namespace RecordEmb

instance {M : CounterMachine} {V W : Type*} {S₁ : RecordSystem M V} {S₂ : RecordSystem M W} :
    CoeFun (RecordEmb M S₁ S₂) (fun _ => V → W) :=
  ⟨fun e => e.toEmbedding⟩

def comp {M : CounterMachine} {U V W : Type*}
    {S₁ : RecordSystem M U} {S₂ : RecordSystem M V} {S₃ : RecordSystem M W}
    (g : RecordEmb M S₂ S₃) (f : RecordEmb M S₁ S₂) : RecordEmb M S₁ S₃ where
  toEmbedding := f.toEmbedding.trans g.toEmbedding
  map_rec j tup h := g.map_rec j (f.toEmbedding ∘ tup) (f.map_rec j tup h)

end RecordEmb

/-- Compatibility pulls back along any record-preserving injection. -/
theorem compatible_of_recordEmb {M : CounterMachine} {V W : Type*}
    {S₁ : RecordSystem M V} {S₂ : RecordSystem M W}
    (e : RecordEmb M S₁ S₂) (h₂ : Compatible M S₂) : Compatible M S₁ := by
  rcases h₂ with ⟨h1, h2a, h2b, h3⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j₁ j₂ tup₁ tup₂ k₁ k₂ hr₁ hr₂ heq
    exact h1 j₁ j₂ _ _ k₁ k₂ (e.map_rec j₁ tup₁ hr₁) (e.map_rec j₂ tup₂ hr₂)
      (congrArg e.toEmbedding heq)
  · intro j₁ j₂ tup₁ tup₂ b₁ b₂ hr₁ hr₂ heq
    have h := h2a j₁ j₂ _ _ b₁ b₂ (e.map_rec j₁ tup₁ hr₁) (e.map_rec j₂ tup₂ hr₂)
      (congrArg e.toEmbedding heq)
    exact ⟨h.1, fun r => e.toEmbedding.injective (h.2 r)⟩
  · intro j₁ j₂ tup₁ tup₂ hr₁ hr₂ heq
    rcases h2b j₁ j₂ _ _ (e.map_rec j₁ tup₁ hr₁) (e.map_rec j₂ tup₂ hr₂)
      (congrArg e.toEmbedding heq) with ⟨hj, htup⟩
    exact ⟨hj, fun k => e.toEmbedding.injective (htup k)⟩
  · intro r
    have mapSucc : ∀ x y, S₁.RegSucc r x y → S₂.RegSucc r (e x) (e y) := by
      rintro x y ⟨j, tup, a, b, hr, hidx, rfl, rfl⟩
      exact ⟨j, e.toEmbedding ∘ tup, a, b, e.map_rec j tup hr, hidx, rfl, rfl⟩
    have mapZero : ∀ x, S₁.RegZero r x → S₂.RegZero r (e x) := by
      rintro x ⟨j, tup, a, hr, hidx, rfl⟩
      exact ⟨j, e.toEmbedding ∘ tup, a, e.map_rec j tup hr, hidx, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · intro x y₁ y₂ h₁ h₂
      exact e.toEmbedding.injective ((h3 r).1 _ _ _ (mapSucc _ _ h₁) (mapSucc _ _ h₂))
    · intro x₁ x₂ y h₁ h₂
      exact e.toEmbedding.injective ((h3 r).2.1 _ _ _ (mapSucc _ _ h₁) (mapSucc _ _ h₂))
    · intro x y hz hs
      exact (h3 r).2.2 _ _ (mapZero _ hz) (mapSucc _ _ hs)

/-! ### Helper: Iterating Partial Functions -/

/-- `n`-fold iteration of a partial function `f : A → Option A`. -/
private def iterOpt {A : Type*} (f : A → Option A) : ℕ → A → Option A
  | 0, x => some x
  | n + 1, x => (iterOpt f n x).bind f

@[simp]
private lemma iterOpt_zero {A : Type*} (f : A → Option A) (x : A) :
    iterOpt f 0 x = some x := rfl

@[simp]
private lemma iterOpt_succ {A : Type*} (f : A → Option A) (n : ℕ) (x : A) :
    iterOpt f (n + 1) x = (iterOpt f n x).bind f := rfl

private lemma iterOpt_one {A : Type*} (f : A → Option A) (x : A) :
    iterOpt f 1 x = f x := rfl

private lemma iterOpt_add {A : Type*} (f : A → Option A) (m n : ℕ) (x : A) :
    iterOpt f (m + n) x = (iterOpt f m x).bind (iterOpt f n) := by
  induction n with
  | zero =>
    cases iterOpt f m x <;> rfl
  | succ n ih =>
    change (iterOpt f (m + n) x).bind f = _
    rw [ih, Option.bind_assoc]
    rfl

private lemma iterOpt_mod {A : Type*} {f : A → Option A} {x₀ : A} {L : ℕ}
    (hcyc : iterOpt f L x₀ = some x₀) (m : ℕ) :
    iterOpt f m x₀ = iterOpt f (m % L) x₀ := by
  have hmul : ∀ q : ℕ, iterOpt f (L * q) x₀ = some x₀ := by
    intro q
    induction q with
    | zero => rfl
    | succ q ih => rw [Nat.mul_succ, iterOpt_add, ih, Option.bind_some, hcyc]
  have hdiv : L * (m / L) + m % L = m := Nat.div_add_mod m L
  conv_lhs => rw [← hdiv, iterOpt_add, hmul (m / L), Option.bind_some]

/-! ### Section 4.2: Register Component Embedding into `RegVal` -/

section PartialInjToRegVal

/-- A countable domain equipped with a loopless partial injection `succRel` and a zero predicate
`isZero` having no predecessors embeds into `RegVal`, sending `succRel` to `RegVal.succ` and
`isZero` to ray origins (`pred = none`). -/
private theorem embed_partialInj_regVal
    {A : Type*} [Countable A]
    (succRel : A → A → Prop)
    (isZero : A → Prop)
    (hloopless : ∀ x, ¬ succRel x x)
    (hfunc : ∀ x y₁ y₂, succRel x y₁ → succRel x y₂ → y₁ = y₂)
    (hinj : ∀ x₁ x₂ y, succRel x₁ y → succRel x₂ y → x₁ = x₂)
    (hzero : ∀ x y, isZero y → ¬ succRel x y) :
    ∃ φ : A ↪ RegVal,
      (∀ x y, succRel x y → (φ x).succ = φ y) ∧
      (∀ x, isZero x → (φ x).pred = none) := by
  classical
  let f : A → Option A := fun x =>
    if h : ∃ y, succRel x y then some (Classical.choose h) else none
  let p : A → Option A := fun y =>
    if h : ∃ x, succRel x y then some (Classical.choose h) else none
  have hf_iff : ∀ x y, f x = some y ↔ succRel x y := by
    intro x y
    dsimp only [f]
    split_ifs with h
    · constructor
      · intro heq; cases heq; exact Classical.choose_spec h
      · intro hxy; congr 1; exact hfunc x _ y (Classical.choose_spec h) hxy
    · constructor
      · intro heq; cases heq
      · intro hxy; exact absurd ⟨y, hxy⟩ h
  have hp_iff : ∀ x y, p y = some x ↔ succRel x y := by
    intro x y
    dsimp only [p]
    split_ifs with h
    · constructor
      · intro heq; cases heq; exact Classical.choose_spec h
      · intro hxy; congr 1; exact hinj _ x y (Classical.choose_spec h) hxy
    · constructor
      · intro heq; cases heq
      · intro hxy; exact absurd ⟨x, hxy⟩ h
  have iterF_iff_iterP : ∀ n x y, iterOpt f n x = some y ↔ iterOpt p n y = some x := by
    intro n
    induction n with
    | zero =>
      intro x y
      simp [eq_comm]
    | succ n ih =>
      intro x y
      have h1 : iterOpt f (n + 1) x = some y ↔ ∃ z, iterOpt f n x = some z ∧ f z = some y := by
        simp [Option.bind_eq_some_iff]
      have h2 : iterOpt p (n + 1) y = some x ↔ ∃ z, p y = some z ∧ iterOpt p n z = some x := by
        have hadd : n + 1 = 1 + n := Nat.add_comm n 1
        rw [hadd, iterOpt_add p 1 n y]
        simp [Option.bind_eq_some_iff]
      rw [h1, h2]
      constructor
      · rintro ⟨z, hxz, hzy⟩
        exact ⟨z, (hp_iff z y).mpr ((hf_iff z y).mp hzy), (ih x z).mp hxz⟩
      · rintro ⟨z, hyz, hzx⟩
        exact ⟨z, (ih x z).mpr hzx, (hf_iff z y).mpr ((hp_iff z y).mp hyz)⟩
  have iterF_inj : ∀ n x₁ x₂ y, iterOpt f n x₁ = some y → iterOpt f n x₂ = some y → x₁ = x₂ := by
    intro n x₁ x₂ y h₁ h₂
    rw [iterF_iff_iterP] at h₁ h₂
    exact Option.some.inj (h₁.symm.trans h₂)
  have iterP_inj : ∀ n x₁ x₂ y, iterOpt p n x₁ = some y → iterOpt p n x₂ = some y → x₁ = x₂ := by
    intro n x₁ x₂ y h₁ h₂
    rw [← iterF_iff_iterP] at h₁ h₂
    exact Option.some.inj (h₁.symm.trans h₂)
  -- Equivalence relation for weak connected components
  let Reach (x y : A) : Prop := (∃ n, iterOpt f n x = some y) ∨ (∃ n, iterOpt p n x = some y)
  have reach_refl : ∀ x, Reach x x := fun x => Or.inl ⟨0, rfl⟩
  have reach_symm : ∀ {x y}, Reach x y → Reach y x := by
    intro x y h
    rcases h with ⟨n, hn⟩ | ⟨n, hn⟩
    · exact Or.inr ⟨n, (iterF_iff_iterP n x y).mp hn⟩
    · exact Or.inl ⟨n, (iterF_iff_iterP n y x).mpr hn⟩
  have reach_trans : ∀ {x y z}, Reach x y → Reach y z → Reach x z := by
    intro x y z hxy hyz
    rcases hxy with ⟨m, hm⟩ | ⟨m, hm⟩ <;> rcases hyz with ⟨n, hn⟩ | ⟨n, hn⟩
    · left; refine ⟨m + n, ?_⟩; rw [iterOpt_add, hm]; exact hn
    · by_cases hle : n ≤ m
      · left; refine ⟨m - n, ?_⟩
        have hsum : m - n + n = m := Nat.sub_add_cancel hle
        rw [← hsum, iterOpt_add] at hm
        rw [Option.bind_eq_some_iff] at hm
        rcases hm with ⟨w, hxw, hwy⟩
        have hzy : iterOpt f n z = some y := (iterF_iff_iterP n z y).mpr hn
        have hwz : w = z := iterF_inj n w z y hwy hzy
        rwa [← hwz]
      · right; refine ⟨n - m, ?_⟩
        have hle' : m ≤ n := by omega
        have hsum : m + (n - m) = n := Nat.add_sub_cancel' hle'
        rw [← hsum, iterOpt_add] at hn
        rw [Option.bind_eq_some_iff] at hn
        rcases hn with ⟨w, hyw, hwz⟩
        have hyx : iterOpt p m y = some x := (iterF_iff_iterP m x y).mp hm
        have hwx : w = x := Option.some.inj (hyw.symm.trans hyx)
        rwa [← hwx]
    · by_cases hle : m ≤ n
      · left; refine ⟨n - m, ?_⟩
        have hsum : m + (n - m) = n := Nat.add_sub_cancel' hle
        rw [← hsum, iterOpt_add] at hn
        rw [Option.bind_eq_some_iff] at hn
        rcases hn with ⟨w, hyw, hwz⟩
        have hyx : iterOpt f m y = some x := (iterF_iff_iterP m y x).mpr hm
        have hwx : w = x := Option.some.inj (hyw.symm.trans hyx)
        rwa [← hwx]
      · right; refine ⟨m - n, ?_⟩
        have hle' : n ≤ m := by omega
        have hsum : m - n + n = m := Nat.sub_add_cancel hle'
        rw [← hsum, iterOpt_add] at hm
        rw [Option.bind_eq_some_iff] at hm
        rcases hm with ⟨w, hxw, hwy⟩
        have hzy : iterOpt p n z = some y := (iterF_iff_iterP n y z).mp hn
        have hwz : w = z := iterP_inj n w z y hwy hzy
        rwa [← hwz]
    · right; refine ⟨m + n, ?_⟩; rw [iterOpt_add, hm]; exact hn
  let S_setoid : Setoid A :=
    ⟨Reach, ⟨reach_refl, fun h => reach_symm h, fun h1 h2 => reach_trans h1 h2⟩⟩
  let Q := Quotient S_setoid
  have : Countable Q := Quotient.countable
  obtain ⟨copyOf, hcopyInj⟩ := Countable.exists_injective_nat Q
  have iterP_of_cyc : ∀ {x₀ : A} {L : ℕ}, 0 < L → iterOpt f L x₀ = some x₀ →
      ∀ m : ℕ, iterOpt p m x₀ = iterOpt f ((L - m % L) % L) x₀ := by
    intro x₀ L hL hcyc m
    have hmod_lt : m % L < L := Nat.mod_lt m hL
    have h0 : ((L - m % L) % L + m) % L = 0 := by
      by_cases hz : m % L = 0
      · rw [Nat.add_mod, hz, Nat.sub_zero, Nat.mod_self, Nat.zero_mod, Nat.zero_add, Nat.zero_mod]
      · have hlt : L - m % L < L := by omega
        rw [Nat.mod_eq_of_lt hlt, Nat.add_mod, Nat.mod_eq_of_lt hlt,
          Nat.sub_add_cancel (le_of_lt hmod_lt), Nat.mod_self]
    have htot : iterOpt f (((L - m % L) % L) + m) x₀ = some x₀ := by
      rw [iterOpt_mod hcyc, h0]; rfl
    rw [iterOpt_add] at htot
    rw [Option.bind_eq_some_iff] at htot
    rcases htot with ⟨y, hy1, hy2⟩
    rw [hy1]
    exact (iterF_iff_iterP m y x₀).mp hy2
  let hasCycle (q : Q) : Prop :=
    ∃ x : A, Quotient.mk S_setoid x = q ∧ ∃ k : ℕ, 0 < k ∧ iterOpt f k x = some x
  let hasStart (q : Q) : Prop :=
    ∃ x : A, Quotient.mk S_setoid x = q ∧ p x = none
  have hexCyc : ∀ {q : Q} (hc : hasCycle q) {x : A} (_ : Quotient.mk S_setoid x = q),
      ∃ i : ℕ, i < Nat.find (Classical.choose_spec hc).2 ∧
        iterOpt f i (Classical.choose hc) = some x := by
    intro q hc x hx
    have hx₀ := Classical.choose_spec hc
    have hLspec := Nat.find_spec hx₀.2
    have hreach : Reach (Classical.choose hc) x := Quotient.exact (hx₀.1.trans hx.symm)
    rcases hreach with ⟨m, hm⟩ | ⟨m, hm⟩
    · refine ⟨m % Nat.find hx₀.2, Nat.mod_lt m hLspec.1, ?_⟩
      rw [← iterOpt_mod hLspec.2 m]; exact hm
    · refine ⟨(Nat.find hx₀.2 - m % Nat.find hx₀.2) % Nat.find hx₀.2,
        Nat.mod_lt _ hLspec.1, ?_⟩
      rw [← iterP_of_cyc hLspec.1 hLspec.2 m]; exact hm
  have hexRay : ∀ {q : Q} (hs : hasStart q) {x : A} (_ : Quotient.mk S_setoid x = q),
      ∃ n : ℕ, iterOpt f n (Classical.choose hs) = some x := by
    intro q hs x hx
    have hx₀ := Classical.choose_spec hs
    have hreach : Reach (Classical.choose hs) x := Quotient.exact (hx₀.1.trans hx.symm)
    rcases hreach with ⟨n, hn⟩ | ⟨n, hn⟩
    · exact ⟨n, hn⟩
    · cases n with
      | zero => exact ⟨0, by simpa using hn⟩
      | succ n =>
        have hadd : n + 1 = 1 + n := Nat.add_comm n 1
        rw [hadd, iterOpt_add p 1 n (Classical.choose hs)] at hn
        simp [hx₀.2] at hn
  have hexLineB : ∀ {q : Q} {x : A} (_ : Quotient.mk S_setoid x = q),
      (¬ ∃ n : ℕ, iterOpt f n (Quotient.out q) = some x) →
      ∃ n : ℕ, iterOpt p n (Quotient.out q) = some x := by
    intro q x hx hnf
    exact (Quotient.exact ((Quotient.out_eq q).trans hx.symm)).resolve_left hnf
  let mapComp (q : Q) : { x : A // Quotient.mk S_setoid x = q } → RegVal := fun ⟨x, hx⟩ =>
    if hc : hasCycle q then
      let x₀ := Classical.choose hc
      have hx₀ : Quotient.mk S_setoid x₀ = q ∧ ∃ k, 0 < k ∧ iterOpt f k x₀ = some x₀ :=
        Classical.choose_spec hc
      let L := Nat.find hx₀.2
      have hLspec : 0 < L ∧ iterOpt f L x₀ = some x₀ := Nat.find_spec hx₀.2
      have hLge2 : 2 ≤ L := by
        by_contra hlt
        have hL1 : L = 1 := by omega
        have hself : iterOpt f 1 x₀ = some x₀ := hL1 ▸ hLspec.2
        exact hloopless x₀ ((hf_iff x₀ x₀).mp hself)
      have hi := Classical.choose_spec (hexCyc hc hx)
      RegVal.cycle (copyOf q) (L - 2) ⟨Classical.choose (hexCyc hc hx), by omega⟩
    else if hs : hasStart q then
      RegVal.ray (copyOf q) (Classical.choose (hexRay hs hx))
    else
      if hf : ∃ n : ℕ, iterOpt f n (Quotient.out q) = some x then
        RegVal.line (copyOf q) ((Classical.choose hf : ℕ) : ℤ)
      else
        RegVal.line (copyOf q) (-((Classical.choose (hexLineB hx hf) : ℕ) : ℤ))
  let regCopy : RegVal → ℕ
    | .ray c _ => c
    | .line c _ => c
    | .cycle c _ _ => c
  have regCopy_mapComp : ∀ q x, regCopy (mapComp q x) = copyOf q := by
    intro q ⟨x, hx⟩
    dsimp only [mapComp]
    split_ifs <;> rfl
  have mapComp_inj : ∀ q, Function.Injective (mapComp q) := by
    intro q ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ heq
    apply Subtype.ext
    dsimp only [mapComp] at heq
    split_ifs at heq with hc hs hf1 hf2 hf2
    · have hinjC := RegVal.cycle.inj heq
      have hival : Classical.choose (hexCyc hc hx₁) = Classical.choose (hexCyc hc hx₂) :=
        congrArg Fin.val (eq_of_heq hinjC.2.2)
      have h1 := (Classical.choose_spec (hexCyc hc hx₁)).2
      have h2 := (Classical.choose_spec (hexCyc hc hx₂)).2
      rw [hival] at h1
      exact Option.some.inj (h1.symm.trans h2)
    · have h1 := Classical.choose_spec (hexRay hs hx₁)
      have h2 := Classical.choose_spec (hexRay hs hx₂)
      have hn : Classical.choose (hexRay hs hx₁) = Classical.choose (hexRay hs hx₂) :=
        (RegVal.ray.inj heq).2
      rw [hn] at h1
      exact Option.some.inj (h1.symm.trans h2)
    · have hn : ((Classical.choose hf1 : ℕ) : ℤ) = ((Classical.choose hf2 : ℕ) : ℤ) :=
        (RegVal.line.inj heq).2
      have hn' : Classical.choose hf1 = Classical.choose hf2 := Int.ofNat.inj hn
      have h1 := Classical.choose_spec hf1
      have h2 := Classical.choose_spec hf2
      rw [hn'] at h1
      exact Option.some.inj (h1.symm.trans h2)
    · have hz : ((Classical.choose hf1 : ℕ) : ℤ) =
          -((Classical.choose (hexLineB hx₂ hf2) : ℕ) : ℤ) :=
        (RegVal.line.inj heq).2
      have h0a : Classical.choose hf1 = 0 := by omega
      have h0b : Classical.choose (hexLineB hx₂ hf2) = 0 := by omega
      have h1 := Classical.choose_spec hf1
      have h2 := Classical.choose_spec (hexLineB hx₂ hf2)
      rw [h0a] at h1; rw [h0b] at h2
      simp only [iterOpt_zero, Option.some.injEq] at h1 h2
      exact h1.symm.trans h2
    · have hz : -((Classical.choose (hexLineB hx₁ hf1) : ℕ) : ℤ) =
          ((Classical.choose hf2 : ℕ) : ℤ) := (RegVal.line.inj heq).2
      have h0a : Classical.choose (hexLineB hx₁ hf1) = 0 := by omega
      have h0b : Classical.choose hf2 = 0 := by omega
      have h1 := Classical.choose_spec (hexLineB hx₁ hf1)
      have h2 := Classical.choose_spec hf2
      rw [h0a] at h1; rw [h0b] at h2
      simp only [iterOpt_zero, Option.some.injEq] at h1 h2
      exact h1.symm.trans h2
    · have hz : -((Classical.choose (hexLineB hx₁ hf1) : ℕ) : ℤ) =
          -((Classical.choose (hexLineB hx₂ hf2) : ℕ) : ℤ) :=
        (RegVal.line.inj heq).2
      have hn : Classical.choose (hexLineB hx₁ hf1) =
          Classical.choose (hexLineB hx₂ hf2) := by omega
      have h1 := Classical.choose_spec (hexLineB hx₁ hf1)
      have h2 := Classical.choose_spec (hexLineB hx₂ hf2)
      rw [hn] at h1
      exact Option.some.inj (h1.symm.trans h2)
  let φfun : A → RegVal := fun x => mapComp (Quotient.mk S_setoid x) ⟨x, rfl⟩
  have mapComp_eq_of_q : ∀ {q₁ q₂ : Q} (hq : q₁ = q₂) (x : A) (h1 : Quotient.mk S_setoid x = q₁),
      mapComp q₁ ⟨x, h1⟩ = mapComp q₂ ⟨x, h1.trans hq⟩ := by
    rintro _ _ rfl _ _; rfl
  have hφ_inj : Function.Injective φfun := by
    intro x₁ x₂ heq
    have hq : Quotient.mk S_setoid x₁ = Quotient.mk S_setoid x₂ := by
      have hcopy : regCopy (mapComp (Quotient.mk S_setoid x₁) ⟨x₁, rfl⟩) =
          regCopy (mapComp (Quotient.mk S_setoid x₂) ⟨x₂, rfl⟩) := congrArg regCopy heq
      rw [regCopy_mapComp (Quotient.mk S_setoid x₁) ⟨x₁, rfl⟩,
          regCopy_mapComp (Quotient.mk S_setoid x₂) ⟨x₂, rfl⟩] at hcopy
      exact hcopyInj hcopy
    have hsub : mapComp (Quotient.mk S_setoid x₁) ⟨x₁, rfl⟩ =
        mapComp (Quotient.mk S_setoid x₁) ⟨x₂, hq.symm⟩ :=
      heq.trans (mapComp_eq_of_q hq.symm x₂ rfl)
    have hpair : (⟨x₁, rfl⟩ : { x // Quotient.mk S_setoid x = Quotient.mk S_setoid x₁ }) =
        ⟨x₂, hq.symm⟩ :=
      mapComp_inj (Quotient.mk S_setoid x₁) hsub
    exact congrArg Subtype.val hpair
  have no_cyc_iterF_unique : ∀ {q : Q}, ¬ hasCycle q → ∀ {x₀ : A},
      Quotient.mk S_setoid x₀ = q → ∀ {m n : ℕ} {y : A},
      iterOpt f m x₀ = some y → iterOpt f n x₀ = some y → m = n := by
    intro q hnc x₀ hx₀ m n y hm hn
    by_contra hne
    wlog hlt : m < n generalizing m n
    · exact this hn hm (Ne.symm hne) (by omega)
    have hsum : m + (n - m) = n := Nat.add_sub_cancel' (by omega)
    rw [← hsum, iterOpt_add, hm] at hn
    exact hnc ⟨y, (Quotient.sound (Or.inr ⟨m, (iterF_iff_iterP m x₀ y).mp hm⟩)).trans hx₀,
      n - m, by omega, hn⟩
  have no_cyc_iterP_unique : ∀ {q : Q}, ¬ hasCycle q → ∀ {x₀ : A},
      Quotient.mk S_setoid x₀ = q → ∀ {m n : ℕ} {y : A},
      iterOpt p m x₀ = some y → iterOpt p n x₀ = some y → m = n := by
    intro q hnc x₀ hx₀ m n y hm hn
    by_contra hne
    wlog hlt : m < n generalizing m n
    · exact this hn hm (Ne.symm hne) (by omega)
    have hsum : m + (n - m) = n := Nat.add_sub_cancel' (by omega)
    rw [← hsum, iterOpt_add, hm] at hn
    exact hnc ⟨y, (Quotient.sound (Or.inl ⟨m, (iterF_iff_iterP m y x₀).mpr hm⟩)).trans hx₀,
      n - m, by omega, (iterF_iff_iterP (n - m) y y).mpr hn⟩
  have no_cyc_FP_zero : ∀ {q : Q}, ¬ hasCycle q → ∀ {x₀ : A},
      Quotient.mk S_setoid x₀ = q → ∀ {m n : ℕ} {y : A},
      iterOpt f m x₀ = some y → iterOpt p n x₀ = some y → m = 0 ∧ n = 0 := by
    intro q hnc x₀ hx₀ m n y hm hn
    by_contra hne
    have hpos : 0 < m + n := by omega
    have hyn : iterOpt f n y = some x₀ := (iterF_iff_iterP n y x₀).mpr hn
    have hcyc : iterOpt f (m + n) x₀ = some x₀ := by
      rw [iterOpt_add, hm]; exact hyn
    exact hnc ⟨x₀, hx₀, m + n, hpos, hcyc⟩
  have hφ_succ : ∀ x y, succRel x y → (φfun x).succ = φfun y := by
    intro x y hxy
    have hfx : f x = some y := (hf_iff x y).mpr hxy
    have hq : Quotient.mk S_setoid x = Quotient.mk S_setoid y :=
      Quotient.sound (Or.inl ⟨1, hfx⟩)
    set q := Quotient.mk S_setoid x
    change (mapComp q ⟨x, rfl⟩).succ = mapComp (Quotient.mk S_setoid y) ⟨y, rfl⟩
    rw [mapComp_eq_of_q hq.symm y rfl]
    dsimp only [mapComp]
    split_ifs with hc hs hfx_ex hfy_ex hfy_ex
    · set x₀ := Classical.choose hc
      have hx₀ := Classical.choose_spec hc
      set L := Nat.find hx₀.2
      have hLspec := Nat.find_spec hx₀.2
      have hLge2 : 2 ≤ L := by
        by_contra hlt
        have hL1 : L = 1 := by omega
        have hself : iterOpt f 1 x₀ = some x₀ := hL1 ▸ hLspec.2
        exact hloopless x₀ ((hf_iff x₀ x₀).mp hself)
      have hi1 := Classical.choose_spec (hexCyc hc rfl)
      have hi2 := Classical.choose_spec (hexCyc hc hq.symm)
      set i₁ := Classical.choose (hexCyc hc rfl)
      set i₂ := Classical.choose (hexCyc hc hq.symm)
      have hstep : iterOpt f ((i₁ + 1) % L) x₀ = some y := by
        rw [← iterOpt_mod hLspec.2 (i₁ + 1)]
        simp [hi1.2, hfx]
      have hmod_eq : (i₁ + 1) % L = i₂ := by
        by_contra hne
        have hlt1 : (i₁ + 1) % L < L := Nat.mod_lt _ hLspec.1
        have hlt2 : i₂ < L := hi2.1
        have hmin : ∀ k, 0 < k → iterOpt f k x₀ = some x₀ → L ≤ k :=
          fun k hk hck => Nat.find_min' hx₀.2 ⟨hk, hck⟩
        by_cases hcmp : (i₁ + 1) % L < i₂
        · have hsub : (i₁ + 1) % L + (i₂ - (i₁ + 1) % L) = i₂ := Nat.add_sub_cancel' (by omega)
          have hcyc' : iterOpt f (i₂ - (i₁ + 1) % L) x₀ = some x₀ := by
            have h2'' : iterOpt f ((i₁ + 1) % L + (i₂ - (i₁ + 1) % L)) x₀ = some y := by
              rw [hsub]; exact hi2.2
            rw [Nat.add_comm, iterOpt_add] at h2''
            rw [Option.bind_eq_some_iff] at h2''
            rcases h2'' with ⟨w, hw1, hw2⟩
            have hwx : w = x₀ := iterF_inj _ w x₀ y hw2 hstep
            rw [hwx] at hw1
            exact hw1
          have := hmin (i₂ - (i₁ + 1) % L) (by omega) hcyc'
          omega
        · have hsub : i₂ + ((i₁ + 1) % L - i₂) = (i₁ + 1) % L := Nat.add_sub_cancel' (by omega)
          have hcyc' : iterOpt f ((i₁ + 1) % L - i₂) x₀ = some x₀ := by
            have h1'' : iterOpt f (i₂ + ((i₁ + 1) % L - i₂)) x₀ = some y := by
              rw [hsub]; exact hstep
            rw [Nat.add_comm, iterOpt_add] at h1''
            rw [Option.bind_eq_some_iff] at h1''
            rcases h1'' with ⟨w, hw1, hw2⟩
            have hwx : w = x₀ := iterF_inj _ w x₀ y hw2 hi2.2
            rw [hwx] at hw1
            exact hw1
          have := hmin ((i₁ + 1) % L - i₂) (by omega) hcyc'
          omega
      simp only [RegVal.succ]
      congr 1
      apply Fin.ext
      dsimp only
      have hL2 : L - 2 + 2 = L := by omega
      rw [hL2, hmod_eq]
    · have hx₀ := Classical.choose_spec hs
      have hn1 := Classical.choose_spec (hexRay hs rfl)
      have hn2 := Classical.choose_spec (hexRay hs hq.symm)
      have hstep : iterOpt f (Classical.choose (hexRay hs rfl) + 1) (Classical.choose hs) =
          some y := by
        simp [hn1, hfx]
      have heq := no_cyc_iterF_unique hc hx₀.1 hstep hn2
      simp [RegVal.succ, heq]
    · set x₀ := Quotient.out q
      have hn1 := Classical.choose_spec hfx_ex
      have hn2 := Classical.choose_spec hfy_ex
      have hstep : iterOpt f (Classical.choose hfx_ex + 1) x₀ = some y := by
        simp [hn1, hfx]
      have heq := no_cyc_iterF_unique hc (Quotient.out_eq q) hstep hn2
      simp [RegVal.succ, ← heq]
    · set x₀ := Quotient.out q
      have hn1 := Classical.choose_spec hfx_ex
      exact absurd ⟨Classical.choose hfx_ex + 1, by simp [hn1, hfx]⟩ hfy_ex
    · set x₀ := Quotient.out q
      have hx_b := Classical.choose_spec (hexLineB rfl hfx_ex)
      have hy_f := Classical.choose_spec hfy_ex
      cases hm : Classical.choose (hexLineB rfl hfx_ex) with
      | zero =>
        rw [hm] at hx_b
        simp only [iterOpt_zero, Option.some.injEq] at hx_b
        have hstep : iterOpt f 1 x₀ = some y := by
          rw [iterOpt_one]; change f (Quotient.out (Quotient.mk S_setoid x)) = some y; rw [hx_b, hfx]
        have hn1 := no_cyc_iterF_unique hc (Quotient.out_eq q) hstep hy_f
        simp [RegVal.succ, ← hn1]
      | succ m' =>
        rw [hm] at hx_b
        have hm' : iterOpt p m' x₀ = some y := by
          simp only [iterOpt_succ, Option.bind_eq_some_iff] at hx_b
          rcases hx_b with ⟨w, hw1, hw2⟩
          have hwy : w = y := by
            have := (hf_iff x w).mpr ((hp_iff x w).mp hw2)
            exact Option.some.inj (this.symm.trans hfx)
          rwa [← hwy]
        have h0 := no_cyc_FP_zero hc (Quotient.out_eq q) hy_f hm'
        simp [RegVal.succ, h0.1, h0.2]
    · set x₀ := Quotient.out q
      have hx_b := Classical.choose_spec (hexLineB rfl hfx_ex)
      have hy_b := Classical.choose_spec (hexLineB hq.symm hfy_ex)
      cases hm : Classical.choose (hexLineB rfl hfx_ex) with
      | zero =>
        rw [hm] at hx_b
        simp only [iterOpt_zero, Option.some.injEq] at hx_b
        exact absurd ⟨1, by
          rw [iterOpt_one]; change f (Quotient.out (Quotient.mk S_setoid x)) = some y; rw [hx_b, hfx]⟩ hfy_ex
      | succ m' =>
        rw [hm] at hx_b
        have hm' : iterOpt p m' x₀ = some y := by
          simp only [iterOpt_succ, Option.bind_eq_some_iff] at hx_b
          rcases hx_b with ⟨w, hw1, hw2⟩
          have hwy : w = y := by
            have := (hf_iff x w).mpr ((hp_iff x w).mp hw2)
            exact Option.some.inj (this.symm.trans hfx)
          rwa [← hwy]
        have heq := no_cyc_iterP_unique hc (Quotient.out_eq q) hm' hy_b
        simp only [RegVal.succ, RegVal.line.injEq, true_and]
        omega
  have hφ_zero : ∀ x, isZero x → (φfun x).pred = none := by
    intro x hzx
    have hpx : p x = none := by
      dsimp only [p]
      split_ifs with h
      · rcases h with ⟨w, hwx⟩
        exact absurd hwx (hzero w x hzx)
      · rfl
    set q := Quotient.mk S_setoid x
    change (mapComp q ⟨x, rfl⟩).pred = none
    dsimp only [mapComp]
    have hnc : ¬ hasCycle q := by
      rintro ⟨x₀, hx₀, k, hk, hcyc⟩
      have hreach : Reach x₀ x := Quotient.exact hx₀
      have hex : ∃ i, iterOpt f i x₀ = some x := by
        rcases hreach with ⟨m, hm⟩ | ⟨m, hm⟩
        · exact ⟨m, hm⟩
        · exact ⟨(k - m % k) % k, by rw [← iterP_of_cyc hk hcyc m]; exact hm⟩
      rcases hex with ⟨i, hi⟩
      have hprev : ∃ w, f w = some x := by
        have hstep : iterOpt f (i + k) x₀ = some x := by
          rw [Nat.add_comm, iterOpt_add, hcyc]; exact hi
        obtain ⟨j, hj⟩ : ∃ j, i + k = j + 1 := ⟨i + k - 1, by omega⟩
        rw [hj] at hstep
        simp only [iterOpt_succ, Option.bind_eq_some_iff] at hstep
        rcases hstep with ⟨w, _, hwx⟩
        exact ⟨w, hwx⟩
      rcases hprev with ⟨w, hwx⟩
      exact hzero w x hzx ((hf_iff w x).mp hwx)
    have hs : hasStart q := ⟨x, rfl, hpx⟩
    simp only [hnc, hs, ↓reduceDIte]
    have hn := Classical.choose_spec (hexRay hs rfl)
    cases hnv : Classical.choose (hexRay hs rfl) with
    | zero => rfl
    | succ n' =>
      rw [hnv] at hn
      simp only [iterOpt_succ, Option.bind_eq_some_iff] at hn
      rcases hn with ⟨w, _, hwx⟩
      exact absurd ((hf_iff w x).mp hwx) (hzero w x hzx)
  exact ⟨⟨φfun, hφ_inj⟩, hφ_succ, hφ_zero⟩

end PartialInjToRegVal

/-! ### Section 4.2: Universal Record System Construction (Lemma 4.1) -/

section UniversalSystem

/-- Time nodes of the universal record system, indexed by their configuration `Config M`:
- `term`: terminal time points (no outgoing arrow), countably many copies per configuration.
- `cyc`: points on directed cycles (`CycleRun M`), countably many copies.
- `inf`: points on infinite forward runs (`InfRun M`), countably many copies.
- `pred`: predecessor trees built in countably many rounds, adding countably many predecessors for
  each valid incoming arrow and configuration. -/
inductive UTime (M : CounterMachine) : Config M → Type where
  | term (copy : ℕ) (c : Config M) : UTime M c
  | cyc (copy : ℕ) (r : CycleRun M) (i : Fin (r.len + 2)) : UTime M (r.cfg i)
  | inf (copy : ℕ) (r : InfRun M) (i : ℕ) : UTime M (r.cfg i)
  | pred {c' : Config M} (target : UTime M c') (j : Fin M.arrows.length)
      (c : Config M) (hvalid : (M.arrows[j.1]).ValidStep c c') (copy : ℕ) : UTime M c

/-- Sigma type of all universal time nodes together with their configurations. -/
abbrev UTimeNode (M : CounterMachine) : Type := Σ c : Config M, UTime M c

/-- Distance of a universal time node to the base layer (`term`/`cyc`/`inf`). -/
def UTime.depth {M : CounterMachine} : ∀ {c : Config M}, UTime M c → ℕ
  | _, .term _ _ => 0
  | _, .cyc _ _ _ => 0
  | _, .inf _ _ _ => 0
  | _, .pred target _ _ _ _ => target.depth + 1

private lemma countable_UTimeNode (M : CounterMachine) (hCnt : Countable (InfRun M)) :
    Countable (UTimeNode M) := by
  have hlayer : ∀ d : ℕ, Countable { x : UTimeNode M // x.2.depth = d } := by
    intro d
    induction d with
    | zero =>
      let φ : { x : UTimeNode M // x.2.depth = 0 } →
          (ℕ × Config M) ⊕ (ℕ × Σ r : CycleRun M, Fin (r.len + 2)) ⊕ (ℕ × InfRun M × ℕ) :=
        fun ⟨⟨c, t⟩, ht⟩ =>
          match t, ht with
          | .term copy c, _ => Sum.inl (copy, c)
          | .cyc copy r i, _ => Sum.inr (Sum.inl (copy, ⟨r, i⟩))
          | .inf copy r i, _ => Sum.inr (Sum.inr (copy, r, i))
          | .pred _ _ _ _ _, ht => absurd ht (by simp [UTime.depth])
      have hinj : Function.Injective φ := by
        rintro ⟨⟨c₁, t₁⟩, ht₁⟩ ⟨⟨c₂, t₂⟩, ht₂⟩ h
        cases t₁ <;> cases t₂ <;> simp [UTime.depth] at ht₁ ht₂
        · simp [φ] at h; rcases h with ⟨rfl, rfl⟩; rfl
        · simp [φ] at h
        · simp [φ] at h
        · simp [φ] at h
        · simp [φ] at h; rcases h with ⟨rfl, rfl, hi⟩; cases eq_of_heq hi; rfl
        · simp [φ] at h
        · simp [φ] at h
        · simp [φ] at h
        · simp [φ] at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl
      exact Function.Injective.countable hinj
    | succ d ih =>
      have : Countable { x : UTimeNode M // x.2.depth = d } := ih
      let φ : { x : UTimeNode M // x.2.depth = d + 1 } →
          { x : UTimeNode M // x.2.depth = d } × Fin M.arrows.length × Config M × ℕ :=
        fun ⟨⟨c, t⟩, ht⟩ =>
          match t, ht with
          | .term _ _, ht => absurd ht (by simp [UTime.depth])
          | .cyc _ _ _, ht => absurd ht (by simp [UTime.depth])
          | .inf _ _ _, ht => absurd ht (by simp [UTime.depth])
          | .pred (c' := c') target j c _ copy, ht =>
            (⟨⟨c', target⟩, by simpa [UTime.depth] using ht⟩, j, c, copy)
      have hinj : Function.Injective φ := by
        rintro ⟨⟨c₁, t₁⟩, ht₁⟩ ⟨⟨c₂, t₂⟩, ht₂⟩ h
        cases t₁ <;> cases t₂ <;> simp [UTime.depth] at ht₁ ht₂
        simp only [φ, Prod.mk.injEq, Subtype.mk.injEq, Sigma.mk.inj_iff] at h
        rcases h with ⟨⟨rfl, htarg⟩, rfl, rfl, rfl⟩
        cases eq_of_heq htarg
        rfl
      exact Function.Injective.countable hinj
  have : ∀ d : ℕ, Countable { x : UTimeNode M // x.2.depth = d } := hlayer
  let ψ : UTimeNode M → Σ d : ℕ, { x : UTimeNode M // x.2.depth = d } :=
    fun x => ⟨x.2.depth, ⟨x, rfl⟩⟩
  have hinj : Function.Injective ψ := by
    intro x y h
    let getNode : (Σ d : ℕ, { z : UTimeNode M // z.2.depth = d }) → UTimeNode M := fun p => p.2.1
    exact congrArg getNode h
  exact Function.Injective.countable hinj

/-- Unique outgoing labeled edge from a universal time node, if any. -/
def UTimeNode.outEdge {M : CounterMachine} :
    UTimeNode M → Option (Fin M.arrows.length × UTimeNode M)
  | ⟨_, .term _ _⟩ => none
  | ⟨_, .cyc copy r i⟩ =>
    some (r.arr i, ⟨r.cfg ⟨(i.1 + 1) % (r.len + 2), Nat.mod_lt _ (by omega)⟩,
      .cyc copy r ⟨(i.1 + 1) % (r.len + 2), Nat.mod_lt _ (by omega)⟩⟩)
  | ⟨_, .inf copy r i⟩ => some (r.arr i, ⟨r.cfg (i + 1), .inf copy r (i + 1)⟩)
  | ⟨_, .pred (c' := c') target j _ _ _⟩ => some (j, ⟨c', target⟩)

lemma UTimeNode.outEdge_valid {M : CounterMachine} {t u : UTimeNode M}
    {j : Fin M.arrows.length} (h : t.outEdge = some (j, u)) :
    (M.arrows[j.1]).ValidStep t.1 u.1 := by
  rcases t with ⟨c, t⟩
  cases t with
  | term _ _ => simp [outEdge] at h
  | cyc copy r i =>
    simp only [outEdge, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact r.valid i
  | inf copy r i =>
    simp only [outEdge, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact r.valid i
  | pred target j' c' hvalid copy =>
    simp only [outEdge, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact hvalid

lemma UTimeNode.outEdge_ne {M : CounterMachine} {t u : UTimeNode M}
    {j : Fin M.arrows.length} (h : t.outEdge = some (j, u)) : t ≠ u := by
  intro heq; subst heq
  rcases t with ⟨c, t⟩
  cases t with
  | term _ _ => simp [outEdge] at h
  | cyc copy r i =>
    simp only [outEdge, Option.some.injEq, Prod.mk.injEq] at h
    let proj : UTimeNode M → ℕ
      | ⟨_, .cyc _ _ k⟩ => k.1
      | _ => 0
    have hidx : (i.1 + 1) % (r.len + 2) = i.1 := congrArg proj h.2
    have hlt := i.2
    by_cases hlast : i.1 + 1 < r.len + 2
    · rw [Nat.mod_eq_of_lt hlast] at hidx; omega
    · have : i.1 + 1 = r.len + 2 := by omega
      rw [this, Nat.mod_self] at hidx; omega
  | inf copy r i =>
    simp only [outEdge, Option.some.injEq, Prod.mk.injEq] at h
    let proj : UTimeNode M → ℕ
      | ⟨_, .inf _ _ k⟩ => k
      | _ => 0
    have := congrArg proj h.2
    dsimp [proj] at this
    omega
  | pred target j' c' hvalid copy =>
    simp only [outEdge, Option.some.injEq, Prod.mk.injEq] at h
    have hd := congrArg (fun x : UTimeNode M => x.2.depth) h.2
    simp [UTime.depth] at hd

/-- Vertex type of the universal record system `U`: time nodes, register values, and spare points. -/
inductive UV (M : CounterMachine) where
  | time (t : UTimeNode M)
  | reg (r : Fin M.numRegs) (v : RegVal)
  | spare (n : ℕ)

private lemma countable_UV (M : CounterMachine) (hCnt : Countable (InfRun M)) :
    Countable (UV M) := by
  have : Countable (UTimeNode M) := countable_UTimeNode M hCnt
  let φ : UV M → UTimeNode M ⊕ (Fin M.numRegs × RegVal) ⊕ ℕ
    | .time t => Sum.inl t
    | .reg r v => Sum.inr (Sum.inl (r, v))
    | .spare n => Sum.inr (Sum.inr n)
  have hinj : Function.Injective φ := by
    intro x y h
    cases x <;> cases y <;> simp [φ] at h
    · rw [h]
    · rcases h with ⟨rfl, rfl⟩; rfl
    · rw [h]
  exact Function.Injective.countable hinj

/-- Standard record tuple in `UV M` generated by a transition `t → u` along arrow `j`. -/
def mkUTup (M : CounterMachine) (j : Fin M.arrows.length) (t u : UTimeNode M) :
    Fin (recArity M j) → UV M := fun k =>
  if h0 : k.1 = 0 then UV.time t
  else if h1 : k.1 = 1 then UV.time u
  else if hlt : k.1 < M.numRegs + 2 then
    UV.reg ⟨k.1 - 2, by omega⟩ (t.1.2 ⟨k.1 - 2, by omega⟩)
  else
    match (M.arrows[j.1]).op.modReg with
    | some r => UV.reg r (u.1.2 r)
    | none => UV.spare 0

lemma mkUTup_srcTime (M : CounterMachine) (j : Fin M.arrows.length) (t u : UTimeNode M) :
    mkUTup M j t u (srcTimeIdx M j) = UV.time t := by
  simp [mkUTup, srcTimeIdx]

lemma mkUTup_dstTime (M : CounterMachine) (j : Fin M.arrows.length) (t u : UTimeNode M) :
    mkUTup M j t u (dstTimeIdx M j) = UV.time u := by
  simp [mkUTup, dstTimeIdx]

lemma mkUTup_srcReg (M : CounterMachine) (j : Fin M.arrows.length) (t u : UTimeNode M)
    (r : Fin M.numRegs) :
    mkUTup M j t u (srcRegIdx M j r) = UV.reg r (t.1.2 r) := by
  unfold mkUTup srcRegIdx
  have h1 : 2 + r.1 ≠ 1 := by omega
  have h2 : 2 + r.1 < M.numRegs + 2 := by omega
  simp [h1, h2]

lemma mkUTup_dstReg (M : CounterMachine) (j : Fin M.arrows.length) (t u : UTimeNode M)
    (hvalid : (M.arrows[j.1]).ValidStep t.1 u.1) (r : Fin M.numRegs) :
    mkUTup M j t u (dstRegIdx M j r) = UV.reg r (u.1.2 r) := by
  unfold dstRegIdx
  split_ifs with hmod
  · unfold mkUTup
    have h1 : M.numRegs + 2 ≠ 1 := by omega
    simp [h1, hmod]
  · rw [mkUTup_srcReg]
    congr 1
    have hstep := hvalid.2.2
    cases hop : (M.arrows[j.1]).op with
    | inc r' =>
      simp [RegOp.modReg, hop] at hmod
      simp [RegOp.ValidStep, hop] at hstep
      rw [hstep, Function.update_of_ne (Ne.symm hmod)]
    | dec r' =>
      simp [RegOp.modReg, hop] at hmod
      simp [RegOp.ValidStep, hop] at hstep
      exact (hstep.2 r (Ne.symm hmod)).symm
    | isZero r' =>
      simp [RegOp.ValidStep, hop] at hstep
      rw [hstep.2]
    | noop =>
      simp [RegOp.ValidStep, hop] at hstep
      rw [hstep]

lemma mkUTup_injective {M : CounterMachine} {j : Fin M.arrows.length} {t u : UTimeNode M}
    (hne : t ≠ u) (hvalid : (M.arrows[j.1]).ValidStep t.1 u.1) :
    Function.Injective (mkUTup M j t u) := by
  intro k₁ k₂ heq
  apply Fin.ext
  unfold mkUTup at heq
  by_cases h10 : k₁.1 = 0 <;> by_cases h20 : k₂.1 = 0
  · omega
  · by_cases h21 : k₂.1 = 1
    · simp [h10, h21] at heq; exact absurd heq hne
    · by_cases h2lt : k₂.1 < M.numRegs + 2
      · simp [h10, h20, h21, h2lt] at heq
      · simp [h10, h20, h21, h2lt] at heq
        cases hmod : (M.arrows[j.1]).op.modReg <;> simp [hmod] at heq
  · by_cases h11 : k₁.1 = 1
    · simp [h11, h20] at heq; exact absurd heq.symm hne
    · by_cases h1lt : k₁.1 < M.numRegs + 2
      · simp [h10, h11, h1lt, h20] at heq
      · simp [h10, h11, h1lt, h20] at heq
        cases hmod : (M.arrows[j.1]).op.modReg <;> simp [hmod] at heq
  · by_cases h11 : k₁.1 = 1 <;> by_cases h21 : k₂.1 = 1
    · omega
    · by_cases h2lt : k₂.1 < M.numRegs + 2
      · simp [h11, h20, h21, h2lt] at heq
      · simp [h11, h20, h21, h2lt] at heq
        cases hmod : (M.arrows[j.1]).op.modReg <;> simp [hmod] at heq
    · by_cases h1lt : k₁.1 < M.numRegs + 2
      · simp [h10, h11, h1lt, h21] at heq
      · simp [h10, h11, h1lt, h21] at heq
        cases hmod : (M.arrows[j.1]).op.modReg <;> simp [hmod] at heq
    · by_cases h1lt : k₁.1 < M.numRegs + 2 <;> by_cases h2lt : k₂.1 < M.numRegs + 2
      · simp [h10, h11, h1lt, h20, h21, h2lt] at heq
        omega
      · simp [h10, h11, h1lt, h20, h21, h2lt] at heq
        have hdst : (M.arrows[j.1]).op.hasDstVal = true := hasDstVal_of_ge h2lt
        cases hop : (M.arrows[j.1]).op with
        | inc r =>
          simp [RegOp.modReg, hop] at heq
          rcases heq with ⟨hr, hval⟩
          have hstep := hvalid.2.2
          simp [RegOp.ValidStep, hop] at hstep
          rw [hr, hstep, Function.update_self] at hval
          exact absurd hval.symm (RegVal.succ_ne_self _)
        | dec r =>
          simp [RegOp.modReg, hop] at heq
          rcases heq with ⟨hr, hval⟩
          have hstep := hvalid.2.2
          simp [RegOp.ValidStep, hop] at hstep
          rw [hr] at hval
          exact absurd hval.symm (RegVal.pred_ne_self hstep.1)
        | isZero r => simp [RegOp.hasDstVal, hop] at hdst
        | noop => simp [RegOp.hasDstVal, hop] at hdst
      · simp [h10, h11, h1lt, h20, h21, h2lt] at heq
        have hdst : (M.arrows[j.1]).op.hasDstVal = true := hasDstVal_of_ge h1lt
        cases hop : (M.arrows[j.1]).op with
        | inc r =>
          simp [RegOp.modReg, hop] at heq
          rcases heq with ⟨hr, hval⟩
          have hstep := hvalid.2.2
          simp [RegOp.ValidStep, hop] at hstep
          rw [← hr, hstep, Function.update_self] at hval
          exact absurd hval (RegVal.succ_ne_self _)
        | dec r =>
          simp [RegOp.modReg, hop] at heq
          rcases heq with ⟨hr, hval⟩
          have hstep := hvalid.2.2
          simp [RegOp.ValidStep, hop] at hstep
          rw [← hr] at hval
          exact absurd hval (RegVal.pred_ne_self hstep.1)
        | isZero r => simp [RegOp.hasDstVal, hop] at hdst
        | noop => simp [RegOp.hasDstVal, hop] at hdst
      · have hk1 := k₁.2
        have hk2 := k₂.2
        have hle := recArity_le M j
        omega

/-- The universal record system on `UV M`. -/
def universalRecordSystem (M : CounterMachine) : RecordSystem M (UV M) where
  hasRec j tup :=
    ∃ t u : UTimeNode M, t.outEdge = some (j, u) ∧ tup = mkUTup M j t u
  inj := by
    rintro j tup ⟨t, u, hedge, rfl⟩
    exact mkUTup_injective (UTimeNode.outEdge_ne hedge) (UTimeNode.outEdge_valid hedge)

private lemma universalRecordSystem_compatible (M : CounterMachine) :
    Compatible M (universalRecordSystem M) := by
  have hkind : ∀ j t u k, t.outEdge = some (j, u) →
      match mkUTup M j t u k with
      | .time _ => fieldKind M j k = none
      | .reg r _ => fieldKind M j k = some r
      | .spare _ => False := by
    intro j t u k hedge
    unfold mkUTup fieldKind
    by_cases h0 : k.1 = 0
    · simp [h0]
    · by_cases h1 : k.1 = 1
      · simp [h1]
      · by_cases hlt : k.1 < M.numRegs + 2
        · have hge2 : ¬ (k.1 < 2) := by omega
          simp [h0, h1, hlt, hge2]
        · have hge2 : ¬ (k.1 < 2) := by omega
          have hdst : (M.arrows[j.1]).op.hasDstVal = true := hasDstVal_of_ge hlt
          cases hop : (M.arrows[j.1]).op <;> simp [RegOp.hasDstVal, RegOp.modReg, hop] at hdst ⊢
          · simp [h0, h1, hlt]; omega
          · simp [h0, h1, hlt]; omega
  have htimeVal : ∀ j t u (b : Bool), t.outEdge = some (j, u) →
      ∃ w : UTimeNode M,
        mkUTup M j t u (timeIdx M j b) = UV.time w ∧
        timeState M j b = w.1.1 ∧
        ∀ r : Fin M.numRegs, mkUTup M j t u (timeRegIdx M j b r) = UV.reg r (w.1.2 r) := by
    intro j t u b hedge
    have hvalid := UTimeNode.outEdge_valid hedge
    cases b with
    | false =>
      exact ⟨t, mkUTup_srcTime M j t u, hvalid.1.symm, fun r => mkUTup_srcReg M j t u r⟩
    | true =>
      exact ⟨u, mkUTup_dstTime M j t u, hvalid.2.1.symm,
        fun r => mkUTup_dstReg M j t u hvalid r⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Condition 1
    rintro j₁ j₂ tup₁ tup₂ k₁ k₂ ⟨t₁, u₁, he₁, rfl⟩ ⟨t₂, u₂, he₂, rfl⟩ heq
    have hk₁ := hkind j₁ t₁ u₁ k₁ he₁
    have hk₂ := hkind j₂ t₂ u₂ k₂ he₂
    rw [heq] at hk₁
    cases hval : mkUTup M j₂ t₂ u₂ k₂ <;> simp [hval] at hk₁ hk₂
    · exact hk₁.trans hk₂.symm
    · exact hk₁.trans hk₂.symm
  · -- Condition 2a
    rintro j₁ j₂ tup₁ tup₂ b₁ b₂ ⟨t₁, u₁, he₁, rfl⟩ ⟨t₂, u₂, he₂, rfl⟩ heq
    rcases htimeVal j₁ t₁ u₁ b₁ he₁ with ⟨w₁, hw₁, hs₁, hr₁⟩
    rcases htimeVal j₂ t₂ u₂ b₂ he₂ with ⟨w₂, hw₂, hs₂, hr₂⟩
    rw [hw₁, hw₂] at heq
    have hw : w₁ = w₂ := UV.time.inj heq
    subst hw
    exact ⟨hs₁.trans hs₂.symm, fun r => (hr₁ r).trans (hr₂ r).symm⟩
  · -- Condition 2b
    rintro j₁ j₂ tup₁ tup₂ ⟨t₁, u₁, he₁, rfl⟩ ⟨t₂, u₂, he₂, rfl⟩ heq
    rw [mkUTup_srcTime, mkUTup_srcTime] at heq
    have ht : t₁ = t₂ := UV.time.inj heq
    subst ht
    rw [he₁] at he₂
    simp only [Option.some.injEq, Prod.mk.injEq] at he₂
    rcases he₂ with ⟨rfl, rfl⟩
    exact ⟨rfl, fun _ => rfl⟩
  · -- Condition 3
    intro r
    have hsucc_form : ∀ x y, (universalRecordSystem M).RegSucc r x y →
        ∃ v : RegVal, x = UV.reg r v ∧ y = UV.reg r v.succ := by
      rintro x y ⟨j, tup, a, b, ⟨t, u, hedge, rfl⟩, hidx, rfl, rfl⟩
      have hvalid := UTimeNode.outEdge_valid hedge
      unfold succIndices at hidx
      cases hop : (M.arrows[j.1]).op <;> simp [hop] at hidx
      · rcases hidx with ⟨hrr, rfl, rfl⟩
        refine ⟨t.1.2 r, mkUTup_srcReg M j t u r, ?_⟩
        rw [mkUTup_dstReg M j t u hvalid r]
        have hstep := hvalid.2.2
        simp [RegOp.ValidStep, hop, hrr] at hstep
        rw [hstep, Function.update_self]
      · rcases hidx with ⟨hrr, rfl, rfl⟩
        refine ⟨u.1.2 r, mkUTup_dstReg M j t u hvalid r, ?_⟩
        rw [mkUTup_srcReg M j t u r]
        have hstep := hvalid.2.2
        simp [RegOp.ValidStep, hop, hrr] at hstep
        rw [RegVal.succ_of_pred hstep.1]
    have hzero_form : ∀ y, (universalRecordSystem M).RegZero r y →
        ∃ v : RegVal, y = UV.reg r v ∧ v.pred = none := by
      rintro y ⟨j, tup, a, ⟨t, u, hedge, rfl⟩, hidx, rfl⟩
      have hvalid := UTimeNode.outEdge_valid hedge
      unfold zeroIndex at hidx
      cases hop : (M.arrows[j.1]).op <;> simp [hop] at hidx
      rcases hidx with ⟨hrr, rfl⟩
      refine ⟨t.1.2 r, mkUTup_srcReg M j t u r, ?_⟩
      have hstep := hvalid.2.2
      simp [RegOp.ValidStep, hop, hrr] at hstep
      exact hstep.1
    refine ⟨?_, ?_, ?_⟩
    · intro x y₁ y₂ h₁ h₂
      rcases hsucc_form x y₁ h₁ with ⟨v₁, hx₁, rfl⟩
      rcases hsucc_form x y₂ h₂ with ⟨v₂, hx₂, rfl⟩
      have hv : v₁ = v₂ := (UV.reg.inj (hx₁.symm.trans hx₂)).2
      rw [hv]
    · intro x₁ x₂ y h₁ h₂
      rcases hsucc_form x₁ y h₁ with ⟨v₁, rfl, hy₁⟩
      rcases hsucc_form x₂ y h₂ with ⟨v₂, rfl, hy₂⟩
      have hv : v₁.succ = v₂.succ := (UV.reg.inj (hy₁.symm.trans hy₂)).2
      rw [RegVal.succ_injective hv]
    · intro x y hz hs
      rcases hzero_form y hz with ⟨v₁, hy₁, hpred⟩
      rcases hsucc_form x y hs with ⟨v₂, _, hy₂⟩
      have hv : v₁ = v₂.succ := (UV.reg.inj (hy₁.symm.trans hy₂)).2
      rw [hv, RegVal.pred_succ] at hpred
      cases hpred

/-- **Lemma 4.1**: If `InfRun M` is countable, there exists a countable compatible record system
into which every countable compatible record system embeds. -/
theorem exists_universal_recordSystem (M : CounterMachine)
    (hCnt : Countable (InfRun M)) :
    ∃ (U_V : Type) (_ : Countable U_V) (U : RecordSystem M U_V),
      Compatible M U ∧
      ∀ (V : Type) [Countable V] (S : RecordSystem M V),
        Compatible M S → Nonempty (RecordEmb M S U) := by
  classical
  refine ⟨UV M, countable_UV M hCnt, universalRecordSystem M,
    universalRecordSystem_compatible M, ?_⟩
  intro V _ S hcompat
  rcases hcompat with ⟨hkind, htime2a, htime2b, hreg3⟩
  -- Step 1: Embed each register's active domain into `RegVal`.
  let isReg (r : Fin M.numRegs) (v : V) : Prop :=
    ∃ j tup k, S.hasRec j tup ∧ fieldKind M j k = some r ∧ tup k = v
  let RegDom (r : Fin M.numRegs) := { v : V // isReg r v }
  have hRegEmb : ∀ r : Fin M.numRegs,
      ∃ φ : RegDom r ↪ RegVal,
        (∀ x y : RegDom r, S.RegSucc r x.1 y.1 → (φ x).succ = φ y) ∧
        (∀ x : RegDom r, S.RegZero r x.1 → (φ x).pred = none) := by
    intro r
    exact embed_partialInj_regVal
      (fun x y : RegDom r => S.RegSucc r x.1 y.1)
      (fun x : RegDom r => S.RegZero r x.1)
      (fun x h => S.regSucc_ne h rfl)
      (fun x y₁ y₂ h₁ h₂ => Subtype.ext ((hreg3 r).1 x.1 y₁.1 y₂.1 h₁ h₂))
      (fun x₁ x₂ y h₁ h₂ => Subtype.ext ((hreg3 r).2.1 x₁.1 x₂.1 y.1 h₁ h₂))
      (fun x y hz hs => (hreg3 r).2.2 x.1 y.1 hz hs)
  choose embReg hembReg_succ hembReg_zero using hRegEmb
  -- Step 2: Time domain, configurations, and partial next-step function.
  let isTime (v : V) : Prop :=
    ∃ j tup b, S.hasRec j tup ∧ tup (timeIdx M j b) = v
  let TimeDom := { v : V // isTime v }
  have hTimeDisjReg : ∀ v r, isTime v → ¬ isReg r v := by
    rintro v r ⟨j₁, tup₁, b₁, hr₁, hv₁⟩ ⟨j₂, tup₂, k₂, hr₂, hk₂, hv₂⟩
    have := hkind j₁ j₂ tup₁ tup₂ (timeIdx M j₁ b₁) k₂ hr₁ hr₂ (hv₁.trans hv₂.symm)
    rw [fieldKind_timeIdx, hk₂] at this
    cases this
  have hRegDisj : ∀ v r₁ r₂, isReg r₁ v → isReg r₂ v → r₁ = r₂ := by
    rintro v r₁ r₂ ⟨j₁, tup₁, k₁, hr₁, hk₁, hv₁⟩ ⟨j₂, tup₂, k₂, hr₂, hk₂, hv₂⟩
    have := hkind j₁ j₂ tup₁ tup₂ k₁ k₂ hr₁ hr₂ (hv₁.trans hv₂.symm)
    rw [hk₁, hk₂] at this
    exact Option.some.inj this
  let cfgOf (t : TimeDom) : Config M :=
    let j := Classical.choose t.2
    let tup := Classical.choose (Classical.choose_spec t.2)
    let b := Classical.choose (Classical.choose_spec (Classical.choose_spec t.2))
    (timeState M j b, fun r =>
      embReg r ⟨tup (timeRegIdx M j b r),
        ⟨j, tup, timeRegIdx M j b r,
          (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec t.2))).1,
          fieldKind_timeRegIdx M j b r, rfl⟩⟩)
  have cfgOf_spec : ∀ (t : TimeDom) (j : Fin M.arrows.length) (tup : Fin (recArity M j) → V)
      (b : Bool) (hrec : S.hasRec j tup) (ht : tup (timeIdx M j b) = t.1),
      (cfgOf t).1 = timeState M j b ∧
      ∀ r : Fin M.numRegs, (cfgOf t).2 r =
        embReg r ⟨tup (timeRegIdx M j b r),
          ⟨j, tup, timeRegIdx M j b r, hrec, fieldKind_timeRegIdx M j b r, rfl⟩⟩ := by
    intro t j tup b hrec ht
    let j₀ := Classical.choose t.2
    let tup₀ := Classical.choose (Classical.choose_spec t.2)
    let b₀ := Classical.choose (Classical.choose_spec (Classical.choose_spec t.2))
    have h₀ := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec t.2))
    have h2 := htime2a j₀ j tup₀ tup b₀ b h₀.1 hrec (h₀.2.trans ht.symm)
    refine ⟨h2.1, fun r => ?_⟩
    dsimp only [cfgOf]
    congr 1
    exact Subtype.ext (h2.2 r)
  have rec_validStep : ∀ (j : Fin M.arrows.length) (tup : Fin (recArity M j) → V)
      (hrec : S.hasRec j tup)
      (t u : TimeDom)
      (ht : tup (srcTimeIdx M j) = t.1) (hu : tup (dstTimeIdx M j) = u.1),
      (M.arrows[j.1]).ValidStep (cfgOf t) (cfgOf u) := by
    intro j tup hrec t u ht hu
    have hct := cfgOf_spec t j tup false hrec ht
    have hcu := cfgOf_spec u j tup true hrec hu
    refine ⟨by simpa [timeState] using hct.1, by simpa [timeState] using hcu.1, ?_⟩
    cases hop : (M.arrows[j.1]).op with
    | inc r =>
      simp only [RegOp.ValidStep]
      funext r'
      rw [hcu.2 r']
      by_cases hrr : r' = r
      · subst hrr
        rw [Function.update_self, hct.2 r']
        have hs : S.RegSucc r' (tup (srcRegIdx M j r')) (tup (dstRegIdx M j r')) :=
          ⟨j, tup, srcRegIdx M j r', dstRegIdx M j r', hrec,
            by simp [succIndices, hop], rfl, rfl⟩
        exact (hembReg_succ r' _ _ hs).symm
      · rw [Function.update_of_ne hrr, hct.2 r']
        congr 1
        apply Subtype.ext
        simp [timeRegIdx, dstRegIdx, RegOp.modReg, hop, Ne.symm hrr]
    | dec r =>
      simp only [RegOp.ValidStep]
      refine ⟨?_, fun r' hrr => ?_⟩
      · rw [hct.2 r, hcu.2 r]
        have hs : S.RegSucc r (tup (dstRegIdx M j r)) (tup (srcRegIdx M j r)) :=
          ⟨j, tup, dstRegIdx M j r, srcRegIdx M j r, hrec,
            by simp [succIndices, hop], rfl, rfl⟩
        have hsucc := hembReg_succ r
          ⟨tup (dstRegIdx M j r), ⟨j, tup, dstRegIdx M j r, hrec, fieldKind_dstRegIdx M j r, rfl⟩⟩
          ⟨tup (srcRegIdx M j r), ⟨j, tup, srcRegIdx M j r, hrec, fieldKind_srcRegIdx M j r, rfl⟩⟩
          hs
        simpa [timeRegIdx] using congrArg RegVal.pred hsucc.symm |>.trans (RegVal.pred_succ _)
      · rw [hcu.2 r', hct.2 r']
        congr 1
        apply Subtype.ext
        simp [timeRegIdx, dstRegIdx, RegOp.modReg, hop, Ne.symm hrr]
    | isZero r =>
      simp only [RegOp.ValidStep]
      refine ⟨?_, ?_⟩
      · rw [hct.2 r]
        have hz : S.RegZero r (tup (srcRegIdx M j r)) :=
          ⟨j, tup, srcRegIdx M j r, hrec, by simp [zeroIndex, hop], rfl⟩
        exact hembReg_zero r _ hz
      · funext r'
        rw [hcu.2 r', hct.2 r']
        congr 1
        apply Subtype.ext
        simp [timeRegIdx, dstRegIdx, RegOp.modReg, hop]
    | noop =>
      simp only [RegOp.ValidStep]
      funext r'
      rw [hcu.2 r', hct.2 r']
      congr 1
      apply Subtype.ext
      simp [timeRegIdx, dstRegIdx, RegOp.modReg, hop]
  let hasOut (t : TimeDom) : Prop :=
    ∃ (j : Fin M.arrows.length) (tup : Fin (recArity M j) → V),
      S.hasRec j tup ∧ tup (srcTimeIdx M j) = t.1
  let nextT (t : TimeDom) : Option (Fin M.arrows.length × TimeDom) :=
    if h : hasOut t then
      let j := Classical.choose h
      let tup := Classical.choose (Classical.choose_spec h)
      let hrec := (Classical.choose_spec (Classical.choose_spec h)).1
      some (j, ⟨tup (dstTimeIdx M j), ⟨j, tup, true, hrec, rfl⟩⟩)
    else
      none
  have nextT_of_rec : ∀ (j : Fin M.arrows.length) (tup : Fin (recArity M j) → V)
      (hrec : S.hasRec j tup) (t u : TimeDom),
      tup (srcTimeIdx M j) = t.1 → tup (dstTimeIdx M j) = u.1 →
      nextT t = some (j, u) := by
    intro j tup hrec t u ht hu
    have hout : hasOut t := ⟨j, tup, hrec, ht⟩
    dsimp only [nextT]
    simp only [hout, ↓reduceDIte]
    let j₀ := Classical.choose hout
    let tup₀ := Classical.choose (Classical.choose_spec hout)
    have h₀ := Classical.choose_spec (Classical.choose_spec hout)
    rcases htime2b j₀ j tup₀ tup h₀.1 hrec (h₀.2.trans ht.symm) with ⟨hj, htup⟩
    congr 1
    apply Prod.ext hj
    apply Subtype.ext
    have h1 := htup (dstTimeIdx M j₀)
    have hcast : (dstTimeIdx M j₀).cast (congrArg (recArity M) hj) = dstTimeIdx M j := by
      apply Fin.ext; rfl
    rw [hcast, hu] at h1
    exact h1
  have nextT_valid : ∀ {t u : TimeDom} {j : Fin M.arrows.length},
      nextT t = some (j, u) → (M.arrows[j.1]).ValidStep (cfgOf t) (cfgOf u) := by
    intro t u j hnext
    dsimp only [nextT] at hnext
    split_ifs at hnext with hout
    simp only [Option.some.injEq, Prod.mk.injEq] at hnext
    rcases hnext with ⟨rfl, rfl⟩
    exact rec_validStep _ _ (Classical.choose_spec (Classical.choose_spec hout)).1
      t _ (Classical.choose_spec (Classical.choose_spec hout)).2 rfl
  have nextT_ne : ∀ {t u : TimeDom} {j : Fin M.arrows.length},
      nextT t = some (j, u) → t ≠ u := by
    intro t u j hnext heq
    subst heq
    dsimp only [nextT] at hnext
    split_ifs at hnext with hout
    simp only [Option.some.injEq, Prod.mk.injEq] at hnext
    rcases hnext with ⟨rfl, hu⟩
    have hspec := Classical.choose_spec (Classical.choose_spec hout)
    have hval : Classical.choose (Classical.choose_spec hout) (dstTimeIdx M (Classical.choose hout)) =
        Classical.choose (Classical.choose_spec hout) (srcTimeIdx M (Classical.choose hout)) :=
      (congrArg Subtype.val hu).trans hspec.2.symm
    have hidx := S.inj _ _ hspec.1 hval
    have h01 := congrArg Fin.val hidx
    simp [srcTimeIdx, dstTimeIdx] at h01
  -- Step 3: Weakly connected components of `(TimeDom, stepT)` and embedding into `UTimeNode M`.
  let stepT (t : TimeDom) : Option TimeDom := (nextT t).map Prod.snd
  let SameComp (s t : TimeDom) : Prop :=
    ∃ m n : ℕ, ∃ w : TimeDom, iterOpt stepT m s = some w ∧ iterOpt stepT n t = some w
  have sameComp_refl : ∀ t, SameComp t t := fun t => ⟨0, 0, t, rfl, rfl⟩
  have sameComp_symm : ∀ {s t}, SameComp s t → SameComp t s := by
    rintro s t ⟨m, n, w, hm, hn⟩; exact ⟨n, m, w, hn, hm⟩
  have sameComp_trans : ∀ {s t u}, SameComp s t → SameComp t u → SameComp s u := by
    rintro s t u ⟨m₁, n₁, w₁, h1s, h1t⟩ ⟨m₂, n₂, w₂, h2t, h2u⟩
    by_cases hle : n₁ ≤ m₂
    · have hsum : n₁ + (m₂ - n₁) = m₂ := Nat.add_sub_cancel' hle
      rw [← hsum, iterOpt_add, h1t] at h2t
      refine ⟨m₁ + (m₂ - n₁), n₂, w₂, ?_, h2u⟩
      rw [iterOpt_add, h1s]; exact h2t
    · have hsum : m₂ + (n₁ - m₂) = n₁ := Nat.add_sub_cancel' (by omega)
      rw [← hsum, iterOpt_add, h2t] at h1t
      refine ⟨m₁, n₂ + (n₁ - m₂), w₁, h1s, ?_⟩
      rw [iterOpt_add, h2u]; exact h1t
  let TSetoid : Setoid TimeDom :=
    ⟨SameComp, ⟨sameComp_refl, fun h => sameComp_symm h, fun h1 h2 => sameComp_trans h1 h2⟩⟩
  let TQ := Quotient TSetoid
  have : Countable TQ := Quotient.countable
  obtain ⟨copyT, hcopyT_inj⟩ := Countable.exists_injective_nat TQ
  obtain ⟨idxT, hidxT_inj⟩ := Countable.exists_injective_nat TimeDom
  let baseCopy : UTimeNode M → ℕ
    | ⟨_, .term c _⟩ => c
    | ⟨_, .cyc c _ _⟩ => c
    | ⟨_, .inf c _ _⟩ => c
    | ⟨_, .pred _ _ _ _ _⟩ => 0
  let hasTerm (q : TQ) : Prop :=
    ∃ w : TimeDom, Quotient.mk TSetoid w = q ∧ stepT w = none
  let hasTCyc (q : TQ) : Prop :=
    ∃ w : TimeDom, Quotient.mk TSetoid w = q ∧ ∃ k : ℕ, 0 < k ∧ iterOpt stepT k w = some w
  let castUTimeEq : ∀ {a b : TimeDom} (h : a = b) (u : UTime M (cfgOf a)),
      (⟨cfgOf b, h ▸ u⟩ : UTimeNode M) = ⟨cfgOf a, u⟩ := by
    rintro a _ rfl _; rfl
  let castUTimeDepth : ∀ {a b : TimeDom} (h : a = b) (u : UTime M (cfgOf a)),
      (h ▸ u : UTime M (cfgOf b)).depth = u.depth := by
    rintro a _ rfl _; rfl
  have comp_core : ∀ q : TQ,
      ∃ (inCore : TimeDom → Prop)
        (coreMap : ∀ t : TimeDom, inCore t → UTime M (cfgOf t)),
        (∀ t, inCore t → Quotient.mk TSetoid t = q) ∧
        (∀ t, Quotient.mk TSetoid t = q → ∃ d w, iterOpt stepT d t = some w ∧ inCore w) ∧
        (∀ t (ht : inCore t), (coreMap t ht).depth = 0) ∧
        (∀ t (ht : inCore t), baseCopy ⟨cfgOf t, coreMap t ht⟩ = copyT q) ∧
        (∀ t₁ (h1 : inCore t₁) t₂ (h2 : inCore t₂),
          (⟨cfgOf t₁, coreMap t₁ h1⟩ : UTimeNode M) = ⟨cfgOf t₂, coreMap t₂ h2⟩ → t₁ = t₂) ∧
        (∀ t (ht : inCore t) j u, nextT t = some (j, u) →
          ∃ hu : inCore u,
            UTimeNode.outEdge ⟨cfgOf t, coreMap t ht⟩ =
              some (j, ⟨cfgOf u, coreMap u hu⟩)) := by
    intro q
    by_cases htm : hasTerm q
    · let w := Classical.choose htm
      have hw : Quotient.mk TSetoid w = q ∧ stepT w = none := Classical.choose_spec htm
      refine ⟨fun t => t = w, fun t ht => ht ▸ UTime.term (copyT q) (cfgOf w),
        ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rintro t rfl; exact hw.1
      · intro t ht
        have hsc : SameComp t w := Quotient.exact (ht.trans hw.1.symm)
        rcases hsc with ⟨m, n, z, hm, hn⟩
        have hzw : z = w := by
          cases n with
          | zero => exact (Option.some.inj hn).symm
          | succ n' =>
            have hadd : n' + 1 = 1 + n' := Nat.add_comm n' 1
            rw [hadd, iterOpt_add stepT 1 n' w] at hn
            simp [hw.2] at hn
        subst hzw
        exact ⟨m, w, hm, rfl⟩
      · rintro t rfl; rfl
      · rintro t rfl; rfl
      · rintro t₁ rfl t₂ rfl _; rfl
      · rintro t rfl j u hnext
        have : stepT w = some u := by simp [stepT, hnext]
        rw [hw.2] at this; cases this
    · by_cases hcy : hasTCyc q
      · let w₀ := Classical.choose hcy
        have hw₀ : Quotient.mk TSetoid w₀ = q ∧ ∃ k, 0 < k ∧ iterOpt stepT k w₀ = some w₀ :=
          Classical.choose_spec hcy
        let L := Nat.find hw₀.2
        have hLspec : 0 < L ∧ iterOpt stepT L w₀ = some w₀ := Nat.find_spec hw₀.2
        have hLmin : ∀ k, 0 < k → iterOpt stepT k w₀ = some w₀ → L ≤ k :=
          fun k hk hck => Nat.find_min' hw₀.2 ⟨hk, hck⟩
        have hLge2 : 2 ≤ L := by
          by_contra hlt
          have hL1 : L = 1 := by omega
          rw [hL1] at hLspec
          have hs : stepT w₀ = some w₀ := hLspec.2
          dsimp only [stepT] at hs
          cases hn : nextT w₀ with
          | none => simp [hn] at hs
          | some p =>
            simp only [hn, Option.map_some, Option.some.injEq] at hs
            rw [← hs] at hn
            exact nextT_ne hn rfl
        have hiter_isSome : ∀ n : ℕ, ∃ z, iterOpt stepT n w₀ = some z := by
          intro n
          have hmul : iterOpt stepT (L * (n + 1)) w₀ = some w₀ := by
            have : ∀ q : ℕ, iterOpt stepT (L * q) w₀ = some w₀ := by
              intro q; induction q with
              | zero => rfl
              | succ q ih => rw [Nat.mul_succ, iterOpt_add, ih, Option.bind_some, hLspec.2]
            exact this (n + 1)
          have hle : n ≤ L * (n + 1) := by nlinarith [hLspec.1]
          have hsum : n + (L * (n + 1) - n) = L * (n + 1) := Nat.add_sub_cancel' hle
          rw [← hsum, iterOpt_add] at hmul
          rw [Option.bind_eq_some_iff] at hmul
          rcases hmul with ⟨z, hz, _⟩
          exact ⟨z, hz⟩
        let node (i : Fin L) : TimeDom := Classical.choose (hiter_isSome i.1)
        have hnode_spec : ∀ i : Fin L, iterOpt stepT i.1 w₀ = some (node i) :=
          fun i => Classical.choose_spec (hiter_isSome i.1)
        have hnode_next : ∀ i : Fin L,
            ∃ j : Fin M.arrows.length,
              nextT (node i) = some (j, node ⟨(i.1 + 1) % L, Nat.mod_lt _ hLspec.1⟩) := by
          intro i
          have hstep : iterOpt stepT (i.1 + 1) w₀ =
              some (node ⟨(i.1 + 1) % L, Nat.mod_lt _ hLspec.1⟩) := by
            rw [iterOpt_mod hLspec.2 (i.1 + 1)]
            exact hnode_spec ⟨(i.1 + 1) % L, Nat.mod_lt _ hLspec.1⟩
          simp only [iterOpt_succ, hnode_spec i, Option.bind_some] at hstep
          dsimp only [stepT] at hstep
          cases hn : nextT (node i) with
          | none => simp [hn] at hstep
          | some p =>
            simp only [hn, Option.map_some, Option.some.injEq] at hstep
            exact ⟨p.1, by rw [← hstep]⟩
        have hnode_inj : Function.Injective node := by
          intro i₁ i₂ heq
          by_contra hne
          wlog hlt : i₁.1 < i₂.1 generalizing i₁ i₂
          · exact this heq.symm (Ne.symm hne) (by omega)
          have h1 := hnode_spec i₁
          have h2 := hnode_spec i₂
          rw [heq] at h1
          have hback : iterOpt stepT (L - i₂.1) (node i₂) = some w₀ := by
            have hsum : i₂.1 + (L - i₂.1) = L := Nat.add_sub_cancel' (le_of_lt i₂.2)
            have hL' := hLspec.2
            rw [← hsum, iterOpt_add, h2] at hL'
            exact hL'
          have hcyc_small : iterOpt stepT (i₁.1 + (L - i₂.1)) w₀ = some w₀ := by
            rw [iterOpt_add, h1]; exact hback
          have hge := hLmin (i₁.1 + (L - i₂.1)) (by omega) hcyc_small
          omega
        let cycLen : ℕ := L - 2
        have hL_eq : cycLen + 2 = L := by omega
        let finCast : Fin (cycLen + 2) ≃ Fin L := finCongr hL_eq
        let arrAt (i : Fin (cycLen + 2)) : Fin M.arrows.length :=
          Classical.choose (hnode_next (finCast i))
        have harrAt_spec : ∀ i : Fin (cycLen + 2),
            nextT (node (finCast i)) =
              some (arrAt i, node (finCast ⟨(i.1 + 1) % (cycLen + 2), Nat.mod_lt _ (by omega)⟩)) := by
          intro i
          have h := Classical.choose_spec (hnode_next (finCast i))
          have hidx : finCast ⟨(i.1 + 1) % (cycLen + 2), Nat.mod_lt _ (by omega)⟩ =
              ⟨((finCast i).1 + 1) % L, Nat.mod_lt _ hLspec.1⟩ := by
            apply Fin.ext
            simp [finCast, hL_eq]
          rw [hidx]
          exact h
        let r : CycleRun M :=
          { len := cycLen
            cfg := fun i => cfgOf (node (finCast i))
            arr := arrAt
            valid := fun i => nextT_valid (harrAt_spec i) }
        let inCore (t : TimeDom) : Prop := ∃ i : Fin (cycLen + 2), node (finCast i) = t
        let coreMap : ∀ t : TimeDom, inCore t → UTime M (cfgOf t) := fun t ht =>
          (Classical.choose_spec ht) ▸ UTime.cyc (copyT q) r (Classical.choose ht)
        refine ⟨inCore, coreMap, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rintro t ⟨i, rfl⟩
          have hsc : SameComp w₀ (node (finCast i)) := ⟨(finCast i).1, 0, _, hnode_spec _, rfl⟩
          exact (Quotient.sound hsc).symm.trans hw₀.1
        · intro t ht
          have hsc : SameComp t w₀ := Quotient.exact (ht.trans hw₀.1.symm)
          rcases hsc with ⟨m, n, z, hm, hn⟩
          have hz_eq : z = node ⟨n % L, Nat.mod_lt n hLspec.1⟩ := by
            rw [iterOpt_mod hLspec.2 n, hnode_spec ⟨n % L, Nat.mod_lt n hLspec.1⟩] at hn
            exact (Option.some.inj hn).symm
          subst hz_eq
          refine ⟨m, _, hm, finCast.symm ⟨n % L, Nat.mod_lt n hLspec.1⟩, by simp⟩
        · intro t ht
          exact castUTimeDepth (Classical.choose_spec ht) _
        · intro t ht
          rw [show (⟨cfgOf t, coreMap t ht⟩ : UTimeNode M) =
            ⟨r.cfg (Classical.choose ht), UTime.cyc (copyT q) r (Classical.choose ht)⟩ from
            castUTimeEq (Classical.choose_spec ht) _]
        · intro t₁ h1 t₂ h2 heq
          let i₁ := Classical.choose h1
          let i₂ := Classical.choose h2
          have hi₁ : node (finCast i₁) = t₁ := Classical.choose_spec h1
          have hi₂ : node (finCast i₂) = t₂ := Classical.choose_spec h2
          have he1 : (⟨cfgOf t₁, coreMap t₁ h1⟩ : UTimeNode M) =
              ⟨r.cfg i₁, UTime.cyc (copyT q) r i₁⟩ := castUTimeEq hi₁ _
          have he2 : (⟨cfgOf t₂, coreMap t₂ h2⟩ : UTimeNode M) =
              ⟨r.cfg i₂, UTime.cyc (copyT q) r i₂⟩ := castUTimeEq hi₂ _
          have hnode_eq := he1.symm.trans (heq.trans he2)
          let projIdx : UTimeNode M → ℕ
            | ⟨_, .cyc _ _ k⟩ => k.1
            | _ => 0
          have hi_eq : i₁ = i₂ := Fin.ext (congrArg projIdx hnode_eq)
          rw [← hi₁, ← hi₂, hi_eq]
        · intro t ht j u hnext
          let i := Classical.choose ht
          have hi : node (finCast i) = t := Classical.choose_spec ht
          let i' : Fin (cycLen + 2) := ⟨(i.1 + 1) % (cycLen + 2), Nat.mod_lt _ (by omega)⟩
          have hspec := harrAt_spec i
          rw [hi, hnext] at hspec
          simp only [Option.some.injEq, Prod.mk.injEq] at hspec
          rcases hspec with ⟨hj, hu_eq⟩
          have hu_core : inCore u := ⟨i', hu_eq.symm⟩
          refine ⟨hu_core, ?_⟩
          have hi'_eq : Classical.choose hu_core = i' := by
            apply finCast.injective
            apply hnode_inj
            exact (Classical.choose_spec hu_core).trans hu_eq
          have he_t : (⟨cfgOf t, coreMap t ht⟩ : UTimeNode M) =
              ⟨r.cfg i, UTime.cyc (copyT q) r i⟩ := castUTimeEq hi _
          have he_u : (⟨cfgOf u, coreMap u hu_core⟩ : UTimeNode M) =
              ⟨r.cfg i', UTime.cyc (copyT q) r i'⟩ :=
            (castUTimeEq (Classical.choose_spec hu_core) _).trans
              (congrArg (fun k => (⟨r.cfg k, UTime.cyc (copyT q) r k⟩ : UTimeNode M)) hi'_eq)
          rw [he_t, he_u, hj]
          rfl
      · let w₀ := Quotient.out q
        have hw₀ : Quotient.mk TSetoid w₀ = q := Quotient.out_eq q
        have hstep_some : ∀ t : TimeDom, Quotient.mk TSetoid t = q →
            ∃ j u, nextT t = some (j, u) := by
          intro t ht
          cases hn : nextT t with
          | none =>
            exfalso
            exact htm ⟨t, ht, by simp [stepT, hn]⟩
          | some p => exact ⟨p.1, p.2, rfl⟩
        have hiter_isSome : ∀ n : ℕ, ∃ z, iterOpt stepT n w₀ = some z ∧
            Quotient.mk TSetoid z = q := by
          intro n
          induction n with
          | zero => exact ⟨w₀, rfl, hw₀⟩
          | succ n ih =>
            rcases ih with ⟨z, hz, hzq⟩
            rcases hstep_some z hzq with ⟨j, u, hju⟩
            refine ⟨u, by simp [hz, stepT, hju], ?_⟩
            have hsc : SameComp z u := ⟨1, 0, u, by simp [stepT, hju], rfl⟩
            exact (Quotient.sound hsc).symm.trans hzq
        let node (n : ℕ) : TimeDom := Classical.choose (hiter_isSome n)
        have hnode_spec : ∀ n : ℕ,
            iterOpt stepT n w₀ = some (node n) ∧ Quotient.mk TSetoid (node n) = q :=
          fun n => Classical.choose_spec (hiter_isSome n)
        have hnode_next : ∀ n : ℕ,
            ∃ j : Fin M.arrows.length, nextT (node n) = some (j, node (n + 1)) := by
          intro n
          have h1 := (hnode_spec (n + 1)).1
          simp only [iterOpt_succ, (hnode_spec n).1, Option.bind_some] at h1
          dsimp only [stepT] at h1
          cases hn : nextT (node n) with
          | none => simp [hn] at h1
          | some p =>
            simp only [hn, Option.map_some, Option.some.injEq] at h1
            exact ⟨p.1, by rw [← h1]⟩
        have hnode_inj : Function.Injective node := by
          intro n₁ n₂ heq
          by_contra hne
          wlog hlt : n₁ < n₂ generalizing n₁ n₂
          · exact this heq.symm (Ne.symm hne) (by omega)
          have h1 := (hnode_spec n₁).1
          have h2 := (hnode_spec n₂).1
          have hsum : n₁ + (n₂ - n₁) = n₂ := Nat.add_sub_cancel' (le_of_lt hlt)
          conv_lhs at h2 => rw [← hsum, iterOpt_add, h1]
          simp only [Option.bind_some] at h2
          rw [← heq] at h2
          exact hcy ⟨node n₁, (hnode_spec n₁).2, n₂ - n₁, by omega, h2⟩
        let arrAt (n : ℕ) : Fin M.arrows.length := Classical.choose (hnode_next n)
        have harrAt_spec : ∀ n : ℕ, nextT (node n) = some (arrAt n, node (n + 1)) :=
          fun n => Classical.choose_spec (hnode_next n)
        let r : InfRun M :=
          { cfg := fun n => cfgOf (node n)
            arr := arrAt
            valid := fun n => nextT_valid (harrAt_spec n) }
        let inCore (t : TimeDom) : Prop := ∃ n : ℕ, node n = t
        let coreMap : ∀ t : TimeDom, inCore t → UTime M (cfgOf t) := fun t ht =>
          (Classical.choose_spec ht) ▸ UTime.inf (copyT q) r (Classical.choose ht)
        refine ⟨inCore, coreMap, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rintro t ⟨n, rfl⟩; exact (hnode_spec n).2
        · intro t ht
          have hsc : SameComp t w₀ := Quotient.exact (ht.trans hw₀.symm)
          rcases hsc with ⟨m, n, z, hm, hn⟩
          have hz_eq : z = node n := Option.some.inj (hn.symm.trans (hnode_spec n).1)
          subst hz_eq
          exact ⟨m, node n, hm, n, rfl⟩
        · intro t ht
          exact castUTimeDepth (Classical.choose_spec ht) _
        · intro t ht
          rw [show (⟨cfgOf t, coreMap t ht⟩ : UTimeNode M) =
            ⟨r.cfg (Classical.choose ht), UTime.inf (copyT q) r (Classical.choose ht)⟩ from
            castUTimeEq (Classical.choose_spec ht) _]
        · intro t₁ h1 t₂ h2 heq
          let n₁ := Classical.choose h1
          let n₂ := Classical.choose h2
          have hn₁ : node n₁ = t₁ := Classical.choose_spec h1
          have hn₂ : node n₂ = t₂ := Classical.choose_spec h2
          have he1 : (⟨cfgOf t₁, coreMap t₁ h1⟩ : UTimeNode M) =
              ⟨r.cfg n₁, UTime.inf (copyT q) r n₁⟩ := castUTimeEq hn₁ _
          have he2 : (⟨cfgOf t₂, coreMap t₂ h2⟩ : UTimeNode M) =
              ⟨r.cfg n₂, UTime.inf (copyT q) r n₂⟩ := castUTimeEq hn₂ _
          have hnode_eq := he1.symm.trans (heq.trans he2)
          let projIdx : UTimeNode M → ℕ
            | ⟨_, .inf _ _ k⟩ => k
            | _ => 0
          have hn_eq : n₁ = n₂ := congrArg projIdx hnode_eq
          rw [← hn₁, ← hn₂, hn_eq]
        · intro t ht j u hnext
          let n := Classical.choose ht
          have hn : node n = t := Classical.choose_spec ht
          have hspec := harrAt_spec n
          rw [hn, hnext] at hspec
          simp only [Option.some.injEq, Prod.mk.injEq] at hspec
          rcases hspec with ⟨hj, hu_eq⟩
          have hu_core : inCore u := ⟨n + 1, hu_eq.symm⟩
          refine ⟨hu_core, ?_⟩
          have hn'_eq : Classical.choose hu_core = n + 1 :=
            hnode_inj ((Classical.choose_spec hu_core).trans hu_eq)
          have he_t : (⟨cfgOf t, coreMap t ht⟩ : UTimeNode M) =
              ⟨r.cfg n, UTime.inf (copyT q) r n⟩ := castUTimeEq hn _
          have he_u : (⟨cfgOf u, coreMap u hu_core⟩ : UTimeNode M) =
              ⟨r.cfg (n + 1), UTime.inf (copyT q) r (n + 1)⟩ :=
            (castUTimeEq (Classical.choose_spec hu_core) _).trans
              (congrArg (fun k => (⟨r.cfg k, UTime.inf (copyT q) r k⟩ : UTimeNode M)) hn'_eq)
          rw [he_t, he_u, hj]
          rfl
  choose inCore coreMap hinCore_q hreach_core hcore_depth hcore_copy hcore_inj hcore_out using comp_core
  have hex_dist : ∀ t : TimeDom, ∃ d w, iterOpt stepT d t = some w ∧ inCore (Quotient.mk TSetoid t) w :=
    fun t => hreach_core (Quotient.mk TSetoid t) t rfl
  let distToCore (t : TimeDom) : ℕ := Nat.find (hex_dist t)
  have dist_spec : ∀ t : TimeDom,
      ∃ w, iterOpt stepT (distToCore t) t = some w ∧ inCore (Quotient.mk TSetoid t) w :=
    fun t => Nat.find_spec (hex_dist t)
  have dist_min : ∀ t d, (∃ w, iterOpt stepT d t = some w ∧ inCore (Quotient.mk TSetoid t) w) →
      distToCore t ≤ d :=
    fun t d h => Nat.find_min' (hex_dist t) h
  have dist_zero_iff : ∀ t : TimeDom, distToCore t = 0 ↔ inCore (Quotient.mk TSetoid t) t := by
    intro t
    constructor
    · intro h0
      rcases dist_spec t with ⟨w, hw1, hw2⟩
      rw [h0] at hw1
      have : t = w := Option.some.inj hw1
      exact this ▸ hw2
    · intro hcore
      have hle := dist_min t 0 ⟨t, rfl, hcore⟩
      omega
  have dist_step : ∀ {t : TimeDom} {d : ℕ}, distToCore t = d + 1 →
      ∃ j u, nextT t = some (j, u) ∧ distToCore u = d := by
    intro t d hd
    rcases dist_spec t with ⟨w, hw1, hw2⟩
    rw [hd] at hw1
    have hadd : d + 1 = 1 + d := Nat.add_comm d 1
    rw [hadd, iterOpt_add stepT 1 d t] at hw1
    simp only [iterOpt_one, Option.bind_eq_some_iff] at hw1
    rcases hw1 with ⟨u, hstep, huw⟩
    dsimp only [stepT] at hstep
    cases hn : nextT t with
    | none => simp [hn] at hstep
    | some p =>
      simp only [hn, Option.map_some, Option.some.injEq] at hstep
      have hqt : Quotient.mk TSetoid u = Quotient.mk TSetoid t := by
        apply Quotient.sound
        exact ⟨0, 1, u, rfl, by simp [stepT, hn, hstep]⟩
      refine ⟨p.1, u, by rw [← hstep], ?_⟩
      have hle : distToCore u ≤ d := dist_min u d ⟨w, huw, hqt.symm ▸ hw2⟩
      have hge : d ≤ distToCore u := by
        rcases dist_spec u with ⟨w', hw'1, hw'2⟩
        have hreach_t : iterOpt stepT (distToCore u + 1) t = some w' := by
          rw [Nat.add_comm, iterOpt_add stepT 1 (distToCore u) t]
          simp [stepT, hn, hstep, hw'1]
        have hmin_t := dist_min t (distToCore u + 1) ⟨w', hreach_t, hqt ▸ hw'2⟩
        omega
      omega
  -- Recursively define `embTAux` by `Nat.rec` on distance to core
  let embTAux : ∀ (d : ℕ) (t : TimeDom), distToCore t = d → UTime M (cfgOf t) :=
    Nat.rec
      (fun t hd => coreMap (Quotient.mk TSetoid t) t ((dist_zero_iff t).mp hd))
      (fun d ih t hd =>
        let hex := dist_step hd
        let j := Classical.choose hex
        let u := Classical.choose (Classical.choose_spec hex)
        let hspec := Classical.choose_spec (Classical.choose_spec hex)
        UTime.pred (ih u hspec.2) j (cfgOf t) (nextT_valid hspec.1) (idxT t))
  let embT (t : TimeDom) : UTime M (cfgOf t) := embTAux (distToCore t) t rfl
  have embTAux_eq_of_eq : ∀ {d₁ d₂ : ℕ} (h : d₁ = d₂) (t : TimeDom) (h1 : distToCore t = d₁),
      embTAux d₁ t h1 = embTAux d₂ t (h1.trans h) := by
    rintro _ _ rfl _ _; rfl
  have coreMap_eq_of_q : ∀ {q₁ q₂ : TQ} (hq : q₁ = q₂) (t : TimeDom) (h1 : inCore q₁ t),
      coreMap q₁ t h1 = coreMap q₂ t (hq ▸ h1) := by
    rintro _ _ rfl _ _; rfl
  have embT_depth : ∀ d t (hd : distToCore t = d), (embTAux d t hd).depth = d := by
    intro d
    induction d with
    | zero =>
      intro t hd
      exact hcore_depth (Quotient.mk TSetoid t) t ((dist_zero_iff t).mp hd)
    | succ d ih =>
      intro t hd
      simp only [embTAux, UTime.depth]
      rw [ih]
  have embT_inj : ∀ t₁ t₂ : TimeDom,
      (⟨cfgOf t₁, embT t₁⟩ : UTimeNode M) = ⟨cfgOf t₂, embT t₂⟩ → t₁ = t₂ := by
    intro t₁ t₂ heq
    have hd : distToCore t₁ = distToCore t₂ := by
      have h := congrArg (fun x : UTimeNode M => x.2.depth) heq
      dsimp only [embT] at h
      rw [embT_depth _ t₁ rfl, embT_depth _ t₂ rfl] at h
      exact h
    cases h1 : distToCore t₁ with
    | zero =>
      have h2 : distToCore t₂ = 0 := hd.symm.trans h1
      have hcore1 : inCore (Quotient.mk TSetoid t₁) t₁ := (dist_zero_iff t₁).mp h1
      have hcore2 : inCore (Quotient.mk TSetoid t₂) t₂ := (dist_zero_iff t₂).mp h2
      have he1 : (⟨cfgOf t₁, embT t₁⟩ : UTimeNode M) =
          ⟨cfgOf t₁, coreMap (Quotient.mk TSetoid t₁) t₁ hcore1⟩ := by
        dsimp only [embT]; rw [embTAux_eq_of_eq h1 t₁ rfl]; rfl
      have he2 : (⟨cfgOf t₂, embT t₂⟩ : UTimeNode M) =
          ⟨cfgOf t₂, coreMap (Quotient.mk TSetoid t₂) t₂ hcore2⟩ := by
        dsimp only [embT]; rw [embTAux_eq_of_eq h2 t₂ rfl]; rfl
      have heCore := he1.symm.trans (heq.trans he2)
      have hqeq : Quotient.mk TSetoid t₁ = Quotient.mk TSetoid t₂ := by
        have hcp := congrArg baseCopy heCore
        rw [hcore_copy _ t₁ hcore1, hcore_copy _ t₂ hcore2] at hcp
        exact hcopyT_inj hcp
      have hcore2' : inCore (Quotient.mk TSetoid t₁) t₂ := hqeq.symm ▸ hcore2
      have heCore' : (⟨cfgOf t₁, coreMap (Quotient.mk TSetoid t₁) t₁ hcore1⟩ : UTimeNode M) =
          ⟨cfgOf t₂, coreMap (Quotient.mk TSetoid t₁) t₂ hcore2'⟩ :=
        heCore.trans (congrArg (Sigma.mk (cfgOf t₂)) (coreMap_eq_of_q hqeq.symm t₂ hcore2))
      exact hcore_inj (Quotient.mk TSetoid t₁) t₁ hcore1 t₂ hcore2' heCore'
    | succ d =>
      have h2 : distToCore t₂ = d + 1 := hd.symm.trans h1
      let predCopy : UTimeNode M → ℕ
        | ⟨_, .pred _ _ _ _ c⟩ => c
        | _ => 0
      have hpc1 : predCopy ⟨cfgOf t₁, embT t₁⟩ = idxT t₁ := by
        dsimp only [embT]; rw [embTAux_eq_of_eq h1 t₁ rfl]
      have hpc2 : predCopy ⟨cfgOf t₂, embT t₂⟩ = idxT t₂ := by
        dsimp only [embT]; rw [embTAux_eq_of_eq h2 t₂ rfl]
      have hidx : idxT t₁ = idxT t₂ := by
        rw [← hpc1, ← hpc2, heq]
      exact hidxT_inj hidx
  have embT_out : ∀ {t u : TimeDom} {j : Fin M.arrows.length},
      nextT t = some (j, u) →
      UTimeNode.outEdge ⟨cfgOf t, embT t⟩ = some (j, ⟨cfgOf u, embT u⟩) := by
    intro t u j hnext
    cases hd : distToCore t with
    | zero =>
      have htcore : inCore (Quotient.mk TSetoid t) t := (dist_zero_iff t).mp hd
      rcases hcore_out (Quotient.mk TSetoid t) t htcore j u hnext with ⟨hucore, hout⟩
      have hqt : Quotient.mk TSetoid u = Quotient.mk TSetoid t := by
        apply Quotient.sound
        exact ⟨0, 1, u, rfl, by simp [stepT, hnext]⟩
      have hdu : distToCore u = 0 := (dist_zero_iff u).mpr (hqt.symm ▸ hucore)
      have het : (⟨cfgOf t, embT t⟩ : UTimeNode M) =
          ⟨cfgOf t, coreMap (Quotient.mk TSetoid t) t htcore⟩ := by
        dsimp only [embT]; rw [embTAux_eq_of_eq hd t rfl]; rfl
      have heu : (⟨cfgOf u, embT u⟩ : UTimeNode M) =
          ⟨cfgOf u, coreMap (Quotient.mk TSetoid t) u hucore⟩ := by
        dsimp only [embT]
        rw [embTAux_eq_of_eq hdu u rfl]
        exact congrArg (Sigma.mk (cfgOf u)) (coreMap_eq_of_q hqt u _)
      rw [het, heu]
      exact hout
    | succ d =>
      have het : (⟨cfgOf t, embT t⟩ : UTimeNode M) =
          ⟨cfgOf t, embTAux (d + 1) t hd⟩ := by
        dsimp only [embT]; rw [embTAux_eq_of_eq hd t rfl]
      rw [het]
      dsimp only [embTAux, UTimeNode.outEdge]
      let hex := dist_step hd
      let j₀ := Classical.choose hex
      let u₀ := Classical.choose (Classical.choose_spec hex)
      have hspec : nextT t = some (j₀, u₀) ∧ distToCore u₀ = d :=
        Classical.choose_spec (Classical.choose_spec hex)
      have hju : j₀ = j ∧ u₀ = u := by
        have h := hspec.1.symm.trans hnext
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        exact h
      rcases hju with ⟨hj_eq, hu_eq⟩
      congr 1
      apply Prod.ext hj_eq
      dsimp only [embT]
      have hstep_eq : (⟨cfgOf u₀, embTAux d u₀ hspec.2⟩ : UTimeNode M) =
          ⟨cfgOf u₀, embTAux (distToCore u₀) u₀ rfl⟩ := by
        rw [embTAux_eq_of_eq hspec.2 u₀ rfl]
      exact hstep_eq.trans (congrArg (fun x => (⟨cfgOf x, embT x⟩ : UTimeNode M)) hu_eq)
  -- Step 4: Assemble global embedding `V ↪ UV M`
  obtain ⟨idxV, hidxV_inj⟩ := Countable.exists_injective_nat V
  let f : V → UV M := fun v =>
    if ht : isTime v then
      UV.time ⟨cfgOf ⟨v, ht⟩, embT ⟨v, ht⟩⟩
    else if hr : ∃ r : Fin M.numRegs, isReg r v then
      let r := Classical.choose hr
      UV.reg r (embReg r ⟨v, Classical.choose_spec hr⟩)
    else
      UV.spare (idxV v)
  have hf_inj : Function.Injective f := by
    intro v₁ v₂ heq
    dsimp only [f] at heq
    split_ifs at heq with ht1 ht2 hr2 hr1 hr2 hr2
    · exact congrArg Subtype.val (embT_inj _ _ (UV.time.inj heq))
    · rcases UV.reg.inj heq with ⟨hr_eq, hval⟩
      have hval' : embReg (Classical.choose hr1) ⟨v₁, Classical.choose_spec hr1⟩ =
          embReg (Classical.choose hr1) ⟨v₂, hr_eq ▸ Classical.choose_spec hr2⟩ := by
        have aux : ∀ {r₁ r₂ : Fin M.numRegs} (hr : r₁ = r₂) (h1 : isReg r₁ v₁) (h2 : isReg r₂ v₂),
            embReg r₁ ⟨v₁, h1⟩ = embReg r₂ ⟨v₂, h2⟩ →
            embReg r₁ ⟨v₁, h1⟩ = embReg r₁ ⟨v₂, hr ▸ h2⟩ := by
          rintro _ _ rfl _ _ h; exact h
        exact aux hr_eq _ _ hval
      exact congrArg Subtype.val ((embReg (Classical.choose hr1)).injective hval')
    · exact hidxV_inj (UV.spare.inj heq)
  have hf_time : ∀ (v : V) (ht : isTime v),
      f v = UV.time ⟨cfgOf ⟨v, ht⟩, embT ⟨v, ht⟩⟩ := by
    intro v ht; dsimp only [f]; simp only [ht, ↓reduceDIte]
  have hf_reg : ∀ (v : V) (r : Fin M.numRegs) (hr : isReg r v),
      f v = UV.reg r (embReg r ⟨v, hr⟩) := by
    intro v r hr
    have hnt : ¬ isTime v := fun ht => hTimeDisjReg v r ht hr
    have hexr : ∃ r', isReg r' v := ⟨r, hr⟩
    dsimp only [f]
    simp only [hnt, hexr, ↓reduceDIte]
    have hreq : Classical.choose hexr = r := hRegDisj v _ r (Classical.choose_spec hexr) hr
    cases hreq
    rfl
  refine ⟨⟨⟨f, hf_inj⟩, ?_⟩⟩
  intro j tup hrec
  let t : TimeDom := ⟨tup (srcTimeIdx M j), ⟨j, tup, false, hrec, rfl⟩⟩
  let u : TimeDom := ⟨tup (dstTimeIdx M j), ⟨j, tup, true, hrec, rfl⟩⟩
  have hnext : nextT t = some (j, u) := nextT_of_rec j tup hrec t u rfl rfl
  refine ⟨⟨cfgOf t, embT t⟩, ⟨cfgOf u, embT u⟩, embT_out hnext, ?_⟩
  funext k
  change f (tup k) = mkUTup M j ⟨cfgOf t, embT t⟩ ⟨cfgOf u, embT u⟩ k
  by_cases h0 : k.1 = 0
  · have hk : k = srcTimeIdx M j := Fin.ext h0
    subst hk
    rw [mkUTup_srcTime, hf_time _ t.2]
  · by_cases h1 : k.1 = 1
    · have hk : k = dstTimeIdx M j := Fin.ext h1
      subst hk
      rw [mkUTup_dstTime, hf_time _ u.2]
    · by_cases hlt : k.1 < M.numRegs + 2
      · let r : Fin M.numRegs := ⟨k.1 - 2, by omega⟩
        have hk : k = srcRegIdx M j r := Fin.ext (by dsimp [srcRegIdx, r]; omega)
        rw [hk, mkUTup_srcReg]
        have hr : isReg r (tup (srcRegIdx M j r)) :=
          ⟨j, tup, srcRegIdx M j r, hrec, fieldKind_srcRegIdx M j r, rfl⟩
        rw [hf_reg _ r hr]
        congr 1
        exact ((cfgOf_spec t j tup false hrec rfl).2 r).symm
      · have hdst : (M.arrows[j.1]).op.hasDstVal = true := hasDstVal_of_ge hlt
        have hmod : ∃ r : Fin M.numRegs, (M.arrows[j.1]).op.modReg = some r := by
          cases hop : (M.arrows[j.1]).op <;> simp [RegOp.hasDstVal, RegOp.modReg, hop] at hdst ⊢
        rcases hmod with ⟨r, hmodr⟩
        have hk : k = dstRegIdx M j r := by
          apply Fin.ext
          have hklt : k.1 < M.numRegs + 3 :=
            lt_of_lt_of_eq k.2 (recArity_of_hasDstVal hdst)
          simp only [dstRegIdx, hmodr, ↓reduceDIte]
          omega
        rw [hk, mkUTup_dstReg M j _ _ (nextT_valid hnext) r]
        have hr : isReg r (tup (dstRegIdx M j r)) :=
          ⟨j, tup, dstRegIdx M j r, hrec, fieldKind_dstRegIdx M j r, rfl⟩
        rw [hf_reg _ r hr]
        congr 1
        exact ((cfgOf_spec u j tup true hrec rfl).2 r).symm

end UniversalSystem

/-! ### Section 4.3: Obstruction from Uncountably Many Infinite Runs -/

section Obstruction

/-- Record tuple at step `t` of an infinite run `r : InfRun M`. -/
def runTup (M : CounterMachine) (r : InfRun M) (t : ℕ) :
    Fin (recArity M (r.arr t)) → ℕ ⊕ (Fin M.numRegs × RegVal) := fun k =>
  if h0 : k.1 = 0 then Sum.inl t
  else if h1 : k.1 = 1 then Sum.inl (t + 1)
  else if hlt : k.1 < M.numRegs + 2 then
    Sum.inr (⟨k.1 - 2, by omega⟩, (r.cfg t).2 ⟨k.1 - 2, by omega⟩)
  else
    match (M.arrows[(r.arr t).1]).op.modReg with
    | some reg => Sum.inr (reg, (r.cfg (t + 1)).2 reg)
    | none => Sum.inl 0

lemma runTup_srcTime (M : CounterMachine) (r : InfRun M) (t : ℕ) :
    runTup M r t (srcTimeIdx M (r.arr t)) = Sum.inl t := by
  simp [runTup, srcTimeIdx]

lemma runTup_dstTime (M : CounterMachine) (r : InfRun M) (t : ℕ) :
    runTup M r t (dstTimeIdx M (r.arr t)) = Sum.inl (t + 1) := by
  simp [runTup, dstTimeIdx]

private def runEmbV (M : CounterMachine) (r : InfRun M) :
    (ℕ ⊕ (Fin M.numRegs × RegVal)) → UV M
  | Sum.inl t => UV.time ⟨r.cfg t, UTime.inf 0 r t⟩
  | Sum.inr (reg, v) => UV.reg reg v

private lemma runEmbV_injective (M : CounterMachine) (r : InfRun M) :
    Function.Injective (runEmbV M r) := by
  intro x y h
  cases x with
  | inl t₁ =>
    cases y with
    | inl t₂ =>
      have ht := UV.time.inj h
      let proj : UTimeNode M → ℕ
        | ⟨_, .inf _ _ k⟩ => k
        | _ => 0
      exact congrArg Sum.inl (congrArg proj ht)
    | inr p => cases h
  | inr p₁ =>
    cases y with
    | inl t₂ => cases h
    | inr p₂ =>
      rcases p₁ with ⟨r₁, v₁⟩
      rcases p₂ with ⟨r₂, v₂⟩
      rcases UV.reg.inj h with ⟨rfl, rfl⟩
      rfl

private lemma runEmbV_comp_runTup (M : CounterMachine) (r : InfRun M) (t : ℕ) :
    runEmbV M r ∘ runTup M r t =
      mkUTup M (r.arr t) ⟨r.cfg t, UTime.inf 0 r t⟩ ⟨r.cfg (t + 1), UTime.inf 0 r (t + 1)⟩ := by
  funext k
  change runEmbV M r (runTup M r t k) = _
  unfold runTup mkUTup
  by_cases h0 : k.1 = 0
  · simp [h0, runEmbV]
  · by_cases h1 : k.1 = 1
    · simp [h1, runEmbV]
    · by_cases hlt : k.1 < M.numRegs + 2
      · simp [h0, h1, hlt, runEmbV]
      · have hdst : (M.arrows[(r.arr t).1]).op.hasDstVal = true := hasDstVal_of_ge hlt
        cases hop : (M.arrows[(r.arr t).1]).op <;>
          simp [RegOp.hasDstVal, hop] at hdst
        · simp [h0, h1, hlt, RegOp.modReg, runEmbV]
        · simp [h0, h1, hlt, RegOp.modReg, runEmbV]

lemma runTup_injective (M : CounterMachine) (r : InfRun M) (t : ℕ) :
    Function.Injective (runTup M r t) := by
  have hcomp : Function.Injective (runEmbV M r ∘ runTup M r t) := by
    rw [runEmbV_comp_runTup]
    exact mkUTup_injective (UTimeNode.outEdge_ne (t := ⟨r.cfg t, UTime.inf 0 r t⟩) rfl)
      (r.valid t)
  exact Function.Injective.of_comp hcomp

/-- Record system encoding a single infinite run `r : InfRun M` on `ℕ ⊕ (Fin M.numRegs × RegVal)`. -/
def infRunRecordSystem (M : CounterMachine) (r : InfRun M) :
    RecordSystem M (ℕ ⊕ (Fin M.numRegs × RegVal)) where
  hasRec j tup :=
    ∃ (t : ℕ) (h : r.arr t = j),
      tup = fun k => runTup M r t (k.cast (congrArg (recArity M) h.symm))
  inj := by
    rintro j tup ⟨t, rfl, rfl⟩
    exact runTup_injective M r t

/-- Every `infRunRecordSystem M r` is compatible with `M`. -/
theorem compatible_infRunRecordSystem (M : CounterMachine) (r : InfRun M) :
    Compatible M (infRunRecordSystem M r) := by
  let emb : RecordEmb M (infRunRecordSystem M r) (universalRecordSystem M) :=
    { toEmbedding := ⟨runEmbV M r, runEmbV_injective M r⟩
      map_rec := by
        rintro j tup ⟨t, rfl, rfl⟩
        exact ⟨⟨r.cfg t, UTime.inf 0 r t⟩, ⟨r.cfg (t + 1), UTime.inf 0 r (t + 1)⟩, rfl,
          runEmbV_comp_runTup M r t⟩ }
  exact compatible_of_recordEmb emb (universalRecordSystem_compatible M)

/-- Cantor's theorem: `ℕ → Bool` is uncountable. -/
private lemma not_countable_nat_bool : ¬ Countable (ℕ → Bool) := by
  intro h
  obtain ⟨e, he⟩ := Countable.exists_injective_nat (ℕ → Bool)
  classical
  let diag : ℕ → Bool := fun n =>
    if hex : ∃ f : ℕ → Bool, e f = n then !(Classical.choose hex n) else false
  let n₀ := e diag
  have hex : ∃ f : ℕ → Bool, e f = n₀ := ⟨diag, rfl⟩
  have hchoose : Classical.choose hex = diag := he (Classical.choose_spec hex)
  have hval : diag n₀ = !diag n₀ := by
    conv_lhs => dsimp only [diag]
    simp only [hex, ↓reduceDIte, hchoose]
  cases h : diag n₀ <;> simp [h] at hval

/-- **Section 4.3 Obstruction**: If there are `2^{ℵ₀}` infinite runs with pairwise distinct
instruction streams, no countable compatible record system can embed all of their record systems. -/
theorem no_universal_recordSystem_of_runs (M : CounterMachine)
    (runs : (ℕ → Bool) → InfRun M)
    (hinj : Function.Injective (fun β => (runs β).arr)) :
    ¬ ∃ (U_V : Type) (_ : Countable U_V) (U : RecordSystem M U_V),
      Compatible M U ∧
      ∀ β : ℕ → Bool, Nonempty (RecordEmb M (infRunRecordSystem M (runs β)) U) := by
  rintro ⟨U_V, hCnt, U, hCompat, hall⟩
  let emb := fun β => Classical.choice (hall β)
  let startPt : (ℕ → Bool) → U_V := fun β => emb β (Sum.inl 0)
  have hstart_inj : Function.Injective startPt := by
    intro β₁ β₂ heq0
    have htime : ∀ t : ℕ, emb β₁ (Sum.inl t) = emb β₂ (Sum.inl t) := by
      intro t
      induction t with
      | zero => exact heq0
      | succ t ih =>
        have hrec₁ : U.hasRec ((runs β₁).arr t) (emb β₁ ∘ runTup M (runs β₁) t) :=
          (emb β₁).map_rec _ _ ⟨t, rfl, rfl⟩
        have hrec₂ : U.hasRec ((runs β₂).arr t) (emb β₂ ∘ runTup M (runs β₂) t) :=
          (emb β₂).map_rec _ _ ⟨t, rfl, rfl⟩
        have hsrc : (emb β₁ ∘ runTup M (runs β₁) t) (srcTimeIdx M ((runs β₁).arr t)) =
            (emb β₂ ∘ runTup M (runs β₂) t) (srcTimeIdx M ((runs β₂).arr t)) := by
          simp only [Function.comp_apply, runTup_srcTime]
          exact ih
        rcases hCompat.2.2.1 _ _ _ _ hrec₁ hrec₂ hsrc with ⟨hj, htup⟩
        have h1 := htup (dstTimeIdx M ((runs β₁).arr t))
        have hcast : (dstTimeIdx M ((runs β₁).arr t)).cast (congrArg (recArity M) hj) =
            dstTimeIdx M ((runs β₂).arr t) := by
          apply Fin.ext; rfl
        rw [hcast] at h1
        simpa only [Function.comp_apply, runTup_dstTime] using h1
    have harr : (runs β₁).arr = (runs β₂).arr := by
      funext t
      have hrec₁ : U.hasRec ((runs β₁).arr t) (emb β₁ ∘ runTup M (runs β₁) t) :=
        (emb β₁).map_rec _ _ ⟨t, rfl, rfl⟩
      have hrec₂ : U.hasRec ((runs β₂).arr t) (emb β₂ ∘ runTup M (runs β₂) t) :=
        (emb β₂).map_rec _ _ ⟨t, rfl, rfl⟩
      have hsrc : (emb β₁ ∘ runTup M (runs β₁) t) (srcTimeIdx M ((runs β₁).arr t)) =
          (emb β₂ ∘ runTup M (runs β₂) t) (srcTimeIdx M ((runs β₂).arr t)) := by
        simp only [Function.comp_apply, runTup_srcTime]
        exact htime t
      exact (hCompat.2.2.1 _ _ _ _ hrec₁ hrec₂ hsrc).1
    exact hinj harr
  exact not_countable_nat_bool (Function.Injective.countable hstart_inj)

end Obstruction

end CFree
