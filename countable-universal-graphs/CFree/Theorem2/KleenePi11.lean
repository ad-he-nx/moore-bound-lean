module
-- Adapted from Qiyuan (Alex) Gu’s CFree for Lean 4.35.0. See NOTICE.md and licenses/Apache-2.0.txt.

public import CFree.Defs
public import Mathlib.Computability.PartrecCode
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Tactic

@[expose] public section


/-!
# Section 5.3: Analytical Hierarchy `Π¹₁` and Kleene Normal Form

This module defines first-order Peano arithmetic with a function oracle `f : ℕ → ℕ`
(`ArithTerm`, `ArithFormula`), defines the class `IsPi11 : (ℕ → Prop) → Prop` of `Π¹₁`
index sets, and proves Kleene's normal form theorem:

`IsPi11 A ↔ ∃ T : ℕ → List ℕ → Bool, Computable (fun p : ℕ × List ℕ => T p.1 p.2) ∧`
`  (∀ e, IsNatTree fun s => T e s = true) ∧ (∀ e, A e ↔ IsWellFoundedTree fun s => T e s = true)`

(with the forward direction even producing a primitive recursive tree `T`).
-/

namespace CFree

/-! ### First-Order Arithmetic with a Function Oracle -/

/-- Terms in first-order Peano arithmetic with a unary function oracle `f : ℕ → ℕ`
and `k` free number variables. -/
inductive ArithTerm (k : ℕ) : Type
  | var (i : Fin k) : ArithTerm k
  | zero : ArithTerm k
  | one : ArithTerm k
  | add (t₁ t₂ : ArithTerm k) : ArithTerm k
  | mul (t₁ t₂ : ArithTerm k) : ArithTerm k
  | oracle (t : ArithTerm k) : ArithTerm k

/-- Evaluate an `ArithTerm k` given oracle `f : ℕ → ℕ` and variable assignment `env : Fin k → ℕ`. -/
def ArithTerm.eval {k : ℕ} (f : ℕ → ℕ) (env : Fin k → ℕ) : ArithTerm k → ℕ
  | .var i => env i
  | .zero => 0
  | .one => 1
  | .add t₁ t₂ => t₁.eval f env + t₂.eval f env
  | .mul t₁ t₂ => t₁.eval f env * t₂.eval f env
  | .oracle t => f (t.eval f env)

/-- First-order arithmetic formulas with a unary function oracle `f : ℕ → ℕ`
and `k` free number variables. -/
inductive ArithFormula : ℕ → Type
  | eq {k : ℕ} (t₁ t₂ : ArithTerm k) : ArithFormula k
  | lt {k : ℕ} (t₁ t₂ : ArithTerm k) : ArithFormula k
  | not {k : ℕ} (φ : ArithFormula k) : ArithFormula k
  | and {k : ℕ} (φ ψ : ArithFormula k) : ArithFormula k
  | or {k : ℕ} (φ ψ : ArithFormula k) : ArithFormula k
  | all {k : ℕ} (φ : ArithFormula (k + 1)) : ArithFormula k
  | ex {k : ℕ} (φ : ArithFormula (k + 1)) : ArithFormula k

/-- Evaluate an `ArithFormula k` in `(ℕ, 0, 1, +, *, f)`. -/
def ArithFormula.eval (f : ℕ → ℕ) : ∀ {k : ℕ}, (Fin k → ℕ) → ArithFormula k → Prop
  | _, env, .eq t₁ t₂ => t₁.eval f env = t₂.eval f env
  | _, env, .lt t₁ t₂ => t₁.eval f env < t₂.eval f env
  | _, env, .not φ => ¬ φ.eval f env
  | _, env, .and φ ψ => φ.eval f env ∧ ψ.eval f env
  | _, env, .or φ ψ => φ.eval f env ∨ ψ.eval f env
  | _, env, .all φ => ∀ x : ℕ, φ.eval f (Fin.cons x env)
  | _, env, .ex φ => ∃ x : ℕ, φ.eval f (Fin.cons x env)

/-- An index set `A : ℕ → Prop` belongs to `Π¹₁` if it is definable by a universal function
quantifier followed by an arithmetic formula. -/
def IsPi11 (A : ℕ → Prop) : Prop :=
  ∃ φ : ArithFormula 1, ∀ e : ℕ, A e ↔ ∀ f : ℕ → ℕ, φ.eval f ![e]

/-! ### Direction 1: Every `Π¹₁` Set Reduces to a Primitive Recursive Tree -/

/-- Negation normal form for `ArithFormula`. -/
inductive NNFFormula : ℕ → Type
  | eq {k : ℕ} (t₁ t₂ : ArithTerm k) : NNFFormula k
  | ne {k : ℕ} (t₁ t₂ : ArithTerm k) : NNFFormula k
  | lt {k : ℕ} (t₁ t₂ : ArithTerm k) : NNFFormula k
  | ge {k : ℕ} (t₁ t₂ : ArithTerm k) : NNFFormula k
  | and {k : ℕ} (φ ψ : NNFFormula k) : NNFFormula k
  | or {k : ℕ} (φ ψ : NNFFormula k) : NNFFormula k
  | all {k : ℕ} (φ : NNFFormula (k + 1)) : NNFFormula k
  | ex {k : ℕ} (φ : NNFFormula (k + 1)) : NNFFormula k

def NNFFormula.eval (f : ℕ → ℕ) : ∀ {k : ℕ}, (Fin k → ℕ) → NNFFormula k → Prop
  | _, env, .eq t₁ t₂ => t₁.eval f env = t₂.eval f env
  | _, env, .ne t₁ t₂ => t₁.eval f env ≠ t₂.eval f env
  | _, env, .lt t₁ t₂ => t₁.eval f env < t₂.eval f env
  | _, env, .ge t₁ t₂ => t₂.eval f env ≤ t₁.eval f env
  | _, env, .and φ ψ => φ.eval f env ∧ ψ.eval f env
  | _, env, .or φ ψ => φ.eval f env ∨ ψ.eval f env
  | _, env, .all φ => ∀ x : ℕ, φ.eval f (Fin.cons x env)
  | _, env, .ex φ => ∃ x : ℕ, φ.eval f (Fin.cons x env)

/-- Convert an `ArithFormula k` (with sign `neg : Bool`) into NNF. -/
def ArithFormula.toNNF : ∀ {k : ℕ}, Bool → ArithFormula k → NNFFormula k
  | _, false, .eq t₁ t₂ => .eq t₁ t₂
  | _, true, .eq t₁ t₂ => .ne t₁ t₂
  | _, false, .lt t₁ t₂ => .lt t₁ t₂
  | _, true, .lt t₁ t₂ => .ge t₁ t₂
  | _, b, .not φ => φ.toNNF (!b)
  | _, false, .and φ ψ => .and (φ.toNNF false) (ψ.toNNF false)
  | _, true, .and φ ψ => .or (φ.toNNF true) (ψ.toNNF true)
  | _, false, .or φ ψ => .or (φ.toNNF false) (ψ.toNNF false)
  | _, true, .or φ ψ => .and (φ.toNNF true) (ψ.toNNF true)
  | _, false, .all φ => .all (φ.toNNF false)
  | _, true, .all φ => .ex (φ.toNNF true)
  | _, false, .ex φ => .ex (φ.toNNF false)
  | _, true, .ex φ => .all (φ.toNNF true)

lemma ArithFormula.eval_toNNF (f : ℕ → ℕ) :
    ∀ {k : ℕ} (b : Bool) (φ : ArithFormula k) (env : Fin k → ℕ),
      (φ.toNNF b).eval f env ↔ (if b then ¬ φ.eval f env else φ.eval f env) := by
  intro k b φ
  induction φ generalizing b with
  | eq t₁ t₂ => intro env; cases b <;> simp [toNNF, NNFFormula.eval, ArithFormula.eval]
  | lt t₁ t₂ => intro env; cases b <;> simp [toNNF, NNFFormula.eval, ArithFormula.eval]
  | not φ ih =>
    intro env
    cases b <;> simp [toNNF, ih, ArithFormula.eval]
  | and φ ψ ih₁ ih₂ =>
    intro env
    cases b <;> simp only [toNNF, NNFFormula.eval, ArithFormula.eval, ih₁, ih₂, Bool.false_eq_true,
      ↓reduceIte] <;> tauto
  | or φ ψ ih₁ ih₂ =>
    intro env
    cases b <;> simp only [toNNF, NNFFormula.eval, ArithFormula.eval, ih₁, ih₂, Bool.false_eq_true,
      ↓reduceIte] <;> tauto
  | all φ ih =>
    intro env
    cases b <;> simp [toNNF, NNFFormula.eval, ArithFormula.eval, ih]
  | ex φ ih =>
    intro env
    cases b <;> simp [toNNF, NNFFormula.eval, ArithFormula.eval, ih]

/-! #### Prefix Slicing Combinators (Primitive Recursive) -/

/-- Prefix of length `d` of `g : ℕ → ℕ`. -/
def pref (g : ℕ → ℕ) (d : ℕ) : List ℕ :=
  List.ofFn fun i : Fin d => g i.1

@[simp]
lemma pref_length (g : ℕ → ℕ) (d : ℕ) : (pref g d).length = d := by
  simp [pref]

lemma pref_getElem? (g : ℕ → ℕ) (d n : ℕ) :
    (pref g d)[n]? = if n < d then some (g n) else none := by
  by_cases h : n < d
  · rw [if_pos h, List.getElem?_eq_getElem (by simp [h])]
    simp [pref]
  · rw [if_neg h, List.getElem?_eq_none (by simp; omega)]

lemma pref_prefix_mono (g : ℕ → ℕ) {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) : pref g d₁ <+: pref g d₂ := by
  refine ⟨List.ofFn fun i : Fin (d₂ - d₁) => g (d₁ + i.1), ?_⟩
  apply List.ext_getElem
  · simp [pref]; omega
  · intro i h1 h2
    simp only [pref, List.getElem_ofFn]
    by_cases hi : i < d₁
    · rw [List.getElem_append_left (by simp [hi])]; simp
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_ofFn, List.getElem_ofFn]
      congr 1; omega

/-- Even-indexed elements of `l`. -/
def listEvens (l : List ℕ) : List ℕ :=
  (List.range ((l.length + 1) / 2)).map fun j => l.getD (2 * j) 0

/-- Odd-indexed elements of `l`. -/
def listOdds (l : List ℕ) : List ℕ :=
  (List.range (l.length / 2)).map fun j => l.getD (2 * j + 1) 0

/-- Elements of `l` at indices `Nat.pair x 0, Nat.pair x 1, ...` strictly below `l.length`. -/
def listSlicePair (x : ℕ) (l : List ℕ) : List ℕ :=
  ((List.range l.length).flatMap fun j => if Nat.pair x j < l.length then [j] else []).map
    fun j => l.getD (Nat.pair x j) 0

lemma pair_strictMono_right (x : ℕ) {j k : ℕ} (h : j < k) : Nat.pair x j < Nat.pair x k := by
  unfold Nat.pair
  split_ifs with h1 h2 h2
  · nlinarith
  · omega
  · nlinarith
  · omega

lemma le_pair_right (x j : ℕ) : j ≤ Nat.pair x j := by
  unfold Nat.pair
  split_ifs with h1
  · nlinarith
  · nlinarith

lemma listEvens_pref (g : ℕ → ℕ) (d : ℕ) :
    listEvens (pref g d) = pref (fun n => g (2 * n)) ((d + 1) / 2) := by
  apply List.ext_getElem
  · simp [listEvens, pref]
  · intro i h1 h2
    have hlt : 2 * i < d := by simp [listEvens] at h1; omega
    simp only [listEvens, List.getElem_map, List.getElem_range, pref_length]
    rw [List.getD_eq_getElem?_getD, pref_getElem?, if_pos hlt]
    simp [pref]

lemma listOdds_pref (g : ℕ → ℕ) (d : ℕ) :
    listOdds (pref g d) = pref (fun n => g (2 * n + 1)) (d / 2) := by
  apply List.ext_getElem
  · simp [listOdds, pref]
  · intro i h1 h2
    have hlt : 2 * i + 1 < d := by simp [listOdds] at h1; omega
    simp only [listOdds, List.getElem_map, List.getElem_range, pref_length]
    rw [List.getD_eq_getElem?_getD, pref_getElem?, if_pos hlt]
    simp [pref]

lemma flatMap_filter_eq_filter {α : Type*} (l : List α) (p : α → Bool) :
    (l.flatMap fun x => if p x = true then [x] else []) = l.filter p := by
  induction l with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.flatMap_cons, List.filter_cons]
    cases hp : p a <;> simp [ih]

lemma filter_range_pair_eq_range (x d : ℕ) :
    ∃ m : ℕ, ((List.range d).flatMap fun j => if Nat.pair x j < d then [j] else []) = List.range m ∧
      ∀ j, j < m ↔ Nat.pair x j < d := by
  have hconv : ((List.range d).flatMap fun j => if Nat.pair x j < d then [j] else []) =
      (List.range d).filter fun j => decide (Nat.pair x j < d) := by
    rw [← flatMap_filter_eq_filter]
    congr 1; funext j; simp
  rw [hconv]
  have hdown : ∀ j k, j < k → Nat.pair x k < d → Nat.pair x j < d :=
    fun j k hjk hk => lt_trans (pair_strictMono_right x hjk) hk
  have hfilter : ∀ (n : ℕ) (p : ℕ → Bool), (∀ a b, a < b → p b = true → p a = true) →
      ∃ k ≤ n, (List.range n).filter p = List.range k ∧
        ∀ j < n, j < k ↔ p j = true := by
    intro n p hp
    induction n with
    | zero => exact ⟨0, le_refl 0, by simp, fun j hj => by omega⟩
    | succ n ih =>
      obtain ⟨k, hkn, heq, hiff⟩ := ih
      rw [List.range_succ, List.filter_append, heq]
      by_cases hpn : p n = true
      · have hkn_eq : k = n := by
          by_contra hne
          have hklt : k < n := by omega
          have hpk : p k = true := hp k n hklt hpn
          exact (lt_irrefl k) ((hiff k hklt).mpr hpk)
        subst hkn_eq
        refine ⟨k + 1, le_refl _, ?_, fun j hj => ?_⟩
        · rw [List.range_succ]; simp [hpn]
        · by_cases hjk : j < k
          · simp [hjk, hp j k hjk hpn, show j < k + 1 by omega]
          · have hjeq : j = k := by omega
            subst hjeq; simp [hpn]
      · refine ⟨k, by omega, ?_, fun j hj => ?_⟩
        · simp [hpn]
        · by_cases hjn : j < n
          · exact hiff j hjn
          · have hjeq : j = n := by omega
            subst hjeq
            have hnk : ¬ j < k := by omega
            simp [hnk, hpn]
  obtain ⟨k, hkd, heq, hiff⟩ := hfilter d (fun j => decide (Nat.pair x j < d))
    (fun a b hab hb => decide_eq_true (hdown a b hab (of_decide_eq_true hb)))
  refine ⟨k, heq, fun j => ?_⟩
  by_cases hjd : j < d
  · simpa [decide_eq_true_eq] using hiff j hjd
  · constructor
    · intro hjk; omega
    · intro hlt; exact False.elim (hjd (lt_of_le_of_lt (le_pair_right x j) hlt))

lemma listSlicePair_pref (x : ℕ) (g : ℕ → ℕ) (d : ℕ) :
    ∃ m : ℕ, listSlicePair x (pref g d) = pref (fun j => g (Nat.pair x j)) m ∧
      ∀ j, j < m ↔ Nat.pair x j < d := by
  obtain ⟨m, heq, hiff⟩ := filter_range_pair_eq_range x d
  refine ⟨m, ?_, hiff⟩
  unfold listSlicePair
  rw [pref_length, heq]
  apply List.ext_getElem
  · simp [pref]
  · intro i h1 h2
    have hlt : Nat.pair x i < d := (hiff i).mp (by simpa [pref] using h2)
    simp only [List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem?_getD, pref_getElem?, if_pos hlt]
    simp [pref]

lemma listEvens_prefix_mono {l₁ l₂ : List ℕ} (h : l₁ <+: l₂) :
    listEvens l₁ <+: listEvens l₂ := by
  rcases h with ⟨t, rfl⟩
  refine ⟨(List.range ((l₁.length + t.length + 1) / 2 - (l₁.length + 1) / 2)).map
    fun j => (l₁ ++ t).getD (2 * ((l₁.length + 1) / 2 + j)) 0, ?_⟩
  apply List.ext_getElem
  · simp [listEvens]; omega
  · intro i h1 h2
    simp only [listEvens, List.length_map, List.length_range, List.length_append] at h1 h2
    by_cases hi : i < (l₁.length + 1) / 2
    · rw [List.getElem_append_left (by simp [listEvens, hi])]
      simp only [listEvens, List.getElem_map, List.getElem_range]
      have h2i : 2 * i < l₁.length := by omega
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem h2i, List.getElem?_eq_getElem (by simp; omega),
          List.getElem_append_left h2i]
    · rw [List.getElem_append_right (by simp [listEvens]; omega)]
      simp only [listEvens, List.length_map, List.length_range, List.getElem_map, List.getElem_range]
      congr 1; omega

lemma listOdds_prefix_mono {l₁ l₂ : List ℕ} (h : l₁ <+: l₂) :
    listOdds l₁ <+: listOdds l₂ := by
  rcases h with ⟨t, rfl⟩
  refine ⟨(List.range ((l₁.length + t.length) / 2 - l₁.length / 2)).map
    fun j => (l₁ ++ t).getD (2 * (l₁.length / 2 + j) + 1) 0, ?_⟩
  apply List.ext_getElem
  · simp [listOdds]; omega
  · intro i h1 h2
    simp only [listOdds, List.length_map, List.length_range, List.length_append] at h1 h2
    by_cases hi : i < l₁.length / 2
    · rw [List.getElem_append_left (by simp [listOdds, hi])]
      simp only [listOdds, List.getElem_map, List.getElem_range]
      have h2i : 2 * i + 1 < l₁.length := by omega
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem h2i, List.getElem?_eq_getElem (by simp; omega),
          List.getElem_append_left h2i]
    · rw [List.getElem_append_right (by simp [listOdds]; omega)]
      simp only [listOdds, List.length_map, List.length_range, List.getElem_map, List.getElem_range]
      congr 1; omega

lemma listSlicePair_prefix_mono (x : ℕ) {l₁ l₂ : List ℕ} (h : l₁ <+: l₂) :
    listSlicePair x l₁ <+: listSlicePair x l₂ := by
  rcases h with ⟨t, rfl⟩
  obtain ⟨m₁, heq₁, hiff₁⟩ := filter_range_pair_eq_range x l₁.length
  obtain ⟨m₂, heq₂, hiff₂⟩ := filter_range_pair_eq_range x (l₁ ++ t).length
  have hm : m₁ ≤ m₂ := by
    by_contra hgt
    have hm₂lt : m₂ < m₁ := by omega
    have hlt₁ : Nat.pair x m₂ < l₁.length := (hiff₁ m₂).mp hm₂lt
    have hlt₂ : Nat.pair x m₂ < (l₁ ++ t).length := by simp; omega
    exact lt_irrefl m₂ ((hiff₂ m₂).mpr hlt₂)
  unfold listSlicePair
  rw [heq₁, heq₂]
  refine ⟨(List.range (m₂ - m₁)).map fun j => (l₁ ++ t).getD (Nat.pair x (m₁ + j)) 0, ?_⟩
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    by_cases hi : i < m₁
    · rw [List.getElem_append_left (by simp [hi])]
      simp only [List.getElem_map, List.getElem_range]
      have hp : Nat.pair x i < l₁.length := (hiff₁ i).mp hi
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hp, List.getElem?_eq_getElem (by simp; omega),
          List.getElem_append_left hp]
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_range]
      congr 1
      have hge : m₁ ≤ i := by omega
      have h1' : m₁ + (i - m₁) = i := by omega
      rw [h1']

/-! #### Bounded-Query Oracle Prefix Checks -/

/-- Partial evaluation of `ArithTerm k` against a finite oracle prefix `σf`. -/
def ArithTerm.evalPrefix {k : ℕ} (σf : List ℕ) (env : List ℕ) : ArithTerm k → Option ℕ
  | .var i => some (env.getD i.1 0)
  | .zero => some 0
  | .one => some 1
  | .add t₁ t₂ => (t₁.evalPrefix σf env).bind fun a => (t₂.evalPrefix σf env).map fun b => a + b
  | .mul t₁ t₂ => (t₁.evalPrefix σf env).bind fun a => (t₂.evalPrefix σf env).map fun b => a * b
  | .oracle t => (t.evalPrefix σf env).bind fun a => σf[a]?

lemma ArithTerm.evalPrefix_mono {k : ℕ} (t : ArithTerm k) {σ₁ σ₂ : List ℕ} (h : σ₁ <+: σ₂)
    (env : List ℕ) {v : ℕ} (he : t.evalPrefix σ₁ env = some v) :
    t.evalPrefix σ₂ env = some v := by
  induction t generalizing v with
  | var i => exact he
  | zero => exact he
  | one => exact he
  | add t₁ t₂ ih₁ ih₂ =>
    simp only [evalPrefix, Option.bind_eq_some_iff, Option.map_eq_some_iff] at he ⊢
    rcases he with ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, ih₁ ha, b, ih₂ hb, rfl⟩
  | mul t₁ t₂ ih₁ ih₂ =>
    simp only [evalPrefix, Option.bind_eq_some_iff, Option.map_eq_some_iff] at he ⊢
    rcases he with ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, ih₁ ha, b, ih₂ hb, rfl⟩
  | oracle t ih =>
    simp only [evalPrefix, Option.bind_eq_some_iff] at he ⊢
    rcases he with ⟨a, ha, hget⟩
    refine ⟨a, ih ha, ?_⟩
    rcases h with ⟨rest, rfl⟩
    have hlt : a < σ₁.length := by
      by_contra hge
      rw [List.getElem?_eq_none (by omega)] at hget
      cases hget
    rw [List.getElem?_eq_getElem hlt] at hget
    rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_append_left hlt]
    exact hget

lemma ArithTerm.evalPrefix_sound {k : ℕ} (t : ArithTerm k) (f : ℕ → ℕ) (d : ℕ)
    (env : Fin k → ℕ) {v : ℕ} (he : t.evalPrefix (pref f d) (List.ofFn env) = some v) :
    v = t.eval f env := by
  induction t generalizing v with
  | var i =>
    simp only [evalPrefix, Option.some.injEq] at he
    rw [← he, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp)]
    simp [eval]
  | zero => simp [evalPrefix, eval] at he ⊢; exact he.symm
  | one => simp [evalPrefix, eval] at he ⊢; exact he.symm
  | add t₁ t₂ ih₁ ih₂ =>
    simp only [evalPrefix, Option.bind_eq_some_iff, Option.map_eq_some_iff] at he
    rcases he with ⟨a, ha, b, hb, rfl⟩
    simp [eval, ih₁ ha, ih₂ hb]
  | mul t₁ t₂ ih₁ ih₂ =>
    simp only [evalPrefix, Option.bind_eq_some_iff, Option.map_eq_some_iff] at he
    rcases he with ⟨a, ha, b, hb, rfl⟩
    simp [eval, ih₁ ha, ih₂ hb]
  | oracle t ih =>
    simp only [evalPrefix, Option.bind_eq_some_iff] at he
    rcases he with ⟨a, ha, hget⟩
    rw [pref_getElem?] at hget
    split_ifs at hget with hlt
    · rw [← Option.some.inj hget, ih ha]; rfl

lemma ArithTerm.evalPrefix_complete {k : ℕ} (t : ArithTerm k) (f : ℕ → ℕ) (env : Fin k → ℕ) :
    ∃ d : ℕ, t.evalPrefix (pref f d) (List.ofFn env) = some (t.eval f env) := by
  induction t with
  | var i =>
    refine ⟨0, ?_⟩
    simp only [evalPrefix, Option.some.injEq, eval]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp)]
    simp
  | zero => exact ⟨0, rfl⟩
  | one => exact ⟨0, rfl⟩
  | add t₁ t₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨d₁, hd₁⟩
    rcases ih₂ with ⟨d₂, hd₂⟩
    refine ⟨max d₁ d₂, ?_⟩
    simp only [evalPrefix, Option.bind_eq_some_iff, Option.map_eq_some_iff, eval]
    exact ⟨_, t₁.evalPrefix_mono (pref_prefix_mono f (le_max_left _ _)) _ hd₁,
           _, t₂.evalPrefix_mono (pref_prefix_mono f (le_max_right _ _)) _ hd₂, rfl⟩
  | mul t₁ t₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨d₁, hd₁⟩
    rcases ih₂ with ⟨d₂, hd₂⟩
    refine ⟨max d₁ d₂, ?_⟩
    simp only [evalPrefix, Option.bind_eq_some_iff, Option.map_eq_some_iff, eval]
    exact ⟨_, t₁.evalPrefix_mono (pref_prefix_mono f (le_max_left _ _)) _ hd₁,
           _, t₂.evalPrefix_mono (pref_prefix_mono f (le_max_right _ _)) _ hd₂, rfl⟩
  | oracle t ih =>
    rcases ih with ⟨d, hd⟩
    let D := max d (t.eval f env + 1)
    refine ⟨D, ?_⟩
    simp only [evalPrefix, Option.bind_eq_some_iff, eval]
    refine ⟨t.eval f env, t.evalPrefix_mono (pref_prefix_mono f (le_max_left _ _)) _ hd, ?_⟩
    rw [pref_getElem?, if_pos (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))]

/-- Comparison kind for atomic checks. -/
inductive CmpKind where
  | eq | ne | lt | ge

def CmpKind.eval : CmpKind → ℕ → ℕ → Bool
  | .eq, a, b => decide (a = b)
  | .ne, a, b => decide (a ≠ b)
  | .lt, a, b => decide (a < b)
  | .ge, a, b => decide (b ≤ a)

/-- Structured Skolemized oracle check produced from an `NNFFormula`. -/
inductive OracleCheck : ℕ → Type
  | atom {k : ℕ} (cmp : CmpKind) (t₁ t₂ : ArithTerm k) : OracleCheck k
  | conj {k : ℕ} (c₁ c₂ : OracleCheck k) : OracleCheck k
  | disj {k : ℕ} (c₁ c₂ : OracleCheck k) : OracleCheck k
  | ex {k : ℕ} (c : OracleCheck (k + 1)) : OracleCheck k
  | all {k : ℕ} (c : OracleCheck (k + 1)) : OracleCheck k

/-- Total evaluation of an `OracleCheck` given full oracles `(f, h)`. -/
def OracleCheck.evalTotal (f : ℕ → ℕ) :
    ∀ {k : ℕ}, (ℕ → ℕ) → (Fin k → ℕ) → ℕ → OracleCheck k → Bool
  | _, _, env, _, .atom cmp t₁ t₂ => cmp.eval (t₁.eval f env) (t₂.eval f env)
  | _, h, env, i, .conj c₁ c₂ =>
      if i % 2 = 0 then c₁.evalTotal f (fun j => h (2 * j)) env (i / 2)
      else c₂.evalTotal f (fun j => h (2 * j + 1)) env (i / 2)
  | _, h, env, i, .disj c₁ c₂ =>
      if h 0 = 0 then c₁.evalTotal f (fun j => h (j + 1)) env i
      else c₂.evalTotal f (fun j => h (j + 1)) env i
  | _, h, env, i, .ex c =>
      c.evalTotal f (fun j => h (j + 1)) (Fin.cons (h 0) env) i
  | _, h, env, i, .all c =>
      let p := Nat.unpair i
      c.evalTotal f (fun j => h (Nat.pair p.1 j)) (Fin.cons p.1 env) p.2

/-- Partial-prefix evaluation of an `OracleCheck` given finite prefixes `(σf, σh)`. -/
def OracleCheck.evalPrefix :
    ∀ {k : ℕ}, List ℕ → List ℕ → List ℕ → ℕ → OracleCheck k → Option Bool
  | _, σf, _, env, _, .atom cmp t₁ t₂ =>
      (t₁.evalPrefix σf env).bind fun a => (t₂.evalPrefix σf env).map fun b => cmp.eval a b
  | _, σf, σh, env, i, .conj c₁ c₂ =>
      if i % 2 = 0 then c₁.evalPrefix σf (listEvens σh) env (i / 2)
      else c₂.evalPrefix σf (listOdds σh) env (i / 2)
  | _, σf, σh, env, i, .disj c₁ c₂ =>
      match σh with
      | [] => none
      | b :: tail =>
        if b = 0 then c₁.evalPrefix σf tail env i
        else c₂.evalPrefix σf tail env i
  | _, σf, σh, env, i, .ex c =>
      match σh with
      | [] => none
      | x :: tail => c.evalPrefix σf tail (x :: env) i
  | _, σf, σh, env, i, .all c =>
      let p := Nat.unpair i
      c.evalPrefix σf (listSlicePair p.1 σh) (p.1 :: env) p.2

lemma OracleCheck.evalPrefix_mono {k : ℕ} (c : OracleCheck k) :
    ∀ {σf₁ σf₂ σh₁ σh₂ : List ℕ} (env : List ℕ) (i : ℕ) {b : Bool},
      σf₁ <+: σf₂ → σh₁ <+: σh₂ →
      c.evalPrefix σf₁ σh₁ env i = some b →
      c.evalPrefix σf₂ σh₂ env i = some b := by
  induction c with
  | atom cmp t₁ t₂ =>
    intro σf₁ σf₂ _ _ env i b hf _ he
    simp only [evalPrefix, Option.bind_eq_some_iff, Option.map_eq_some_iff] at he ⊢
    rcases he with ⟨v₁, hv₁, v₂, hv₂, rfl⟩
    exact ⟨v₁, t₁.evalPrefix_mono hf env hv₁, v₂, t₂.evalPrefix_mono hf env hv₂, rfl⟩
  | conj c₁ c₂ ih₁ ih₂ =>
    intro σf₁ σf₂ σh₁ σh₂ env i b hf hh he
    dsimp only [evalPrefix] at he ⊢
    split_ifs at he ⊢
    · exact ih₁ env (i / 2) hf (listEvens_prefix_mono hh) he
    · exact ih₂ env (i / 2) hf (listOdds_prefix_mono hh) he
  | disj c₁ c₂ ih₁ ih₂ =>
    intro σf₁ σf₂ σh₁ σh₂ env i b hf hh he
    cases σh₁ with
    | nil => simp [evalPrefix] at he
    | cons a t₁ =>
      rcases hh with ⟨rest, rfl⟩
      simp only [List.cons_append, evalPrefix] at he ⊢
      split_ifs at he ⊢
      · exact ih₁ env i hf ⟨rest, rfl⟩ he
      · exact ih₂ env i hf ⟨rest, rfl⟩ he
  | ex c ih =>
    intro σf₁ σf₂ σh₁ σh₂ env i b hf hh he
    cases σh₁ with
    | nil => simp [evalPrefix] at he
    | cons x t₁ =>
      rcases hh with ⟨rest, rfl⟩
      simp only [List.cons_append, evalPrefix] at he ⊢
      exact ih (x :: env) i hf ⟨rest, rfl⟩ he
  | all c ih =>
    intro σf₁ σf₂ σh₁ σh₂ env i b hf hh he
    dsimp only [evalPrefix] at he ⊢
    exact ih ((Nat.unpair i).1 :: env) (Nat.unpair i).2 hf
      (listSlicePair_prefix_mono (Nat.unpair i).1 hh) he

lemma list_ofFn_cons {k : ℕ} (x : ℕ) (env : Fin k → ℕ) :
    List.ofFn (Fin.cons x env) = x :: List.ofFn env := by
  simp [List.ofFn_succ]

lemma OracleCheck.evalPrefix_sound {k : ℕ} (c : OracleCheck k) :
    ∀ (f h : ℕ → ℕ) (df dh : ℕ) (env : Fin k → ℕ) (i : ℕ) {b : Bool},
      c.evalPrefix (pref f df) (pref h dh) (List.ofFn env) i = some b →
      b = c.evalTotal f h env i := by
  induction c with
  | atom cmp t₁ t₂ =>
    intro f h df dh env i b he
    simp only [evalPrefix, Option.bind_eq_some_iff, Option.map_eq_some_iff] at he
    rcases he with ⟨v₁, hv₁, v₂, hv₂, rfl⟩
    simp [evalTotal, t₁.evalPrefix_sound f df env hv₁, t₂.evalPrefix_sound f df env hv₂]
  | conj c₁ c₂ ih₁ ih₂ =>
    intro f h df dh env i b he
    dsimp only [evalPrefix] at he
    dsimp only [evalTotal]
    split_ifs at he ⊢
    · rw [listEvens_pref] at he; exact ih₁ _ _ _ _ _ _ he
    · rw [listOdds_pref] at he; exact ih₂ _ _ _ _ _ _ he
  | disj c₁ c₂ ih₁ ih₂ =>
    intro f h df dh env i b he
    cases dh with
    | zero => simp [pref, evalPrefix] at he
    | succ dh' =>
      have hp : pref h (dh' + 1) = h 0 :: pref (fun j => h (j + 1)) dh' := by
        simp [pref, List.ofFn_succ]
      rw [hp] at he
      dsimp only [evalPrefix] at he
      dsimp only [evalTotal]
      split_ifs at he ⊢
      · exact ih₁ _ _ _ _ _ _ he
      · exact ih₂ _ _ _ _ _ _ he
  | ex c ih =>
    intro f h df dh env i b he
    cases dh with
    | zero => simp [pref, evalPrefix] at he
    | succ dh' =>
      have hp : pref h (dh' + 1) = h 0 :: pref (fun j => h (j + 1)) dh' := by
        simp [pref, List.ofFn_succ]
      rw [hp] at he
      dsimp only [evalPrefix] at he
      rw [← list_ofFn_cons] at he
      exact ih f (fun j => h (j + 1)) df dh' (Fin.cons (h 0) env) i he
  | all c ih =>
    intro f h df dh env i b he
    dsimp only [evalPrefix] at he
    obtain ⟨m, hslice, _⟩ := listSlicePair_pref (Nat.unpair i).1 h dh
    rw [hslice, ← list_ofFn_cons] at he
    exact ih f (fun j => h (Nat.pair (Nat.unpair i).1 j)) df m
      (Fin.cons (Nat.unpair i).1 env) (Nat.unpair i).2 he

lemma OracleCheck.evalPrefix_complete {k : ℕ} (c : OracleCheck k) :
    ∀ (f h : ℕ → ℕ) (env : Fin k → ℕ) (i : ℕ),
      ∃ df dh : ℕ, c.evalPrefix (pref f df) (pref h dh) (List.ofFn env) i =
        some (c.evalTotal f h env i) := by
  induction c with
  | atom cmp t₁ t₂ =>
    intro f h env i
    obtain ⟨d₁, hd₁⟩ := t₁.evalPrefix_complete f env
    obtain ⟨d₂, hd₂⟩ := t₂.evalPrefix_complete f env
    refine ⟨max d₁ d₂, 0, ?_⟩
    simp only [evalPrefix, Option.bind_eq_some_iff, Option.map_eq_some_iff, evalTotal]
    exact ⟨_, t₁.evalPrefix_mono (pref_prefix_mono f (le_max_left _ _)) _ hd₁,
           _, t₂.evalPrefix_mono (pref_prefix_mono f (le_max_right _ _)) _ hd₂, rfl⟩
  | conj c₁ c₂ ih₁ ih₂ =>
    intro f h env i
    dsimp only [evalTotal]
    split_ifs with heven
    · obtain ⟨df, dh, hd⟩ := ih₁ f (fun j => h (2 * j)) env (i / 2)
      refine ⟨df, 2 * dh, ?_⟩
      dsimp only [evalPrefix]
      rw [if_pos heven, listEvens_pref]
      have hlen : (2 * dh + 1) / 2 = dh := by omega
      rwa [hlen]
    · obtain ⟨df, dh, hd⟩ := ih₂ f (fun j => h (2 * j + 1)) env (i / 2)
      refine ⟨df, 2 * dh, ?_⟩
      dsimp only [evalPrefix]
      rw [if_neg heven, listOdds_pref]
      have hlen : 2 * dh / 2 = dh := by omega
      rwa [hlen]
  | disj c₁ c₂ ih₁ ih₂ =>
    intro f h env i
    dsimp only [evalTotal]
    split_ifs with h0
    · obtain ⟨df, dh, hd⟩ := ih₁ f (fun j => h (j + 1)) env i
      refine ⟨df, dh + 1, ?_⟩
      have hp : pref h (dh + 1) = h 0 :: pref (fun j => h (j + 1)) dh := by
        simp [pref, List.ofFn_succ]
      rw [hp]; dsimp only [evalPrefix]; rw [if_pos h0]; exact hd
    · obtain ⟨df, dh, hd⟩ := ih₂ f (fun j => h (j + 1)) env i
      refine ⟨df, dh + 1, ?_⟩
      have hp : pref h (dh + 1) = h 0 :: pref (fun j => h (j + 1)) dh := by
        simp [pref, List.ofFn_succ]
      rw [hp]; dsimp only [evalPrefix]; rw [if_neg h0]; exact hd
  | ex c ih =>
    intro f h env i
    obtain ⟨df, dh, hd⟩ := ih f (fun j => h (j + 1)) (Fin.cons (h 0) env) i
    refine ⟨df, dh + 1, ?_⟩
    have hp : pref h (dh + 1) = h 0 :: pref (fun j => h (j + 1)) dh := by
      simp [pref, List.ofFn_succ]
    rw [hp]; dsimp only [evalPrefix]; rw [← list_ofFn_cons]; exact hd
  | all c ih =>
    intro f h env i
    let p := Nat.unpair i
    obtain ⟨df, dh, hd⟩ := ih f (fun j => h (Nat.pair p.1 j)) (Fin.cons p.1 env) p.2
    let D := Nat.pair p.1 dh + 1
    obtain ⟨m, hslice, hiff⟩ := listSlicePair_pref p.1 h D
    have hle : dh ≤ m := by
      by_contra hlt
      have hm : m < dh := by omega
      have hpair : Nat.pair p.1 m < Nat.pair p.1 dh := pair_strictMono_right p.1 hm
      exact lt_irrefl m ((hiff m).mpr (by omega))
    refine ⟨df, D, ?_⟩
    dsimp only [evalPrefix]
    rw [hslice, ← list_ofFn_cons]
    exact c.evalPrefix_mono (List.ofFn (Fin.cons p.1 env)) p.2 (List.prefix_refl _)
      (pref_prefix_mono _ hle) hd

/-- Structural Skolemization from `NNFFormula k` to `OracleCheck k`. -/
def NNFFormula.skolemize : ∀ {k : ℕ}, NNFFormula k → OracleCheck k
  | _, .eq t₁ t₂ => .atom .eq t₁ t₂
  | _, .ne t₁ t₂ => .atom .ne t₁ t₂
  | _, .lt t₁ t₂ => .atom .lt t₁ t₂
  | _, .ge t₁ t₂ => .atom .ge t₁ t₂
  | _, .and φ ψ => .conj φ.skolemize ψ.skolemize
  | _, .or φ ψ => .disj φ.skolemize ψ.skolemize
  | _, .ex φ => .ex φ.skolemize
  | _, .all φ => .all φ.skolemize

theorem NNFFormula.eval_iff_skolemize (f : ℕ → ℕ) :
    ∀ {k : ℕ} (φ : NNFFormula k) (env : Fin k → ℕ),
      φ.eval f env ↔ ∃ h : ℕ → ℕ, ∀ i : ℕ, φ.skolemize.evalTotal f h env i = true := by
  intro k φ
  induction φ with
  | eq t₁ t₂ =>
    intro env
    simp [eval, skolemize, OracleCheck.evalTotal, CmpKind.eval]
  | ne t₁ t₂ =>
    intro env
    simp [eval, skolemize, OracleCheck.evalTotal, CmpKind.eval]
  | lt t₁ t₂ =>
    intro env
    simp [eval, skolemize, OracleCheck.evalTotal, CmpKind.eval]
  | ge t₁ t₂ =>
    intro env
    simp [eval, skolemize, OracleCheck.evalTotal, CmpKind.eval]
  | and φ ψ ih₁ ih₂ =>
    intro env
    rw [eval, ih₁, ih₂]
    constructor
    · rintro ⟨⟨h₁, hh₁⟩, ⟨h₂, hh₂⟩⟩
      let h : ℕ → ℕ := fun n => if n % 2 = 0 then h₁ (n / 2) else h₂ (n / 2)
      refine ⟨h, fun i => ?_⟩
      dsimp only [skolemize, OracleCheck.evalTotal]
      split_ifs with hi
      · have h1 : (fun j => h (2 * j)) = h₁ := funext fun j => by simp [h]
        rw [h1]; exact hh₁ (i / 2)
      · have h2 : (fun j => h (2 * j + 1)) = h₂ := funext fun j => by
          have hodd : (2 * j + 1) % 2 ≠ 0 := by omega
          have hdiv : (2 * j + 1) / 2 = j := by omega
          simp [h, hodd, hdiv]
        rw [h2]; exact hh₂ (i / 2)
    · rintro ⟨h, hh⟩
      refine ⟨⟨fun j => h (2 * j), fun i => ?_⟩, ⟨fun j => h (2 * j + 1), fun i => ?_⟩⟩
      · have := hh (2 * i)
        simpa [skolemize, OracleCheck.evalTotal] using this
      · have := hh (2 * i + 1)
        have hodd : (2 * i + 1) % 2 ≠ 0 := by omega
        have hdiv : (2 * i + 1) / 2 = i := by omega
        simpa [skolemize, OracleCheck.evalTotal, hodd, hdiv] using this
  | or φ ψ ih₁ ih₂ =>
    intro env
    rw [eval, ih₁, ih₂]
    constructor
    · rintro (⟨h₁, hh₁⟩ | ⟨h₂, hh₂⟩)
      · refine ⟨fun n => match n with | 0 => 0 | n + 1 => h₁ n, fun i => ?_⟩
        simpa [skolemize, OracleCheck.evalTotal] using hh₁ i
      · refine ⟨fun n => match n with | 0 => 1 | n + 1 => h₂ n, fun i => ?_⟩
        simpa [skolemize, OracleCheck.evalTotal] using hh₂ i
    · rintro ⟨h, hh⟩
      by_cases h0 : h 0 = 0
      · left
        refine ⟨fun j => h (j + 1), fun i => ?_⟩
        simpa [skolemize, OracleCheck.evalTotal, h0] using hh i
      · right
        refine ⟨fun j => h (j + 1), fun i => ?_⟩
        simpa [skolemize, OracleCheck.evalTotal, h0] using hh i
  | ex φ ih =>
    intro env
    rw [eval]
    simp_rw [ih]
    constructor
    · rintro ⟨x, h, hh⟩
      refine ⟨fun n => match n with | 0 => x | n + 1 => h n, fun i => ?_⟩
      simpa [skolemize, OracleCheck.evalTotal] using hh i
    · rintro ⟨h, hh⟩
      exact ⟨h 0, fun j => h (j + 1), fun i => hh i⟩
  | all φ ih =>
    intro env
    rw [eval]
    simp_rw [ih]
    constructor
    · intro hall
      choose H hH using hall
      refine ⟨fun n => H (Nat.unpair n).1 (Nat.unpair n).2, fun i => ?_⟩
      dsimp only [skolemize, OracleCheck.evalTotal]
      have hfun : (fun j => H (Nat.unpair (Nat.pair (Nat.unpair i).1 j)).1
          (Nat.unpair (Nat.pair (Nat.unpair i).1 j)).2) = H (Nat.unpair i).1 := by
        funext j; simp
      rw [hfun]
      exact hH (Nat.unpair i).1 (Nat.unpair i).2
    · rintro ⟨h, hh⟩ x
      refine ⟨fun j => h (Nat.pair x j), fun j => ?_⟩
      have := hh (Nat.pair x j)
      simpa [skolemize, OracleCheck.evalTotal] using this

/-! #### Primitivity of `OracleCheck.evalPrefix` and the Kleene Tree -/

lemma primrec_listEvens : Primrec listEvens := by
  unfold listEvens
  refine Primrec.list_map
    (Primrec.list_range.comp (Primrec.nat_div.comp
      (Primrec.nat_add.comp Primrec.list_length (Primrec.const 1)) (Primrec.const 2))) ?_
  exact ((Primrec.list_getD (0 : ℕ)).comp Primrec.fst
    (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)).to₂

lemma primrec_listOdds : Primrec listOdds := by
  unfold listOdds
  refine Primrec.list_map
    (Primrec.list_range.comp (Primrec.nat_div.comp Primrec.list_length (Primrec.const 2))) ?_
  exact ((Primrec.list_getD (0 : ℕ)).comp Primrec.fst
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)
      (Primrec.const 1))).to₂

private lemma primrec_natPair : Primrec₂ Nat.pair :=
  (Primrec.encode (α := ℕ × ℕ)).of_eq (fun _ => rfl) |>.to₂

lemma primrec_listSlicePair : Primrec₂ listSlicePair := by
  unfold listSlicePair
  have hfilt : Primrec (fun p : ℕ × List ℕ =>
      (List.range p.2.length).flatMap fun j => if Nat.pair p.1 j < p.2.length then [j] else []) := by
    refine Primrec.list_flatMap
      (Primrec.list_range.comp (Primrec.list_length.comp Primrec.snd)) ?_
    have hpred : PrimrecPred (fun q : (ℕ × List ℕ) × ℕ => Nat.pair q.1.1 q.2 < q.1.2.length) :=
      Primrec.nat_lt.comp (primrec_natPair.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
        (Primrec.list_length.comp (Primrec.snd.comp Primrec.fst))
    exact (Primrec.ite hpred
      (Primrec.list_cons.comp Primrec.snd (Primrec.const []))
      (Primrec.const [])).to₂
  refine (Primrec.list_map (g := fun (p : ℕ × List ℕ) (j : ℕ) => p.2.getD (Nat.pair p.1 j) 0) hfilt ?_).to₂
  exact (Primrec₂.comp (Primrec.list_getD (0 : ℕ))
    (Primrec.snd.comp (Primrec.fst (α := ℕ × List ℕ) (β := ℕ)))
    (primrec_natPair.comp (Primrec.fst.comp (Primrec.fst (α := ℕ × List ℕ) (β := ℕ)))
      (Primrec.snd (α := ℕ × List ℕ) (β := ℕ)))).to₂

lemma primrec_option_bind {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
    {f : α → Option β} {g : α → β → Option γ}
    (hf : Primrec f) (hg : Primrec₂ g) :
    Primrec (fun a => (f a).bind (g a)) := by
  have h : (fun a => (f a).bind (g a)) = fun a => Option.casesOn (f a) none (g a) := by
    funext a; cases f a <;> rfl
  rw [h]
  exact Primrec.option_casesOn hf (Primrec.const none) hg

lemma primrec_option_map {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
    {f : α → Option β} {g : α → β → γ}
    (hf : Primrec f) (hg : Primrec₂ g) :
    Primrec (fun a => (f a).map (g a)) := by
  have h : (fun a => (f a).map (g a)) = fun a => Option.casesOn (f a) none (fun b => some (g a b)) := by
    funext a; cases f a <;> rfl
  rw [h]
  exact Primrec.option_casesOn hf (Primrec.const none)
    ((Primrec.option_some.comp (hg.comp Primrec.fst Primrec.snd)).to₂)

lemma primrec_arithTerm_evalPrefix {k : ℕ} (t : ArithTerm k) :
    Primrec (fun p : List ℕ × List ℕ => t.evalPrefix p.1 p.2) := by
  induction t with
  | var i =>
    exact Primrec.option_some.comp ((Primrec.list_getD (0 : ℕ)).comp Primrec.snd (Primrec.const i.1))
  | zero => exact Primrec.const (some 0)
  | one => exact Primrec.const (some 1)
  | add t₁ t₂ ih₁ ih₂ =>
    refine primrec_option_bind ih₁ ?_
    exact (primrec_option_map (α := (List ℕ × List ℕ) × ℕ) (ih₂.comp Primrec.fst)
      (Primrec.nat_add.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂
  | mul t₁ t₂ ih₁ ih₂ =>
    refine primrec_option_bind ih₁ ?_
    exact (primrec_option_map (α := (List ℕ × List ℕ) × ℕ) (ih₂.comp Primrec.fst)
      (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂
  | oracle t ih =>
    refine primrec_option_bind ih ?_
    exact (Primrec.list_getElem?.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂

lemma primrec_cmpKind_eval (cmp : CmpKind) : Primrec₂ cmp.eval := by
  cases cmp with
  | eq => exact Primrec.eq.decide
  | ne => exact Primrec.eq.not.decide
  | lt => exact Primrec.nat_lt.decide
  | ge => exact (Primrec.nat_le.comp Primrec.snd Primrec.fst).decide.to₂

abbrev ChkArg := List ℕ × List ℕ × List ℕ × ℕ

lemma primrec_oracleCheck_evalPrefix {k : ℕ} (c : OracleCheck k) :
    Primrec (fun p : ChkArg => c.evalPrefix p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  induction c with
  | atom cmp t₁ t₂ =>
    have h1 : Primrec (fun p : ChkArg => t₁.evalPrefix p.1 p.2.2.1) :=
      (primrec_arithTerm_evalPrefix t₁).comp
        (Primrec.pair Primrec.fst (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
    have h2 : Primrec (fun p : ChkArg => t₂.evalPrefix p.1 p.2.2.1) :=
      (primrec_arithTerm_evalPrefix t₂).comp
        (Primrec.pair Primrec.fst (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
    refine primrec_option_bind h1 ?_
    exact (primrec_option_map (α := ChkArg × ℕ) (h2.comp Primrec.fst)
      ((primrec_cmpKind_eval cmp).comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂
  | conj c₁ c₂ ih₁ ih₂ =>
    have hcond : PrimrecPred (fun p : ChkArg => p.2.2.2 % 2 = 0) :=
      Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.const 2)) (Primrec.const 0)
    have hleft : Primrec (fun p : ChkArg => c₁.evalPrefix p.1 (listEvens p.2.1) p.2.2.1 (p.2.2.2 / 2)) :=
      ih₁.comp (Primrec.pair Primrec.fst
        (Primrec.pair (primrec_listEvens.comp (Primrec.fst.comp Primrec.snd))
          (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
            (Primrec.nat_div.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)) (Primrec.const 2)))))
    have hright : Primrec (fun p : ChkArg => c₂.evalPrefix p.1 (listOdds p.2.1) p.2.2.1 (p.2.2.2 / 2)) :=
      ih₂.comp (Primrec.pair Primrec.fst
        (Primrec.pair (primrec_listOdds.comp (Primrec.fst.comp Primrec.snd))
          (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
            (Primrec.nat_div.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)) (Primrec.const 2)))))
    exact Primrec.ite hcond hleft hright
  | disj c₁ c₂ ih₁ ih₂ =>
    have hcases : Primrec (fun p : ChkArg =>
        List.casesOn (motive := fun _ => Option Bool) p.2.1 none fun b tail =>
          if b = 0 then c₁.evalPrefix p.1 tail p.2.2.1 p.2.2.2
          else c₂.evalPrefix p.1 tail p.2.2.1 p.2.2.2) := by
      refine Primrec.list_casesOn
        (f := fun p : ChkArg => p.2.1)
        (g := fun _ : ChkArg => (none : Option Bool))
        (h := fun (p : ChkArg) (bl : ℕ × List ℕ) =>
          if bl.1 = 0 then c₁.evalPrefix p.1 bl.2 p.2.2.1 p.2.2.2
          else c₂.evalPrefix p.1 bl.2 p.2.2.1 p.2.2.2)
        (Primrec.fst.comp Primrec.snd) (Primrec.const none) ?_
      have hcond : PrimrecPred (fun q : ChkArg × (ℕ × List ℕ) => q.2.1 = 0) :=
        Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 0)
      have h1 : Primrec (fun q : ChkArg × (ℕ × List ℕ) =>
          c₁.evalPrefix q.1.1 q.2.2 q.1.2.2.1 q.1.2.2.2) :=
        ih₁.comp (Primrec.pair (Primrec.fst.comp Primrec.fst)
          (Primrec.pair (Primrec.snd.comp Primrec.snd)
            (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
      have h2 : Primrec (fun q : ChkArg × (ℕ × List ℕ) =>
          c₂.evalPrefix q.1.1 q.2.2 q.1.2.2.1 q.1.2.2.2) :=
        ih₂.comp (Primrec.pair (Primrec.fst.comp Primrec.fst)
          (Primrec.pair (Primrec.snd.comp Primrec.snd)
            (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
      exact (Primrec.ite hcond h1 h2).to₂
    exact hcases.of_eq fun p => by cases p.2.1 <;> rfl
  | ex c ih =>
    have hcases : Primrec (fun p : ChkArg =>
        List.casesOn (motive := fun _ => Option Bool) p.2.1 none fun x tail =>
          c.evalPrefix p.1 tail (x :: p.2.2.1) p.2.2.2) := by
      refine Primrec.list_casesOn
        (f := fun p : ChkArg => p.2.1)
        (g := fun _ : ChkArg => (none : Option Bool))
        (h := fun (p : ChkArg) (bl : ℕ × List ℕ) =>
          c.evalPrefix p.1 bl.2 (bl.1 :: p.2.2.1) p.2.2.2)
        (Primrec.fst.comp Primrec.snd) (Primrec.const none) ?_
      exact (ih.comp (Primrec.pair (Primrec.fst.comp Primrec.fst)
        (Primrec.pair (Primrec.snd.comp Primrec.snd)
          (Primrec.pair
            (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
              (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
            (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))))).to₂
    exact hcases.of_eq fun p => by cases p.2.1 <;> rfl
  | all c ih =>
    let pairFst : Primrec (fun p : ChkArg => (Nat.unpair p.2.2.2).1) :=
      Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
    let pairSnd : Primrec (fun p : ChkArg => (Nat.unpair p.2.2.2).2) :=
      Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
    exact ih.comp (Primrec.pair Primrec.fst
      (Primrec.pair (primrec_listSlicePair.comp pairFst (Primrec.fst.comp Primrec.snd))
        (Primrec.pair (Primrec.list_cons.comp pairFst
          (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))) pairSnd)))

/-- **Kleene Normal Form (Forward Direction)**:
Every `Π¹₁` set `A : ℕ → Prop` is the well-foundedness locus of a uniform primitive recursive
tree `T : ℕ → List ℕ → Bool`. -/
theorem isPi11_to_primrecTree {A : ℕ → Prop} (hA : IsPi11 A) :
    ∃ T : ℕ → List ℕ → Bool,
      Primrec (fun p : ℕ × List ℕ => T p.1 p.2) ∧
      (∀ e : ℕ, IsNatTree fun s => T e s = true) ∧
      (∀ e : ℕ, A e ↔ IsWellFoundedTree fun s => T e s = true) := by
  rcases hA with ⟨φ, hφ⟩
  let chk : OracleCheck 1 := (φ.toNNF true).skolemize
  let T : ℕ → List ℕ → Bool := fun e σ =>
    (List.range σ.length).all fun i =>
      chk.evalPrefix (listEvens σ) (listOdds σ) [e] i != some false
  refine ⟨T, ?_, ?_, ?_⟩
  · have hcheck : Primrec₂ (fun (p : ℕ × List ℕ) (i : ℕ) =>
        chk.evalPrefix (listEvens p.2) (listOdds p.2) [p.1] i != some false) := by
      have hev : Primrec (fun q : (ℕ × List ℕ) × ℕ =>
          chk.evalPrefix (listEvens q.1.2) (listOdds q.1.2) [q.1.1] q.2) :=
        (primrec_oracleCheck_evalPrefix chk).comp
          (Primrec.pair (primrec_listEvens.comp (Primrec.snd.comp Primrec.fst))
            (Primrec.pair (primrec_listOdds.comp (Primrec.snd.comp Primrec.fst))
              (Primrec.pair
                (Primrec.list_cons.comp (Primrec.fst.comp Primrec.fst) (Primrec.const []))
                Primrec.snd)))
      exact (Primrec.not.comp (Primrec.beq.comp hev (Primrec.const (some false)))).to₂.of_eq
        fun p i => by simp [bne]
    exact FinGraph.primrec_all_range (Primrec.list_length.comp Primrec.snd) hcheck
  · intro e s t hts hs
    simp only [T, List.all_eq_true, List.mem_range, bne_iff_ne, ne_eq] at hs ⊢
    intro i hi hfalse
    have hlen : t.length ≤ s.length := hts.length_le
    exact hs i (lt_of_lt_of_le hi hlen)
      (chk.evalPrefix_mono [e] i (listEvens_prefix_mono hts) (listOdds_prefix_mono hts) hfalse)
  · intro e
    rw [hφ e]
    unfold IsWellFoundedTree HasBranch
    rw [← not_iff_not, not_not]
    have hneg : (¬ ∀ f : ℕ → ℕ, φ.eval f ![e]) ↔
        ∃ f : ℕ → ℕ, ∃ h : ℕ → ℕ, ∀ i : ℕ, chk.evalTotal f h ![e] i = true := by
      push Not
      constructor
      · rintro ⟨f, hf⟩
        have hnnf : (φ.toNNF true).eval f ![e] := by
          rw [φ.eval_toNNF]; exact hf
        exact ⟨f, (NNFFormula.eval_iff_skolemize f (φ.toNNF true) ![e]).mp hnnf⟩
      · rintro ⟨f, h, hh⟩
        refine ⟨f, ?_⟩
        have hnnf := (NNFFormula.eval_iff_skolemize f (φ.toNNF true) ![e]).mpr ⟨h, hh⟩
        rwa [φ.eval_toNNF] at hnnf
    rw [hneg]
    constructor
    · rintro ⟨f, h, hh⟩
      let g : ℕ → ℕ := fun n => if n % 2 = 0 then f (n / 2) else h (n / 2)
      have hge : (fun n => g (2 * n)) = f := funext fun n => by simp [g]
      have hgo : (fun n => g (2 * n + 1)) = h := funext fun n => by
        have hodd : (2 * n + 1) % 2 ≠ 0 := by omega
        have hdiv : (2 * n + 1) / 2 = n := by omega
        simp [g, hodd, hdiv]
      refine ⟨g, fun d => ?_⟩
      simp only [T, List.all_eq_true, List.mem_range, bne_iff_ne, ne_eq]
      intro i _ hfalse
      change chk.evalPrefix (listEvens (pref g d)) (listOdds (pref g d)) (List.ofFn ![e]) i =
        some false at hfalse
      rw [listEvens_pref, listOdds_pref, hge, hgo] at hfalse
      have hsound := chk.evalPrefix_sound f h _ _ ![e] i hfalse
      rw [hh i] at hsound
      exact Bool.false_ne_true hsound
    · rintro ⟨g, hg⟩
      let f : ℕ → ℕ := fun n => g (2 * n)
      let h : ℕ → ℕ := fun n => g (2 * n + 1)
      refine ⟨f, h, fun i => ?_⟩
      obtain ⟨df, dh, hd⟩ := chk.evalPrefix_complete f h ![e] i
      let D := max (i + 1) (2 * max df dh + 2)
      have hTd := hg D
      simp only [T, List.all_eq_true, List.mem_range, bne_iff_ne, ne_eq] at hTd
      have hne := hTd i (by simp [D])
      have hle_f : df ≤ (D + 1) / 2 := by omega
      have hle_h : dh ≤ D / 2 := by omega
      have hev : chk.evalPrefix (listEvens (pref g D)) (listOdds (pref g D)) [e] i =
          some (chk.evalTotal f h ![e] i) := by
        rw [listEvens_pref, listOdds_pref]
        exact chk.evalPrefix_mono [e] i (pref_prefix_mono f hle_f) (pref_prefix_mono h hle_h) hd
      change chk.evalPrefix (listEvens (pref g D)) (listOdds (pref g D)) [e] i ≠ some false at hne
      rw [hev] at hne
      cases hval : chk.evalTotal f h ![e] i with
      | true => rfl
      | false => exact False.elim (hne (by rw [hval]))

/-! ### Direction 2: Gödel's `β`-Function and Arithmetic Definability of Computable Trees -/

/-- Gödel's `β`-function: `beta a b i = a % (1 + (i + 1) * b)`. -/
def godelBeta (a b i : ℕ) : ℕ := a % (1 + (i + 1) * b)

/-- Key lemma: every finite list `l : List ℕ` is represented by `godelBeta a b` for some `a, b`. -/
theorem exists_godelBeta (l : List ℕ) :
    ∃ a b : ℕ, ∀ (i : ℕ) (hi : i < l.length), godelBeta a b i = l[i]'hi := by
  let M : ℕ := max l.length (l.foldr max 0) + 1
  let b : ℕ := M.factorial
  have hb_pos : 0 < b := Nat.factorial_pos M
  have hmem_le : ∀ (i : ℕ) (hi : i < l.length), l[i]'hi < 1 + (i + 1) * b := by
    have hfold : ∀ (xs : List ℕ) (x : ℕ), x ∈ xs → x ≤ xs.foldr max 0 := by
      intro xs
      induction xs with
      | nil => intro _ h; simp at h
      | cons y ys ih =>
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact le_max_left _ _
        · exact le_trans (ih x hmem) (le_max_right _ _)
    intro i hi
    have hle1 : l[i]'hi ≤ M := le_trans (hfold l _ (List.getElem_mem hi)) (by omega)
    have hle2 : M ≤ b := Nat.self_le_factorial M
    have hle3 : b ≤ (i + 1) * b := Nat.le_mul_of_pos_left b (by omega)
    omega
  let m : ℕ → ℕ := fun i => 1 + (i + 1) * b
  have hcop : ∀ i j : ℕ, i < j → j < l.length → Nat.Coprime (m i) (m j) := by
    intro i j hij hj
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd hne
    have hp_i : p ∣ m i := dvd_trans hp_dvd (Nat.gcd_dvd_left _ _)
    have hp_j : p ∣ m j := dvd_trans hp_dvd (Nat.gcd_dvd_right _ _)
    have hdiff : m j - m i = (j - i) * b := by
      dsimp only [m]
      have h1 : (i + 1) * b ≤ (j + 1) * b := Nat.mul_le_mul_right b (by omega)
      have h2 : (j + 1) * b - (i + 1) * b = (j - i) * b := by
        rw [← Nat.sub_mul]; congr 1; omega
      omega
    have hp_sub : p ∣ (j - i) * b := hdiff ▸ Nat.dvd_sub hp_j hp_i
    have hp_b : p ∣ b := by
      rcases hp_prime.dvd_mul.mp hp_sub with hji | hb
      · have hji_le : j - i ≤ M := by omega
        have hji_pos : 0 < j - i := by omega
        exact dvd_trans hji (Nat.dvd_factorial hji_pos hji_le)
      · exact hb
    have hp_mul : p ∣ (i + 1) * b := dvd_mul_of_dvd_right hp_b (i + 1)
    have hp_one : p ∣ 1 := by
      have : m i - (i + 1) * b = 1 := by dsimp [m]; omega
      exact this ▸ Nat.dvd_sub hp_i hp_mul
    exact hp_prime.not_dvd_one hp_one
  have hpw : (List.range l.length).Pairwise (Function.onFun Nat.Coprime m) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_range, Function.onFun]
    exact hcop i j hij (by simpa using hj)
  let rem : ℕ → ℕ := fun i => l.getD i 0
  let cr := Nat.chineseRemainderOfList rem m (List.range l.length) hpw
  refine ⟨cr.1, b, fun i hi => ?_⟩
  have hmod : cr.1 ≡ rem i [MOD m i] := cr.2 i (List.mem_range.mpr hi)
  have hrem_eq : rem i = l[i]'hi := by
    simp [rem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rw [hrem_eq] at hmod
  unfold godelBeta
  change cr.1 % m i = l[i]'hi
  rw [Nat.ModEq] at hmod
  rw [hmod, Nat.mod_eq_of_lt (hmem_le i hi)]

/-! #### Arithmetic Definability Combinators -/

/-- A `k`-ary relation on `ℕ` is arithmetically definable (independent of oracle `f`). -/
def ArithDef (k : ℕ) (R : (Fin k → ℕ) → Prop) : Prop :=
  ∃ φ : ArithFormula k, ∀ (f : ℕ → ℕ) (env : Fin k → ℕ), φ.eval f env ↔ R env

/-- Reindex free variables of an `ArithTerm`. -/
def ArithTerm.mapVar {k m : ℕ} (ρ : Fin k → Fin m) : ArithTerm k → ArithTerm m
  | .var i => .var (ρ i)
  | .zero => .zero
  | .one => .one
  | .add t₁ t₂ => .add (t₁.mapVar ρ) (t₂.mapVar ρ)
  | .mul t₁ t₂ => .mul (t₁.mapVar ρ) (t₂.mapVar ρ)
  | .oracle t => .oracle (t.mapVar ρ)

lemma ArithTerm.eval_mapVar (f : ℕ → ℕ) {k m : ℕ} (ρ : Fin k → Fin m)
    (env : Fin m → ℕ) (t : ArithTerm k) :
    (t.mapVar ρ).eval f env = t.eval f (env ∘ ρ) := by
  induction t with
  | var i => rfl
  | zero => rfl
  | one => rfl
  | add t₁ t₂ ih₁ ih₂ => simp [mapVar, eval, ih₁, ih₂]
  | mul t₁ t₂ ih₁ ih₂ => simp [mapVar, eval, ih₁, ih₂]
  | oracle t ih => simp [mapVar, eval, ih]

/-- Lift a variable renaming under one quantifier binder (`0 ↦ 0`, `i+1 ↦ (ρ i)+1`). -/
def liftRen {k m : ℕ} (ρ : Fin k → Fin m) : Fin (k + 1) → Fin (m + 1) :=
  Fin.cases 0 fun i => (ρ i).succ

lemma comp_liftRen {k m : ℕ} (ρ : Fin k → Fin m) (x : ℕ) (env : Fin m → ℕ) :
    Fin.cons x env ∘ liftRen ρ = Fin.cons x (env ∘ ρ) := by
  funext i
  refine Fin.cases ?_ ?_ i
  · rfl
  · intro j; rfl

/-- Reindex free variables of an `ArithFormula`. -/
def ArithFormula.mapVar {k m : ℕ} (ρ : Fin k → Fin m) : ArithFormula k → ArithFormula m
  | .eq t₁ t₂ => .eq (t₁.mapVar ρ) (t₂.mapVar ρ)
  | .lt t₁ t₂ => .lt (t₁.mapVar ρ) (t₂.mapVar ρ)
  | .not φ => .not (φ.mapVar ρ)
  | .and φ ψ => .and (φ.mapVar ρ) (ψ.mapVar ρ)
  | .or φ ψ => .or (φ.mapVar ρ) (ψ.mapVar ρ)
  | .all φ => .all (φ.mapVar (liftRen ρ))
  | .ex φ => .ex (φ.mapVar (liftRen ρ))

lemma ArithFormula.eval_mapVar (f : ℕ → ℕ) :
    ∀ {k m : ℕ} (ρ : Fin k → Fin m) (env : Fin m → ℕ) (φ : ArithFormula k),
      (φ.mapVar ρ).eval f env ↔ φ.eval f (env ∘ ρ) := by
  intro k m ρ env φ
  induction φ generalizing m with
  | eq t₁ t₂ => simp [mapVar, eval, ArithTerm.eval_mapVar]
  | lt t₁ t₂ => simp [mapVar, eval, ArithTerm.eval_mapVar]
  | not φ ih => simp [mapVar, eval, ih]
  | and φ ψ ih₁ ih₂ => simp [mapVar, eval, ih₁, ih₂]
  | or φ ψ ih₁ ih₂ => simp [mapVar, eval, ih₁, ih₂]
  | all φ ih =>
    simp only [mapVar, eval]
    refine forall_congr' fun x => ?_
    rw [ih (liftRen ρ) (Fin.cons x env), comp_liftRen]
  | ex φ ih =>
    simp only [mapVar, eval]
    refine exists_congr fun x => ?_
    rw [ih (liftRen ρ) (Fin.cons x env), comp_liftRen]

lemma ArithDef.reindex {k m : ℕ} {R : (Fin k → ℕ) → Prop} (hR : ArithDef k R)
    (ρ : Fin k → Fin m) : ArithDef m (fun env => R (env ∘ ρ)) := by
  rcases hR with ⟨φ, hφ⟩
  exact ⟨φ.mapVar ρ, fun f env => by rw [φ.eval_mapVar, hφ]⟩

lemma ArithDef.of_iff {k : ℕ} {R₁ R₂ : (Fin k → ℕ) → Prop}
    (h : ArithDef k R₁) (hiff : ∀ env, R₁ env ↔ R₂ env) : ArithDef k R₂ := by
  rcases h with ⟨φ, hφ⟩
  exact ⟨φ, fun f env => (hφ f env).trans (hiff env)⟩

lemma ArithDef.not {k : ℕ} {R : (Fin k → ℕ) → Prop} (h : ArithDef k R) :
    ArithDef k (fun env => ¬ R env) := by
  rcases h with ⟨φ, hφ⟩
  exact ⟨.not φ, fun f env => not_congr (hφ f env)⟩

lemma ArithDef.and {k : ℕ} {R₁ R₂ : (Fin k → ℕ) → Prop}
    (h₁ : ArithDef k R₁) (h₂ : ArithDef k R₂) :
    ArithDef k (fun env => R₁ env ∧ R₂ env) := by
  rcases h₁ with ⟨φ₁, hφ₁⟩; rcases h₂ with ⟨φ₂, hφ₂⟩
  exact ⟨.and φ₁ φ₂, fun f env => and_congr (hφ₁ f env) (hφ₂ f env)⟩

lemma ArithDef.or {k : ℕ} {R₁ R₂ : (Fin k → ℕ) → Prop}
    (h₁ : ArithDef k R₁) (h₂ : ArithDef k R₂) :
    ArithDef k (fun env => R₁ env ∨ R₂ env) := by
  rcases h₁ with ⟨φ₁, hφ₁⟩; rcases h₂ with ⟨φ₂, hφ₂⟩
  exact ⟨.or φ₁ φ₂, fun f env => or_congr (hφ₁ f env) (hφ₂ f env)⟩

lemma ArithDef.imp {k : ℕ} {R₁ R₂ : (Fin k → ℕ) → Prop}
    (h₁ : ArithDef k R₁) (h₂ : ArithDef k R₂) :
    ArithDef k (fun env => R₁ env → R₂ env) :=
  (h₁.not.or h₂).of_iff fun _ => (imp_iff_not_or).symm

lemma ArithDef.all {k : ℕ} {R : (Fin (k + 1) → ℕ) → Prop} (h : ArithDef (k + 1) R) :
    ArithDef k (fun env => ∀ x, R (Fin.cons x env)) := by
  rcases h with ⟨φ, hφ⟩
  exact ⟨.all φ, fun f env => forall_congr' fun x => hφ f (Fin.cons x env)⟩

lemma ArithDef.ex {k : ℕ} {R : (Fin (k + 1) → ℕ) → Prop} (h : ArithDef (k + 1) R) :
    ArithDef k (fun env => ∃ x, R (Fin.cons x env)) := by
  rcases h with ⟨φ, hφ⟩
  exact ⟨.ex φ, fun f env => exists_congr fun x => hφ f (Fin.cons x env)⟩

private lemma fc_nat {n k : ℕ} (a : ℕ) (f : Fin (n + 1) → ℕ) (hk : k + 1 < n + 2) :
    Fin.cons (α := fun _ => ℕ) a f (OfNat.ofNat (k + 1)) = f (OfNat.ofNat k) := by
  have h1 : (OfNat.ofNat (k + 1) : Fin (n + 2)) = Fin.succ (OfNat.ofNat k : Fin (n + 1)) := by
    ext
    change (k + 1) % (n + 2) = k % (n + 1) + 1
    rw [Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt (Nat.lt_of_succ_lt_succ hk)]
  rw [h1, Fin.cons_succ]

private lemma fc0 {n : ℕ} (a : ℕ) (f : Fin n → ℕ) : Fin.cons (α := fun _ => ℕ) a f 0 = a := rfl
private lemma fc1 {n : ℕ} (a : ℕ) (f : Fin (n + 1) → ℕ) : Fin.cons (α := fun _ => ℕ) a f 1 = f 0 := fc_nat a f (by omega)
private lemma fc2 {n : ℕ} (a : ℕ) (f : Fin (n + 2) → ℕ) : Fin.cons (α := fun _ => ℕ) a f 2 = f 1 := fc_nat a f (by omega)
private lemma fc3 {n : ℕ} (a : ℕ) (f : Fin (n + 3) → ℕ) : Fin.cons (α := fun _ => ℕ) a f 3 = f 2 := fc_nat a f (by omega)
private lemma fc4 {n : ℕ} (a : ℕ) (f : Fin (n + 4) → ℕ) : Fin.cons (α := fun _ => ℕ) a f 4 = f 3 := fc_nat a f (by omega)
private lemma fc5 {n : ℕ} (a : ℕ) (f : Fin (n + 5) → ℕ) : Fin.cons (α := fun _ => ℕ) a f 5 = f 4 := fc_nat a f (by omega)
private lemma fc6 {n : ℕ} (a : ℕ) (f : Fin (n + 6) → ℕ) : Fin.cons (α := fun _ => ℕ) a f 6 = f 5 := fc_nat a f (by omega)
private lemma fc7 {n : ℕ} (a : ℕ) (f : Fin (n + 7) → ℕ) : Fin.cons (α := fun _ => ℕ) a f 7 = f 6 := fc_nat a f (by omega)
private lemma fc8 {n : ℕ} (a : ℕ) (f : Fin (n + 8) → ℕ) : Fin.cons (α := fun _ => ℕ) a f 8 = f 7 := fc_nat a f (by omega)
private lemma fc9 {n : ℕ} (a : ℕ) (f : Fin (n + 9) → ℕ) : Fin.cons (α := fun _ => ℕ) a f 9 = f 8 := fc_nat a f (by omega)
private lemma vc0 {α : Type*} {n : ℕ} (a : α) (f : Fin n → α) : Matrix.vecCons a f 0 = a := rfl
private lemma vc1 {α : Type*} {n : ℕ} (a b : α) (f : Fin n → α) : Matrix.vecCons a (Matrix.vecCons b f) 1 = b := rfl
private lemma vc2 {α : Type*} {n : ℕ} (a b c : α) (f : Fin n → α) : Matrix.vecCons a (Matrix.vecCons b (Matrix.vecCons c f)) 2 = c := rfl
private lemma vc3 {α : Type*} {n : ℕ} (a b c d : α) (f : Fin n → α) : Matrix.vecCons a (Matrix.vecCons b (Matrix.vecCons c (Matrix.vecCons d f))) 3 = d := rfl

/-- Helper: `godelBeta a b i = y` is arithmetically definable (`env = ![a, b, i, y]`). -/
lemma arithDef_godelBeta : ArithDef 4 (fun env => godelBeta (env 0) (env 1) (env 2) = env 3) := by
  let mTerm : ArithTerm 5 := .add .one (.mul (.add (.var 3) .one) (.var 2))
  let eqF : ArithFormula 5 := .eq (.var 1) (.add (.mul (.var 0) mTerm) (.var 4))
  let ltF : ArithFormula 5 := .lt (.var 4) mTerm
  refine ⟨.ex (.and eqF ltF), fun f env => ?_⟩
  simp only [ArithFormula.eval, eqF, ltF, mTerm, ArithTerm.eval, fc0, fc1, fc2, fc3, fc4]
  constructor
  · rintro ⟨q, hEq, hlt⟩
    unfold godelBeta
    rw [hEq, Nat.mul_comm q, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  · intro hmod
    refine ⟨env 0 / (1 + (env 2 + 1) * env 1), ?_, ?_⟩
    · rw [← hmod]; unfold godelBeta; rw [Nat.mul_comm]; exact (Nat.div_add_mod _ _).symm
    · rw [← hmod]; exact Nat.mod_lt _ (by omega)

/-- `Nat.pair a b = p` is arithmetically definable (`env = ![a, b, p]`). -/
lemma arithDef_pair : ArithDef 3 (fun env => Nat.pair (env 0) (env 1) = env 2) := by
  let φ₁ : ArithFormula 3 := .and (.lt (.var 0) (.var 1))
    (.eq (.var 2) (.add (.mul (.var 1) (.var 1)) (.var 0)))
  let φ₂ : ArithFormula 3 := .and (.not (.lt (.var 0) (.var 1)))
    (.eq (.var 2) (.add (.add (.mul (.var 0) (.var 0)) (.var 0)) (.var 1)))
  refine ⟨.or φ₁ φ₂, fun f env => ?_⟩
  simp only [ArithFormula.eval, φ₁, φ₂, ArithTerm.eval, Nat.pair]
  by_cases h : env 0 < env 1
  · simp [h, eq_comm]
  · simp [h, eq_comm]

private lemma part_mem_pair_seq_iff (a b : Part ℕ) (z : ℕ) :
    z ∈ Nat.pair <$> a <*> b ↔ ∃ u ∈ a, ∃ v ∈ b, Nat.pair u v = z := by
  change z ∈ (Part.map Nat.pair a).bind (fun g => Part.map g b) ↔ _
  simp only [Part.mem_bind_iff, Part.mem_map_iff]
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, v, hv, rfl⟩
    exact ⟨u, hu, v, hv, rfl⟩
  · rintro ⟨u, hu, v, hv, rfl⟩
    exact ⟨Nat.pair u, ⟨u, hu, rfl⟩, v, hv, rfl⟩

/-- Every `Nat.Partrec` partial function has an arithmetically definable graph:
`ArithDef 2 (fun env => env 1 ∈ g (env 0))`. -/
theorem partrec_arithDef_graph {g : ℕ →. ℕ} (hg : Nat.Partrec g) :
    ArithDef 2 (fun env => env 1 ∈ g (env 0)) := by
  induction hg with
  | zero =>
    refine ⟨.eq (.var 1) .zero, fun f env => ?_⟩
    change env 1 = 0 ↔ env 1 ∈ Part.some 0
    simp [Part.mem_some_iff]
  | succ =>
    refine ⟨.eq (.var 1) (.add (.var 0) .one), fun f env => ?_⟩
    simp [ArithFormula.eval, ArithTerm.eval]
  | left =>
    have h := (arithDef_pair.reindex (m := 3) ![2, 0, 1]).ex
    refine h.of_iff fun env => ?_
    simp only [Function.comp_apply, vc0, vc1, vc2, fc0, fc1, fc2]
    change (∃ x, Nat.pair (env 1) x = env 0) ↔ env 1 ∈ Part.some (Nat.unpair (env 0)).1
    rw [Part.mem_some_iff]
    constructor
    · rintro ⟨b, hpair⟩
      have := congrArg Nat.unpair hpair
      rw [Nat.unpair_pair] at this
      exact congrArg Prod.fst this
    · intro hEq
      exact ⟨(Nat.unpair (env 0)).2, by rw [hEq, Nat.pair_unpair]⟩
  | right =>
    have h := (arithDef_pair.reindex (m := 3) ![0, 2, 1]).ex
    refine h.of_iff fun env => ?_
    simp only [Function.comp_apply, vc0, vc1, vc2, fc0, fc1, fc2]
    change (∃ x, Nat.pair x (env 1) = env 0) ↔ env 1 ∈ Part.some (Nat.unpair (env 0)).2
    rw [Part.mem_some_iff]
    constructor
    · rintro ⟨a, hpair⟩
      have := congrArg Nat.unpair hpair
      rw [Nat.unpair_pair] at this
      exact congrArg Prod.snd this
    · intro hEq
      exact ⟨(Nat.unpair (env 0)).1, by rw [hEq, Nat.pair_unpair]⟩
  | @pair f₁ f₂ hf hg ihf ihg =>
    have hf' := ihf.reindex (m := 4) ![2, 1]
    have hg' := ihg.reindex (m := 4) ![2, 0]
    have hp' := arithDef_pair.reindex (m := 4) ![1, 0, 3]
    have hcomb := ((hf'.and hg').and hp').ex.ex
    refine hcomb.of_iff fun env => ?_
    rw [part_mem_pair_seq_iff]
    simp only [Function.comp_apply, vc0, vc1, vc2, fc0, fc1, fc2, fc3]
    constructor
    · rintro ⟨u, v, ⟨hu, hv⟩, hpair⟩
      exact ⟨u, hu, v, hv, hpair⟩
    · rintro ⟨u, hu, v, hv, hpair⟩
      exact ⟨u, v, ⟨hu, hv⟩, hpair⟩
  | @comp f₁ f₂ hf hg ihf ihg =>
    have hg' := ihg.reindex (m := 3) ![1, 0]
    have hf' := ihf.reindex (m := 3) ![0, 2]
    refine (hg'.and hf').ex.of_iff fun env => ?_
    simp only [Function.comp_apply, vc0, vc1, fc0, fc1, fc2]
    exact (Part.mem_bind_iff (f := f₂ (env 0)) (g := f₁)).symm
  | @prec f₁ f₂ hf hg ihf ihg =>
    have hpair_an : ArithDef 6 (fun e => Nat.pair (e 3) (e 2) = e 4) :=
      arithDef_pair.reindex ![3, 2, 4]
    have hz0 : ArithDef 8 (fun e => e 0 = 0) :=
      ⟨.eq (.var 0) .zero, fun _ _ => by simp [ArithFormula.eval, ArithTerm.eval]⟩
    have hbeta0 : ArithDef 8 (fun e => godelBeta (e 3) (e 2) (e 0) = e 1) :=
      arithDef_godelBeta.reindex ![3, 2, 0, 1]
    have hfa : ArithDef 8 (fun e => e 1 ∈ f₁ (e 5)) :=
      ihf.reindex ![5, 1]
    have hbase : ArithDef 6 (fun e => godelBeta (e 1) (e 0) 0 ∈ f₁ (e 3)) := by
      refine ((hz0.and hbeta0).and hfa).ex.ex.of_iff fun e => ?_
      simp only [fc0, fc1, fc2, fc3, fc4, fc5]
      constructor
      · rintro ⟨v0, z0, ⟨rfl, rfl⟩, hfv⟩; exact hfv
      · intro hfv; exact ⟨godelBeta (e 1) (e 0) 0, 0, ⟨rfl, rfl⟩, hfv⟩
    have hfinal : ArithDef 6 (fun e => godelBeta (e 1) (e 0) (e 2) = e 5) :=
      arithDef_godelBeta.reindex ![1, 0, 2, 5]
    have hj1 : ArithDef 12 (fun e => e 2 = e 5 + 1) :=
      ⟨.eq (.var 2) (.add (.var 5) .one), fun _ _ => by simp [ArithFormula.eval, ArithTerm.eval]⟩
    have hbj : ArithDef 12 (fun e => godelBeta (e 7) (e 6) (e 5) = e 4) :=
      arithDef_godelBeta.reindex ![7, 6, 5, 4]
    have hbj1 : ArithDef 12 (fun e => godelBeta (e 7) (e 6) (e 2) = e 3) :=
      arithDef_godelBeta.reindex ![7, 6, 2, 3]
    have hp1 : ArithDef 12 (fun e => Nat.pair (e 5) (e 4) = e 1) :=
      arithDef_pair.reindex ![5, 4, 1]
    have hp2 : ArithDef 12 (fun e => Nat.pair (e 9) (e 1) = e 0) :=
      arithDef_pair.reindex ![9, 1, 0]
    have hgp2 : ArithDef 12 (fun e => e 3 ∈ f₂ (e 0)) :=
      ihg.reindex ![0, 3]
    have hstepBody := (((((hj1.and hbj).and hbj1).and hp1).and hp2).and hgp2).ex.ex.ex.ex.ex
    have hjlt : ArithDef 7 (fun e => e 0 < e 3) :=
      ⟨.lt (.var 0) (.var 3), fun _ _ => by simp [ArithFormula.eval, ArithTerm.eval]⟩
    have hstep : ArithDef 6 (fun e => ∀ j < e 2,
        godelBeta (e 1) (e 0) (j + 1) ∈ f₂ (Nat.pair (e 3) (Nat.pair j (godelBeta (e 1) (e 0) j)))) := by
      refine (hjlt.imp hstepBody).all.of_iff fun e => ?_
      simp only [fc0, fc1, fc2, fc3, fc4, fc5, fc6, fc7, fc8, fc9]
      refine forall_congr' fun j => imp_congr_right fun _ => ?_
      constructor
      · rintro ⟨vj, vj1, j1, p1, p2, ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, h5⟩⟩; exact h5
      · intro hmem
        exact ⟨godelBeta (e 1) (e 0) j, godelBeta (e 1) (e 0) (j + 1), j + 1,
          Nat.pair j (godelBeta (e 1) (e 0) j),
          Nat.pair (e 3) (Nat.pair j (godelBeta (e 1) (e 0) j)),
          ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hmem⟩⟩
    have hfull := (((hpair_an.and hbase).and hstep).and hfinal).ex.ex.ex.ex
    refine hfull.of_iff fun env => ?_
    simp only [fc0, fc1, fc2, fc3, fc4, fc5, Nat.unpaired]
    have hrec_iff : ∀ (a n y : ℕ),
        (∃ c d : ℕ,
          godelBeta c d 0 ∈ f₁ a ∧
          (∀ j < n, godelBeta c d (j + 1) ∈ f₂ (Nat.pair a (Nat.pair j (godelBeta c d j)))) ∧
          godelBeta c d n = y) ↔
        y ∈ (Nat.rec (motive := fun _ => Part ℕ) (f₁ a)
              (fun j IH => IH >>= fun i => f₂ (Nat.pair a (Nat.pair j i))) n) := by
      intro a n
      induction n with
      | zero =>
        intro y
        constructor
        · rintro ⟨c, d, hfa0, _, hfin⟩
          rw [← hfin]; exact hfa0
        · intro hy
          obtain ⟨c, d, hcd⟩ := exists_godelBeta [y]
          refine ⟨c, d, ?_, fun j hj => by omega, hcd 0 (by simp)⟩
          rw [hcd 0 (by simp)]; exact hy
      | succ n ih =>
        intro y
        have hstep_bind :
            (y ∈ Nat.rec (motive := fun _ => Part ℕ) (f₁ a)
              (fun j IH => IH >>= fun i => f₂ (Nat.pair a (Nat.pair j i))) (n + 1)) ↔
            ∃ yn ∈ Nat.rec (motive := fun _ => Part ℕ) (f₁ a)
              (fun j IH => IH >>= fun i => f₂ (Nat.pair a (Nat.pair j i))) n,
              y ∈ f₂ (Nat.pair a (Nat.pair n yn)) :=
          Part.mem_bind_iff
        rw [hstep_bind]
        constructor
        · rintro ⟨c, d, h0, hst, hfin⟩
          refine ⟨godelBeta c d n, (ih _).mp ⟨c, d, h0, fun j hj => hst j (by omega), rfl⟩, ?_⟩
          rw [← hfin]
          exact hst n (Nat.lt_succ_self n)
        · rintro ⟨yn, hyn, hy'⟩
          obtain ⟨c₀, d₀, hfa0, hst₀, hfin₀⟩ := (ih yn).mpr hyn
          let vals : List ℕ := List.ofFn (fun i : Fin (n + 1) => godelBeta c₀ d₀ i.1) ++ [y]
          obtain ⟨c, d, hcd⟩ := exists_godelBeta vals
          have hvals_len : vals.length = n + 2 := by simp [vals]
          have hvals_lt : ∀ j (hj : j ≤ n), godelBeta c d j = godelBeta c₀ d₀ j := by
            intro j hj
            rw [hcd j (by rw [hvals_len]; omega)]
            simp only [vals]
            rw [List.getElem_append_left (by simp; omega)]
            simp only [List.getElem_ofFn]
          have hvals_last : godelBeta c d (n + 1) = y := by
            rw [hcd (n + 1) (by rw [hvals_len]; omega)]
            simp only [vals]
            rw [List.getElem_append_right (by simp)]
            simp
          refine ⟨c, d, ?_, fun j hj => ?_, hvals_last⟩
          · rw [hvals_lt 0 (Nat.zero_le n)]; exact hfa0
          · by_cases hjn : j < n
            · rw [hvals_lt j (le_of_lt hjn), hvals_lt (j + 1) (by omega)]
              exact hst₀ j hjn
            · have hjeq : j = n := by omega
              subst hjeq
              rw [hvals_last, hvals_lt j (le_refl j), hfin₀]
              exact hy'
    constructor
    · rintro ⟨a, n, c, d, ⟨⟨⟨hpair, h0⟩, hst⟩, hfin⟩⟩
      have hunp : Nat.unpair (env 0) = (a, n) := by rw [← hpair, Nat.unpair_pair]
      rw [hunp]
      exact (hrec_iff a n (env 1)).mp ⟨c, d, h0, hst, hfin⟩
    · intro hy
      refine ⟨(Nat.unpair (env 0)).1, (Nat.unpair (env 0)).2, ?_⟩
      obtain ⟨c, d, h0, hst, hfin⟩ := (hrec_iff (Nat.unpair (env 0)).1 (Nat.unpair (env 0)).2 (env 1)).mpr hy
      exact ⟨c, d, ⟨⟨⟨Nat.pair_unpair _, h0⟩, hst⟩, hfin⟩⟩
  | @rfind f₁ hf ihf =>
    have hz0 : ArithDef 4 (fun e => e 1 = 0) :=
      ⟨.eq (.var 1) .zero, fun _ _ => by simp [ArithFormula.eval, ArithTerm.eval]⟩
    have hp1 : ArithDef 4 (fun e => Nat.pair (e 2) (e 3) = e 0) := arithDef_pair.reindex ![2, 3, 0]
    have hf1 : ArithDef 4 (fun e => e 1 ∈ f₁ (e 0)) := ihf.reindex ![0, 1]
    have hhit : ArithDef 2 (fun e => 0 ∈ f₁ (Nat.pair (e 0) (e 1))) := by
      refine ((hz0.and hp1).and hf1).ex.ex.of_iff fun e => ?_
      simp only [fc0, fc1, fc2, fc3]
      constructor
      · rintro ⟨z0, p, ⟨rfl, rfl⟩, hmem⟩; exact hmem
      · intro hmem; exact ⟨0, Nat.pair (e 0) (e 1), ⟨rfl, rfl⟩, hmem⟩
    have hvne : ArithDef 5 (fun e => ¬ (e 1 = 0)) :=
      ⟨.not (.eq (.var 1) .zero), fun _ _ => by simp [ArithFormula.eval, ArithTerm.eval]⟩
    have hp2 : ArithDef 5 (fun e => Nat.pair (e 3) (e 2) = e 0) := arithDef_pair.reindex ![3, 2, 0]
    have hf2 : ArithDef 5 (fun e => e 1 ∈ f₁ (e 0)) := ihf.reindex ![0, 1]
    have hmlt : ArithDef 3 (fun e => e 0 < e 2) :=
      ⟨.lt (.var 0) (.var 2), fun _ _ => by simp [ArithFormula.eval, ArithTerm.eval]⟩
    have hprev : ArithDef 2 (fun e => ∀ m < e 1, ∃ v ≠ 0, v ∈ f₁ (Nat.pair (e 0) m)) := by
      refine (hmlt.imp ((hvne.and hp2).and hf2).ex.ex).all.of_iff fun e => ?_
      simp only [fc0, fc1, fc2, fc3]
      refine forall_congr' fun m => imp_congr_right fun _ => ?_
      constructor
      · rintro ⟨v, p, ⟨hne, rfl⟩, hmem⟩; exact ⟨v, hne, hmem⟩
      · rintro ⟨v, hne, hmem⟩; exact ⟨v, Nat.pair (e 0) m, ⟨hne, rfl⟩, hmem⟩
    refine (hhit.and hprev).of_iff fun e => ?_
    refine Iff.trans ?_ (@Nat.mem_rfind (fun n => (fun m => decide (m = 0)) <$> f₁ (Nat.pair (e 0) n)) (e 1)).symm
    have hmap : ∀ (x : ℕ) (b : Bool), b ∈ ((fun m => decide (m = 0)) <$> f₁ x) ↔
        ∃ v ∈ f₁ x, decide (v = 0) = b := fun x b => Part.mem_map_iff (fun m => decide (m = 0))
    constructor
    · rintro ⟨h0, hpr⟩
      refine ⟨(hmap _ true).mpr ⟨0, h0, rfl⟩, fun {m} hm => (hmap _ false).mpr ?_⟩
      obtain ⟨v, hne, hv⟩ := hpr m hm
      exact ⟨v, hv, decide_eq_false hne⟩
    · rintro ⟨h0, hpr⟩
      obtain ⟨v, hv, hv0⟩ := (hmap _ true).mp h0
      rw [of_decide_eq_true hv0] at hv
      refine ⟨hv, fun m hm => ?_⟩
      obtain ⟨u, hu, hu0⟩ := (hmap _ false).mp (hpr hm)
      exact ⟨u, of_decide_eq_false hu0, hu⟩

/-- **Kleene Normal Form (Backward Direction)**:
If `T : ℕ → List ℕ → Bool` is computable, then `{e | IsWellFoundedTree (T e)}` is `Π¹₁`. -/
theorem computableTree_to_isPi11 {T : ℕ → List ℕ → Bool}
    (hT : Computable (fun p : ℕ × List ℕ => T p.1 p.2)) :
    IsPi11 (fun e : ℕ => IsWellFoundedTree fun s => T e s = true) := by
  have hpart : Nat.Partrec (fun n : ℕ =>
      (↑(Encodable.decode (α := ℕ × List ℕ) n) : Part (ℕ × List ℕ)).bind fun p =>
        Part.map Encodable.encode (T p.1 p.2 : Part Bool)) := hT
  obtain ⟨φT, hφT⟩ := partrec_arithDef_graph hpart
  have hfalse_iff : ∀ (e : ℕ) (l : List ℕ) (f : ℕ → ℕ),
      φT.eval f ![Nat.pair e (Encodable.encode l), 0] ↔ T e l = false := by
    intro e l f
    rw [hφT f ![Nat.pair e (Encodable.encode l), 0]]
    have hdec : Encodable.decode (α := ℕ × List ℕ) (Nat.pair e (Encodable.encode l)) = some (e, l) := by
      have : Encodable.encode (e, l) = Nat.pair e (Encodable.encode l) := rfl
      rw [← this, Encodable.encodek]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hdec, Part.coe_some,
      Part.bind_some, Part.map_some, Part.mem_some_iff]
    cases T e l <;> decide
  have hPrefCode : ∀ (f : ℕ → ℕ) (d c : ℕ),
      c = Encodable.encode (pref f d) ↔
        ∃ a b : ℕ, godelBeta a b 0 = 0 ∧ godelBeta a b d = c ∧
          ∀ j < d, ∃ idx : ℕ, idx + j + 1 = d ∧
            godelBeta a b (j + 1) = Nat.pair (f idx) (godelBeta a b j) + 1 := by
    intro f d c
    have hrec : ∀ (k : ℕ) (hk : k ≤ d) (a b : ℕ),
        godelBeta a b 0 = 0 →
        (∀ j < d, ∃ idx : ℕ, idx + j + 1 = d ∧
          godelBeta a b (j + 1) = Nat.pair (f idx) (godelBeta a b j) + 1) →
        godelBeta a b k = Encodable.encode (List.ofFn fun i : Fin k => f (d - k + i.1)) := by
      intro k
      induction k with
      | zero =>
        intro _ a b h0 _
        rw [h0]; rfl
      | succ k ih =>
        intro hk a b h0 hst
        obtain ⟨idx, hidx, hstep⟩ := hst k (by omega)
        have hidx_eq : idx = d - (k + 1) := by omega
        rw [hstep, hidx_eq, ih (by omega) a b h0 hst]
        have hcons : (List.ofFn fun i : Fin (k + 1) => f (d - (k + 1) + i.1)) =
            f (d - (k + 1)) :: List.ofFn fun i : Fin k => f (d - k + i.1) := by
          rw [List.ofFn_succ]
          congr 1
          congr 1
          funext i; congr 1; simp only [Fin.val_succ]; omega
        rw [hcons, Encodable.encode_list_cons]
        rfl
    constructor
    · rintro rfl
      let seq : List ℕ := List.ofFn fun k : Fin (d + 1) =>
        Encodable.encode (List.ofFn fun i : Fin k.1 => f (d - k.1 + i.1))
      obtain ⟨a, b, hab⟩ := exists_godelBeta seq
      have hseq_len : seq.length = d + 1 := by simp [seq]
      have hval : ∀ k (hk : k ≤ d), godelBeta a b k =
          Encodable.encode (List.ofFn fun i : Fin k => f (d - k + i.1)) := by
        intro k hk
        rw [hab k (by rw [hseq_len]; omega)]
        simp only [seq, List.getElem_ofFn]
      refine ⟨a, b, hval 0 (Nat.zero_le d), ?_, fun j hj => ?_⟩
      · rw [hval d (le_refl d)]
        congr 1; apply List.ext_getElem <;> simp [pref]
      · refine ⟨d - 1 - j, by omega, ?_⟩
        rw [hval (j + 1) (by omega), hval j (by omega)]
        have hcons : (List.ofFn fun i : Fin (j + 1) => f (d - (j + 1) + i.1)) =
            f (d - 1 - j) :: List.ofFn fun i : Fin j => f (d - j + i.1) := by
          rw [List.ofFn_succ]
          congr 1
          · congr 1; simp only [Fin.val_zero]; omega
          · congr 1; funext i; congr 1; simp only [Fin.val_succ]; omega
        rw [hcons, Encodable.encode_list_cons]; rfl
    · rintro ⟨a, b, h0, hfin, hst⟩
      rw [← hfin, hrec d (le_refl d) a b h0 hst]
      congr 1; apply List.ext_getElem <;> simp [pref]
  obtain ⟨φBeta, hφBeta⟩ := arithDef_godelBeta
  obtain ⟨φPair, hφPair⟩ := arithDef_pair
  let fB0 : ArithFormula 5 := φBeta.mapVar ![1, 0, 4, 4]
  let fBd : ArithFormula 5 := φBeta.mapVar ![1, 0, 2, 3]
  let s1 : ArithFormula 12 := .eq (.add (.add (.var 5) (.var 6)) .one) (.var 9)
  let s2 : ArithFormula 12 := .eq (.var 4) (.add (.var 6) .one)
  let s3 : ArithFormula 12 := φBeta.mapVar ![8, 7, 6, 3]
  let s4 : ArithFormula 12 := φBeta.mapVar ![8, 7, 4, 2]
  let s5 : ArithFormula 12 := .eq (.var 0) (.oracle (.var 5))
  let s6 : ArithFormula 12 := φPair.mapVar ![0, 3, 1]
  let s7 : ArithFormula 12 := .eq (.var 2) (.add (.var 1) .one)
  let stepEx : ArithFormula 6 :=
    .ex (.ex (.ex (.ex (.ex (.ex (.and s1 (.and s2 (.and s3 (.and s4 (.and s5 (.and s6 s7)))))))))))
  let stepAll : ArithFormula 5 := .all (.or (.not (.lt (.var 0) (.var 3))) stepEx)
  let φPref : ArithFormula 3 := .ex (.ex (.and fB0 (.and fBd stepAll)))
  let o1 : ArithFormula 5 := .eq (.var 0) .zero
  let o2 : ArithFormula 5 := φPair.mapVar ![4, 2, 1]
  let o3 : ArithFormula 5 := φT.mapVar ![1, 0]
  let o4 : ArithFormula 5 := φPref.mapVar ![3, 2, 0]
  let φMain : ArithFormula 1 := .ex (.ex (.ex (.ex (.and o1 (.and o2 (.and o3 o4))))))
  refine ⟨φMain, fun e => ?_⟩
  have hMain_iff : ∀ f : ℕ → ℕ, φMain.eval f ![e] ↔ ∃ d : ℕ, T e (pref f d) = false := by
    intro f
    simp only [φMain, o1, o2, o3, o4, ArithFormula.eval, ArithFormula.eval_mapVar, ArithTerm.eval,
      fc0]
    have hPref_eval : ∀ d c p : ℕ,
        φPref.eval f (Fin.cons 0 (Fin.cons p (Fin.cons c (Fin.cons d ![e]))) ∘ ![3, 2, 0]) ↔
        c = Encodable.encode (pref f d) := by
      intro d c p
      rw [hPrefCode f d c]
      simp only [φPref, fB0, fBd, stepAll, stepEx, s1, s2, s3, s4, s5, s6, s7,
        ArithFormula.eval, ArithFormula.eval_mapVar, ArithTerm.eval, hφBeta, hφPair,
        Function.comp_apply, vc0, vc1, vc2, vc3, fc0, fc1, fc2, fc3, fc4, fc5, fc6, fc7, fc8, fc9]
      constructor
      · rintro ⟨a, b, h0, hd, hst⟩
        refine ⟨a, b, h0, hd, fun j hj => ?_⟩
        rcases hst j with hnotlt | ⟨idx, j1, vj, vj1, pr, fx, h1, h2, h3, h4, h5, h6, h7⟩
        · exact False.elim (hnotlt hj)
        · refine ⟨idx, h1, ?_⟩
          rw [← h2, h4, h7, ← h6, h5, h3]
      · rintro ⟨a, b, h0, hd, hst⟩
        refine ⟨a, b, h0, hd, fun j => ?_⟩
        by_cases hj : j < d
        · right
          obtain ⟨idx, hidx, hstep⟩ := hst j hj
          exact ⟨idx, j + 1, godelBeta a b j, godelBeta a b (j + 1),
            Nat.pair (f idx) (godelBeta a b j), f idx,
            hidx, rfl, rfl, rfl, rfl, rfl, hstep⟩
        · left; exact hj
    constructor
    · rintro ⟨d, c, p, z0, rfl, hpair, hT0, hpr⟩
      rw [hφPair] at hpair
      simp only [Function.comp_apply, vc0, vc1, vc2, fc0, fc1, fc2, fc3, fc4] at hpair
      have hpr' : c = Encodable.encode (pref f d) := (hPref_eval d c p).mp hpr
      subst hpr'
      have hp_eq : p = Nat.pair e (Encodable.encode (pref f d)) := hpair.symm
      subst hp_eq
      refine ⟨d, (hfalse_iff e (pref f d) f).mp ?_⟩
      convert hT0 using 2
      funext i; fin_cases i <;> rfl
    · rintro ⟨d, hTd⟩
      let c := Encodable.encode (pref f d)
      let p := Nat.pair e c
      refine ⟨d, c, p, 0, rfl, ?_, ?_, ?_⟩
      · rw [hφPair]; simp only [Function.comp_apply, vc0, vc1, vc2, fc0, fc1, fc2, fc3, fc4]; rfl
      · have := (hfalse_iff e (pref f d) f).mpr hTd
        convert this using 2
        funext i; fin_cases i <;> rfl
      · exact (hPref_eval d c p).mpr rfl
  unfold IsWellFoundedTree HasBranch
  constructor
  · intro hwf f
    rw [hMain_iff]
    by_contra hall
    push Not at hall
    apply hwf
    refine ⟨f, fun d => ?_⟩
    cases hval : T e (pref f d) with
    | true => exact hval
    | false => exact False.elim (hall d hval)
  · intro hall ⟨f, hf⟩
    obtain ⟨d, hd⟩ := (hMain_iff f).mp (hall f)
    have htrue : T e (pref f d) = true := hf d
    rw [htrue] at hd
    exact Bool.noConfusion hd

/-- **Kleene Normal Form Theorem**: an index set `A : ℕ → Prop` is `Π¹₁` if and only if it is
the well-foundedness locus of a uniform computable tree `T : ℕ → List ℕ → Bool`. -/
theorem isPi11_iff_computableTree {A : ℕ → Prop} :
    IsPi11 A ↔
      ∃ T : ℕ → List ℕ → Bool,
        Computable (fun p : ℕ × List ℕ => T p.1 p.2) ∧
        (∀ e : ℕ, IsNatTree fun s => T e s = true) ∧
        (∀ e : ℕ, A e ↔ IsWellFoundedTree fun s => T e s = true) := by
  constructor
  · intro hA
    obtain ⟨T, hprim, htree, hiff⟩ := isPi11_to_primrecTree hA
    exact ⟨T, hprim.to_comp, htree, hiff⟩
  · rintro ⟨T, hcomp, _, hiff⟩
    have hpi := computableTree_to_isPi11 hcomp
    rcases hpi with ⟨φ, hφ⟩
    exact ⟨φ, fun e => (hiff e).trans (hφ e)⟩

end CFree
