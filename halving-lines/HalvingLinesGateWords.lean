module

public import HalvingLinesRankDeletion
public import HalvingLinesExtremeSwaps

@[expose] public section

set_option backward.privateInPublic true


namespace HalvingLines
namespace GateWord

abbrev Order (n : ℕ) := Equiv.Perm (Fin (n + 1))

def advance {n : ℕ} (order : Order n) (g : Fin n) : Order n :=
  (Equiv.swap g.castSucc g.succ).trans order

def run {n : ℕ} (start : Order n) (word : List (Fin n)) : Order n :=
  word.foldl advance start

@[simp] theorem run_nil {n : ℕ} (start : Order n) : run start [] = start := rfl
@[simp] theorem run_cons {n : ℕ} (start : Order n) (g : Fin n) (word : List (Fin n)) :
    run start (g :: word) = run (advance start g) word := rfl

theorem run_append {n : ℕ} (start : Order n) (u v : List (Fin n)) :
    run start (u ++ v) = run (run start u) v :=
  List.foldl_append

/-- Insert a label into a permutation of the surviving labels at a given rank. -/
def insertLabel {n : ℕ} (position x : Fin (n + 1)) (order : Equiv.Perm (Fin n)) : Order n :=
  (finSuccEquiv' position).trans ((Equiv.optionCongr order).trans (finSuccEquiv' x).symm)

@[simp] theorem insertLabel_at {n : ℕ} (p x : Fin (n + 1)) (o : Equiv.Perm (Fin n)) :
    insertLabel p x o p = x := by
  have atHole : finSuccEquiv' p p = none := by
    rw [← Equiv.eq_symm_apply, finSuccEquiv'_symm_none]
  simp [insertLabel, atHole, finSuccEquiv'_symm_none]

@[simp] theorem insertLabel_succAbove {n : ℕ} (p x : Fin (n + 1)) (o : Equiv.Perm (Fin n)) (i : Fin n) :
    insertLabel p x o (p.succAbove i) = x.succAbove (o i) := by
  simp [insertLabel, finSuccEquiv'_succAbove, finSuccEquiv'_symm_some]

theorem insertLabel_omitLabel {n : ℕ} (o : Order n) (x : Fin (n + 1)) :
    insertLabel (o.symm x) x (omitLabel o x) = o := by
  apply Equiv.ext
  intro i
  by_cases h : i = o.symm x
  · rw [h, insertLabel_at, Equiv.apply_symm_apply]
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq h
    rw [insertLabel_succAbove, omitLabel_rank]

theorem advance_insertLabel {n : ℕ} (x : Fin (n + 1)) (o : Equiv.Perm (Fin n)) (g : Fin n) :
    advance (insertLabel g.castSucc x o) g = insertLabel g.succ x o := by
  apply Equiv.ext
  intro i
  change insertLabel g.castSucc x o (Equiv.swap g.castSucc g.succ i) = insertLabel g.succ x o i
  by_cases h : i = g.succ
  · rw [h, Equiv.swap_apply_right, insertLabel_at, insertLabel_at]
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq h
    rw [swap_succAbove_neighbors g j, insertLabel_succAbove, insertLabel_succAbove]

private theorem advance_insertLabel_last {n : ℕ} (x : Fin (n + 2)) (o : Order n) (g : Fin n) :
    advance (insertLabel (Fin.last (n + 1)) x o) g.castSucc =
      insertLabel (Fin.last (n + 1)) x (advance o g) := by
  apply Equiv.ext
  intro i
  let p := Fin.last (n + 1)
  have low : p.succAbove g.castSucc = g.castSucc.castSucc := by simp [p]
  have high : p.succAbove g.succ = g.castSucc.succ := by
    rw [show p.succAbove g.succ = g.succ.castSucc by simp [p]]
    exact Fin.ext rfl
  change insertLabel p x o (Equiv.swap g.castSucc.castSucc g.castSucc.succ i) =
    insertLabel p x (advance o g) i
  by_cases h : i = p
  · rw [h, Equiv.swap_apply_of_ne_of_ne, insertLabel_at, insertLabel_at]
    · rw [← low]; exact (Fin.succAbove_ne _ _).symm
    · rw [← high]; exact (Fin.succAbove_ne _ _).symm
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq h
    rw [← low, ← high, (Fin.succAbove_right_injective (p := p)).swap_apply,
      insertLabel_succAbove, insertLabel_succAbove]
    rfl

def touches {n : ℕ} (o : Order n) (x : Fin (n + 1)) (g : Fin n) : Prop :=
  x = o g.castSucc ∨ x = o g.succ

instance {n : ℕ} (o : Order n) (x : Fin (n + 1)) (g : Fin n) : Decidable (touches o x g) :=
  inferInstanceAs (Decidable (_ ∨ _))

def heldGate {n : ℕ} (p : Fin (n + 1)) (g : Fin n) : Fin n :=
  ⟨g.val - (if p.val < g.val then 1 else 0), (Nat.sub_le _ _).trans_lt g.isLt⟩

private theorem hold_step {n : ℕ} (o : Order (n + 1)) (x : Fin (n + 2)) (g : Fin (n + 1))
    (off : ¬ touches o x g) :
    advance (insertLabel (Fin.last (n + 1)) x (omitLabel o x)) (heldGate (o.symm x) g) =
      insertLabel (Fin.last (n + 1)) x (omitLabel (advance o g) x) := by
  have left : x ≠ o g.castSucc := fun h => off (Or.inl h)
  have right : x ≠ o g.succ := fun h => off (Or.inr h)
  obtain ⟨a, b, adjacent, ha, _, same⟩ := omitLabel_swap_away o g x left right
  let q : Fin n := ⟨a.val, by have := b.isLt; omega⟩
  have l : q.castSucc = a := Fin.ext rfl
  have r : q.succ = b := Fin.ext adjacent
  have pos : (heldGate (o.symm x) g).val = a.val := by
    change g.val - (if (o.symm x).val < g.val then 1 else 0) = a.val
    have val := congrArg Fin.val ha
    unfold Fin.succAbove at val
    split_ifs at val with h
    · change a.val < (o.symm x).val at h
      change a.val = g.val at val
      rw [ite_eq_right (show ¬ (o.symm x).val < g.val by omega)]
      omega
    · change ¬ a.val < (o.symm x).val at h
      change a.val + 1 = g.val at val
      have lt : (o.symm x).val < g.val := by omega
      rw [ite_eq_left lt]
      omega
  have atGate : heldGate (o.symm x) g = q.castSucc := Fin.ext pos
  rw [atGate, advance_insertLabel_last]
  unfold advance
  rw [l, r]
  exact congrArg (insertLabel (Fin.last (n + 1)) x) same.symm

/-- Replay the swaps away from a label while holding it at the last rank. -/
def holdRight {n : ℕ} (o : Order n) (x : Fin (n + 1)) : List (Fin n) → List (Fin n)
  | [] => []
  | g :: tail =>
    let rest := holdRight (advance o g) x tail
    if touches o x g then rest else heldGate (o.symm x) g :: rest

theorem run_holdRight {n : ℕ} (o : Order (n + 1)) (x : Fin (n + 2)) (word : List (Fin (n + 1))) :
    run (insertLabel (Fin.last (n + 1)) x (omitLabel o x)) (holdRight o x word) =
      insertLabel (Fin.last (n + 1)) x (omitLabel (run o word) x) := by
  induction word generalizing o with
  | nil => rfl
  | cons g tail ih =>
    simp only [holdRight, run_cons]
    split_ifs with h
    · rw [← omitLabel_swap_touches o g x h]
      exact ih (advance o g)
    · rw [run_cons, hold_step o x g h]
      exact ih (advance o g)

def gateCost {n : ℕ} (k : ℕ) (g : Fin n) : ℕ :=
  if gateSmallerSide g < k then 1 else 0

def criticalCost {n : ℕ} (k : ℕ) (word : List (Fin n)) : ℕ :=
  (word.map (gateCost k)).sum

def touchedCost {n : ℕ} (o : Order n) (x : Fin (n + 1)) (k : ℕ) : List (Fin n) → ℕ
  | [] => 0
  | g :: tail =>
    (if touches o x g then gateCost k g else 0) + touchedCost (advance o g) x k tail

private theorem heldGate_depth {n : ℕ} (p : Fin (n + 1)) (g : Fin n)
    (high : (n - 1) / 2 ≤ p.val) : gateSmallerSide g ≤ gateSmallerSide (heldGate p g) := by
  by_cases h : p.val < g.val
  · have atGate : (heldGate p g).val = g.val - 1 := by simp [heldGate, h]
    unfold gateSmallerSide
    rw [atGate]
    have bound := g.isLt
    omega
  · have same : heldGate p g = g := Fin.ext (by simp [heldGate, h])
    rw [same]

private theorem gateCost_le_held {n : ℕ} (p : Fin (n + 1)) (g : Fin n) (k : ℕ)
    (high : (n - 1) / 2 ≤ p.val) : gateCost k (heldGate p g) ≤ gateCost k g := by
  have depth := heldGate_depth p g high
  unfold gateCost
  split_ifs <;> omega

def staysRight {n : ℕ} (o : Order n) (x : Fin (n + 1)) : List (Fin n) → Prop
  | [] => True
  | g :: tail => (n - 1) / 2 ≤ (o.symm x).val ∧ staysRight (advance o g) x tail

/-- Holding a label at the right boundary while replaying a segment on its
right-half track never increases the critical cost of the surviving swaps. -/
theorem cost_holdRight {n : ℕ} (o : Order n) (x : Fin (n + 1)) (word : List (Fin n)) (k : ℕ)
    (high : staysRight o x word) :
    criticalCost k (holdRight o x word) + touchedCost o x k word ≤ criticalCost k word := by
  induction word generalizing o with
  | nil => simp [holdRight, criticalCost, touchedCost]
  | cons g tail ih =>
    have step := ih (advance o g) high.2
    by_cases hit : touches o x g
    · simp only [holdRight, touchedCost, ite_eq_left hit] at ⊢
      simp only [criticalCost, List.map_cons, List.sum_cons] at step ⊢
      omega
    · have bound := gateCost_le_held (o.symm x) g k high.1
      simp only [holdRight, touchedCost, ite_eq_right hit, Nat.zero_add] at ⊢
      simp only [criticalCost, List.map_cons, List.sum_cons] at step ⊢
      omega

/-- Gates along a monotone path from rank `a` to rank `a + len`. -/
def moveWord {n : ℕ} (a len : ℕ) (h : a + len ≤ n) : List (Fin n) :=
  List.ofFn fun i : Fin len => ⟨a + i.val, by have := i.isLt; omega⟩

theorem moveWord_cons {n : ℕ} (a len : ℕ) (h : a + (len + 1) ≤ n) :
    moveWord a (len + 1) h = (⟨a, by omega⟩ : Fin n) :: moveWord (a + 1) len (by omega) := by
  unfold moveWord
  rw [List.ofFn_succ]
  change ((⟨a, by omega⟩ : Fin n) :: List.ofFn (fun i : Fin len => ⟨a + i.succ.val, by omega⟩)) = _
  have tail : (fun i : Fin len => (⟨a + i.succ.val, by omega⟩ : Fin n)) =
      fun i : Fin len => ⟨a + 1 + i.val, by omega⟩ := by
    funext i
    exact Fin.ext (by change a + (i.val + 1) = a + 1 + i.val; omega)
  rw [tail]

theorem moveWord_concat {n : ℕ} (a len : ℕ) (h : a + (len + 1) ≤ n) :
    moveWord a (len + 1) h = moveWord a len (by omega) ++ [⟨a + len, by omega⟩] := by
  unfold moveWord
  rw [List.ofFn_succ']
  simp [List.concat_eq_append]

theorem run_moveWord {n : ℕ} (a len : ℕ) (h : a + len ≤ n) (x : Fin (n + 1))
    (o : Equiv.Perm (Fin n)) :
    run (insertLabel ⟨a, by omega⟩ x o) (moveWord a len h) =
      insertLabel ⟨a + len, by omega⟩ x o := by
  induction len generalizing a with
  | zero => rfl
  | succ len ih =>
    rw [moveWord_cons, run_cons]
    let g : Fin n := ⟨a, by omega⟩
    change run (advance (insertLabel g.castSucc x o) g) (moveWord (a + 1) len (by omega)) = _
    rw [advance_insertLabel]
    change run (insertLabel ⟨a + 1, by omega⟩ x o) (moveWord (a + 1) len (by omega)) = _
    rw [ih (a + 1) (by omega)]
    exact congrArg (fun p => insertLabel p x o) (Fin.ext (by change a + 1 + len = a + (len + 1); omega))

theorem run_reverse {n : ℕ} (o : Order n) (word : List (Fin n)) :
    run (run o word) word.reverse = o := by
  induction word generalizing o with
  | nil => rfl
  | cons g tail ih =>
    simp only [List.reverse_cons, run_append, run_cons, ih, run_nil]
    apply Equiv.ext
    intro i
    simp [advance, Equiv.swap_apply_self]

theorem run_moveWord_left {n : ℕ} (a len : ℕ) (h : a + len ≤ n) (x : Fin (n + 1))
    (o : Equiv.Perm (Fin n)) :
    run (insertLabel ⟨a + len, by omega⟩ x o) (moveWord a len h).reverse =
      insertLabel ⟨a, by omega⟩ x o := by
  rw [← run_moveWord a len h x o, run_reverse]

theorem criticalCost_append {n : ℕ} (k : ℕ) (u v : List (Fin n)) :
    criticalCost k (u ++ v) = criticalCost k u + criticalCost k v := by
  simp [criticalCost, List.sum_append]

theorem criticalCost_reverse {n : ℕ} (k : ℕ) (word : List (Fin n)) :
    criticalCost k word.reverse = criticalCost k word := by
  simp [criticalCost]

theorem criticalCost_moveWord_shift_left {n : ℕ} (k a len : ℕ) (h : a + 1 + len ≤ n)
    (high : (n - 1) / 2 ≤ a) :
    criticalCost k (moveWord (n := n) a len (by omega)) ≤ criticalCost k (moveWord (a + 1) len h) := by
  induction len generalizing a with
  | zero => simp [moveWord, criticalCost]
  | succ len ih =>
    rw [moveWord_cons a len, moveWord_cons (a + 1) len]
    have rest := ih (a + 1) (by omega) (by omega)
    let g : Fin n := ⟨a + 1, by omega⟩
    let p : Fin (n + 1) := ⟨a, by omega⟩
    have same : heldGate p g = ⟨a, by omega⟩ := Fin.ext (by simp [heldGate, p, g])
    have head := gateCost_le_held p g k high
    rw [same] at head
    change gateCost k (⟨a, by omega⟩ : Fin n) ≤ gateCost k ⟨a + 1, by omega⟩ at head
    simp only [criticalCost, List.map_cons, List.sum_cons] at rest ⊢
    exact Nat.add_le_add head rest

theorem run_take_succ {n : ℕ} (o : Order n) (word : List (Fin n)) (i : Fin word.length) :
    run o (word.take (i.val + 1)) = advance (run o (word.take i.val)) word[i.val] := by
  rw [List.take_add_one, List.getElem?_eq_getElem i.isLt, Option.toList_some, run_append]
  rfl

theorem criticalCost_trace {n m : ℕ} (trace : AllowableHalfPeriod n m) (k : ℕ) :
    criticalCost k (List.ofFn trace.gate) = criticalGateCount trace k := by
  rw [criticalCost, List.map_ofFn, List.sum_ofFn, criticalGateCount, Finset.card_filter]
  rfl

private def pairAt {n : ℕ} (o : Order n) (g : Fin n) : Finset (Fin (n + 1)) :=
  {o g.castSucc, o g.succ}

private theorem advance_relative {n : ℕ} (o : Order n) (g : Fin n) (x y : Fin (n + 1))
    (off : pairAt o g ≠ {x, y}) :
    (advance o g).symm x < (advance o g).symm y ↔ o.symm x < o.symm y := by
  have inv (z : Fin (n + 1)) : (advance o g).symm z =
      Equiv.swap g.castSucc g.succ (o.symm z) := by simp [advance, Equiv.symm_swap]
  rw [inv, inv, adjacent_order]
  split_ifs with pairMatch
  · exfalso
    apply off
    rcases pairMatch with ⟨h, k⟩ | ⟨h, k⟩
    · rw [pairAt, ← (o.symm_apply_eq.mp h), ← (o.symm_apply_eq.mp k)]
    · rw [pairAt, ← (o.symm_apply_eq.mp k), ← (o.symm_apply_eq.mp h), Finset.pair_comm]
  · rfl

private theorem reversing_word_covers {n : ℕ} (o : Order n) (word : List (Fin n))
    (reverses : ∀ i, run o word i = o i.rev) (x y : Fin (n + 1)) (ne : x ≠ y) :
    ∃ t : Fin word.length, pairAt (run o (word.take t.val)) word[t.val] = {x, y} := by
  by_contra! absent
  have stable (j : ℕ) (hj : j ≤ word.length) :
      (run o (word.take j)).symm x < (run o (word.take j)).symm y ↔ o.symm x < o.symm y := by
    induction j with
    | zero => rfl
    | succ j ih =>
      let t : Fin word.length := ⟨j, by omega⟩
      have step := run_take_succ o word t
      change run o (word.take (j + 1)) = advance (run o (word.take j)) word[j] at step
      rw [step]
      exact (advance_relative _ _ x y (absent t)).trans (ih (by omega))
  have final := stable word.length le_rfl
  rw [List.take_length] at final
  have inv (z : Fin (n + 1)) : (run o word).symm z = (o.symm z).rev := by
    apply (run o word).symm_apply_eq.mpr
    rw [reverses, Fin.rev_rev, Equiv.apply_symm_apply]
  rw [inv x, inv y, Fin.rev_lt_rev] at final
  have distinct : o.symm x ≠ o.symm y := fun eq => ne (o.symm.injective eq)
  rcases lt_or_gt_of_ne distinct with h | h
  · exact (not_lt_of_ge h.le) (final.mpr h)
  · exact (not_lt_of_ge h.le) (final.mp h)

/-- A reversing gate word of the original length is a half-period. Reversal
forces each pair to occur, and matching lengths rules out a repeated pair. -/
theorem exists_trace_of_word {n m : ℕ} (reference : AllowableHalfPeriod n m) (o : Order n)
    (word : List (Fin n)) (length : word.length = m) (reverses : ∀ i, run o word i = o i.rev) :
    ∃ trace : AllowableHalfPeriod n m, trace.order 0 = o ∧
      (∀ t : Fin m, trace.gate t = word[t.val]'(by rw [length]; exact t.isLt)) ∧
      ∀ k, criticalGateCount trace k = criticalCost k word := by
  subst m
  let orders (t : Fin (word.length + 1)) := run o (word.take t.val)
  let gates (t : Fin word.length) := word[t.val]
  let pairs (t : Fin word.length) := pairAt (orders t.castSucc) (gates t)
  have cover (x y : Fin (n + 1)) (ne : x ≠ y) : ∃ t, pairs t = {x, y} :=
    reversing_word_covers o word reverses x y ne
  have match_exists (t : Fin word.length) : ∃ j, reference.swappedPair j = pairs t := by
    have ne : (orders t.castSucc) (gates t).castSucc ≠ (orders t.castSucc) (gates t).succ := by
      intro h
      have eq := congrArg Fin.val ((orders t.castSucc).injective h)
      simp at eq
    exact reference.eachPair _ _ ne
  let matchStep (t : Fin word.length) := Classical.choose (match_exists t)
  have match_pair (t : Fin word.length) : reference.swappedPair (matchStep t) = pairs t :=
    Classical.choose_spec (match_exists t)
  have surj : Function.Surjective matchStep := by
    intro j
    have ne : reference.order j.castSucc (reference.gate j).castSucc ≠
        reference.order j.castSucc (reference.gate j).succ := by
      intro h
      have eq := congrArg Fin.val ((reference.order j.castSucc).injective h)
      simp at eq
    obtain ⟨t, ht⟩ := cover _ _ ne
    exact ⟨t, reference.noRepeat ((match_pair t).trans ht)⟩
  have injective := Finite.injective_iff_surjective.mpr surj
  let trace : AllowableHalfPeriod n word.length := {
    order := orders
    gate := gates
    adjacent := by
      intro t i
      exact congrArg (fun p : Order n => p i) (run_take_succ o word t)
    reversal := by
      intro i
      change run o (word.take word.length) i = o i.rev
      rw [List.take_length, reverses]
    noRepeat := by
      intro t u eq
      apply injective
      apply reference.noRepeat
      exact (match_pair t).trans (eq.trans (match_pair u).symm)
    eachPair := cover }
  refine ⟨trace, rfl, fun _ => rfl, ?_⟩
  intro k
  rw [← criticalCost_trace trace]
  exact congrArg (criticalCost k) List.ofFn_getElem

theorem gateCost_full {n : ℕ} (g : Fin n) : gateCost n g = 1 := by
  unfold gateCost gateSmallerSide
  rw [ite_eq_left (lt_of_le_of_lt (min_le_left _ _) g.isLt)]

theorem criticalCost_full {n : ℕ} (word : List (Fin n)) : criticalCost n word = word.length := by
  induction word with
  | nil => rfl
  | cons g tail ih =>
    change gateCost n g + criticalCost n tail = tail.length + 1
    rw [gateCost_full, ih, Nat.add_comm]

theorem length_holdRight {n : ℕ} (o : Order n) (x : Fin (n + 1)) (word : List (Fin n)) :
    (holdRight o x word).length + touchedCost o x n word = word.length := by
  induction word generalizing o with
  | nil => rfl
  | cons g tail ih =>
    have shorter := ih (advance o g)
    by_cases hit : touches o x g
    · simp only [holdRight, touchedCost, ite_eq_left hit, gateCost_full, List.length_cons]
      omega
    · simp only [holdRight, touchedCost, ite_eq_right hit, List.length_cons, Nat.zero_add]
      omega

def direction {n : ℕ} (right : Bool) (o : Order n) (x : Fin (n + 1)) : List (Fin n) → Prop
  | [] => True
  | g :: tail => (touches o x g → x = o (if right then g.castSucc else g.succ)) ∧
    direction right (advance o g) x tail

def prefixCost {n : ℕ} (k : ℕ) (p : Fin (n + 1)) : ℕ :=
  criticalCost k (moveWord (n := n) 0 p.val (by have := p.isLt; omega))

theorem prefixCost_succ {n : ℕ} (k : ℕ) (g : Fin n) :
    prefixCost k g.succ = prefixCost k g.castSucc + gateCost k g := by
  unfold prefixCost
  change criticalCost k (moveWord 0 (g.val + 1) (by omega)) = _
  rw [moveWord_concat, criticalCost_append]
  change criticalCost k (moveWord 0 g.val (by omega)) + gateCost k ⟨0 + g.val, by omega⟩ = _
  have eq : (⟨0 + g.val, by omega⟩ : Fin n) = g := Fin.ext (by simp)
  rw [eq]
  rfl

theorem prefixCost_add {n : ℕ} (k a len : ℕ) (h : a + len ≤ n) :
    prefixCost k (⟨a + len, by omega⟩ : Fin (n + 1)) =
      prefixCost k (⟨a, by omega⟩ : Fin (n + 1)) + criticalCost k (moveWord a len h) := by
  unfold prefixCost moveWord
  rw [List.ofFn_add, criticalCost_append]
  simp only [Fin.val_castLE, Fin.val_natAdd, Nat.zero_add]

theorem advance_position {n : ℕ} (o : Order n) (x : Fin (n + 1)) (g : Fin n) :
    (advance o g).symm x = Equiv.swap g.castSucc g.succ (o.symm x) := by
  simp [advance, Equiv.symm_swap]

theorem touchedCost_direction {n : ℕ} (right : Bool) (o : Order n) (x : Fin (n + 1))
    (word : List (Fin n)) (k : ℕ) (direct : direction right o x word) :
    (if right then prefixCost k ((run o word).symm x) else prefixCost k (o.symm x)) =
      (if right then prefixCost k (o.symm x) else prefixCost k ((run o word).symm x)) +
        touchedCost o x k word := by
  induction word generalizing o with
  | nil => cases right <;> rfl
  | cons g tail ih =>
    have tailCost := ih (advance o g) direct.2
    simp only [run_cons, touchedCost]
    by_cases hit : touches o x g
    · have starts := o.symm_apply_eq.mpr (direct.1 hit)
      simp only [ite_eq_left hit]
      cases right
      · change o.symm x = g.succ at starts
        have next : (advance o g).symm x = g.castSucc := by
          rw [advance_position, starts, Equiv.swap_apply_right]
        simp only [Bool.false_eq_true, ↓reduceIte, starts, next] at tailCost ⊢
        have cost := prefixCost_succ k g
        omega
      · change o.symm x = g.castSucc at starts
        have next : (advance o g).symm x = g.succ := by
          rw [advance_position, starts, Equiv.swap_apply_left]
        simp only [↓reduceIte, starts, next] at tailCost ⊢
        have cost := prefixCost_succ k g
        omega
    · have still : (advance o g).symm x = o.symm x := by
        rw [advance_position, Equiv.swap_apply_of_ne_of_ne]
        · exact fun eq => hit (Or.inl (o.symm_apply_eq.mp eq))
        · exact fun eq => hit (Or.inr (o.symm_apply_eq.mp eq))
      simp only [still] at tailCost
      simpa only [ite_eq_right hit, Nat.zero_add] using tailCost

theorem touchedCost_right {n : ℕ} (o : Order n) (x : Fin (n + 1)) (word : List (Fin n))
    (k : ℕ) (direct : direction true o x word) (a len : ℕ) (h : a + len ≤ n)
    (start : (o.symm x).val = a) (finish : ((run o word).symm x).val = a + len) :
    touchedCost o x k word = criticalCost k (moveWord a len h) := by
  have cost := touchedCost_direction true o x word k direct
  have first : o.symm x = ⟨a, by omega⟩ := Fin.ext start
  have last : (run o word).symm x = ⟨a + len, by omega⟩ := Fin.ext finish
  simp only [↓reduceIte, first, last, prefixCost_add k a len h] at cost
  omega

theorem touchedCost_left {n : ℕ} (o : Order n) (x : Fin (n + 1)) (word : List (Fin n))
    (k : ℕ) (direct : direction false o x word) (a len : ℕ) (h : a + len ≤ n)
    (start : (o.symm x).val = a + len) (finish : ((run o word).symm x).val = a) :
    touchedCost o x k word = criticalCost k (moveWord a len h) := by
  have cost := touchedCost_direction false o x word k direct
  have first : o.symm x = ⟨a + len, by omega⟩ := Fin.ext start
  have last : (run o word).symm x = ⟨a, by omega⟩ := Fin.ext finish
  simp only [Bool.false_eq_true, ↓reduceIte, first, last, prefixCost_add k a len h] at cost
  omega

def moveLabel {n : ℕ} (o : Order n) (x : Fin (n + 1)) (p : Fin (n + 1)) : Order n :=
  insertLabel p x (omitLabel o x)

@[simp] theorem moveLabel_position {n : ℕ} (o : Order n) (x p : Fin (n + 1)) :
    (moveLabel o x p).symm x = p :=
  (moveLabel o x p).symm_apply_eq.mpr (insertLabel_at _ _ _).symm

private theorem val_succAbove {n : ℕ} (p : Fin (n + 1)) (i : Fin n) :
    (p.succAbove i).val = if i.val < p.val then i.val else i.val + 1 := by
  by_cases h : i.val < p.val
  · rw [Fin.succAbove_of_castSucc_lt _ _ h, ite_eq_left h, Fin.val_castSucc]
  · rw [Fin.succAbove_of_le_castSucc _ _ (show p ≤ i.castSucc from Nat.le_of_not_gt h),
      ite_eq_right h, Fin.val_succ]

private def movedRank (oldPos newPos rank : ℕ) : ℕ :=
  let retained := if rank < oldPos then rank else rank - 1
  if retained < newPos then retained else retained + 1

theorem moveLabel_other_rank {n : ℕ} (o : Order n) {x y : Fin (n + 1)} (p : Fin (n + 1))
    (other : y ≠ x) : ((moveLabel o x p).symm y).val =
      movedRank (o.symm x).val p.val (o.symm y).val := by
  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq other
  let i := (omitLabel o x).symm j
  have after : (moveLabel o x p).symm (x.succAbove j) = p.succAbove i := by
    apply (moveLabel o x p).symm_apply_eq.mpr
    change _ = insertLabel p x (omitLabel o x) (p.succAbove i)
    rw [insertLabel_succAbove, Equiv.apply_symm_apply]
  have before : o.symm (x.succAbove j) = (o.symm x).succAbove i := by
    apply o.symm_apply_eq.mpr
    rw [← omitLabel_rank, Equiv.apply_symm_apply]
  rw [after, before, val_succAbove, val_succAbove, movedRank]
  split_ifs <;> omega

theorem moveLabel_last_other_rank {n : ℕ} (o : Order n) {x y : Fin (n + 1)} (other : y ≠ x) :
    ((moveLabel o x (Fin.last n)).symm y).val =
      if o.symm y < o.symm x then (o.symm y).val else (o.symm y).val - 1 := by
  rw [moveLabel_other_rank o _ other]
  unfold movedRank
  simp only [Fin.val_last, Fin.lt_def]
  have ne : (o.symm y).val ≠ (o.symm x).val := fun h => other (o.symm.injective (Fin.ext h))
  split_ifs <;> omega

/-- Moving the right label to the boundary, moving the left label past it,
and restoring the right label to its shortened rank leaves the same order
as moving the left label alone to the boundary. -/
theorem moveLabel_splice {n : ℕ} (o : Order n) (x y : Fin (n + 1))
    (ordered : o.symm x < o.symm y) :
    moveLabel (moveLabel (moveLabel o y (Fin.last n)) x (Fin.last n)) y
      ⟨(o.symm y).val - 1, by have := (o.symm y).isLt; omega⟩ =
      moveLabel o x (Fin.last n) := by
  let A := moveLabel o y (Fin.last n)
  let B := moveLabel A x (Fin.last n)
  let q : Fin (n + 1) := ⟨(o.symm y).val - 1, by have := (o.symm y).isLt; omega⟩
  have xy : x ≠ y := fun eq => ordered.ne (congrArg o.symm eq)
  have arX : (A.symm x).val = (o.symm x).val := by
    rw [show (A.symm x).val = _ from moveLabel_last_other_rank o xy, ite_eq_left ordered]
  have arY : A.symm y = Fin.last n := moveLabel_position _ _ _
  have brX : B.symm x = Fin.last n := moveLabel_position _ _ _
  have brY : (B.symm y).val = n - 1 := by
    change ((moveLabel A x (Fin.last n)).symm y).val = _
    rw [moveLabel_last_other_rank A xy.symm, arY, ite_eq_right (not_lt_of_ge (Fin.le_last _))]
    rfl
  have eq : (moveLabel B y q).symm = (moveLabel o x (Fin.last n)).symm := by
    apply Equiv.ext
    intro z
    apply Fin.ext
    by_cases yz : z = y
    · subst z
      rw [moveLabel_position, moveLabel_last_other_rank o xy.symm, ite_eq_right (not_lt_of_ge ordered.le)]
    by_cases xz : z = x
    · subst z
      rw [moveLabel_other_rank B q xy, brY, brX, moveLabel_position]
      change movedRank (n - 1) ((o.symm y).val - 1) n = n
      have yBound := (o.symm y).isLt
      unfold movedRank
      dsimp only
      change (o.symm x).val < (o.symm y).val at ordered
      split_ifs <;> omega
    · have a : (A.symm z).val = if o.symm z < o.symm y then (o.symm z).val else (o.symm z).val - 1 :=
        moveLabel_last_other_rank o yz
      have b : (B.symm z).val = if A.symm z < A.symm x then (A.symm z).val else (A.symm z).val - 1 :=
        moveLabel_last_other_rank A xz
      simp only [Fin.lt_def] at a b ordered
      rw [arX, a] at b
      rw [moveLabel_other_rank B q yz, moveLabel_last_other_rank o xz, brY, b]
      have distinctX : (o.symm z).val ≠ (o.symm x).val := fun h => xz (o.symm.injective (Fin.ext h))
      have distinctY : (o.symm z).val ≠ (o.symm y).val := fun h => yz (o.symm.injective (Fin.ext h))
      have yBound := (o.symm y).isLt
      have zBound := (o.symm z).isLt
      simp only [movedRank, q, Fin.lt_def]
      split_ifs <;> omega
  exact congrArg Equiv.symm eq

end GateWord
end HalvingLines
