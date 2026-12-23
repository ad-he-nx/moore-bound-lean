module
-- Adapted from Qiyuan (Alex) Gu’s CFree for Lean 4.35.0. See NOTICE.md and licenses/Apache-2.0.txt.

public import CFree.Theorem2.CounterMachine

@[expose] public section

set_option backward.privateInPublic true


/-!
# Section 3.2: Counter Machine Lemma (Lemma 3.1) and Infinite-Branch Runs

This module proves:
- `wrap_infRun_countable`: If `D` is a well-founded tree, then `InfRun sub.wrap` is countable.
- `wrap_branch_runs`: If `D` has an infinite branch, there is a family `runs : (ℕ → Bool) → InfRun sub.wrap`
  whose instruction-stream map `β ↦ (runs β).arr` is injective.
-/

namespace CFree

namespace TreeSubroutine

variable {D : List ℕ → Bool}

/-- The fixed 28-element prefix of `wrapArrows`. -/
def wrapBase (sub : TreeSubroutine D) : List (Arrow sub.wrapNumStates sub.numRegs) :=
  [ ⟨sub.stSub sub.accept, sub.stE, .noop⟩,
    ⟨sub.stSub sub.accept, sub.stE, .noop⟩,
    ⟨sub.stChoice, sub.stAppDbl1, .noop⟩,
    ⟨sub.stChoice, sub.stChoice, .inc sub.regV⟩,
    ⟨sub.stE, sub.stClear 1 (by have := sub.hRegs; omega), .noop⟩,
    ⟨sub.stXferA1, sub.stXferA1Inc, .dec sub.regA⟩,
    ⟨sub.stXferA1Inc, sub.stXferA1, .inc sub.regV⟩,
    ⟨sub.stXferA1, sub.stXfer1A, .isZero sub.regA⟩,
    ⟨sub.stXfer1A, sub.stXfer1AInc, .dec sub.regV⟩,
    ⟨sub.stXfer1AInc, sub.stXfer1A, .inc sub.regA⟩,
    ⟨sub.stXfer1A, sub.stChoice, .isZero sub.regV⟩,
    ⟨sub.stAppDbl1, sub.stAppDbl1a, .dec sub.regA⟩,
    ⟨sub.stAppDbl1a, sub.stAppDbl1b, .inc sub.regT⟩,
    ⟨sub.stAppDbl1b, sub.stAppDbl1, .inc sub.regT⟩,
    ⟨sub.stAppDbl1, sub.stAppAdd1, .isZero sub.regA⟩,
    ⟨sub.stAppAdd1, sub.stAppBack1, .inc sub.regT⟩,
    ⟨sub.stAppBack1, sub.stAppBack1a, .dec sub.regT⟩,
    ⟨sub.stAppBack1a, sub.stAppBack1, .inc sub.regA⟩,
    ⟨sub.stAppBack1, sub.stAppLoopV, .isZero sub.regT⟩,
    ⟨sub.stAppLoopV, sub.stAppDbl2, .dec sub.regV⟩,
    ⟨sub.stAppLoopV, sub.stSub sub.start, .isZero sub.regV⟩,
    ⟨sub.stAppDbl2, sub.stAppDbl2a, .dec sub.regA⟩,
    ⟨sub.stAppDbl2a, sub.stAppDbl2b, .inc sub.regT⟩,
    ⟨sub.stAppDbl2b, sub.stAppDbl2, .inc sub.regT⟩,
    ⟨sub.stAppDbl2, sub.stAppBack2, .isZero sub.regA⟩,
    ⟨sub.stAppBack2, sub.stAppBack2a, .dec sub.regT⟩,
    ⟨sub.stAppBack2a, sub.stAppBack2, .inc sub.regA⟩,
    ⟨sub.stAppBack2, sub.stAppLoopV, .isZero sub.regT⟩ ]

/-- The lifted subroutine arrows suffix of `wrapArrows`. -/
def liftedSubArrows (sub : TreeSubroutine D) : List (Arrow sub.wrapNumStates sub.numRegs) :=
  sub.arrows.map fun a => ⟨sub.stSub a.src, sub.stSub a.dst, a.op⟩

lemma wrapBase_length (sub : TreeSubroutine D) : sub.wrapBase.length = 28 := rfl

lemma wrapArrows_eq (sub : TreeSubroutine D) :
    sub.wrapArrows = sub.wrapBase ++ sub.clearArrows ++ sub.liftedSubArrows := rfl

/-- Helper for the target state of `clear r` on zero. -/
def clearNext (sub : TreeSubroutine D) (r : ℕ) : Fin sub.wrapNumStates :=
  if h : r + 1 < sub.numRegs then sub.stClear (r + 1) h else sub.stXferA1

lemma clearArrows_length (sub : TreeSubroutine D) :
    sub.clearArrows.length = 2 * (sub.numRegs - 1) := by
  unfold clearArrows
  rw [List.length_flatMap]
  have hmap : (List.finRange (sub.numRegs - 1)).map (fun i =>
      let r : ℕ := i.1 + 1
      have hr : r < sub.numRegs := by omega
      let cur : Fin sub.wrapNumStates := sub.stClear r hr
      let nxt : Fin sub.wrapNumStates :=
        if h : r + 1 < sub.numRegs then sub.stClear (r + 1) h else sub.stXferA1
      ([⟨cur, cur, .dec ⟨r, hr⟩⟩, ⟨cur, nxt, .isZero ⟨r, hr⟩⟩] :
        List (Arrow sub.wrapNumStates sub.numRegs)).length) =
      List.replicate (sub.numRegs - 1) 2 := by
    apply List.ext_getElem
    · simp
    · intro k _ _
      simp
  rw [hmap, List.sum_replicate, smul_eq_mul, Nat.mul_comm]

private lemma list_flatMap_eq_flatten_map {α β : Type*} (l : List α) (f : α → List β) :
    l.flatMap f = (l.map f).flatten := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [List.flatMap_cons, ih]

private lemma getElem_flatten_two {α : Type*} (L : List (List α)) (hL : ∀ x ∈ L, x.length = 2)
    (j : ℕ) (hj : j < L.flatten.length) :
    L.flatten[j]'hj =
      (L[j / 2]'(by
        have hfl : L.flatten.length = 2 * L.length := by
          rw [List.length_flatten]
          have : L.map List.length = List.replicate L.length 2 := by
            apply List.ext_getElem
            · simp
            · intro idx h1 _
              simp [hL _ (List.getElem_mem (by simpa using h1))]
          rw [this, List.sum_replicate, smul_eq_mul, Nat.mul_comm]
        omega))[j % 2]'(by rw [hL _ (List.getElem_mem _)]; omega) := by
  induction L generalizing j with
  | nil => simp at hj
  | cons x xs ih =>
    have hx : x.length = 2 := hL x (by simp)
    by_cases hj2 : j < 2
    · have hdiv : j / 2 = 0 := Nat.div_eq_of_lt hj2
      have hmod : j % 2 = j := Nat.mod_eq_of_lt hj2
      simp only [List.flatten_cons]
      rw [List.getElem_append_left (by omega)]
      simp [hdiv, hmod]
    · simp only [List.flatten_cons]
      rw [List.getElem_append_right (by omega)]
      have hj' : j - 2 < xs.flatten.length := by
        simp only [List.flatten_cons, List.length_append, hx] at hj; omega
      have hsub : xs.flatten[j - x.length]'(by omega) = xs.flatten[j - 2]'hj' := by
        congr 1; omega
      rw [hsub, ih (fun y hy => hL y (by simp [hy])) (j - 2) hj']
      have hdiv : j / 2 = (j - 2) / 2 + 1 := by omega
      have hmod : (j - 2) % 2 = j % 2 := by omega
      simp only [hdiv, List.getElem_cons_succ]
      congr 1

lemma clearArrows_getElem (sub : TreeSubroutine D) (k : ℕ) (hk : k < sub.clearArrows.length) :
    let r : ℕ := k / 2 + 1
    have hr : r < sub.numRegs := by
      have := sub.clearArrows_length; omega
    sub.clearArrows[k]'hk =
      if k % 2 = 0 then
        ⟨sub.stClear r hr, sub.stClear r hr, .dec ⟨r, hr⟩⟩
      else
        ⟨sub.stClear r hr, sub.clearNext r, .isZero ⟨r, hr⟩⟩ := by
  have hlen := sub.clearArrows_length
  let f : Fin (sub.numRegs - 1) → List (Arrow sub.wrapNumStates sub.numRegs) := fun i =>
    let r : ℕ := i.1 + 1
    have hr : r < sub.numRegs := by omega
    [⟨sub.stClear r hr, sub.stClear r hr, .dec ⟨r, hr⟩⟩,
     ⟨sub.stClear r hr, sub.clearNext r, .isZero ⟨r, hr⟩⟩]
  have hflat : sub.clearArrows = ((List.finRange (sub.numRegs - 1)).map f).flatten := by
    unfold clearArrows
    exact list_flatMap_eq_flatten_map _ f
  have hspec := getElem_flatten_two ((List.finRange (sub.numRegs - 1)).map f)
    (by intro x hx; rw [List.mem_map] at hx; rcases hx with ⟨i, _, rfl⟩; rfl)
    k (by rwa [← hflat])
  have heq : sub.clearArrows[k]'hk =
      ((List.finRange (sub.numRegs - 1)).map f).flatten[k]'(by rwa [← hflat]) := by
    congr 1
  rw [heq, hspec]
  simp only [List.getElem_map, List.getElem_finRange, f]
  by_cases hev : k % 2 = 0
  · simp [hev]
  · have hmod : k % 2 = 1 := by omega
    simp [hmod]

lemma wrapArrows_length (sub : TreeSubroutine D) :
    sub.wrapArrows.length = 28 + 2 * (sub.numRegs - 1) + sub.arrows.length := by
  rw [wrapArrows_eq, List.length_append, List.length_append, wrapBase_length, clearArrows_length]
  simp [liftedSubArrows]

lemma wrapArrows_getElem_base (sub : TreeSubroutine D) (i : ℕ) (hi : i < 28)
    (h : i < sub.wrapArrows.length) :
    sub.wrapArrows[i]'h = sub.wrapBase[i]'(by rw [wrapBase_length]; exact hi) := by
  have h1 : (sub.wrapBase ++ sub.clearArrows ++ sub.liftedSubArrows)[i]'(by
      rw [← wrapArrows_eq]; exact h) =
      sub.wrapBase[i]'(by rw [wrapBase_length]; exact hi) := by
    rw [List.getElem_append_left (by rw [List.length_append, wrapBase_length]; omega)]
    rw [List.getElem_append_left (by rw [wrapBase_length]; exact hi)]
  exact h1

lemma wrapArrows_getElem_clear (sub : TreeSubroutine D) (i : ℕ)
    (hlo : 28 ≤ i) (hhi : i < 28 + 2 * (sub.numRegs - 1))
    (h : i < sub.wrapArrows.length) :
    sub.wrapArrows[i]'h = sub.clearArrows[i - 28]'(by rw [clearArrows_length]; omega) := by
  have h1 : (sub.wrapBase ++ sub.clearArrows ++ sub.liftedSubArrows)[i]'(by
      rw [← wrapArrows_eq]; exact h) =
      sub.clearArrows[i - 28]'(by rw [clearArrows_length]; omega) := by
    rw [List.getElem_append_left (by rw [List.length_append, wrapBase_length, clearArrows_length]; exact hhi)]
    rw [List.getElem_append_right (by rw [wrapBase_length]; exact hlo)]
    congr 1
  exact h1

lemma wrapArrows_getElem_sub (sub : TreeSubroutine D) (i : ℕ)
    (hlo : 28 + 2 * (sub.numRegs - 1) ≤ i)
    (h : i < sub.wrapArrows.length) :
    let j := i - (28 + 2 * (sub.numRegs - 1))
    have hj : j < sub.arrows.length := by
      have := sub.wrapArrows_length; omega
    sub.wrapArrows[i]'h =
      ⟨sub.stSub (sub.arrows[j]'hj).src, sub.stSub (sub.arrows[j]'hj).dst, (sub.arrows[j]'hj).op⟩ := by
  dsimp only
  have hlen : (sub.wrapBase ++ sub.clearArrows).length = 28 + 2 * (sub.numRegs - 1) := by
    rw [List.length_append, wrapBase_length, clearArrows_length]
  have h1 : (sub.wrapBase ++ sub.clearArrows ++ sub.liftedSubArrows)[i]'(by
      rw [← wrapArrows_eq]; exact h) =
      sub.liftedSubArrows[i - (sub.wrapBase ++ sub.clearArrows).length]'(by
        have := sub.wrapArrows_length; simp [liftedSubArrows, hlen]; omega) :=
    List.getElem_append_right (by rw [hlen]; exact hlo)
  refine h1.trans ?_
  simp only [liftedSubArrows, List.getElem_map]
  congr 2 <;> simp [hlen]

/-- Classification of every arrow in `sub.wrapArrows` into base (0..27), clear, or lifted sub. -/
lemma wrapArrow_cases (sub : TreeSubroutine D) (idx : Fin sub.wrapArrows.length) :
    (∃ h : idx.1 < 28, sub.wrapArrows[idx] = sub.wrapBase[idx.1]'(by rw [wrapBase_length]; exact h)) ∨
    (∃ (r : ℕ) (_ : 1 ≤ r) (hr2 : r < sub.numRegs),
      (idx.1 = 28 + 2 * (r - 1) ∧
        sub.wrapArrows[idx] = ⟨sub.stClear r hr2, sub.stClear r hr2, .dec ⟨r, hr2⟩⟩) ∨
      (idx.1 = 28 + 2 * (r - 1) + 1 ∧
        sub.wrapArrows[idx] = ⟨sub.stClear r hr2, sub.clearNext r, .isZero ⟨r, hr2⟩⟩)) ∨
    (∃ j : Fin sub.arrows.length,
      idx.1 = 28 + 2 * (sub.numRegs - 1) + j.1 ∧
      sub.wrapArrows[idx] =
        ⟨sub.stSub (sub.arrows[j]).src, sub.stSub (sub.arrows[j]).dst, (sub.arrows[j]).op⟩) := by
  have hlen := sub.wrapArrows_length
  by_cases h1 : idx.1 < 28
  · exact Or.inl ⟨h1, sub.wrapArrows_getElem_base idx.1 h1 idx.2⟩
  · by_cases h2 : idx.1 < 28 + 2 * (sub.numRegs - 1)
    · right; left
      let k := idx.1 - 28
      have hk : k < sub.clearArrows.length := by rw [clearArrows_length]; omega
      let r := k / 2 + 1
      have hr1 : 1 ≤ r := by omega
      have hr2 : r < sub.numRegs := by omega
      refine ⟨r, hr1, hr2, ?_⟩
      have hget : sub.wrapArrows[idx] = sub.clearArrows[k]'hk :=
        sub.wrapArrows_getElem_clear idx.1 (by omega) h2 idx.2
      have hcl := sub.clearArrows_getElem k hk
      by_cases hev : k % 2 = 0
      · left
        refine ⟨by omega, ?_⟩
        rw [hget]
        simpa [k, r, hev] using hcl
      · right
        refine ⟨by omega, ?_⟩
        rw [hget]
        simpa [k, r, hev] using hcl
    · right; right
      let j : Fin sub.arrows.length := ⟨idx.1 - (28 + 2 * (sub.numRegs - 1)), by omega⟩
      refine ⟨j, by dsimp [j]; omega, ?_⟩
      exact sub.wrapArrows_getElem_sub idx.1 (by omega) idx.2

/-! ### Exact outgoing-arrow classification on `Fin sub.wrapNumStates × (Fin sub.numRegs → RegVal)` -/

/-- Convenience abbreviation matching `Config sub.wrap` transparently. -/
abbrev WrapCfg (sub : TreeSubroutine D) : Type :=
  Fin sub.wrapNumStates × (Fin sub.numRegs → RegVal)

lemma validStep_mid_in_base {sub : TreeSubroutine D} {idx : Fin sub.wrapArrows.length}
    {c c' : sub.WrapCfg} (h : (sub.wrapArrows[idx]).ValidStep c c')
    (hlo : sub.numRegs ≤ c.1.1) (hhi : c.1.1 < sub.numRegs + 17) :
    ∃ hi : idx.1 < 28, sub.wrapArrows[idx] = sub.wrapBase[idx.1]'(by rw [wrapBase_length]; exact hi) := by
  rcases sub.wrapArrow_cases idx with hbase | ⟨r', _, hr2', ⟨_, hEq⟩ | ⟨_, hEq⟩⟩ | ⟨j, _, hEq⟩
  · exact hbase
  · rw [hEq] at h
    have := congrArg Fin.val h.1; simp [stClear] at this; omega
  · rw [hEq] at h
    have := congrArg Fin.val h.1; simp [stClear] at this; omega
  · rw [hEq] at h
    have := congrArg Fin.val h.1; simp [stSub] at this; omega

lemma validStep_from_stE {sub : TreeSubroutine D} {idx : Fin sub.wrapArrows.length}
    {c c' : sub.WrapCfg} (h : (sub.wrapArrows[idx]).ValidStep c c') (hc : c.1 = sub.stE) :
    idx.1 = 4 ∧ c' = (sub.stClear 1 (by have := sub.hRegs; omega), c.2) := by
  have hRegs := sub.hRegs
  rcases sub.wrapArrow_cases idx with ⟨hi, hEq⟩ | ⟨r, _, hr2, ⟨_, hEq⟩ | ⟨_, hEq⟩⟩ | ⟨j, _, hEq⟩
  · rw [hEq] at h
    rcases idx with ⟨i, _⟩
    dsimp only at hi h ⊢
    interval_cases i
    all_goals
      simp only [wrapBase, List.getElem_cons_zero, List.getElem_cons_succ] at h
      try (have := congrArg Fin.val (hc.symm.trans h.1); simp only [stE, stSub, stChoice,
        stXferA1, stXferA1Inc, stXfer1A, stXfer1AInc, stAppDbl1, stAppDbl1a, stAppDbl1b,
        stAppAdd1, stAppBack1, stAppBack1a, stAppLoopV, stAppDbl2, stAppDbl2a, stAppDbl2b,
        stAppBack2, stAppBack2a] at this; omega)
    exact ⟨rfl, Prod.ext h.2.1 h.2.2⟩
  · rw [hEq] at h
    have := congrArg Fin.val (hc.symm.trans h.1); simp [stE, stClear] at this; omega
  · rw [hEq] at h
    have := congrArg Fin.val (hc.symm.trans h.1); simp [stE, stClear] at this; omega
  · rw [hEq] at h
    have := congrArg Fin.val (hc.symm.trans h.1); simp [stE, stSub] at this; omega

lemma validStep_from_stClear {sub : TreeSubroutine D} {idx : Fin sub.wrapArrows.length}
    {c c' : sub.WrapCfg} {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r < sub.numRegs)
    (h : (sub.wrapArrows[idx]).ValidStep c c') (hc : c.1 = sub.stClear r hr2) :
    (idx.1 = 28 + 2 * (r - 1) ∧ c'.1 = sub.stClear r hr2 ∧
      (RegOp.dec ⟨r, hr2⟩).ValidStep c.2 c'.2) ∨
    (idx.1 = 28 + 2 * (r - 1) + 1 ∧ c'.1 = sub.clearNext r ∧
      (RegOp.isZero ⟨r, hr2⟩).ValidStep c.2 c'.2) := by
  have hRegs := sub.hRegs
  rcases sub.wrapArrow_cases idx with ⟨hi, hEq⟩ | ⟨r', _, hr2', ⟨hidx, hEq⟩ | ⟨hidx, hEq⟩⟩ | ⟨j, _, hEq⟩
  · rw [hEq] at h
    rcases idx with ⟨i, _⟩
    dsimp only at hi h
    interval_cases i
    all_goals
      simp only [wrapBase, List.getElem_cons_zero, List.getElem_cons_succ] at h
      have := congrArg Fin.val (hc.symm.trans h.1)
      simp [stClear, stE, stSub, stChoice, stXferA1, stXferA1Inc, stXfer1A, stXfer1AInc,
        stAppDbl1, stAppDbl1a, stAppDbl1b, stAppAdd1, stAppBack1, stAppBack1a, stAppLoopV,
        stAppDbl2, stAppDbl2a, stAppDbl2b, stAppBack2, stAppBack2a] at this
      omega
  · rw [hEq] at h
    have hrEq : r = r' := by
      have := congrArg Fin.val (hc.symm.trans h.1); simpa [stClear] using this
    subst hrEq
    exact Or.inl ⟨hidx, h.2.1, h.2.2⟩
  · rw [hEq] at h
    have hrEq : r = r' := by
      have := congrArg Fin.val (hc.symm.trans h.1); simpa [stClear] using this
    subst hrEq
    exact Or.inr ⟨hidx, h.2.1, h.2.2⟩
  · rw [hEq] at h
    have := congrArg Fin.val (hc.symm.trans h.1); simp [stClear, stSub] at this; omega

lemma validStep_from_stSub {sub : TreeSubroutine D} {idx : Fin sub.wrapArrows.length}
    {c c' : sub.WrapCfg} {q : Fin sub.numStates}
    (h : (sub.wrapArrows[idx]).ValidStep c c') (hc : c.1 = sub.stSub q) :
    (q = sub.accept ∧ (idx.1 = 0 ∨ idx.1 = 1) ∧ c' = (sub.stE, c.2)) ∨
    (∃ j : Fin sub.arrows.length,
      idx.1 = 28 + 2 * (sub.numRegs - 1) + j.1 ∧
      ∃ q' : Fin sub.numStates, c'.1 = sub.stSub q' ∧
        (sub.arrows[j]).ValidStep (q, c.2) (q', c'.2)) := by
  have hRegs := sub.hRegs
  rcases sub.wrapArrow_cases idx with ⟨hi, hEq⟩ | ⟨r', _, hr2', ⟨_, hEq⟩ | ⟨_, hEq⟩⟩ | ⟨j, hidx, hEq⟩
  · rw [hEq] at h
    rcases idx with ⟨i, _⟩
    dsimp only at hi h ⊢
    interval_cases i
    all_goals
      simp only [wrapBase, List.getElem_cons_zero, List.getElem_cons_succ] at h
      try (have := congrArg Fin.val (hc.symm.trans h.1); simp only [stE, stSub, stChoice,
        stXferA1, stXferA1Inc, stXfer1A, stXfer1AInc, stAppDbl1, stAppDbl1a, stAppDbl1b,
        stAppAdd1, stAppBack1, stAppBack1a, stAppLoopV, stAppDbl2, stAppDbl2a, stAppDbl2b,
        stAppBack2, stAppBack2a] at this; omega)
    · have hq : q = sub.accept := Fin.ext (by have := congrArg Fin.val (hc.symm.trans h.1); simp [stSub] at this; omega)
      exact Or.inl ⟨hq, Or.inl rfl, Prod.ext h.2.1 h.2.2⟩
    · have hq : q = sub.accept := Fin.ext (by have := congrArg Fin.val (hc.symm.trans h.1); simp [stSub] at this; omega)
      exact Or.inl ⟨hq, Or.inr rfl, Prod.ext h.2.1 h.2.2⟩
  · rw [hEq] at h
    have := congrArg Fin.val (hc.symm.trans h.1); simp [stClear, stSub] at this; omega
  · rw [hEq] at h
    have := congrArg Fin.val (hc.symm.trans h.1); simp [stClear, stSub] at this; omega
  · right
    rw [hEq] at h
    have hq : q = (sub.arrows[j]).src := Fin.ext (by
      have := congrArg Fin.val (hc.symm.trans h.1); simp [stSub] at this; omega)
    exact ⟨j, hidx, (sub.arrows[j]).dst, h.2.1, hq, rfl, h.2.2⟩

lemma validStep_to_stE {sub : TreeSubroutine D} {idx : Fin sub.wrapArrows.length}
    {c c' : sub.WrapCfg} (h : (sub.wrapArrows[idx]).ValidStep c c') (hc' : c'.1 = sub.stE) :
    (idx.1 = 0 ∨ idx.1 = 1) ∧ c.1 = sub.stSub sub.accept ∧ c'.2 = c.2 := by
  have hRegs := sub.hRegs
  rcases sub.wrapArrow_cases idx with ⟨hi, hEq⟩ | ⟨r', hr1', hr2', ⟨_, hEq⟩ | ⟨_, hEq⟩⟩ | ⟨j, _, hEq⟩
  · rw [hEq] at h
    rcases idx with ⟨i, _⟩
    dsimp only at hi h ⊢
    interval_cases i
    all_goals
      simp only [wrapBase, List.getElem_cons_zero, List.getElem_cons_succ] at h
      try (have := congrArg Fin.val (hc'.symm.trans h.2.1); simp only [stE, stClear, stSub, stChoice,
        stXferA1, stXferA1Inc, stXfer1A, stXfer1AInc, stAppDbl1, stAppDbl1a, stAppDbl1b,
        stAppAdd1, stAppBack1, stAppBack1a, stAppLoopV, stAppDbl2, stAppDbl2a, stAppDbl2b,
        stAppBack2, stAppBack2a] at this; omega)
    · exact ⟨Or.inl rfl, h.1, h.2.2⟩
    · exact ⟨Or.inr rfl, h.1, h.2.2⟩
  · rw [hEq] at h
    have := congrArg Fin.val (hc'.symm.trans h.2.1); simp [stE, stClear] at this; omega
  · rw [hEq] at h
    have := congrArg Fin.val (hc'.symm.trans h.2.1)
    simp only [stE, clearNext] at this
    split_ifs at this
    · simp [stClear] at this
    · simp [stXferA1] at this; omega
  · rw [hEq] at h
    have := congrArg Fin.val (hc'.symm.trans h.2.1); simp [stE, stSub] at this; omega

lemma validStep_from_stChoice {sub : TreeSubroutine D} {idx : Fin sub.wrapArrows.length}
    {c c' : sub.WrapCfg} (h : (sub.wrapArrows[idx]).ValidStep c c') (hc : c.1 = sub.stChoice) :
    (idx.1 = 2 ∧ c' = (sub.stAppDbl1, c.2)) ∨
    (idx.1 = 3 ∧ c' = (sub.stChoice, Function.update c.2 sub.regV (c.2 sub.regV).succ)) := by
  have hRegs := sub.hRegs
  obtain ⟨hi, hEq⟩ := sub.validStep_mid_in_base h (by simp [hc, stChoice]) (by simp [hc, stChoice])
  rw [hEq] at h; rcases idx with ⟨i, _⟩; dsimp only at hi h ⊢
  interval_cases i
  all_goals
    simp only [wrapBase, List.getElem_cons_zero, List.getElem_cons_succ] at h
    try (have := congrArg Fin.val (hc.symm.trans h.1); simp only [stE, stSub, stChoice,
      stXferA1, stXferA1Inc, stXfer1A, stXfer1AInc, stAppDbl1, stAppDbl1a, stAppDbl1b,
      stAppAdd1, stAppBack1, stAppBack1a, stAppLoopV, stAppDbl2, stAppDbl2a, stAppDbl2b,
      stAppBack2, stAppBack2a] at this; omega)
  · exact Or.inl ⟨rfl, Prod.ext h.2.1 h.2.2⟩
  · exact Or.inr ⟨rfl, Prod.ext h.2.1 h.2.2⟩

/-- Unified classification for every middle state `numRegs + k` (`k ∈ 0..16, k ≠ 4`). -/
private lemma validStep_from_mid_exact {sub : TreeSubroutine D} {idx : Fin sub.wrapArrows.length}
    {c c' : sub.WrapCfg} (h : (sub.wrapArrows[idx]).ValidStep c c')
    (hlo : sub.numRegs ≤ c.1.1) (hhi : c.1.1 < sub.numRegs + 17)
    (hneCh : c.1 ≠ sub.stChoice) :
    (c.1 = sub.stXferA1 ∧
      ((idx.1 = 5 ∧ c'.1 = sub.stXferA1Inc ∧ (RegOp.dec sub.regA).ValidStep c.2 c'.2) ∨
       (idx.1 = 7 ∧ c'.1 = sub.stXfer1A ∧ (RegOp.isZero sub.regA).ValidStep c.2 c'.2))) ∨
    (c.1 = sub.stXferA1Inc ∧ idx.1 = 6 ∧ c'.1 = sub.stXferA1 ∧ (RegOp.inc sub.regV).ValidStep c.2 c'.2) ∨
    (c.1 = sub.stXfer1A ∧
      ((idx.1 = 8 ∧ c'.1 = sub.stXfer1AInc ∧ (RegOp.dec sub.regV).ValidStep c.2 c'.2) ∨
       (idx.1 = 10 ∧ c'.1 = sub.stChoice ∧ (RegOp.isZero sub.regV).ValidStep c.2 c'.2))) ∨
    (c.1 = sub.stXfer1AInc ∧ idx.1 = 9 ∧ c'.1 = sub.stXfer1A ∧ (RegOp.inc sub.regA).ValidStep c.2 c'.2) ∨
    (c.1 = sub.stAppDbl1 ∧
      ((idx.1 = 11 ∧ c'.1 = sub.stAppDbl1a ∧ (RegOp.dec sub.regA).ValidStep c.2 c'.2) ∨
       (idx.1 = 14 ∧ c'.1 = sub.stAppAdd1 ∧ (RegOp.isZero sub.regA).ValidStep c.2 c'.2))) ∨
    (c.1 = sub.stAppDbl1a ∧ idx.1 = 12 ∧ c'.1 = sub.stAppDbl1b ∧ (RegOp.inc sub.regT).ValidStep c.2 c'.2) ∨
    (c.1 = sub.stAppDbl1b ∧ idx.1 = 13 ∧ c'.1 = sub.stAppDbl1 ∧ (RegOp.inc sub.regT).ValidStep c.2 c'.2) ∨
    (c.1 = sub.stAppAdd1 ∧ idx.1 = 15 ∧ c'.1 = sub.stAppBack1 ∧ (RegOp.inc sub.regT).ValidStep c.2 c'.2) ∨
    (c.1 = sub.stAppBack1 ∧
      ((idx.1 = 16 ∧ c'.1 = sub.stAppBack1a ∧ (RegOp.dec sub.regT).ValidStep c.2 c'.2) ∨
       (idx.1 = 18 ∧ c'.1 = sub.stAppLoopV ∧ (RegOp.isZero sub.regT).ValidStep c.2 c'.2))) ∨
    (c.1 = sub.stAppBack1a ∧ idx.1 = 17 ∧ c'.1 = sub.stAppBack1 ∧ (RegOp.inc sub.regA).ValidStep c.2 c'.2) ∨
    (c.1 = sub.stAppLoopV ∧
      ((idx.1 = 19 ∧ c'.1 = sub.stAppDbl2 ∧ (RegOp.dec sub.regV).ValidStep c.2 c'.2) ∨
       (idx.1 = 20 ∧ c'.1 = sub.stSub sub.start ∧ (RegOp.isZero sub.regV).ValidStep c.2 c'.2))) ∨
    (c.1 = sub.stAppDbl2 ∧
      ((idx.1 = 21 ∧ c'.1 = sub.stAppDbl2a ∧ (RegOp.dec sub.regA).ValidStep c.2 c'.2) ∨
       (idx.1 = 24 ∧ c'.1 = sub.stAppBack2 ∧ (RegOp.isZero sub.regA).ValidStep c.2 c'.2))) ∨
    (c.1 = sub.stAppDbl2a ∧ idx.1 = 22 ∧ c'.1 = sub.stAppDbl2b ∧ (RegOp.inc sub.regT).ValidStep c.2 c'.2) ∨
    (c.1 = sub.stAppDbl2b ∧ idx.1 = 23 ∧ c'.1 = sub.stAppDbl2 ∧ (RegOp.inc sub.regT).ValidStep c.2 c'.2) ∨
    (c.1 = sub.stAppBack2 ∧
      ((idx.1 = 25 ∧ c'.1 = sub.stAppBack2a ∧ (RegOp.dec sub.regT).ValidStep c.2 c'.2) ∨
       (idx.1 = 27 ∧ c'.1 = sub.stAppLoopV ∧ (RegOp.isZero sub.regT).ValidStep c.2 c'.2))) ∨
    (c.1 = sub.stAppBack2a ∧ idx.1 = 26 ∧ c'.1 = sub.stAppBack2 ∧ (RegOp.inc sub.regA).ValidStep c.2 c'.2) := by
  have hRegs := sub.hRegs
  obtain ⟨hi, hEq⟩ := sub.validStep_mid_in_base h hlo hhi
  rw [hEq] at h; rcases idx with ⟨i, _⟩; dsimp only at hi h ⊢
  interval_cases i <;> simp only [wrapBase, List.getElem_cons_zero, List.getElem_cons_succ] at h
  · exfalso; have := congrArg Fin.val h.1; simp [stSub] at this; omega
  · exfalso; have := congrArg Fin.val h.1; simp [stSub] at this; omega
  · exfalso; exact hneCh h.1
  · exfalso; exact hneCh h.1
  · exfalso; have := congrArg Fin.val h.1; simp [stE] at this; omega
  · exact Or.inl ⟨h.1, Or.inl ⟨rfl, h.2.1, h.2.2⟩⟩
  · exact Or.inr <| Or.inl ⟨h.1, rfl, h.2.1, h.2.2⟩
  · exact Or.inl ⟨h.1, Or.inr ⟨rfl, h.2.1, h.2.2⟩⟩
  · exact Or.inr <| Or.inr <| Or.inl ⟨h.1, Or.inl ⟨rfl, h.2.1, h.2.2⟩⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h.1, rfl, h.2.1, h.2.2⟩
  · exact Or.inr <| Or.inr <| Or.inl ⟨h.1, Or.inr ⟨rfl, h.2.1, h.2.2⟩⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h.1, Or.inl ⟨rfl, h.2.1, h.2.2⟩⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h.1, rfl, h.2.1, h.2.2⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h.1, rfl, h.2.1, h.2.2⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h.1, Or.inr ⟨rfl, h.2.1, h.2.2⟩⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h.1, rfl, h.2.1, h.2.2⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inl ⟨h.1, Or.inl ⟨rfl, h.2.1, h.2.2⟩⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inr <| Or.inl ⟨h.1, rfl, h.2.1, h.2.2⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inl ⟨h.1, Or.inr ⟨rfl, h.2.1, h.2.2⟩⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inr <| Or.inr <| Or.inl ⟨h.1, Or.inl ⟨rfl, h.2.1, h.2.2⟩⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inr <| Or.inr <| Or.inl ⟨h.1, Or.inr ⟨rfl, h.2.1, h.2.2⟩⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h.1, Or.inl ⟨rfl, h.2.1, h.2.2⟩⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h.1, rfl, h.2.1, h.2.2⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h.1, rfl, h.2.1, h.2.2⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h.1, Or.inr ⟨rfl, h.2.1, h.2.2⟩⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h.1, Or.inl ⟨rfl, h.2.1, h.2.2⟩⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr ⟨h.1, rfl, h.2.1, h.2.2⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨h.1, Or.inr ⟨rfl, h.2.1, h.2.2⟩⟩

private lemma dec_isZero_contra {R : ℕ} {r : Fin R} {x y₁ y₂ : Fin R → RegVal}
    (h1 : (RegOp.dec r).ValidStep x y₁) (h2 : (RegOp.isZero r).ValidStep x y₂) : False := by
  dsimp [RegOp.ValidStep] at h1 h2
  rw [h2.1] at h1
  simp at h1

/-- Determinism of `sub.wrapArrows` away from `stChoice` and `stSub sub.accept`. -/
lemma wrap_det (sub : TreeSubroutine D) {i j : Fin sub.wrapArrows.length}
    {c c₁ c₂ : sub.WrapCfg}
    (h1 : (sub.wrapArrows[i]).ValidStep c c₁)
    (h2 : (sub.wrapArrows[j]).ValidStep c c₂)
    (hneCh : c.1 ≠ sub.stChoice)
    (hneAcc : c.1 ≠ sub.stSub sub.accept) :
    i = j := by
  have hRegs := sub.hRegs
  by_cases h0 : c.1.1 = 0
  · have hc : c.1 = sub.stE := Fin.ext h0
    exact Fin.ext ((sub.validStep_from_stE h1 hc).1.trans (sub.validStep_from_stE h2 hc).1.symm)
  · by_cases hcl : c.1.1 < sub.numRegs
    · have hc : c.1 = sub.stClear c.1.1 hcl := Fin.ext rfl
      rcases sub.validStep_from_stClear (by omega) hcl h1 hc with ⟨hi, _, hop1⟩ | ⟨hi, _, hop1⟩ <;>
      rcases sub.validStep_from_stClear (by omega) hcl h2 hc with ⟨hj, _, hop2⟩ | ⟨hj, _, hop2⟩
      · exact Fin.ext (hi.trans hj.symm)
      · exact (dec_isZero_contra hop1 hop2).elim
      · exact (dec_isZero_contra hop2 hop1).elim
      · exact Fin.ext (hi.trans hj.symm)
    · by_cases hmid : c.1.1 < sub.numRegs + 17
      · have h1m := sub.validStep_from_mid_exact h1 (by omega) hmid hneCh
        have h2m := sub.validStep_from_mid_exact h2 (by omega) hmid hneCh
        rcases h1m with
          ⟨hc1, ⟨hi1, _, hop1⟩ | ⟨hi1, _, hop1⟩⟩ |
          ⟨hc1, hi1, _, _⟩ |
          ⟨hc1, ⟨hi1, _, hop1⟩ | ⟨hi1, _, hop1⟩⟩ |
          ⟨hc1, hi1, _, _⟩ |
          ⟨hc1, ⟨hi1, _, hop1⟩ | ⟨hi1, _, hop1⟩⟩ |
          ⟨hc1, hi1, _, _⟩ |
          ⟨hc1, hi1, _, _⟩ |
          ⟨hc1, hi1, _, _⟩ |
          ⟨hc1, ⟨hi1, _, hop1⟩ | ⟨hi1, _, hop1⟩⟩ |
          ⟨hc1, hi1, _, _⟩ |
          ⟨hc1, ⟨hi1, _, hop1⟩ | ⟨hi1, _, hop1⟩⟩ |
          ⟨hc1, ⟨hi1, _, hop1⟩ | ⟨hi1, _, hop1⟩⟩ |
          ⟨hc1, hi1, _, _⟩ |
          ⟨hc1, hi1, _, _⟩ |
          ⟨hc1, ⟨hi1, _, hop1⟩ | ⟨hi1, _, hop1⟩⟩ |
          ⟨hc1, hi1, _, _⟩
        all_goals
          rcases h2m with
            ⟨hc2, ⟨hj2, _, hop2⟩ | ⟨hj2, _, hop2⟩⟩ |
            ⟨hc2, hj2, _, _⟩ |
            ⟨hc2, ⟨hj2, _, hop2⟩ | ⟨hj2, _, hop2⟩⟩ |
            ⟨hc2, hj2, _, _⟩ |
            ⟨hc2, ⟨hj2, _, hop2⟩ | ⟨hj2, _, hop2⟩⟩ |
            ⟨hc2, hj2, _, _⟩ |
            ⟨hc2, hj2, _, _⟩ |
            ⟨hc2, hj2, _, _⟩ |
            ⟨hc2, ⟨hj2, _, hop2⟩ | ⟨hj2, _, hop2⟩⟩ |
            ⟨hc2, hj2, _, _⟩ |
            ⟨hc2, ⟨hj2, _, hop2⟩ | ⟨hj2, _, hop2⟩⟩ |
            ⟨hc2, ⟨hj2, _, hop2⟩ | ⟨hj2, _, hop2⟩⟩ |
            ⟨hc2, hj2, _, _⟩ |
            ⟨hc2, hj2, _, _⟩ |
            ⟨hc2, ⟨hj2, _, hop2⟩ | ⟨hj2, _, hop2⟩⟩ |
            ⟨hc2, hj2, _, _⟩
          all_goals
            first
            | exact Fin.ext (hi1.trans hj2.symm)
            | exact (dec_isZero_contra hop1 hop2).elim
            | exact (dec_isZero_contra hop2 hop1).elim
            | (have := congrArg Fin.val (hc1.symm.trans hc2)
               simp [stXferA1, stXferA1Inc, stXfer1A, stXfer1AInc, stAppDbl1, stAppDbl1a,
                 stAppDbl1b, stAppAdd1, stAppBack1, stAppBack1a, stAppLoopV, stAppDbl2,
                 stAppDbl2a, stAppDbl2b, stAppBack2, stAppBack2a] at this)
      · have hqlt : c.1.1 - (sub.numRegs + 17) < sub.numStates := by
          have := c.1.2; unfold wrapNumStates at this; omega
        let q : Fin sub.numStates := ⟨c.1.1 - (sub.numRegs + 17), hqlt⟩
        have hc : c.1 = sub.stSub q := Fin.ext (by simp [stSub, q]; omega)
        have hqne : q ≠ sub.accept := fun hq => hneAcc (hc.trans (congrArg sub.stSub hq))
        rcases sub.validStep_from_stSub h1 hc with ⟨hq, _, _⟩ | ⟨j₁, hi1, q₁, _, hs1⟩
        · exact absurd hq hqne
        rcases sub.validStep_from_stSub h2 hc with ⟨hq, _, _⟩ | ⟨j₂, hj2, q₂, _, hs2⟩
        · exact absurd hq hqne
        have hjEq : j₁ = j₂ := sub.det j₁ j₂ (q, c.2) (q₁, c₁.2) (q₂, c₂.2) hs1 hs2
        exact Fin.ext (by rw [hi1, hj2, hjEq])

/-- Staying in post-choice states (`numRegs + 5 ≤ q.1`) unless transitioning to `stE`. -/
lemma post_closed {sub : TreeSubroutine D} {idx : Fin sub.wrapArrows.length}
    {c c' : sub.WrapCfg} (h : (sub.wrapArrows[idx]).ValidStep c c')
    (hpost : sub.numRegs + 5 ≤ c.1.1) (hne : c'.1 ≠ sub.stE) :
    sub.numRegs + 5 ≤ c'.1.1 := by
  have hRegs := sub.hRegs
  rcases sub.wrapArrow_cases idx with ⟨hi, hEq⟩ | ⟨r', _, hr2', ⟨_, hEq⟩ | ⟨_, hEq⟩⟩ | ⟨j, _, hEq⟩
  · rw [hEq] at h; rcases idx with ⟨i, _⟩; dsimp only at hi h
    interval_cases i
    all_goals
      simp only [wrapBase, List.getElem_cons_zero, List.getElem_cons_succ] at h
      try (exfalso; exact hne h.2.1)
      try (have := congrArg Fin.val h.1; simp [stE, stChoice, stXferA1, stXferA1Inc,
        stXfer1A, stXfer1AInc] at this; omega)
      try (have := congrArg Fin.val h.2.1
           simp [stSub, stAppDbl1, stAppDbl1a, stAppDbl1b, stAppAdd1, stAppBack1, stAppBack1a,
             stAppLoopV, stAppDbl2, stAppDbl2a, stAppDbl2b, stAppBack2, stAppBack2a] at this
           omega)
  · rw [hEq] at h; have := congrArg Fin.val h.1; simp [stClear] at this; omega
  · rw [hEq] at h; have := congrArg Fin.val h.1; simp [stClear] at this; omega
  · rw [hEq] at h; have := congrArg Fin.val h.2.1; simp [stSub] at this; omega

/-! ### Concise step extractors for the 16 deterministic middle states -/

private lemma step_from_mid_spec {sub : TreeSubroutine D} {idx : Fin sub.wrapArrows.length}
    {c c' : sub.WrapCfg} (h : (sub.wrapArrows[idx]).ValidStep c c')
    {k : ℕ} (hk : k < 17) (hk4 : k ≠ 4) (hc : c.1.1 = sub.numRegs + k) :
    (k = 0 → (c'.1 = sub.stXferA1Inc ∧ (RegOp.dec sub.regA).ValidStep c.2 c'.2) ∨
             (c'.1 = sub.stXfer1A ∧ (RegOp.isZero sub.regA).ValidStep c.2 c'.2)) ∧
    (k = 1 → c'.1 = sub.stXferA1 ∧ (RegOp.inc sub.regV).ValidStep c.2 c'.2) ∧
    (k = 2 → (c'.1 = sub.stXfer1AInc ∧ (RegOp.dec sub.regV).ValidStep c.2 c'.2) ∨
             (c'.1 = sub.stChoice ∧ (RegOp.isZero sub.regV).ValidStep c.2 c'.2)) ∧
    (k = 3 → c'.1 = sub.stXfer1A ∧ (RegOp.inc sub.regA).ValidStep c.2 c'.2) ∧
    (k = 5 → (c'.1 = sub.stAppDbl1a ∧ (RegOp.dec sub.regA).ValidStep c.2 c'.2) ∨
             (c'.1 = sub.stAppAdd1 ∧ (RegOp.isZero sub.regA).ValidStep c.2 c'.2)) ∧
    (k = 6 → c'.1 = sub.stAppDbl1b ∧ (RegOp.inc sub.regT).ValidStep c.2 c'.2) ∧
    (k = 7 → c'.1 = sub.stAppDbl1 ∧ (RegOp.inc sub.regT).ValidStep c.2 c'.2) ∧
    (k = 8 → c'.1 = sub.stAppBack1 ∧ (RegOp.inc sub.regT).ValidStep c.2 c'.2) ∧
    (k = 9 → (c'.1 = sub.stAppBack1a ∧ (RegOp.dec sub.regT).ValidStep c.2 c'.2) ∨
             (c'.1 = sub.stAppLoopV ∧ (RegOp.isZero sub.regT).ValidStep c.2 c'.2)) ∧
    (k = 10 → c'.1 = sub.stAppBack1 ∧ (RegOp.inc sub.regA).ValidStep c.2 c'.2) ∧
    (k = 11 → (c'.1 = sub.stAppDbl2 ∧ (RegOp.dec sub.regV).ValidStep c.2 c'.2) ∨
              (c'.1 = sub.stSub sub.start ∧ (RegOp.isZero sub.regV).ValidStep c.2 c'.2)) ∧
    (k = 12 → (c'.1 = sub.stAppDbl2a ∧ (RegOp.dec sub.regA).ValidStep c.2 c'.2) ∨
              (c'.1 = sub.stAppBack2 ∧ (RegOp.isZero sub.regA).ValidStep c.2 c'.2)) ∧
    (k = 13 → c'.1 = sub.stAppDbl2b ∧ (RegOp.inc sub.regT).ValidStep c.2 c'.2) ∧
    (k = 14 → c'.1 = sub.stAppDbl2 ∧ (RegOp.inc sub.regT).ValidStep c.2 c'.2) ∧
    (k = 15 → (c'.1 = sub.stAppBack2a ∧ (RegOp.dec sub.regT).ValidStep c.2 c'.2) ∨
              (c'.1 = sub.stAppLoopV ∧ (RegOp.isZero sub.regT).ValidStep c.2 c'.2)) ∧
    (k = 16 → c'.1 = sub.stAppBack2 ∧ (RegOp.inc sub.regA).ValidStep c.2 c'.2) := by
  have hneCh : c.1 ≠ sub.stChoice := fun hch => by
    have := congrArg Fin.val hch; simp [stChoice] at this; omega
  have hm := sub.validStep_from_mid_exact h (by omega) (by omega) hneCh
  rcases hm with
    ⟨hc1, ⟨_, hd, ho⟩ | ⟨_, hd, ho⟩⟩ |
    ⟨hc1, _, hd, ho⟩ |
    ⟨hc1, ⟨_, hd, ho⟩ | ⟨_, hd, ho⟩⟩ |
    ⟨hc1, _, hd, ho⟩ |
    ⟨hc1, ⟨_, hd, ho⟩ | ⟨_, hd, ho⟩⟩ |
    ⟨hc1, _, hd, ho⟩ |
    ⟨hc1, _, hd, ho⟩ |
    ⟨hc1, _, hd, ho⟩ |
    ⟨hc1, ⟨_, hd, ho⟩ | ⟨_, hd, ho⟩⟩ |
    ⟨hc1, _, hd, ho⟩ |
    ⟨hc1, ⟨_, hd, ho⟩ | ⟨_, hd, ho⟩⟩ |
    ⟨hc1, ⟨_, hd, ho⟩ | ⟨_, hd, ho⟩⟩ |
    ⟨hc1, _, hd, ho⟩ |
    ⟨hc1, _, hd, ho⟩ |
    ⟨hc1, ⟨_, hd, ho⟩ | ⟨_, hd, ho⟩⟩ |
    ⟨hc1, _, hd, ho⟩
  all_goals
    have hkVal := congrArg Fin.val hc1
    rw [hc] at hkVal
    simp only [stXferA1, stXferA1Inc, stXfer1A, stXfer1AInc, stAppDbl1, stAppDbl1a, stAppDbl1b,
      stAppAdd1, stAppBack1, stAppBack1a, stAppLoopV, stAppDbl2, stAppDbl2a, stAppDbl2b,
      stAppBack2, stAppBack2a] at hkVal
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      intro hkeq
      first | exact Or.inl ⟨hd, ho⟩ | exact Or.inr ⟨hd, ho⟩ | exact ⟨hd, ho⟩ | omega

/-! ### Generic loop-analysis lemmas for one-round execution (`stE → stE`) -/

private lemma ray_of_pred_ray {v : RegVal} {c n : ℕ} (h : v.pred = some (RegVal.ray c n)) :
    v = RegVal.ray c (n + 1) := by
  have := RegVal.succ_of_pred h
  rw [← this]; rfl

/-- Helper to cast `run.cfg` and `run.valid` transparently into `WrapCfg` / `wrapArrows`. -/
private def runCfg {sub : TreeSubroutine D} (run : InfRun sub.wrap) (t : ℕ) : sub.WrapCfg :=
  run.cfg t

private lemma runValid {sub : TreeSubroutine D} (run : InfRun sub.wrap) (t : ℕ) :
    (sub.wrapArrows[run.arr t]).ValidStep (runCfg run t) (runCfg run (t + 1)) :=
  run.valid t

/-- Clearing register `r` starting at `stClear r` before reaching `stE` at `t₁`. -/
private lemma run_clear_reg {sub : TreeSubroutine D} (run : InfRun sub.wrap)
    {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r < sub.numRegs)
    {t t₁ : ℕ} (ht : t < t₁)
    (hStart : (runCfg run t).1 = sub.stClear r hr2)
    (hEnd : (runCfg run t₁).1 = sub.stE) :
    ∃ t' c, t < t' ∧ t' < t₁ ∧
      (runCfg run t').1 = sub.clearNext r ∧
      (runCfg run t').2 ⟨r, hr2⟩ = RegVal.ray c 0 ∧
      ∀ j : Fin sub.numRegs, j ≠ ⟨r, hr2⟩ → (runCfg run t').2 j = (runCfg run t).2 j := by
  have hRegs := sub.hRegs
  induction hdiff : t₁ - t using Nat.strong_induction_on generalizing t with
  | h d ih =>
    rcases sub.validStep_from_stClear hr1 hr2 (runValid run t) hStart with ⟨_, hq1, hop⟩ | ⟨_, hq1, hop⟩
    · dsimp [RegOp.ValidStep] at hop
      have ht1 : t + 1 < t₁ := by
        by_contra hge
        have heq : t + 1 = t₁ := by omega
        rw [heq, hEnd] at hq1
        have := congrArg Fin.val hq1; simp [stE, stClear] at this; omega
      obtain ⟨t', c, hlt1, hlt2, hq', hr', hother⟩ :=
        ih (t₁ - (t + 1)) (by omega) ht1 hq1 rfl
      refine ⟨t', c, by omega, hlt2, hq', hr', fun j hj => ?_⟩
      rw [hother j hj, hop.2 j hj]
    · dsimp [RegOp.ValidStep] at hop
      obtain ⟨c, hc⟩ := RegVal.pred_eq_none_iff.mp hop.1
      have ht1 : t + 1 < t₁ := by
        by_contra hge
        have heq : t + 1 = t₁ := by omega
        rw [heq, hEnd] at hq1
        have := congrArg Fin.val hq1
        simp only [stE, clearNext] at this
        split_ifs at this <;> simp [stClear, stXferA1] at this; omega
      exact ⟨t + 1, c, by omega, ht1, hq1, by rw [hop.2, hc], fun j _ => by rw [hop.2]⟩

/-- Clearing all auxiliary registers `r .. numRegs - 1` reaches `stXferA1`. -/
private lemma run_clear_from {sub : TreeSubroutine D} (run : InfRun sub.wrap)
    {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r < sub.numRegs)
    {t t₁ : ℕ} (ht : t < t₁)
    (hStart : (runCfg run t).1 = sub.stClear r hr2)
    (hEnd : (runCfg run t₁).1 = sub.stE) :
    ∃ t', t < t' ∧ t' < t₁ ∧
      (runCfg run t').1 = sub.stXferA1 ∧
      (∀ j : Fin sub.numRegs, j.1 < r → (runCfg run t').2 j = (runCfg run t).2 j) ∧
      (∀ j : Fin sub.numRegs, r ≤ j.1 → ∃ c, (runCfg run t').2 j = RegVal.ray c 0) := by
  induction hrem : sub.numRegs - r generalizing r t with
  | zero => omega
  | succ m ih =>
    obtain ⟨t', c, hlt1, hlt2, hq', hrr, hother⟩ := run_clear_reg run hr1 hr2 ht hStart hEnd
    by_cases hnext : r + 1 < sub.numRegs
    · have hqnext : (runCfg run t').1 = sub.stClear (r + 1) hnext := by
        rw [hq']; simp [clearNext, hnext]
      obtain ⟨t'', hlt3, hlt4, hq'', hlt_keep, hge_zero⟩ :=
        ih (by omega) hnext hlt2 hqnext (by omega)
      refine ⟨t'', by omega, hlt4, hq'', fun j hj => ?_, fun j hj => ?_⟩
      · rw [hlt_keep j (by omega), hother j (fun h => by have := congrArg Fin.val h; dsimp at this; omega)]
      · by_cases hjr : j.1 = r
        · have hjEq : j = ⟨r, hr2⟩ := Fin.ext hjr
          refine ⟨c, ?_⟩
          rw [hlt_keep j (by omega), hjEq, hrr]
        · exact hge_zero j (by omega)
    · have hqnext : (runCfg run t').1 = sub.stXferA1 := by
        rw [hq']; simp [clearNext, hnext]
      refine ⟨t', hlt1, hlt2, hqnext, fun j hj => ?_, fun j hj => ?_⟩
      · exact hother j (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
      · have hjEq : j = ⟨r, hr2⟩ := Fin.ext (by dsimp; have := j.2; omega)
        exact ⟨c, by rw [hjEq, hrr]⟩

/-- Generic single-increment transfer loop. -/
private lemma run_xfer_loop {sub : TreeSubroutine D} (run : InfRun sub.wrap)
    {st stInc stOut : Fin sub.wrapNumStates} {rSrc rDst : Fin sub.numRegs}
    (hneReg : rSrc ≠ rDst)
    (hneInc : stInc ≠ sub.stE) (hneOut : stOut ≠ sub.stE) (hneSt : st ≠ sub.stE)
    (hSt : ∀ {idx : Fin sub.wrapArrows.length} {c c' : sub.WrapCfg},
      (sub.wrapArrows[idx]).ValidStep c c' → c.1 = st →
      (c'.1 = stInc ∧ (RegOp.dec rSrc).ValidStep c.2 c'.2) ∨
      (c'.1 = stOut ∧ (RegOp.isZero rSrc).ValidStep c.2 c'.2))
    (hInc : ∀ {idx : Fin sub.wrapArrows.length} {c c' : sub.WrapCfg},
      (sub.wrapArrows[idx]).ValidStep c c' → c.1 = stInc →
      c'.1 = st ∧ (RegOp.inc rDst).ValidStep c.2 c'.2)
    {t t₁ cDst m : ℕ} (ht : t < t₁)
    (hStart : (runCfg run t).1 = st)
    (hDst : (runCfg run t).2 rDst = RegVal.ray cDst m)
    (hEnd : (runCfg run t₁).1 = sub.stE) :
    ∃ k cSrc, t + 2 * k + 1 < t₁ ∧
      (runCfg run t).2 rSrc = RegVal.ray cSrc k ∧
      (runCfg run (t + 2 * k + 1)).1 = stOut ∧
      (runCfg run (t + 2 * k + 1)).2 rSrc = RegVal.ray cSrc 0 ∧
      (runCfg run (t + 2 * k + 1)).2 rDst = RegVal.ray cDst (m + k) ∧
      ∀ j, j ≠ rSrc → j ≠ rDst → (runCfg run (t + 2 * k + 1)).2 j = (runCfg run t).2 j := by
  induction hdiff : t₁ - t using Nat.strong_induction_on generalizing t m with
  | h d ih =>
    rcases hSt (runValid run t) hStart with ⟨hq1, hop1⟩ | ⟨hq1, hop1⟩
    · dsimp [RegOp.ValidStep] at hop1
      have ht1 : t + 1 < t₁ := by
        by_contra hge
        have heq : t + 1 = t₁ := by omega
        rw [heq, hEnd] at hq1; exact hneInc hq1.symm
      obtain ⟨hq2, hop2⟩ := hInc (runValid run (t + 1)) hq1
      dsimp [RegOp.ValidStep] at hop2
      have ht2 : t + 2 < t₁ := by
        by_contra hge
        have heq : t + 2 = t₁ := by omega
        rw [heq, hEnd] at hq2; exact hneSt hq2.symm
      have hDst2 : (runCfg run (t + 2)).2 rDst = RegVal.ray cDst (m + 1) := by
        rw [hop2, Function.update_self, hop1.2 rDst hneReg.symm, hDst]; rfl
      have hSrc2 : (runCfg run (t + 2)).2 rSrc = (runCfg run (t + 1)).2 rSrc := by
        rw [hop2, Function.update_of_ne hneReg]
      obtain ⟨k', cSrc, hlt, hsrcEq, hqOut, hsrc0, hdstOut, hother⟩ :=
        ih (t₁ - (t + 2)) (by omega) ht2 hq2 hDst2 rfl
      have hpred : ((runCfg run t).2 rSrc).pred = some (RegVal.ray cSrc k') := by
        rw [hop1.1, ← hSrc2, hsrcEq]
      have hidx : t + 2 * (k' + 1) + 1 = t + 2 + 2 * k' + 1 := by omega
      refine ⟨k' + 1, cSrc, by omega, ray_of_pred_ray hpred,
        by rw [hidx]; exact hqOut,
        by rw [hidx]; exact hsrc0,
        by rw [hidx, hdstOut]; congr 1; omega,
        fun j hj1 hj2 => by rw [hidx, hother j hj1 hj2, hop2, Function.update_of_ne hj2, hop1.2 j hj1]⟩
    · dsimp [RegOp.ValidStep] at hop1
      obtain ⟨cSrc, hcSrc⟩ := RegVal.pred_eq_none_iff.mp hop1.1
      have ht1 : t + 1 < t₁ := by
        by_contra hge
        have heq : t + 1 = t₁ := by omega
        rw [heq, hEnd] at hq1; exact hneOut hq1.symm
      refine ⟨0, cSrc, by omega, hcSrc, hq1, by rw [hop1.2, hcSrc], by rw [hop1.2, hDst]; rfl,
        fun j _ _ => by rw [hop1.2]⟩

/-- Generic double-increment loop. -/
private lemma run_dbl_loop {sub : TreeSubroutine D} (run : InfRun sub.wrap)
    {st stA stB stOut : Fin sub.wrapNumStates} {rSrc rDst : Fin sub.numRegs}
    (hneReg : rSrc ≠ rDst)
    (hneA : stA ≠ sub.stE) (hneB : stB ≠ sub.stE) (hneOut : stOut ≠ sub.stE) (hneSt : st ≠ sub.stE)
    (hSt : ∀ {idx : Fin sub.wrapArrows.length} {c c' : sub.WrapCfg},
      (sub.wrapArrows[idx]).ValidStep c c' → c.1 = st →
      (c'.1 = stA ∧ (RegOp.dec rSrc).ValidStep c.2 c'.2) ∨
      (c'.1 = stOut ∧ (RegOp.isZero rSrc).ValidStep c.2 c'.2))
    (hA : ∀ {idx : Fin sub.wrapArrows.length} {c c' : sub.WrapCfg},
      (sub.wrapArrows[idx]).ValidStep c c' → c.1 = stA →
      c'.1 = stB ∧ (RegOp.inc rDst).ValidStep c.2 c'.2)
    (hB : ∀ {idx : Fin sub.wrapArrows.length} {c c' : sub.WrapCfg},
      (sub.wrapArrows[idx]).ValidStep c c' → c.1 = stB →
      c'.1 = st ∧ (RegOp.inc rDst).ValidStep c.2 c'.2)
    {t t₁ cDst m : ℕ} (ht : t < t₁)
    (hStart : (runCfg run t).1 = st)
    (hDst : (runCfg run t).2 rDst = RegVal.ray cDst m)
    (hEnd : (runCfg run t₁).1 = sub.stE) :
    ∃ k cSrc, t + 3 * k + 1 < t₁ ∧
      (runCfg run t).2 rSrc = RegVal.ray cSrc k ∧
      (runCfg run (t + 3 * k + 1)).1 = stOut ∧
      (runCfg run (t + 3 * k + 1)).2 rSrc = RegVal.ray cSrc 0 ∧
      (runCfg run (t + 3 * k + 1)).2 rDst = RegVal.ray cDst (m + 2 * k) ∧
      ∀ j, j ≠ rSrc → j ≠ rDst → (runCfg run (t + 3 * k + 1)).2 j = (runCfg run t).2 j := by
  induction hdiff : t₁ - t using Nat.strong_induction_on generalizing t m with
  | h d ih =>
    rcases hSt (runValid run t) hStart with ⟨hq1, hop1⟩ | ⟨hq1, hop1⟩
    · dsimp [RegOp.ValidStep] at hop1
      have ht1 : t + 1 < t₁ := by
        by_contra hge
        have heq : t + 1 = t₁ := by omega
        rw [heq, hEnd] at hq1; exact hneA hq1.symm
      obtain ⟨hq2, hop2⟩ := hA (runValid run (t + 1)) hq1
      dsimp [RegOp.ValidStep] at hop2
      have ht2 : t + 2 < t₁ := by
        by_contra hge
        have heq : t + 2 = t₁ := by omega
        rw [heq, hEnd] at hq2; exact hneB hq2.symm
      obtain ⟨hq3, hop3⟩ := hB (runValid run (t + 2)) hq2
      dsimp [RegOp.ValidStep] at hop3
      have ht3 : t + 3 < t₁ := by
        by_contra hge
        have heq : t + 3 = t₁ := by omega
        rw [heq, hEnd] at hq3; exact hneSt hq3.symm
      have hDst3 : (runCfg run (t + 3)).2 rDst = RegVal.ray cDst (m + 2) := by
        rw [hop3, Function.update_self, hop2, Function.update_self, hop1.2 rDst hneReg.symm, hDst]; rfl
      have hSrc3 : (runCfg run (t + 3)).2 rSrc = (runCfg run (t + 1)).2 rSrc := by
        rw [hop3, Function.update_of_ne hneReg, hop2, Function.update_of_ne hneReg]
      obtain ⟨k', cSrc, hlt, hsrcEq, hqOut, hsrc0, hdstOut, hother⟩ :=
        ih (t₁ - (t + 3)) (by omega) ht3 hq3 hDst3 rfl
      have hpred : ((runCfg run t).2 rSrc).pred = some (RegVal.ray cSrc k') := by
        rw [hop1.1, ← hSrc3, hsrcEq]
      have hidx : t + 3 * (k' + 1) + 1 = t + 3 + 3 * k' + 1 := by omega
      refine ⟨k' + 1, cSrc, by omega, ray_of_pred_ray hpred,
        by rw [hidx]; exact hqOut,
        by rw [hidx]; exact hsrc0,
        by rw [hidx, hdstOut]; congr 1; omega,
        fun j hj1 hj2 => by
          rw [hidx, hother j hj1 hj2, hop3, Function.update_of_ne hj2, hop2,
            Function.update_of_ne hj2, hop1.2 j hj1]⟩
    · dsimp [RegOp.ValidStep] at hop1
      obtain ⟨cSrc, hcSrc⟩ := RegVal.pred_eq_none_iff.mp hop1.1
      have ht1 : t + 1 < t₁ := by
        by_contra hge
        have heq : t + 1 = t₁ := by omega
        rw [heq, hEnd] at hq1; exact hneOut hq1.symm
      refine ⟨0, cSrc, by omega, hcSrc, hq1, by rw [hop1.2, hcSrc], by rw [hop1.2, hDst]; rfl,
        fun j _ _ => by rw [hop1.2]⟩

/-- Stepping out of `stChoice` before `t₁` increments `regV` by some `v`. -/
private lemma run_choice {sub : TreeSubroutine D} (run : InfRun sub.wrap)
    {t t₁ cV m : ℕ} (ht : t < t₁)
    (hStart : (runCfg run t).1 = sub.stChoice)
    (hV : (runCfg run t).2 sub.regV = RegVal.ray cV m)
    (hEnd : (runCfg run t₁).1 = sub.stE) :
    ∃ v, t + v + 1 < t₁ ∧
      (runCfg run (t + v + 1)).1 = sub.stAppDbl1 ∧
      (runCfg run (t + v + 1)).2 sub.regV = RegVal.ray cV (m + v) ∧
      ∀ j, j ≠ sub.regV → (runCfg run (t + v + 1)).2 j = (runCfg run t).2 j := by
  have hRegs := sub.hRegs
  induction hdiff : t₁ - t using Nat.strong_induction_on generalizing t m with
  | h d ih =>
    rcases sub.validStep_from_stChoice (runValid run t) hStart with ⟨_, hc1⟩ | ⟨_, hc1⟩
    · have ht1 : t + 1 < t₁ := by
        by_contra hge
        have heq : t + 1 = t₁ := by omega
        have := congrArg (fun x : sub.WrapCfg => x.1.1) hc1
        rw [heq, hEnd] at this; simp [stE, stAppDbl1] at this
      refine ⟨0, by omega, by rw [hc1], by rw [hc1, hV]; rfl, fun j _ => by rw [hc1]⟩
    · have hq1 : (runCfg run (t + 1)).1 = sub.stChoice := by rw [hc1]
      have ht1 : t + 1 < t₁ := by
        by_contra hge
        have heq : t + 1 = t₁ := by omega
        rw [heq, hEnd] at hq1
        have := congrArg Fin.val hq1; simp [stE, stChoice] at this
      have hV1 : (runCfg run (t + 1)).2 sub.regV = RegVal.ray cV (m + 1) := by
        rw [hc1]; dsimp; rw [Function.update_self, hV]; rfl
      obtain ⟨v', hlt, hqOut, hVOut, hother⟩ :=
        ih (t₁ - (t + 1)) (by omega) ht1 hq1 hV1 rfl
      have hidx : t + (v' + 1) + 1 = t + 1 + v' + 1 := by omega
      refine ⟨v' + 1, by omega,
        by rw [hidx]; exact hqOut,
        by rw [hidx, hVOut]; congr 1; omega,
        fun j hj => by rw [hidx, hother j hj, hc1]; dsimp; rw [Function.update_of_ne hj]⟩

/-- Execute `stAppLoopV` for `v` iterations: multiplies `regA` by `2^v` and enters `stSub sub.start`. -/
private lemma run_appLoopV {sub : TreeSubroutine D} (run : InfRun sub.wrap)
    (copies : Fin sub.numRegs → ℕ)
    {t t₁ x v : ℕ} (ht : t < t₁)
    (hStart : (runCfg run t).1 = sub.stAppLoopV)
    (hEnd : (runCfg run t₁).1 = sub.stE)
    (hA : (runCfg run t).2 sub.regA = RegVal.ray (copies sub.regA) x)
    (hV : (runCfg run t).2 sub.regV = RegVal.ray (copies sub.regV) v)
    (hT : (runCfg run t).2 sub.regT = RegVal.ray (copies sub.regT) 0)
    (hRest : ∀ j : Fin sub.numRegs, 3 ≤ j.1 → (runCfg run t).2 j = RegVal.ray (copies j) 0) :
    ∃ t', t < t' ∧ t' < t₁ ∧
      (runCfg run t').1 = sub.stSub sub.start ∧
      (runCfg run t').2 = fun j => RegVal.ray (copies j) (if j.1 = 0 then 2 ^ v * x else 0) := by
  have hRegs := sub.hRegs
  induction v generalizing t x with
  | zero =>
    have hlv := (step_from_mid_spec (runValid run t) (k := 11) (by omega) (by omega)
      (by simp [hStart, stAppLoopV])).2.2.2.2.2.2.2.2.2.2.1 rfl
    rcases hlv with ⟨_, hop⟩ | ⟨hq1, hop⟩
    · dsimp [RegOp.ValidStep] at hop
      rw [hV] at hop; simp [RegVal.pred] at hop
    · dsimp [RegOp.ValidStep] at hop
      have ht1 : t + 1 < t₁ := by
        by_contra hge
        have heq : t + 1 = t₁ := by omega
        rw [heq, hEnd] at hq1
        have := congrArg Fin.val hq1; simp [stE, stSub] at this; omega
      refine ⟨t + 1, by omega, ht1, hq1, ?_⟩
      funext j
      rw [hop.2]
      by_cases hj0 : j.1 = 0
      · have hjEq : j = sub.regA := Fin.ext hj0
        subst hjEq; simpa [regA] using hA
      · by_cases hj1 : j.1 = 1
        · have hjEq : j = sub.regV := Fin.ext hj1
          subst hjEq; simpa [regV, hj0] using hV
        · by_cases hj2 : j.1 = 2
          · have hjEq : j = sub.regT := Fin.ext hj2
            subst hjEq; simpa [regT, hj0] using hT
          · simpa [hj0] using hRest j (by omega)
  | succ v ih =>
    have hlv := (step_from_mid_spec (runValid run t) (k := 11) (by omega) (by omega)
      (by simp [hStart, stAppLoopV])).2.2.2.2.2.2.2.2.2.2.1 rfl
    rcases hlv with ⟨hq1, hop1⟩ | ⟨_, hop1⟩
    · dsimp [RegOp.ValidStep] at hop1
      have hV1 : (runCfg run (t + 1)).2 sub.regV = RegVal.ray (copies sub.regV) v := by
        have hp := hop1.1
        rw [hV] at hp; simp [RegVal.pred] at hp; exact hp.symm
      have hA1 : (runCfg run (t + 1)).2 sub.regA = RegVal.ray (copies sub.regA) x := by
        rw [hop1.2 sub.regA (by intro h; have := congrArg Fin.val h; simp [regA, regV] at this), hA]
      have hT1 : (runCfg run (t + 1)).2 sub.regT = RegVal.ray (copies sub.regT) 0 := by
        rw [hop1.2 sub.regT (by intro h; have := congrArg Fin.val h; simp [regT, regV] at this), hT]
      have hRest1 : ∀ j : Fin sub.numRegs, 3 ≤ j.1 → (runCfg run (t + 1)).2 j = RegVal.ray (copies j) 0 := by
        intro j hj
        rw [hop1.2 j (by intro h; have := congrArg Fin.val h; simp [regV] at this; omega), hRest j hj]
      have ht1 : t + 1 < t₁ := by
        by_contra hge
        have heq : t + 1 = t₁ := by omega
        rw [heq, hEnd] at hq1
        have := congrArg Fin.val hq1; simp [stE, stAppDbl2] at this
      -- Double regA into regT
      obtain ⟨k1, cSrc1, hlt1, hsrcEq1, hq2, hA2, hT2, hoth1⟩ :=
        run_dbl_loop run
          (st := sub.stAppDbl2) (stA := sub.stAppDbl2a) (stB := sub.stAppDbl2b) (stOut := sub.stAppBack2)
          (rSrc := sub.regA) (rDst := sub.regT)
          (by intro h; have := congrArg Fin.val h; simp [regA, regT] at this)
          (by intro h; have := congrArg Fin.val h; simp [stAppDbl2a, stE] at this)
          (by intro h; have := congrArg Fin.val h; simp [stAppDbl2b, stE] at this)
          (by intro h; have := congrArg Fin.val h; simp [stAppBack2, stE] at this)
          (by intro h; have := congrArg Fin.val h; simp [stAppDbl2, stE] at this)
          (fun hs hc => (step_from_mid_spec hs (k := 12) (by omega) (by omega) (by simp [hc, stAppDbl2])).2.2.2.2.2.2.2.2.2.2.2.1 rfl)
          (fun hs hc => (step_from_mid_spec hs (k := 13) (by omega) (by omega) (by simp [hc, stAppDbl2a])).2.2.2.2.2.2.2.2.2.2.2.2.1 rfl)
          (fun hs hc => (step_from_mid_spec hs (k := 14) (by omega) (by omega) (by simp [hc, stAppDbl2b])).2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl)
          ht1 hq1 hT1 hEnd
      obtain ⟨hc1, hk1⟩ := RegVal.ray.inj (hsrcEq1.symm.trans hA1)
      subst hc1; subst k1
      let t2 := t + 1 + 3 * x + 1
      have hT2' : (runCfg run t2).2 sub.regT = RegVal.ray (copies sub.regT) (2 * x) := by
        simpa [t2] using hT2
      -- Transfer regT back to regA
      obtain ⟨k2, cSrc2, hlt2, hsrcEq2, hq3, hT3, hA3, hoth2⟩ :=
        run_xfer_loop run
          (st := sub.stAppBack2) (stInc := sub.stAppBack2a) (stOut := sub.stAppLoopV)
          (rSrc := sub.regT) (rDst := sub.regA)
          (by intro h; have := congrArg Fin.val h; simp [regT, regA] at this)
          (by intro h; have := congrArg Fin.val h; simp [stAppBack2a, stE] at this)
          (by intro h; have := congrArg Fin.val h; simp [stAppLoopV, stE] at this)
          (by intro h; have := congrArg Fin.val h; simp [stAppBack2, stE] at this)
          (fun hs hc => (step_from_mid_spec hs (k := 15) (by omega) (by omega) (by simp [hc, stAppBack2])).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 rfl)
          (fun hs hc => (step_from_mid_spec hs (k := 16) (by omega) (by omega) (by simp [hc, stAppBack2a])).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 rfl)
          hlt1 hq2 hA2 hEnd
      obtain ⟨hc2, hk2⟩ := RegVal.ray.inj (hsrcEq2.symm.trans hT2')
      subst hc2; subst hk2
      let t3 := t2 + 2 * (2 * x) + 1
      have hA3' : (runCfg run t3).2 sub.regA = RegVal.ray (copies sub.regA) (2 * x) := by
        simpa [t3] using hA3
      have hV3 : (runCfg run t3).2 sub.regV = RegVal.ray (copies sub.regV) v := by
        rw [hoth2 sub.regV (by intro h; have := congrArg Fin.val h; simp [regV, regT] at this)
            (by intro h; have := congrArg Fin.val h; simp [regV, regA] at this),
          hoth1 sub.regV (by intro h; have := congrArg Fin.val h; simp [regV, regA] at this)
            (by intro h; have := congrArg Fin.val h; simp [regV, regT] at this), hV1]
      have hRest3 : ∀ j : Fin sub.numRegs, 3 ≤ j.1 → (runCfg run t3).2 j = RegVal.ray (copies j) 0 := by
        intro j hj
        rw [hoth2 j (by intro h; have := congrArg Fin.val h; simp [regT] at this; omega)
            (by intro h; have := congrArg Fin.val h; simp [regA] at this; omega),
          hoth1 j (by intro h; have := congrArg Fin.val h; simp [regA] at this; omega)
            (by intro h; have := congrArg Fin.val h; simp [regT] at this; omega), hRest1 j hj]
      obtain ⟨t', hlt3, hlt4, hqOut, hregsOut⟩ := ih hlt2 hq3 hA3' hV3 hT3 hRest3
      refine ⟨t', by omega, hlt4, hqOut, ?_⟩
      rw [hregsOut]
      funext j
      by_cases hj0 : j.1 = 0
      · simp only [hj0, ↓reduceIte]
        congr 1; rw [pow_succ]; ring
      · simp [hj0]
    · dsimp [RegOp.ValidStep] at hop1
      rw [hV] at hop1; simp [RegVal.pred] at hop1

/-- Project a segment from `stSub sub.start` to the first return to `stE` into `sub.sound`. -/
private lemma run_subroutine_to_stE {sub : TreeSubroutine D} (run : InfRun sub.wrap)
    (copies : Fin sub.numRegs → ℕ) {a t t₁ : ℕ}
    (ht : t < t₁)
    (hStart : (runCfg run t).1 = sub.stSub sub.start)
    (hRegsStart : (runCfg run t).2 = fun j => RegVal.ray (copies j) (if j.1 = 0 then a else 0))
    (hEnd : (runCfg run t₁).1 = sub.stE)
    (hNoE : ∀ s, t ≤ s → s < t₁ → (runCfg run s).1 ≠ sub.stE) :
    D (decodeSeq a) = true ∧
    (runCfg run t₁).2 sub.regA = RegVal.ray (copies sub.regA) a := by
  have hSubRange : ∀ s, t ≤ s → s < t₁ → ∃ q : Fin sub.numStates, (runCfg run s).1 = sub.stSub q := by
    intro s hs1 hs2
    induction s with
    | zero =>
      have : t = 0 := by omega
      subst this; exact ⟨sub.start, hStart⟩
    | succ s ih =>
      by_cases hst : t = s + 1
      · subst hst; exact ⟨sub.start, hStart⟩
      · obtain ⟨q, hq⟩ := ih (by omega) (by omega)
        rcases sub.validStep_from_stSub (runValid run s) hq with ⟨_, _, hc1⟩ | ⟨_, _, q', hq', _⟩
        · exfalso; exact hNoE (s + 1) (by omega) hs2 (by rw [hc1])
        · exact ⟨q', hq'⟩
  have hlastStep := sub.validStep_to_stE (runValid run (t₁ - 1)) (by
    have : t₁ - 1 + 1 = t₁ := by omega
    rw [this]; exact hEnd)
  have hAccLast : (runCfg run (t₁ - 1)).1 = sub.stSub sub.accept := hlastStep.2.1
  have hRegsLast : (runCfg run t₁).2 = (runCfg run (t₁ - 1)).2 := by
    have := hlastStep.2.2
    have heq : t₁ - 1 + 1 = t₁ := by omega
    rw [heq] at this; exact this
  let len := (t₁ - 1) - t
  have hqAt : ∀ i : Fin (len + 1), ∃ q : Fin sub.numStates, (runCfg run (t + i.1)).1 = sub.stSub q :=
    fun i => hSubRange (t + i.1) (by omega) (by omega)
  choose qFn hqFn using hqAt
  have hstepSub : ∀ i : Fin len, ∃ j : Fin sub.arrows.length,
      (sub.arrows[j]).ValidStep (qFn i.castSucc, (runCfg run (t + i.1)).2)
        (qFn i.succ, (runCfg run (t + (i.1 + 1))).2) := by
    intro i
    have hv := runValid run (t + i.1)
    have hqCur : (runCfg run (t + i.1)).1 = sub.stSub (qFn i.castSucc) := hqFn i.castSucc
    rcases sub.validStep_from_stSub hv hqCur with ⟨_, _, hc1⟩ | ⟨j, _, q', hq', hs⟩
    · exfalso
      have : (runCfg run (t + i.1 + 1)).1 = sub.stE := by rw [hc1]
      exact hNoE (t + i.1 + 1) (by omega) (by omega) this
    · have hqNxt : q' = qFn i.succ := by
        have h1 : sub.stSub q' = sub.stSub (qFn i.succ) := by
          have := hqFn i.succ
          dsimp at this
          rw [← hq', ← this]
          congr 2
        exact Fin.ext (by have := congrArg Fin.val h1; simp [stSub] at this; omega)
      subst hqNxt
      refine ⟨j, ?_⟩
      simpa [Nat.add_assoc] using hs
  choose arrFn harrFn using hstepSub
  let cfgFn : Fin (len + 1) → Fin sub.numStates × (Fin sub.numRegs → RegVal) :=
    fun i => (qFn i, (runCfg run (t + i.1)).2)
  have hcfg0 : cfgFn 0 = (sub.start, fun j => RegVal.ray (copies j) (if j.1 = 0 then a else 0)) := by
    apply Prod.ext
    · have h0 := hqFn 0
      simp only [Fin.val_zero, Nat.add_zero] at h0
      have := congrArg Fin.val (hStart.symm.trans h0)
      simp [stSub] at this
      exact Fin.ext this.symm
    · simpa [cfgFn] using hRegsStart
  have hcfgLast : (cfgFn (Fin.last len)).1 = sub.accept := by
    have hL := hqFn (Fin.last len)
    have hidx : t + (Fin.last len).1 = t₁ - 1 := by simp [len]; omega
    rw [hidx] at hL
    have := congrArg Fin.val (hAccLast.symm.trans hL)
    simp [stSub] at this
    exact Fin.ext this.symm
  have hsound := sub.sound copies a len cfgFn arrFn (fun i => harrFn i) hcfg0 hcfgLast
  refine ⟨hsound.1, ?_⟩
  rw [hRegsLast]
  have hidx : t + len = t₁ - 1 := by omega
  have hA := hsound.2
  dsimp [cfgFn] at hA
  rw [hidx] at hA
  exact hA

/-- **One-Round Lemma**: Between two consecutive visits `t₀ < t₁` to `stE`, `regA` starts on a ray
    `ray c₀ a`, ends on `ray c₀ (seqApp a v)`, and `D (decodeSeq (seqApp a v)) = true`. -/
lemma one_round_spec {sub : TreeSubroutine D} (run : InfRun sub.wrap)
    {t₀ t₁ : ℕ} (ht : t₀ < t₁)
    (hStart : (runCfg run t₀).1 = sub.stE)
    (hEnd : (runCfg run t₁).1 = sub.stE)
    (hNoE : ∀ s, t₀ < s → s < t₁ → (runCfg run s).1 ≠ sub.stE) :
    ∃ c₀ a v : ℕ,
      (runCfg run t₀).2 sub.regA = RegVal.ray c₀ a ∧
      (runCfg run t₁).2 sub.regA = RegVal.ray c₀ (seqApp a v) ∧
      D (decodeSeq (seqApp a v)) = true := by
  have hRegs := sub.hRegs
  -- Step 0: stE -> stClear 1
  have h0 := (sub.validStep_from_stE (runValid run t₀) hStart).2
  have ht01 : t₀ + 1 < t₁ := by
    by_contra hge
    have heq : t₀ + 1 = t₁ := by omega
    have := congrArg (fun x : sub.WrapCfg => x.1.1) h0
    rw [heq, hEnd] at this; simp [stE, stClear] at this
  -- Step 1: clear 1 .. numRegs - 1 -> stXferA1
  obtain ⟨t_xa1, hlt_xa1_lo, hlt_xa1_hi, hq_xa1, hkeepA, hzeros⟩ :=
    run_clear_from run (r := 1) (by omega) (by omega) ht01 (by rw [h0]) hEnd
  have hA_xa1 : (runCfg run t_xa1).2 sub.regA = (runCfg run t₀).2 sub.regA := by
    rw [hkeepA sub.regA (by simp [regA]), h0]
  have hcopy_aux : ∀ j : Fin sub.numRegs, 1 ≤ j.1 → ∃ c, (runCfg run t_xa1).2 j = RegVal.ray c 0 :=
    fun j hj => hzeros j hj
  choose copyAux hcopyAux using hcopy_aux
  have hV_xa1 : (runCfg run t_xa1).2 sub.regV = RegVal.ray (copyAux sub.regV (by simp [regV])) 0 :=
    hcopyAux sub.regV (by simp [regV])
  -- Step 2: xferA1 -> xfer1A
  obtain ⟨a, c₀, hlt_x1a, hA_ray, hq_x1a, hA_x1a, hV_x1a, hoth_x1a⟩ :=
    run_xfer_loop run
      (st := sub.stXferA1) (stInc := sub.stXferA1Inc) (stOut := sub.stXfer1A)
      (rSrc := sub.regA) (rDst := sub.regV)
      (by intro h; have := congrArg Fin.val h; simp [regA, regV] at this)
      (by intro h; have := congrArg Fin.val h; simp [stXferA1Inc, stE] at this)
      (by intro h; have := congrArg Fin.val h; simp [stXfer1A, stE] at this)
      (by intro h; have := congrArg Fin.val h; simp [stXferA1, stE] at this; omega)
      (fun hs hc => (step_from_mid_spec hs (k := 0) (by omega) (by omega) (by simp [hc, stXferA1])).1 rfl)
      (fun hs hc => (step_from_mid_spec hs (k := 1) (by omega) (by omega) (by simp [hc, stXferA1Inc])).2.1 rfl)
      hlt_xa1_hi hq_xa1 hV_xa1 hEnd
  let copies : Fin sub.numRegs → ℕ := fun j =>
    if h : 1 ≤ j.1 then copyAux j h else c₀
  have hc₀ : copies sub.regA = c₀ := by simp [copies, regA]
  have hc₁ : copies sub.regV = copyAux sub.regV (by simp [regV]) := by simp [copies, regV]
  have hA0 : (runCfg run t₀).2 sub.regA = RegVal.ray c₀ a := hA_xa1.symm.trans hA_ray
  let t_x1a := t_xa1 + 2 * a + 1
  -- Step 3: xfer1A -> choice
  obtain ⟨k_a, cSrc_v, hlt_ch, hV_eq, hq_ch, hV_ch, hA_ch, hoth_ch⟩ :=
    run_xfer_loop run
      (st := sub.stXfer1A) (stInc := sub.stXfer1AInc) (stOut := sub.stChoice)
      (rSrc := sub.regV) (rDst := sub.regA)
      (by intro h; have := congrArg Fin.val h; simp [regV, regA] at this)
      (by intro h; have := congrArg Fin.val h; simp [stXfer1AInc, stE] at this)
      (by intro h; have := congrArg Fin.val h; simp [stChoice, stE] at this)
      (by intro h; have := congrArg Fin.val h; simp [stXfer1A, stE] at this)
      (fun hs hc => (step_from_mid_spec hs (k := 2) (by omega) (by omega) (by simp [hc, stXfer1A])).2.2.1 rfl)
      (fun hs hc => (step_from_mid_spec hs (k := 3) (by omega) (by omega) (by simp [hc, stXfer1AInc])).2.2.2.1 rfl)
      hlt_x1a hq_x1a hA_x1a hEnd
  obtain ⟨hcv, hka⟩ := RegVal.ray.inj (hV_eq.symm.trans (by simpa [t_x1a] using hV_x1a))
  subst hcv; subst k_a
  let t_ch := t_x1a + 2 * a + 1
  -- Step 4: choice -> appDbl1 (chooses `v`)
  obtain ⟨v, hlt_dbl1, hq_dbl1, hV_dbl1, hoth_dbl1⟩ :=
    run_choice run hlt_ch hq_ch hV_ch hEnd
  let t_dbl1 := t_ch + v + 1
  have hA_dbl1 : (runCfg run t_dbl1).2 sub.regA = RegVal.ray c₀ a := by
    rw [hoth_dbl1 sub.regA (by intro h; have := congrArg Fin.val h; simp [regA, regV] at this)]
    simpa [t_ch] using hA_ch
  have hAux_dbl1 : ∀ j : Fin sub.numRegs, 2 ≤ j.1 → (runCfg run t_dbl1).2 j = RegVal.ray (copies j) 0 := by
    intro j hj
    have hjA : j ≠ sub.regA := fun h => by have := congrArg Fin.val h; simp [regA] at this; omega
    have hjV : j ≠ sub.regV := fun h => by have := congrArg Fin.val h; simp [regV] at this; omega
    dsimp only [t_dbl1, t_ch, t_x1a]
    rw [hoth_dbl1 j hjV, hoth_ch j hjV hjA, hoth_x1a j hjA hjV]
    have hj1 : 1 ≤ j.1 := by omega
    simp only [copies, hj1, ↓reduceDIte]
    exact hcopyAux j hj1
  have hT_dbl1 : (runCfg run t_dbl1).2 sub.regT = RegVal.ray (copies sub.regT) 0 :=
    hAux_dbl1 sub.regT (by simp [regT])
  -- Step 5: appDbl1 -> appAdd1
  obtain ⟨k_d1, cSrc_d1, hlt_add1, hA_d1_eq, hq_add1, hA_add1, hT_add1, hoth_add1⟩ :=
    run_dbl_loop run
      (st := sub.stAppDbl1) (stA := sub.stAppDbl1a) (stB := sub.stAppDbl1b) (stOut := sub.stAppAdd1)
      (rSrc := sub.regA) (rDst := sub.regT)
      (by intro h; have := congrArg Fin.val h; simp [regA, regT] at this)
      (by intro h; have := congrArg Fin.val h; simp [stAppDbl1a, stE] at this)
      (by intro h; have := congrArg Fin.val h; simp [stAppDbl1b, stE] at this)
      (by intro h; have := congrArg Fin.val h; simp [stAppAdd1, stE] at this)
      (by intro h; have := congrArg Fin.val h; simp [stAppDbl1, stE] at this)
      (fun hs hc => (step_from_mid_spec hs (k := 5) (by omega) (by omega) (by simp [hc, stAppDbl1])).2.2.2.2.1 rfl)
      (fun hs hc => (step_from_mid_spec hs (k := 6) (by omega) (by omega) (by simp [hc, stAppDbl1a])).2.2.2.2.2.1 rfl)
      (fun hs hc => (step_from_mid_spec hs (k := 7) (by omega) (by omega) (by simp [hc, stAppDbl1b])).2.2.2.2.2.2.1 rfl)
      hlt_dbl1 hq_dbl1 hT_dbl1 hEnd
  obtain ⟨hcd1, hkd1⟩ := RegVal.ray.inj (hA_d1_eq.symm.trans hA_dbl1)
  subst cSrc_d1; subst k_d1
  let t_add1 := t_dbl1 + 3 * a + 1
  -- Step 6: appAdd1 -> appBack1
  obtain ⟨hq_bk1, hop_bk1⟩ :=
    (step_from_mid_spec (runValid run t_add1) (k := 8) (by omega) (by omega)
      (by simp [t_add1, t_dbl1, t_ch, t_x1a, hq_add1, stAppAdd1])).2.2.2.2.2.2.2.1 rfl
  dsimp [RegOp.ValidStep] at hop_bk1
  have hlt_bk1 : t_add1 + 1 < t₁ := by
    by_contra hge
    have heq : t_add1 + 1 = t₁ := by omega
    rw [heq, hEnd] at hq_bk1
    have := congrArg Fin.val hq_bk1; simp [stE, stAppBack1] at this
  let t_bk1 := t_add1 + 1
  have hT_bk1 : (runCfg run t_bk1).2 sub.regT = RegVal.ray (copies sub.regT) (2 * a + 1) := by
    rw [hop_bk1, Function.update_self]
    have : (runCfg run t_add1).2 sub.regT = RegVal.ray (copies sub.regT) (2 * a) := by
      simpa [t_add1] using hT_add1
    rw [this]; rfl
  have hA_bk1 : (runCfg run t_bk1).2 sub.regA = RegVal.ray c₀ 0 := by
    rw [hop_bk1, Function.update_of_ne (by intro h; have := congrArg Fin.val h; simp [regA, regT] at this)]
    exact hA_add1
  -- Step 7: appBack1 -> appLoopV
  obtain ⟨k_b1, cSrc_b1, hlt_lv, hT_b1_eq, hq_lv, hT_lv, hA_lv, hoth_lv⟩ :=
    run_xfer_loop run
      (st := sub.stAppBack1) (stInc := sub.stAppBack1a) (stOut := sub.stAppLoopV)
      (rSrc := sub.regT) (rDst := sub.regA)
      (by intro h; have := congrArg Fin.val h; simp [regT, regA] at this)
      (by intro h; have := congrArg Fin.val h; simp [stAppBack1a, stE] at this)
      (by intro h; have := congrArg Fin.val h; simp [stAppLoopV, stE] at this)
      (by intro h; have := congrArg Fin.val h; simp [stAppBack1, stE] at this)
      (fun hs hc => (step_from_mid_spec hs (k := 9) (by omega) (by omega) (by simp [hc, stAppBack1])).2.2.2.2.2.2.2.2.1 rfl)
      (fun hs hc => (step_from_mid_spec hs (k := 10) (by omega) (by omega) (by simp [hc, stAppBack1a])).2.2.2.2.2.2.2.2.2.1 rfl)
      hlt_bk1 hq_bk1 hA_bk1 hEnd
  obtain ⟨hcb1, hkb1⟩ := RegVal.ray.inj (hT_b1_eq.symm.trans hT_bk1)
  subst cSrc_b1; subst k_b1
  let t_lv := t_bk1 + 2 * (2 * a + 1) + 1
  have hA_lv' : (runCfg run t_lv).2 sub.regA = RegVal.ray (copies sub.regA) (2 * a + 1) := by
    rw [hc₀]; simpa [t_lv] using hA_lv
  have hV_lv : (runCfg run t_lv).2 sub.regV = RegVal.ray (copies sub.regV) v := by
    rw [hoth_lv sub.regV (by intro h; have := congrArg Fin.val h; simp [regV, regT] at this)
        (by intro h; have := congrArg Fin.val h; simp [regV, regA] at this),
      hop_bk1, Function.update_of_ne (by intro h; have := congrArg Fin.val h; simp [regV, regT] at this),
      hoth_add1 sub.regV (by intro h; have := congrArg Fin.val h; simp [regV, regA] at this)
        (by intro h; have := congrArg Fin.val h; simp [regV, regT] at this), hc₁]
    simpa [t_dbl1] using hV_dbl1
  have hRest_lv : ∀ j : Fin sub.numRegs, 3 ≤ j.1 → (runCfg run t_lv).2 j = RegVal.ray (copies j) 0 := by
    intro j hj
    have hjA : j ≠ sub.regA := fun h => by have := congrArg Fin.val h; simp [regA] at this; omega
    have hjT : j ≠ sub.regT := fun h => by have := congrArg Fin.val h; simp [regT] at this; omega
    rw [hoth_lv j hjT hjA, hop_bk1, Function.update_of_ne hjT, hoth_add1 j hjA hjT]
    exact hAux_dbl1 j (by omega)
  -- Step 8: appLoopV -> stSub sub.start
  obtain ⟨t_sub, hlt_sub_lo, hlt_sub_hi, hq_sub, hregs_sub⟩ :=
    run_appLoopV run copies hlt_lv hq_lv hEnd hA_lv' hV_lv hT_lv hRest_lv
  -- Step 9: subroutine -> stE
  have hNoE_sub : ∀ s, t_sub ≤ s → s < t₁ → (runCfg run s).1 ≠ sub.stE :=
    fun s hs1 hs2 => hNoE s (by omega) hs2
  obtain ⟨hD, hA_end⟩ :=
    run_subroutine_to_stE run copies hlt_sub_hi hq_sub
      (by simpa [seqApp] using hregs_sub) hEnd hNoE_sub
  rw [hc₀] at hA_end
  exact ⟨c₀, a, v, hA0, hA_end, hD⟩

/-- When `D` is a well-founded tree, any infinite run of `sub.wrap` visits `stE` only finitely often. -/
lemma visits_stE_finite {sub : TreeSubroutine D}
    (hTree : IsNatTree fun s => D s = true)
    (hWF : IsWellFoundedTree fun s => D s = true)
    (run : InfRun sub.wrap) :
    ∃ T : ℕ, ∀ t ≥ T, (runCfg run t).1 ≠ sub.stE := by
  classical
  by_contra hInf
  push Not at hInf
  let nextE : ℕ → ℕ := fun n => Nat.find (hInf n)
  have hnextE_ge : ∀ n, n ≤ nextE n := fun n => (Nat.find_spec (hInf n)).1
  have hnextE_eq : ∀ n, (runCfg run (nextE n)).1 = sub.stE := fun n => (Nat.find_spec (hInf n)).2
  have hnextE_min : ∀ n s, n ≤ s → s < nextE n → (runCfg run s).1 ≠ sub.stE := by
    intro n s hs1 hs2 hEq
    exact Nat.find_min (hInf n) hs2 ⟨hs1, hEq⟩
  let τ : ℕ → ℕ := Nat.rec (nextE 0) (fun _ prev => nextE (prev + 1))
  have hτ_eq : ∀ k, (runCfg run (τ k)).1 = sub.stE := by
    intro k; cases k with
    | zero => exact hnextE_eq 0
    | succ k => exact hnextE_eq (τ k + 1)
  have hτ_lt : ∀ k, τ k < τ (k + 1) := fun k => by
    have := hnextE_ge (τ k + 1)
    change τ k < nextE (τ k + 1)
    omega
  have hτ_noE : ∀ k s, τ k < s → s < τ (k + 1) → (runCfg run s).1 ≠ sub.stE :=
    fun k s hs1 hs2 => hnextE_min (τ k + 1) s (by omega) hs2
  have hround : ∀ k, ∃ c₀ a v : ℕ,
      (runCfg run (τ k)).2 sub.regA = RegVal.ray c₀ a ∧
      (runCfg run (τ (k + 1))).2 sub.regA = RegVal.ray c₀ (seqApp a v) ∧
      D (decodeSeq (seqApp a v)) = true :=
    fun k => one_round_spec run (hτ_lt k) (hτ_eq k) (hτ_eq (k + 1)) (hτ_noE k)
  choose cSeq aSeq vSeq hAstart hAend hDtrue using hround
  have ha_step : ∀ k, aSeq (k + 1) = seqApp (aSeq k) (vSeq k) := by
    intro k
    have h1 := (hAend k).symm.trans (hAstart (k + 1))
    exact (RegVal.ray.inj h1).2.symm
  let s₀ : List ℕ := decodeSeq (aSeq 0)
  let branch : ℕ → ℕ := fun i =>
    if h : i < s₀.length then s₀[i]'h else vSeq (i - s₀.length)
  have hdecode : ∀ m, decodeSeq (aSeq m) =
      List.ofFn (fun i : Fin (s₀.length + m) => branch i.1) := by
    intro m
    induction m with
    | zero =>
      apply List.ext_getElem
      · simp [s₀]
      · intro i h1 h2
        simp [branch, s₀]
    | succ m ih =>
      rw [ha_step m, decodeSeq_seqApp, ih]
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        simp only [List.getElem_ofFn]
        by_cases hi : i < s₀.length + m
        · rw [List.getElem_append_left (by simp [hi])]; simp
        · have heq : i = s₀.length + m := by simp at h2; omega
          subst heq
          rw [List.getElem_append_right (by simp)]
          have hnot : ¬ (s₀.length + m < s₀.length) := by omega
          simp [branch, hnot]
  apply hWF
  refine ⟨branch, fun d => ?_⟩
  have hmem : D (decodeSeq (aSeq (d + 1))) = true := by
    rw [ha_step d]; exact hDtrue d
  rw [hdecode (d + 1)] at hmem
  refine hTree _ _ ?_ hmem
  refine ⟨List.ofFn (fun i : Fin (s₀.length + 1) => branch (d + i.1)), ?_⟩
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp only [List.getElem_ofFn]
    by_cases hi : i < d
    · rw [List.getElem_append_left (by simp [hi])]; simp
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_ofFn, List.getElem_ofFn]
      congr 1; omega

/-- Every infinite run uses arrows `0, 1, 2` only finitely many times. -/
lemma nondet_steps_eventually_ge_three {sub : TreeSubroutine D}
    (hTree : IsNatTree fun s => D s = true)
    (hWF : IsWellFoundedTree fun s => D s = true)
    (run : InfRun sub.wrap) :
    ∃ N : ℕ, ∀ t ≥ N, 3 ≤ (run.arr t).1 := by
  classical
  obtain ⟨T₀, hT₀⟩ := visits_stE_finite hTree hWF run
  have hne01 : ∀ t ≥ T₀, 2 ≤ (run.arr t).1 := by
    intro t ht
    by_contra hlt
    have h01 : (run.arr t).1 = 0 ∨ (run.arr t).1 = 1 := by omega
    have hstep : (sub.wrapArrows[(run.arr t).1]'(run.arr t).2).ValidStep (runCfg run t) (runCfg run (t + 1)) :=
      runValid run t
    have hbase := sub.wrapArrows_getElem_base (run.arr t).1 (by omega) (run.arr t).2
    have hdst : (runCfg run (t + 1)).1 = sub.stE := by
      rcases h01 with h0 | h1
      · have hEq : sub.wrapArrows[(run.arr t).1]'(run.arr t).2 = ⟨sub.stSub sub.accept, sub.stE, .noop⟩ := by
          rw [hbase]; simp [h0, wrapBase]
        rw [hEq] at hstep; exact hstep.2.1
      · have hEq : sub.wrapArrows[(run.arr t).1]'(run.arr t).2 = ⟨sub.stSub sub.accept, sub.stE, .noop⟩ := by
          rw [hbase]; simp [h1, wrapBase]
        rw [hEq] at hstep; exact hstep.2.1
    exact hT₀ (t + 1) (by omega) hdst
  by_cases h2 : ∃ t ≥ T₀, (run.arr t).1 = 2
  · obtain ⟨t₂, ht₂_ge, ht₂_eq⟩ := h2
    refine ⟨t₂ + 1, fun t ht => ?_⟩
    have hge2 := hne01 t (by omega)
    suffices hne2 : (run.arr t).1 ≠ 2 by omega
    have hpost_start : sub.numRegs + 5 ≤ (runCfg run (t₂ + 1)).1.1 := by
      have hstep : (sub.wrapArrows[(run.arr t₂).1]'(run.arr t₂).2).ValidStep (runCfg run t₂) (runCfg run (t₂ + 1)) :=
        runValid run t₂
      have hbase := sub.wrapArrows_getElem_base (run.arr t₂).1 (by omega) (run.arr t₂).2
      have hEq : sub.wrapArrows[(run.arr t₂).1]'(run.arr t₂).2 = ⟨sub.stChoice, sub.stAppDbl1, .noop⟩ := by
        rw [hbase]; simp [ht₂_eq, wrapBase]
      rw [hEq] at hstep
      simp [hstep.2.1, stAppDbl1]
    have hpost : ∀ s, t₂ + 1 ≤ s → sub.numRegs + 5 ≤ (runCfg run s).1.1 := by
      intro s hs
      induction s with
      | zero => omega
      | succ s ih =>
        by_cases hbase : s + 1 = t₂ + 1
        · rw [hbase]; exact hpost_start
        · exact post_closed (runValid run s) (ih (by omega)) (hT₀ (s + 1) (by omega))
    intro heq2
    have hstep : (sub.wrapArrows[(run.arr t).1]'(run.arr t).2).ValidStep (runCfg run t) (runCfg run (t + 1)) :=
      runValid run t
    have hbase := sub.wrapArrows_getElem_base (run.arr t).1 (by omega) (run.arr t).2
    have hEq : sub.wrapArrows[(run.arr t).1]'(run.arr t).2 = ⟨sub.stChoice, sub.stAppDbl1, .noop⟩ := by
      rw [hbase]; simp [heq2, wrapBase]
    rw [hEq] at hstep
    have hge := hpost t ht
    have := congrArg Fin.val hstep.1
    simp [stChoice] at this; omega
  · push Not at h2
    refine ⟨T₀, fun t ht => ?_⟩
    have hge2 := hne01 t ht
    have hne2 := h2 t ht
    omega

end TreeSubroutine

/-- **Lemma 3.1 (well-founded direction)**: If `D` is a well-founded tree, the set of infinite
runs of `sub.wrap` over `RegVal` is countable. -/
theorem wrap_infRun_countable {D : List ℕ → Bool}
    (hTree : IsNatTree fun s => D s = true)
    (hWF : IsWellFoundedTree fun s => D s = true)
    (sub : TreeSubroutine D) :
    Countable (InfRun sub.wrap) := by
  classical
  let cut : InfRun sub.wrap → ℕ :=
    fun r => Nat.find (TreeSubroutine.nondet_steps_eventually_ge_three hTree hWF r)
  have hcut : ∀ (r : InfRun sub.wrap) (t : ℕ), cut r ≤ t → 3 ≤ (r.arr t).1 :=
    fun r => Nat.find_spec (TreeSubroutine.nondet_steps_eventually_ge_three hTree hWF r)
  let enc : InfRun sub.wrap → Config sub.wrap × List (Fin sub.wrap.arrows.length) :=
    fun r => (r.cfg 0, List.ofFn (fun i : Fin (cut r) => r.arr i.1))
  have hinj : Function.Injective enc := by
    intro r₁ r₂ hEq
    rcases Prod.mk.inj hEq with ⟨hcfg0, hlist⟩
    have hlen : cut r₁ = cut r₂ := by
      have := congrArg List.length hlist
      simpa using this
    have harr_lt : ∀ t < cut r₁, r₁.arr t = r₂.arr t := by
      intro t ht
      have hget := congrArg (fun l : List (Fin sub.wrap.arrows.length) => l[t]?) hlist
      simp [ht, ← hlen] at hget
      exact hget
    have harr_unique : ∀ t, r₁.cfg t = r₂.cfg t → r₁.arr t = r₂.arr t := by
      intro t hcfg
      by_cases hlt : t < cut r₁
      · exact harr_lt t hlt
      · have hg1 : 3 ≤ (r₁.arr t).1 := hcut r₁ t (by omega)
        have hg2 : 3 ≤ (r₂.arr t).1 := hcut r₂ t (by omega)
        have hv1 : (sub.wrapArrows[r₁.arr t]).ValidStep (r₁.cfg t) (r₁.cfg (t + 1)) := r₁.valid t
        have hv2 : (sub.wrapArrows[r₂.arr t]).ValidStep (r₁.cfg t) (r₂.cfg (t + 1)) := by
          rw [hcfg]; exact r₂.valid t
        by_cases hAcc : (r₁.cfg t).1 = sub.stSub sub.accept
        · rcases sub.validStep_from_stSub hv1 hAcc with ⟨_, h01, _⟩ | ⟨j, _, _, _, hs⟩
          · omega
          · exfalso; exact sub.no_out_accept _ (List.getElem_mem j.2) hs.1.symm
        · by_cases hCh : (r₁.cfg t).1 = sub.stChoice
          · rcases sub.validStep_from_stChoice hv1 hCh with ⟨h2, _⟩ | ⟨h3a, _⟩
            · omega
            · rcases sub.validStep_from_stChoice hv2 hCh with ⟨h2, _⟩ | ⟨h3b, _⟩
              · omega
              · exact Fin.ext (h3a.trans h3b.symm)
          · exact sub.wrap_det hv1 hv2 hCh hAcc
    have hboth : ∀ t : ℕ, r₁.cfg t = r₂.cfg t ∧ r₁.arr t = r₂.arr t := by
      intro t
      induction t with
      | zero => exact ⟨hcfg0, harr_unique 0 hcfg0⟩
      | succ t ih =>
        have hcfg : r₁.cfg (t + 1) = r₂.cfg (t + 1) := by
          have hv1 := r₁.valid t
          have hv2 := r₂.valid t
          have hArrEq : sub.wrap.arrows[r₁.arr t] = sub.wrap.arrows[r₂.arr t] :=
            congrArg (fun a : Fin sub.wrap.arrows.length => sub.wrap.arrows[a]) ih.2
          rw [← ih.1, ← hArrEq] at hv2
          exact Arrow.validStep_unique hv1 hv2
        exact ⟨hcfg, harr_unique (t + 1) hcfg⟩
    cases r₁; cases r₂
    congr 1
    · funext t; exact (hboth t).1
    · funext t; exact (hboth t).2
  exact Function.Injective.countable hinj

/-! ### Infinite-branch direction (`wrap_branch_runs`) -/

namespace TreeSubroutine

/-- A finite valid run segment from `cStart` to `cEnd`. -/
structure StepSeg (M : CounterMachine) (cStart cEnd : Config M) where
  len : ℕ
  cfg : Fin (len + 1) → Config M
  arr : Fin len → Fin M.arrows.length
  hStart : cfg 0 = cStart
  hEnd : cfg (Fin.last len) = cEnd
  valid : ∀ i : Fin len, (M.arrows[arr i]).ValidStep (cfg i.castSucc) (cfg i.succ)

namespace StepSeg

def refl {M : CounterMachine} (c : Config M) : StepSeg M c c where
  len := 0
  cfg := fun _ => c
  arr := fun i => Fin.elim0 i
  hStart := rfl
  hEnd := rfl
  valid := fun i => Fin.elim0 i

def single {M : CounterMachine} {c₁ c₂ : Config M}
    (idx : Fin M.arrows.length) (h : (M.arrows[idx]).ValidStep c₁ c₂) :
    StepSeg M c₁ c₂ where
  len := 1
  cfg := fun i => if i.1 = 0 then c₁ else c₂
  arr := fun _ => idx
  hStart := rfl
  hEnd := rfl
  valid := fun i => by
    have hi : i.1 = 0 := by omega
    simpa [hi] using h

def trans {M : CounterMachine} {c₁ c₂ c₃ : Config M}
    (s₁ : StepSeg M c₁ c₂) (s₂ : StepSeg M c₂ c₃) : StepSeg M c₁ c₃ where
  len := s₁.len + s₂.len
  cfg := fun i =>
    if h : i.1 < s₁.len then s₁.cfg ⟨i.1, by omega⟩
    else s₂.cfg ⟨i.1 - s₁.len, by omega⟩
  arr := fun i =>
    if h : i.1 < s₁.len then s₁.arr ⟨i.1, h⟩
    else s₂.arr ⟨i.1 - s₁.len, by omega⟩
  hStart := by
    by_cases h : 0 < s₁.len
    · simp only [Fin.val_zero, h, ↓reduceDIte]
      exact s₁.hStart
    · have hl : s₁.len = 0 := by omega
      simp only [Fin.val_zero, h, ↓reduceDIte, Nat.zero_sub]
      have h12 : c₁ = c₂ := s₁.hStart.symm.trans (by
        have : (0 : Fin (s₁.len + 1)) = Fin.last s₁.len := Fin.ext (by simp [hl])
        rw [this]; exact s₁.hEnd)
      exact s₂.hStart.trans h12.symm
  hEnd := by
    have hnot : ¬ (s₁.len + s₂.len < s₁.len) := by omega
    simp only [Fin.val_last, hnot, ↓reduceDIte, Nat.add_sub_cancel_left]
    exact s₂.hEnd
  valid := fun i => by
    by_cases h1 : i.1 < s₁.len
    · simp only [h1, ↓reduceDIte, Fin.val_castSucc, Fin.val_succ]
      by_cases h2 : i.1 + 1 < s₁.len
      · simp only [h2, ↓reduceDIte]
        exact s₁.valid ⟨i.1, h1⟩
      · simp only [h2, ↓reduceDIte]
        have heq : i.1 + 1 = s₁.len := by omega
        have hsub : i.1 + 1 - s₁.len = 0 := by omega
        have hc2 : s₂.cfg ⟨i.1 + 1 - s₁.len, by omega⟩ = s₁.cfg (Fin.last s₁.len) := by
          have : (⟨i.1 + 1 - s₁.len, by omega⟩ : Fin (s₂.len + 1)) = 0 := Fin.ext hsub
          rw [this, s₂.hStart, s₁.hEnd]
        rw [hc2]
        have hs := s₁.valid ⟨i.1, h1⟩
        have hsucc : (⟨i.1, h1⟩ : Fin s₁.len).succ = Fin.last s₁.len := Fin.ext (by simp [heq])
        rwa [hsucc] at hs
    · have h2 : ¬ (i.1 + 1 < s₁.len) := by omega
      simp only [h1, h2, ↓reduceDIte, Fin.val_castSucc, Fin.val_succ]
      have hs := s₂.valid ⟨i.1 - s₁.len, by omega⟩
      have heq : i.1 + 1 - s₁.len = (i.1 - s₁.len) + 1 := by omega
      simpa [heq] using hs

lemma trans_last_arr {M : CounterMachine} {c₁ c₂ c₃ : Config M}
    (s₁ : StepSeg M c₁ c₂) (s₂ : StepSeg M c₂ c₃) (hpos : 0 < s₂.len) :
    (s₁.trans s₂).arr ⟨s₁.len + s₂.len - 1, by simp [trans]; omega⟩ =
      s₂.arr ⟨s₂.len - 1, by omega⟩ := by
  simp only [trans]
  have hnot : ¬ (s₁.len + s₂.len - 1 < s₁.len) := by omega
  simp only [hnot, ↓reduceDIte]
  congr 1; apply Fin.ext; dsimp; omega

end StepSeg

private def baseIdx {D} (sub : TreeSubroutine D) (k : ℕ) (hk : k < 28) :
    Fin sub.wrap.arrows.length :=
  ⟨k, by change k < sub.wrapArrows.length; rw [sub.wrapArrows_length]; omega⟩

private lemma base_validStep {D} (sub : TreeSubroutine D) (k : ℕ) (hk : k < 28)
    {c₁ c₂ : sub.WrapCfg}
    (h : (sub.wrapBase[k]'(by rw [sub.wrapBase_length]; exact hk)).ValidStep c₁ c₂) :
    (sub.wrap.arrows[sub.baseIdx k hk]).ValidStep c₁ c₂ := by
  change (sub.wrapArrows[k]'(by rw [sub.wrapArrows_length]; omega)).ValidStep c₁ c₂
  rw [sub.wrapArrows_getElem_base k hk]; exact h

/-- Standard ray configuration from a register-value function `Fin sub.numRegs → ℕ`. -/
private def stdReg {D} (sub : TreeSubroutine D) (v : Fin sub.numRegs → ℕ) :
    Fin sub.numRegs → RegVal :=
  fun r => RegVal.ray 0 (v r)

/-- Build a `StepSeg` clearing register `r` from `n` down to `0`. -/
private def segClearReg {D} (sub : TreeSubroutine D)
    (r : ℕ) (hr1 : 1 ≤ r) (hr2 : r < sub.numRegs)
    (v : Fin sub.numRegs → ℕ) :
    StepSeg sub.wrap (sub.stClear r hr2, sub.stdReg v)
      (sub.clearNext r, sub.stdReg (Function.update v ⟨r, hr2⟩ 0)) := by
  let rr : Fin sub.numRegs := ⟨r, hr2⟩
  suffices ∀ (n : ℕ) (w : Fin sub.numRegs → ℕ), w rr = n →
      StepSeg sub.wrap (sub.stClear r hr2, sub.stdReg w)
        (sub.clearNext r, sub.stdReg (Function.update w rr 0)) from
    this (v rr) v rfl
  intro n
  induction n with
  | zero =>
    intro w hw
    let idx : Fin sub.wrap.arrows.length :=
      ⟨28 + 2 * (r - 1) + 1, by change _ < sub.wrapArrows.length; rw [sub.wrapArrows_length]; omega⟩
    refine StepSeg.single idx ?_
    change (sub.wrapArrows[idx.1]'idx.2).ValidStep _ _
    have hget : sub.wrapArrows[idx.1]'idx.2 = ⟨sub.stClear r hr2, sub.clearNext r, .isZero rr⟩ := by
      have h1 := sub.wrapArrows_getElem_clear idx.1 (by dsimp [idx]; omega) (by dsimp [idx]; omega) idx.2
      have h2 := sub.clearArrows_getElem (2 * (r - 1) + 1) (by rw [clearArrows_length]; omega)
      have h3 : sub.clearArrows[idx.1 - 28]'(by rw [clearArrows_length]; dsimp [idx]; omega) =
          sub.clearArrows[2 * (r - 1) + 1]'(by rw [clearArrows_length]; omega) := by
        congr 1; dsimp [idx]; omega
      rw [h1, h3, h2]
      have hdiv : (2 * (r - 1) + 1) / 2 + 1 = r := by omega
      simp [hdiv, rr]
    rw [hget]
    refine ⟨rfl, rfl, ?_, ?_⟩
    · simp [stdReg, hw, RegVal.pred]
    · funext j; simp only [stdReg]
      by_cases hj : j = rr
      · subst hj; simp [hw]
      · simp [Function.update_of_ne hj]
  | succ n ih =>
    intro w hw
    let idx : Fin sub.wrap.arrows.length :=
      ⟨28 + 2 * (r - 1), by change _ < sub.wrapArrows.length; rw [sub.wrapArrows_length]; omega⟩
    let w' := Function.update w rr n
    have hstep : (sub.wrap.arrows[idx]).ValidStep (sub.stClear r hr2, sub.stdReg w)
        (sub.stClear r hr2, sub.stdReg w') := by
      change (sub.wrapArrows[idx.1]'idx.2).ValidStep _ _
      have hget : sub.wrapArrows[idx.1]'idx.2 = ⟨sub.stClear r hr2, sub.stClear r hr2, .dec rr⟩ := by
        have h1 := sub.wrapArrows_getElem_clear idx.1 (by dsimp [idx]; omega) (by dsimp [idx]; omega) idx.2
        have h2 := sub.clearArrows_getElem (2 * (r - 1)) (by rw [clearArrows_length]; omega)
        have h3 : sub.clearArrows[idx.1 - 28]'(by rw [clearArrows_length]; dsimp [idx]; omega) =
            sub.clearArrows[2 * (r - 1)]'(by rw [clearArrows_length]; omega) := by
          congr 1; dsimp [idx]; omega
        rw [h1, h3, h2]
        have hrsub : r - 1 + 1 = r := by omega
        simp [rr, hrsub]
      rw [hget]
      refine ⟨rfl, rfl, ?_, fun j hj => ?_⟩
      · simp [stdReg, w', hw, RegVal.pred]
      · simp [stdReg, w', Function.update_of_ne hj]
    have htail := ih w' (by simp [w'])
    have hupd : Function.update w' rr 0 = Function.update w rr 0 := by simp [w']
    rw [hupd] at htail
    exact (StepSeg.single idx hstep).trans htail

/-- Build a `StepSeg` clearing registers `r .. numRegs - 1`. -/
private def segClearFrom {D} (sub : TreeSubroutine D)
    (r : ℕ) (hr1 : 1 ≤ r) (hr2 : r < sub.numRegs)
    (v : Fin sub.numRegs → ℕ) :
    StepSeg sub.wrap (sub.stClear r hr2, sub.stdReg v)
      (sub.stXferA1, sub.stdReg (fun j => if j.1 < r then v j else 0)) := by
  suffices ∀ (m r : ℕ) (hr1 : 1 ≤ r) (hr2 : r < sub.numRegs) (_ : sub.numRegs - r = m)
      (v : Fin sub.numRegs → ℕ),
      StepSeg sub.wrap (sub.stClear r hr2, sub.stdReg v)
        (sub.stXferA1, sub.stdReg (fun j => if j.1 < r then v j else 0)) from
    this (sub.numRegs - r) r hr1 hr2 rfl v
  intro m
  induction m with
  | zero => intro r _ hr2 hm; omega
  | succ m ih =>
    intro r hr1 hr2 hm v
    let s1 := sub.segClearReg r hr1 hr2 v
    by_cases hnext : r + 1 < sub.numRegs
    · have hq : sub.clearNext r = sub.stClear (r + 1) hnext := by simp [clearNext, hnext]
      let s1' : StepSeg sub.wrap (sub.stClear r hr2, sub.stdReg v)
          (sub.stClear (r + 1) hnext, sub.stdReg (Function.update v ⟨r, hr2⟩ 0)) := hq ▸ s1
      let s2 := ih (r + 1) (by omega) hnext (by omega) (Function.update v ⟨r, hr2⟩ 0)
      have hEq : (fun j : Fin sub.numRegs => if j.1 < r + 1 then Function.update v ⟨r, hr2⟩ 0 j else 0) =
          (fun j : Fin sub.numRegs => if j.1 < r then v j else 0) := by
        funext j
        by_cases hj : j.1 < r
        · have hj1 : j.1 < r + 1 := by omega
          have hne : j ≠ ⟨r, hr2⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          simp [hj, hj1, Function.update_of_ne hne]
        · by_cases hjr : j.1 = r
          · have hjEq : j = ⟨r, hr2⟩ := Fin.ext hjr
            subst hjEq; simp
          · have hnot : ¬ (j.1 < r + 1) := by omega
            simp [hj, hnot]
      rw [hEq] at s2
      exact s1'.trans s2
    · have hq : sub.clearNext r = sub.stXferA1 := by simp [clearNext, hnext]
      have hEq : Function.update v ⟨r, hr2⟩ 0 = (fun j : Fin sub.numRegs => if j.1 < r then v j else 0) := by
        funext j
        by_cases hj : j.1 < r
        · have hne : j ≠ ⟨r, hr2⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          simp [hj, Function.update_of_ne hne]
        · have hjEq : j = ⟨r, hr2⟩ := Fin.ext (by dsimp; have := j.2; omega)
          subst hjEq; simp
      rw [hq, hEq] at s1
      exact s1

/-- Generic forward single-increment transfer segment on standard rays. -/
private def segXfer {D} (sub : TreeSubroutine D)
    {st stInc stOut : Fin sub.wrapNumStates} {rSrc rDst : Fin sub.numRegs}
    (hne : rSrc ≠ rDst)
    (kDec kInc kZero : ℕ) (hkDec : kDec < 28) (hkInc : kInc < 28) (hkZero : kZero < 28)
    (hDec : sub.wrapBase[kDec]'(by rw [sub.wrapBase_length]; exact hkDec) = ⟨st, stInc, .dec rSrc⟩)
    (hInc : sub.wrapBase[kInc]'(by rw [sub.wrapBase_length]; exact hkInc) = ⟨stInc, st, .inc rDst⟩)
    (hZero : sub.wrapBase[kZero]'(by rw [sub.wrapBase_length]; exact hkZero) = ⟨st, stOut, .isZero rSrc⟩)
    (n : ℕ) (v : Fin sub.numRegs → ℕ) (hSrc : v rSrc = n) :
    StepSeg sub.wrap (st, sub.stdReg v)
      (stOut, sub.stdReg (Function.update (Function.update v rSrc 0) rDst (v rDst + n))) := by
  induction n generalizing v with
  | zero =>
    refine StepSeg.single (sub.baseIdx kZero hkZero) (sub.base_validStep kZero hkZero ?_)
    rw [hZero]
    refine ⟨rfl, rfl, ?_, ?_⟩
    · simp [stdReg, hSrc, RegVal.pred]
    · funext j; simp only [stdReg]
      by_cases hj1 : j = rDst
      · subst hj1; simp
      · by_cases hj2 : j = rSrc
        · subst hj2; simp [Function.update_of_ne hj1, hSrc]
        · simp [Function.update_of_ne hj1, Function.update_of_ne hj2]
  | succ n ih =>
    let v1 := Function.update v rSrc n
    let v2 := Function.update v1 rDst (v rDst + 1)
    have hs1 : (sub.wrap.arrows[sub.baseIdx kDec hkDec]).ValidStep (st, sub.stdReg v) (stInc, sub.stdReg v1) := by
      refine sub.base_validStep kDec hkDec ?_
      rw [hDec]
      refine ⟨rfl, rfl, ?_, fun j hj => ?_⟩
      · simp [stdReg, v1, hSrc, RegVal.pred]
      · simp [stdReg, v1, Function.update_of_ne hj]
    have hs2 : (sub.wrap.arrows[sub.baseIdx kInc hkInc]).ValidStep (stInc, sub.stdReg v1) (st, sub.stdReg v2) := by
      refine sub.base_validStep kInc hkInc ?_
      rw [hInc]
      refine ⟨rfl, rfl, ?_⟩
      funext j
      by_cases hj : j = rDst
      · subst hj; simp [stdReg, v2, v1, Function.update_of_ne hne.symm, RegVal.succ]
      · simp [stdReg, v2, Function.update_of_ne hj]
    have hSrc2 : v2 rSrc = n := by simp [v2, v1, Function.update_of_ne hne]
    let tail := ih v2 hSrc2
    have hEq : Function.update (Function.update v2 rSrc 0) rDst (v2 rDst + n) =
        Function.update (Function.update v rSrc 0) rDst (v rDst + (n + 1)) := by
      funext j
      by_cases hj1 : j = rDst
      · subst hj1; simp [v2]; omega
      · by_cases hj2 : j = rSrc
        · subst hj2; simp [Function.update_of_ne hj1]
        · simp [v2, v1, Function.update_of_ne hj1, Function.update_of_ne hj2]
    rw [hEq] at tail
    exact ((StepSeg.single (sub.baseIdx kDec hkDec) hs1).trans
      (StepSeg.single (sub.baseIdx kInc hkInc) hs2)).trans tail

/-- Generic forward double-increment loop segment on standard rays. -/
private def segDbl {D} (sub : TreeSubroutine D)
    {st stA stB stOut : Fin sub.wrapNumStates} {rSrc rDst : Fin sub.numRegs}
    (hne : rSrc ≠ rDst)
    (kDec kInc1 kInc2 kZero : ℕ)
    (hkDec : kDec < 28) (hkInc1 : kInc1 < 28) (hkInc2 : kInc2 < 28) (hkZero : kZero < 28)
    (hDec : sub.wrapBase[kDec]'(by rw [sub.wrapBase_length]; exact hkDec) = ⟨st, stA, .dec rSrc⟩)
    (hInc1 : sub.wrapBase[kInc1]'(by rw [sub.wrapBase_length]; exact hkInc1) = ⟨stA, stB, .inc rDst⟩)
    (hInc2 : sub.wrapBase[kInc2]'(by rw [sub.wrapBase_length]; exact hkInc2) = ⟨stB, st, .inc rDst⟩)
    (hZero : sub.wrapBase[kZero]'(by rw [sub.wrapBase_length]; exact hkZero) = ⟨st, stOut, .isZero rSrc⟩)
    (n : ℕ) (v : Fin sub.numRegs → ℕ) (hSrc : v rSrc = n) :
    StepSeg sub.wrap (st, sub.stdReg v)
      (stOut, sub.stdReg (Function.update (Function.update v rSrc 0) rDst (v rDst + 2 * n))) := by
  induction n generalizing v with
  | zero =>
    refine StepSeg.single (sub.baseIdx kZero hkZero) (sub.base_validStep kZero hkZero ?_)
    rw [hZero]
    refine ⟨rfl, rfl, ?_, ?_⟩
    · simp [stdReg, hSrc, RegVal.pred]
    · funext j; simp only [stdReg]
      by_cases hj1 : j = rDst
      · subst hj1; simp
      · by_cases hj2 : j = rSrc
        · subst hj2; simp [Function.update_of_ne hj1, hSrc]
        · simp [Function.update_of_ne hj1, Function.update_of_ne hj2]
  | succ n ih =>
    let v1 := Function.update v rSrc n
    let v2 := Function.update v1 rDst (v rDst + 1)
    let v3 := Function.update v2 rDst (v rDst + 2)
    have hs1 : (sub.wrap.arrows[sub.baseIdx kDec hkDec]).ValidStep (st, sub.stdReg v) (stA, sub.stdReg v1) := by
      refine sub.base_validStep kDec hkDec ?_
      rw [hDec]
      refine ⟨rfl, rfl, ?_, fun j hj => ?_⟩
      · simp [stdReg, v1, hSrc, RegVal.pred]
      · simp [stdReg, v1, Function.update_of_ne hj]
    have hs2 : (sub.wrap.arrows[sub.baseIdx kInc1 hkInc1]).ValidStep (stA, sub.stdReg v1) (stB, sub.stdReg v2) := by
      refine sub.base_validStep kInc1 hkInc1 ?_
      rw [hInc1]
      refine ⟨rfl, rfl, ?_⟩
      funext j
      by_cases hj : j = rDst
      · subst hj; simp [stdReg, v2, v1, Function.update_of_ne hne.symm, RegVal.succ]
      · simp [stdReg, v2, Function.update_of_ne hj]
    have hs3 : (sub.wrap.arrows[sub.baseIdx kInc2 hkInc2]).ValidStep (stB, sub.stdReg v2) (st, sub.stdReg v3) := by
      refine sub.base_validStep kInc2 hkInc2 ?_
      rw [hInc2]
      refine ⟨rfl, rfl, ?_⟩
      funext j
      by_cases hj : j = rDst
      · subst hj; simp [stdReg, v3, v2, RegVal.succ]
      · simp [stdReg, v3, Function.update_of_ne hj]
    have hSrc3 : v3 rSrc = n := by simp [v3, v2, v1, Function.update_of_ne hne]
    let tail := ih v3 hSrc3
    have hEq : Function.update (Function.update v3 rSrc 0) rDst (v3 rDst + 2 * n) =
        Function.update (Function.update v rSrc 0) rDst (v rDst + 2 * (n + 1)) := by
      funext j
      by_cases hj1 : j = rDst
      · subst hj1; simp [v3]; omega
      · by_cases hj2 : j = rSrc
        · subst hj2; simp [Function.update_of_ne hj1]
        · simp [v3, v2, v1, Function.update_of_ne hj1, Function.update_of_ne hj2]
    rw [hEq] at tail
    exact (((StepSeg.single (sub.baseIdx kDec hkDec) hs1).trans
      (StepSeg.single (sub.baseIdx kInc1 hkInc1) hs2)).trans
      (StepSeg.single (sub.baseIdx kInc2 hkInc2) hs3)).trans tail

/-- Build a `StepSeg` choosing `val` at `stChoice` and entering `stAppDbl1`. -/
private def segChoice {D} (sub : TreeSubroutine D) (val : ℕ) (v : Fin sub.numRegs → ℕ) :
    StepSeg sub.wrap (sub.stChoice, sub.stdReg v)
      (sub.stAppDbl1, sub.stdReg (Function.update v sub.regV (v sub.regV + val))) := by
  induction val generalizing v with
  | zero =>
    refine StepSeg.single (sub.baseIdx 2 (by omega)) (sub.base_validStep 2 (by omega) ?_)
    refine ⟨rfl, rfl, ?_⟩
    funext j; by_cases hj : j = sub.regV <;> simp [stdReg, hj]
  | succ val ih =>
    let v1 := Function.update v sub.regV (v sub.regV + 1)
    have hs : (sub.wrap.arrows[sub.baseIdx 3 (by omega)]).ValidStep
        (sub.stChoice, sub.stdReg v) (sub.stChoice, sub.stdReg v1) := by
      refine sub.base_validStep 3 (by omega) ?_
      refine ⟨rfl, rfl, ?_⟩
      funext j
      by_cases hj : j = sub.regV
      · subst hj; simp [stdReg, v1, RegVal.succ]
      · simp [stdReg, v1, Function.update_of_ne hj]
    let tail := ih v1
    have hEq : Function.update v1 sub.regV (v1 sub.regV + val) =
        Function.update v sub.regV (v sub.regV + (val + 1)) := by
      funext j
      by_cases hj : j = sub.regV
      · subst hj; simp [v1]; omega
      · simp [v1, Function.update_of_ne hj]
    rw [hEq] at tail
    exact (StepSeg.single (sub.baseIdx 3 (by omega)) hs).trans tail

/-- Standard register function with `regA = a`, `regV = v`, and all other registers `0`. -/
private def regAV {D} (sub : TreeSubroutine D) (a v : ℕ) : Fin sub.numRegs → ℕ :=
  fun j => if j.1 = 0 then a else if j.1 = 1 then v else 0

/-- Forward `appLoopV` segment multiplying `regA` by `2^v`. -/
private def segAppLoopV {D} (sub : TreeSubroutine D) (v x : ℕ) :
    StepSeg sub.wrap (sub.stAppLoopV, sub.stdReg (sub.regAV x v))
      (sub.stSub sub.start, sub.stdReg (sub.regAV (2 ^ v * x) 0)) := by
  have hRegs := sub.hRegs
  induction v generalizing x with
  | zero =>
    refine StepSeg.single (sub.baseIdx 20 (by omega)) (sub.base_validStep 20 (by omega) ?_)
    refine ⟨rfl, rfl, ?_, ?_⟩
    · simp [stdReg, regAV, regV, RegVal.pred]
    · funext j; simp [stdReg, regAV]
  | succ v ih =>
    have hs1 : (sub.wrap.arrows[sub.baseIdx 19 (by omega)]).ValidStep
        (sub.stAppLoopV, sub.stdReg (sub.regAV x (v + 1)))
        (sub.stAppDbl2, sub.stdReg (sub.regAV x v)) := by
      refine sub.base_validStep 19 (by omega) ?_
      refine ⟨rfl, rfl, ?_, fun j hj => ?_⟩
      · simp [stdReg, regAV, regV, RegVal.pred]
      · have hj1 : j.1 ≠ 1 := fun h => hj (Fin.ext h)
        simp [stdReg, regAV, hj1]
    let sDbl := sub.segDbl
      (st := sub.stAppDbl2) (stA := sub.stAppDbl2a) (stB := sub.stAppDbl2b) (stOut := sub.stAppBack2)
      (rSrc := sub.regA) (rDst := sub.regT)
      (by intro h; have := congrArg Fin.val h; simp [regA, regT] at this)
      21 22 23 24 (by omega) (by omega) (by omega) (by omega) rfl rfl rfl rfl
      x (sub.regAV x v) (by simp [regAV, regA])
    let w1 := Function.update (Function.update (sub.regAV x v) sub.regA 0) sub.regT (sub.regAV x v sub.regT + 2 * x)
    let sBk := sub.segXfer
      (st := sub.stAppBack2) (stInc := sub.stAppBack2a) (stOut := sub.stAppLoopV)
      (rSrc := sub.regT) (rDst := sub.regA)
      (by intro h; have := congrArg Fin.val h; simp [regT, regA] at this)
      25 26 27 (by omega) (by omega) (by omega) rfl rfl rfl
      (2 * x) w1 (by simp [w1, regAV, regT])
    have hEq : Function.update (Function.update w1 sub.regT 0) sub.regA (w1 sub.regA + 2 * x) =
        sub.regAV (2 * x) v := by
      funext j
      by_cases hj0 : j.1 = 0
      · have hjEq : j = sub.regA := Fin.ext hj0
        subst hjEq; simp [w1, regAV, regA, regT]
      · have hjA : j ≠ sub.regA := fun h => hj0 (congrArg Fin.val h)
        by_cases hj2 : j.1 = 2
        · have hjEq : j = sub.regT := Fin.ext hj2
          rw [Function.update_of_ne hjA, hjEq, Function.update_self]
          simp [regAV, regT]
        · have hjT : j ≠ sub.regT := fun h => hj2 (congrArg Fin.val h)
          simp [w1, Function.update_of_ne hjA, Function.update_of_ne hjT, regAV, hj0]
    rw [hEq] at sBk
    let sNext := ih (2 * x)
    have hPow : 2 ^ v * (2 * x) = 2 ^ (v + 1) * x := by rw [pow_succ]; ring
    rw [hPow] at sNext
    exact ((StepSeg.single (sub.baseIdx 19 (by omega)) hs1).trans sDbl).trans (sBk.trans sNext)

/-- Bundled result of one complete round from `stE` to `stE` ending with arrow `0`. -/
private structure OneRoundRes {D} (sub : TreeSubroutine D)
    (a v : ℕ) (regsIn : Fin sub.numRegs → ℕ) where
  regsOut : Fin sub.numRegs → ℕ
  seg : StepSeg sub.wrap (sub.stE, sub.stdReg regsIn) (sub.stE, sub.stdReg regsOut)
  hAOut : regsOut sub.regA = seqApp a v
  hPos : 0 < seg.len
  hLastArr : seg.arr ⟨seg.len - 1, by omega⟩ = sub.baseIdx 0 (by omega)

/-- One complete round from `(stE, stdReg regsIn)` to `(stE, stdReg regsOut)` choosing `v`,
    ending with arrow `0`. -/
private noncomputable def segOneRound {D} (sub : TreeSubroutine D)
    (a v : ℕ) (hD : D (decodeSeq (seqApp a v)) = true)
    (regsIn : Fin sub.numRegs → ℕ) (hA : regsIn sub.regA = a) :
    sub.OneRoundRes a v regsIn := by
  have hRegs := sub.hRegs
  let s0 : StepSeg sub.wrap (sub.stE, sub.stdReg regsIn) (sub.stClear 1 (by omega), sub.stdReg regsIn) :=
    StepSeg.single (sub.baseIdx 4 (by omega)) (sub.base_validStep 4 (by omega) ⟨rfl, rfl, rfl⟩)
  let s1 := sub.segClearFrom 1 (by omega) (by omega) regsIn
  have hEq1 : (fun j : Fin sub.numRegs => if j.1 < 1 then regsIn j else 0) = sub.regAV a 0 := by
    funext j
    by_cases hj0 : j.1 = 0
    · have hjEq : j = sub.regA := Fin.ext hj0
      rw [hjEq, hA]; simp [regAV, regA]
    · have hnot : ¬ (j.1 < 1) := by omega
      simp [hnot, regAV, hj0]
  rw [hEq1] at s1
  let s2 := sub.segXfer
    (st := sub.stXferA1) (stInc := sub.stXferA1Inc) (stOut := sub.stXfer1A)
    (rSrc := sub.regA) (rDst := sub.regV)
    (by intro h; have := congrArg Fin.val h; simp [regA, regV] at this)
    5 6 7 (by omega) (by omega) (by omega) rfl rfl rfl
    a (sub.regAV a 0) (by simp [regAV, regA])
  have hEq2 : Function.update (Function.update (sub.regAV a 0) sub.regA 0) sub.regV
      (sub.regAV a 0 sub.regV + a) = sub.regAV 0 a := by
    funext j
    by_cases hj1 : j.1 = 1
    · have hjEq : j = sub.regV := Fin.ext hj1; subst hjEq; simp [regAV, regV]
    · have hjV : j ≠ sub.regV := fun h => hj1 (congrArg Fin.val h)
      by_cases hj0 : j.1 = 0
      · have hjEq : j = sub.regA := Fin.ext hj0
        rw [Function.update_of_ne hjV, hjEq, Function.update_self]; simp [regAV, regA]
      · have hjA : j ≠ sub.regA := fun h => hj0 (congrArg Fin.val h)
        simp [Function.update_of_ne hjV, Function.update_of_ne hjA, regAV, hj0, hj1]
  rw [hEq2] at s2
  let s3 := sub.segXfer
    (st := sub.stXfer1A) (stInc := sub.stXfer1AInc) (stOut := sub.stChoice)
    (rSrc := sub.regV) (rDst := sub.regA)
    (by intro h; have := congrArg Fin.val h; simp [regV, regA] at this)
    8 9 10 (by omega) (by omega) (by omega) rfl rfl rfl
    a (sub.regAV 0 a) (by simp [regAV, regV])
  have hEq3 : Function.update (Function.update (sub.regAV 0 a) sub.regV 0) sub.regA
      (sub.regAV 0 a sub.regA + a) = sub.regAV a 0 := by
    funext j
    by_cases hj0 : j.1 = 0
    · have hjEq : j = sub.regA := Fin.ext hj0; subst hjEq; simp [regAV, regA]
    · have hjA : j ≠ sub.regA := fun h => hj0 (congrArg Fin.val h)
      by_cases hj1 : j.1 = 1
      · have hjEq : j = sub.regV := Fin.ext hj1
        rw [Function.update_of_ne hjA, hjEq, Function.update_self]; simp [regAV, regV]
      · have hjV : j ≠ sub.regV := fun h => hj1 (congrArg Fin.val h)
        simp [Function.update_of_ne hjA, Function.update_of_ne hjV, regAV, hj0, hj1]
  rw [hEq3] at s3
  let s4 := sub.segChoice v (sub.regAV a 0)
  have hEq4 : Function.update (sub.regAV a 0) sub.regV (sub.regAV a 0 sub.regV + v) =
      sub.regAV a v := by
    funext j
    by_cases hj1 : j.1 = 1
    · have hjEq : j = sub.regV := Fin.ext hj1; subst hjEq; simp [regAV, regV]
    · have hjV : j ≠ sub.regV := fun h => hj1 (congrArg Fin.val h)
      simp [Function.update_of_ne hjV, regAV, hj1]
  rw [hEq4] at s4
  let s5 := sub.segDbl
    (st := sub.stAppDbl1) (stA := sub.stAppDbl1a) (stB := sub.stAppDbl1b) (stOut := sub.stAppAdd1)
    (rSrc := sub.regA) (rDst := sub.regT)
    (by intro h; have := congrArg Fin.val h; simp [regA, regT] at this)
    11 12 13 14 (by omega) (by omega) (by omega) (by omega) rfl rfl rfl rfl
    a (sub.regAV a v) (by simp [regAV, regA])
  let w5 := Function.update (Function.update (sub.regAV a v) sub.regA 0) sub.regT
    (sub.regAV a v sub.regT + 2 * a)
  let w6 := Function.update w5 sub.regT (2 * a + 1)
  let s6 : StepSeg sub.wrap (sub.stAppAdd1, sub.stdReg w5) (sub.stAppBack1, sub.stdReg w6) :=
    StepSeg.single (sub.baseIdx 15 (by omega)) (sub.base_validStep 15 (by omega) ⟨rfl, rfl, by
      funext j
      by_cases hj : j = sub.regT
      · subst hj; simp [stdReg, w6, w5, regAV, regT, RegVal.succ]
      · simp [stdReg, w6, Function.update_of_ne hj]⟩)
  let s7 := sub.segXfer
    (st := sub.stAppBack1) (stInc := sub.stAppBack1a) (stOut := sub.stAppLoopV)
    (rSrc := sub.regT) (rDst := sub.regA)
    (by intro h; have := congrArg Fin.val h; simp [regT, regA] at this)
    16 17 18 (by omega) (by omega) (by omega) rfl rfl rfl
    (2 * a + 1) w6 (by simp [w6])
  have hEq7 : Function.update (Function.update w6 sub.regT 0) sub.regA (w6 sub.regA + (2 * a + 1)) =
      sub.regAV (2 * a + 1) v := by
    funext j
    by_cases hj0 : j.1 = 0
    · have hjEq : j = sub.regA := Fin.ext hj0
      subst hjEq; simp [w6, w5, regAV, regA, regT]
    · have hjA : j ≠ sub.regA := fun h => hj0 (congrArg Fin.val h)
      by_cases hj2 : j.1 = 2
      · have hjEq : j = sub.regT := Fin.ext hj2
        rw [Function.update_of_ne hjA, hjEq, Function.update_self]
        simp [regAV, regT]
      · have hjT : j ≠ sub.regT := fun h => hj2 (congrArg Fin.val h)
        simp [w6, w5, Function.update_of_ne hjA, Function.update_of_ne hjT, regAV, hj0]
  rw [hEq7] at s7
  let s8 := sub.segAppLoopV v (2 * a + 1)
  have hcomp := sub.complete (seqApp a v) hD
  let subLen := Classical.choose hcomp
  let hcomp1 := Classical.choose_spec hcomp
  let subCfg := Classical.choose hcomp1
  let hcomp2 := Classical.choose_spec hcomp1
  let subArr := Classical.choose hcomp2
  have hcomp3 := Classical.choose_spec hcomp2
  let regsOut : Fin sub.numRegs → ℕ := fun r => Classical.choose (hcomp3.2.2.2.1 r)
  have hregsOut_eq : (subCfg (Fin.last subLen)).2 = sub.stdReg regsOut := by
    funext r; exact Classical.choose_spec (hcomp3.2.2.2.1 r)
  have hregsOut_A : regsOut sub.regA = seqApp a v := by
    have h1 : sub.stdReg regsOut sub.regA = RegVal.ray 0 (seqApp a v) := by
      rw [← hregsOut_eq]; exact hcomp3.2.2.2.2
    exact (RegVal.ray.inj h1).2
  have hstartEq : sub.stdReg (sub.regAV (2 ^ v * (2 * a + 1)) 0) =
      (fun r : Fin sub.numRegs => RegVal.ray 0 (if r.1 = 0 then seqApp a v else 0)) := by
    funext r
    by_cases hr0 : r.1 = 0 <;> simp [stdReg, regAV, seqApp, hr0]
  let s9 : StepSeg sub.wrap
      (sub.stSub sub.start, sub.stdReg (sub.regAV (2 ^ v * (2 * a + 1)) 0))
      (sub.stSub sub.accept, sub.stdReg regsOut) :=
    { len := subLen
      cfg := fun i => (sub.stSub (subCfg i).1, (subCfg i).2)
      arr := fun i => ⟨28 + 2 * (sub.numRegs - 1) + (subArr i).1, by
        change _ < sub.wrapArrows.length; rw [sub.wrapArrows_length]; have := (subArr i).2; omega⟩
      hStart := by
        apply Prod.ext
        · change sub.stSub (subCfg 0).1 = sub.stSub sub.start
          congr 1; exact congrArg Prod.fst hcomp3.2.1
        · change (subCfg 0).2 = sub.stdReg (sub.regAV (2 ^ v * (2 * a + 1)) 0)
          rw [hstartEq]; exact congrArg Prod.snd hcomp3.2.1
      hEnd := by
        apply Prod.ext
        · dsimp; rw [hcomp3.2.2.1]
        · dsimp; exact hregsOut_eq
      valid := fun i => by
        change (sub.wrapArrows[28 + 2 * (sub.numRegs - 1) + (subArr i).1]'(by
          rw [sub.wrapArrows_length]; have := (subArr i).2; omega)).ValidStep _ _
        have hget := sub.wrapArrows_getElem_sub (28 + 2 * (sub.numRegs - 1) + (subArr i).1)
          (by omega) (by rw [sub.wrapArrows_length]; have := (subArr i).2; omega)
        dsimp only at hget ⊢
        rw [hget]
        have hs := hcomp3.1 i
        have hidx : 28 + 2 * (sub.numRegs - 1) + (subArr i).1 - (28 + 2 * (sub.numRegs - 1)) =
            (subArr i).1 := by omega
        refine ⟨?_, ?_, ?_⟩
        · dsimp; congr 1; simpa [hidx] using hs.1
        · dsimp; congr 1; simpa [hidx] using hs.2.1
        · simpa [hidx] using hs.2.2 }
  let s10 : StepSeg sub.wrap (sub.stSub sub.accept, sub.stdReg regsOut) (sub.stE, sub.stdReg regsOut) :=
    StepSeg.single (sub.baseIdx 0 (by omega)) (sub.base_validStep 0 (by omega) ⟨rfl, rfl, rfl⟩)
  let sPrefix := ((((((((s0.trans s1).trans s2).trans s3).trans s4).trans s5).trans s6).trans s7).trans s8).trans s9
  let sFull := sPrefix.trans s10
  refine ⟨regsOut, sFull, hregsOut_A, by simp [sFull, StepSeg.trans, s10, StepSeg.single], ?_⟩
  exact StepSeg.trans_last_arr sPrefix s10 (by simp [s10, StepSeg.single])

/-- Concatenate an infinite sequence of non-empty segments into an `InfRun`. -/
private noncomputable def concatInfSegs {M : CounterMachine}
    (C : ℕ → Config M)
    (S : ∀ m, StepSeg M (C m) (C (m + 1)))
    (hPos : ∀ m, 0 < (S m).len) :
    { r : InfRun M // ∃ times : ℕ → ℕ, StrictMono times ∧
        ∀ m, r.arr (times m) = (S m).arr ⟨(S m).len - 1, by have := hPos m; omega⟩ } := by
  classical
  let startPos : ℕ → ℕ := Nat.rec 0 (fun m prev => prev + (S m).len)
  have hstart_step : ∀ m, startPos (m + 1) = startPos m + (S m).len := fun _ => rfl
  have hstart_ge : ∀ m, m ≤ startPos m := by
    intro m; induction m with
    | zero => exact le_rfl
    | succ m ih => rw [hstart_step]; have := hPos m; omega
  have hstart_mono : StrictMono startPos := by
    refine strictMono_nat_of_lt_succ (fun m => ?_)
    rw [hstart_step]; have := hPos m; omega
  have hex : ∀ t : ℕ, ∃ m, t < startPos (m + 1) :=
    fun t => ⟨t, by have := hstart_ge (t + 1); omega⟩
  let segOf : ℕ → ℕ := fun t => Nat.find (hex t)
  have hseg_lt : ∀ t, t < startPos (segOf t + 1) := fun t => Nat.find_spec (hex t)
  have hseg_ge : ∀ t, startPos (segOf t) ≤ t := by
    intro t
    cases hm : segOf t with
    | zero => exact Nat.zero_le _
    | succ m =>
      by_contra hlt
      push Not at hlt
      exact Nat.find_min (hex t) (show m < segOf t by omega) hlt
  have hseg_unique : ∀ t m, startPos m ≤ t → t < startPos (m + 1) → segOf t = m := by
    intro t m h1 h2
    have hle : segOf t ≤ m := Nat.find_min' (hex t) h2
    by_contra hne
    have hlt : segOf t + 1 ≤ m := by omega
    have hsm : startPos (segOf t + 1) ≤ startPos m := hstart_mono.monotone hlt
    have := hseg_lt t
    omega
  have hidx_lt : ∀ t, t - startPos (segOf t) < (S (segOf t)).len := by
    intro t
    have h1 := hseg_ge t
    have h2 := hseg_lt t
    rw [hstart_step] at h2
    omega
  let r : InfRun M :=
    { cfg := fun t => (S (segOf t)).cfg ⟨t - startPos (segOf t), Nat.lt_succ_of_lt (hidx_lt t)⟩
      arr := fun t => (S (segOf t)).arr ⟨t - startPos (segOf t), hidx_lt t⟩
      valid := fun t => by
        have hge : startPos (segOf t) ≤ t := hseg_ge t
        have hk : t - startPos (segOf t) < (S (segOf t)).len := hidx_lt t
        have hstep_m := hstart_step (segOf t)
        have hv := (S (segOf t)).valid ⟨t - startPos (segOf t), hk⟩
        by_cases hlast : t + 1 < startPos (segOf t + 1)
        · have hseg1 : segOf (t + 1) = segOf t := hseg_unique (t + 1) (segOf t) (by omega) hlast
          have hcfg1 : (S (segOf (t + 1))).cfg ⟨t + 1 - startPos (segOf (t + 1)), Nat.lt_succ_of_lt (hidx_lt (t + 1))⟩ =
              (S (segOf t)).cfg ((⟨t - startPos (segOf t), hk⟩ : Fin (S (segOf t)).len)).succ := by
            generalize hidx1 : (⟨t + 1 - startPos (segOf (t + 1)), Nat.lt_succ_of_lt (hidx_lt (t + 1))⟩ :
              Fin ((S (segOf (t + 1))).len + 1)) = fin1
            have hval : fin1.1 = t + 1 - startPos (segOf (t + 1)) := by rw [← hidx1]
            clear hidx1
            revert fin1 hval
            rw [hseg1]
            intro fin1 hval
            congr 1; apply Fin.ext; dsimp; omega
          rw [hcfg1]; exact hv
        · have heqEnd : t + 1 = startPos (segOf t + 1) := by omega
          have hseg1 : segOf (t + 1) = segOf t + 1 :=
            hseg_unique (t + 1) (segOf t + 1) (by omega)
              (by rw [heqEnd, hstart_step (segOf t + 1)]; have := hPos (segOf t + 1); omega)
          have hcfg1 : (S (segOf (t + 1))).cfg ⟨t + 1 - startPos (segOf (t + 1)), Nat.lt_succ_of_lt (hidx_lt (t + 1))⟩ =
              (S (segOf t)).cfg (Fin.last (S (segOf t)).len) := by
            generalize hidx1 : (⟨t + 1 - startPos (segOf (t + 1)), Nat.lt_succ_of_lt (hidx_lt (t + 1))⟩ :
              Fin ((S (segOf (t + 1))).len + 1)) = fin1
            have hval : fin1.1 = t + 1 - startPos (segOf (t + 1)) := by rw [← hidx1]
            clear hidx1
            revert fin1 hval
            rw [hseg1]
            intro fin1 hval
            have h0 : fin1 = 0 := Fin.ext (by simp [hval, heqEnd])
            rw [h0, (S (segOf t + 1)).hStart, (S (segOf t)).hEnd]
          have hsuccLast : (⟨t - startPos (segOf t), hk⟩ : Fin (S (segOf t)).len).succ =
              Fin.last (S (segOf t)).len :=
            Fin.ext (by dsimp; omega)
          rw [hcfg1, ← hsuccLast]
          exact hv }
  refine ⟨r, fun m => startPos (m + 1) - 1, ?_, fun m => ?_⟩
  · refine strictMono_nat_of_lt_succ (fun m => ?_)
    have h1 := hPos m; have h2 := hPos (m + 1)
    rw [hstart_step (m + 1), hstart_step m]; omega
  · have hm : segOf (startPos (m + 1) - 1) = m := by
      apply hseg_unique
      · rw [hstart_step]; have := hPos m; omega
      · rw [hstart_step]; have := hPos m; omega
    dsimp [r]
    generalize hfin : (⟨startPos (m + 1) - 1 - startPos (segOf (startPos (m + 1) - 1)),
        hidx_lt (startPos (m + 1) - 1)⟩ : Fin (S (segOf (startPos (m + 1) - 1))).len) = fin0
    have hval : fin0.1 = startPos (m + 1) - 1 - startPos (segOf (startPos (m + 1) - 1)) := by
      rw [← hfin]
    clear hfin
    revert fin0 hval
    rw [hm]
    intro fin0 hval
    congr 1; apply Fin.ext; dsimp
    rw [hval, hstart_step]; have := hPos m; omega

end TreeSubroutine

/-- **Section 3.2 (infinite-branch direction)**: If `D` has an infinite branch, there are
`2^{ℵ₀}` infinite runs of `sub.wrap` with pairwise distinct instruction streams. -/
theorem wrap_branch_runs {D : List ℕ → Bool}
    (hBranch : HasBranch fun s => D s = true)
    (sub : TreeSubroutine D) :
    ∃ runs : (ℕ → Bool) → InfRun sub.wrap,
      Function.Injective (fun β => (runs β).arr) := by
  classical
  rcases hBranch with ⟨f, hf⟩
  let aSeq : ℕ → ℕ := Nat.rec 0 (fun m prev => seqApp prev (f m))
  have hdecode : ∀ m, decodeSeq (aSeq m) = List.ofFn (fun i : Fin m => f i.1) := by
    intro m
    induction m with
    | zero => simpa [aSeq] using decodeSeq_zero
    | succ m ih =>
      show decodeSeq (seqApp (aSeq m) (f m)) = List.ofFn (fun i : Fin (m + 1) => f i.1)
      rw [decodeSeq_seqApp, ih]
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        simp only [List.getElem_ofFn]
        by_cases hi : i < m
        · rw [List.getElem_append_left (by simp [hi])]; simp
        · have heq : i = m := by simp at h2; omega
          subst heq
          rw [List.getElem_append_right (by simp)]; simp
  have hDtrue : ∀ m, D (decodeSeq (seqApp (aSeq m) (f m))) = true := by
    intro m
    have : seqApp (aSeq m) (f m) = aSeq (m + 1) := rfl
    rw [this, hdecode (m + 1)]
    exact hf (m + 1)
  let recData : ∀ m : ℕ, { regs : Fin sub.numRegs → ℕ // regs sub.regA = aSeq m } :=
    Nat.rec ⟨fun _ => 0, rfl⟩ fun m prev =>
      let res := sub.segOneRound (aSeq m) (f m) (hDtrue m) prev.1 prev.2
      ⟨res.regsOut, res.hAOut⟩
  let C : ℕ → Config sub.wrap := fun m => (sub.stE, sub.stdReg (recData m).1)
  let S : ∀ m, TreeSubroutine.StepSeg sub.wrap (C m) (C (m + 1)) := fun m =>
    (sub.segOneRound (aSeq m) (f m) (hDtrue m) (recData m).1 (recData m).2).seg
  have hPos : ∀ m, 0 < (S m).len := fun m =>
    (sub.segOneRound (aSeq m) (f m) (hDtrue m) (recData m).1 (recData m).2).hPos
  have hLastArr : ∀ m, (S m).arr ⟨(S m).len - 1, by have := hPos m; omega⟩ =
      sub.baseIdx 0 (by omega) := fun m =>
    (sub.segOneRound (aSeq m) (f m) (hDtrue m) (recData m).1 (recData m).2).hLastArr
  obtain ⟨baseRun, times, htimes_mono, htimes_arr⟩ := TreeSubroutine.concatInfSegs C S hPos
  let idx0 : Fin sub.wrap.arrows.length := sub.baseIdx 0 (by omega)
  let idx1 : Fin sub.wrap.arrows.length := sub.baseIdx 1 (by omega)
  have harr01 : sub.wrap.arrows[idx1] = sub.wrap.arrows[idx0] := by
    change sub.wrapArrows[1]'(by rw [sub.wrapArrows_length]; omega) =
      sub.wrapArrows[0]'(by rw [sub.wrapArrows_length]; omega)
    rw [sub.wrapArrows_getElem_base 1 (by omega), sub.wrapArrows_getElem_base 0 (by omega)]
    rfl
  let runs : (ℕ → Bool) → InfRun sub.wrap := fun β =>
    { cfg := baseRun.cfg
      arr := fun t =>
        if h : ∃ m, t = times m then
          if β (Classical.choose h) then idx1 else idx0
        else
          baseRun.arr t
      valid := fun t => by
        split_ifs with h hβ
        · have hm := Classical.choose_spec h
          have hbase := baseRun.valid t
          have hbt : baseRun.arr t = idx0 := by
            rw [hm, htimes_arr, hLastArr]
          have hArrEq : sub.wrap.arrows[idx0] = sub.wrap.arrows[baseRun.arr t] :=
            congrArg (fun a : Fin sub.wrap.arrows.length => sub.wrap.arrows[a]) hbt.symm
          rw [harr01, hArrEq]
          exact hbase
        · have hm := Classical.choose_spec h
          have hbase := baseRun.valid t
          have hbt : baseRun.arr t = idx0 := by
            rw [hm, htimes_arr, hLastArr]
          have hArrEq : sub.wrap.arrows[idx0] = sub.wrap.arrows[baseRun.arr t] :=
            congrArg (fun a : Fin sub.wrap.arrows.length => sub.wrap.arrows[a]) hbt.symm
          rw [hArrEq]
          exact hbase
        · exact baseRun.valid t }
  refine ⟨runs, fun β₁ β₂ hEq => ?_⟩
  funext m
  have hAt := congrFun hEq (times m)
  have hex : ∃ k, times m = times k := ⟨m, rfl⟩
  have hch : Classical.choose hex = m := htimes_mono.injective (Classical.choose_spec hex).symm
  dsimp [runs] at hAt
  simp only [hex, ↓reduceDIte, hch] at hAt
  cases h1 : β₁ m <;> cases h2 : β₂ m
  · rfl
  · simp [h1, h2, idx0, idx1, TreeSubroutine.baseIdx] at hAt
  · simp [h1, h2, idx0, idx1, TreeSubroutine.baseIdx] at hAt
  · rfl

end CFree
