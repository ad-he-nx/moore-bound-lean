module

public import HalvingLinesMiddleGates
public import Mathlib.Order.Interval.Finset.Fin

@[expose] public section


namespace HalvingLines

/-- Adjacent exchanges on `n + 1` positions, with gates numbered from 1. -/
structure AdjacentTrace (n m : ℕ) where
  order : ℕ → Equiv.Perm (Fin (n + 1))
  gate : ℕ → Fin n
  step (j : ℕ) (hj : j < m) (i : Fin (n + 1)) :
    order (j + 1) i = order j (Equiv.swap (gate j).castSucc (gate j).succ i)
  reverse (i : Fin (n + 1)) : order m i = order 0 i.rev

namespace AdjacentTrace

def initialSegment {n : ℕ} (order : Equiv.Perm (Fin (n + 1))) (k : ℕ) : Finset (Fin (n + 1)) :=
  (Finset.univ.filter fun i : Fin (n + 1) => i.val < k).image order

theorem mem_prefix {n k : ℕ} {order : Equiv.Perm (Fin (n + 1))} {x : Fin (n + 1)} :
    x ∈ initialSegment order k ↔ (order.symm x).val < k := by
  rw [initialSegment, Finset.mem_image]
  constructor
  · rintro ⟨i, hi, rfl⟩
    simpa using (Finset.mem_filter.mp hi).2
  · intro h
    exact ⟨order.symm x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, order.apply_symm_apply x⟩

theorem prefix_card {n : ℕ} (order : Equiv.Perm (Fin (n + 1))) {k : ℕ} (hk : k ≤ n + 1) :
    (initialSegment order k).card = k := by
  by_cases h : k < n + 1
  · have eq : (Finset.univ.filter fun i : Fin (n + 1) => i.val < k) =
        Finset.Iio (⟨k, h⟩ : Fin (n + 1)) := by
      ext i
      simp [Fin.lt_def]
    rw [initialSegment, Finset.card_image_of_injective _ order.injective, eq, Fin.card_Iio]
  · have eq : k = n + 1 := by omega
    subst k
    rw [initialSegment, Finset.card_image_of_injective _ order.injective]
    simp

theorem prefix_subset {n : ℕ} (order : Equiv.Perm (Fin (n + 1))) {k l : ℕ} (h : k ≤ l) :
    initialSegment order k ⊆ initialSegment order l := by
  intro x hx
  exact mem_prefix.mpr (lt_of_lt_of_le (mem_prefix.mp hx) h)

def gateSteps {n m : ℕ} (trace : AdjacentTrace n m) (a b k : ℕ) : Finset ℕ :=
  (Finset.Ico a b).filter fun j => (trace.gate j).val + 1 = k

def criticalSteps {n m : ℕ} (trace : AdjacentTrace n m) (k : ℕ) : Finset ℕ :=
  (Finset.Ico 0 m).filter fun j =>
    (trace.gate j).val + 1 ≤ k ∨ n + 1 - k ≤ (trace.gate j).val + 1

private theorem position_step {n m : ℕ} (trace : AdjacentTrace n m) {j : ℕ} (hj : j < m)
    (x : Fin (n + 1)) :
    (trace.order (j + 1)).symm x =
      Equiv.swap (trace.gate j).castSucc (trace.gate j).succ ((trace.order j).symm x) := by
  apply (trace.order (j + 1)).injective
  rw [Equiv.apply_symm_apply, trace.step _ hj, Equiv.swap_apply_self, Equiv.apply_symm_apply]

private theorem cut_leave_step {n m : ℕ} (trace : AdjacentTrace n m) {j k : ℕ} (hj : j < m)
    {x : Fin (n + 1)} (before : x ∈ initialSegment (trace.order j) k)
    (after : x ∉ initialSegment (trace.order (j + 1)) k) :
    (trace.gate j).val + 1 = k ∧ x = trace.order j (trace.gate j).castSucc := by
  let g := trace.gate j
  let i := (trace.order j).symm x
  have left : i.val < k := mem_prefix.mp before
  have right : k ≤ (Equiv.swap g.castSucc g.succ i).val := by
    rw [mem_prefix, position_step trace hj] at after
    exact Nat.le_of_not_gt after
  have eq : i = g.castSucc := by
    by_contra neq
    by_cases h : i = g.succ
    · have swap : Equiv.swap g.castSucc g.succ i = g.castSucc := by rw [h, Equiv.swap_apply_right]
      rw [swap] at right
      rw [h] at left
      simp only [Fin.val_castSucc] at right
      simp only [Fin.val_succ] at left
      omega
    · rw [Equiv.swap_apply_of_ne_of_ne neq h] at right
      omega
  rw [eq] at left
  rw [eq, Equiv.swap_apply_left] at right
  refine ⟨by simp only [Fin.val_castSucc, Fin.val_succ] at left right; omega, ?_⟩
  rw [← eq]
  exact ((trace.order j).apply_symm_apply x).symm

private theorem cut_enter_step {n m : ℕ} (trace : AdjacentTrace n m) {j k : ℕ} (hj : j < m)
    {x : Fin (n + 1)} (before : x ∉ initialSegment (trace.order j) k)
    (after : x ∈ initialSegment (trace.order (j + 1)) k) :
    (trace.gate j).val + 1 = k ∧ x = trace.order j (trace.gate j).succ := by
  let g := trace.gate j
  let i := (trace.order j).symm x
  have right : k ≤ i.val := Nat.le_of_not_gt (fun h => before (mem_prefix.mpr h))
  have left : (Equiv.swap g.castSucc g.succ i).val < k := by
    rw [mem_prefix, position_step trace hj] at after
    exact after
  have eq : i = g.succ := by
    by_contra neq
    by_cases h : i = g.castSucc
    · have swap : Equiv.swap g.castSucc g.succ i = g.succ := by rw [h, Equiv.swap_apply_left]
      rw [swap] at left
      rw [h] at right
      simp only [Fin.val_castSucc] at right
      simp only [Fin.val_succ] at left
      omega
    · rw [Equiv.swap_apply_of_ne_of_ne h neq] at left
      omega
  rw [eq] at right
  rw [eq, Equiv.swap_apply_right] at left
  refine ⟨by simp only [Fin.val_castSucc, Fin.val_succ] at left right; omega, ?_⟩
  rw [← eq]
  exact ((trace.order j).apply_symm_apply x).symm

private theorem cut_crossing {n m : ℕ} (trace : AdjacentTrace n m) {a b k : ℕ} {x : Fin (n + 1)}
    (hab : a ≤ b) (hbm : b ≤ m) (enter : Bool)
    (before : decide (x ∈ initialSegment (trace.order a) k) ≠ enter)
    (after : decide (x ∈ initialSegment (trace.order b) k) = enter) :
    ∃ j ∈ trace.gateSteps a b k,
      x = trace.order j (if enter then (trace.gate j).succ else (trace.gate j).castSucc) := by
  obtain ⟨j, hja, hjb, first, next⟩ := transition_into
    (fun i => decide (x ∈ initialSegment (trace.order i) k)) hab before after
  have hjm := lt_of_lt_of_le hjb hbm
  cases enter
  · simp only [decide_eq_false_iff_not, Bool.false_eq_true, ↓reduceIte] at next ⊢
    have prev : x ∈ initialSegment (trace.order j) k := by simpa using first
    obtain ⟨atGate, label⟩ := cut_leave_step trace hjm prev next
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hja, hjb⟩, atGate⟩, label⟩
  · simp only [decide_eq_true_eq, ↓reduceIte] at next ⊢
    have prev : x ∉ initialSegment (trace.order j) k := by simpa using first
    obtain ⟨atGate, label⟩ := cut_enter_step trace hjm prev next
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hja, hjb⟩, atGate⟩, label⟩

/-- Ábrego et al., Proposition 5. In three consecutive intervals, the
specified left, right, and left gates together contribute at least
`3 * k - (n + 1)` exchanges. -/
theorem three_interval_gate_bound {n m : ℕ} (trace : AdjacentTrace n m) {s t k : ℕ}
    (hst : s ≤ t) (htm : t ≤ m) (sides : 2 * k ≤ n + 1) :
    3 * k ≤ n + 1 + (trace.gateSteps 0 s k).card +
      (trace.gateSteps s t (n + 1 - k)).card + (trace.gateSteps t m k).card := by
  classical
  let left (j : ℕ) := initialSegment (trace.order j) k
  let inner (j : ℕ) := initialSegment (trace.order j) (n + 1 - k)
  let right (j : ℕ) := (Finset.univ : Finset (Fin (n + 1))) \ inner j
  let U := left 0 \ left s
  let V := right 0 ∩ right s
  have leftCard (j : ℕ) : (left j).card = k := prefix_card _ (by omega)
  have innerCard (j : ℕ) : (inner j).card = n + 1 - k := prefix_card _ (by omega)
  have leftSubset (j : ℕ) : left j ⊆ inner j := prefix_subset _ (by omega)
  have rightCard : (right 0).card = k := by
    change (Finset.univ \ inner 0).card = k
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), innerCard,
      Finset.card_univ, Fintype.card_fin]
    omega
  have leftDiff : (left s \ left 0).card = U.card := by
    change (left s \ left 0).card = (left 0 \ left s).card
    rw [Finset.card_sdiff, Finset.card_sdiff, leftCard, leftCard, Finset.inter_comm]
  have lost : (right 0 \ right s).card ≤ U.card + (n + 1 - 2 * k) := by
    have contained : right 0 \ right s ⊆ (left s \ left 0) ∪ (inner s \ left s) := by
      intro x hx
      obtain ⟨hx0, hxs⟩ := Finset.mem_sdiff.mp hx
      have hnotLeft : x ∉ left 0 := fun hl => (Finset.mem_sdiff.mp hx0).2 (leftSubset 0 hl)
      have hInner : x ∈ inner s := by simpa [right] using hxs
      by_cases hl : x ∈ left s
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hl, hnotLeft⟩)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hInner, hl⟩)
    calc
      (right 0 \ right s).card ≤ ((left s \ left 0) ∪ (inner s \ left s)).card :=
        Finset.card_le_card contained
      _ ≤ (left s \ left 0).card + (inner s \ left s).card := Finset.card_union_le _ _
      _ = U.card + (n + 1 - 2 * k) := by
        rw [leftDiff, Finset.card_sdiff_of_subset (leftSubset s), innerCard, leftCard]
        omega
  have retained : (right 0 \ right s).card + V.card = k := by
    change (right 0 \ right s).card + (right 0 ∩ right s).card = k
    rw [Finset.card_sdiff_add_card_inter, rightCard]
  have first (x : Fin (n + 1)) (hx : x ∈ U) :
      ∃ j ∈ trace.gateSteps 0 s k, x = trace.order j (trace.gate j).castSucc := by
    obtain ⟨before, after⟩ := Finset.mem_sdiff.mp hx
    exact cut_crossing trace (Nat.zero_le s) (hst.trans htm) false
      (by simpa [left] using before) (by simpa [left] using after)
  have firstCount : U.card ≤ (trace.gateSteps 0 s k).card := by
    let choose (x : Fin (n + 1)) : ℕ := if h : x ∈ U then Classical.choose (first x h) else 0
    have spec (x : Fin (n + 1)) (h : x ∈ U) :=
      Classical.choose_spec (first x h)
    apply Finset.card_le_card_of_injOn choose
    · intro x hx
      change x ∈ U at hx
      simpa [choose, hx] using (spec x hx).1
    · intro x hx y hy eq
      change x ∈ U at hx
      change y ∈ U at hy
      simp only [choose, dite_eq_left hx, dite_eq_left hy] at eq
      exact (spec x hx).2.trans (by rw [eq]; exact (spec y hy).2.symm)
  have last (x : Fin (n + 1)) (hx : x ∈ V) :
      ∃ j, (j ∈ trace.gateSteps s t (n + 1 - k) ∨ j ∈ trace.gateSteps t m k) ∧
        x = trace.order j (trace.gate j).succ := by
    obtain ⟨h0, hs⟩ := Finset.mem_inter.mp hx
    have hLeftEnd : x ∈ left m := by
      have hr0 : n + 1 - k ≤ ((trace.order 0).symm x).val :=
        Nat.le_of_not_gt (fun h => (Finset.mem_sdiff.mp h0).2 (mem_prefix.mpr h))
      have finish : (trace.order m).symm x = ((trace.order 0).symm x).rev := by
        apply (trace.order m).injective
        rw [Equiv.apply_symm_apply, trace.reverse, Fin.rev_rev, Equiv.apply_symm_apply]
      apply mem_prefix.mpr
      rw [finish, Fin.val_rev]
      omega
    by_cases h : x ∈ inner t
    · obtain ⟨j, hj, label⟩ := cut_crossing trace hst htm true
        (by simpa [inner] using (Finset.mem_sdiff.mp hs).2)
        (by simpa [inner] using h)
      exact ⟨j, Or.inl hj, label⟩
    · obtain ⟨j, hj, label⟩ := cut_crossing trace htm le_rfl true
        (by simpa [left] using (fun hl : x ∈ left t => h (leftSubset t hl)))
        (by simpa [left] using hLeftEnd)
      exact ⟨j, Or.inr hj, label⟩
  have lastCount : V.card ≤ (trace.gateSteps s t (n + 1 - k)).card + (trace.gateSteps t m k).card := by
    let choose (x : Fin (n + 1)) : ℕ := if h : x ∈ V then Classical.choose (last x h) else 0
    have spec (x : Fin (n + 1)) (h : x ∈ V) := Classical.choose_spec (last x h)
    refine le_trans (Finset.card_le_card_of_injOn choose ?_ ?_) (Finset.card_union_le _ _)
    · intro x hx
      change x ∈ V at hx
      simpa [choose, hx, Finset.mem_union] using (spec x hx).1
    · intro x hx y hy eq
      change x ∈ V at hx
      change y ∈ V at hy
      simp only [choose, dite_eq_left hx, dite_eq_left hy] at eq
      exact (spec x hx).2.trans (by rw [eq]; exact (spec y hy).2.symm)
  omega

/-- The extra gate events are disjoint from the baseline and from each other. -/
theorem deletion_extra_gates {n m : ℕ} (trace : AdjacentTrace n m) {s t k : ℕ}
    (hst : s ≤ t) (htm : t ≤ m) (hk : 1 ≤ k) (sides : 2 * k ≤ n + 1) :
    let extra := trace.gateSteps 0 s k ∪ trace.gateSteps s t (n + 1 - k) ∪ trace.gateSteps t m k
    Disjoint (trace.criticalSteps (k - 1)) extra ∧
      3 * k - (n + 1) ≤ extra.card := by
  let left := trace.gateSteps 0 s k
  let right := trace.gateSteps s t (n + 1 - k)
  let final := trace.gateSteps t m k
  let extra := left ∪ right ∪ final
  change Disjoint (trace.criticalSteps (k - 1)) extra ∧ _ ≤ extra.card
  constructor
  · apply Finset.disjoint_left.mpr
    intro j base included
    have crit := (Finset.mem_filter.mp base).2
    simp only [extra, left, right, final, Finset.mem_union, gateSteps, Finset.mem_filter] at included
    rcases included with (⟨_, eq⟩ | ⟨_, eq⟩) | ⟨_, eq⟩ <;> omega
  · have intervals_disjoint {a b c d g h : ℕ} (separate : b ≤ c) :
        Disjoint (trace.gateSteps a b g) (trace.gateSteps c d h) := by
      apply Finset.disjoint_left.mpr
      intro j hl hr
      have leftEnd := (Finset.mem_Ico.mp (Finset.mem_filter.mp hl).1).2
      have rightStart := (Finset.mem_Ico.mp (Finset.mem_filter.mp hr).1).1
      omega
    have hlr : Disjoint left right := intervals_disjoint le_rfl
    have hlf : Disjoint left final := intervals_disjoint hst
    have hrf : Disjoint right final := intervals_disjoint le_rfl
    have hlf' : Disjoint (left ∪ right) final := Finset.disjoint_union_left.mpr ⟨hlf, hrf⟩
    have bound := three_interval_gate_bound trace hst htm sides
    dsimp only [extra]
    rw [Finset.card_union_of_disjoint hlf', Finset.card_union_of_disjoint hlr]
    change _ ≤ (trace.gateSteps 0 s k).card + (trace.gateSteps s t (n + 1 - k)).card +
      (trace.gateSteps t m k).card
    omega

/-- The deletion recurrence follows from the rank transfer of the retained
swaps and the count of swaps incident to the three deleted labels. -/
theorem deletion_step_bound {n m p : ℕ} (original : AdjacentTrace (n + 3) m)
    (reduced : AdjacentTrace n p) {s t k : ℕ} (hst : s ≤ t) (htp : t ≤ p)
    (hk : 2 ≤ k) (sides : 2 * k < n + 4)
    (lift : ℕ ↪ ℕ) (incident : Finset ℕ)
    (incident_critical : incident ⊆ original.criticalSteps k)
    (incident_count : 6 * k - 3 ≤ incident.card)
    (retained_disjoint : ∀ j < p, lift j ∉ incident)
    (retained_critical :
      (reduced.criticalSteps (k - 2) ∪ reduced.gateSteps 0 s (k - 1) ∪
        reduced.gateSteps s t (n + 1 - (k - 1)) ∪ reduced.gateSteps t p (k - 1)).map lift
          ⊆ original.criticalSteps k) :
    (reduced.criticalSteps (k - 2)).card + (6 * k - 3) + (3 * k - (n + 4)) ≤
      (original.criticalSteps k).card := by
  let baseline := reduced.criticalSteps (k - 2)
  let left := reduced.gateSteps 0 s (k - 1)
  let right := reduced.gateSteps s t (n + 1 - (k - 1))
  let final := reduced.gateSteps t p (k - 1)
  let extra := left ∪ right ∪ final
  have ⟨separate, extraCount⟩ := deletion_extra_gates reduced hst htp
    (show 1 ≤ k - 1 by omega) (show 2 * (k - 1) ≤ n + 1 by omega)
  have distinct : Disjoint baseline extra := by
    have eq : k - 1 - 1 = k - 2 := by omega
    simpa only [baseline, extra, left, right, final, ← eq] using separate
  have moved_critical : (baseline ∪ extra).map lift ⊆ original.criticalSteps k := by
    simpa only [baseline, extra, left, right, final, Finset.union_assoc] using retained_critical
  have kept (j : ℕ) (hj : j ∈ baseline ∪ extra) : j < p := by
    simp only [baseline, extra, left, right, final, criticalSteps, gateSteps, Finset.mem_union,
      Finset.mem_filter, Finset.mem_Ico] at hj
    rcases hj with ⟨⟨_, h⟩, _⟩ | ((⟨⟨_, h⟩, _⟩ | ⟨⟨_, h⟩, _⟩) | ⟨⟨_, h⟩, _⟩) <;> omega
  have disjoint_moved : Disjoint incident ((baseline ∪ extra).map lift) := by
    apply Finset.disjoint_left.mpr
    intro j hj moved
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp moved
    exact retained_disjoint i (kept i hi) hj
  have count := Finset.card_le_card (Finset.union_subset incident_critical moved_critical)
  rw [Finset.card_union_of_disjoint disjoint_moved, Finset.card_map,
    Finset.card_union_of_disjoint distinct] at count
  change _ ≤ extra.card at extraCount
  change baseline.card + _ + _ ≤ _
  omega

end AdjacentTrace

def AllowableHalfPeriod.toAdjacentTrace {n m : ℕ} (trace : AllowableHalfPeriod n m) (hn : 0 < n) :
    AdjacentTrace n m where
  order j := trace.order ⟨min j m, by omega⟩
  gate j := if h : j < m then trace.gate ⟨j, h⟩ else ⟨0, hn⟩
  step j hj i := by
    let t : Fin m := ⟨j, hj⟩
    simpa [hj, min_eq_left hj.le, min_eq_left (show j + 1 ≤ m by omega), t] using
      trace.adjacent t i
  reverse i := by
    have last : (⟨min m m, by omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext (by simp)
    have first : (⟨min 0 m, by omega⟩ : Fin (m + 1)) = 0 := Fin.ext (by simp)
    rw [last, first]
    exact trace.reversal i

/-- Numerical lower bound obtained by repeatedly deleting three outer labels.
Here `k` counts gate levels, so geometric edge level `j` uses `k = j + 1`. -/
def deletionLowerBound (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 3
  | k + 2 => deletionLowerBound (n - 3) k + (6 * (k + 2) - 3) + (3 * (k + 2) - n)

/-- The arithmetic induction for the three-label deletion recurrence. -/
theorem deletionLowerBound_le (value : ℕ → ℕ → ℕ)
    (outer : ∀ n, 2 < n → 3 ≤ value n 1)
    (deletion : ∀ n k, 2 ≤ k → 2 * k < n →
      value (n - 3) (k - 2) + (6 * k - 3) + (3 * k - n) ≤ value n k)
    (n k : ℕ) (valid : 2 * k < n) : deletionLowerBound n k ≤ value n k := by
  induction k using Nat.strong_induction_on generalizing n with
  | h k ih =>
    rcases k with _ | _ | k
    · exact Nat.zero_le _
    · exact outer n (by omega)
    · have smaller := ih k (by omega) (n - 3) (by omega)
      rw [deletionLowerBound]
      change _ ≤ value n (k + 2)
      have step := deletion n (k + 2) (by omega) valid
      rw [show k + 2 - 2 = k by omega] at step
      omega

end HalvingLines
