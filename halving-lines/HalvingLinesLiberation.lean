module

public import HalvingLinesConfined

@[expose] public section


namespace HalvingLines

open AllowableHalfPeriod
open scoped BigOperators

/-- Rank zero is the innermost label in each of the two initial outer blocks. -/
def outerLabel30 (trace : AllowableHalfPeriod30) (right : Bool) (i : Fin 10) : Fin 30 :=
  let p : Fin 30 := ⟨9 - i.val, by omega⟩
  trace.order 0 (if right then p.rev else p)

theorem outerLabel_sidePosition (trace : AllowableHalfPeriod30) (right : Bool) (i : Fin 10) :
    (sidePosition trace right (outerLabel30 trace right i) 0).val = 9 - i.val := by
  cases right <;> simp [sidePosition, outerLabel30, position]

theorem sidePosition_final (trace : AllowableHalfPeriod30) (right : Bool) (x : Fin 30) :
    sidePosition trace right x (Fin.last 435) = (sidePosition trace right x 0).rev := by
  have pos : trace.position x (Fin.last 435) = (trace.position x 0).rev := by
    apply (trace.order (Fin.last 435)).symm_apply_eq.mpr
    rw [trace.reversal, Fin.rev_rev]
    exact ((trace.order 0).apply_symm_apply x).symm
  cases right
  · exact pos
  · change (trace.position x (Fin.last 435)).rev = (trace.position x 0).rev.rev
    rw [pos]

/-- Pick the first state satisfying a predicate on the finite sequence. -/
theorem exists_first_transition30 (P : Fin 436 → Prop) [DecidablePred P]
    (start : ¬ P 0) (finish : P (Fin.last 435)) :
    ∃ t : Fin 435, (∀ i ≤ t.castSucc, ¬ P i) ∧ P t.succ := by
  let candidates := Finset.univ.filter P
  have nonempty : candidates.Nonempty := ⟨Fin.last 435, Finset.mem_filter.mpr ⟨Finset.mem_univ _, finish⟩⟩
  let first := candidates.min' nonempty
  have hit : P first := (Finset.mem_filter.mp (Finset.min'_mem _ nonempty)).2
  have positive : 0 < first.val := by
    by_contra! no
    have eq : first = 0 := Fin.ext (by change first.val = 0; omega)
    exact start (eq ▸ hit)
  let t : Fin 435 := ⟨first.val - 1, by have := first.isLt; omega⟩
  have eq : t.succ = first := Fin.ext (by change first.val - 1 + 1 = first.val; omega)
  refine ⟨t, ?_, eq.symm ▸ hit⟩
  intro i hi hiP
  have le : first ≤ i := Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiP⟩)
  change i.val ≤ first.val - 1 at hi
  change first.val ≤ i.val at le
  omega

private theorem left_exit_endpoint (trace : AllowableHalfPeriod30) (x : Fin 30) (t : Fin 435)
    (before : (trace.position x t.castSucc).val < 10) (after : 10 ≤ (trace.position x t.succ).val) :
    x = swapEndpoint trace t false ∧ (trace.gate t).val = 9 := by
  let g := trace.gate t
  let p := trace.position x t.castSucc
  have next := position_step trace x t
  have moves : Equiv.swap g.castSucc g.succ p ≠ p := by
    intro same
    rw [next, same] at after
    exact (not_lt_of_ge after) before
  rcases Equiv.eq_or_eq_of_swap_apply_ne_self moves with left | right
  · have atRank : trace.position x t.castSucc = g.castSucc := left
    rw [atRank] at next before
    rw [Equiv.swap_apply_left] at next
    rw [next] at after
    have label := (trace.order t.castSucc).symm_apply_eq.mp atRank
    refine ⟨label, ?_⟩
    change g.val < 10 at before
    change 10 ≤ g.val + 1 at after
    change g.val = 9
    omega
  · have atRank : trace.position x t.castSucc = g.succ := right
    rw [atRank] at next before
    rw [Equiv.swap_apply_right] at next
    rw [next] at after
    change g.val + 1 < 10 at before
    change 10 ≤ g.val at after
    omega

theorem side_exit_endpoint (trace : AllowableHalfPeriod30) (side : Bool) (x : Fin 30) (t : Fin 435)
    (before : (sidePosition trace side x t.castSucc).val < 10)
    (after : 10 ≤ (sidePosition trace side x t.succ).val) :
    x = swapEndpoint trace t side ∧ (trace.gate t).val = if side then 19 else 9 := by
  cases side
  · exact left_exit_endpoint trace x t before after
  · change (trace.position x t.castSucc).rev.val < 10 at before
    change 10 ≤ (trace.position x t.succ).rev.val at after
    have h := left_exit_endpoint trace.mirror x t
      (by simpa only [mirror_position] using before) (by simpa only [mirror_position] using after)
    have label := h.1
    change x = trace.order t.castSucc (trace.gate t).rev.castSucc.rev at label
    simp only [Fin.rev_castSucc, Fin.rev_rev] at label
    refine ⟨label, ?_⟩
    have rank := h.2
    change (trace.gate t).rev.val = 9 at rank
    rw [Fin.val_rev] at rank
    have := (trace.gate t).isLt
    change (trace.gate t).val = 19
    omega

structure Liberation30 (trace : AllowableHalfPeriod30) where
  time : Bool → Fin 10 → Fin 435
  confined (side : Bool) (i : Fin 10) :
    ConfinedOn30 trace side (outerLabel30 trace side i) (time side i).castSucc
  free (side : Bool) (i : Fin 10) :
    10 ≤ (sidePosition trace side (outerLabel30 trace side i) (time side i).succ).val

theorem exists_liberation30 (trace : AllowableHalfPeriod30) : Nonempty (Liberation30 trace) := by
  have existsTime (side : Bool) (i : Fin 10) :
      ∃ t : Fin 435, ConfinedOn30 trace side (outerLabel30 trace side i) t.castSucc ∧
        10 ≤ (sidePosition trace side (outerLabel30 trace side i) t.succ).val := by
    let x := outerLabel30 trace side i
    have start := outerLabel_sidePosition trace side i
    have before : ¬ 10 ≤ (sidePosition trace side x 0).val := by
      change ¬ 10 ≤ (sidePosition trace side (outerLabel30 trace side i) 0).val
      rw [start]
      omega
    have after : 10 ≤ (sidePosition trace side x (Fin.last 435)).val := by
      rw [sidePosition_final, Fin.val_rev]
      change 10 ≤ 30 - ((sidePosition trace side (outerLabel30 trace side i) 0).val + 1)
      rw [start]
      omega
    obtain ⟨t, confined, released⟩ := exists_first_transition30
      (fun j => 10 ≤ (sidePosition trace side x j).val) before after
    exact ⟨t, fun j hj => Nat.lt_of_not_ge (confined j hj), released⟩
  exact ⟨⟨fun side i => Classical.choose (existsTime side i),
    fun side i => (Classical.choose_spec (existsTime side i)).1,
    fun side i => (Classical.choose_spec (existsTime side i)).2⟩⟩

theorem Liberation30.gate {trace : AllowableHalfPeriod30} (lib : Liberation30 trace)
    (side : Bool) (i : Fin 10) :
    (trace.gate (lib.time side i)).val = if side then 19 else 9 :=
  (side_exit_endpoint trace side (outerLabel30 trace side i) (lib.time side i)
    (lib.confined side i _ le_rfl) (lib.free side i)).2

theorem Liberation30.increasing {trace : AllowableHalfPeriod30} (lib : Liberation30 trace)
    (unconfined : ∀ t, ¬ ConfinedSwap30 trace t) (side : Bool) : StrictMono (lib.time side) := by
  intro i j before
  by_contra! backwards
  have iRank := outerLabel_sidePosition trace side i
  have jRank := outerLabel_sidePosition trace side j
  have xBefore : sidePosition trace side (outerLabel30 trace side j) 0 <
      sidePosition trace side (outerLabel30 trace side i) 0 := by
    change (sidePosition trace side (outerLabel30 trace side j) 0).val <
      (sidePosition trace side (outerLabel30 trace side i) 0).val
    change i.val < j.val at before
    omega
  rcases lt_or_eq_of_le backwards with early | tie
  · have earlier : (lib.time side j).succ ≤ (lib.time side i).castSucc := by
      change (lib.time side j).val + 1 ≤ (lib.time side i).val
      exact Nat.succ_le_of_lt early
    have keep := earlier_rank_stays_confined trace side (lib.time side j).succ
      (outerLabel30 trace side j) (outerLabel30 trace side i) xBefore
      (fun t h => lib.confined side i t (h.trans earlier)) (fun t _ => unconfined t)
    exact (not_lt_of_ge (lib.free side j)) (keep.1 _ le_rfl)
  · have outI := (side_exit_endpoint trace side (outerLabel30 trace side i) (lib.time side i)
        (lib.confined side i _ le_rfl) (lib.free side i)).1
    have outJ := (side_exit_endpoint trace side (outerLabel30 trace side j) (lib.time side j)
        (lib.confined side j _ le_rfl) (lib.free side j)).1
    rw [tie] at outJ
    have eq := congrArg (fun x => (sidePosition trace side x 0).val) (outI.trans outJ.symm)
    rw [iRank, jRank] at eq
    change i.val < j.val at before
    have := i.isLt
    have := j.isLt
    omega

theorem Liberation30.separate {trace : AllowableHalfPeriod30} (lib : Liberation30 trace) (i j : Fin 10) :
    lib.time false i ≠ lib.time true j := by
  intro eq
  have a := lib.gate false i
  have b := lib.gate true j
  rw [eq] at a
  simp only [Bool.false_eq_true, ↓reduceIte] at a b
  omega

private theorem nested_upward_sets (S T : Finset (Fin 10))
    (upS : ∀ i ∈ S, ∀ j ≥ i, j ∈ S) (upT : ∀ i ∈ T, ∀ j ≥ i, j ∈ T) :
    S ⊆ T ∨ T ⊆ S := by
  by_cases h : S ⊆ T
  · exact Or.inl h
  · right
    obtain ⟨i, hi, ni⟩ := Finset.not_subset.mp h
    intro j hj
    exact upS i hi j (le_of_not_gt (fun lt => ni (upT j hj i lt.le)))

private theorem triangleRow_card (i : Fin 10) :
    ((Finset.univ : Finset (Fin 10)).filter fun j => 9 ≤ i.val + j.val).card = i.val + 1 := by
  revert i
  decide +kernel

theorem row_min_later (f g : Fin 10 → Fin 435) (increasing : Monotone g) (i : Fin 10) :
    ((Finset.univ : Finset (Fin 10)).filter fun j => 9 ≤ i.val + j.val ∧ f i < g j).card =
      min (i.val + 1) ((Finset.univ : Finset (Fin 10)).filter fun j => f i < g j).card := by
  let S := (Finset.univ : Finset (Fin 10)).filter fun j => 9 ≤ i.val + j.val
  let T := (Finset.univ : Finset (Fin 10)).filter fun j => f i < g j
  have both : (Finset.univ.filter fun j : Fin 10 => 9 ≤ i.val + j.val ∧ f i < g j) = S ∩ T := by
    ext j
    simp [S, T]
  have upS : ∀ a ∈ S, ∀ b ≥ a, b ∈ S := by
    intro a ha b hb
    have h := (Finset.mem_filter.mp ha).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    change a.val ≤ b.val at hb
    omega
  have upT : ∀ a ∈ T, ∀ b ≥ a, b ∈ T := by
    intro a ha b hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le (Finset.mem_filter.mp ha).2 (increasing hb)⟩
  rw [both, ← triangleRow_card i]
  rcases nested_upward_sets S T upS upT with incl | incl
  · have card : S.card ≤ T.card := Finset.card_le_card incl
    change (S ∩ T).card = min S.card T.card
    rw [Finset.inter_eq_left.mpr incl, min_eq_left card]
  · have card : T.card ≤ S.card := Finset.card_le_card incl
    change (S ∩ T).card = min S.card T.card
    rw [Finset.inter_eq_right.mpr incl, min_eq_right card]

def liberationCapacity (f g : Fin 10 → Fin 435) (i : Fin 10) : ℕ :=
  min (i.val + 1) ((Finset.univ : Finset (Fin 10)).filter fun j => f i < g j).card

/-- The savings capacities for two increasing liberation lists sum to 55.
Each rank pair in the upper triangle is counted on exactly one side. -/
theorem liberation_capacity_sum (a c : Fin 10 → Fin 435) (ha : Monotone a) (hc : Monotone c)
    (separate : ∀ i j, a i ≠ c j) :
    (∑ i, liberationCapacity a c i) + (∑ j, liberationCapacity c a j) = 55 := by
  unfold liberationCapacity
  simp_rw [← row_min_later a c hc, ← row_min_later c a ha]
  simp only [Finset.card_filter]
  have flip : (∑ j : Fin 10, ∑ i : Fin 10, if 9 ≤ j.val + i.val ∧ c j < a i then 1 else 0 : ℕ) =
      ∑ i : Fin 10, ∑ j : Fin 10, if 9 ≤ i.val + j.val ∧ c j < a i then 1 else 0 := by
    rw [Finset.sum_comm]
    simp only [Nat.add_comm]
  rw [flip, ← Finset.sum_add_distrib]
  have combined : (∑ i : Fin 10,
      ((∑ j : Fin 10, if 9 ≤ i.val + j.val ∧ a i < c j then 1 else 0) +
        ∑ j : Fin 10, if 9 ≤ i.val + j.val ∧ c j < a i then 1 else 0)) =
      ∑ i : Fin 10, ∑ j : Fin 10, if 9 ≤ i.val + j.val then 1 else 0 := by
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : 9 ≤ i.val + j.val
    · rcases lt_or_gt_of_ne (separate i j) with order | order <;>
        simp [h, order, not_lt_of_gt order]
    · simp [h]
  rw [combined]
  decide +kernel

end HalvingLines
