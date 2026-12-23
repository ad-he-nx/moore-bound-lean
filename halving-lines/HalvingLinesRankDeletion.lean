module

public import HalvingLinesLowEdges
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.Finset.Sort

@[expose] public section


namespace HalvingLines

/-- Remove a label and number the surviving positions and labels in their original orders. -/
def omitLabel {n : ℕ} (order : Equiv.Perm (Fin (n + 1))) (x : Fin (n + 1)) : Equiv.Perm (Fin n) :=
  (finSuccAboveEquiv (order.symm x)).trans
    ((order.subtypeEquiv (fun i => not_congr (by
      rw [← order.apply_eq_iff_eq, order.apply_symm_apply]))).trans
      (finSuccAboveEquiv x).symm)

theorem omitLabel_rank {n : ℕ} (order : Equiv.Perm (Fin (n + 1))) (x : Fin (n + 1)) (i : Fin n) :
    x.succAbove (omitLabel order x i) = order ((order.symm x).succAbove i) := by
  let mapped := order.subtypeEquiv
    (p := fun i => i ≠ order.symm x) (q := fun i => i ≠ x)
    (fun i => not_congr (by rw [← order.apply_eq_iff_eq, order.apply_symm_apply]))
  exact congrArg Subtype.val ((finSuccAboveEquiv x).apply_symm_apply
    (mapped (finSuccAboveEquiv (order.symm x) i)))

theorem swap_succAbove_neighbors {n : ℕ} (g i : Fin n) :
    Equiv.swap g.castSucc g.succ (g.succ.succAbove i) = g.castSucc.succAbove i := by
  rcases lt_trichotomy i g with h | rfl | h
  · rw [Fin.succAbove_succ_of_le _ _ h.le, Fin.succAbove_castSucc_of_lt _ _ h]
    apply Equiv.swap_apply_of_ne_of_ne <;> intro eq <;>
      have v := congrArg Fin.val eq <;> simp only [Fin.val_castSucc, Fin.val_succ] at v <;>
      change i.val < g.val at h <;> omega
  · rw [Fin.succAbove_succ_self, Equiv.swap_apply_left, Fin.succAbove_castSucc_self]
  · rw [Fin.succAbove_succ_of_lt _ _ h, Fin.succAbove_castSucc_of_le _ _ h.le]
    apply Equiv.swap_apply_of_ne_of_ne <;> intro eq <;>
      have v := congrArg Fin.val eq <;> simp only [Fin.val_castSucc, Fin.val_succ] at v <;>
      change g.val < i.val at h <;> omega

/-- A swap involving the omitted label vanishes after compression. -/
theorem omitLabel_swap_touches {n : ℕ} (order : Equiv.Perm (Fin (n + 1))) (g : Fin n)
    (x : Fin (n + 1)) (touches : x = order g.castSucc ∨ x = order g.succ) :
    omitLabel ((Equiv.swap g.castSucc g.succ).trans order) x = omitLabel order x := by
  apply Equiv.ext
  intro i
  apply Fin.succAbove_right_injective (p := x)
  rw [omitLabel_rank, omitLabel_rank]
  have inverse : ((Equiv.swap g.castSucc g.succ).trans order).symm x =
      Equiv.swap g.castSucc g.succ (order.symm x) := by simp [Equiv.symm_swap]
  rw [inverse]
  suffices Equiv.swap g.castSucc g.succ
      ((Equiv.swap g.castSucc g.succ (order.symm x)).succAbove i) =
        (order.symm x).succAbove i from congrArg order this
  rcases touches with rfl | rfl
  · simpa using swap_succAbove_neighbors g i
  · simp only [Equiv.symm_apply_apply, Equiv.swap_apply_right]
    apply (Equiv.swap g.castSucc g.succ).injective
    rw [Equiv.swap_apply_self, swap_succAbove_neighbors]

/-- A swap of two retained labels stays adjacent after compression. -/
theorem omitLabel_swap_away {n : ℕ} (order : Equiv.Perm (Fin (n + 1))) (g : Fin n)
    (x : Fin (n + 1)) (left : x ≠ order g.castSucc) (right : x ≠ order g.succ) :
    ∃ a b : Fin n, a.val + 1 = b.val ∧
      (order.symm x).succAbove a = g.castSucc ∧ (order.symm x).succAbove b = g.succ ∧
      omitLabel ((Equiv.swap g.castSucc g.succ).trans order) x =
        (Equiv.swap a b).trans (omitLabel order x) := by
  let p := order.symm x
  have left' : g.castSucc ≠ p := fun eq => left (by simpa [p] using (congrArg order eq).symm)
  have right' : g.succ ≠ p := fun eq => right (by simpa [p] using (congrArg order eq).symm)
  obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq left'
  obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq right'
  have adjacent : a.val + 1 = b.val := by
    have position (i : Fin n) : (p.succAbove i).val =
        if i.val < p.val then i.val else i.val + 1 := by
      by_cases h : i.val < p.val
      · rw [Fin.succAbove_of_castSucc_lt _ _ h, ite_eq_left h, Fin.val_castSucc]
      · rw [Fin.succAbove_of_le_castSucc _ _ (show p ≤ i.castSucc from Nat.le_of_not_gt h),
          ite_eq_right h, Fin.val_succ]
    have al := congrArg Fin.val ha
    have bl := congrArg Fin.val hb
    rw [position, Fin.val_castSucc] at al
    rw [position, Fin.val_succ] at bl
    split_ifs at al bl <;> omega
  refine ⟨a, b, adjacent, ha, hb, ?_⟩
  apply Equiv.ext
  intro i
  apply Fin.succAbove_right_injective (p := x)
  rw [omitLabel_rank]
  change order (Equiv.swap g.castSucc g.succ
    ((((Equiv.swap g.castSucc g.succ).trans order).symm x).succAbove i)) =
      x.succAbove (omitLabel order x (Equiv.swap a b i))
  have inverse : ((Equiv.swap g.castSucc g.succ).trans order).symm x = p := by
    simp [Equiv.symm_swap, p, Equiv.swap_apply_of_ne_of_ne left'.symm right'.symm]
  rw [omitLabel_rank, inverse]
  have swap := (Fin.succAbove_right_injective (p := p)).swap_apply a b i
  rw [ha, hb] at swap
  exact congrArg order swap

theorem omitLabel_reverse {n : ℕ} (first last : Equiv.Perm (Fin (n + 1))) (x : Fin (n + 1))
    (reversal : ∀ i, last i = first i.rev) (i : Fin n) :
    omitLabel last x i = omitLabel first x i.rev := by
  have position : last.symm x = (first.symm x).rev := by
    apply last.injective
    rw [Equiv.apply_symm_apply, reversal, Fin.rev_rev, Equiv.apply_symm_apply]
  apply Fin.succAbove_right_injective (p := x)
  rw [omitLabel_rank, omitLabel_rank, reversal, position, Fin.rev_succAbove, Fin.rev_rev]

def keptSwaps {n m : ℕ} (trace : AllowableHalfPeriod n m) (x : Fin (n + 1)) : Finset (Fin m) :=
  Finset.univ.filter fun t =>
    x ≠ trace.order t.castSucc (trace.gate t).castSucc ∧
      x ≠ trace.order t.castSucc (trace.gate t).succ

private theorem omitLabel_constant_interval {n m : ℕ} (trace : AllowableHalfPeriod n m)
    (x : Fin (n + 1)) (a b : Fin (m + 1)) (hab : a ≤ b)
    (none : ∀ j : Fin m, a.val ≤ j.val → j.val < b.val → j ∉ keptSwaps trace x) :
    omitLabel (trace.order b) x = omitLabel (trace.order a) x := by
  classical
  have go (v : ℕ) (hv : v ≤ b.val) (ha : a.val ≤ v) :
      omitLabel (trace.order ⟨v, by omega⟩) x = omitLabel (trace.order a) x := by
    induction v with
    | zero =>
      have eq : (⟨0, by omega⟩ : Fin (m + 1)) = a := Fin.ext (by change 0 = a.val; omega)
      rw [eq]
    | succ v ih =>
      by_cases h : a.val ≤ v
      · let j : Fin m := ⟨v, by omega⟩
        have skip := none j h (by change v < b.val; omega)
        have touch : x = trace.order j.castSucc (trace.gate j).castSucc ∨
            x = trace.order j.castSucc (trace.gate j).succ := by
          by_contra! missing
          exact skip (Finset.mem_filter.mpr ⟨Finset.mem_univ _, missing⟩)
        have step : trace.order j.succ =
            (Equiv.swap (trace.gate j).castSucc (trace.gate j).succ).trans (trace.order j.castSucc) :=
          Equiv.ext (trace.adjacent j)
        change omitLabel (trace.order j.succ) x = _
        rw [step, omitLabel_swap_touches _ _ _ touch]
        exact ih (by omega) h
      · have eq : (⟨v + 1, by omega⟩ : Fin (m + 1)) = a :=
          Fin.ext (by change v + 1 = a.val; omega)
        rw [eq]
  exact go b.val le_rfl hab

/-- Deleting one label yields a half-period, with an ordered embedding of its
steps into the original sequence and exact endpoint correspondence. -/
theorem exists_omittedHalfPeriod {n m : ℕ} (trace : AllowableHalfPeriod (n + 1) m)
    (x : Fin (n + 2)) :
    ∃ (p : ℕ) (reduced : AllowableHalfPeriod n p) (lift : Fin p ↪o Fin m),
      (∀ j : Fin m, j ∈ keptSwaps trace x ↔ ∃ t, lift t = j) ∧
      (∀ t : Fin p,
        ((trace.order (lift t).castSucc).symm x).succAbove (reduced.gate t).castSucc =
          (trace.gate (lift t)).castSucc ∧
        ((trace.order (lift t).castSucc).symm x).succAbove (reduced.gate t).succ =
          (trace.gate (lift t)).succ) ∧
      (∀ (t : Fin p) (i : Fin (n + 1)), x.succAbove (reduced.order t.castSucc i) =
        trace.order (lift t).castSucc (((trace.order (lift t).castSucc).symm x).succAbove i)) ∧
      (∀ t : Fin p, x.succAbove (reduced.order t.castSucc (reduced.gate t).castSucc) =
        trace.order (lift t).castSucc (trace.gate (lift t)).castSucc ∧
        x.succAbove (reduced.order t.castSucc (reduced.gate t).succ) =
        trace.order (lift t).castSucc (trace.gate (lift t)).succ) := by
  classical
  let kept := keptSwaps trace x
  let p := kept.card
  let lift := kept.orderEmbOfFin (show kept.card = p from rfl)
  have enumerates (j : Fin m) : j ∈ kept ↔ ∃ t, lift t = j := by
    change j ∈ kept ↔ j ∈ Set.range lift
    rw [Finset.range_orderEmbOfFin]
    rfl
  let time (t : Fin (p + 1)) : Fin (m + 1) :=
    if h : t.val < p then (lift ⟨t.val, h⟩).castSucc else Fin.last m
  let orders (t : Fin (p + 1)) := omitLabel (trace.order (time t)) x
  have before (t : Fin p) : time t.castSucc = (lift t).castSucc := by
    unfold time
    rw [dite_eq_left (show t.castSucc.val < p from t.isLt)]
    have eta : (⟨t.castSucc.val, t.isLt⟩ : Fin p) = t := Fin.ext rfl
    rw [eta]
  have final : time (Fin.last p) = Fin.last m := by simp [time]
  have gate_exists (t : Fin p) : ∃ g : Fin n,
      let j := lift t
      let old := trace.order j.castSucc
      (old.symm x).succAbove g.castSucc = (trace.gate j).castSucc ∧
        (old.symm x).succAbove g.succ = (trace.gate j).succ ∧
        omitLabel (trace.order j.succ) x = (Equiv.swap g.castSucc g.succ).trans (omitLabel old x) := by
    let j := lift t
    have hj : j ∈ keptSwaps trace x := (enumerates j).mpr ⟨t, rfl⟩
    obtain ⟨a, b, consecutive, ha, hb, swap⟩ := omitLabel_swap_away (trace.order j.castSucc)
      (trace.gate j) x (Finset.mem_filter.mp hj).2.1 (Finset.mem_filter.mp hj).2.2
    let g : Fin n := ⟨a.val, by omega⟩
    have ga : g.castSucc = a := Fin.ext rfl
    have gb : g.succ = b := Fin.ext consecutive
    have step : trace.order j.succ =
        (Equiv.swap (trace.gate j).castSucc (trace.gate j).succ).trans (trace.order j.castSucc) :=
      Equiv.ext (trace.adjacent j)
    refine ⟨g, ?_⟩
    change ((trace.order j.castSucc).symm x).succAbove g.castSucc = (trace.gate j).castSucc ∧
      ((trace.order j.castSucc).symm x).succAbove g.succ = (trace.gate j).succ ∧
      omitLabel (trace.order j.succ) x = (Equiv.swap g.castSucc g.succ).trans
        (omitLabel (trace.order j.castSucc) x)
    rw [ga, gb, step]
    exact ⟨ha, hb, swap⟩
  let gate (t : Fin p) := Classical.choose (gate_exists t)
  have gate_spec (t : Fin p) := Classical.choose_spec (gate_exists t)
  have follows (t : Fin p) : (lift t).succ ≤ time t.succ := by
    by_cases next : t.succ.val < p
    · dsimp only [time]
      rw [dite_eq_left next]
      have h : t < (⟨t.succ.val, next⟩ : Fin p) := by change t.val < t.val + 1; omega
      have step := lift.strictMono h
      change (lift t).val + 1 ≤ (lift ⟨t.succ.val, next⟩).val
      exact Nat.succ_le_of_lt step
    · dsimp only [time]
      rw [dite_eq_right next]
      exact Fin.le_last _
  have between (t : Fin p) (j : Fin m) (hj : (lift t).succ.val ≤ j.val)
      (endAt : j.val < (time t.succ).val) : j ∉ kept := by
    intro hit
    obtain ⟨u, rfl⟩ := (enumerates j).mp hit
    have afterT : t < u := lift.lt_iff_lt.mp (show lift t < lift u from Nat.lt_of_succ_le hj)
    have next : t.succ.val < p := by
      change t.val < u.val at afterT
      change t.val + 1 < p
      omega
    dsimp only [time] at endAt
    rw [dite_eq_left next] at endAt
    have ge : (⟨t.succ.val, next⟩ : Fin p) ≤ u := by change t.val + 1 ≤ u.val; omega
    exact (not_lt_of_ge (lift.monotone ge)) endAt
  have after (t : Fin p) : orders t.succ = omitLabel (trace.order (lift t).succ) x :=
    omitLabel_constant_interval trace x _ _ (follows t) (between t)
  have start : orders 0 = omitLabel (trace.order 0) x := by
    apply omitLabel_constant_interval trace x 0 (time 0) (Fin.zero_le _)
    intro j _ endAt hit
    obtain ⟨u, rfl⟩ := (enumerates j).mp hit
    have positive : (0 : Fin (p + 1)).val < p := Nat.zero_lt_of_lt u.isLt
    dsimp only [time] at endAt
    rw [dite_eq_left positive] at endAt
    have first : (⟨(0 : Fin (p + 1)).val, positive⟩ : Fin p) ≤ u := Nat.zero_le _
    exact (not_lt_of_ge (lift.monotone first)) endAt
  have endpoints (t : Fin p) :
      x.succAbove (orders t.castSucc (gate t).castSucc) =
        trace.order (lift t).castSucc (trace.gate (lift t)).castSucc ∧
      x.succAbove (orders t.castSucc (gate t).succ) =
        trace.order (lift t).castSucc (trace.gate (lift t)).succ := by
    change x.succAbove (omitLabel (trace.order (time t.castSucc)) x (gate t).castSucc) = _ ∧
      x.succAbove (omitLabel (trace.order (time t.castSucc)) x (gate t).succ) = _
    rw [before, omitLabel_rank, omitLabel_rank, (gate_spec t).1, (gate_spec t).2.1]
    exact ⟨rfl, rfl⟩
  let reduced : AllowableHalfPeriod n p := {
    order := orders
    gate := gate
    adjacent := by
      intro t i
      rw [after, (gate_spec t).2.2]
      change _ = omitLabel (trace.order (time t.castSucc)) x (Equiv.swap _ _ i)
      rw [before]
      rfl
    reversal := by
      intro i
      rw [start]
      change omitLabel (trace.order (time (Fin.last p))) x i = _
      rw [final]
      exact omitLabel_reverse _ _ x trace.reversal i
    noRepeat := by
      intro a b eq
      apply lift.injective
      apply trace.noRepeat
      have mapped := congrArg (Finset.image x.succAbove) eq
      simpa only [Finset.image_insert, Finset.image_singleton, (endpoints a).1,
        (endpoints a).2, (endpoints b).1, (endpoints b).2] using mapped
    eachPair := by
      intro a b hab
      obtain ⟨j, hj⟩ := trace.eachPair (x.succAbove a) (x.succAbove b)
        (fun eq => hab (Fin.succAbove_right_injective eq))
      have hit : j ∈ kept := by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        have hx : x ∉ ({x.succAbove a, x.succAbove b} : Finset (Fin (n + 2))) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨(x.succAbove_ne a).symm, (x.succAbove_ne b).symm⟩
        rw [← hj] at hx
        simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using hx
      obtain ⟨t, ht⟩ := (enumerates j).mp hit
      rw [← ht] at hj
      refine ⟨t, ?_⟩
      apply Finset.image_injective (Fin.succAbove_right_injective (p := x))
      simpa only [Finset.image_insert, Finset.image_singleton, (endpoints t).1,
        (endpoints t).2] using hj }
  refine ⟨p, reduced, lift, enumerates, (fun t => ⟨(gate_spec t).1, (gate_spec t).2.1⟩), ?_, endpoints⟩
  intro t i
  change x.succAbove (omitLabel (trace.order (time t.castSucc)) x i) = _
  rw [before, omitLabel_rank]

end HalvingLines
