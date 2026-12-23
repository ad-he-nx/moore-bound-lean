module

public import HalvingLinesNormalization

@[expose] public section


namespace HalvingLines
namespace AllowableHalfPeriod

private theorem extreme_partner_mem {n m : ℕ} (trace : AllowableHalfPeriod n m)
    (size : 2 ≤ n) (S : Finset (Fin (n + 1))) (sizeS : S.card = 3)
    (clique : ∀ a ∈ S, ∀ b ∈ S, a ≠ b →
      ∃ t : Fin m, trace.swappedPair t = {a, b} ∧ gateSmallerSide (trace.gate t) = 0)
    {x : Fin (n + 1)} (hx : x ∈ S) (extreme : trace.Extreme x)
    (t : Fin m) (hit : x ∈ trace.swappedPair t) (outer : gateSmallerSide (trace.gate t) = 0) :
    trace.swappedPair t ⊆ S := by
  have left : (S.erase x).card = 2 := by rw [Finset.card_erase_of_mem hx, sizeS]
  obtain ⟨y, z, distinct, rest⟩ := Finset.card_eq_two.mp left
  have memY : y ∈ S.erase x := by rw [rest]; simp
  have memZ : z ∈ S.erase x := by rw [rest]; simp
  have hy := Finset.mem_erase.mp memY
  have hz := Finset.mem_erase.mp memZ
  obtain ⟨u, upair, uouter⟩ := clique x hx y hy.2 hy.1.symm
  obtain ⟨v, vpair, vouter⟩ := clique x hx z hz.2 hz.1.symm
  have uv : u ≠ v := by
    intro eq
    rw [eq, vpair] at upair
    rcases (unordered_pair_eq hz.1.symm).mp upair with same | swapped
    · exact distinct same.2.symm
    · exact hz.1 swapped.2
  have subset : ({u, v} : Finset (Fin m)) ⊆ trace.incidentSteps x 1 := by
    intro j hj
    have hu : u ∈ trace.incidentSteps x 1 := by simp [incidentSteps, upair, uouter]
    have hv : v ∈ trace.incidentSteps x 1 := by simp [incidentSteps, vpair, vouter]
    rcases Finset.mem_insert.mp hj with h | h
    · rwa [h]
    · rwa [Finset.mem_singleton.mp h]
  have card : (trace.incidentSteps x 1).card = 2 :=
    extreme_incident_card trace x extreme 1 (by omega) (by omega)
  have all : ({u, v} : Finset (Fin m)) = trace.incidentSteps x 1 :=
    Finset.eq_of_subset_of_card_le subset (by simp [card, uv])
  have ht : t ∈ trace.incidentSteps x 1 := by simp [incidentSteps, outer, hit]
  rw [← all] at ht
  rcases Finset.mem_insert.mp ht with rfl | eq
  · rw [upair]
    exact Finset.insert_subset_iff.mpr ⟨hx, Finset.singleton_subset_iff.mpr hy.2⟩
  · have tv : t = v := Finset.mem_singleton.mp eq
    rw [tv, vpair]
    exact Finset.insert_subset_iff.mpr ⟨hx, Finset.singleton_subset_iff.mpr hz.2⟩

private theorem slots_move_with_pair {n m : ℕ} (trace : AllowableHalfPeriod n m) (t : Fin m)
    (i : Fin (n + 1)) (different : trace.order t.castSucc i ≠ trace.order t.succ i) :
    trace.order t.castSucc i ∈ trace.swappedPair t ∧ trace.order t.succ i ∈ trace.swappedPair t := by
  rw [trace.adjacent] at different ⊢
  have atGate : i = (trace.gate t).castSucc ∨ i = (trace.gate t).succ := by
    apply Equiv.eq_or_eq_of_swap_apply_ne_self
    intro eq
    exact different (congrArg (trace.order t.castSucc) eq.symm)
  rcases atGate with h | h <;> rw [h] <;> simp [swappedPair, Equiv.swap_apply_left, Equiv.swap_apply_right]

/-- If all simultaneous extreme pairs swap at outer gates, the extreme labels
form a three-label clique. Each of its labels has two outer incidences, so the
extreme pair cannot leave the clique. -/
theorem exactly_three_extremes {n m : ℕ} (trace : AllowableHalfPeriod n m) (size : 2 ≤ n)
    (outerOpposites : trace.OppositesOuter) :
    ∃ S : Finset (Fin (n + 1)), S.card = 3 ∧ ∀ x, trace.Extreme x ↔ x ∈ S := by
  classical
  let left := fun t : Fin (m + 1) => trace.order t 0
  let right := fun t : Fin (m + 1) => trace.order t (Fin.last n)
  have distinct (t : Fin (m + 1)) : left t ≠ right t := by
    intro eq
    have pos := congrArg Fin.val ((trace.order t).injective eq)
    change 0 = n at pos
    omega
  have leftEnd : left (Fin.last m) = right 0 := by simpa [left, right] using trace.reversal 0
  have rightEnd : right (Fin.last m) = left 0 := by simpa [left, right] using trace.reversal (Fin.last n)
  obtain ⟨t, _, changes, _⟩ := exists_slot_change left (Fin.last m) (by rw [leftEnd]; exact distinct 0)
  have leftGate := left_change_gate trace t changes
  let a := left t.castSucc
  let b := right t.castSucc
  let c := left t.succ
  have goLeft : (trace.gate t).castSucc = 0 := Fin.ext leftGate
  have goRight : (trace.gate t).succ = (⟨1, by omega⟩ : Fin (n + 1)) :=
    Fin.ext (by change (trace.gate t).val + 1 = 1; omega)
  have rightSame : right t.succ = b := by
    change trace.order t.succ (Fin.last n) = trace.order t.castSucc (Fin.last n)
    rw [trace.adjacent, goLeft, goRight, Equiv.swap_apply_of_ne_of_ne]
    · intro eq
      have v := congrArg Fin.val eq
      change n = 0 at v
      omega
    · intro eq
      have v := congrArg Fin.val eq
      change n = 1 at v
      omega
  have ab : a ≠ b := distinct _
  have ac : a ≠ c := changes
  have bc : b ≠ c := by
    have h := (distinct t.succ).symm
    rw [rightSame] at h
    exact h
  let S : Finset (Fin (n + 1)) := {a, b, c}
  have Ssize : S.card = 3 := by simp [S, ab, ac, bc]
  have acPair : trace.swappedPair t = {a, c} :=
    swappedPair_eq_of_mem_of_mem trace t ac (slots_move_with_pair trace t 0 changes).1
      (slots_move_with_pair trace t 0 changes).2
  have acOuter : gateSmallerSide (trace.gate t) = 0 := by simp [gateSmallerSide, leftGate]
  obtain ⟨u, abPair, abOuter⟩ := outerOpposites t.castSucc
  obtain ⟨v, cbPair, bcOuter⟩ := outerOpposites t.succ
  have bcPair : trace.swappedPair v = {b, c} := by
    change trace.swappedPair v = {c, right t.succ} at cbPair
    rwa [rightSame, Finset.pair_comm] at cbPair
  have clique : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      ∃ j : Fin m, trace.swappedPair j = {x, y} ∧ gateSmallerSide (trace.gate j) = 0 := by
    intro x hx y hy ne
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact (ne rfl).elim
    · exact ⟨u, abPair, abOuter⟩
    · exact ⟨t, acPair, acOuter⟩
    · exact ⟨u, abPair.trans (Finset.pair_comm _ _), abOuter⟩
    · exact (ne rfl).elim
    · exact ⟨v, bcPair, bcOuter⟩
    · exact ⟨t, acPair.trans (Finset.pair_comm _ _), acOuter⟩
    · exact ⟨v, bcPair.trans (Finset.pair_comm _ _), bcOuter⟩
    · exact (ne rfl).elim
  let inS (j : Fin (m + 1)) : Prop := left j ∈ S ∧ right j ∈ S
  have preserve (j : Fin m) (h : inS j.castSucc) : inS j.succ := by
    constructor
    · by_cases eq : left j.castSucc = left j.succ
      · exact eq ▸ h.1
      · have both := slots_move_with_pair trace j 0 eq
        have depth : gateSmallerSide (trace.gate j) = 0 := by
          simp [gateSmallerSide, left_change_gate trace j eq]
        exact extreme_partner_mem trace size S Ssize clique h.1
          ⟨j.castSucc, Or.inl rfl⟩ j both.1 depth both.2
    · by_cases eq : right j.castSucc = right j.succ
      · exact eq ▸ h.2
      · have both := slots_move_with_pair trace j (Fin.last n) eq
        have depth : gateSmallerSide (trace.gate j) = 0 := by
          simp [gateSmallerSide, right_change_gate trace j eq]
        exact extreme_partner_mem trace size S Ssize clique h.2
          ⟨j.castSucc, Or.inr rfl⟩ j both.1 depth both.2
  have fromStart : inS t.castSucc := ⟨by simp [S, a], by simp [S, b]⟩
  have upToEnd (j : Fin (m + 1)) : t.val ≤ j.val → inS j := by
    induction j using Fin.induction with
    | zero =>
      intro le
      change t.val ≤ 0 at le
      have eq : t.castSucc = 0 := Fin.ext (by change t.val = 0; omega)
      rwa [eq] at fromStart
    | succ j ih =>
      intro le
      change t.val ≤ j.val + 1 at le
      by_cases h : t.val ≤ j.val
      · exact preserve j (ih h)
      · have eq : t.castSucc = j.succ := Fin.ext (by change t.val = j.val + 1; omega)
        rwa [eq] at fromStart
  have atEnd := upToEnd (Fin.last m) (by simp)
  have atZero : inS 0 := ⟨rightEnd ▸ atEnd.2, leftEnd ▸ atEnd.1⟩
  have everywhere (j : Fin (m + 1)) : inS j := Fin.induction atZero preserve j
  refine ⟨S, Ssize, fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨j, leftEq | rightEq⟩
    · exact leftEq ▸ (everywhere j).1
    · exact rightEq ▸ (everywhere j).2
  · intro hx
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨t.castSucc, Or.inl rfl⟩
    · exact ⟨t.castSucc, Or.inr rfl⟩
    · exact ⟨t.succ, Or.inl rfl⟩

end AllowableHalfPeriod

open AllowableHalfPeriod

structure AlignedExtremes {n m : ℕ} (trace : AllowableHalfPeriod n m) (k : ℕ) where
  p : Fin (n + 1)
  r : Fin (n + 1)
  q : Fin (n + 1)
  distinctPR : p ≠ r
  distinctPQ : p ≠ q
  distinctRQ : r ≠ q
  first : trace.order 0 0 = p
  last : trace.order 0 (Fin.last n) = r
  third : trace.Extreme q
  all : ∀ x, trace.Extreme x → x = p ∨ x = r ∨ x = q
  third_rank : ∀ t, k ≤ (trace.position q t).val

/-- Choose a cut where the third label has rank `n - k`. Between the two
ends of the resulting half-period its rank stays at least `k`. -/
theorem exists_alignedExtremes {n m : ℕ} (trace : AllowableHalfPeriod n m) (S : Finset (Fin (n + 1)))
    (sizeS : S.card = 3) (extremes : ∀ x, trace.Extreme x ↔ x ∈ S)
    (k : ℕ) (hk : 2 ≤ k) (sides : 2 * k < n + 1) :
    ∃ aligned : AllowableHalfPeriod n m, (∀ j, criticalGateCount aligned j = criticalGateCount trace j) ∧
      Nonempty (AlignedExtremes aligned k) := by
  classical
  let left (t : Fin (m + 1)) := trace.order t 0
  have different : left 0 ≠ left (Fin.last m) := by
    dsimp only [left]
    rw [trace.reversal]
    intro eq
    have ranks := congrArg Fin.val ((trace.order 0).injective eq)
    simp at ranks
    omega
  obtain ⟨a, _, changes, _⟩ := exists_slot_change left (Fin.last m) different
  let base := trace.shift a
  let zero : Fin m := ⟨0, Nat.zero_lt_of_lt a.isLt⟩
  have leftGate : (base.gate zero).val = 0 := by
    change ((trace.shift a).gate zero).val = _
    rw [shift_gate_zero trace a zero rfl]
    exact left_change_gate trace a changes
  let q := base.order 0 0
  let p := base.order zero.succ 0
  let r := base.order 0 (Fin.last n)
  let right (t : Fin (m + 1)) := base.order t (Fin.last n)
  have zeroCast : zero.castSucc = 0 := Fin.ext rfl
  have lo : (base.gate zero).castSucc = 0 := Fin.ext leftGate
  have hi : (base.gate zero).succ = ⟨1, by omega⟩ := Fin.ext (by change (base.gate zero).val + 1 = 1; omega)
  have pBefore : p = base.order 0 ⟨1, by omega⟩ := by
    unfold p
    rw [base.adjacent, lo, hi, Equiv.swap_apply_left, zeroCast]
  have qPosOne : base.position q zero.succ = ⟨1, by omega⟩ := by
    rw [position_step, zeroCast, lo, hi]
    change Equiv.swap 0 ⟨1, _⟩ ((base.order 0).symm (base.order 0 0)) = _
    rw [Equiv.symm_apply_apply, Equiv.swap_apply_left]
  have rSame : right zero.succ = r := by
    unfold right r
    rw [base.adjacent, lo, hi, zeroCast, Equiv.swap_apply_of_ne_of_ne]
    · intro eq
      have rank := congrArg Fin.val eq
      change n = 0 at rank
      omega
    · intro eq
      have rank := congrArg Fin.val eq
      change n = 1 at rank
      omega
  have pr : p ≠ r := by
    rw [pBefore]
    intro eq
    have rank := congrArg Fin.val ((base.order 0).injective eq)
    change 1 = n at rank
    omega
  have pq : p ≠ q := by
    rw [pBefore]
    intro eq
    have rank := congrArg Fin.val ((base.order 0).injective eq)
    change 1 = 0 at rank
    omega
  have rq : r ≠ q := by
    intro eq
    have rank := congrArg Fin.val ((base.order 0).injective eq)
    change n = 0 at rank
    omega
  have fromBase (x : Fin (n + 1)) : base.Extreme x ↔ x ∈ S :=
    (shift_extreme trace a x).trans (extremes x)
  have memP : p ∈ S := (fromBase p).mp ⟨zero.succ, Or.inl rfl⟩
  have memR : r ∈ S := (fromBase r).mp ⟨0, Or.inr rfl⟩
  have memQ : q ∈ S := (fromBase q).mp ⟨0, Or.inl rfl⟩
  have eqS : ({p, r, q} : Finset (Fin (n + 1))) = S := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    · simp [sizeS, pr, pq, rq]
  have classes (x : Fin (n + 1)) (extreme : base.Extreme x) : x = p ∨ x = r ∨ x = q := by
    have h := (fromBase x).mp extreme
    rw [← eqS] at h
    simpa using h
  let g : Fin n := ⟨n - k, by omega⟩
  obtain ⟨s, atGate, meets⟩ := exists_first_at_every_gate base q rfl g
  have atRank : (base.position q s.castSucc).val = n - k := by
    have qLeft := first_at_gate base q rfl s meets
    have loc := (base.order s.castSucc).symm_apply_eq.mpr qLeft
    change base.position q s.castSucc = (base.gate s).castSucc at loc
    rw [loc, atGate]
    rfl
  have rightAt : right s.castSucc = r := by
    by_contra! moved
    let state (t : Fin (m + 1)) := decide (right t = r)
    have start : state 0 = true := by simp [state, right, r]
    have finish : state s.castSucc = false := by simp [state, moved]
    obtain ⟨j, beforeS, changes, into⟩ := exists_slot_change state s.castSucc (by simp [start, finish])
    have previous : right j.castSucc = r := by
      have val : state j.castSucc = true := by
        rw [finish] at into
        exact Bool.eq_true_of_not_eq_false (fun eq => changes (eq.trans into.symm))
      simpa only [state, decide_eq_true_eq] using val
    have next : right j.succ ≠ r := by simpa only [state, finish, decide_eq_false_iff_not] using into
    have stepNonzero : 0 < j.val := by
      by_contra! no
      have eq : j = zero := Fin.ext (by change j.val = 0; omega)
      exact next (eq ▸ rSame)
    rcases classes (right j.succ) ⟨j.succ, Or.inr rfl⟩ with toP | toR | toQ
    · have rMoves : right j.castSucc ≠ right j.succ := by rw [previous]; exact next.symm
      have outer := right_change_gate base j rMoves
      have gateRight : (base.gate j).succ = Fin.last n := Fin.ext (by change (base.gate j).val + 1 = n; omega)
      have pAt : base.order j.castSucc (base.gate j).castSucc = p := by
        rw [← toP]
        change _ = base.order j.succ (Fin.last n)
        rw [← gateRight, base.adjacent, Equiv.swap_apply_right]
      have leftQ : base.order j.castSucc 0 = q := by
        rcases classes (base.order j.castSucc 0) ⟨j.castSucc, Or.inl rfl⟩ with lp | lr | lq
        · have eq := (base.order j.castSucc).injective (lp.trans pAt.symm)
          have v := congrArg Fin.val eq
          change 0 = (base.gate j).val at v
          omega
        · have eq := (base.order j.castSucc).injective (lr.trans previous.symm)
          have v := congrArg Fin.val eq
          change 0 = n at v
          omega
        · exact lq
      have contradictionRank := first_position_monotone base q rfl
        (show zero.succ ≤ j.castSucc from stepNonzero)
      have here : base.position q j.castSucc = 0 :=
        (base.order j.castSucc).symm_apply_eq.mpr leftQ.symm
      rw [qPosOne, here] at contradictionRank
      change 1 ≤ 0 at contradictionRank
      omega
    · exact next toR
    · have here : base.position q j.succ = Fin.last n :=
        (base.order j.succ).symm_apply_eq.mpr toQ.symm
      have ranks := first_position_monotone base q rfl
        (show j.succ ≤ s.castSucc from Nat.succ_le_of_lt beforeS)
      rw [here] at ranks
      change n ≤ (base.position q s.castSucc).val at ranks
      omega
  have leftAt : base.order s.castSucc 0 = p := by
    rcases classes (base.order s.castSucc 0) ⟨s.castSucc, Or.inl rfl⟩ with lp | lr | lq
    · exact lp
    · have eq := (base.order s.castSucc).injective (lr.trans rightAt.symm)
      have v := congrArg Fin.val eq
      change 0 = n at v
      omega
    · have pos : base.position q s.castSucc = 0 := (base.order s.castSucc).symm_apply_eq.mpr lq.symm
      rw [pos] at atRank
      have : (0 : Fin (n + 1)).val = 0 := rfl
      omega
  let aligned := base.shift s
  have belongs (x : Fin (n + 1)) : aligned.Extreme x ↔ base.Extreme x := shift_extreme base s x
  refine ⟨aligned, fun j => (shift_criticalGateCount base s j).trans (shift_criticalGateCount trace a j),
    ⟨{p := p, r := r, q := q, distinctPR := pr, distinctPQ := pq, distinctRQ := rq,
      first := by rw [show aligned.order 0 = base.order s.castSucc from shift_initial base s]; exact leftAt,
      last := by rw [show aligned.order 0 = base.order s.castSucc from shift_initial base s]; exact rightAt,
      third := (belongs q).mpr ⟨0, Or.inl rfl⟩,
      all := fun x hx => classes x ((belongs x).mp hx), third_rank := ?_}⟩⟩
  intro t
  by_cases before : s.val + t.val ≤ m
  · let j : Fin (m + 1) := ⟨s.val + t.val, by omega⟩
    have ranks := first_position_monotone base q rfl (show s.castSucc ≤ j from Nat.le_add_right _ _)
    change (base.position q s.castSucc).val ≤ (base.position q j).val at ranks
    change k ≤ ((aligned.order t).symm q).val
    rw [show aligned.order t = base.order j from shift_order_before base s t before]
    exact (show k ≤ (base.position q s.castSucc).val by omega).trans ranks
  · let j : Fin (m + 1) := ⟨s.val + t.val - m, by omega⟩
    have earlier : j ≤ s.castSucc := by change s.val + t.val - m ≤ s.val; have := t.isLt; omega
    have ranks := first_position_monotone base q rfl earlier
    change (base.position q j).val ≤ (base.position q s.castSucc).val at ranks
    change k ≤ ((aligned.order t).symm q).val
    rw [show aligned.order t = Fin.revPerm.trans (base.order j) from shift_order_after base s t (by omega)]
    change k ≤ (base.position q j).rev.val
    rw [Fin.val_rev]
    omega

end HalvingLines
