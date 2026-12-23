module

public import HalvingLinesEnumeration
public import Mathlib.Data.Nat.Find
public import Mathlib.GroupTheory.Perm.Basic

@[expose] public section

set_option backward.privateInPublic true


namespace HalvingLines

theorem transition_into {α : Type} (state : ℕ → α) {a b : ℕ} {x : α}
    (hab : a ≤ b) (ha : state a ≠ x) (hb : state b = x) :
    ∃ t, a ≤ t ∧ t < b ∧ state t ≠ x ∧ state (t + 1) = x := by
  classical
  have existsIndex : ∃ k, state (a + k) = x := ⟨b - a, by simpa [Nat.add_sub_of_le hab]⟩
  let k := Nat.find existsIndex
  have hk : state (a + k) = x := Nat.find_spec existsIndex
  have hpos : 0 < k := by
    by_contra! h
    have hzero : k = 0 := by omega
    rw [hzero, Nat.add_zero] at hk
    exact ha hk
  have hlimit : k ≤ b - a := Nat.find_min' existsIndex (by simpa [Nat.add_sub_of_le hab])
  refine ⟨a + (k - 1), by omega, by omega, ?_, ?_⟩
  · exact Nat.find_min existsIndex (by change k - 1 < k; omega)
  · rwa [show a + (k - 1) + 1 = a + k by omega]

/-- Every state attained on a nonconstant closed trace is entered by a change. -/
private theorem cyclic_entry {α : Type} {m : ℕ} (state : Fin (m + 1) → α)
    (closed : state (Fin.last m) = state 0) (nonconstant : ∃ j, state j ≠ state 0)
    (i : Fin m) : ∃ j : Fin m,
      state j.castSucc ≠ state i.castSucc ∧ state j.succ = state i.castSucc := by
  let extState := fun t : ℕ => state ⟨min t m, by omega⟩
  have atIndex (k : Fin (m + 1)) : extState k.val = state k := by
    have hk : k.val ≤ m := by omega
    simp [extState, min_eq_left hk]
  have entryFrom {a b : Fin (m + 1)} (hab : a.val ≤ b.val)
      (ha : state a ≠ state i.castSucc) (hb : state b = state i.castSucc) :
      ∃ j : Fin m, state j.castSucc ≠ state i.castSucc ∧ state j.succ = state i.castSucc := by
    obtain ⟨t, _, htb, ht, ht'⟩ := transition_into extState hab
      (by rwa [atIndex]) (by rwa [atIndex])
    have htmax : t < m := by omega
    refine ⟨⟨t, htmax⟩, ?_, ?_⟩
    · simpa [extState, min_eq_left (Nat.le_of_lt htmax)] using ht
    · simpa [extState, min_eq_left (show t + 1 ≤ m by omega)] using ht'
  by_cases same : state i.castSucc = state 0
  · obtain ⟨j, hj⟩ := nonconstant
    exact entryFrom (a := j) (b := Fin.last m) (by simp; omega)
      (by rwa [same]) (closed.trans same.symm)
  · exact entryFrom (a := 0) (b := i.castSucc) (Nat.zero_le _) (Ne.symm same) rfl

/-- An adjacent-swap half-period with `n + 1` labels and `m` swaps. -/
structure AllowableHalfPeriod (n m : ℕ) where
  order : Fin (m + 1) → Equiv.Perm (Fin (n + 1))
  gate : Fin m → Fin n
  adjacent (t : Fin m) (i : Fin (n + 1)) : order t.succ i =
    order t.castSucc (Equiv.swap (gate t).castSucc (gate t).succ i)
  reversal (i : Fin (n + 1)) : order (Fin.last m) i = order 0 i.rev
  noRepeat : Function.Injective (fun t : Fin m =>
    ({order t.castSucc (gate t).castSucc, order t.castSucc (gate t).succ} : Finset (Fin (n + 1))))
  eachPair (a b : Fin (n + 1)) (h : a ≠ b) : ∃ t : Fin m,
    ({order t.castSucc (gate t).castSucc, order t.castSucc (gate t).succ} : Finset (Fin (n + 1))) = {a, b}

abbrev AllowableHalfPeriod30 := AllowableHalfPeriod 29 435

private def middlePositions : Finset (Fin 30) := {14, 15}

private def middleState (trace : AllowableHalfPeriod30) (t : Fin 436) : Finset (Fin 30) :=
  middlePositions.image (trace.order t)

def borderGate (g : Fin 29) : Prop := g = 13 ∨ g = 15

instance : DecidablePred borderGate := fun _ => inferInstanceAs (Decidable (_ ∨ _))

private theorem middlePositions_swap (g : Fin 29) :
    (middlePositions.image (Equiv.swap g.castSucc g.succ) ≠ middlePositions) ↔ borderGate g := by
  revert g
  unfold borderGate
  decide +kernel

private theorem border_if_one_inside (g : Fin 29) :
    (g.castSucc ∈ middlePositions ↔ g.succ ∉ middlePositions) → borderGate g := by
  revert g
  unfold borderGate
  decide +kernel

private theorem middleState_changes_iff (trace : AllowableHalfPeriod30) (t : Fin 435) :
    middleState trace t.succ ≠ middleState trace t.castSucc ↔ borderGate (trace.gate t) := by
  unfold middleState
  have h : middlePositions.image (trace.order t.succ) =
      (middlePositions.image (Equiv.swap (trace.gate t).castSucc (trace.gate t).succ)).image
        (trace.order t.castSucc) := by
    rw [Finset.image_image]
    congr 1
    funext i
    exact trace.adjacent t i
  rw [h, ← middlePositions_swap]
  exact not_congr (Finset.image_injective (trace.order t.castSucc).injective).eq_iff

private theorem middleState_closed (trace : AllowableHalfPeriod30) :
    middleState trace (Fin.last 435) = middleState trace 0 := by
  simp only [middleState, middlePositions, Finset.image_insert, Finset.image_singleton,
    trace.reversal]
  change ({trace.order 0 15, trace.order 0 14} : Finset (Fin 30)) = _
  exact Finset.pair_comm _ _

private theorem middleState_nonconstant (trace : AllowableHalfPeriod30) :
    ∃ j, middleState trace j ≠ middleState trace 0 := by
  by_contra! constant
  let a := trace.order 0 14
  let b := trace.order 0 0
  have hab : a ≠ b := fun h => (by decide : (14 : Fin 30) ≠ 0) ((trace.order 0).injective h)
  have ha : a ∈ middleState trace 0 := by simp [a, middleState, middlePositions]
  have hb : b ∉ middleState trace 0 := by simp [b, middleState, middlePositions]
  obtain ⟨t, ht⟩ := trace.eachPair a b hab
  have xor : ((trace.gate t).castSucc ∈ middlePositions ↔
      (trace.gate t).succ ∉ middlePositions) := by
    have ha' : a ∈ middleState trace t.castSucc := by rwa [constant]
    have hb' : b ∉ middleState trace t.castSucc := by rwa [constant]
    have hmid (i : Fin 30) : trace.order t.castSucc i ∈ middleState trace t.castSucc ↔
        i ∈ middlePositions := by
      simp [middleState]
    have hleft : trace.order t.castSucc (trace.gate t).castSucc = a ∨
        trace.order t.castSucc (trace.gate t).castSucc = b := by
      have hmem : trace.order t.castSucc (trace.gate t).castSucc ∈ ({a, b} : Finset (Fin 30)) := by
        rw [← ht]
        simp
      simpa using hmem
    have hright : trace.order t.castSucc (trace.gate t).succ = a ∨
        trace.order t.castSucc (trace.gate t).succ = b := by
      have hmem : trace.order t.castSucc (trace.gate t).succ ∈ ({a, b} : Finset (Fin 30)) := by
        rw [← ht]
        simp
      simpa using hmem
    have hdist : trace.order t.castSucc (trace.gate t).castSucc ≠
        trace.order t.castSucc (trace.gate t).succ := by
      intro h
      have h' := congrArg Fin.val ((trace.order t.castSucc).injective h)
      simp at h'
    rw [← hmid, ← hmid]
    rcases hleft with hl | hl <;> rcases hright with hr | hr <;>
      simp_all only [not_true_eq_false, iff_false, not_false_eq_true] <;>
      exact (hdist rfl).elim
  have hc := (middleState_changes_iff trace t).2 (border_if_one_inside _ xor)
  exact hc ((constant _).trans (constant _).symm)

def middleGateCount (trace : AllowableHalfPeriod30) : ℕ :=
  (Finset.univ.filter fun t => trace.gate t = 14).card

def borderGateCount (trace : AllowableHalfPeriod30) : ℕ :=
  (Finset.univ.filter fun t => borderGate (trace.gate t)).card

/-- In an allowable half-period, middle swaps are no more numerous than
swaps at the two bordering gates. -/
theorem middleGateCount_le_borderGateCount (trace : AllowableHalfPeriod30) :
    middleGateCount trace ≤ borderGateCount trace := by
  classical
  let entry (i : Fin 435) := cyclic_entry (middleState trace) (middleState_closed trace)
    (middleState_nonconstant trace) i
  let target (i : Fin 435) := Classical.choose (entry i)
  have spec (i : Fin 435) := Classical.choose_spec (entry i)
  apply Finset.card_le_card_of_injOn target
  · intro i _
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    apply (middleState_changes_iff trace (target i)).1
    intro h
    exact (spec i).1 (h.symm.trans (spec i).2)
  · intro i hi j hj eq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    apply trace.noRepeat
    have htarget : middleState trace (target i).succ = middleState trace j.castSucc := by
      rw [eq]
      exact (spec j).2
    have middle_eq : middleState trace i.castSucc = middleState trace j.castSucc :=
      (spec i).2.symm.trans htarget
    simpa [middleState, middlePositions, hi, hj] using middle_eq

theorem adjacent_order {n : ℕ} (g : Fin n) (i j : Fin (n + 1)) :
    Equiv.swap g.castSucc g.succ i < Equiv.swap g.castSucc g.succ j ↔
      if (i = g.castSucc ∧ j = g.succ) ∨ (i = g.succ ∧ j = g.castSucc)
      then j < i else i < j := by
  simp only [Equiv.swap_apply_def]
  split_ifs <;> simp_all only [Fin.lt_def, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] <;>
    simp_all <;> omega

theorem unordered_pair_eq {α : Type} [DecidableEq α] {a b c d : α}
    (hab : a ≠ b) : ({a, b} : Finset α) = {c, d} ↔
      (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  constructor
  · intro h
    have ha : a = c ∨ a = d := by
      have hm : a ∈ ({c, d} : Finset α) := by rw [← h]; simp
      simpa using hm
    have hb : b = c ∨ b = d := by
      have hm : b ∈ ({c, d} : Finset α) := by rw [← h]; simp
      simpa using hm
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact (hab (ha.trans hb.symm)).elim
    · exact Or.inl ⟨ha, hb⟩
    · exact Or.inr ⟨ha, hb⟩
    · exact (hab (ha.trans hb.symm)).elim
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact Finset.pair_comm _ _

end HalvingLines
