module

public import HalvingLinesCyclicSweep

@[expose] public section


namespace HalvingLines
namespace AllowableHalfPeriod

def Extreme {n m : ℕ} (trace : AllowableHalfPeriod n m) (x : Fin (n + 1)) : Prop :=
  ∃ t, trace.order t 0 = x ∨ trace.order t (Fin.last n) = x

theorem shift_extreme {n m : ℕ} (trace : AllowableHalfPeriod n m) (s : Fin m) (x : Fin (n + 1)) :
    (trace.shift s).Extreme x ↔ trace.Extreme x := by
  constructor
  · rintro ⟨t, hit⟩
    by_cases before : s.val + t.val ≤ m
    · rw [shift_order_before trace s t before] at hit
      exact ⟨_, hit⟩
    · rw [shift_order_after trace s t (by omega)] at hit
      exact ⟨_, by simpa [or_comm] using hit⟩
  · rintro ⟨t, hit⟩
    by_cases before : s.val ≤ t.val
    · let j : Fin (m + 1) := ⟨t.val - s.val, by omega⟩
      have time : (⟨s.val + j.val, by dsimp [j]; omega⟩ : Fin (m + 1)) = t :=
        Fin.ext (by dsimp [j]; omega)
      refine ⟨j, ?_⟩
      rw [shift_order_before trace s j (by dsimp [j]; omega), time]
      exact hit
    · let j : Fin (m + 1) := ⟨m + t.val - s.val, by omega⟩
      have time : (⟨s.val + j.val - m, by dsimp [j]; omega⟩ : Fin (m + 1)) = t :=
        Fin.ext (by dsimp [j]; omega)
      refine ⟨j, ?_⟩
      rw [shift_order_after trace s j (by dsimp [j]; omega), time]
      simpa [or_comm] using hit

def incidentSteps {n m : ℕ} (trace : AllowableHalfPeriod n m) (x : Fin (n + 1)) (k : ℕ) :
    Finset (Fin m) :=
  Finset.univ.filter fun t => gateSmallerSide (trace.gate t) < k ∧ x ∈ trace.swappedPair t

private theorem first_position_initial {n m : ℕ} (trace : AllowableHalfPeriod n m) (x : Fin (n + 1))
    (first : trace.order 0 0 = x) : trace.position x 0 = 0 :=
  (trace.order 0).symm_apply_eq.mpr first.symm

private theorem first_position_final {n m : ℕ} (trace : AllowableHalfPeriod n m) (x : Fin (n + 1))
    (first : trace.order 0 0 = x) : trace.position x (Fin.last m) = Fin.last n := by
  apply (trace.order (Fin.last m)).symm_apply_eq.mpr
  rw [trace.reversal]
  simpa using first.symm

private theorem position_gate_of_first_incident {n m : ℕ} (trace : AllowableHalfPeriod n m)
    (x : Fin (n + 1)) (first : trace.order 0 0 = x) (t : Fin m)
    (hit : x ∈ trace.swappedPair t) : trace.position x t.castSucc = (trace.gate t).castSucc :=
  (trace.order t.castSucc).symm_apply_eq.mpr (first_at_gate trace x first t hit)

theorem exists_first_at_every_gate {n m : ℕ} (trace : AllowableHalfPeriod n m)
    (x : Fin (n + 1)) (first : trace.order 0 0 = x) (g : Fin n) :
    ∃ t, trace.gate t = g ∧ x ∈ trace.swappedPair t := by
  let state (j : ℕ) := decide (g.val < (trace.position x ⟨min j m, by omega⟩).val)
  have state0 : state 0 ≠ true := by
    simp [state, first_position_initial trace x first]
  have statem : state m = true := by
    have index : (⟨min m m, by omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext (by simp)
    unfold state
    rw [index]
    simp [first_position_final trace x first, g.isLt]
  obtain ⟨j, _, hj, before, after⟩ :=
    transition_into state (Nat.zero_le m) state0 statem
  let t : Fin m := ⟨j, hj⟩
  have low : ¬ g.val < (trace.position x t.castSucc).val := by
    simpa [state, t, min_eq_left hj.le] using before
  have high : g.val < (trace.position x t.succ).val := by
    simpa [state, t, min_eq_left (Nat.succ_le_of_lt hj)] using after
  have hit : x ∈ trace.swappedPair t := by
    by_contra! off
    rw [position_step_unchanged trace t x off] at high
    exact low high
  have hstep := first_position_step trace x first t
  rw [ite_eq_left hit, position_gate_of_first_incident trace x first t hit] at hstep
  refine ⟨t, Fin.ext ?_, hit⟩
  rw [position_gate_of_first_incident trace x first t hit] at low
  simp only [Fin.val_castSucc] at low hstep
  omega

theorem first_incident_gate_injective {n m : ℕ} (trace : AllowableHalfPeriod n m)
    (x : Fin (n + 1)) (first : trace.order 0 0 = x) :
    Set.InjOn trace.gate {t | x ∈ trace.swappedPair t} := by
  intro t th u uh same
  have incompatible (t u : Fin m) (ht : x ∈ trace.swappedPair t)
      (hu : x ∈ trace.swappedPair u) (ordered : t < u) (eq : trace.gate t = trace.gate u) : False := by
    have le : t.succ ≤ u.castSucc := by change t.val + 1 ≤ u.val; exact Nat.succ_le_of_lt ordered
    have track := first_position_monotone trace x first le
    change (trace.position x t.succ).val ≤ (trace.position x u.castSucc).val at track
    rw [first_position_step trace x first t, ite_eq_left ht,
      position_gate_of_first_incident trace x first t ht,
      position_gate_of_first_incident trace x first u hu, eq] at track
    omega
  rcases lt_trichotomy t u with h | h | h
  · exact (incompatible t u th uh h same).elim
  · exact h
  · exact (incompatible u t uh th h same.symm).elim

private theorem critical_gate_card {n : ℕ} (k : ℕ) (hn : 0 < n) (valid : 2 * k < n + 1) :
    ((Finset.univ : Finset (Fin n)).filter fun g => gateSmallerSide g < k).card = 2 * k := by
  let left := Finset.Iio (⟨k, by omega⟩ : Fin n)
  let right := left.image Fin.revPerm
  have memLeft (g : Fin n) : g ∈ left ↔ g.val < k := Finset.mem_Iio
  have memRight (g : Fin n) : g ∈ right ↔ g.rev.val < k := by
    change g ∈ left.image Fin.revPerm ↔ _
    rw [Finset.mem_image]
    constructor
    · rintro ⟨a, ha, eq⟩
      have h : a.rev = g := eq
      have h' : g.rev = a := by rw [← h, Fin.rev_rev]
      rw [h']
      exact (memLeft a).mp ha
    · intro h
      exact ⟨g.rev, (memLeft _).mpr h, Fin.rev_rev g⟩
  have gates : ((Finset.univ : Finset (Fin n)).filter fun g => gateSmallerSide g < k) =
      left ∪ right := by
    ext g
    rw [Finset.mem_filter, Finset.mem_union, memLeft, memRight, gateSmallerSide, min_lt_iff]
    rw [Fin.val_rev, show n - (g.val + 1) = n - 1 - g.val by omega]
    simp
  have disjoint : Disjoint left right := by
    apply Finset.disjoint_left.mpr
    intro g hl hr
    have l := (memLeft g).mp hl
    have r := (memRight g).mp hr
    rw [Fin.val_rev] at r
    have := g.isLt
    omega
  have cardLeft : left.card = k := Fin.card_Iio _
  rw [gates, Finset.card_union_of_disjoint disjoint, Finset.card_image_of_injective _ Fin.revPerm.injective,
    cardLeft]
  omega

theorem first_incident_card {n m : ℕ} (trace : AllowableHalfPeriod n m)
    (x : Fin (n + 1)) (first : trace.order 0 0 = x) (k : ℕ) (hn : 0 < n)
    (valid : 2 * k < n + 1) : (trace.incidentSteps x k).card = 2 * k := by
  rw [← critical_gate_card k hn valid]
  refine Finset.card_bij (fun t _ => trace.gate t) ?_ ?_ ?_
  · intro t ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2.1⟩
  · intro t ht u hu eq
    exact first_incident_gate_injective trace x first (Finset.mem_filter.mp ht).2.2
      (Finset.mem_filter.mp hu).2.2 eq
  · intro g hg
    obtain ⟨t, atGate, hit⟩ := exists_first_at_every_gate trace x first g
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, atGate ▸ ⟨(Finset.mem_filter.mp hg).2, hit⟩⟩,
      atGate⟩

theorem shift_incident_card {n m : ℕ} (trace : AllowableHalfPeriod n m) (s : Fin m)
    (x : Fin (n + 1)) (k : ℕ) :
    ((trace.shift s).incidentSteps x k).card = (trace.incidentSteps x k).card := by
  apply Finset.card_equiv (shiftedStep s)
  intro t
  simp [incidentSteps, shift_gateSmallerSide, shift_pair]

theorem mirror_incident_card {n m : ℕ} (trace : AllowableHalfPeriod n m)
    (x : Fin (n + 1)) (k : ℕ) :
    (trace.mirror.incidentSteps x k).card = (trace.incidentSteps x k).card := by
  simp [incidentSteps, mirror_pair, mirror_gateSmallerSide]

theorem extreme_incident_card {n m : ℕ} (trace : AllowableHalfPeriod n m)
    (x : Fin (n + 1)) (extreme : trace.Extreme x) (k : ℕ) (hn : 0 < n)
    (valid : 2 * k < n + 1) : (trace.incidentSteps x k).card = 2 * k := by
  obtain ⟨t, ht⟩ := extreme
  have fromEnds (trace : AllowableHalfPeriod n m)
      (start : trace.order 0 0 = x ∨ trace.order 0 (Fin.last n) = x) :
      (trace.incidentSteps x k).card = 2 * k := by
    rcases start with l | r
    · exact first_incident_card trace x l k hn valid
    · rw [← mirror_incident_card trace x k]
      apply first_incident_card trace.mirror x _ k hn valid
      simpa [mirror] using r
  by_cases h : t.val < m
  · let s : Fin m := ⟨t.val, h⟩
    rw [← shift_incident_card trace s x k]
    apply fromEnds (trace.shift s)
    rw [shift_initial]
    have eq : s.castSucc = t := Fin.ext rfl
    rwa [eq]
  · have eq : t = Fin.last m := Fin.ext (by have := t.isLt; simp; omega)
    apply fromEnds trace
    rw [eq, trace.reversal, trace.reversal] at ht
    simpa [or_comm] using ht

theorem swappedPair_eq_of_mem_of_mem {n m : ℕ} (trace : AllowableHalfPeriod n m)
    (t : Fin m) {x y : Fin (n + 1)} (distinct : x ≠ y)
    (hx : x ∈ trace.swappedPair t) (hy : y ∈ trace.swappedPair t) :
    trace.swappedPair t = {x, y} := by
  have subset : ({x, y} : Finset (Fin (n + 1))) ⊆ trace.swappedPair t := by
    intro z hz
    rcases Finset.mem_insert.mp hz with h | h
    · rwa [h]
    · rwa [Finset.mem_singleton.mp h]
  apply (Finset.eq_of_subset_of_card_le subset ?_).symm
  have upper : (trace.swappedPair t).card ≤ 2 := by
    unfold swappedPair
    exact (Finset.card_insert_le _ _).trans (by simp)
  simpa [distinct] using upper

private theorem incident_inter_card_le_one {n m : ℕ} (trace : AllowableHalfPeriod n m)
    (k : ℕ) {x y : Fin (n + 1)} (distinct : x ≠ y) :
    ((trace.incidentSteps x k) ∩ trace.incidentSteps y k).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro t ht u hu
  have pair (j : Fin m) (hj : j ∈ trace.incidentSteps x k ∩ trace.incidentSteps y k) :=
    swappedPair_eq_of_mem_of_mem trace j distinct
      (Finset.mem_filter.mp (Finset.mem_inter.mp hj).1).2.2
      (Finset.mem_filter.mp (Finset.mem_inter.mp hj).2).2.2
  exact trace.noRepeat ((pair t ht).trans (pair u hu).symm)

/-- Three distinct extreme labels meet at least `6k - 3` critical swaps.
Each has exactly `2k` incidences, and each pair can share one swap. -/
theorem three_extreme_incident_card {n m : ℕ} (trace : AllowableHalfPeriod n m)
    (k : ℕ) (hn : 0 < n) (valid : 2 * k < n + 1) {x y z : Fin (n + 1)}
    (hx : trace.Extreme x) (hy : trace.Extreme y) (hz : trace.Extreme z)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    6 * k - 3 ≤ ((trace.incidentSteps x k ∪ trace.incidentSteps y k) ∪
      trace.incidentSteps z k).card := by
  let A := trace.incidentSteps x k
  let B := trace.incidentSteps y k
  let C := trace.incidentSteps z k
  have a : A.card = 2 * k := extreme_incident_card trace x hx k hn valid
  have b : B.card = 2 * k := extreme_incident_card trace y hy k hn valid
  have c : C.card = 2 * k := extreme_incident_card trace z hz k hn valid
  have ab : (A ∩ B).card ≤ 1 := incident_inter_card_le_one trace k xy
  have ac : (A ∩ C).card ≤ 1 := incident_inter_card_le_one trace k xz
  have bc : (B ∩ C).card ≤ 1 := incident_inter_card_le_one trace k yz
  have third : ((A ∪ B) ∩ C).card ≤ 2 := by
    rw [Finset.union_inter_distrib_right]
    have bound := Finset.card_union_le (A ∩ C) (B ∩ C)
    omega
  have first := Finset.card_union_add_card_inter A B
  have second := Finset.card_union_add_card_inter (A ∪ B) C
  change _ ≤ ((A ∪ B) ∪ C).card
  omega

end AllowableHalfPeriod
end HalvingLines
