module

public import HalvingLinesLiberation

@[expose] public section


namespace HalvingLines

open AllowableHalfPeriod
open scoped BigOperators

set_option maxRecDepth 4000

/-- Gate index measured from the specified end. -/
def sideGate30 (trace : AllowableHalfPeriod30) (side : Bool) (t : Fin 435) : Fin 29 :=
  if side then (trace.gate t).rev else trace.gate t

theorem sidePosition_step (trace : AllowableHalfPeriod30) (side : Bool) (x : Fin 30) (t : Fin 435) :
    sidePosition trace side x t.succ = Equiv.swap (sideGate30 trace side t).castSucc
      (sideGate30 trace side t).succ (sidePosition trace side x t.castSucc) := by
  cases side
  · exact position_step trace x t
  · have h := position_step trace.mirror x t
    rw [mirror_position, mirror_position] at h
    exact h

theorem sidePos_near_label (trace : AllowableHalfPeriod30) (side : Bool) (x : Fin 30) (t : Fin 435)
    (h : sidePosition trace side x t.castSucc = (sideGate30 trace side t).castSucc) :
    x = swapEndpoint trace t side := by
  cases side
  · exact (trace.order t.castSucc).symm_apply_eq.mp h
  · change (trace.position x t.castSucc).rev = (trace.gate t).rev.castSucc at h
    rw [← Fin.rev_succ, Fin.rev_inj] at h
    exact (trace.order t.castSucc).symm_apply_eq.mp h

theorem sidePos_far_label (trace : AllowableHalfPeriod30) (side : Bool) (x : Fin 30) (t : Fin 435)
    (h : sidePosition trace side x t.castSucc = (sideGate30 trace side t).succ) :
    x = swapEndpoint trace t (!side) := by
  cases side
  · exact (trace.order t.castSucc).symm_apply_eq.mp h
  · change (trace.position x t.castSucc).rev = (trace.gate t).rev.succ at h
    rw [← Fin.rev_castSucc, Fin.rev_inj] at h
    exact (trace.order t.castSucc).symm_apply_eq.mp h

theorem exit_gate (trace : AllowableHalfPeriod30) (side : Bool) (x : Fin 30) (t : Fin 435)
    (level : ℕ) (before : (sidePosition trace side x t.castSucc).val < level)
    (after : level ≤ (sidePosition trace side x t.succ).val) :
    x = swapEndpoint trace t side ∧ (sideGate30 trace side t).val + 1 = level := by
  let p := sidePosition trace side x t.castSucc
  let g := sideGate30 trace side t
  have step := sidePosition_step trace side x t
  have moves : Equiv.swap g.castSucc g.succ p ≠ p := by
    intro same
    rw [step, same] at after
    exact (not_lt_of_ge after) before
  rcases Equiv.eq_or_eq_of_swap_apply_ne_self moves with near | far
  · have near' : sidePosition trace side x t.castSucc = g.castSucc := near
    rw [near'] at step before
    rw [Equiv.swap_apply_left] at step
    rw [step] at after
    refine ⟨sidePos_near_label trace side x t near, ?_⟩
    change g.val < level at before
    change level ≤ g.val + 1 at after
    omega
  · have far' : sidePosition trace side x t.castSucc = g.succ := far
    rw [far'] at step before
    rw [Equiv.swap_apply_right] at step
    rw [step] at after
    change g.val + 1 < level at before
    change level ≤ g.val at after
    omega

theorem entry_gate (trace : AllowableHalfPeriod30) (side : Bool) (x : Fin 30) (t : Fin 435)
    (level : ℕ) (before : level ≤ (sidePosition trace side x t.castSucc).val)
    (after : (sidePosition trace side x t.succ).val < level) :
    x = swapEndpoint trace t (!side) ∧ (sideGate30 trace side t).val + 1 = level := by
  let p := sidePosition trace side x t.castSucc
  let g := sideGate30 trace side t
  have step := sidePosition_step trace side x t
  have moves : Equiv.swap g.castSucc g.succ p ≠ p := by
    intro same
    rw [step, same] at after
    exact (not_lt_of_ge before) after
  rcases Equiv.eq_or_eq_of_swap_apply_ne_self moves with near | far
  · have near' : sidePosition trace side x t.castSucc = g.castSucc := near
    rw [near'] at step before
    rw [Equiv.swap_apply_left] at step
    rw [step] at after
    change level ≤ g.val at before
    change g.val + 1 < level at after
    omega
  · have far' : sidePosition trace side x t.castSucc = g.succ := far
    rw [far'] at step before
    rw [Equiv.swap_apply_right] at step
    rw [step] at after
    refine ⟨sidePos_far_label trace side x t far, ?_⟩
    change level ≤ g.val + 1 at before
    change g.val < level at after
    omega

abbrev DiscoveryIndex30 :=
  {ij : Fin 10 × Fin 10 // 9 - ij.1.val ≤ ij.2.val} × Bool

def DiscoveryIndex30.labelRank (d : DiscoveryIndex30) : Fin 10 := d.1.val.1
def DiscoveryIndex30.gateRank (d : DiscoveryIndex30) : Fin 10 := d.1.val.2
def DiscoveryIndex30.entry (d : DiscoveryIndex30) : Bool := d.2

def DiscoveryIndex30.targetSide (d : DiscoveryIndex30) (side : Bool) : Bool :=
  if d.entry then !side else side

structure Discovery30 (trace : AllowableHalfPeriod30) (side : Bool) (d : DiscoveryIndex30) where
  time : Fin 435
  endpoint : outerLabel30 trace side d.labelRank = swapEndpoint trace time side
  level : (sideGate30 trace (d.targetSide side) time).val = d.gateRank.val
  history : ∀ j ≤ time.castSucc,
    if d.entry then d.gateRank.val + 1 ≤
      (sidePosition trace (d.targetSide side) (outerLabel30 trace side d.labelRank) j).val
    else (sidePosition trace (d.targetSide side) (outerLabel30 trace side d.labelRank) j).val <
      d.gateRank.val + 1
  crosses : if d.entry then
    (sidePosition trace (d.targetSide side) (outerLabel30 trace side d.labelRank) time.succ).val <
      d.gateRank.val + 1
    else d.gateRank.val + 1 ≤
      (sidePosition trace (d.targetSide side) (outerLabel30 trace side d.labelRank) time.succ).val

theorem exists_discovery30 (trace : AllowableHalfPeriod30) (side : Bool) (d : DiscoveryIndex30) :
    Nonempty (Discovery30 trace side d) := by
  let x := outerLabel30 trace side d.labelRank
  let q := d.gateRank.val + 1
  have start : (sidePosition trace side x 0).val < q := by
    have h : 9 - d.labelRank.val ≤ d.gateRank.val := d.1.property
    change (sidePosition trace side (outerLabel30 trace side d.labelRank) 0).val < d.gateRank.val + 1
    rw [outerLabel_sidePosition]
    omega
  have finish : q ≤ (sidePosition trace side x (Fin.last 435)).val := by
    rw [sidePosition_final, Fin.val_rev]
    change d.gateRank.val + 1 ≤ 30 - ((sidePosition trace side (outerLabel30 trace side d.labelRank) 0).val + 1)
    rw [outerLabel_sidePosition]
    have := d.gateRank.isLt
    omega
  by_cases entry : d.entry = true
  · let other := !side
    have revSide (j : Fin 436) : sidePosition trace other x j = (sidePosition trace side x j).rev := by
      cases side <;> simp [sidePosition, other]
    have atStart : ¬ (sidePosition trace other x 0).val < q := by
      rw [revSide, Fin.val_rev]
      have := d.gateRank.isLt
      have : q ≤ 10 := by dsimp [q]; omega
      omega
    have atFinish : (sidePosition trace other x (Fin.last 435)).val < q := by
      rw [revSide, sidePosition_final, Fin.rev_rev]
      exact start
    obtain ⟨t, prior, enters⟩ :=
      exists_first_transition30 (fun j => (sidePosition trace other x j).val < q) atStart atFinish
    obtain ⟨endpoint, gate⟩ := entry_gate trace other x t q (Nat.le_of_not_gt (prior _ le_rfl)) enters
    have side' : (!other) = side := Bool.not_not _
    refine ⟨{
      time := t
      endpoint := by rw [side'] at endpoint; exact endpoint
      level := ?_
      history := ?_
      crosses := ?_ }⟩
    · simp only [DiscoveryIndex30.targetSide, entry, ↓reduceIte]
      change (sideGate30 trace other t).val + 1 = d.gateRank.val + 1 at gate
      exact Nat.add_right_cancel gate
    · intro j hj
      simp only [entry, ↓reduceIte, DiscoveryIndex30.targetSide]
      exact Nat.le_of_not_gt (prior j hj)
    · simpa only [entry, ↓reduceIte, DiscoveryIndex30.targetSide] using enters
  · obtain ⟨t, prior, exits⟩ := exists_first_transition30 (fun j => q ≤ (sidePosition trace side x j).val)
      (not_le_of_gt start) finish
    obtain ⟨endpoint, gate⟩ := exit_gate trace side x t q (Nat.lt_of_not_ge (prior _ le_rfl)) exits
    refine ⟨{
      time := t
      endpoint := endpoint
      level := ?_
      history := ?_
      crosses := ?_ }⟩
    · simp only [DiscoveryIndex30.targetSide, entry, Bool.false_eq_true, ↓reduceIte]
      change (sideGate30 trace side t).val + 1 = d.gateRank.val + 1 at gate
      exact Nat.add_right_cancel gate
    · intro j hj
      simp only [entry, Bool.false_eq_true, ↓reduceIte, DiscoveryIndex30.targetSide]
      exact Nat.lt_of_not_ge (prior j hj)
    · simpa only [entry, Bool.false_eq_true, ↓reduceIte, DiscoveryIndex30.targetSide] using exits

noncomputable def discovery30 (trace : AllowableHalfPeriod30) (side : Bool) (d : DiscoveryIndex30) :
    Discovery30 trace side d := Classical.choice (exists_discovery30 trace side d)

theorem outerLabel_injective (trace : AllowableHalfPeriod30) (side : Bool) :
    Function.Injective (outerLabel30 trace side) := by
  intro i j eq
  have r := congrArg (fun x => (sidePosition trace side x 0).val) eq
  rw [outerLabel_sidePosition, outerLabel_sidePosition] at r
  apply Fin.ext
  have := i.isLt
  have := j.isLt
  omega

theorem discovery_time_injective (trace : AllowableHalfPeriod30) (side : Bool) :
    Function.Injective (fun d : DiscoveryIndex30 => (discovery30 trace side d).time) := by
  intro d e same
  change (discovery30 trace side d).time = (discovery30 trace side e).time at same
  have labels : d.labelRank = e.labelRank := by
    apply outerLabel_injective trace side
    exact (discovery30 trace side d).endpoint.trans (by rw [same]; exact (discovery30 trace side e).endpoint.symm)
  have dLevel := (discovery30 trace side d).level
  have eLevel := (discovery30 trace side e).level
  rw [same] at dLevel
  have entryEq : d.entry = e.entry := by
    by_contra! different
    have opposite : d.targetSide side ≠ e.targetSide side := by
      cases side <;> cases h₁ : d.entry <;> cases h₂ : e.entry <;>
        simp_all [DiscoveryIndex30.targetSide]
    have smallD := d.gateRank.isLt
    have smallE := e.gateRank.isLt
    have bound := (trace.gate (discovery30 trace side e).time).isLt
    cases hd : d.targetSide side <;> cases he : e.targetSide side <;>
      simp_all [sideGate30, Fin.val_rev] <;> omega
  have gateEq : d.gateRank = e.gateRank := by
    apply Fin.ext
    have eq : d.targetSide side = e.targetSide side := by simp [DiscoveryIndex30.targetSide, entryEq]
    rw [eq] at dLevel
    exact dLevel.symm.trans eLevel
  apply Prod.ext
  · apply Subtype.ext
    exact Prod.ext labels gateEq
  · exact entryEq

noncomputable def discoverySteps30 (trace : AllowableHalfPeriod30) (side : Bool) : Finset (Fin 435) :=
  Finset.univ.image fun d : DiscoveryIndex30 => (discovery30 trace side d).time

/-- Each initial outer block contributes 110 distinct compulsory first crossings. -/
theorem discoverySteps_card110 (trace : AllowableHalfPeriod30) (side : Bool) :
    (discoverySteps30 trace side).card = 110 := by
  rw [discoverySteps30, Finset.card_image_of_injective _ (discovery_time_injective trace side), Finset.card_univ]
  decide +kernel

theorem discovery_is_critical (trace : AllowableHalfPeriod30) (side : Bool) (d : DiscoveryIndex30) :
    gateSmallerSide (trace.gate (discovery30 trace side d).time) < 10 := by
  have level := (discovery30 trace side d).level
  have h := d.gateRank.isLt
  cases hside : d.targetSide side
  · have small : (trace.gate (discovery30 trace side d).time).val < 10 := by
      simp only [sideGate30, hside, Bool.false_eq_true, ↓reduceIte] at level
      rwa [level]
    exact (min_le_left _ _).trans_lt small
  · have bound := (trace.gate (discovery30 trace side d).time).isLt
    simp only [sideGate30, hside, ↓reduceIte, Fin.val_rev] at level
    unfold gateSmallerSide
    have small : 28 - (trace.gate (discovery30 trace side d).time).val < 10 := by omega
    exact (min_le_right _ _).trans_lt small

theorem matching_discovery_opposite_entry (trace : AllowableHalfPeriod30) (side : Bool)
    (d e : DiscoveryIndex30)
    (same : (discovery30 trace side d).time = (discovery30 trace (!side) e).time) : e.entry = !d.entry := by
  have ld := (discovery30 trace side d).level
  have le := (discovery30 trace (!side) e).level
  rw [same] at ld
  have bd := d.gateRank.isLt
  have be := e.gateRank.isLt
  have g := (trace.gate (discovery30 trace (!side) e).time).isLt
  cases side <;> cases hd : d.entry <;> cases he : e.entry <;>
    simp_all [DiscoveryIndex30.targetSide, sideGate30, Fin.val_rev] <;> omega

theorem liberation_before_entry {trace : AllowableHalfPeriod30} (lib : Liberation30 trace)
    (side : Bool) (d : DiscoveryIndex30) (entry : d.entry = true) :
    lib.time side d.labelRank < (discovery30 trace side d).time := by
  let D := discovery30 trace side d
  by_contra! late
  have h := lib.confined side d.labelRank D.time.castSucc
    (show D.time.castSucc ≤ (lib.time side d.labelRank).castSucc from late)
  have atEnd := D.endpoint
  have level := D.level
  have small := d.gateRank.isLt
  have bound := (trace.gate D.time).isLt
  cases side
  · change (sidePosition trace false (outerLabel30 trace false d.labelRank) D.time.castSucc).val < 10 at h
    rw [atEnd] at h
    simp only [sidePosition, Bool.false_eq_true, ↓reduceIte, swapEndpoint, position,
      Equiv.symm_apply_apply, Fin.val_castSucc] at h
    simp only [DiscoveryIndex30.targetSide, entry, ↓reduceIte, Bool.not_false, sideGate30, Fin.val_rev] at level
    omega
  · change (sidePosition trace true (outerLabel30 trace true d.labelRank) D.time.castSucc).val < 10 at h
    rw [atEnd] at h
    simp only [sidePosition, ↓reduceIte, swapEndpoint, position, Equiv.symm_apply_apply,
      Fin.rev_succ, Fin.val_castSucc, Fin.val_rev] at h
    simp only [DiscoveryIndex30.targetSide, entry, ↓reduceIte, Bool.not_true, sideGate30, Bool.false_eq_true] at level
    omega

theorem exit_before_liberation {trace : AllowableHalfPeriod30} (lib : Liberation30 trace)
    (side : Bool) (d : DiscoveryIndex30) (exit : d.entry = false) :
    (discovery30 trace side d).time ≤ lib.time side d.labelRank := by
  let D := discovery30 trace side d
  by_contra! early
  have le : (lib.time side d.labelRank).succ ≤ D.time.castSucc := Nat.succ_le_of_lt early
  have prior := D.history _ le
  simp only [DiscoveryIndex30.targetSide, exit, Bool.false_eq_true, ↓reduceIte] at prior
  have free := lib.free side d.labelRank
  have := d.gateRank.isLt
  omega

noncomputable def doubleCredit30 (trace : AllowableHalfPeriod30) (side : Bool) (i : Fin 10) :
    Finset DiscoveryIndex30 :=
  Finset.univ.filter fun d => d.labelRank = i ∧ d.entry = true ∧
    (discovery30 trace side d).time ∈ discoverySteps30 trace (!side)

private theorem credit_card_gate_cap (trace : AllowableHalfPeriod30) (side : Bool) (i : Fin 10) :
    (doubleCredit30 trace side i).card ≤ i.val + 1 := by
  let gates := (Finset.univ : Finset (Fin 10)).filter fun j => 9 - i.val ≤ j.val
  have size : ∀ i : Fin 10, ((Finset.univ : Finset (Fin 10)).filter fun j => 9 - i.val ≤ j.val).card = i.val + 1 := by
    decide +kernel
  rw [← size i]
  apply Finset.card_le_card_of_injOn DiscoveryIndex30.gateRank
  · intro d hd
    obtain ⟨rank, _, _⟩ := (Finset.mem_filter.mp hd).2
    have inGate : 9 - d.labelRank.val ≤ d.gateRank.val := d.1.property
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rank ▸ inGate⟩
  · intro d hd e he eq
    obtain ⟨rd, ed, _⟩ := (Finset.mem_filter.mp hd).2
    obtain ⟨re, ee, _⟩ := (Finset.mem_filter.mp he).2
    apply Prod.ext
    · apply Subtype.ext
      exact Prod.ext (rd.trans re.symm) eq
    · exact ed.trans ee.symm

private theorem credit_card_partner_cap (trace : AllowableHalfPeriod30) (lib : Liberation30 trace)
    (side : Bool) (i : Fin 10) : (doubleCredit30 trace side i).card ≤
      ((Finset.univ : Finset (Fin 10)).filter fun j => lib.time side i < lib.time (!side) j).card := by
  classical
  let row := doubleCredit30 trace side i
  have existsPartner (d : DiscoveryIndex30) (hd : d ∈ row) :
      ∃ e : DiscoveryIndex30, (discovery30 trace (!side) e).time = (discovery30 trace side d).time := by
    have hit := (Finset.mem_filter.mp hd).2.2.2
    obtain ⟨e, _, eq⟩ := Finset.mem_image.mp hit
    exact ⟨e, eq⟩
  let partner (d : DiscoveryIndex30) := if h : d ∈ row then Classical.choose (existsPartner d h) else d
  have same (d : DiscoveryIndex30) (hd : d ∈ row) :
      (discovery30 trace (!side) (partner d)).time = (discovery30 trace side d).time := by
    dsimp only [partner]
    rw [dite_eq_left hd]
    exact Classical.choose_spec (existsPartner d hd)
  apply Finset.card_le_card_of_injOn (fun d => (partner d).labelRank)
  · intro d hd
    change d ∈ row at hd
    have sameTime := same d hd
    have left := (Finset.mem_filter.mp hd).2
    have exit := matching_discovery_opposite_entry trace side d (partner d) sameTime.symm
    rw [left.2.1, Bool.not_true] at exit
    have first := liberation_before_entry lib side d left.2.1
    have last := exit_before_liberation lib (!side) (partner d) exit
    rw [left.1, ← sameTime] at first
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, first.trans_le last⟩
  · intro d hd e he eq
    change d ∈ row at hd
    change e ∈ row at he
    change (partner d).labelRank = (partner e).labelRank at eq
    have rd := (Finset.mem_filter.mp hd).2.1
    have re := (Finset.mem_filter.mp he).2.1
    have endpointD := (discovery30 trace side d).endpoint
    have endpointE := (discovery30 trace side e).endpoint
    have partnerD := (discovery30 trace (!side) (partner d)).endpoint
    have partnerE := (discovery30 trace (!side) (partner e)).endpoint
    rw [rd] at endpointD
    rw [re] at endpointE
    rw [same d hd] at partnerD
    rw [same e he, ← eq] at partnerE
    have h₁ := endpointD.symm.trans endpointE
    have h₂ := partnerD.symm.trans partnerE
    apply discovery_time_injective trace side
    apply trace.noRepeat
    change ({swapEndpoint trace (discovery30 trace side d).time false,
      swapEndpoint trace (discovery30 trace side d).time true} : Finset (Fin 30)) =
      {swapEndpoint trace (discovery30 trace side e).time false,
        swapEndpoint trace (discovery30 trace side e).time true}
    cases side <;> simp only [Bool.not_false, Bool.not_true] at h₂ <;> rw [h₁, h₂]

theorem doubleCredit_card_le_capacity (trace : AllowableHalfPeriod30) (lib : Liberation30 trace)
    (side : Bool) (i : Fin 10) : (doubleCredit30 trace side i).card ≤
      liberationCapacity (lib.time side) (lib.time (!side)) i :=
  le_min (credit_card_gate_cap trace side i) (credit_card_partner_cap trace lib side i)

noncomputable def doubleDiscoverySteps30 (trace : AllowableHalfPeriod30) : Finset (Fin 435) :=
  discoverySteps30 trace false ∩ discoverySteps30 trace true

private theorem doubleDiscovery_card_le_credit (trace : AllowableHalfPeriod30) :
    (doubleDiscoverySteps30 trace).card ≤
      (∑ i : Fin 10, (doubleCredit30 trace false i).card) + ∑ i : Fin 10, (doubleCredit30 trace true i).card := by
  classical
  let credited (side : Bool) (i : Fin 10) :=
    (doubleCredit30 trace side i).image fun d => (discovery30 trace side d).time
  let cover (side : Bool) := (Finset.univ : Finset (Fin 10)).biUnion (credited side)
  have covered : doubleDiscoverySteps30 trace ⊆ cover false ∪ cover true := by
    intro t ht
    obtain ⟨ha, hc⟩ := Finset.mem_inter.mp ht
    obtain ⟨d, _, dt⟩ := Finset.mem_image.mp ha
    obtain ⟨e, _, et⟩ := Finset.mem_image.mp hc
    have eEntry := matching_discovery_opposite_entry trace false d e (dt.trans et.symm)
    by_cases entry : d.entry = true
    · apply Finset.mem_union_left
      exact Finset.mem_biUnion.mpr ⟨d.labelRank, Finset.mem_univ _,
        Finset.mem_image.mpr ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, entry, dt ▸ hc⟩, dt⟩⟩
    · have dExit : d.entry = false := Bool.eq_false_of_not_eq_true entry
      rw [dExit, Bool.not_false] at eEntry
      apply Finset.mem_union_right
      exact Finset.mem_biUnion.mpr ⟨e.labelRank, Finset.mem_univ _,
        Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, eEntry, et ▸ ha⟩, et⟩⟩
  have bound (side : Bool) : (cover side).card ≤ ∑ i : Fin 10, (doubleCredit30 trace side i).card := by
    apply (Finset.card_biUnion_le).trans
    apply Finset.sum_le_sum
    intro i _
    exact Finset.card_image_le
  exact (Finset.card_le_card covered).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add (bound false) (bound true)))

theorem doubleDiscovery_card_le55 (trace : AllowableHalfPeriod30) (unconfined : ∀ t, ¬ ConfinedSwap30 trace t) :
    (doubleDiscoverySteps30 trace).card ≤ 55 := by
  obtain ⟨lib⟩ := exists_liberation30 trace
  have capacity := liberation_capacity_sum (lib.time false) (lib.time true)
    (lib.increasing unconfined false).monotone (lib.increasing unconfined true).monotone lib.separate
  have left : (∑ i : Fin 10, (doubleCredit30 trace false i).card) ≤
      ∑ i, liberationCapacity (lib.time false) (lib.time true) i :=
    Finset.sum_le_sum (fun i _ => doubleCredit_card_le_capacity trace lib false i)
  have right : (∑ i : Fin 10, (doubleCredit30 trace true i).card) ≤
      ∑ i, liberationCapacity (lib.time true) (lib.time false) i :=
    Finset.sum_le_sum (fun i _ => doubleCredit_card_le_capacity trace lib true i)
  exact (doubleDiscovery_card_le_credit trace).trans ((Nat.add_le_add left right).trans_eq capacity)

/-- Equality at level 10 forces every critical swap to be a discovery, and
forces exactly 55 double discoveries. -/
theorem critical10_discovery_saturation (trace : AllowableHalfPeriod30)
    (unconfined : ∀ t, ¬ ConfinedSwap30 trace t) (tight : criticalGateCount trace 10 = 165) :
    discoverySteps30 trace false ∪ discoverySteps30 trace true =
        (Finset.univ.filter fun t => gateSmallerSide (trace.gate t) < 10) ∧
      (doubleDiscoverySteps30 trace).card = 55 := by
  let L := discoverySteps30 trace false
  let R := discoverySteps30 trace true
  let all := Finset.univ.filter fun t : Fin 435 => gateSmallerSide (trace.gate t) < 10
  have left : L.card = 110 := discoverySteps_card110 trace false
  have right : R.card = 110 := discoverySteps_card110 trace true
  have cardAll : all.card = 165 := tight
  have double : (L ∩ R).card ≤ 55 := doubleDiscovery_card_le55 trace unconfined
  have union := Finset.card_union_add_card_inter L R
  have subset : L ∪ R ⊆ all := by
    intro j hj
    have hit (side : Bool) (h : j ∈ discoverySteps30 trace side) : j ∈ all := by
      obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, discovery_is_critical trace side d⟩
    rcases Finset.mem_union.mp hj with h | h
    · exact hit false h
    · exact hit true h
  have size := Finset.card_le_card subset
  have eq : L ∪ R = all := Finset.eq_of_subset_of_card_le subset (by omega)
  change L ∪ R = all ∧ (L ∩ R).card = 55
  exact ⟨eq, by omega⟩

theorem doubleCredit_saturates (trace : AllowableHalfPeriod30) (lib : Liberation30 trace)
    (unconfined : ∀ t, ¬ ConfinedSwap30 trace t) (tight : criticalGateCount trace 10 = 165)
    (side : Bool) (i : Fin 10) : (doubleCredit30 trace side i).card =
      liberationCapacity (lib.time side) (lib.time (!side)) i := by
  have capFalse := fun i : Fin 10 => doubleCredit_card_le_capacity trace lib false i
  have capTrue := fun i : Fin 10 => doubleCredit_card_le_capacity trace lib true i
  have totalFalse := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 10))) (fun i _ => capFalse i)
  have totalTrue := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 10))) (fun i _ => capTrue i)
  simp only [Bool.not_false, Bool.not_true] at totalFalse totalTrue
  have capacity := liberation_capacity_sum (lib.time false) (lib.time true)
    (lib.increasing unconfined false).monotone (lib.increasing unconfined true).monotone lib.separate
  have savings := doubleDiscovery_card_le_credit trace
  rw [(critical10_discovery_saturation trace unconfined tight).2] at savings
  have eqFalse : (∑ i : Fin 10, (doubleCredit30 trace false i).card) =
      ∑ i : Fin 10, liberationCapacity (lib.time false) (lib.time true) i := by omega
  have eqTrue : (∑ i : Fin 10, (doubleCredit30 trace true i).card) =
      ∑ i : Fin 10, liberationCapacity (lib.time true) (lib.time false) i := by omega
  cases side
  · exact (Finset.sum_eq_sum_iff_of_le (fun i _ => capFalse i)).mp eqFalse i (Finset.mem_univ _)
  · exact (Finset.sum_eq_sum_iff_of_le (fun i _ => capTrue i)).mp eqTrue i (Finset.mem_univ _)

/-- At the level-10 minimum, every critical swap is accounted for and each
entering label attains its individual savings capacity. -/
structure PerfectOuterSchedule30 (trace : AllowableHalfPeriod30) where
  liberation : Liberation30 trace
  unconfined (t : Fin 435) : ¬ ConfinedSwap30 trace t
  critical_eq : discoverySteps30 trace false ∪ discoverySteps30 trace true =
    (Finset.univ.filter fun t => gateSmallerSide (trace.gate t) < 10)
  savings_eq (side : Bool) (i : Fin 10) : (doubleCredit30 trace side i).card =
    liberationCapacity (liberation.time side) (liberation.time (!side)) i

theorem exists_perfectOuterSchedule30 (trace : AllowableHalfPeriod30) (tight : criticalGateCount trace 10 = 165) :
    ∃ normalized : AllowableHalfPeriod30,
      (∀ k ≥ 10, criticalGateCount trace k = criticalGateCount normalized k) ∧
      Nonempty (PerfectOuterSchedule30 normalized) := by
  obtain ⟨normalized, preserves, unconfined⟩ := exists_unconfined_halfPeriod30 trace
  have minimum : criticalGateCount normalized 10 = 165 := (preserves 10 le_rfl).trans tight
  obtain ⟨lib⟩ := exists_liberation30 normalized
  exact ⟨normalized, fun k hk => (preserves k hk).symm, ⟨{
    liberation := lib
    unconfined := unconfined
    critical_eq := (critical10_discovery_saturation normalized unconfined minimum).1
    savings_eq := doubleCredit_saturates normalized lib unconfined minimum }⟩⟩

private theorem separated_entry_is_double (trace : AllowableHalfPeriod30)
    (perfect : PerfectOuterSchedule30 trace) (side : Bool)
    (separated : ∀ i j, perfect.liberation.time side i < perfect.liberation.time (!side) j)
    (d : DiscoveryIndex30) (entry : d.entry = true) :
    (discovery30 trace side d).time ∈ discoverySteps30 trace (!side) := by
  classical
  let i := d.labelRank
  let all := (Finset.univ : Finset DiscoveryIndex30).filter fun e => e.labelRank = i ∧ e.entry = true
  have full : (∀ j : Fin 10, perfect.liberation.time side i < perfect.liberation.time (!side) j) :=
    separated i
  have cap : liberationCapacity (perfect.liberation.time side) (perfect.liberation.time (!side)) i =
      i.val + 1 := by
    simp [liberationCapacity, full]
  have allCard : ∀ i : Fin 10,
      ((Finset.univ : Finset DiscoveryIndex30).filter fun e => e.labelRank = i ∧ e.entry = true).card =
        i.val + 1 := by decide +kernel
  have sub : doubleCredit30 trace side i ⊆ all := by
    intro e he
    have h := (Finset.mem_filter.mp he).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1, h.2.1⟩
  have eq : doubleCredit30 trace side i = all := Finset.eq_of_subset_of_card_le sub (by
    rw [perfect.savings_eq side i, cap]
    exact (allCard i).le)
  have mem : d ∈ all := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, entry⟩
  rw [← eq] at mem
  exact (Finset.mem_filter.mp mem).2.2.2

noncomputable def directionalDiscoverySteps30 (trace : AllowableHalfPeriod30) (side entry : Bool) :
    Finset (Fin 435) :=
  (Finset.univ.filter fun d : DiscoveryIndex30 => d.entry = entry).image
    (fun d => (discovery30 trace side d).time)

theorem directionalDiscoverySteps_card55 (trace : AllowableHalfPeriod30) (side entry : Bool) :
    (directionalDiscoverySteps30 trace side entry).card = 55 := by
  rw [directionalDiscoverySteps30, Finset.card_image_of_injective _ (discovery_time_injective trace side)]
  cases entry <;> decide +kernel

private theorem separated_discovery_steps_match (trace : AllowableHalfPeriod30)
    (perfect : PerfectOuterSchedule30 trace) (side : Bool)
    (separated : ∀ i j, perfect.liberation.time side i < perfect.liberation.time (!side) j) :
    directionalDiscoverySteps30 trace side true = directionalDiscoverySteps30 trace (!side) false := by
  apply Finset.eq_of_subset_of_card_le
  · intro t ht
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp ht
    have enter := (Finset.mem_filter.mp hd).2
    obtain ⟨e, _, same⟩ := Finset.mem_image.mp (separated_entry_is_double trace perfect side separated d enter)
    have exit := matching_discovery_opposite_entry trace side d e same.symm
    rw [enter] at exit
    exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, exit⟩, same⟩
  · rw [directionalDiscoverySteps_card55, directionalDiscoverySteps_card55]

theorem discovery_target_of_sideGate_lt (trace : AllowableHalfPeriod30) (side : Bool)
    (d : DiscoveryIndex30) (zone : Bool) (t : Fin 435)
    (time : (discovery30 trace side d).time = t) (gate : (sideGate30 trace zone t).val < 10) :
    d.targetSide side = zone := by
  have level := (discovery30 trace side d).level
  rw [time] at level
  have small := d.gateRank.isLt
  have bound := (trace.gate t).isLt
  cases h : d.targetSide side <;> cases zone <;> simp_all [sideGate30, Fin.val_rev] <;> omega

/-- If every label on one side is released before any on the other, every
critical swap in the later side is a double discovery. The late label
moves toward the center and the early label moves into the outer zone. -/
theorem separated_late_zone_swaps (trace : AllowableHalfPeriod30)
    (perfect : PerfectOuterSchedule30 trace) (early : Bool)
    (separated : ∀ i j, perfect.liberation.time early i < perfect.liberation.time (!early) j)
    (t : Fin 435) (zone : (sideGate30 trace (!early) t).val < 10) :
    ∃ d e : DiscoveryIndex30, d.entry = true ∧ e.entry = false ∧
      (discovery30 trace early d).time = t ∧ (discovery30 trace (!early) e).time = t := by
  have depth : gateSmallerSide (trace.gate t) < 10 := by
    cases early
    · have h := lt_of_le_of_lt (min_le_right (trace.gate t).val (28 - (trace.gate t).val))
          (show 28 - (trace.gate t).val < 10 by simpa [sideGate30, Fin.val_rev] using zone)
      exact h
    · exact lt_of_le_of_lt (min_le_left _ _) zone
  have crit : t ∈ discoverySteps30 trace false ∪ discoverySteps30 trace true := by
    rw [perfect.critical_eq]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, depth⟩
  have someDiscovery : t ∈ discoverySteps30 trace early ∨ t ∈ discoverySteps30 trace (!early) := by
    cases early
    · exact Finset.mem_union.mp crit
    · exact (Finset.mem_union.mp crit).symm
  have matchSteps := separated_discovery_steps_match trace perfect early separated
  have both : t ∈ directionalDiscoverySteps30 trace early true ∧
      t ∈ directionalDiscoverySteps30 trace (!early) false := by
    rcases someDiscovery with earlyHit | lateHit
    · obtain ⟨d, _, time⟩ := Finset.mem_image.mp earlyHit
      have dest := discovery_target_of_sideGate_lt trace early d (!early) t time zone
      have enters : d.entry = true := by cases early <;> cases h : d.entry <;>
        simp_all [DiscoveryIndex30.targetSide]
      have enter : t ∈ directionalDiscoverySteps30 trace early true :=
        Finset.mem_image.mpr ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, enters⟩, time⟩
      exact ⟨enter, matchSteps ▸ enter⟩
    · obtain ⟨d, _, time⟩ := Finset.mem_image.mp lateHit
      have dest := discovery_target_of_sideGate_lt trace (!early) d (!early) t time zone
      have exits : d.entry = false := by cases early <;> cases h : d.entry <;>
        simp_all [DiscoveryIndex30.targetSide]
      have exit : t ∈ directionalDiscoverySteps30 trace (!early) false :=
        Finset.mem_image.mpr ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, exits⟩, time⟩
      exact ⟨matchSteps.symm ▸ exit, exit⟩
  obtain ⟨d, hd, dt⟩ := Finset.mem_image.mp both.1
  obtain ⟨e, he, et⟩ := Finset.mem_image.mp both.2
  exact ⟨d, e, (Finset.mem_filter.mp hd).2, (Finset.mem_filter.mp he).2, dt, et⟩

theorem sidePosition_other_value (trace : AllowableHalfPeriod30) (side : Bool)
    (x : Fin 30) (j : Fin 436) :
    (sidePosition trace (!side) x j).val = 29 - (sidePosition trace side x j).val := by
  cases side
  · simp [sidePosition, Fin.val_rev]
  · have h := (trace.position x j).isLt
    simp only [Bool.not_true, sidePosition, Bool.false_eq_true, ↓reduceIte, Fin.val_rev]
    omega

private theorem separated_early_zone_after (trace : AllowableHalfPeriod30)
    (perfect : PerfectOuterSchedule30 trace) (early : Bool)
    (t : Fin 435) (zone : (sideGate30 trace early t).val < 10)
    (after : perfect.liberation.time early 9 < t) :
    ∃ d : DiscoveryIndex30, d.entry = true ∧ (discovery30 trace (!early) d).time = t := by
  have depth : gateSmallerSide (trace.gate t) < 10 := by
    cases early
    · exact lt_of_le_of_lt (min_le_left _ _) zone
    · have h := lt_of_le_of_lt (min_le_right (trace.gate t).val (28 - (trace.gate t).val))
          (show 28 - (trace.gate t).val < 10 by simpa [sideGate30, Fin.val_rev] using zone)
      exact h
  have crit : t ∈ discoverySteps30 trace false ∪ discoverySteps30 trace true := by
    rw [perfect.critical_eq]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, depth⟩
  have someDiscovery : t ∈ discoverySteps30 trace early ∨ t ∈ discoverySteps30 trace (!early) := by
    cases early
    · exact Finset.mem_union.mp crit
    · exact (Finset.mem_union.mp crit).symm
  rcases someDiscovery with earlyHit | lateHit
  · obtain ⟨d, _, time⟩ := Finset.mem_image.mp earlyHit
    have dest := discovery_target_of_sideGate_lt trace early d early t time zone
    have exits : d.entry = false := by cases early <;> cases h : d.entry <;>
      simp_all [DiscoveryIndex30.targetSide]
    have before := exit_before_liberation perfect.liberation early d exits
    have last := (perfect.liberation.increasing perfect.unconfined early).monotone
      (show d.labelRank ≤ (9 : Fin 10) from Nat.le_of_lt_succ d.labelRank.isLt)
    rw [time] at before
    exact (not_lt_of_ge (before.trans last) after).elim
  · obtain ⟨d, _, time⟩ := Finset.mem_image.mp lateHit
    have dest := discovery_target_of_sideGate_lt trace (!early) d early t time zone
    have enters : d.entry = true := by cases early <;> cases h : d.entry <;>
      simp_all [DiscoveryIndex30.targetSide]
    exact ⟨d, enters, time⟩

private theorem separated_late_entry_history (trace : AllowableHalfPeriod30)
    (perfect : PerfectOuterSchedule30 trace) (early : Bool)
    (separated : ∀ i j, perfect.liberation.time early i < perfect.liberation.time (!early) j)
    (i : Fin 10) (t : Fin 435) (level : ℕ) (outer : level ≤ 10)
    (before : level ≤ (sidePosition trace early (outerLabel30 trace (!early) i) t.castSucc).val)
    (after : (sidePosition trace early (outerLabel30 trace (!early) i) t.succ).val < level) :
    (∀ j ≤ t.castSucc, level ≤ (sidePosition trace early (outerLabel30 trace (!early) i) j).val) ∧
      (sidePosition trace early (outerLabel30 trace (!early) i) (Fin.last 435)).val < level := by
  let x := outerLabel30 trace (!early) i
  have afterReleases : perfect.liberation.time early 9 < t := by
    by_contra! no
    have le : t.succ ≤ (perfect.liberation.time (!early) i).castSucc :=
      Nat.succ_le_of_lt (no.trans_lt (separated 9 i))
    have confined := perfect.liberation.confined (!early) i t.succ le
    rw [sidePosition_other_value] at confined
    have bound := (sidePosition trace early x t.succ).isLt
    change 29 - (sidePosition trace early x t.succ).val < 10 at confined
    change (sidePosition trace early x t.succ).val < level at after
    omega
  obtain ⟨endpoint, gate⟩ := entry_gate trace early x t level before after
  obtain ⟨d, enters, time⟩ := separated_early_zone_after trace perfect early t (by omega) afterReleases
  have h := (discovery30 trace (!early) d).endpoint
  rw [time] at h
  have rank : d.labelRank = i :=
    outerLabel_injective trace (!early) (h.trans endpoint.symm)
  have dest : d.targetSide (!early) = early := by simp [DiscoveryIndex30.targetSide, enters]
  have gateRank := (discovery30 trace (!early) d).level
  rw [time, dest] at gateRank
  constructor
  · intro j hj
    have h := (discovery30 trace (!early) d).history j (time.symm ▸ hj)
    simp only [enters, ↓reduceIte, dest, rank] at h
    omega
  · have final : (sidePosition trace early x (Fin.last 435)).val = 9 - i.val := by
      rw [sidePosition_final, Fin.val_rev]
      have initial := sidePosition_other_value trace (!early) x 0
      rw [Bool.not_not, outerLabel_sidePosition] at initial
      omega
    have compulsory := d.1.property
    change 9 - d.labelRank.val ≤ d.gateRank.val at compulsory
    rw [rank] at compulsory
    change (sidePosition trace early x (Fin.last 435)).val < level
    omega

/-- Once an initially late label enters an outer gate on the early side
it stays on the outer side of that gate. -/
theorem separated_late_label_stays (trace : AllowableHalfPeriod30)
    (perfect : PerfectOuterSchedule30 trace) (early : Bool)
    (separated : ∀ i j, perfect.liberation.time early i < perfect.liberation.time (!early) j)
    (i : Fin 10) (level : ℕ) (outer : level ≤ 10) (s u : Fin 436) (order : s ≤ u)
    (inside : (sidePosition trace early (outerLabel30 trace (!early) i) s).val < level) :
    (sidePosition trace early (outerLabel30 trace (!early) i) u).val < level := by
  let x := outerLabel30 trace (!early) i
  let P (j : Fin 436) := (sidePosition trace early x j).val < level
  have start : ¬ P 0 := by
    have pos := sidePosition_other_value trace (!early) x 0
    rw [Bool.not_not, outerLabel_sidePosition] at pos
    dsimp [P]
    omega
  have final : P (Fin.last 435) := by
    have init : s ≠ 0 := fun eq => start (eq ▸ inside)
    let R (j : Fin 436) := P j ∨ s ≤ j
    obtain ⟨v, vprior, vafter⟩ := exists_first_transition30 R
      (by rintro (h | h); exact start h; exact init (Fin.le_zero_iff.mp h))
      (Or.inr (Fin.le_last s))
    have firstHit : P v.succ := by
      rcases vafter with hit | le
      · exact hit
      · have eq : v.succ = s := by
          apply le_antisymm _ le
          by_contra! gt
          exact vprior _ le_rfl (Or.inr (show s ≤ v.castSucc from Nat.le_of_lt_succ gt))
        exact eq.symm ▸ inside
    have prev : ¬ P v.castSucc := fun h => vprior _ le_rfl (Or.inl h)
    exact (separated_late_entry_history trace perfect early separated i v level outer
      (Nat.le_of_not_gt prev) firstHit).2
  by_contra! outside
  let Q (j : Fin 436) := u < j ∧ P j
  have uLast : u < Fin.last 435 := by
    exact lt_of_le_of_ne (Fin.le_last _) (fun eq => (not_lt_of_ge outside) (eq ▸ final))
  obtain ⟨t, prior, after⟩ := exists_first_transition30 Q
    (by intro h; exact Fin.not_lt_zero _ h.1) ⟨uLast, final⟩
  have ut : u ≤ t.castSucc := Nat.le_of_lt_succ after.1
  have prev : ¬ P t.castSucc := by
    by_contra hit
    have eq : u = t.castSucc := by
      apply le_antisymm ut
      by_contra! gt
      exact prior _ le_rfl ⟨gt, hit⟩
    exact (not_lt_of_ge outside) (eq ▸ hit)
  exact (not_lt_of_ge ((separated_late_entry_history trace perfect early separated i t level outer
    (Nat.le_of_not_gt prev) after.2).1 s (order.trans ut))) inside

theorem sidePosition_near (trace : AllowableHalfPeriod30) (side : Bool) (t : Fin 435) :
    sidePosition trace side (swapEndpoint trace t side) t.castSucc = (sideGate30 trace side t).castSucc := by
  cases side <;> simp [sidePosition, sideGate30, swapEndpoint, position, Fin.rev_succ]

theorem sidePosition_far (trace : AllowableHalfPeriod30) (side : Bool) (t : Fin 435) :
    sidePosition trace side (swapEndpoint trace t (!side)) t.castSucc = (sideGate30 trace side t).succ := by
  cases side <;> simp [sidePosition, sideGate30, swapEndpoint, position, Fin.rev_castSucc]

private theorem incoming_near_not_of_stays (trace : AllowableHalfPeriod30)
    (early : Bool)
    (stay : ∀ (i : Fin 10) (level : ℕ), level ≤ 10 → ∀ s u : Fin 436, s ≤ u →
      (sidePosition trace early (outerLabel30 trace (!early) i) s).val < level →
      (sidePosition trace early (outerLabel30 trace (!early) i) u).val < level)
    (i : Fin 10) (t : Fin 435) (zone : (sideGate30 trace early t).val < 10) :
    outerLabel30 trace (!early) i ≠ swapEndpoint trace t early := by
  intro same
  let x := outerLabel30 trace (!early) i
  let g := sideGate30 trace early t
  have near : sidePosition trace early x t.castSucc = g.castSucc := by
    change x = swapEndpoint trace t early at same
    rw [same]
    exact sidePosition_near trace early t
  have far : sidePosition trace early x t.succ = g.succ := by
    rw [sidePosition_step, near, Equiv.swap_apply_left]
  have inside : (sidePosition trace early x t.castSucc).val < g.val + 1 := by rw [near]; exact Nat.lt_succ_self _
  have stays := stay i (g.val + 1)
    (Nat.succ_le_of_lt zone) t.castSucc t.succ (Nat.le_succ _) inside
  change (sidePosition trace early x t.succ).val < g.val + 1 at stays
  rw [far] at stays
  exact (lt_irrefl (g.val + 1)) stays

theorem sidePosition_injective (trace : AllowableHalfPeriod30) (side : Bool) (j : Fin 436) :
    Function.Injective (fun x => sidePosition trace side x j) := by
  cases side
  · exact (trace.order j).symm.injective
  · intro a b eq
    apply (trace.order j).symm.injective
    exact Fin.rev_inj.mp eq

private theorem no_late_pair_in_early_zone (trace : AllowableHalfPeriod30)
    (early : Bool)
    (stay : ∀ (i : Fin 10) (level : ℕ), level ≤ 10 → ∀ s u : Fin 436, s ≤ u →
      (sidePosition trace early (outerLabel30 trace (!early) i) s).val < level →
      (sidePosition trace early (outerLabel30 trace (!early) i) u).val < level)
    (a b : Fin 10) (t : Fin 435) (zone : (sideGate30 trace early t).val < 10) :
    trace.swappedPair t ≠ {outerLabel30 trace (!early) a, outerLabel30 trace (!early) b} := by
  intro pair
  have near : swapEndpoint trace t early ∈ trace.swappedPair t := by
    cases early <;> simp [swapEndpoint, AllowableHalfPeriod.swappedPair]
  rw [pair, Finset.mem_insert, Finset.mem_singleton] at near
  rcases near with aEq | bEq
  · exact incoming_near_not_of_stays trace early stay a t zone aEq.symm
  · exact incoming_near_not_of_stays trace early stay b t zone bEq.symm

/-- The initial outermost label of the later side is the first of that
side to enter the opposite outer block. -/
theorem first_opposite_entrant_of_stays (trace : AllowableHalfPeriod30)
    (early : Bool)
    (stay : ∀ (i : Fin 10) (level : ℕ), level ≤ 10 → ∀ s u : Fin 436, s ≤ u →
      (sidePosition trace early (outerLabel30 trace (!early) i) s).val < level →
      (sidePosition trace early (outerLabel30 trace (!early) i) u).val < level) :
    ∃ t : Fin 435,
      (sidePosition trace early (outerLabel30 trace (!early) 9) t.castSucc).val = 10 ∧
      (sidePosition trace early (outerLabel30 trace (!early) 9) t.succ).val = 9 ∧
      ∀ (i : Fin 10) (j : Fin 436), j ≤ t.castSucc →
        10 ≤ (sidePosition trace early (outerLabel30 trace (!early) i) j).val := by
  let x (i : Fin 10) := outerLabel30 trace (!early) i
  have initial (i : Fin 10) : (sidePosition trace early (x i) 0).val = 20 + i.val := by
    have rel := sidePosition_other_value trace (!early) (x i) 0
    rw [Bool.not_not] at rel
    change (sidePosition trace early (x i) 0).val = 29 - (sidePosition trace (!early) (x i) 0).val at rel
    change (sidePosition trace early (x i) 0).val = _
    rw [rel, outerLabel_sidePosition]
    omega
  have final (i : Fin 10) : (sidePosition trace early (x i) (Fin.last 435)).val = 9 - i.val := by
    rw [sidePosition_final, Fin.val_rev, initial]
    omega
  obtain ⟨t, prior, reached⟩ := exists_first_transition30
    (fun j => (sidePosition trace early (x 9) j).val < 10)
    (by rw [initial]; decide) (by rw [final]; decide)
  let g := sideGate30 trace early t
  obtain ⟨endpoint, gate⟩ := entry_gate trace early (x 9) t 10 (Nat.le_of_not_gt (prior _ le_rfl)) reached
  have far : sidePosition trace early (x 9) t.castSucc = g.succ := by
    change x 9 = swapEndpoint trace t (!early) at endpoint
    rw [endpoint]
    exact sidePosition_far trace early t
  have top : (sidePosition trace early (x 9) t.succ).val = 9 := by
    rw [sidePosition_step, far, Equiv.swap_apply_right]
    exact Nat.succ_inj.mp gate
  refine ⟨t, ?_, top, ?_⟩
  · rw [far]
    exact gate
  intro i j jt
  by_contra! inside
  have iNe : i ≠ 9 := by
    intro same
    subst i
    exact prior j jt inside
  have iLt : i < (9 : Fin 10) := lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) iNe
  have different : x i ≠ x 9 := fun eq => iNe (outerLabel_injective trace (!early) eq)
  have stays := stay i 10 le_rfl j t.succ
    (jt.trans (Nat.le_succ _)) inside
  have posDistinct : sidePosition trace early (x i) t.succ ≠ sidePosition trace early (x 9) t.succ :=
    fun eq => different (sidePosition_injective trace early t.succ eq)
  have closer : (sidePosition trace early (x i) t.succ).val <
      (sidePosition trace early (x 9) t.succ).val := by
    have unequal : (sidePosition trace early (x i) t.succ).val ≠
        (sidePosition trace early (x 9) t.succ).val := fun eq => posDistinct (Fin.ext eq)
    change (sidePosition trace early (x i) t.succ).val < 10 at stays
    omega
  obtain ⟨u, pair⟩ := trace.eachPair _ _ different
  change trace.swappedPair u = {x i, x 9} at pair
  have later : t.succ ≤ u.castSucc := by
    by_contra! past
    have post := precedes_after_pair30 trace (x i) (x 9) u pair t.succ past
    have fi := final i
    have ftop := final 9
    change i.val < 9 at iLt
    cases early
    · simp only [sidePosition, Bool.false_eq_true, ↓reduceIte] at closer fi ftop
      have h := post.mp (show precedes trace t.succ (x i) (x 9) from closer)
      change (trace.position (x i) (Fin.last 435)).val < (trace.position (x 9) (Fin.last 435)).val at h
      omega
    · simp only [sidePosition, ↓reduceIte, Fin.val_rev] at closer fi ftop
      have bi := (trace.position (x i) (Fin.last 435)).isLt
      have bt := (trace.position (x 9) (Fin.last 435)).isLt
      have pi := (trace.position (x i) t.succ).isLt
      have pt := (trace.position (x 9) t.succ).isLt
      have h := post.mpr (show (trace.position (x i) (Fin.last 435)).val <
        (trace.position (x 9) (Fin.last 435)).val by omega)
      change (trace.position (x i) t.succ).val < (trace.position (x 9) t.succ).val at h
      omega
  have topStays := stay 9 10 le_rfl t.succ u.castSucc later
    (by change (sidePosition trace early (x 9) t.succ).val < 10; omega)
  have gateZone : (sideGate30 trace early u).val < 10 := by
    change (sidePosition trace early (x 9) u.castSucc).val < 10 at topStays
    have hit : x 9 ∈ trace.swappedPair u := by rw [pair]; simp
    have endpoints : x 9 = swapEndpoint trace u early ∨ x 9 = swapEndpoint trace u (!early) := by
      cases early
      · simpa [swapEndpoint, AllowableHalfPeriod.swappedPair] using hit
      · simpa [swapEndpoint, AllowableHalfPeriod.swappedPair, or_comm] using hit
    rcases endpoints with h | h
    · rwa [h, sidePosition_near] at topStays
    · rw [h, sidePosition_far] at topStays
      change (sideGate30 trace early u).val + 1 < 10 at topStays
      omega
  exact no_late_pair_in_early_zone trace early stay i 9 u gateZone pair

theorem separated_first_late_entrant (trace : AllowableHalfPeriod30)
    (perfect : PerfectOuterSchedule30 trace) (early : Bool)
    (separated : ∀ i j, perfect.liberation.time early i < perfect.liberation.time (!early) j) :
    ∃ t : Fin 435,
      (sidePosition trace early (outerLabel30 trace (!early) 9) t.castSucc).val = 10 ∧
      (sidePosition trace early (outerLabel30 trace (!early) 9) t.succ).val = 9 ∧
      ∀ (i : Fin 10) (j : Fin 436), j ≤ t.castSucc →
        10 ≤ (sidePosition trace early (outerLabel30 trace (!early) i) j).val :=
  first_opposite_entrant_of_stays trace early (separated_late_label_stays trace perfect early separated)

private theorem separated_top_late_pairs (trace : AllowableHalfPeriod30)
    (perfect : PerfectOuterSchedule30 trace) (early : Bool)
    (separated : ∀ i j, perfect.liberation.time early i < perfect.liberation.time (!early) j)
    (i : Fin 10) :
    ∃ t : Fin 435, t ≤ perfect.liberation.time (!early) 9 ∧
      trace.swappedPair t = {outerLabel30 trace (!early) 9, outerLabel30 trace early i} := by
  classical
  let exit (g : Fin 10) : DiscoveryIndex30 := (⟨(9, g), Nat.zero_le _⟩, false)
  let time (g : Fin 10) := (discovery30 trace (!early) (exit g)).time
  have matchEntry (g : Fin 10) : ∃ d : DiscoveryIndex30, (discovery30 trace early d).time = time g := by
    have h : time g ∈ directionalDiscoverySteps30 trace (!early) false :=
      Finset.mem_image.mpr ⟨exit g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    rw [← separated_discovery_steps_match trace perfect early separated] at h
    obtain ⟨d, _, dt⟩ := Finset.mem_image.mp h
    exact ⟨d, dt⟩
  let partner (g : Fin 10) := Classical.choose (matchEntry g)
  let rank (g : Fin 10) := (partner g).labelRank
  have pair (g : Fin 10) : trace.swappedPair (time g) =
      {outerLabel30 trace (!early) 9, outerLabel30 trace early (rank g)} := by
    have late := (discovery30 trace (!early) (exit g)).endpoint
    have near := (discovery30 trace early (partner g)).endpoint
    have timeEq := Classical.choose_spec (matchEntry g)
    change (discovery30 trace early (partner g)).time = time g at timeEq
    rw [timeEq] at near
    change outerLabel30 trace (!early) 9 = swapEndpoint trace (time g) (!early) at late
    change outerLabel30 trace early (rank g) = swapEndpoint trace (time g) early at near
    cases early
    · simp only [Bool.not_false] at late
      change ({swapEndpoint trace (time g) false, swapEndpoint trace (time g) true} : Finset (Fin 30)) = _
      rw [← late, ← near, Finset.pair_comm]; rfl
    · simp only [Bool.not_true] at late
      change ({swapEndpoint trace (time g) false, swapEndpoint trace (time g) true} : Finset (Fin 30)) = _
      rw [← late, ← near]; rfl
  have injective : Function.Injective rank := by
    intro g h same
    have sameTime : time g = time h := trace.noRepeat ((pair g).trans (by
      rw [same]
      exact (pair h).symm))
    have sameIndex := discovery_time_injective trace (!early) sameTime
    exact congrArg DiscoveryIndex30.gateRank sameIndex
  obtain ⟨g, eq⟩ := Finite.injective_iff_surjective.mp injective i
  refine ⟨time g, exit_before_liberation perfect.liberation (!early) (exit g) rfl, ?_⟩
  rw [pair, eq]

theorem side_order_after_pair (trace : AllowableHalfPeriod30) (side : Bool)
    (a b : Fin 30) (t : Fin 435) (pair : trace.swappedPair t = {a, b})
    (j : Fin 436) (after : t.val < j.val) :
    sidePosition trace side a j < sidePosition trace side b j ↔
      sidePosition trace side a (Fin.last 435) < sidePosition trace side b (Fin.last 435) := by
  cases side
  · exact precedes_after_pair30 trace a b t pair j after
  · simp only [sidePosition, ↓reduceIte, Fin.rev_lt_rev]
    exact precedes_after_pair30 trace b a t (pair.trans (Finset.pair_comm _ _)) j after

/-- In the separated case, the last release on each side supplies a cut
for the three-block order. The middle block is identified by exclusion. -/
theorem separated_release_cuts (trace : AllowableHalfPeriod30)
    (perfect : PerfectOuterSchedule30 trace) (early : Bool)
    (separated : ∀ i j, perfect.liberation.time early i < perfect.liberation.time (!early) j) :
    let s := (perfect.liberation.time early 9).succ
    let t := (perfect.liberation.time (!early) 9).succ
    ∀ i : Fin 10,
      (sidePosition trace (!early) (outerLabel30 trace (!early) i) s).val < 10 ∧
      10 ≤ (sidePosition trace early (outerLabel30 trace early i) s).val ∧
      (sidePosition trace (!early) (outerLabel30 trace early i) t).val < 10 ∧
      10 ≤ (sidePosition trace early (outerLabel30 trace (!early) i) t).val := by
  let s := (perfect.liberation.time early 9).succ
  let t := (perfect.liberation.time (!early) 9).succ
  let top := outerLabel30 trace (!early) 9
  obtain ⟨u, topPos, _, first⟩ := separated_first_late_entrant trace perfect early separated
  have topBefore : t ≤ u.castSucc := by
    by_contra! before
    have still := perfect.liberation.confined (!early) 9 u.castSucc
      (Nat.le_of_lt_succ before)
    rw [sidePosition_other_value trace early] at still
    change (sidePosition trace early top u.castSucc).val = 10 at topPos
    change 29 - (sidePosition trace early top u.castSucc).val < 10 at still
    omega
  have st : s ≤ t := Fin.succ_le_succ_iff.mpr (separated 9 9).le
  have noSteps (v : Fin 435) (sv : s ≤ v.castSucc) (vu : v.succ ≤ u.castSucc) :
      10 ≤ (sideGate30 trace early v).val := by
    by_contra! zone
    have after : perfect.liberation.time early 9 < v := sv
    obtain ⟨d, entry, time⟩ := separated_early_zone_after trace perfect early v zone after
    have crosses := (discovery30 trace (!early) d).crosses
    have dest : d.targetSide (!early) = early := by simp [DiscoveryIndex30.targetSide, entry]
    simp only [entry, ↓reduceIte, dest, time] at crosses
    have cap := first d.labelRank v.succ vu
    have gate := d.gateRank.isLt
    omega
  change ∀ i : Fin 10,
    (sidePosition trace (!early) (outerLabel30 trace (!early) i) s).val < 10 ∧
    10 ≤ (sidePosition trace early (outerLabel30 trace early i) s).val ∧
    (sidePosition trace (!early) (outerLabel30 trace early i) t).val < 10 ∧
    10 ≤ (sidePosition trace early (outerLabel30 trace (!early) i) t).val
  intro i
  let x := outerLabel30 trace early i
  have lateConfined := perfect.liberation.confined (!early) i s (separated 9 i)
  have lateUnentered := first i t topBefore
  obtain ⟨v, vt, pair⟩ := separated_top_late_pairs trace perfect early separated i
  have afterPair : v.val < t.val := Nat.lt_succ_of_le vt
  have atLeftEnd : (sidePosition trace early x (Fin.last 435)).val = 20 + i.val := by
    rw [sidePosition_final, Fin.val_rev, outerLabel_sidePosition]
    omega
  have atOtherEnd : (sidePosition trace (!early) x (Fin.last 435)).val = 9 - i.val := by
    rw [sidePosition_other_value trace early, atLeftEnd]
    omega
  have topEnd : (sidePosition trace early top (Fin.last 435)).val = 0 := by
    rw [sidePosition_final, Fin.val_rev]
    have h := sidePosition_other_value trace (!early) top 0
    rw [Bool.not_not, outerLabel_sidePosition] at h
    change (sidePosition trace early top 0).val = 29 at h
    rw [h]
  have topOtherEnd : (sidePosition trace (!early) top (Fin.last 435)).val = 29 := by
    rw [sidePosition_other_value trace early, topEnd]
  have xAtU : 10 ≤ (sidePosition trace early x u.castSucc).val := by
    have rel := (side_order_after_pair trace early top x v pair u.castSucc (by
      exact lt_of_lt_of_le afterPair topBefore)).mpr (by rw [Fin.lt_def, topEnd, atLeftEnd]; omega)
    change (sidePosition trace early top u.castSucc).val = 10 at topPos
    change (sidePosition trace early top u.castSucc).val <
      (sidePosition trace early x u.castSucc).val at rel
    omega
  have xAtT : (sidePosition trace (!early) x t).val < 10 := by
    have rel := (side_order_after_pair trace (!early) x top v
      (pair.trans (Finset.pair_comm _ _)) t afterPair).mpr (by
        rw [Fin.lt_def, atOtherEnd, topOtherEnd]
        omega)
    have outside := perfect.liberation.free (!early) 9
    obtain ⟨endpoint, gate⟩ := exit_gate trace (!early) top (perfect.liberation.time (!early) 9) 10
      (perfect.liberation.confined (!early) 9 _ le_rfl) outside
    have topAtT : (sidePosition trace (!early) top t).val = 10 := by
      rw [show t = (perfect.liberation.time (!early) 9).succ from rfl, sidePosition_step]
      rw [endpoint, sidePosition_near, Equiv.swap_apply_left]
      change (sideGate30 trace (!early) (perfect.liberation.time (!early) 9)).val + 1 = 10
      exact gate
    change (sidePosition trace (!early) x t).val < (sidePosition trace (!early) top t).val at rel
    rwa [topAtT] at rel
  refine ⟨lateConfined, ?_, xAtT, lateUnentered⟩
  change 10 ≤ (sidePosition trace early x s).val
  by_contra! inside
  let Q (j : Fin 436) := s ≤ j ∧ 10 ≤ (sidePosition trace early x j).val
  obtain ⟨w, prior, reached⟩ := exists_first_transition30 Q (by
    intro bad
    have h := bad.1
    change (perfect.liberation.time early 9).val + 1 ≤ 0 at h
    omega) ⟨Fin.le_last _, by rw [atLeftEnd]; omega⟩
  have sw : s ≤ w.castSucc := by
    by_contra! no
    have le := reached.1
    have eq : s = w.succ := by
      apply Fin.ext
      change w.val < s.val at no
      change s.val ≤ w.val + 1 at le
      change s.val = w.val + 1
      omega
    exact (not_lt_of_ge reached.2) (eq ▸ inside)
  have wu : w.succ ≤ u.castSucc := by
    by_contra! no
    exact prior u.castSucc (Nat.le_of_lt_succ no) ⟨st.trans topBefore, xAtU⟩
  have old : (sidePosition trace early x w.castSucc).val < 10 := by
    by_contra! no
    exact prior w.castSucc le_rfl ⟨sw, no⟩
  have atGate := (exit_gate trace early x w 10 old reached.2).2
  have nonOuter := noSteps w sw wu
  omega

/-- The remaining decomposition step starts from a perfect outer schedule. -/
def PerfectThreeBlockRealization30 : Prop :=
  ∀ trace : AllowableHalfPeriod30, PerfectOuterSchedule30 trace →
    ∃ normalized : AllowableHalfPeriod30,
      (∀ k ≥ 10, criticalGateCount trace k = criticalGateCount normalized k) ∧
      Nonempty (ThreeBlockHalfPeriod30 normalized)

theorem tightThreeBlockRealization30_of_perfect (realize : PerfectThreeBlockRealization30) :
    TightThreeBlockRealization30 := by
  intro trace tight
  obtain ⟨perfectTrace, preserves, ⟨perfect⟩⟩ := exists_perfectOuterSchedule30 trace (tight (9 : Fin 13))
  obtain ⟨normalized, same, ⟨blocks⟩⟩ := realize perfectTrace perfect
  exact ⟨normalized, sameCriticalProfile30_of_ge10 trace normalized blocks tight
    (fun k hk => (preserves k hk).trans (same k hk)), ⟨blocks⟩⟩

theorem crossingLowerBound30_of_perfect_and_monochromatic
    (realize : PerfectThreeBlockRealization30) (analysis : TightMonochromaticAnalysis30) :
    CrossingLowerBound30 :=
  crossingLowerBound30_of_round4_premises (tightThreeBlockRealization30_of_perfect realize) analysis

theorem counterexample_of_perfect_and_monochromatic
    (realize : PerfectThreeBlockRealization30) (analysis : TightMonochromaticAnalysis30) : Counterexample :=
  counterexample_of_crossingLowerBound30 (crossingLowerBound30_of_perfect_and_monochromatic realize analysis)

end HalvingLines
