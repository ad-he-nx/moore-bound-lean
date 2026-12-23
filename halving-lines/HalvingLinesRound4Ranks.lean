module

public import HalvingLinesSeparatedBlocks

@[expose] public section

set_option backward.privateInPublic true


namespace HalvingLines

open AllowableHalfPeriod
open scoped BigOperators

private theorem middleThird_depth (g : Fin 29) :
    10 ≤ gateSmallerSide g ↔ g ∈ Finset.Icc (10 : Fin 29) 18 := by
  revert g
  decide +kernel

private theorem middleThird_gates_card : (Finset.Icc (10 : Fin 29) 18).card = 9 := by
  decide +kernel

private theorem pair_contains_left (trace : AllowableHalfPeriod30) (t : Fin 435) :
    swapEndpoint trace t false ∈ trace.swappedPair t := by
  simp [swapEndpoint, AllowableHalfPeriod.swappedPair]

private theorem pair_contains_right (trace : AllowableHalfPeriod30) (t : Fin 435) :
    swapEndpoint trace t true ∈ trace.swappedPair t := by
  simp [swapEndpoint, AllowableHalfPeriod.swappedPair]

/-- The highest rank in each color swaps with one member of its own color
at each gate of the middle third, in the leftmost view of that color. -/
theorem top_rank_meets_each_middleThird_gate (trace : AllowableHalfPeriod30)
    (blocks : ThreeBlockHalfPeriod30 trace) (tight : TightCriticalProfile30 trace)
    (c : Color) (g : Fin 29) (middle : g ∈ Finset.Icc (10 : Fin 29) 18) :
    let D := colorLeftView30 trace blocks c
    ∃ t : Fin 435, D.view.gate t = g ∧
      firstTenLabel D.view 9 ∈ trace.swappedPair (D.step t) ∧
      ∀ x ∈ trace.swappedPair (D.step t), blocks.color x = c := by
  let D := colorLeftView30 trace blocks c
  let top := firstTenLabel D.view 9
  let lower (i : Fin 9) := firstTenLabel D.view i.castSucc
  have distinct (i : Fin 9) : top ≠ lower i := by
    intro eq
    have rank := congrArg Fin.val (firstTenLabel_injective D.view eq)
    change 9 = i.val at rank
    have := i.isLt
    omega
  let chooseStep (i : Fin 9) := Classical.choose (D.view.eachPair top (lower i) (distinct i))
  have pairs (i : Fin 9) : D.view.swappedPair (chooseStep i) = {top, lower i} :=
    Classical.choose_spec (D.view.eachPair top (lower i) (distinct i))
  have topHit (i : Fin 9) : top ∈ D.view.swappedPair (chooseStep i) := by rw [pairs]; simp
  have allColor (i : Fin 9) : ∀ x ∈ trace.swappedPair (D.step (chooseStep i)), blocks.color x = c := by
    intro x hx
    rw [← D.pairs, pairs] at hx
    have ht := (D.leftmost top).mp (firstTenLabel_is_firstTen D.view 9)
    have hl := (D.leftmost (lower i)).mp (firstTenLabel_is_firstTen D.view i.castSucc)
    rcases Finset.mem_insert.mp hx with h | h
    · rwa [h]
    · rwa [Finset.mem_singleton.mp h]
  let atGate (i : Fin 9) := D.view.gate (chooseStep i)
  have distinctGates : Function.Injective atGate := by
    intro i j eq
    have sameStep : chooseStep i = chooseStep j :=
      first_incident_gate_injective D.view top (firstTenLabel_top D.view).symm
        (topHit i) (topHit j) eq
    have samePair := (pairs i).symm.trans (by rw [sameStep, pairs])
    rcases (unordered_pair_eq (distinct i)).mp samePair with h | h
    · exact Fin.castSucc_inj.mp (firstTenLabel_injective D.view h.2)
    · exact (distinct i h.2.symm).elim
  have gateSubset : (Finset.univ.image atGate) ⊆ Finset.Icc (10 : Fin 29) 18 := by
    intro gate hgate
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hgate
    let t := D.step (chooseStep i)
    have same : blocks.color (swapEndpoint trace t false) = blocks.color (swapEndpoint trace t true) :=
      (allColor i _ (pair_contains_left trace t)).trans ((allColor i _ (pair_contains_right trace t)).symm)
    have mid := same_color_swaps_in_middle_third trace blocks (tight (9 : Fin 13)) t same
    apply (middleThird_depth (atGate i)).mp
    rw [show gateSmallerSide (atGate i) = gateSmallerSide (trace.gate t) from D.depth (chooseStep i)]
    unfold gateSmallerSide
    exact le_min mid.1 (by omega)
  have gateCover : (Finset.univ.image atGate) = Finset.Icc (10 : Fin 29) 18 := by
    apply Finset.eq_of_subset_of_card_le gateSubset
    rw [Finset.card_image_of_injective _ distinctGates, middleThird_gates_card, Finset.card_univ, Fintype.card_fin]
  rw [← gateCover] at middle
  obtain ⟨i, _, eq⟩ := Finset.mem_image.mp middle
  refine ⟨chooseStep i, eq, ?_, allColor i⟩
  rw [← D.pairs]
  exact topHit i

private def outerMiddleGate (side : Bool) : Fin 29 := if side then 18 else 10

private theorem outerMiddleGate_depth (side : Bool) : gateSmallerSide (outerMiddleGate side) = 10 := by
  cases side <;> decide +kernel

private theorem outerMiddleGate_injective : Function.Injective outerMiddleGate := by
  intro a b eq
  cases a <;> cases b <;> simp_all [outerMiddleGate]

/-- The six monochromatic swaps at depth 10 are the two outer
middle-third swaps of each color's highest rank. -/
theorem tight_depth10_same_color_involves_top_rank (trace : AllowableHalfPeriod30)
    (blocks : ThreeBlockHalfPeriod30 trace) (tight : TightCriticalProfile30 trace)
    (t : Fin 435) (c : Color) (depth : gateSmallerSide (trace.gate t) = 10)
    (left : blocks.color (swapEndpoint trace t false) = c)
    (right : blocks.color (swapEndpoint trace t true) = c) :
    firstTenLabel (colorLeftView30 trace blocks c).view 9 ∈ trace.swappedPair t := by
  classical
  let view (c : Color) := colorLeftView30 trace blocks c
  have hasStep (key : Color × Bool) : ∃ i : Fin 435, (view key.1).view.gate i = outerMiddleGate key.2 ∧
      firstTenLabel (view key.1).view 9 ∈ trace.swappedPair ((view key.1).step i) ∧
      ∀ x ∈ trace.swappedPair ((view key.1).step i), blocks.color x = key.1 := by
    apply top_rank_meets_each_middleThird_gate trace blocks tight
    cases key.2 <;> decide +kernel
  let index (key : Color × Bool) := Classical.choose (hasStep key)
  let actual (key : Color × Bool) := (view key.1).step (index key)
  have spec (key : Color × Bool) := Classical.choose_spec (hasStep key)
  have actual_injective : Function.Injective actual := by
    intro a b eq
    have aColor := (spec a).2.2 (swapEndpoint trace (actual a) false) (pair_contains_left trace (actual a))
    have bColor := (spec b).2.2 (swapEndpoint trace (actual a) false) (eq ▸ pair_contains_left trace (actual a))
    have color : a.1 = b.1 := aColor.symm.trans bColor
    have stepEq : index a = index b := by
      apply (view a.1).step.injective
      change (view a.1).step (index a) = (view b.1).step (index b) at eq
      exact eq.trans (congrArg (fun col => (view col).step (index b)) color).symm
    have gateA := (spec a).1
    have gateB := (spec b).1
    have gateEq : outerMiddleGate a.2 = outerMiddleGate b.2 := by
      rw [← gateA, ← gateB]
      change (view a.1).view.gate (index a) = (view b.1).view.gate (index b)
      rw [stepEq, color]
    exact Prod.ext color (outerMiddleGate_injective gateEq)
  have cover : Finset.univ.image actual ⊆ criticalColorSteps trace blocks true 11 := by
    intro j hj
    obtain ⟨key, _, rfl⟩ := Finset.mem_image.mp hj
    have atDepth : gateSmallerSide (trace.gate (actual key)) = 10 := by
      rw [← (view key.1).depth (index key), (spec key).1, outerMiddleGate_depth]
    have l := (spec key).2.2 _ (pair_contains_left trace (actual key))
    have r := (spec key).2.2 _ (pair_contains_right trace (actual key))
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [atDepth]; exact ⟨by decide, l.trans r.symm⟩⟩
  have all : Finset.univ.image actual = criticalColorSteps trace blocks true 11 := by
    apply Finset.eq_of_subset_of_card_le cover
    have card : (criticalColorSteps trace blocks true 11).card = 6 :=
      (monochromatic_critical_counts_tight trace blocks tight).2.1
    rw [card, Finset.card_image_of_injective _ actual_injective, Finset.card_univ]
    decide +kernel
  have member : t ∈ criticalColorSteps trace blocks true 11 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, depth ▸ ⟨by decide, left.trans right.symm⟩⟩
  rw [← all] at member
  obtain ⟨key, _, eq⟩ := Finset.mem_image.mp member
  have h := (spec key).2.2 (swapEndpoint trace (actual key) false) (pair_contains_left trace (actual key))
  change blocks.color (swapEndpoint trace (actual key) false) = key.1 at h
  rw [eq, left] at h
  have topHit := (spec key).2.1
  change firstTenLabel (view key.1).view 9 ∈ trace.swappedPair (actual key) at topHit
  rwa [eq, ← h] at topHit

theorem centeredBand_iff (k : ℕ) (cap : k ≤ 14) (g : Fin 29) :
    inBandGates k (29 - 2 * k) g ↔ k ≤ gateSmallerSide g := by
  unfold inBandGates gateSmallerSide
  have := g.isLt
  omega

private theorem bandGraph_card_sum (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace)
    (k : ℕ) (cap : k ≤ 14) :
    (∑ c : Color, (firstTenBandGraph (colorLeftView30 trace blocks c).view k (29 - 2 * k)).card) +
      monochromaticCriticalCount trace blocks k = 135 := by
  classical
  let mono := Finset.univ.filter fun t : Fin 435 =>
    blocks.color (swapEndpoint trace t false) = blocks.color (swapEndpoint trace t true)
  let col (t : Fin 435) := blocks.color (swapEndpoint trace t false)
  let band (t : Fin 435) := k ≤ gateSmallerSide (trace.gate t)
  have sum_eq (d : ℕ) (bound : d ≤ 14) :
      (∑ c : Color, (firstTenBandGraph (colorLeftView30 trace blocks c).view d (29 - 2 * d)).card) =
        (mono.filter fun t => d ≤ gateSmallerSide (trace.gate t)).card := by
    let active := mono.filter fun t => d ≤ gateSmallerSide (trace.gate t)
    rw [Finset.card_eq_sum_card_fiberwise (f := col) (t := Finset.univ) (s := active)
      (fun _ _ => Finset.mem_univ _)]
    apply Finset.sum_congr rfl
    intro c _
    rw [(colorLeftView30 trace blocks c).bandGraph_card d (centeredBand_iff d bound)]
    congr 1
    ext t
    simp only [active, mono, col, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hd, hl, hr⟩
      exact ⟨⟨hl.trans hr.symm, hd⟩, hl⟩
    · rintro ⟨⟨same, hd⟩, hl⟩
      exact ⟨hd, hl, same.symm.trans hl⟩
  have all : mono.card = 135 := by
    have h := sum_eq 0 (by decide)
    have full (c : Color) :
        (firstTenBandGraph (colorLeftView30 trace blocks c).view 0 (29 - 2 * 0)).card = 45 :=
      firstTenBandGraph_full_card _
    rw [Fin.sum_univ_three, full 0, full 1, full 2] at h
    simpa using h.symm
  rw [sum_eq k cap, ← all]
  have outside : monochromaticCriticalCount trace blocks k = (mono.filter fun t => ¬ band t).card := by
    unfold monochromaticCriticalCount
    congr 1
    ext t
    simp [mono, band, criticalColorSteps, and_comm]
  rw [outside]
  exact Finset.card_filter_add_card_filter_not (s := mono) band

private theorem bandGraph_tight_card (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace)
    (tight : TightCriticalProfile30 trace) (r : Fin 3) (c : Color) :
    (firstTenBandGraph (colorLeftView30 trace blocks c).view (outerRankDepth r) (29 - 2 * outerRankDepth r)).card =
      45 - outerRankRequired r := by
  let card (c : Color) := (firstTenBandGraph (colorLeftView30 trace blocks c).view
    (outerRankDepth r) (29 - 2 * outerRankDepth r)).card
  have cap : outerRankDepth r ≤ 14 := by unfold outerRankDepth; omega
  have total := bandGraph_card_sum trace blocks (outerRankDepth r) cap
  have mono : monochromaticCriticalCount trace blocks (outerRankDepth r) = 3 * outerRankRequired r := by
    obtain ⟨_, h11, h12, h13⟩ := monochromatic_critical_counts_tight trace blocks tight
    fin_cases r <;> first | exact h11 | exact h12 | exact h13
  have upper (c : Color) : card c ≤ 45 - outerRankRequired r := by
    let D := colorLeftView30 trace blocks c
    exact (outer_rank_card_and_equality _ r (firstTenBandGraph_descending D.view _ _)
      (firstTenBandGraph_allowance D.view _ _)).1
  change (∑ c : Color, card c) + _ = 135 at total
  rw [Fin.sum_univ_three, mono] at total
  have u0 := upper 0
  have u1 := upper 1
  have u2 := upper 2
  have e0 : card 0 = 45 - outerRankRequired r := by omega
  have e1 : card 1 = 45 - outerRankRequired r := by omega
  have e2 : card 2 = 45 - outerRankRequired r := by omega
  fin_cases c
  · exact e0
  · exact e1
  · exact e2

/-- At depth 11, 12 or 13, every pair below the respective top one, two or
three ranks swaps inside the corresponding center. This is the outer
rank restriction of Lemma 15, expressed in cumulative gate depths. -/
theorem tight_lower_rank_pair_in_band (trace : AllowableHalfPeriod30)
    (blocks : ThreeBlockHalfPeriod30 trace) (tight : TightCriticalProfile30 trace)
    (r : Fin 3) (c : Color) (a b : Fin 10) (ba : b < a) (low : a.val < outerRankThreshold r) :
    ∃ t : Fin 435, outerRankDepth r ≤ gateSmallerSide (trace.gate t) ∧ trace.swappedPair t =
      {firstTenLabel (colorLeftView30 trace blocks c).view a,
       firstTenLabel (colorLeftView30 trace blocks c).view b} := by
  let D := colorLeftView30 trace blocks c
  let k := outerRankDepth r
  have arc := (outer_rank_card_and_equality _ r (firstTenBandGraph_descending D.view k (29 - 2 * k))
    (firstTenBandGraph_allowance D.view k (29 - 2 * k))).2
      (bandGraph_tight_card trace blocks tight r c) a b ba low
  obtain ⟨t, gate, pair⟩ := firstTenBandGraph_arc_occurs D.view k (29 - 2 * k) a b arc
  have cap : k ≤ 14 := by unfold k outerRankDepth; omega
  exact ⟨D.step t, (D.depth t) ▸ (centeredBand_iff k cap _).mp gate, (D.pairs t).symm.trans pair⟩

end HalvingLines
