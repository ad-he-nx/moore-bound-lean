module

public import HalvingLinesEnumeration
public import HalvingLinesGeometry

@[expose] public section

set_option backward.privateInPublic true


namespace HalvingLines

open scoped BigOperators

noncomputable def leftSide {n : ℕ} (S : Configuration n) (e : Edge n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun k => 0 < orientation (S e.1) (S e.2) (S k)

noncomputable def rightSide {n : ℕ} (S : Configuration n) (e : Edge n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun k => orientation (S e.1) (S e.2) (S k) < 0

private def separates {n : ℕ} (S : Configuration n) (e : Edge n × Edge n) : Prop :=
  orientation (S e.1.1) (S e.1.2) (S e.2.1) *
    orientation (S e.1.1) (S e.1.2) (S e.2.2) < 0

private noncomputable def separationWeight {n : ℕ} (S : Configuration n)
    (e : Edge n × Edge n) : ℕ := by
  classical
  exact if separates S e then 1 else 0

private noncomputable def crossingWeight {n : ℕ} (S : Configuration n)
    (e : Edge n × Edge n) : ℕ := by
  classical
  exact if separates S e ∧ separates S e.swap then 1 else 0

private theorem crossingCount_eq_sum {n : ℕ} (S : Configuration n) (general : GeneralPosition S) :
    crossingCount S = ∑ e ∈ disjointEdgePairs n, crossingWeight S e := by
  classical
  have hcount : crossingCount S = ((disjointEdgePairs n).filter fun e =>
      ∃ x : Point ℝ, InOpenSegment x (S e.1.1) (S e.1.2) ∧
        InOpenSegment x (S e.2.1) (S e.2.2)).card := by
    simp only [crossingCount, disjointEdgePairs, Finset.filter_filter, and_assoc]
  rw [hcount, Finset.card_filter]
  apply Finset.sum_congr rfl
  rintro ⟨⟨a, b⟩, c, d⟩ h
  obtain ⟨hab, hcd, hac, hbc, hbd⟩ := (mem_disjointEdgePairs a b c d).mp h
  have had := lt_trans hac hcd
  simp only [crossingWeight, separates, Prod.swap_prod_mk]
  rw [openSegmentsIntersect_iff _ _ _ _
    (general.2 a b c hab.ne hac.ne hbc)
    (general.2 a b d hab.ne had.ne hbd)
    (general.2 c d a hcd.ne hac.ne.symm had.ne.symm)
    (general.2 c d b hcd.ne hbc.symm hbd.symm)]
  split_ifs with h' <;> simp [h']

private theorem orientation_swap_last (a b c : Point ℝ) :
    orientation a c b = -orientation a b c := by
  simp only [orientation]
  ring

private theorem orientation_cyclic (a b c : Point ℝ) :
    orientation b c a = orientation a b c := by
  simp only [orientation]
  ring

private theorem quadSigns (x y z w : ℝ) (h : x - y + z - w = 0)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) (hw : w ≠ 0) :
    (if x * y < 0 ∧ z * w < 0 then 1 else 0 : ℕ) +
    (if -x * z < 0 ∧ y * -w < 0 then 1 else 0) +
    (if -y * -z < 0 ∧ x * w < 0 then 1 else 0) +
    ((if x * y < 0 then 1 else 0) + (if z * w < 0 then 1 else 0) +
     ((if -x * z < 0 then 1 else 0) + (if y * -w < 0 then 1 else 0)) +
     ((if -y * -z < 0 then 1 else 0) + (if x * w < 0 then 1 else 0))) = 3 := by
  rcases lt_or_gt_of_ne hx with hx | hx <;> rcases lt_or_gt_of_ne hy with hy | hy <;>
    rcases lt_or_gt_of_ne hz with hz | hz <;> rcases lt_or_gt_of_ne hw with hw | hw <;>
    first | (exfalso; linarith only [h, hx, hy, hz, hw]) |
      (simp_all [mul_neg_iff, mul_pos_iff, not_lt_of_gt])

private theorem quadruple_accounting {n : ℕ} (S : Configuration n) (general : GeneralPosition S)
    (a b c d : Fin n) (hab : a < b) (hbc : b < c) (hcd : c < d) :
    let ab_cd := ((a, b), (c, d))
    let ac_bd := ((a, c), (b, d))
    let ad_bc := ((a, d), (b, c))
    let both := fun e => separationWeight S e + separationWeight S e.swap
    crossingWeight S ab_cd + crossingWeight S ac_bd + crossingWeight S ad_bc +
      (both ab_cd + both ac_bd + both ad_bc) = 3 := by
  have hac := lt_trans hab hbc
  have hbd := lt_trans hbc hcd
  have had := lt_trans hab hbd
  let x := orientation (S a) (S b) (S c)
  let y := orientation (S a) (S b) (S d)
  let z := orientation (S a) (S c) (S d)
  let w := orientation (S b) (S c) (S d)
  have relation : x - y + z - w = 0 := by
    dsimp [x, y, z, w, orientation]
    ring
  have swap_bd : orientation (S b) (S d) (S a) = y := orientation_cyclic _ _ _
  have swap_bd' : orientation (S b) (S d) (S c) = -w := orientation_swap_last _ _ _
  have swap_cd : orientation (S c) (S d) (S a) = z := orientation_cyclic _ _ _
  have swap_cd' : orientation (S c) (S d) (S b) = w := orientation_cyclic _ _ _
  have swap_bc : orientation (S b) (S c) (S a) = x := orientation_cyclic _ _ _
  simp only [crossingWeight, separationWeight, separates, Prod.swap_prod_mk,
    orientation_swap_last (S a) (S b) (S c), orientation_swap_last (S a) (S b) (S d),
    orientation_swap_last (S a) (S c) (S d), swap_bd, swap_bd', swap_cd, swap_cd', swap_bc]
  exact quadSigns x y z w relation (general.2 a b c hab.ne hac.ne hbc.ne)
    (general.2 a b d hab.ne had.ne hbd.ne) (general.2 a c d hac.ne had.ne hcd.ne)
    (general.2 b c d hbc.ne hbd.ne hcd.ne)

private def distinctEnds {n : ℕ} (e : Edge n × Edge n) : Prop :=
  e.1.1 ≠ e.2.1 ∧ e.1.1 ≠ e.2.2 ∧ e.1.2 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2

private noncomputable def orderedDisjoint {n : ℕ} : Finset (Edge n × Edge n) := by
  classical
  exact ((edges n) ×ˢ (edges n)).filter distinctEnds

private theorem mem_orderedDisjoint {n : ℕ} (a b c d : Fin n) :
    ((a, b), (c, d)) ∈ orderedDisjoint ↔
      a < b ∧ c < d ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := by
  simp [orderedDisjoint, distinctEnds, edges, and_assoc]

private def orderEdgePair {n : ℕ} (e : (Edge n × Edge n) × Fin 2) : Edge n × Edge n :=
  if e.2 = 0 then e.1 else e.1.swap

private def unorderEdgePair {n : ℕ} (e : Edge n × Edge n) : (Edge n × Edge n) × Fin 2 :=
  if e.1.1 < e.2.1 then (e, 0) else (e.swap, 1)

private theorem sum_both_orders {n : ℕ} (f : Edge n × Edge n → ℕ) :
    (∑ e ∈ disjointEdgePairs n, (f e + f e.swap)) = ∑ e ∈ orderedDisjoint, f e := by
  let source := disjointEdgePairs n ×ˢ (Finset.univ : Finset (Fin 2))
  calc
    _ = ∑ e ∈ source, f (orderEdgePair e) := by
      simp only [source, Finset.sum_product, Fin.sum_univ_two]
      apply Finset.sum_congr rfl
      intro e _
      simp [orderEdgePair]
    _ = _ := by
      apply Finset.sum_nbij' orderEdgePair unorderEdgePair
      · rintro ⟨⟨⟨a, b⟩, c, d⟩, i⟩ h
        simp only [source, Finset.mem_product, Finset.mem_univ, and_true, mem_disjointEdgePairs] at h
        rcases h with ⟨hab, hcd, hac, hbc, hbd⟩
        fin_cases i <;> simp [orderEdgePair, mem_orderedDisjoint] <;> omega
      · rintro ⟨⟨a, b⟩, c, d⟩ h
        rcases (mem_orderedDisjoint a b c d).1 h with ⟨hab, hcd, hac, had, hbc, hbd⟩
        by_cases hlt : a < c
        · simp [unorderEdgePair, hlt, source, mem_disjointEdgePairs, hab, hcd, hbc, hbd]
        · simp [unorderEdgePair, hlt, source, mem_disjointEdgePairs, hab, hcd, had.symm,
            hbd.symm, show c < a by omega]
      · rintro ⟨⟨⟨a, b⟩, c, d⟩, i⟩ h
        simp only [source, Finset.mem_product, Finset.mem_univ, and_true, mem_disjointEdgePairs] at h
        rcases h with ⟨_, _, hac, _, _⟩
        fin_cases i <;> simp [orderEdgePair, unorderEdgePair, hac, not_lt_of_gt hac]
      · rintro ⟨⟨a, b⟩, c, d⟩ _
        by_cases h : a < c <;> simp [unorderEdgePair, orderEdgePair, h]
      · intros
        rfl

private theorem orientation_first (a b : Point ℝ) : orientation a b a = 0 := by
  simp [orientation]

private theorem orientation_second (a b : Point ℝ) : orientation a b b = 0 := by
  simp [orientation, mul_comm]

private theorem separates_distinct {n : ℕ} (S : Configuration n) (e : Edge n × Edge n)
    (h : separates S e) : distinctEnds e := by
  rcases e with ⟨⟨a, b⟩, c, d⟩
  simp only [distinctEnds]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro eq <;> subst eq <;>
    simp [separates, orientation_first, orientation_second] at h

private def orderLabels {n : ℕ} (e : Edge n) : Edge n :=
  if e.1 < e.2 then e else e.swap

private noncomputable def orderBySide {n : ℕ} (S : Configuration n) (e f : Edge n) : Edge n := by
  classical
  exact if 0 < orientation (S e.1) (S e.2) (S f.1) then f else f.swap

private theorem sum_separations_of_edge {n : ℕ} (S : Configuration n) (e : Edge n) :
    (∑ f ∈ edges n, separationWeight S (e, f)) = (leftSide S e).card * (rightSide S e).card := by
  classical
  rw [← Finset.card_product]
  change (∑ f ∈ edges n, if separates S (e, f) then 1 else 0) = _
  rw [← Finset.card_filter]
  symm
  apply Finset.card_nbij' orderLabels (orderBySide S e)
  · rintro ⟨a, b⟩ h
    simp only [Finset.mem_coe, Finset.mem_product, leftSide, rightSide, Finset.mem_filter,
      Finset.mem_univ, true_and] at h
    rcases h with ⟨ha, hb⟩
    have hne : a ≠ b := by
      intro eq
      subst b
      exact (not_lt_of_gt ha) hb
    change orderLabels (a, b) ∈ (edges n).filter (fun f => separates S (e, f))
    by_cases hab : a < b
    · rw [orderLabels, ite_eq_left hab]
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩, mul_neg_of_pos_of_neg ha hb⟩
    · rw [orderLabels, ite_eq_right hab]
      simp only [Prod.swap_prod_mk]
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_ne (le_of_not_gt hab) hne.symm⟩,
          mul_neg_of_neg_of_pos hb ha⟩
  · rintro ⟨a, b⟩ h
    simp only [Finset.mem_coe, Finset.mem_filter, separates, mul_neg_iff] at h
    rcases h.2 with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · simp [orderBySide, ha, hb, leftSide, rightSide]
    · simp [orderBySide, not_lt_of_gt ha, ha, hb, leftSide, rightSide]
  · rintro ⟨a, b⟩ h
    simp only [Finset.mem_coe, Finset.mem_product, leftSide, rightSide, Finset.mem_filter,
      Finset.mem_univ, true_and] at h
    by_cases hab : a < b <;>
      simp [orderLabels, orderBySide, hab, h.1, not_lt_of_gt h.2]
  · rintro ⟨a, b⟩ h
    simp only [Finset.mem_coe, Finset.mem_filter, edges, Finset.mem_univ, true_and] at h
    by_cases ha : 0 < orientation (S e.1) (S e.2) (S a) <;>
      simp [orderLabels, orderBySide, ha, h.1, not_lt_of_gt h.1]

private theorem sum_separations {n : ℕ} (S : Configuration n) :
    (∑ e ∈ disjointEdgePairs n, (separationWeight S e + separationWeight S e.swap)) =
      ∑ e ∈ edges n, (leftSide S e).card * (rightSide S e).card := by
  classical
  rw [sum_both_orders]
  have hall : (∑ e ∈ orderedDisjoint, separationWeight S e) =
      ∑ e ∈ (edges n) ×ˢ (edges n), separationWeight S e := by
    rw [orderedDisjoint, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro e _
    by_cases h : separates S e
    · simp [separates_distinct S e h]
    · simp [separationWeight, h]
  rw [hall, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro e _
  exact sum_separations_of_edge S e

/-- Double counting the six possible separations of each four-point subset
expresses the crossing count in terms of the sizes of the two open sides. -/
theorem crossing_add_separations30 (S : Configuration 30) (general : GeneralPosition S) :
    crossingCount S + (∑ e ∈ edges 30, (leftSide S e).card * (rightSide S e).card) = 82215 := by
  classical
  rw [crossingCount_eq_sum S general, ← sum_separations S, ← sumCrossingPairings,
    ← sumCrossingPairings]
  simp only [sumQuadruples_eq _ (List.pairwise_lt_finRange _), List.toFinset_finRange,
    ← Finset.sum_add_distrib]
  have hconstant : (∑ _q ∈ sortedQuads (Finset.univ : Finset (Fin 30)), (3 : ℕ)) = 82215 := by
    have hsum := sumQuadruples_eq (List.finRange 30) (List.pairwise_lt_finRange 30)
      (fun _ _ _ _ => 3)
    rw [List.toFinset_finRange] at hsum
    rw [← hsum]
    decide +kernel
  rw [← hconstant]
  apply Finset.sum_congr rfl
  rintro ⟨a, b, c, d⟩ h
  rcases (mem_sortedQuads a b c d).1 h with ⟨hab, hbc, hcd⟩
  exact quadruple_accounting S general a b c d hab hbc hcd

/-- The two open sides partition the labels other than the two endpoints. -/
theorem sideCard_add30 (S : Configuration 30) (general : GeneralPosition S)
    {e : Edge 30} (he : e ∈ edges 30) : (leftSide S e).card + (rightSide S e).card = 28 := by
  classical
  rcases e with ⟨a, b⟩
  have hab := (Finset.mem_filter.mp he).2
  have dis : Disjoint (leftSide S (a, b)) (rightSide S (a, b)) := by
    apply Finset.disjoint_left.mpr
    intro k hp hn
    exact (not_lt_of_gt (Finset.mem_filter.mp hp).2) (Finset.mem_filter.mp hn).2
  have sides : leftSide S (a, b) ∪ rightSide S (a, b) =
      (Finset.univ.erase a).erase b := by
    ext k
    simp only [Finset.mem_union, leftSide, rightSide, Finset.mem_filter,
      Finset.mem_erase, Finset.mem_univ, true_and, and_true]
    constructor
    · intro sign
      refine ⟨?_, ?_⟩ <;> intro eq <;> subst k <;>
        simp [orientation_first, orientation_second] at sign
    · rintro ⟨hkb, hka⟩
      exact (lt_or_gt_of_ne (general.2 a b k hab.ne hka.symm hkb.symm)).symm
  rw [← Finset.card_union_of_disjoint dis, sides,
    Finset.card_erase_of_mem (by simp [hab.ne.symm]),
    Finset.card_erase_of_mem (Finset.mem_univ _)]
  decide

end HalvingLines
