module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Prod

@[expose] public section

set_option backward.privateInPublic true


namespace HalvingLines

open scoped BigOperators

abbrev RankArcs := Finset (Fin 10 × Fin 10)

/-- The tail has strictly larger rank than the head. -/
def DescendingArcs (arcs : RankArcs) : Prop := ∀ e ∈ arcs, e.2 < e.1

def rankOut (arcs : RankArcs) (i : Fin 10) : ℕ := (arcs.filter fun e => e.1 = i).card
def rankIn (arcs : RankArcs) (i : Fin 10) : ℕ := (arcs.filter fun e => e.2 = i).card

def RankAllowance (arcs : RankArcs) (m : ℕ) : Prop := ∀ i, rankOut arcs i ≤ m + rankIn arcs i

private def allDescending : RankArcs := Finset.univ.filter fun e => e.2 < e.1

private def topRanks (threshold : ℕ) : Finset (Fin 10) :=
  Finset.univ.filter fun i => threshold ≤ i.val

private theorem degree_sum (arcs : RankArcs) (f : Fin 10 × Fin 10 → Fin 10)
    (ranks : Finset (Fin 10)) :
    (∑ i ∈ ranks, (arcs.filter fun e => f e = i).card) =
      (arcs.filter fun e => f e ∈ ranks).card := by
  have hm : (↑(arcs.filter fun e => f e ∈ ranks) : Set (Fin 10 × Fin 10)).MapsTo f ranks := by
    intro e he
    exact (Finset.mem_filter.mp he).2
  rw [Finset.card_eq_sum_card_fiberwise hm]
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  ext e
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨he, eq⟩
    exact ⟨⟨he, eq ▸ hi⟩, eq⟩
  · rintro ⟨⟨he, _⟩, eq⟩
    exact ⟨he, eq⟩

private def highArcs (arcs : RankArcs) (k : ℕ) : RankArcs :=
  arcs.filter fun e => e.2 ∈ topRanks k

private def cutArcs (arcs : RankArcs) (k : ℕ) : RankArcs :=
  (arcs.filter fun e => e.1 ∈ topRanks k).filter fun e => e.2 ∉ topRanks k

private def lowArcs (arcs : RankArcs) (k : ℕ) : RankArcs :=
  arcs.filter fun e => e.1 ∉ topRanks k

private theorem highHead_implies_highTail (arcs : RankArcs) (desc : DescendingArcs arcs)
    (k : ℕ) {e : Fin 10 × Fin 10} (he : e ∈ arcs) (h : e.2 ∈ topRanks k) :
    e.1 ∈ topRanks k := by
  have he' := desc e he
  simp only [topRanks, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
  omega

private theorem split_high_tails (arcs : RankArcs) (desc : DescendingArcs arcs) (k : ℕ) :
    (arcs.filter fun e => e.1 ∈ topRanks k).card = (highArcs arcs k).card + (cutArcs arcs k).card := by
  have eq : (arcs.filter fun e => e.1 ∈ topRanks k).filter (fun e => e.2 ∈ topRanks k) =
      highArcs arcs k := by
    ext e
    simp only [highArcs, Finset.mem_filter]
    constructor
    · rintro ⟨⟨h, _⟩, hh⟩
      exact ⟨h, hh⟩
    · rintro ⟨h, hh⟩
      exact ⟨⟨h, highHead_implies_highTail arcs desc k h hh⟩, hh⟩
  rw [← eq, cutArcs, Finset.card_filter_add_card_filter_not]

/-- Summing the degree inequality over an upper set bounds the arcs that
leave that set. Arcs inside the upper set cancel. -/
theorem rank_cut_bound (arcs : RankArcs) (desc : DescendingArcs arcs)
    (m k : ℕ) (allow : RankAllowance arcs m) : (cutArcs arcs k).card ≤ m * (topRanks k).card := by
  have h : (∑ v ∈ topRanks k, rankOut arcs v) ≤
      ∑ v ∈ topRanks k, (m + rankIn arcs v) := Finset.sum_le_sum fun v _ => allow v
  rw [Finset.sum_add_distrib] at h
  simp only [rankOut, rankIn, degree_sum, Finset.sum_const] at h
  rw [split_high_tails arcs desc k] at h
  change (highArcs arcs k).card + (cutArcs arcs k).card ≤
    (topRanks k).card * m + (highArcs arcs k).card at h
  rw [Nat.mul_comm (topRanks k).card m] at h
  omega

private theorem partition_rank_arcs (arcs : RankArcs) (desc : DescendingArcs arcs) (k : ℕ) :
    arcs.card = (highArcs arcs k).card + (cutArcs arcs k).card + (lowArcs arcs k).card := by
  rw [← split_high_tails arcs desc k, lowArcs, Finset.card_filter_add_card_filter_not]

private theorem descending_subset (arcs : RankArcs) (desc : DescendingArcs arcs) :
    arcs ⊆ allDescending := by
  intro e he
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, desc e he⟩

/-- The three outer layers of the middle third, indexed from outside in. -/
def outerRankDepth (r : Fin 3) : ℕ := 11 + r.val

def outerRankThreshold (r : Fin 3) : ℕ := 9 - r.val

def outerRankRequired (r : Fin 3) : ℕ := (r.val + 1) * (r.val + 2)

theorem outer_rank_card_and_equality (arcs : RankArcs) (r : Fin 3) (desc : DescendingArcs arcs)
    (allow : RankAllowance arcs (29 - 2 * outerRankDepth r)) :
    arcs.card ≤ 45 - outerRankRequired r ∧
      (arcs.card = 45 - outerRankRequired r →
        ∀ a b : Fin 10, b < a → a.val < outerRankThreshold r → (a, b) ∈ arcs) := by
  let k := outerRankThreshold r
  have cut := rank_cut_bound arcs desc (29 - 2 * outerRankDepth r) k allow
  have head := Finset.card_le_card (Finset.filter_subset_filter
    (p := fun e => e.2 ∈ topRanks k) (descending_subset arcs desc))
  have tailSub : lowArcs arcs k ⊆ lowArcs allDescending k :=
    Finset.filter_subset_filter _ (descending_subset arcs desc)
  have tail := Finset.card_le_card tailSub
  have split := partition_rank_arcs arcs desc k
  have table : ∀ s : Fin 3,
      (highArcs allDescending (outerRankThreshold s)).card +
        (29 - 2 * outerRankDepth s) * (topRanks (outerRankThreshold s)).card +
        (lowArcs allDescending (outerRankThreshold s)).card =
        45 - outerRankRequired s := by decide +kernel
  have total := table r
  change (highArcs allDescending k).card + (29 - 2 * outerRankDepth r) * (topRanks k).card + (lowArcs allDescending k).card = _ at total
  change (highArcs arcs k).card ≤ (highArcs allDescending k).card at head
  refine ⟨by omega, ?_⟩
  intro equal a b ba aLow
  have card : (lowArcs allDescending k).card ≤ (lowArcs arcs k).card := by omega
  have lowComplete := Finset.eq_of_subset_of_card_le tailSub card
  have belongs : (a, b) ∈ lowArcs allDescending k := by
    simpa [lowArcs, allDescending, topRanks] using And.intro ba (Nat.not_le.mpr aLow)
  rw [← lowComplete] at belongs
  exact (Finset.mem_filter.mp belongs).1

private theorem high_four_bound (arcs : RankArcs) (desc : DescendingArcs arcs) :
    (highArcs arcs 6).card ≤ 6 := by
  have h := Finset.card_le_card (Finset.filter_subset_filter
    (p := fun e => e.2 ∈ topRanks 6) (descending_subset arcs desc))
  exact h.trans_eq (by decide +kernel)

private theorem low_six_bound (arcs : RankArcs) (desc : DescendingArcs arcs) :
    (lowArcs arcs 6).card ≤ 15 := by
  have h := Finset.card_le_card (Finset.filter_subset_filter
    (p := fun e => e.1 ∉ topRanks 6) (descending_subset arcs desc))
  exact h.trans_eq (by decide +kernel)

/-- The four-position center permits at most 33 arcs per color. -/
theorem rank_arc_bound33 (arcs : RankArcs) (desc : DescendingArcs arcs)
    (allow : RankAllowance arcs 3) : arcs.card ≤ 33 := by
  have ha := high_four_bound arcs desc
  have hb := rank_cut_bound arcs desc 3 6 allow
  have hc := low_six_bound arcs desc
  have ht : (topRanks 6).card = 4 := by decide +kernel
  rw [ht] at hb
  rw [partition_rank_arcs arcs desc 6]
  omega

/-- Equality in the 33-arc bound forces all six arcs among the highest four
ranks, the finite conclusion used in Lemma 13. -/
theorem top_four_complete_of_rank33 (arcs : RankArcs) (desc : DescendingArcs arcs)
    (allow : RankAllowance arcs 3) (size : arcs.card = 33) (a b : Fin 10)
    (hba : b < a) (hb : 6 ≤ b.val) : (a, b) ∈ arcs := by
  have ha := high_four_bound arcs desc
  have hcut := rank_cut_bound arcs desc 3 6 allow
  have hc := low_six_bound arcs desc
  have ht : (topRanks 6).card = 4 := by decide +kernel
  rw [ht] at hcut
  have split := partition_rank_arcs arcs desc 6
  have hh : (highArcs arcs 6).card = 6 := by omega
  have sub : highArcs arcs 6 ⊆ highArcs allDescending 6 :=
    Finset.filter_subset_filter _ (descending_subset arcs desc)
  have full : highArcs arcs 6 = highArcs allDescending 6 :=
    Finset.eq_of_subset_of_card_le sub (by rw [hh]; decide +kernel)
  have mem : (a, b) ∈ highArcs allDescending 6 := by
    simp [highArcs, allDescending, topRanks, hba, hb]
  rw [← full] at mem
  exact (Finset.mem_filter.mp mem).1

private theorem in_bound (arcs : RankArcs) (desc : DescendingArcs arcs) (v : Fin 10) :
    rankIn arcs v ≤ 9 - v.val := by
  have h := Finset.card_le_card (Finset.filter_subset_filter (p := fun e => e.2 = v)
    (descending_subset arcs desc))
  have hh : ∀ i : Fin 10, rankIn allDescending i = 9 - i.val := by decide +kernel
  exact h.trans_eq (hh v)

private theorem out_high_five_bound (arcs : RankArcs) (desc : DescendingArcs arcs)
    (allow : RankAllowance arcs 1) : (highArcs arcs 5).card ≤ 6 := by
  have eq : (highArcs arcs 5).card = ∑ v ∈ topRanks 5, rankOut (highArcs arcs 5) v := by
    have h := (degree_sum (highArcs arcs 5) Prod.fst (topRanks 5)).symm
    unfold rankOut
    rw [← h]
    congr 1
    ext e
    simp only [Finset.mem_filter]
    constructor
    · intro he
      have hh := Finset.mem_filter.mp he
      exact ⟨he, highHead_implies_highTail arcs desc 5 hh.1 hh.2⟩
    · exact fun a => a.1
  rw [eq]
  have bound (v : Fin 10) : rankOut (highArcs arcs 5) v ≤ min (v.val - 5) (1 + (9 - v.val)) := by
    apply le_min
    · have h := Finset.card_le_card (Finset.filter_subset_filter (p := fun e => e.1 = v)
        (Finset.filter_subset_filter (p := fun e => e.2 ∈ topRanks 5) (descending_subset arcs desc)))
      have hh : ∀ i : Fin 10, rankOut (highArcs allDescending 5) i = i.val - 5 := by decide +kernel
      exact h.trans_eq (hh v)
    · have h := Finset.card_le_card (Finset.filter_subset_filter (p := fun e => e.1 = v)
        (Finset.filter_subset _ _ : highArcs arcs 5 ⊆ arcs))
      exact h.trans ((allow v).trans (Nat.add_le_add_left (in_bound arcs desc v) 1))
  have s := Finset.sum_le_sum (s := topRanks 5) (fun v _ => bound v)
  exact s.trans_eq (by decide +kernel)

private def bottomArcs (arcs : RankArcs) : RankArcs := arcs.filter fun e => e.1.val < 3

private theorem bottom_three_bound (arcs : RankArcs) (desc : DescendingArcs arcs) :
    (bottomArcs arcs).card ≤ 3 := by
  have h := Finset.card_le_card (Finset.filter_subset_filter (p := fun e => e.1.val < 3)
    (descending_subset arcs desc))
  exact h.trans_eq (by decide +kernel)

private theorem split_low_five (arcs : RankArcs) :
    (lowArcs arcs 5).card = rankOut arcs 3 + rankOut arcs 4 + (bottomArcs arcs).card := by
  have hmid := degree_sum arcs Prod.fst ({3, 4} : Finset (Fin 10))
  have middle : (arcs.filter fun e => e.1 ∈ ({3, 4} : Finset (Fin 10))).card =
      rankOut arcs 3 + rankOut arcs 4 := by
    rw [← hmid]
    simp [rankOut]
  have hcut : (lowArcs arcs 5).filter (fun e => e.1 ∈ ({3, 4} : Finset (Fin 10))) =
      arcs.filter (fun e => e.1 ∈ ({3, 4} : Finset (Fin 10))) := by
    ext e
    simp only [lowArcs, topRanks, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨he, _⟩, h⟩
      exact ⟨he, h⟩
    · rintro ⟨he, h⟩
      exact ⟨⟨he, by rcases h with h | h <;> rw [h] <;> decide⟩, h⟩
  have hbottom : (lowArcs arcs 5).filter (fun e => e.1 ∉ ({3, 4} : Finset (Fin 10))) =
      bottomArcs arcs := by
    ext e
    simp only [lowArcs, topRanks, bottomArcs, Finset.mem_filter, Finset.mem_univ, true_and]
    have test : ∀ i : Fin 10, (¬5 ≤ i.val) ∧ i ∉ ({3, 4} : Finset (Fin 10)) ↔ i.val < 3 := by
      decide +kernel
    simp only [and_assoc, test]
  rw [← Finset.card_filter_add_card_filter_not (s := lowArcs arcs 5)
    (fun e => e.1 ∈ ({3, 4} : Finset (Fin 10))), hcut, hbottom, middle]

/-- Given the two middle-rank degree bounds from the entry analysis, the
one-position center has at most 19 monochromatic swaps per color. -/
theorem rank_arc_bound19 (arcs : RankArcs) (desc : DescendingArcs arcs)
    (allow : RankAllowance arcs 1) (middle : rankOut arcs 3 + rankOut arcs 4 ≤ 5) : arcs.card ≤ 19 := by
  have ha := out_high_five_bound arcs desc allow
  have hb := rank_cut_bound arcs desc 1 5 allow
  have hc := bottom_three_bound arcs desc
  have ht : (topRanks 5).card = 5 := by decide +kernel
  rw [ht] at hb
  rw [partition_rank_arcs arcs desc 5, split_low_five]
  omega

/-- Equality in the 19-arc bound saturates the high, middle and low parts. -/
theorem rank_arc_bound19_saturation (arcs : RankArcs) (desc : DescendingArcs arcs)
    (allow : RankAllowance arcs 1) (middle : rankOut arcs 3 + rankOut arcs 4 ≤ 5)
    (size : arcs.card = 19) :
    (highArcs arcs 5).card + (cutArcs arcs 5).card = 11 ∧
      rankOut arcs 3 + rankOut arcs 4 = 5 ∧ (bottomArcs arcs).card = 3 := by
  have ha := out_high_five_bound arcs desc allow
  have hb := rank_cut_bound arcs desc 1 5 allow
  have hc := bottom_three_bound arcs desc
  have ht : (topRanks 5).card = 5 := by decide +kernel
  rw [ht] at hb
  rw [partition_rank_arcs arcs desc 5, split_low_five] at size
  omega

def rankHighContribution (arcs : RankArcs) : ℕ := (highArcs arcs 5).card + (cutArcs arcs 5).card

def rankBottomContribution (arcs : RankArcs) : ℕ := (bottomArcs arcs).card

theorem rank_high_bound11 (arcs : RankArcs) (desc : DescendingArcs arcs)
    (allow : RankAllowance arcs 1) : rankHighContribution arcs ≤ 11 := by
  have ha := out_high_five_bound arcs desc allow
  have hb := rank_cut_bound arcs desc 1 5 allow
  have ht : (topRanks 5).card = 5 := by decide +kernel
  rw [ht] at hb
  unfold rankHighContribution
  omega

theorem rank_bottom_bound3 (arcs : RankArcs) (desc : DescendingArcs arcs) :
    rankBottomContribution arcs ≤ 3 := bottom_three_bound arcs desc

theorem rank_bottom_complete (arcs : RankArcs) (desc : DescendingArcs arcs)
    (exactThree : rankBottomContribution arcs = 3) :
    ∀ a b : Fin 10, a.val < 3 → b < a → (a, b) ∈ arcs := by
  have sub : bottomArcs arcs ⊆ bottomArcs allDescending :=
    Finset.filter_subset_filter _ (descending_subset arcs desc)
  have card : (bottomArcs allDescending).card = 3 := by decide +kernel
  have eq : bottomArcs arcs = bottomArcs allDescending :=
    Finset.eq_of_subset_of_card_le sub (card.trans exactThree.symm).le
  intro a b low ba
  have mem : (a, b) ∈ bottomArcs allDescending :=
    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ba⟩, low⟩
  rw [← eq] at mem
  exact (Finset.mem_filter.mp mem).1

theorem rank_components (arcs : RankArcs) (desc : DescendingArcs arcs) :
    arcs.card = rankHighContribution arcs + rankOut arcs 3 + rankOut arcs 4 +
      rankBottomContribution arcs := by
  rw [partition_rank_arcs arcs desc 5, split_low_five]
  simp only [rankHighContribution, rankBottomContribution, Nat.add_assoc]

end HalvingLines
