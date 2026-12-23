module

public import HalvingLinesStripRotation

@[expose] public section


namespace HalvingLines
open AllowableHalfPeriod
open scoped BigOperators
set_option maxRecDepth 5000
set_option maxHeartbeats 700000

/-- The only finite input to the trace argument. Each of the four
instances is supplied by a kernel-checked strip certificate. -/
def StripTargetBound30 : Prop :=
  ∀ (layout : Fin 4) (start reward : ℕ),
    StripPath30 layout start (stripPack30 10 (stripTargetDigits30 layout)) reward → reward ≤ 7

theorem AC_strip_graph_bound30 (certified : StripTargetBound30)
    (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace)
    (tight : TightCriticalProfile30 trace) (layout : Fin 4)
    (common : StripCommonLayout30 trace blocks tight layout) :
    (stripOutArcs30 layout (firstTenCenterGraph trace false)).card +
      (stripInArcs30 layout (firstTenCenterGraph trace.mirror false)).card ≤ 7 := by
  have path := AC_strip_trace_path30 trace blocks tight layout
    (AC_strip_source_digits30 trace blocks tight layout (common 0))
    (AC_strip_target_digits30 trace blocks tight layout (common 2))
  rw [AC_strip_target_code30 trace blocks tight layout (common 2)] at path
  exact (AC_strip_graph_count_le_reward30 trace blocks tight layout (common 0) (common 2)).trans
    (certified layout _ _ path)

theorem strip_low_rank_degree_sum30 (arcs : RankArcs) :
    (arcs.filter fun e => e.1.val < 5).card = rankOut arcs 3 + rankOut arcs 4 + rankBottomContribution arcs := by
  change (arcs.filter fun e => e.1.val < 5).card = rankOut arcs 3 + rankOut arcs 4 +
    (arcs.filter fun e => e.1.val < 3).card
  unfold rankOut
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, Finset.card_filter,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e he
  have table : ∀ i : Fin 10, (if i.val < 5 then 1 else 0 : ℕ) =
      (if i = 3 then 1 else 0) + (if i = 4 then 1 else 0) + (if i.val < 3 then 1 else 0) := by
    decide +kernel
  exact table e.1

theorem strip_graph_card_bound30 (layout : Fin 4) (V : AllowableHalfPeriod30) :
    (firstTenCenterGraph V false).card ≤ 11 +
      (stripOutArcs30 layout (firstTenCenterGraph V false)).card +
      (stripInArcs30 layout (firstTenCenterGraph V false)).card := by
  let G := firstTenCenterGraph V false
  have desc := firstTenCenterGraph_descending V false
  have allow := firstTenCenterGraph_allowance V false
  have high := rank_high_bound11 G desc allow
  have total := rank_components G desc
  have low := strip_low_rank_degree_sum30 G
  have split := strip_low_graph_partition30 layout G desc
  change G.card ≤ 11 + (stripOutArcs30 layout G).card + (stripInArcs30 layout G).card
  omega

theorem strip_rotated_graph_successor30 (trace : AllowableHalfPeriod30)
    (blocks : ThreeBlockHalfPeriod30 trace) (tight : TightCriticalProfile30 trace) (c : Color) :
    firstTenCenterGraph (colorLeftView30 (trace.shift (colorRotationStep30 trace blocks))
      (rotateBlocks30 trace blocks) c).view false =
      firstTenCenterGraph (colorLeftView30 trace blocks (c + 1)).view false := by
  fin_cases c
  · exact strip_rotated_rank_graph30 trace blocks tight 1
  · exact strip_rotated_rank_graph30 trace blocks tight 2
  · exact strip_rotated_rank_graph30 trace blocks tight 0

theorem strip_three_handoff_bounds30 (certified : StripTargetBound30)
    (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace)
    (tight : TightCriticalProfile30 trace) (layout : Fin 4)
    (common : StripCommonLayout30 trace blocks tight layout) :
    ∑ c : Color,
      ((stripOutArcs30 layout (firstTenCenterGraph (colorLeftView30 trace blocks c).view false)).card +
        (stripInArcs30 layout (firstTenCenterGraph (colorLeftView30 trace blocks c).view false)).card) ≤ 21 := by
  let R := trace.shift (colorRotationStep30 trace blocks)
  let rb := rotateBlocks30 trace blocks
  let rt := rotated_tight_profile30 trace blocks tight
  have rc := strip_rotated_common_layout30 trace blocks tight layout common
  let R2 := R.shift (colorRotationStep30 R rb)
  let r2b := rotateBlocks30 R rb
  let r2t := rotated_tight_profile30 R rb rt
  have r2c := strip_rotated_common_layout30 R rb rt layout rc
  have a := AC_strip_graph_bound30 certified trace blocks tight layout common
  have b := AC_strip_graph_bound30 certified R rb rt layout rc
  have d := AC_strip_graph_bound30 certified R2 r2b r2t layout r2c
  change (stripOutArcs30 layout (firstTenCenterGraph (colorLeftView30 R rb 0).view false)).card +
    (stripInArcs30 layout (firstTenCenterGraph (colorLeftView30 R rb 2).view false)).card ≤ 7 at b
  rw [strip_rotated_graph_successor30 trace blocks tight 0, strip_rotated_graph_successor30 trace blocks tight 2] at b
  change (stripOutArcs30 layout (firstTenCenterGraph (colorLeftView30 R2 r2b 0).view false)).card +
    (stripInArcs30 layout (firstTenCenterGraph (colorLeftView30 R2 r2b 2).view false)).card ≤ 7 at d
  rw [strip_rotated_graph_successor30 R rb rt 0, strip_rotated_graph_successor30 R rb rt 2] at d
  change (stripOutArcs30 layout (firstTenCenterGraph (colorLeftView30 R rb 1).view false)).card +
    (stripInArcs30 layout (firstTenCenterGraph (colorLeftView30 R rb 0).view false)).card ≤ 7 at d
  rw [strip_rotated_graph_successor30 trace blocks tight 1, strip_rotated_graph_successor30 trace blocks tight 0] at d
  change (stripOutArcs30 layout (firstTenCenterGraph (colorLeftView30 trace blocks 0).view false)).card +
    (stripInArcs30 layout (firstTenCenterGraph (colorLeftView30 trace blocks 2).view false)).card ≤ 7 at a
  change (stripOutArcs30 layout (firstTenCenterGraph (colorLeftView30 trace blocks 1).view false)).card +
    (stripInArcs30 layout (firstTenCenterGraph (colorLeftView30 trace blocks 0).view false)).card ≤ 7 at b
  change (stripOutArcs30 layout (firstTenCenterGraph (colorLeftView30 trace blocks 2).view false)).card +
    (stripInArcs30 layout (firstTenCenterGraph (colorLeftView30 trace blocks 1).view false)).card ≤ 7 at d
  rw [Fin.sum_univ_three]
  omega

theorem strip_common_layout_of_above_target30 (trace : AllowableHalfPeriod30)
    (blocks : ThreeBlockHalfPeriod30 trace) (tight : TightCriticalProfile30 trace)
    (high : 54 < ∑ c : Color, monochromaticMiddleCount trace blocks c) :
    ∃ layout : Fin 4, StripCommonLayout30 trace blocks tight layout := by
  obtain ⟨pattern, member, all⟩ := tight_above_target_template_reduction30 trace blocks tight high
  have representative : ∃ layout : Fin 4, stripLayoutLeftTriple30 layout = pattern := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at member
    rcases member with h | h | h | h
    · exact ⟨2, h.symm⟩
    · exact ⟨3, h.symm⟩
    · exact ⟨1, h.symm⟩
    · exact ⟨0, h.symm⟩
  obtain ⟨layout, eq⟩ := representative
  refine ⟨layout, ?_⟩
  intro c
  rw [eq]
  exact (all c).1

theorem strip_monochromatic_total_bound30 (certified : StripTargetBound30)
    (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace)
    (tight : TightCriticalProfile30 trace) :
    (∑ c : Color, monochromaticMiddleCount trace blocks c) ≤ 54 := by
  by_contra! high
  obtain ⟨layout, common⟩ := strip_common_layout_of_above_target30 trace blocks tight high
  have lows := strip_three_handoff_bounds30 certified trace blocks tight layout common
  have perColor (c : Color) : monochromaticMiddleCount trace blocks c ≤ 11 +
      (stripOutArcs30 layout (firstTenCenterGraph (colorLeftView30 trace blocks c).view false)).card +
      (stripInArcs30 layout (firstTenCenterGraph (colorLeftView30 trace blocks c).view false)).card := by
    have count := (colorLeftView30 trace blocks c).graph_card false
    change (firstTenCenterGraph (colorLeftView30 trace blocks c).view false).card = monochromaticMiddleCount trace blocks c at count
    rw [← count]
    exact strip_graph_card_bound30 layout _
  have a := perColor 0
  have b := perColor 1
  have c := perColor 2
  rw [Fin.sum_univ_three] at high lows
  omega

theorem strip_score_exclusion30 (certified : StripTargetBound30) : TightHighScoreExclusion30 := by
  intro trace blocks tight bad
  have total := strip_monochromatic_total_bound30 certified trace blocks tight
  obtain ⟨perm, member⟩ := bad
  have sum : (∑ c : Color, monochromaticMiddleCount trace blocks (perm c)) =
      ∑ c : Color, monochromaticMiddleCount trace blocks c := Equiv.sum_comp perm _
  rw [Fin.sum_univ_three] at sum
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at member
  rcases member with h | h | h | h <;> omega

end HalvingLines
