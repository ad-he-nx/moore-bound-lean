module

public import HalvingLinesRound3Final
public import HalvingLinesSweep
public import HalvingLinesThreeBlocks
public import HalvingLinesRankDigraph

@[expose] public section

set_option backward.privateInPublic true


namespace HalvingLines

open scoped BigOperators

private def monoWeight (target gate : Fin 29) (a b c : Color) : ℕ :=
  if gate = target ∧ a = c ∧ b = c then 1 else 0

def monochromaticGateCount (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace)
    (g : Fin 29) (c : Color) : ℕ :=
  ∑ t : Fin 435, monoWeight g (trace.gate t)
    (blocks.color (trace.order t.castSucc (trace.gate t).castSucc))
    (blocks.color (trace.order t.castSucc (trace.gate t).succ)) c

def monochromaticMiddleCount (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace)
    (c : Color) : ℕ := monochromaticGateCount trace blocks 14 c

private theorem gate_weight_partition (target gate : Fin 29) (a b : Color) :
    (if gate = target then 1 else 0 : ℕ) =
      (if gate = target ∧ a ≠ b then 1 else 0) + ∑ c : Color, monoWeight target gate a b c := by
  revert target gate a b
  decide +kernel

def gateCount (trace : AllowableHalfPeriod30) (g : Fin 29) : ℕ :=
  (Finset.univ.filter fun t => trace.gate t = g).card

theorem gate_partition_three_blocks (trace : AllowableHalfPeriod30)
    (blocks : ThreeBlockHalfPeriod30 trace) (g : Fin 29) :
    gateCount trace g = (∑ t : Fin 435, bichromaticGateWeight trace blocks g t) +
      ∑ c : Color, monochromaticGateCount trace blocks g c := by
  rw [gateCount, Finset.card_filter]
  calc
    _ = (∑ t : Fin 435, bichromaticGateWeight trace blocks g t) +
        (∑ t : Fin 435, ∑ c : Color, monoWeight g (trace.gate t)
          (blocks.color (trace.order t.castSucc (trace.gate t).castSucc))
          (blocks.color (trace.order t.castSucc (trace.gate t).succ)) c) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro t _
        exact gate_weight_partition _ _ _ _
    _ = _ := by
      rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 435)))]
      rfl

/-- The halving swaps split into fifteen bichromatic swaps and the three
within-color counts. -/
theorem middle_gate_partition_three_blocks (trace : AllowableHalfPeriod30)
    (blocks : ThreeBlockHalfPeriod30 trace) :
    middleGateCount trace = 15 + ∑ c : Color, monochromaticMiddleCount trace blocks c := by
  have h := gate_partition_three_blocks trace blocks 14
  rw [bichromatic_middle_count trace blocks] at h
  exact h

/-- The two orientations of the cyclic order in the terminal cases. -/
def nextColor (backwards : Bool) (c : Color) : Color := if backwards then c + 2 else c + 1

/-- In both terminal cases, a color with 19, or a restricted color with 18,
forces a restriction on the next color. The restricted counts are at most 18. -/
theorem cyclic_three_scores_le54 (backwards : Bool) (score : Color → ℕ) (restricted : Color → Prop)
    (cap : ∀ c, score c ≤ 19)
    (restricted_cap : ∀ c, restricted c → score c ≤ 18)
    (propagate : ∀ c, (score c = 19 ∨ (score c = 18 ∧ restricted c)) → restricted (nextColor backwards c)) :
    (∑ c : Color, score c) ≤ 54 := by
  have cap0 := cap 0
  have cap1 := cap 1
  have cap2 := cap 2
  have r0 := restricted_cap 0
  have r1 := restricted_cap 1
  have r2 := restricted_cap 2
  have p0 := propagate 0
  have p1 := propagate 1
  have p2 := propagate 2
  clear cap restricted_cap propagate
  cases backwards
  · change (score 0 = 19 ∨ score 0 = 18 ∧ restricted 0) → restricted 1 at p0
    change (score 1 = 19 ∨ score 1 = 18 ∧ restricted 1) → restricted 2 at p1
    change (score 2 = 19 ∨ score 2 = 18 ∧ restricted 2) → restricted 0 at p2
    rw [Fin.sum_univ_three]
    by_cases h0 : restricted 0 <;> by_cases h1 : restricted 1 <;>
      by_cases h2 : restricted 2 <;> simp_all <;> omega
  · change (score 0 = 19 ∨ score 0 = 18 ∧ restricted 0) → restricted 2 at p0
    change (score 1 = 19 ∨ score 1 = 18 ∧ restricted 1) → restricted 0 at p1
    change (score 2 = 19 ∨ score 2 = 18 ∧ restricted 2) → restricted 1 at p2
    rw [Fin.sum_univ_three]
    by_cases h0 : restricted 0 <;> by_cases h1 : restricted 1 <;>
      by_cases h2 : restricted 2 <;> simp_all <;> omega

/-- One monochromatic middle-gate digraph for each of the three colors, with
the hypotheses supplied by the entry analysis for the terminal templates. -/
structure ColorRankData (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace) where
  arcs : Color → RankArcs
  descending (c : Color) : DescendingArcs (arcs c)
  allowance (c : Color) : RankAllowance (arcs c) 1
  agrees (c : Color) : monochromaticMiddleCount trace blocks c = (arcs c).card
  flank_cap (c : Color) : rankOut (arcs c) 3 + rankOut (arcs c) 4 ≤ 5

def fourthScore {trace : AllowableHalfPeriod30} {blocks : ThreeBlockHalfPeriod30 trace}
    (ranks : ColorRankData trace blocks) (c : Color) : ℕ := rankOut (ranks.arcs c) 3

def fifthScore {trace : AllowableHalfPeriod30} {blocks : ThreeBlockHalfPeriod30 trace}
    (ranks : ColorRankData trace blocks) (c : Color) : ℕ := rankOut (ranks.arcs c) 4

def bottomScore {trace : AllowableHalfPeriod30} {blocks : ThreeBlockHalfPeriod30 trace}
    (ranks : ColorRankData trace blocks) (c : Color) : ℕ := rankBottomContribution (ranks.arcs c)

private theorem score_bound {trace : AllowableHalfPeriod30} {blocks : ThreeBlockHalfPeriod30 trace}
    (ranks : ColorRankData trace blocks) (c : Color) :
    monochromaticMiddleCount trace blocks c ≤ 11 + fourthScore ranks c +
      fifthScore ranks c + bottomScore ranks c := by
  rw [ranks.agrees, rank_components (ranks.arcs c) (ranks.descending c)]
  have h := rank_high_bound11 (ranks.arcs c) (ranks.descending c) (ranks.allowance c)
  dsimp [fourthScore, fifthScore, bottomScore]
  omega

private theorem score_bounds {trace : AllowableHalfPeriod30} {blocks : ThreeBlockHalfPeriod30 trace}
    (ranks : ColorRankData trace blocks) (c : Color) :
    fourthScore ranks c + fifthScore ranks c ≤ 5 ∧ bottomScore ranks c ≤ 3 :=
  ⟨ranks.flank_cap c, rank_bottom_bound3 (ranks.arcs c) (ranks.descending c)⟩

theorem monochromaticMiddleCount_le19_of_ranks {trace : AllowableHalfPeriod30}
    {blocks : ThreeBlockHalfPeriod30 trace} (ranks : ColorRankData trace blocks) (c : Color) :
    monochromaticMiddleCount trace blocks c ≤ 19 := by
  have total := score_bound ranks c
  obtain ⟨flank, bottom⟩ := score_bounds ranks c
  omega

/-- Quantitative consequence of Claim 24 for the cyclically normalized
entry templates of the first terminal case. -/
def CaseFourLinks {trace : AllowableHalfPeriod30} {blocks : ThreeBlockHalfPeriod30 trace}
    (ranks : ColorRankData trace blocks) (backwards : Bool) : Prop :=
  ∀ c, bottomScore ranks c = 3 →
    fourthScore ranks (nextColor backwards c) + fifthScore ranks (nextColor backwards c) ≤ 4

/-- Quantitative consequence of Claim 25 for the cyclically normalized
entry templates of the second terminal case. -/
def CaseThreeLinks {trace : AllowableHalfPeriod30} {blocks : ThreeBlockHalfPeriod30 trace}
    (ranks : ColorRankData trace blocks) (backwards : Bool) : Prop :=
  ∀ c, (monochromaticMiddleCount trace blocks c = 19 ∨
    (monochromaticMiddleCount trace blocks c = 18 ∧ bottomScore ranks c ≤ 2)) →
      bottomScore ranks (nextColor backwards c) ≤ 2

theorem case_four_sum_le54 {trace : AllowableHalfPeriod30} {blocks : ThreeBlockHalfPeriod30 trace}
    (ranks : ColorRankData trace blocks) (backwards : Bool) (links : CaseFourLinks ranks backwards) :
    (∑ c : Color, monochromaticMiddleCount trace blocks c) ≤ 54 := by
  apply cyclic_three_scores_le54 backwards _ (fun c => fourthScore ranks c + fifthScore ranks c ≤ 4)
  · intro c
    have h := score_bound ranks c
    obtain ⟨flank, bottom⟩ := score_bounds ranks c
    omega
  · intro c cut
    have h := score_bound ranks c
    obtain ⟨flank, bottom⟩ := score_bounds ranks c
    omega
  · intro c activate
    apply links c
    have h := score_bound ranks c
    obtain ⟨flank, bottom⟩ := score_bounds ranks c
    omega

theorem case_three_sum_le54 {trace : AllowableHalfPeriod30} {blocks : ThreeBlockHalfPeriod30 trace}
    (ranks : ColorRankData trace blocks) (backwards : Bool) (links : CaseThreeLinks ranks backwards) :
    (∑ c : Color, monochromaticMiddleCount trace blocks c) ≤ 54 := by
  apply cyclic_three_scores_le54 backwards _ (fun c => bottomScore ranks c ≤ 2)
  · intro c
    have h := score_bound ranks c
    obtain ⟨flank, bottom⟩ := score_bounds ranks c
    omega
  · intro c cut
    have h := score_bound ranks c
    obtain ⟨flank, bottom⟩ := score_bounds ranks c
    omega
  · exact links

/-- The trace-level input left by the published case analysis. It consists of
three counts at most 18, or one of the two normalized propagation cases. -/
def MonochromaticCaseData (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace) : Prop :=
  (∀ c, monochromaticMiddleCount trace blocks c ≤ 18) ∨
    ∃ (ranks : ColorRankData trace blocks) (backwards : Bool),
      CaseFourLinks ranks backwards ∨ CaseThreeLinks ranks backwards

theorem middleGateCount_le69_of_case_data (trace : AllowableHalfPeriod30)
    (blocks : ThreeBlockHalfPeriod30 trace) (cases : MonochromaticCaseData trace blocks) :
    middleGateCount trace ≤ 69 := by
  rw [middle_gate_partition_three_blocks trace blocks]
  have bound : (∑ c : Color, monochromaticMiddleCount trace blocks c) ≤ 54 := by
    rcases cases with all18 | ⟨ranks, backwards, links | links⟩
    · rw [Fin.sum_univ_three]
      have h0 := all18 0
      have h1 := all18 1
      have h2 := all18 2
      omega
    · exact case_four_sum_le54 ranks backwards links
    · exact case_three_sum_le54 ranks backwards links
  omega

def SameCriticalProfile30 (left right : AllowableHalfPeriod30) : Prop :=
  ∀ k : ℕ, criticalGateCount left k = criticalGateCount right k

def TightCriticalProfile30 (trace : AllowableHalfPeriod30) : Prop :=
  ∀ k : Fin 13, criticalGateCount trace (k.val + 1) = lowEdgeMinimum k.val

theorem tightCriticalProfile_near_minimum30 (S : Configuration 30) (general : GeneralPosition S)
    (near : crossingCount S ≤ 9726) (sweep : SweepRepresentation30 S) :
    TightCriticalProfile30 sweep.trace := by
  intro k
  simpa only [criticalGateCount, Nat.lt_succ_iff, ← profile_eq_gateCount S sweep] using
    low_edges_tight_near_minimum30 S general near k

private theorem middle_gate_complement (g : Fin 29) :
    gateSmallerSide g < 14 ↔ g ≠ 14 := by
  revert g
  decide +kernel

theorem middleGateCount_add_critical14 (trace : AllowableHalfPeriod30) :
    middleGateCount trace + criticalGateCount trace 14 = 435 := by
  unfold criticalGateCount middleGateCount
  simp only [middle_gate_complement]
  rw [Finset.card_filter_add_card_filter_not]
  simp

theorem middleGateCount_eq_of_sameCriticalProfile30 {left right : AllowableHalfPeriod30}
    (same : SameCriticalProfile30 left right) : middleGateCount left = middleGateCount right := by
  have h₁ := middleGateCount_add_critical14 left
  have h₂ := middleGateCount_add_critical14 right
  have h₃ := same 14
  omega

/-- Same-color swaps in the four-position center, at gates 13, 14 and 15. -/
def centerBandMonoCount (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace)
    (c : Color) : ℕ :=
  monochromaticGateCount trace blocks 13 c + monochromaticGateCount trace blocks 14 c +
    monochromaticGateCount trace blocks 15 c

private theorem centerBandIndicator (g : Fin 29) :
    (if ¬ gateSmallerSide g ≤ 12 then 1 else 0 : ℕ) =
      (if g = 13 then 1 else 0) + (if g = 14 then 1 else 0) + (if g = 15 then 1 else 0) := by
  revert g
  decide +kernel

private theorem centerBand_card (trace : AllowableHalfPeriod30) :
    (Finset.univ.filter fun t => ¬ gateSmallerSide (trace.gate t) ≤ 12).card =
      gateCount trace 13 + gateCount trace 14 + gateCount trace 15 := by
  simp only [gateCount, Finset.card_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  exact centerBandIndicator (trace.gate t)

/-- A tight profile leaves 144 swaps in the four-position center, of which
45 are bichromatic and 99 are monochromatic. -/
theorem tight_profile_center_band_mono99 (trace : AllowableHalfPeriod30)
    (blocks : ThreeBlockHalfPeriod30 trace) (tight : TightCriticalProfile30 trace) :
    (∑ c : Color, centerBandMonoCount trace blocks c) = 99 := by
  have h12 : criticalGateCount trace 13 = 291 := tight (12 : Fin 13)
  have band := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin 435))) (fun t => gateSmallerSide (trace.gate t) ≤ 12)
  change _ = (Finset.univ : Finset (Fin 435)).card at band
  have profile : (Finset.univ.filter fun t => gateSmallerSide (trace.gate t) ≤ 12).card =
      criticalGateCount trace 13 := by simp [criticalGateCount, Nat.lt_succ_iff]
  rw [Finset.card_univ, Fintype.card_fin, profile, h12, centerBand_card trace] at band
  have hb : (∑ t : Fin 435, bichromaticGateWeight trace blocks 13 t) +
      (∑ t : Fin 435, bichromaticGateWeight trace blocks 14 t) +
      (∑ t : Fin 435, bichromaticGateWeight trace blocks 15 t) = 45 := by
    simp only [bichromatic_gate_profile trace blocks]
    decide +kernel
  have h13 := gate_partition_three_blocks trace blocks 13
  have h14 := gate_partition_three_blocks trace blocks 14
  have h15 := gate_partition_three_blocks trace blocks 15
  change (∑ c : Color, centerBandMonoCount trace blocks c) = 99
  simp only [centerBandMonoCount, Finset.sum_add_distrib]
  omega

/-- Ranked digraphs for the swaps in the four-position center. -/
structure CenterBandRankData (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace) where
  arcs : Color → RankArcs
  descending (c : Color) : DescendingArcs (arcs c)
  allowance (c : Color) : RankAllowance (arcs c) 3
  agrees (c : Color) : centerBandMonoCount trace blocks c = (arcs c).card

/-- In the tight case the per-color cap is attained in every color. -/
theorem tight_profile_center_band_rank33 (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace)
    (tight : TightCriticalProfile30 trace) (ranks : CenterBandRankData trace blocks)
    (c : Color) : (ranks.arcs c).card = 33 := by
  have total := tight_profile_center_band_mono99 trace blocks tight
  simp only [ranks.agrees, Fin.sum_univ_three] at total
  have h0 := rank_arc_bound33 (ranks.arcs 0) (ranks.descending 0) (ranks.allowance 0)
  have h1 := rank_arc_bound33 (ranks.arcs 1) (ranks.descending 1) (ranks.allowance 1)
  have h2 := rank_arc_bound33 (ranks.arcs 2) (ranks.descending 2) (ranks.allowance 2)
  have exact0 : (ranks.arcs 0).card = 33 := by omega
  have exact1 : (ranks.arcs 1).card = 33 := by omega
  have exact2 : (ranks.arcs 2).card = 33 := by omega
  fin_cases c
  · exact exact0
  · exact exact1
  · exact exact2

/-- The six swaps among the top four ranks of each color must occur in the
four-position center, conditional on the ranked graph correspondence. -/
theorem tight_profile_top_four_complete (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace)
    (tight : TightCriticalProfile30 trace) (ranks : CenterBandRankData trace blocks)
    (c : Color) (a b : Fin 10) (hba : b < a) (hb : 6 ≤ b.val) : (a, b) ∈ ranks.arcs c :=
  top_four_complete_of_rank33 (ranks.arcs c) (ranks.descending c) (ranks.allowance c)
    (tight_profile_center_band_rank33 trace blocks tight ranks c) a b hba hb

/-- A graph whose degrees are the corresponding motion counts satisfies the
ranked allowance for an initially leftmost block. -/
theorem rank_allowance_of_firstTen_counts (trace : AllowableHalfPeriod30) (wide : Bool)
    (arcs : RankArcs) (label : Fin 10 → Fin 30)
    (first : ∀ i, initiallyFirstTen trace (label i))
    (outgoing : ∀ i, rankOut arcs i = firstTenMotionCount trace wide true (label i))
    (incoming : ∀ i, rankIn arcs i = firstTenMotionCount trace wide false (label i)) :
    RankAllowance arcs (centerWidth wide) := by
  intro i
  rw [outgoing, incoming]
  exact firstTen_motion_allowance trace wide (label i) (first i)

def firstTenLabel (trace : AllowableHalfPeriod30) (i : Fin 10) : Fin 30 :=
  trace.order 0 ⟨9 - i.val, by omega⟩

private def firstTenRank (trace : AllowableHalfPeriod30) (x : Fin 30) : Fin 10 :=
  ⟨9 - ((trace.order 0).symm x).val, by omega⟩

private theorem label_is_first (trace : AllowableHalfPeriod30) (i : Fin 10) :
    initiallyFirstTen trace (firstTenLabel trace i) := by
  unfold initiallyFirstTen firstTenLabel
  rw [Equiv.symm_apply_apply]
  change 9 - i.val < 10
  omega

private theorem label_rank_first (trace : AllowableHalfPeriod30) (x : Fin 30)
    (hx : initiallyFirstTen trace x) : firstTenLabel trace (firstTenRank trace x) = x := by
  unfold firstTenLabel firstTenRank
  conv_rhs => rw [← (trace.order 0).apply_symm_apply x]
  congr 1
  apply Fin.ext
  change 9 - (9 - ((trace.order 0).symm x).val) = ((trace.order 0).symm x).val
  unfold initiallyFirstTen at hx
  omega

private theorem rank_label_first (trace : AllowableHalfPeriod30) (i : Fin 10) :
    firstTenRank trace (firstTenLabel trace i) = i := by
  apply Fin.ext
  change 9 - ((trace.order 0).symm (trace.order 0 ⟨9 - i.val, by omega⟩)).val = i.val
  rw [Equiv.symm_apply_apply]
  change 9 - (9 - i.val) = i.val
  omega

theorem firstTenLabel_injective (trace : AllowableHalfPeriod30) : Function.Injective (firstTenLabel trace) :=
  fun _ _ eq => by simpa only [rank_label_first] using congrArg (firstTenRank trace) eq

theorem firstTenLabel_is_firstTen (trace : AllowableHalfPeriod30) (i : Fin 10) :
    initiallyFirstTen trace (firstTenLabel trace i) := label_is_first trace i

theorem exists_firstTenLabel (trace : AllowableHalfPeriod30) (x : Fin 30)
    (initial : initiallyFirstTen trace x) : ∃ i : Fin 10, firstTenLabel trace i = x :=
  ⟨firstTenRank trace x, label_rank_first trace x initial⟩

theorem firstTenLabel_top (trace : AllowableHalfPeriod30) : firstTenLabel trace 9 = trace.order 0 0 := rfl

open scoped Classical

private noncomputable def firstTenBandSteps (trace : AllowableHalfPeriod30) (start width : ℕ) : Finset (Fin 435) := by
  classical
  exact Finset.univ.filter fun t => inBandGates start width (trace.gate t) ∧
    initiallyFirstTen trace (swapEndpoint trace t false) ∧ initiallyFirstTen trace (swapEndpoint trace t true)

private def firstTenArc (trace : AllowableHalfPeriod30) (t : Fin 435) : Fin 10 × Fin 10 :=
  (firstTenRank trace (swapEndpoint trace t false), firstTenRank trace (swapEndpoint trace t true))

/-- The ranked graph obtained from the actual same-block swaps of the
initially leftmost ten labels. -/
noncomputable def firstTenBandGraph (trace : AllowableHalfPeriod30) (start width : ℕ) : RankArcs :=
  (firstTenBandSteps trace start width).image (firstTenArc trace)

private theorem firstTenArc_inj (trace : AllowableHalfPeriod30) (start width : ℕ) :
    Set.InjOn (firstTenArc trace) (↑(firstTenBandSteps trace start width) : Set (Fin 435)) := by
  intro i hi j hj eq
  have hi' := (Finset.mem_filter.mp hi).2
  have hj' := (Finset.mem_filter.mp hj).2
  have left := congrArg (fun e : Fin 10 × Fin 10 => firstTenLabel trace e.1) eq
  have right := congrArg (fun e : Fin 10 × Fin 10 => firstTenLabel trace e.2) eq
  change firstTenLabel trace (firstTenRank trace (swapEndpoint trace i false)) = _ at left
  change firstTenLabel trace (firstTenRank trace (swapEndpoint trace i true)) = _ at right
  simp only [firstTenArc, label_rank_first trace _ hi'.2.1, label_rank_first trace _ hj'.2.1] at left
  simp only [firstTenArc, label_rank_first trace _ hi'.2.2, label_rank_first trace _ hj'.2.2] at right
  apply trace.noRepeat
  change ({swapEndpoint trace i false, swapEndpoint trace i true} : Finset (Fin 30)) =
    {swapEndpoint trace j false, swapEndpoint trace j true}
  rw [left, right]

theorem firstTenBandGraph_descending (trace : AllowableHalfPeriod30) (start width : ℕ) :
    DescendingArcs (firstTenBandGraph trace start width) := by
  intro e he
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp he
  have hf := (Finset.mem_filter.mp ht).2.2
  have earlier := (precedes_at_interval_of_swap trace 0 (Fin.last 435) t (Nat.zero_le _) t.isLt).1
  change ((trace.order 0).symm (swapEndpoint trace t false)).val <
    ((trace.order 0).symm (swapEndpoint trace t true)).val at earlier
  change 9 - ((trace.order 0).symm (swapEndpoint trace t true)).val <
    9 - ((trace.order 0).symm (swapEndpoint trace t false)).val
  unfold initiallyFirstTen at hf
  omega

theorem firstTenLabel_position (trace : AllowableHalfPeriod30) (i : Fin 10) :
    (trace.position (firstTenLabel trace i) 0).val = 9 - i.val := by
  simp [AllowableHalfPeriod.position, firstTenLabel]

theorem firstTenBandGraph_mem_of_swap (trace : AllowableHalfPeriod30) (start width : ℕ)
    (a b : Fin 10) (ba : b < a) (t : Fin 435) (gate : inBandGates start width (trace.gate t))
    (pair : trace.swappedPair t = {firstTenLabel trace a, firstTenLabel trace b}) :
    (a, b) ∈ firstTenBandGraph trace start width := by
  have distinct : firstTenLabel trace a ≠ firstTenLabel trace b :=
    fun eq => (ne_of_gt ba) (firstTenLabel_injective trace eq)
  have endpoints : ({swapEndpoint trace t false, swapEndpoint trace t true} : Finset (Fin 30)) =
      {firstTenLabel trace a, firstTenLabel trace b} := pair
  have order : trace.position (firstTenLabel trace a) t.castSucc <
      trace.position (firstTenLabel trace b) t.castSucc := by
    apply (AllowableHalfPeriod.relative_order_before_swap trace t _ _ pair).mpr
    change (trace.position (firstTenLabel trace a) 0).val <
      (trace.position (firstTenLabel trace b) 0).val
    rw [firstTenLabel_position, firstTenLabel_position]
    omega
  have orientations := (unordered_pair_eq distinct).mp endpoints.symm
  have ordered : swapEndpoint trace t false = firstTenLabel trace a ∧
      swapEndpoint trace t true = firstTenLabel trace b := by
    rcases orientations with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · exact ⟨hl.symm, hr.symm⟩
    · rw [hl, hr] at order
      have impossible : (trace.gate t).succ < (trace.gate t).castSucc := by
        simpa [AllowableHalfPeriod.position, swapEndpoint] using order
      exact ((not_lt_of_ge (show (trace.gate t).castSucc ≤ (trace.gate t).succ from
        Nat.le_succ _)) impossible).elim
  refine Finset.mem_image.mpr ⟨t, ?_, ?_⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, gate,
      ordered.1 ▸ label_is_first trace a, ordered.2 ▸ label_is_first trace b⟩
  · simp [firstTenArc, ordered.1, ordered.2, rank_label_first]

theorem firstTenBandGraph_arc_occurs (trace : AllowableHalfPeriod30) (start width : ℕ)
    (a b : Fin 10) (arc : (a, b) ∈ firstTenBandGraph trace start width) :
    ∃ t : Fin 435, inBandGates start width (trace.gate t) ∧ trace.swappedPair t =
      {firstTenLabel trace a, firstTenLabel trace b} := by
  obtain ⟨t, ht, eq⟩ := Finset.mem_image.mp arc
  have gate := (Finset.mem_filter.mp ht).2
  have left := congrArg Prod.fst eq
  have right := congrArg Prod.snd eq
  change firstTenRank trace (swapEndpoint trace t false) = a at left
  change firstTenRank trace (swapEndpoint trace t true) = b at right
  refine ⟨t, gate.1, ?_⟩
  change ({swapEndpoint trace t false, swapEndpoint trace t true} : Finset (Fin 30)) = _
  rw [← left, ← right, label_rank_first trace _ gate.2.1, label_rank_first trace _ gate.2.2]

theorem firstTenBandGraph_full_card (trace : AllowableHalfPeriod30) :
    (firstTenBandGraph trace 0 29).card = 45 := by
  have eq : firstTenBandGraph trace 0 29 = Finset.univ.filter (fun e : Fin 10 × Fin 10 => e.2 < e.1) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact firstTenBandGraph_descending trace 0 29 (a, b)
    · intro ba
      have ne : firstTenLabel trace a ≠ firstTenLabel trace b :=
        fun eq => (ne_of_gt ba) (firstTenLabel_injective trace eq)
      obtain ⟨t, pair⟩ := trace.eachPair _ _ ne
      exact firstTenBandGraph_mem_of_swap trace 0 29 a b ba t ⟨Nat.zero_le _, (trace.gate t).isLt⟩ pair
  rw [eq]
  decide +kernel

private def arcEnd (right : Bool) (e : Fin 10 × Fin 10) : Fin 10 := if right then e.1 else e.2

private theorem arcEnd_eq_rank (trace : AllowableHalfPeriod30) (t : Fin 435) (right : Bool) :
    arcEnd right (firstTenArc trace t) = firstTenRank trace (swapEndpoint trace t (!right)) := by
  cases right <;> rfl

theorem graph_degree_motion (trace : AllowableHalfPeriod30) (start width : ℕ) (right : Bool) (i : Fin 10) :
    ((firstTenBandGraph trace start width).filter fun e => arcEnd right e = i).card =
      firstTenBandMotionCount trace start width right (firstTenLabel trace i) := by
  classical
  let source := (firstTenBandSteps trace start width).filter fun t => arcEnd right (firstTenArc trace t) = i
  have image : (firstTenBandGraph trace start width).filter (fun e => arcEnd right e = i) =
      source.image (firstTenArc trace) := by
    ext e
    simp only [firstTenBandGraph, source, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨t, ht, rfl⟩, h⟩
      exact ⟨t, ⟨ht, h⟩, rfl⟩
    · rintro ⟨t, ⟨ht, h⟩, rfl⟩
      exact ⟨⟨t, ht, rfl⟩, h⟩
  rw [image, Finset.card_image_of_injOn (fun _ ht _ hu =>
    firstTenArc_inj trace start width (Finset.mem_filter.mp ht).1 (Finset.mem_filter.mp hu).1)]
  have src : source = Finset.univ.filter fun t => inBandGates start width (trace.gate t) ∧
      firstTenLabel trace i = swapEndpoint trace t (!right) ∧ initiallyFirstTen trace (swapEndpoint trace t right) := by
    ext t
    simp only [source, firstTenBandSteps, Finset.mem_filter, Finset.mem_univ, true_and, arcEnd_eq_rank]
    constructor
    · rintro ⟨⟨gate, hleft, hright⟩, hrank⟩
      have first : initiallyFirstTen trace (swapEndpoint trace t (!right)) := by cases right <;> assumption
      have h := congrArg (firstTenLabel trace) hrank
      refine ⟨gate, ?_, ?_⟩
      · exact (by simpa only [label_rank_first trace _ first] using h :
          swapEndpoint trace t (!right) = firstTenLabel trace i).symm
      · cases right <;> assumption
    · rintro ⟨gate, hlabel, other⟩
      have hmove : initiallyFirstTen trace (swapEndpoint trace t (!right)) := hlabel ▸ label_is_first trace i
      refine ⟨⟨gate, ?_, ?_⟩, ?_⟩
      · cases right <;> assumption
      · cases right <;> assumption
      · rw [← hlabel, rank_label_first]
  change source.card = _
  rw [src, Finset.card_filter, firstTenBandMotionCount]
  apply Finset.sum_congr rfl
  intro t _
  by_cases h : initiallyFirstTen trace (swapEndpoint trace t right) <;> simp [motionWeight, h]

theorem firstTenBandGraph_allowance (trace : AllowableHalfPeriod30) (start width : ℕ) :
    RankAllowance (firstTenBandGraph trace start width) width := by
  intro i
  have outgoing := graph_degree_motion trace start width true i
  have incoming := graph_degree_motion trace start width false i
  change rankOut (firstTenBandGraph trace start width) i = _ at outgoing
  change rankIn (firstTenBandGraph trace start width) i = _ at incoming
  rw [outgoing, incoming]
  exact firstTen_band_motion_allowance trace start width _ (label_is_first trace i)

noncomputable abbrev firstTenCenterGraph (trace : AllowableHalfPeriod30) (wide : Bool) : RankArcs :=
  firstTenBandGraph trace (centerStart wide) (centerWidth wide)

theorem firstTenCenterGraph_descending (trace : AllowableHalfPeriod30) (wide : Bool) :
    DescendingArcs (firstTenCenterGraph trace wide) :=
  firstTenBandGraph_descending trace _ _

theorem firstTenCenterGraph_allowance (trace : AllowableHalfPeriod30) (wide : Bool) :
    RankAllowance (firstTenCenterGraph trace wide) (centerWidth wide) :=
  firstTenBandGraph_allowance trace _ _

private theorem color_zero_eq_firstTen (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace)
    (x : Fin 30) : blocks.color x = 0 ↔ initiallyFirstTen trace x := by
  let i := (trace.order 0).symm x
  have h := blocks.color_at_cut 0 i
  rw [blocks.first_cut] at h
  have h' : blocks.color x = blockOfPosition i := by
    simpa [i, cutRank] using h
  rw [h']
  change (blockOfPosition i = 0) ↔ i.val < 10
  constructor
  · intro eq
    have hval := congrArg Fin.val eq
    change i.val / 10 = 0 at hval
    omega
  · intro hi
    apply Fin.ext
    change i.val / 10 = 0
    omega

private theorem center_graph_weight_table (wide : Bool) (g : Fin 29) (a b : Color) :
    (if inCenterGates wide g ∧ a = 0 ∧ b = 0 then 1 else 0 : ℕ) =
      if wide then monoWeight 13 g a b 0 + monoWeight 14 g a b 0 + monoWeight 15 g a b 0
      else monoWeight 14 g a b 0 := by
  revert wide g a b
  decide +kernel

/-- For the first block, the actual graph counts the monochromatic swaps
of the corresponding center. -/
theorem firstTenCenterGraph_card (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace)
    (wide : Bool) : (firstTenCenterGraph trace wide).card =
      if wide then centerBandMonoCount trace blocks 0 else monochromaticMiddleCount trace blocks 0 := by
  rw [firstTenCenterGraph, firstTenBandGraph, Finset.card_image_of_injOn (firstTenArc_inj trace _ _),
    firstTenBandSteps, Finset.card_filter]
  cases wide <;> simp only [Bool.false_eq_true, ite_false, ite_true,
    centerBandMonoCount, monochromaticMiddleCount, monochromaticGateCount, ← Finset.sum_add_distrib]
  all_goals
    apply Finset.sum_congr rfl
    intro t _
    first
    | simpa [color_zero_eq_firstTen trace blocks, swapEndpoint] using
        center_graph_weight_table false (trace.gate t)
          (blocks.color (swapEndpoint trace t false)) (blocks.color (swapEndpoint trace t true))
    | simpa [color_zero_eq_firstTen trace blocks, swapEndpoint] using!
        center_graph_weight_table true (trace.gate t)
          (blocks.color (swapEndpoint trace t false)) (blocks.color (swapEndpoint trace t true))

theorem firstColor_center_band_bound33 (trace : AllowableHalfPeriod30)
    (blocks : ThreeBlockHalfPeriod30 trace) : centerBandMonoCount trace blocks 0 ≤ 33 := by
  have h := rank_arc_bound33 (firstTenCenterGraph trace true)
    (firstTenCenterGraph_descending trace true) (firstTenCenterGraph_allowance trace true)
  rw [firstTenCenterGraph_card trace blocks] at h
  exact h

/-- A view of one color as the initially leftmost block. Its step equivalence
keeps the swapped pairs and their distances from the end gates. -/
structure ColorLeftView30 (trace : AllowableHalfPeriod30) (color : Fin 30 → Color) (c : Color) where
  view : AllowableHalfPeriod30
  step : Fin 435 ≃ Fin 435
  pairs (t : Fin 435) : view.swappedPair t = trace.swappedPair (step t)
  depth (t : Fin 435) : gateSmallerSide (view.gate t) = gateSmallerSide (trace.gate (step t))
  leftmost (x : Fin 30) : initiallyFirstTen view x ↔ color x = c

private theorem blockOfPosition_zero (i : Fin 30) : blockOfPosition i = 0 ↔ i.val < 10 := by
  revert i
  decide +kernel

private theorem blockOfPosition_two (i : Fin 30) : blockOfPosition i = 2 ↔ i.rev.val < 10 := by
  revert i
  decide +kernel

theorem cutRank_one_zero (c : Color) : cutRank 1 c = 0 ↔ c = 1 := by
  revert c
  decide +kernel

theorem cutRank_three_zero (c : Color) : cutRank 3 c = 0 ↔ c = 2 := by
  revert c
  decide +kernel

/-- The leftmost cut for the initially middle color. -/
def colorLeftShift30 (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace) : Fin 435 := by
  have active : (blocks.cut 1).val < 435 := by
    by_contra! late
    have last : blocks.cut 1 = blocks.cut 3 := by
      rw [blocks.last_cut]
      apply Fin.ext
      have := (blocks.cut 1).isLt
      change (blocks.cut 1).val = 435
      omega
    have before := blocks.color_at_cut 1 0
    have after := blocks.color_at_cut 3 0
    rw [last] at before
    have one := (cutRank_one_zero _).mp before
    have two := (cutRank_three_zero _).mp after
    have clash := one.symm.trans two
    contradiction
  exact ⟨(blocks.cut 1).val, active⟩

@[simp] theorem colorLeftShift30_val (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace) :
    (colorLeftShift30 trace blocks).val = (blocks.cut 1).val := rfl

private def colorLeftZero30 (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace) :
    ColorLeftView30 trace blocks.color 0 :=
  ⟨trace, Equiv.refl _, fun _ => rfl, fun _ => rfl,
    fun x => (color_zero_eq_firstTen trace blocks x).symm⟩

private def colorLeftOne30 (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace) :
    ColorLeftView30 trace blocks.color 1 := by
  let s := colorLeftShift30 trace blocks
  let view := trace.shift s
  refine ⟨view, AllowableHalfPeriod.shiftedStep s, AllowableHalfPeriod.shift_pair trace s,
    AllowableHalfPeriod.shift_gateSmallerSide trace s, ?_⟩
  intro x
  have start : view.order 0 = trace.order (blocks.cut 1) :=
    (AllowableHalfPeriod.shift_initial trace s).trans (congrArg trace.order (Fin.ext rfl))
  unfold initiallyFirstTen
  rw [start, ← blockOfPosition_zero]
  have atCut := blocks.color_at_cut 1 ((trace.order (blocks.cut 1)).symm x)
  rw [Equiv.apply_symm_apply] at atCut
  rw [← atCut, cutRank_one_zero]

private def colorLeftTwo30 (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace) :
    ColorLeftView30 trace blocks.color 2 := by
  refine ⟨trace.mirror, Equiv.refl _, AllowableHalfPeriod.mirror_pair trace,
    AllowableHalfPeriod.mirror_gateSmallerSide trace, ?_⟩
  intro x
  change (trace.mirror.position x 0).val < 10 ↔ blocks.color x = 2
  rw [AllowableHalfPeriod.mirror_position, ← blockOfPosition_two]
  have atCut := blocks.color_at_cut 0 (trace.position x 0)
  rw [blocks.first_cut] at atCut
  change cutRank 0 (blocks.color (trace.order 0 ((trace.order 0).symm x))) = _ at atCut
  rw [Equiv.apply_symm_apply] at atCut
  simpa [cutRank] using congrArg (fun d : Color => d = 2) atCut.symm

def colorLeftView30 (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace)
    (c : Color) : ColorLeftView30 trace blocks.color c :=
  if h : c = 0 then h.symm ▸ colorLeftZero30 trace blocks
  else if h : c = 1 then h.symm ▸ colorLeftOne30 trace blocks
  else (by
    have eq : c = 2 := by
      have table : ∀ c : Color, c ≠ 0 → c ≠ 1 → c = 2 := by decide +kernel
      exact table c ‹c ≠ 0› h
    exact eq.symm ▸ colorLeftTwo30 trace blocks)

theorem exists_colorLeftView30 (trace : AllowableHalfPeriod30)
    (blocks : ThreeBlockHalfPeriod30 trace) (c : Color) : Nonempty (ColorLeftView30 trace blocks.color c) :=
  ⟨colorLeftView30 trace blocks c⟩

theorem colorLeftView30_zero (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace) :
    (colorLeftView30 trace blocks 0).view = trace ∧
    (colorLeftView30 trace blocks 0).step = Equiv.refl _ := by
  simp only [colorLeftView30]
  exact ⟨rfl, rfl⟩

theorem colorLeftView30_one (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace) :
    (colorLeftView30 trace blocks 1).view = trace.shift (colorLeftShift30 trace blocks) ∧
    (colorLeftView30 trace blocks 1).step = AllowableHalfPeriod.shiftedStep (colorLeftShift30 trace blocks) := by
  have ne : (1 : Color) ≠ 0 := by decide
  simp only [colorLeftView30, ne, dite_false]
  exact ⟨rfl, rfl⟩

theorem colorLeftView30_two (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace) :
    (colorLeftView30 trace blocks 2).view = trace.mirror ∧
    (colorLeftView30 trace blocks 2).step = Equiv.refl _ := by
  have ne0 : (2 : Color) ≠ 0 := by decide
  have ne1 : (2 : Color) ≠ 1 := by decide
  simp only [colorLeftView30, ne0, ne1, dite_false]
  exact ⟨rfl, rfl⟩

private theorem centerGate_of_depth (wide : Bool) (g : Fin 29) :
    inCenterGates wide g ↔ (if wide then 12 else 13) < gateSmallerSide g := by
  revert wide g
  decide +kernel

private def centerColorSteps (trace : AllowableHalfPeriod30) (color : Fin 30 → Color)
    (c : Color) (wide : Bool) : Finset (Fin 435) := by
  classical
  exact Finset.univ.filter fun t => inCenterGates wide (trace.gate t) ∧
    ∀ x ∈ trace.swappedPair t, color x = c

private theorem center_color_weight_table (wide : Bool) (g : Fin 29) (a b c : Color) :
    (if inCenterGates wide g ∧ a = c ∧ b = c then 1 else 0 : ℕ) =
      if wide then monoWeight 13 g a b c + monoWeight 14 g a b c + monoWeight 15 g a b c
      else monoWeight 14 g a b c := by
  revert wide g a b c
  decide +kernel

private theorem centerColorSteps_card (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace)
    (c : Color) (wide : Bool) : (centerColorSteps trace blocks.color c wide).card =
      if wide then centerBandMonoCount trace blocks c else monochromaticMiddleCount trace blocks c := by
  rw [centerColorSteps, Finset.card_filter]
  cases wide <;> simp only [Bool.false_eq_true, ite_false, ite_true, centerBandMonoCount,
    monochromaticMiddleCount, monochromaticGateCount, ← Finset.sum_add_distrib]
  all_goals
    apply Finset.sum_congr rfl
    intro t _
    first
    | simpa [AllowableHalfPeriod.swappedPair, swapEndpoint] using
        center_color_weight_table false (trace.gate t) (blocks.color (swapEndpoint trace t false))
          (blocks.color (swapEndpoint trace t true)) c
    | simpa [AllowableHalfPeriod.swappedPair, swapEndpoint] using
        center_color_weight_table true (trace.gate t) (blocks.color (swapEndpoint trace t false))
          (blocks.color (swapEndpoint trace t true)) c

theorem ColorLeftView30.graph_card {trace : AllowableHalfPeriod30}
    {blocks : ThreeBlockHalfPeriod30 trace} {c : Color} (data : ColorLeftView30 trace blocks.color c)
    (wide : Bool) : (firstTenCenterGraph data.view wide).card =
      if wide then centerBandMonoCount trace blocks c else monochromaticMiddleCount trace blocks c := by
  rw [firstTenCenterGraph, firstTenBandGraph, Finset.card_image_of_injOn (firstTenArc_inj data.view _ _),
    ← centerColorSteps_card]
  apply Finset.card_equiv data.step
  intro t
  have endpoints : (initiallyFirstTen data.view (swapEndpoint data.view t false) ∧
      initiallyFirstTen data.view (swapEndpoint data.view t true)) ↔
      ∀ x ∈ data.view.swappedPair t, blocks.color x = c := by
    simp [AllowableHalfPeriod.swappedPair, swapEndpoint, data.leftmost]
  have gate : inCenterGates wide (data.view.gate t) ↔ inCenterGates wide (trace.gate (data.step t)) := by
    rw [centerGate_of_depth, centerGate_of_depth, data.depth]
  simp only [firstTenBandSteps, centerColorSteps, Finset.mem_filter, Finset.mem_univ, true_and,
    endpoints, gate, data.pairs]

theorem ColorLeftView30.graph_arc_occurs {trace : AllowableHalfPeriod30} {color : Fin 30 → Color}
    {c : Color} (data : ColorLeftView30 trace color c) (wide : Bool) (a b : Fin 10)
    (arc : (a, b) ∈ firstTenCenterGraph data.view wide) :
    ∃ t : Fin 435, inCenterGates wide (trace.gate t) ∧ trace.swappedPair t =
      {firstTenLabel data.view a, firstTenLabel data.view b} := by
  obtain ⟨t, gate, pair⟩ := firstTenBandGraph_arc_occurs data.view _ _ a b arc
  refine ⟨data.step t, ?_, (data.pairs t).symm.trans pair⟩
  rw [centerGate_of_depth, ← data.depth, ← centerGate_of_depth]
  exact gate

theorem ColorLeftView30.bandGraph_card {trace : AllowableHalfPeriod30} {color : Fin 30 → Color}
    {c : Color} (data : ColorLeftView30 trace color c) (k : ℕ)
    (gate_characterization : ∀ g : Fin 29, inBandGates k (29 - 2 * k) g ↔ k ≤ gateSmallerSide g) :
    (firstTenBandGraph data.view k (29 - 2 * k)).card =
      (Finset.univ.filter fun t => k ≤ gateSmallerSide (trace.gate t) ∧
        color (swapEndpoint trace t false) = c ∧ color (swapEndpoint trace t true) = c).card := by
  rw [firstTenBandGraph, Finset.card_image_of_injOn (firstTenArc_inj data.view _ _)]
  apply Finset.card_equiv data.step
  intro t
  have endpoints : (initiallyFirstTen data.view (swapEndpoint data.view t false) ∧
      initiallyFirstTen data.view (swapEndpoint data.view t true)) ↔
      ∀ x ∈ data.view.swappedPair t, color x = c := by
    simp [AllowableHalfPeriod.swappedPair, swapEndpoint, data.leftmost]
  simp only [firstTenBandSteps, Finset.mem_filter, Finset.mem_univ, true_and, endpoints,
    gate_characterization, data.depth, data.pairs]
  simp [AllowableHalfPeriod.swappedPair, swapEndpoint]

/-- Every color has its actual 13-center graph with the degree allowance. -/
noncomputable def centerBandRankData30 (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace) :
    CenterBandRankData trace blocks where
  arcs c := firstTenCenterGraph (colorLeftView30 trace blocks c).view true
  descending c := firstTenCenterGraph_descending (colorLeftView30 trace blocks c).view true
  allowance c := firstTenCenterGraph_allowance (colorLeftView30 trace blocks c).view true
  agrees c := ((colorLeftView30 trace blocks c).graph_card true).symm

theorem tight_color_center_band_count33 (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace)
    (tight : TightCriticalProfile30 trace) (c : Color) : centerBandMonoCount trace blocks c = 33 := by
  let data := centerBandRankData30 trace blocks
  exact (data.agrees c).trans (tight_profile_center_band_rank33 trace blocks tight data c)

theorem tight_top_four_pairs_in_center (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace)
    (tight : TightCriticalProfile30 trace) (c : Color) (a b : Fin 10) (descending : b < a)
    (topFour : 6 ≤ b.val) :
    ∃ t : Fin 435, inCenterGates true (trace.gate t) ∧ trace.swappedPair t =
      {firstTenLabel (colorLeftView30 trace blocks c).view a, firstTenLabel (colorLeftView30 trace blocks c).view b} := by
  have arc := tight_profile_top_four_complete trace blocks tight (centerBandRankData30 trace blocks)
    c a b descending topFour
  exact (colorLeftView30 trace blocks c).graph_arc_occurs true a b arc

/-- A tight trace can be replaced by a three-block trace with the same counts. -/
def TightThreeBlockRealization30 : Prop :=
  ∀ trace : AllowableHalfPeriod30, TightCriticalProfile30 trace →
    ∃ normalized : AllowableHalfPeriod30,
      SameCriticalProfile30 trace normalized ∧ Nonempty (ThreeBlockHalfPeriod30 normalized)

/-- The local within-color analysis can choose a normalized view of the trace. -/
def TightMonochromaticAnalysis30 : Prop :=
  ∀ trace : AllowableHalfPeriod30, ThreeBlockHalfPeriod30 trace → TightCriticalProfile30 trace →
    ∃ analyzed : AllowableHalfPeriod30, ∃ analyzedBlocks : ThreeBlockHalfPeriod30 analyzed,
      SameCriticalProfile30 trace analyzed ∧ MonochromaticCaseData analyzed analyzedBlocks

/-- Round 3 supplies the edge bounds and projection sweep. The two remaining
premises concern the structure and within-color swaps of tight half-periods. -/
theorem crossingLowerBound30_of_round4_premises
    (decompose : TightThreeBlockRealization30)
    (analysis : TightMonochromaticAnalysis30) : CrossingLowerBound30 := by
  apply crossingLowerBound30_iff_halving_bound_near_minimum.mpr
  intro S general near
  obtain ⟨sweep⟩ := sweepRepresentation30 S general
  have tight := tightCriticalProfile_near_minimum30 S general near sweep
  obtain ⟨normalized, same, ⟨blocks⟩⟩ := decompose sweep.trace tight
  have tightNormalized : TightCriticalProfile30 normalized := fun k => (same _).symm.trans (tight k)
  obtain ⟨analyzed, analyzedBlocks, same', cases⟩ := analysis normalized blocks tightNormalized
  rw [halvingCount_eq_middleGateCount S general sweep,
    middleGateCount_eq_of_sameCriticalProfile30 same,
    middleGateCount_eq_of_sameCriticalProfile30 same']
  exact middleGateCount_le69_of_case_data analyzed analyzedBlocks cases

theorem counterexample_of_round4_premises
    (decompose : TightThreeBlockRealization30)
    (analysis : TightMonochromaticAnalysis30) : Counterexample :=
  counterexample_of_crossingLowerBound30 (crossingLowerBound30_of_round4_premises decompose analysis)

end HalvingLines
