module

public import HalvingLinesStripEncoding
public import HalvingLinesStripSnapshots

@[expose] public section


namespace HalvingLines
open AllowableHalfPeriod
set_option maxRecDepth 5000
set_option maxHeartbeats 700000

/-- Five low ranks remain distinct; the other five ranks share a symbol.
The two active colors occupy disjoint sets of six symbols. -/
def stripLabelClass30 (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace)
    (x : Fin 30) : Fin 12 :=
  if blocks.color x = 0 then ⟨min (9 - (trace.position x 0).val) 5, by have := Nat.min_le_right (9 - (trace.position x 0).val) 5; omega⟩
  else if blocks.color x = 2 then ⟨6 + min ((trace.position x 0).val - 20) 5, by have := Nat.min_le_right ((trace.position x 0).val - 20) 5; omega⟩
  else 0

theorem strip_A_label_class30 (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace) (a : Fin 10) :
    (stripLabelClass30 trace blocks (firstTenLabel trace a)).val = min a.val 5 := by
  simp only [stripLabelClass30, firstTen_A_color30, ↓reduceIte]
  rw [firstTenLabel_position]
  have eq : 9 - (9 - a.val) = a.val := by have := a.isLt; omega
  rw [eq]

theorem strip_C_label_class30 (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace) (a : Fin 10) :
    (stripLabelClass30 trace blocks (firstTenLabel trace.mirror a)).val = 6 + min a.val 5 := by
  have initial := firstTenLabel_position trace.mirror a
  rw [mirror_position, Fin.val_rev] at initial
  have pos : (trace.position (firstTenLabel trace.mirror a) 0).val = 20 + a.val := by
    have := (trace.position (firstTenLabel trace.mirror a) 0).isLt
    have := a.isLt
    omega
  simp only [stripLabelClass30, firstTen_C_color30, show (2 : Color) ≠ 0 from by decide, ↓reduceIte]
  rw [pos]
  simp

theorem strip_class_is_C30 (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace) (x : Fin 30) :
    6 ≤ (stripLabelClass30 trace blocks x).val ↔ blocks.color x = 2 := by
  by_cases ownA : blocks.color x = 0
  · rw [stripLabelClass30, ite_eq_left ownA]
    have := Nat.min_le_right (9 - (trace.position x 0).val) 5
    have ne : blocks.color x ≠ 2 := by rw [ownA]; decide
    simp only [ne, iff_false]
    omega
  · rw [stripLabelClass30, ite_eq_right ownA]
    by_cases ownC : blocks.color x = 2
    · rw [ite_eq_left ownC]
      simp only [ownC, iff_true]
      omega
    · rw [ite_eq_right ownC]
      simp [ownC]

def stripTraceDigits30 (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace)
    (j : Fin 436) : Fin 10 → Fin 12 := fun p =>
  stripLabelClass30 trace blocks (trace.order j ⟨10 + p.val, by have := p.isLt; omega⟩)

def stripTracePhase30 (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace) (j : Fin 436) : Fin 11 :=
  ⟨(Finset.univ.filter fun p : Fin 10 => 6 ≤ (stripTraceDigits30 trace blocks j p).val).card, by
    have h := Finset.card_le_card (Finset.filter_subset (fun p : Fin 10 => 6 ≤ (stripTraceDigits30 trace blocks j p).val) Finset.univ)
    rw [Finset.card_univ, Fintype.card_fin] at h
    omega⟩

def stripTraceCode30 (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace) (j : Fin 436) : ℕ :=
  stripPack30 (stripTracePhase30 trace blocks j) (stripTraceDigits30 trace blocks j)

def stripLayoutLeftTriple30 (layout : Fin 4) : ℕ × ℕ × ℕ :=
  ![(1, 3, 5), (1, 2, 5), (0, 2, 4), (0, 3, 4)] layout

def stripLayoutRankIndex30 (layout : Fin 4) (a : Fin 6) : Fin 6 :=
  (![![5, 0, 4, 1, 3, 2], ![5, 0, 1, 4, 3, 2],
    ![0, 5, 1, 4, 2, 3], ![0, 5, 4, 1, 2, 3]] : Fin 4 → Fin 6 → Fin 6) layout a

def stripSourceDigits30 (layout : Fin 4) : Fin 10 → Fin 12 :=
  (![![1, 3, 5, 5, 5, 5, 5, 4, 2, 0], ![1, 2, 5, 5, 5, 5, 5, 4, 3, 0],
    ![0, 2, 4, 5, 5, 5, 5, 5, 3, 1], ![0, 3, 4, 5, 5, 5, 5, 5, 2, 1]] : Fin 4 → Fin 10 → Fin 12) layout

def stripTargetDigits30 (layout : Fin 4) (p : Fin 10) : Fin 12 :=
  ⟨6 + (stripSourceDigits30 layout p.rev).val, by
    have h : ∀ l : Fin 4, ∀ p : Fin 10, (stripSourceDigits30 l p).val ≤ 5 := by decide +kernel
    have := h layout p.rev
    omega⟩

def stripBandPosition30 (p : Fin 10) : Fin 30 := ⟨10 + p.val, by have := p.isLt; omega⟩

theorem strip_band_position_rev30 (p : Fin 10) : (stripBandPosition30 p).rev = stripBandPosition30 p.rev := by
  revert p
  decide +kernel

/-- A matching left triple determines the actual position of every low rank. -/
theorem tight_strip_layout_rank_position30 (trace : AllowableHalfPeriod30)
    (blocks : ThreeBlockHalfPeriod30 trace) (tight : TightCriticalProfile30 trace)
    (c : Color) (layout : Fin 4)
    (layoutEq : let e := flankRanks30 trace blocks tight c
      ((flankLeft30 e 0).val, (flankLeft30 e 1).val, (flankLeft30 e 2).val) = stripLayoutLeftTriple30 layout) :
    ∀ a : Fin 6, colorRankSnapshot30 trace blocks c (Fin.castLE (by decide) a) =
      flankSlot30 (stripLayoutRankIndex30 layout a) := by
  let e := flankRanks30 trace blocks tight c
  have d0 := flankRanks30_complementary trace blocks tight c 0
  have d1 := flankRanks30_complementary trace blocks tight c 1
  have d2 := flankRanks30_complementary trace blocks tight c 2
  change (e 0).val + (e 3).val = 5 at d0
  change (e 1).val + (e 4).val = 5 at d1
  change (e 2).val + (e 5).val = 5 at d2
  fin_cases layout
  · change ((e 0).val, (e 1).val, (e 2).val) = (1,3,5) at layoutEq
    have h0 := (Prod.mk.inj layoutEq).1
    have h1 := (Prod.mk.inj (Prod.mk.inj layoutEq).2).1
    have h2 := (Prod.mk.inj (Prod.mk.inj layoutEq).2).2
    intro a
    fin_cases a
    · change colorRankSnapshot30 trace blocks c (0 : Fin 10) = flankSlot30 (5 : Fin 6)
      apply flank_rank_snapshot_position30 trace blocks tight c 5 0
      change (e 5).val = 0
      omega
    · change colorRankSnapshot30 trace blocks c (1 : Fin 10) = flankSlot30 (0 : Fin 6)
      apply flank_rank_snapshot_position30 trace blocks tight c 0 1
      change (e 0).val = 1
      omega
    · change colorRankSnapshot30 trace blocks c (2 : Fin 10) = flankSlot30 (4 : Fin 6)
      apply flank_rank_snapshot_position30 trace blocks tight c 4 2
      change (e 4).val = 2
      omega
    · change colorRankSnapshot30 trace blocks c (3 : Fin 10) = flankSlot30 (1 : Fin 6)
      apply flank_rank_snapshot_position30 trace blocks tight c 1 3
      change (e 1).val = 3
      omega
    · change colorRankSnapshot30 trace blocks c (4 : Fin 10) = flankSlot30 (3 : Fin 6)
      apply flank_rank_snapshot_position30 trace blocks tight c 3 4
      change (e 3).val = 4
      omega
    · change colorRankSnapshot30 trace blocks c (5 : Fin 10) = flankSlot30 (2 : Fin 6)
      apply flank_rank_snapshot_position30 trace blocks tight c 2 5
      change (e 2).val = 5
      omega
  · change ((e 0).val, (e 1).val, (e 2).val) = (1,2,5) at layoutEq
    have h0 := (Prod.mk.inj layoutEq).1
    have h1 := (Prod.mk.inj (Prod.mk.inj layoutEq).2).1
    have h2 := (Prod.mk.inj (Prod.mk.inj layoutEq).2).2
    intro a
    fin_cases a
    · change colorRankSnapshot30 trace blocks c (0 : Fin 10) = flankSlot30 (5 : Fin 6)
      apply flank_rank_snapshot_position30 trace blocks tight c 5 0
      change (e 5).val = 0
      omega
    · change colorRankSnapshot30 trace blocks c (1 : Fin 10) = flankSlot30 (0 : Fin 6)
      apply flank_rank_snapshot_position30 trace blocks tight c 0 1
      change (e 0).val = 1
      omega
    · change colorRankSnapshot30 trace blocks c (2 : Fin 10) = flankSlot30 (1 : Fin 6)
      apply flank_rank_snapshot_position30 trace blocks tight c 1 2
      change (e 1).val = 2
      omega
    · change colorRankSnapshot30 trace blocks c (3 : Fin 10) = flankSlot30 (4 : Fin 6)
      apply flank_rank_snapshot_position30 trace blocks tight c 4 3
      change (e 4).val = 3
      omega
    · change colorRankSnapshot30 trace blocks c (4 : Fin 10) = flankSlot30 (3 : Fin 6)
      apply flank_rank_snapshot_position30 trace blocks tight c 3 4
      change (e 3).val = 4
      omega
    · change colorRankSnapshot30 trace blocks c (5 : Fin 10) = flankSlot30 (2 : Fin 6)
      apply flank_rank_snapshot_position30 trace blocks tight c 2 5
      change (e 2).val = 5
      omega
  · change ((e 0).val, (e 1).val, (e 2).val) = (0,2,4) at layoutEq
    have h0 := (Prod.mk.inj layoutEq).1
    have h1 := (Prod.mk.inj (Prod.mk.inj layoutEq).2).1
    have h2 := (Prod.mk.inj (Prod.mk.inj layoutEq).2).2
    intro a
    fin_cases a
    · change colorRankSnapshot30 trace blocks c (0 : Fin 10) = flankSlot30 (0 : Fin 6)
      apply flank_rank_snapshot_position30 trace blocks tight c 0 0
      change (e 0).val = 0
      omega
    · change colorRankSnapshot30 trace blocks c (1 : Fin 10) = flankSlot30 (5 : Fin 6)
      apply flank_rank_snapshot_position30 trace blocks tight c 5 1
      change (e 5).val = 1
      omega
    · change colorRankSnapshot30 trace blocks c (2 : Fin 10) = flankSlot30 (1 : Fin 6)
      apply flank_rank_snapshot_position30 trace blocks tight c 1 2
      change (e 1).val = 2
      omega
    · change colorRankSnapshot30 trace blocks c (3 : Fin 10) = flankSlot30 (4 : Fin 6)
      apply flank_rank_snapshot_position30 trace blocks tight c 4 3
      change (e 4).val = 3
      omega
    · change colorRankSnapshot30 trace blocks c (4 : Fin 10) = flankSlot30 (2 : Fin 6)
      apply flank_rank_snapshot_position30 trace blocks tight c 2 4
      change (e 2).val = 4
      omega
    · change colorRankSnapshot30 trace blocks c (5 : Fin 10) = flankSlot30 (3 : Fin 6)
      apply flank_rank_snapshot_position30 trace blocks tight c 3 5
      change (e 3).val = 5
      omega
  · change ((e 0).val, (e 1).val, (e 2).val) = (0,3,4) at layoutEq
    have h0 := (Prod.mk.inj layoutEq).1
    have h1 := (Prod.mk.inj (Prod.mk.inj layoutEq).2).1
    have h2 := (Prod.mk.inj (Prod.mk.inj layoutEq).2).2
    intro a
    fin_cases a
    · change colorRankSnapshot30 trace blocks c (0 : Fin 10) = flankSlot30 (0 : Fin 6)
      apply flank_rank_snapshot_position30 trace blocks tight c 0 0
      change (e 0).val = 0
      omega
    · change colorRankSnapshot30 trace blocks c (1 : Fin 10) = flankSlot30 (5 : Fin 6)
      apply flank_rank_snapshot_position30 trace blocks tight c 5 1
      change (e 5).val = 1
      omega
    · change colorRankSnapshot30 trace blocks c (2 : Fin 10) = flankSlot30 (4 : Fin 6)
      apply flank_rank_snapshot_position30 trace blocks tight c 4 2
      change (e 4).val = 2
      omega
    · change colorRankSnapshot30 trace blocks c (3 : Fin 10) = flankSlot30 (1 : Fin 6)
      apply flank_rank_snapshot_position30 trace blocks tight c 1 3
      change (e 1).val = 3
      omega
    · change colorRankSnapshot30 trace blocks c (4 : Fin 10) = flankSlot30 (2 : Fin 6)
      apply flank_rank_snapshot_position30 trace blocks tight c 2 4
      change (e 2).val = 4
      omega
    · change colorRankSnapshot30 trace blocks c (5 : Fin 10) = flankSlot30 (3 : Fin 6)
      apply flank_rank_snapshot_position30 trace blocks tight c 3 5
      change (e 3).val = 5
      omega

/-- The whole ranked row has the expected six-symbol shape; the top
five ranks share one symbol, so their internal order is immaterial. -/
theorem tight_strip_snapshot_row30 (trace : AllowableHalfPeriod30)
    (blocks : ThreeBlockHalfPeriod30 trace) (tight : TightCriticalProfile30 trace)
    (c : Color) (layout : Fin 4)
    (layoutEq : let e := flankRanks30 trace blocks tight c
      ((flankLeft30 e 0).val, (flankLeft30 e 1).val, (flankLeft30 e 2).val) = stripLayoutLeftTriple30 layout)
    (p : Fin 10) :
    let V := (colorLeftView30 trace blocks c).view
    let s := (firstTenCenterEntry30 V 9).time.succ
    ∃ a : Fin 10, V.order s (stripBandPosition30 p) = firstTenLabel V a ∧
      min a.val 5 = (stripSourceDigits30 layout p).val := by
  let V := (colorLeftView30 trace blocks c).view
  let s := (firstTenCenterEntry30 V 9).time.succ
  have whole := tight_color_present_at_top_entry trace blocks tight c
  obtain ⟨a, pos⟩ := position_band_filled V s (firstTenLabel V) (firstTenLabel_injective V) 10 whole
    (stripBandPosition30 p) (by change 10 ≤ 10 + p.val; omega) (by change 10 + p.val < 20; have := p.isLt; omega)
  refine ⟨a, ((V.order s).symm_apply_eq.mp pos).symm, ?_⟩
  by_cases low : a.val < 6
  · let a6 : Fin 6 := ⟨a.val, low⟩
    have atRank := tight_strip_layout_rank_position30 trace blocks tight c layout layoutEq a6
    change V.position (firstTenLabel V a) s = flankSlot30 (stripLayoutRankIndex30 layout a6) at atRank
    have eq := congrArg (fun q : Fin 30 => q.val) (atRank.symm.trans pos)
    have table : ∀ (l : Fin 4) (a : Fin 6) (p : Fin 10),
        (flankSlot30 (stripLayoutRankIndex30 l a)).val = 10 + p.val →
          min a.val 5 = (stripSourceDigits30 l p).val := by decide +kernel
    exact table layout a6 p eq
  · have central := tight_top_four_present_at_top_entry trace blocks tight c a (Nat.le_of_not_gt low)
    change 13 ≤ (V.position (firstTenLabel V a) s).val ∧ (V.position (firstTenLabel V a) s).val < 17 at central
    rw [pos] at central
    have range : 3 ≤ p.val ∧ p.val < 7 := by
      change 13 ≤ 10 + p.val ∧ 10 + p.val < 17 at central
      omega
    have table : ∀ (l : Fin 4) (p : Fin 10), 3 ≤ p.val → p.val < 7 → (stripSourceDigits30 l p).val = 5 := by decide +kernel
    rw [table layout p range.1 range.2]
    exact Nat.min_eq_right (by omega)

theorem AC_strip_source_digits30 (trace : AllowableHalfPeriod30)
    (blocks : ThreeBlockHalfPeriod30 trace) (tight : TightCriticalProfile30 trace) (layout : Fin 4)
    (layoutEq : let e := flankRanks30 trace blocks tight 0
      ((flankLeft30 e 0).val, (flankLeft30 e 1).val, (flankLeft30 e 2).val) = stripLayoutLeftTriple30 layout) :
    stripTraceDigits30 trace blocks (AC_snapshotA30 trace) = stripSourceDigits30 layout := by
  funext p
  apply Fin.ext
  obtain ⟨a, label, rank⟩ := tight_strip_snapshot_row30 trace blocks tight 0 layout layoutEq p
  change trace.order (AC_snapshotA30 trace) (stripBandPosition30 p) = firstTenLabel trace a at label
  change (stripLabelClass30 trace blocks (trace.order (AC_snapshotA30 trace) (stripBandPosition30 p))).val = _
  rw [label, strip_A_label_class30]
  exact rank

theorem AC_strip_target_digits30 (trace : AllowableHalfPeriod30)
    (blocks : ThreeBlockHalfPeriod30 trace) (tight : TightCriticalProfile30 trace) (layout : Fin 4)
    (layoutEq : let e := flankRanks30 trace blocks tight 2
      ((flankLeft30 e 0).val, (flankLeft30 e 1).val, (flankLeft30 e 2).val) = stripLayoutLeftTriple30 layout) :
    stripTraceDigits30 trace blocks (AC_snapshotC30 trace) = stripTargetDigits30 layout := by
  funext p
  apply Fin.ext
  obtain ⟨a, label, rank⟩ := tight_strip_snapshot_row30 trace blocks tight 2 layout layoutEq p.rev
  change trace.mirror.order (AC_snapshotC30 trace) (stripBandPosition30 p.rev) = firstTenLabel trace.mirror a at label
  have order : trace.order (AC_snapshotC30 trace) (stripBandPosition30 p) =
      trace.mirror.order (AC_snapshotC30 trace) (stripBandPosition30 p.rev) := by
    change trace.order _ _ = trace.order _ (stripBandPosition30 p.rev).rev
    rw [strip_band_position_rev30, Fin.rev_rev]
  change (stripLabelClass30 trace blocks (trace.order (AC_snapshotC30 trace) (stripBandPosition30 p))).val =
    6 + (stripSourceDigits30 layout p.rev).val
  rw [order, label, strip_C_label_class30, rank]

theorem AC_strip_source_code30 (trace : AllowableHalfPeriod30)
    (blocks : ThreeBlockHalfPeriod30 trace) (tight : TightCriticalProfile30 trace) (layout : Fin 4)
    (layoutEq : let e := flankRanks30 trace blocks tight 0
      ((flankLeft30 e 0).val, (flankLeft30 e 1).val, (flankLeft30 e 2).val) = stripLayoutLeftTriple30 layout) :
    stripTraceCode30 trace blocks (AC_snapshotA30 trace) = stripPack30 0 (stripSourceDigits30 layout) := by
  have digits := AC_strip_source_digits30 trace blocks tight layout layoutEq
  have phase : stripTracePhase30 trace blocks (AC_snapshotA30 trace) = 0 := by
    apply Fin.ext
    change (Finset.univ.filter fun p : Fin 10 => 6 ≤ (stripTraceDigits30 trace blocks (AC_snapshotA30 trace) p).val).card = 0
    rw [digits]
    have table : ∀ l : Fin 4, (Finset.univ.filter fun p : Fin 10 => 6 ≤ (stripSourceDigits30 l p).val).card = 0 := by decide +kernel
    exact table layout
  unfold stripTraceCode30
  rw [digits, phase]

theorem AC_strip_target_code30 (trace : AllowableHalfPeriod30)
    (blocks : ThreeBlockHalfPeriod30 trace) (tight : TightCriticalProfile30 trace) (layout : Fin 4)
    (layoutEq : let e := flankRanks30 trace blocks tight 2
      ((flankLeft30 e 0).val, (flankLeft30 e 1).val, (flankLeft30 e 2).val) = stripLayoutLeftTriple30 layout) :
    stripTraceCode30 trace blocks (AC_snapshotC30 trace) = stripPack30 10 (stripTargetDigits30 layout) := by
  have digits := AC_strip_target_digits30 trace blocks tight layout layoutEq
  have phase : stripTracePhase30 trace blocks (AC_snapshotC30 trace) = 10 := by
    apply Fin.ext
    change (Finset.univ.filter fun p : Fin 10 => 6 ≤ (stripTraceDigits30 trace blocks (AC_snapshotC30 trace) p).val).card = 10
    rw [digits]
    have table : ∀ l : Fin 4, (Finset.univ.filter fun p : Fin 10 => 6 ≤ (stripTargetDigits30 l p).val).card = 10 := by decide +kernel
    exact table layout
  unfold stripTraceCode30
  rw [digits, phase]

end HalvingLines
