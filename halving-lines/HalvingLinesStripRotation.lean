module

public import HalvingLinesStripArcTimes

@[expose] public section


namespace HalvingLines
open AllowableHalfPeriod
set_option maxRecDepth 5000
set_option maxHeartbeats 700000

theorem strip_firstTenLabel_eq_of_initial_position30 (A B : AllowableHalfPeriod30)
    (i : Fin 10) (pos : (B.position (firstTenLabel A i) 0).val = 9 - i.val) :
    firstTenLabel B i = firstTenLabel A i := by
  apply (B.order 0).symm.injective
  apply Fin.ext
  exact (firstTenLabel_position B i).trans pos.symm

theorem strip_rotated_B_labels30 (trace : AllowableHalfPeriod30)
    (blocks : ThreeBlockHalfPeriod30 trace) (tight : TightCriticalProfile30 trace) :
    let R := trace.shift (colorRotationStep30 trace blocks)
    let B := (colorLeftView30 trace blocks 1).view
    ∀ i : Fin 10, firstTenLabel R i = firstTenLabel B i := by
  dsimp only
  let R := trace.shift (colorRotationStep30 trace blocks)
  let B := (colorLeftView30 trace blocks 1).view
  intro i
  let x := firstTenLabel B i
  have own : blocks.color x = 1 :=
    ((colorLeftView30 trace blocks 1).leftmost x).mp (firstTenLabel_is_firstTen B i)
  have origin : trace.position x (blocks.cut 1) = B.position x 0 := by
    change trace.position x (blocks.cut 1) = (trace.shift (colorLeftShift30 trace blocks)).position x 0
    unfold position
    rw [shift_initial]
    rfl
  have outer : (trace.position x (blocks.cut (1 : Fin 3).castSucc)).val < 10 := by
    change (trace.position x (blocks.cut 1)).val < 10
    rw [origin]
    change (B.position (firstTenLabel B i) 0).val < 10
    rw [firstTenLabel_position]
    omega
  have idle := inactive_phase_fixes_position30 trace blocks tight 1 1 (by decide) (by decide)
    x own (Or.inl outer) (blocks.cut 2)
    (blocks.cut_mono (by decide)) le_rfl
  apply strip_firstTenLabel_eq_of_initial_position30 B R i
  have start : R.position x 0 = trace.position x (blocks.cut 2) := by
    unfold position
    rw [shift_initial]
    rfl
  change (R.position x 0).val = _
  rw [start, idle]
  change (trace.position x (blocks.cut 1)).val = _
  rw [origin]
  exact firstTenLabel_position B i

theorem strip_rotated_A_labels30 (trace : AllowableHalfPeriod30)
    (blocks : ThreeBlockHalfPeriod30 trace) (tight : TightCriticalProfile30 trace) :
    let R := trace.shift (colorRotationStep30 trace blocks)
    ∀ i : Fin 10, firstTenLabel R.mirror i = firstTenLabel trace i := by
  dsimp only
  let R := trace.shift (colorRotationStep30 trace blocks)
  intro i
  let x := firstTenLabel trace i
  have own : blocks.color x = 0 :=
    ((colorLeftView30 trace blocks 0).leftmost x).mp (firstTenLabel_is_firstTen trace i)
  have atCut := blocks.color_at_cut 2 (trace.position x (blocks.cut 2))
  rw [show trace.order (blocks.cut 2) (trace.position x (blocks.cut 2)) = x from
    (trace.order (blocks.cut 2)).apply_symm_apply x, own] at atCut
  have outer : 20 ≤ (trace.position x (blocks.cut 2)).val := by
    have table : ∀ j : Fin 30, cutRank 2 0 = blockOfPosition j → 20 ≤ j.val := by decide +kernel
    exact table _ atCut
  have idle := inactive_phase_fixes_position30 trace blocks tight 2 0 (by decide) (by decide)
    x own (Or.inr outer) (blocks.cut 3) (blocks.cut_mono (by decide)) le_rfl
  have final : (trace.position x (blocks.cut 3)).val = 20 + i.val := by
    rw [blocks.last_cut]
    exact firstTenLabel_final_position trace i
  apply strip_firstTenLabel_eq_of_initial_position30 trace R.mirror i
  have start : R.position x 0 = trace.position x (blocks.cut 2) := by
    unfold position
    rw [shift_initial]
    rfl
  rw [mirror_position, start, Fin.val_rev]
  have := i.isLt
  have eq := congrArg (fun j : Fin 30 => j.val) idle
  change 30 - ((trace.position x (blocks.cut 2)).val + 1) = _
  change (trace.position x (blocks.cut 3)).val = (trace.position x (blocks.cut 2)).val at eq
  omega


theorem strip_center_arc_iff30 (V : AllowableHalfPeriod30) (a b : Fin 10) :
    (a,b) ∈ firstTenCenterGraph V false ↔ b < a ∧ ∃ t : Fin 435, V.gate t = 14 ∧
      V.swappedPair t = {firstTenLabel V a, firstTenLabel V b} := by
  constructor
  · intro arc
    have desc := firstTenCenterGraph_descending V false (a,b) arc
    obtain ⟨t, gate, left, right⟩ := firstTen_halving_arc_occurs30 V a b arc
    refine ⟨desc, t, gate, ?_⟩
    rw [left, right]
    rfl
  · rintro ⟨desc, t, gate, pair⟩
    apply firstTenBandGraph_mem_of_swap V 14 1 a b desc t _ pair
    rw [gate]
    decide

theorem strip_center_graph_eq_of_pairs30 (A B : AllowableHalfPeriod30) (steps : Fin 435 ≃ Fin 435)
    (labels : ∀ a : Fin 10, firstTenLabel A a = firstTenLabel B a)
    (pairs : ∀ t, A.swappedPair t = B.swappedPair (steps t))
    (depth : ∀ t, gateSmallerSide (A.gate t) = gateSmallerSide (B.gate (steps t))) :
    firstTenCenterGraph A false = firstTenCenterGraph B false := by
  have middle (g : Fin 29) : gateSmallerSide g = 14 ↔ g = 14 := by
    revert g
    decide +kernel
  ext e
  rcases e with ⟨a,b⟩
  rw [strip_center_arc_iff30, strip_center_arc_iff30]
  constructor
  · rintro ⟨desc, t, gate, pair⟩
    refine ⟨desc, steps t, ?_, ?_⟩
    · apply (middle _).mp
      rw [← depth, gate]
      decide
    · rw [← pairs, pair, labels, labels]
  · rintro ⟨desc, t, gate, pair⟩
    obtain ⟨u, ut⟩ := steps.surjective t
    refine ⟨desc, u, ?_, ?_⟩
    · apply (middle _).mp
      rw [depth, ut, gate]
      decide
    · rw [pairs, ut, pair, labels, labels]

theorem strip_center_graph_shift30 (V : AllowableHalfPeriod30) (s : Fin 435)
    (labels : ∀ a : Fin 10, firstTenLabel (V.shift s) a = firstTenLabel V a) :
    firstTenCenterGraph (V.shift s) false = firstTenCenterGraph V false :=
  strip_center_graph_eq_of_pairs30 (V.shift s) V (shiftedStep s) labels
    (shift_pair V s) (shift_gateSmallerSide V s)

theorem strip_rotated_rank_graph30 (trace : AllowableHalfPeriod30)
    (blocks : ThreeBlockHalfPeriod30 trace) (tight : TightCriticalProfile30 trace)
    (c : Color) :
    firstTenCenterGraph (colorLeftView30 (trace.shift (colorRotationStep30 trace blocks))
      (rotateBlocks30 trace blocks) (rotateColor30 c)).view false =
      firstTenCenterGraph (colorLeftView30 trace blocks c).view false := by
  let s := colorRotationStep30 trace blocks
  let R := trace.shift s
  let rb := rotateBlocks30 trace blocks
  let b := colorLeftShift30 trace blocks
  let w : Fin 435 := ⟨435 - s.val, by
    have positive : 0 < s.val := by
      by_contra! zero
      have eq : blocks.cut 2 = blocks.cut 0 := by rw [blocks.first_cut]; exact Fin.ext (Nat.eq_zero_of_le_zero zero)
      have a := blocks.color_at_cut 0 0
      have z := blocks.color_at_cut 2 0
      rw [eq] at z
      have table : ∀ c : Color, cutRank 0 c = 0 → cutRank 2 c = 0 → False := by decide +kernel
      exact table _ a z
    omega⟩
  have full : s.val + w.val = 435 := by change s.val + (435 - s.val) = 435; have := s.isLt; omega
  have shiftW : R.shift w = trace.mirror := shift_shift_full30 trace s w full
  have cutW : colorLeftShift30 R rb = w := by apply Fin.ext; rfl
  have reflected : R.mirror.shift w = trace := by rw [mirror_shift30, shiftW, mirror_mirror30]
  fin_cases c
  · change firstTenCenterGraph R.mirror false = firstTenCenterGraph trace false
    have labels := strip_rotated_A_labels30 trace blocks tight
    have same := strip_center_graph_shift30 R.mirror w (fun i => by rw [reflected]; exact (labels i).symm)
    rw [reflected] at same
    exact same.symm
  · change firstTenCenterGraph R false = firstTenCenterGraph (trace.shift b) false
    have mono : b.val ≤ s.val := blocks.cut_mono (by decide : (1 : Fin 4) ≤ 2)
    let delta : Fin 435 := ⟨s.val - b.val, by have := s.isLt; omega⟩
    have add : b.val + delta.val = s.val := by change b.val + (s.val - b.val) = s.val; omega
    have comp : (trace.shift b).shift delta = R := by
      have h := shift_shift_before30 trace b delta (by rw [add]; exact s.isLt)
      have eq : (⟨b.val + delta.val, by rw [add]; exact s.isLt⟩ : Fin 435) = s := Fin.ext add
      simpa only [eq] using h
    have labels := strip_rotated_B_labels30 trace blocks tight
    have same := strip_center_graph_shift30 (trace.shift b) delta (fun i => by rw [comp]; exact labels i)
    rwa [comp] at same
  · change firstTenCenterGraph (R.shift (colorLeftShift30 R rb)) false = firstTenCenterGraph trace.mirror false
    rw [cutW, shiftW]

theorem strip_rotated_flank_ranks30 (trace : AllowableHalfPeriod30)
    (blocks : ThreeBlockHalfPeriod30 trace) (tight : TightCriticalProfile30 trace) (c : Color) :
    flankRanks30 (trace.shift (colorRotationStep30 trace blocks)) (rotateBlocks30 trace blocks)
      (rotated_tight_profile30 trace blocks tight) (rotateColor30 c) = flankRanks30 trace blocks tight c := by
  apply Equiv.ext
  intro k
  let R := trace.shift (colorRotationStep30 trace blocks)
  let rb := rotateBlocks30 trace blocks
  let rt := rotated_tight_profile30 trace blocks tight
  let V := (colorLeftView30 trace blocks c).view
  have inj : Function.Injective (colorRankSnapshot30 trace blocks c) := by
    intro a b eq
    apply firstTenLabel_injective V
    exact (V.order (firstTenCenterEntry30 V 9).time.succ).symm.injective eq
  have newSpec := flankRanks30_spec R rb rt (rotateColor30 c) k
  have oldSpec := flankRanks30_spec trace blocks tight c k
  rw [rotated_rank_snapshot30 trace blocks tight] at newSpec
  have rankEq := inj (newSpec.trans oldSpec.symm)
  apply Fin.ext
  exact congrArg (fun a : Fin 10 => a.val) rankEq

def StripCommonLayout30 (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace)
    (tight : TightCriticalProfile30 trace) (layout : Fin 4) : Prop :=
  ∀ c : Color, let e := flankRanks30 trace blocks tight c
    ((flankLeft30 e 0).val, (flankLeft30 e 1).val, (flankLeft30 e 2).val) = stripLayoutLeftTriple30 layout

theorem strip_rotated_common_layout30 (trace : AllowableHalfPeriod30)
    (blocks : ThreeBlockHalfPeriod30 trace) (tight : TightCriticalProfile30 trace) (layout : Fin 4)
    (common : StripCommonLayout30 trace blocks tight layout) :
    StripCommonLayout30 (trace.shift (colorRotationStep30 trace blocks)) (rotateBlocks30 trace blocks)
      (rotated_tight_profile30 trace blocks tight) layout := by
  intro c
  obtain ⟨d, eq⟩ : ∃ d : Color, rotateColor30 d = c := by
    fin_cases c
    · exact ⟨1, by decide +kernel⟩
    · exact ⟨2, by decide +kernel⟩
    · exact ⟨0, by decide +kernel⟩
  rw [← eq]
  dsimp only
  rw [strip_rotated_flank_ranks30]
  exact common d

end HalvingLines
