module

public import HalvingLinesColorRotation
public import HalvingLinesRound4Final

@[expose] public section


namespace HalvingLines
open AllowableHalfPeriod
open scoped BigOperators
set_option maxRecDepth 5000
set_option maxHeartbeats 1500000

def flankSlot30 (k : Fin 6) : Fin 30 :=
  ⟨if k.val < 3 then 10 + k.val else 14 + k.val, by have := k.isLt; split_ifs <;> omega⟩

theorem flankSlot30_injective : Function.Injective flankSlot30 := by
  intro a b eq
  have h := congrArg (fun p : Fin 30 => p.val) eq
  dsimp only [flankSlot30] at h
  have := a.isLt
  have := b.isLt
  apply Fin.ext
  split_ifs at h <;> omega

theorem exists_flank_rank30 (trace : AllowableHalfPeriod30)
    (blocks : ThreeBlockHalfPeriod30 trace) (tight : TightCriticalProfile30 trace)
    (c : Color) (k : Fin 6) :
    ∃ i : Fin 6, colorRankSnapshot30 trace blocks c (Fin.castLE (by decide) i) = flankSlot30 k := by
  let V := (colorLeftView30 trace blocks c).view
  let s := (firstTenCenterEntry30 V 9).time.succ
  have band (i : Fin 10) : 10 ≤ (V.position (firstTenLabel V i) s).val ∧
      (V.position (firstTenLabel V i) s).val < 10 + 10 :=
    tight_color_present_at_top_entry trace blocks tight c i
  have low : 10 ≤ (flankSlot30 k).val := by dsimp [flankSlot30]; split_ifs <;> omega
  have high : (flankSlot30 k).val < 10 + 10 := by
    dsimp [flankSlot30]; have := k.isLt; split_ifs <;> omega
  obtain ⟨i, pos⟩ := position_band_filled V s (firstTenLabel V) (firstTenLabel_injective V) 10 band _ low high
  have small : i.val < 6 := by
    by_contra! big
    have central := tight_top_four_present_at_top_entry trace blocks tight c i big
    change 13 ≤ (V.position (firstTenLabel V i) s).val ∧
      (V.position (firstTenLabel V i) s).val < 17 at central
    rw [pos] at central
    dsimp [flankSlot30] at central
    split_ifs at central <;> omega
  exact ⟨⟨i.val, small⟩, pos⟩

noncomputable def flankRanks30 (trace : AllowableHalfPeriod30)
    (blocks : ThreeBlockHalfPeriod30 trace) (tight : TightCriticalProfile30 trace)
    (c : Color) : Equiv.Perm (Fin 6) := by
  let rank (k : Fin 6) : Fin 6 := Classical.choose (exists_flank_rank30 trace blocks tight c k)
  have one : Function.Injective rank := by
    intro a b eq
    have ha := Classical.choose_spec (exists_flank_rank30 trace blocks tight c a)
    have hb := Classical.choose_spec (exists_flank_rank30 trace blocks tight c b)
    apply flankSlot30_injective
    exact ha.symm.trans ((congrArg (fun i : Fin 6 => colorRankSnapshot30 trace blocks c
      (Fin.castLE (by decide) i)) eq).trans hb)
  exact Equiv.ofBijective rank ⟨one, Finite.injective_iff_surjective.mp one⟩

theorem flankRanks30_spec (trace : AllowableHalfPeriod30)
    (blocks : ThreeBlockHalfPeriod30 trace) (tight : TightCriticalProfile30 trace) (c : Color) (k : Fin 6) :
    colorRankSnapshot30 trace blocks c (Fin.castLE (by decide) (flankRanks30 trace blocks tight c k)) = flankSlot30 k :=
  Classical.choose_spec (exists_flank_rank30 trace blocks tight c k)

/-- The six low ranks form the complete two flanks, so their rank sum is fifteen. -/
theorem flankRanks30_sum (trace : AllowableHalfPeriod30)
    (blocks : ThreeBlockHalfPeriod30 trace) (tight : TightCriticalProfile30 trace) (c : Color) :
    ∑ k : Fin 6, (flankRanks30 trace blocks tight c k).val = 15 := by
  rw [Equiv.sum_comp]
  decide +kernel

/-- The prefix transport inequalities on the two triples of flank slots. -/
theorem flankRanks30_transfer (trace : AllowableHalfPeriod30)
    (blocks : ThreeBlockHalfPeriod30 trace) (tight : TightCriticalProfile30 trace)
    (c : Color) (p q : Fin 3) (pq : p ≤ q) :
    (flankRanks30 trace blocks tight c (Fin.castLE (by decide) p)).val +
      (flankRanks30 trace blocks tight (rotateColor30 c) ⟨3 + q.val, by have := q.isLt; omega⟩).val ≤ 5 := by
  let a := flankRanks30 trace blocks tight c (Fin.castLE (by decide) p)
  let b := flankRanks30 trace blocks tight (rotateColor30 c) ⟨3 + q.val, by have := q.isLt; omega⟩
  let i : Fin 7 := Fin.castLE (by decide) a
  let d : Fin 4 := ⟨3 - p.val, by have := p.isLt; omega⟩
  have aPos : (colorRankSnapshot30 trace blocks c (lowRank30 i)).val = 13 - d.val := by
    have h := flankRanks30_spec trace blocks tight c (Fin.castLE (by decide) p)
    change (colorRankSnapshot30 trace blocks c (Fin.castLE (by decide) a)).val = _
    change colorRankSnapshot30 trace blocks c (Fin.castLE (by decide) a) = _ at h
    rw [h]
    dsimp [flankSlot30, d]
    have := p.isLt
    rw [ite_eq_left (by omega)]
    omega
  have bPos : 20 - d.val ≤ (colorRankSnapshot30 trace blocks (rotateColor30 c)
      (Fin.castLE (by decide) b)).val := by
    have h := flankRanks30_spec trace blocks tight (rotateColor30 c) ⟨3 + q.val, by have := q.isLt; omega⟩
    rw [h]
    dsimp [flankSlot30, d]
    have := p.isLt
    have := q.isLt
    change p.val ≤ q.val at pq
    rw [ite_eq_right (by omega)]
    omega
  have bound := tight_cyclic_prefix_transport30 trace blocks tight c i d
    (by change 0 < 3 - p.val; have := p.isLt; omega) aPos (Fin.castLE (by decide) b) bPos
  change b.val < i.rev.val at bound
  rw [Fin.val_rev] at bound
  change a.val + b.val ≤ 5
  have : i.val = a.val := rfl
  omega

set_option maxHeartbeats 100000 in
private theorem cyclic_flank_diagonal (f : Color → Equiv.Perm (Fin 6))
    (transfer : ∀ (c : Color) (p q : Fin 3), p ≤ q →
      (f c (Fin.castLE (by decide) p)).val +
        (f (rotateColor30 c) ⟨3 + q.val, by have := q.isLt; omega⟩).val ≤ 5) :
    ∀ (c : Color) (p : Fin 3), (f c (Fin.castLE (by decide) p)).val +
      (f (rotateColor30 c) ⟨3 + p.val, by have := p.isLt; omega⟩).val = 5 := by
  have row (c : Color) : ∑ k : Fin 6, (f c k).val = 15 := by
    rw [Equiv.sum_comp]
    decide +kernel
  have r0 := row 0
  rw [Fin.sum_univ_six] at r0
  change (f 0 0).val + (f 0 1).val + (f 0 2).val + (f 0 3).val + (f 0 4).val + (f 0 5).val = 15 at r0
  have r1 := row 1
  rw [Fin.sum_univ_six] at r1
  change (f 1 0).val + (f 1 1).val + (f 1 2).val + (f 1 3).val + (f 1 4).val + (f 1 5).val = 15 at r1
  have r2 := row 2
  rw [Fin.sum_univ_six] at r2
  change (f 2 0).val + (f 2 1).val + (f 2 2).val + (f 2 3).val + (f 2 4).val + (f 2 5).val = 15 at r2
  have h00 := transfer 0 0 0 le_rfl
  change (f 0 0).val + (f 2 3).val ≤ 5 at h00
  have h01 := transfer 0 1 1 le_rfl
  change (f 0 1).val + (f 2 4).val ≤ 5 at h01
  have h02 := transfer 0 2 2 le_rfl
  change (f 0 2).val + (f 2 5).val ≤ 5 at h02
  have h10 := transfer 1 0 0 le_rfl
  change (f 1 0).val + (f 0 3).val ≤ 5 at h10
  have h11 := transfer 1 1 1 le_rfl
  change (f 1 1).val + (f 0 4).val ≤ 5 at h11
  have h12 := transfer 1 2 2 le_rfl
  change (f 1 2).val + (f 0 5).val ≤ 5 at h12
  have h20 := transfer 2 0 0 le_rfl
  change (f 2 0).val + (f 1 3).val ≤ 5 at h20
  have h21 := transfer 2 1 1 le_rfl
  change (f 2 1).val + (f 1 4).val ≤ 5 at h21
  have h22 := transfer 2 2 2 le_rfl
  change (f 2 2).val + (f 1 5).val ≤ 5 at h22
  intro c p
  fin_cases c <;> fin_cases p
  · change (f 0 0).val + (f 2 3).val = 5
    linarith only [r0, r1, r2, h00, h01, h02, h10, h11, h12, h20, h21, h22]
  · change (f 0 1).val + (f 2 4).val = 5
    linarith only [r0, r1, r2, h00, h01, h02, h10, h11, h12, h20, h21, h22]
  · change (f 0 2).val + (f 2 5).val = 5
    linarith only [r0, r1, r2, h00, h01, h02, h10, h11, h12, h20, h21, h22]
  · change (f 1 0).val + (f 0 3).val = 5
    linarith only [r0, r1, r2, h00, h01, h02, h10, h11, h12, h20, h21, h22]
  · change (f 1 1).val + (f 0 4).val = 5
    linarith only [r0, r1, r2, h00, h01, h02, h10, h11, h12, h20, h21, h22]
  · change (f 1 2).val + (f 0 5).val = 5
    linarith only [r0, r1, r2, h00, h01, h02, h10, h11, h12, h20, h21, h22]
  · change (f 2 0).val + (f 1 3).val = 5
    linarith only [r0, r1, r2, h00, h01, h02, h10, h11, h12, h20, h21, h22]
  · change (f 2 1).val + (f 1 4).val = 5
    linarith only [r0, r1, r2, h00, h01, h02, h10, h11, h12, h20, h21, h22]
  · change (f 2 2).val + (f 1 5).val = 5
    linarith only [r0, r1, r2, h00, h01, h02, h10, h11, h12, h20, h21, h22]

theorem flankRanks30_diagonal (trace : AllowableHalfPeriod30)
    (blocks : ThreeBlockHalfPeriod30 trace) (tight : TightCriticalProfile30 trace) (c : Color) (p : Fin 3) :
    (flankRanks30 trace blocks tight c (Fin.castLE (by decide) p)).val +
      (flankRanks30 trace blocks tight (rotateColor30 c) ⟨3 + p.val, by have := p.isLt; omega⟩).val = 5 :=
  cyclic_flank_diagonal (flankRanks30 trace blocks tight) (flankRanks30_transfer trace blocks tight) c p

def flankLeft30 (e : Equiv.Perm (Fin 6)) (p : Fin 3) : Fin 6 := e (Fin.castLE (by decide) p)
def flankRight30 (e : Equiv.Perm (Fin 6)) (p : Fin 3) : Fin 6 :=
  e ⟨3 + p.val, by have := p.isLt; omega⟩
def inLeftFlank30 (e : Equiv.Perm (Fin 6)) (r : Fin 6) : Prop := ∃ p, flankLeft30 e p = r

private theorem left_iff_not_right30 (e : Equiv.Perm (Fin 6)) (r : Fin 6) :
    inLeftFlank30 e r ↔ ¬ ∃ p, flankRight30 e p = r := by
  constructor
  · rintro ⟨p, hp⟩ ⟨q, hq⟩
    have h := e.injective (hp.trans hq.symm)
    have v := congrArg (fun k : Fin 6 => k.val) h
    change p.val = 3 + q.val at v
    have := p.isLt
    omega
  · intro off
    obtain ⟨k, hk⟩ := e.surjective r
    by_cases low : k.val < 3
    · exact ⟨⟨k.val, low⟩, hk⟩
    · exfalso
      apply off
      refine ⟨⟨k.val - 3, by have := k.isLt; omega⟩, ?_⟩
      change e ⟨3 + (k.val - 3), by omega⟩ = r
      have eq : (⟨3 + (k.val - 3), by have := k.isLt; omega⟩ : Fin 6) = k := Fin.ext (by change 3 + (k.val - 3) = k.val; omega)
      rw [eq, hk]

private theorem cyclic_flank_common_membership30 (f : Color → Equiv.Perm (Fin 6))
    (diagonal : ∀ c p, (flankLeft30 (f c) p).val +
      (flankRight30 (f (rotateColor30 c)) p).val = 5) :
    ∀ c r, inLeftFlank30 (f c) r ↔ inLeftFlank30 (f 0) r := by
  have complementary (c : Color) (p : Fin 3) :
      flankRight30 (f (rotateColor30 c)) p = (flankLeft30 (f c) p).rev := by
    apply Fin.ext
    have d := diagonal c p
    rw [Fin.val_rev]
    have := (flankLeft30 (f c) p).isLt
    omega
  have recurrence (c : Color) (r : Fin 6) :
      inLeftFlank30 (f (rotateColor30 c)) r ↔ ¬ inLeftFlank30 (f c) r.rev := by
    rw [left_iff_not_right30]
    have eq : (∃ p, flankRight30 (f (rotateColor30 c)) p = r) ↔ inLeftFlank30 (f c) r.rev := by
      apply exists_congr
      intro p
      rw [complementary]
      constructor
      · intro h
        have h' := congrArg Fin.rev h
        simpa only [Fin.rev_rev] using h'
      · intro h
        have h' := congrArg Fin.rev h
        simpa only [Fin.rev_rev] using h'
    rw [eq]
  intro c r
  have h0 : inLeftFlank30 (f 2) r ↔ ¬ inLeftFlank30 (f 0) r.rev := recurrence 0 r
  have h1 : inLeftFlank30 (f 0) r ↔ ¬ inLeftFlank30 (f 1) r.rev := recurrence 1 r
  have h2 : inLeftFlank30 (f 1) r ↔ ¬ inLeftFlank30 (f 2) r.rev := recurrence 2 r
  have k0 : inLeftFlank30 (f 2) r.rev ↔ ¬ inLeftFlank30 (f 0) r := by
    have h := recurrence 0 r.rev
    change inLeftFlank30 (f 2) r.rev ↔ ¬ inLeftFlank30 (f 0) r.rev.rev at h
    simpa only [Fin.rev_rev] using h
  have k1 : inLeftFlank30 (f 0) r.rev ↔ ¬ inLeftFlank30 (f 1) r := by
    have h := recurrence 1 r.rev
    change inLeftFlank30 (f 0) r.rev ↔ ¬ inLeftFlank30 (f 1) r.rev.rev at h
    simpa only [Fin.rev_rev] using h
  have k2 : inLeftFlank30 (f 1) r.rev ↔ ¬ inLeftFlank30 (f 2) r := by
    have h := recurrence 2 r.rev
    change inLeftFlank30 (f 1) r.rev ↔ ¬ inLeftFlank30 (f 2) r.rev.rev at h
    simpa only [Fin.rev_rev] using h
  fin_cases c <;> tauto

private theorem sorted_triple_eq30 (a b : Fin 3 → Fin 6)
    (a01 : a 0 < a 1) (a12 : a 1 < a 2) (b01 : b 0 < b 1) (b12 : b 1 < b 2)
    (same : ∀ r, (∃ p, a p = r) ↔ ∃ p, b p = r) : a = b := by
  have m (p : Fin 3) : a p = b 0 ∨ a p = b 1 ∨ a p = b 2 := by
    obtain ⟨q, eq⟩ := (same (a p)).mp ⟨p, rfl⟩
    fin_cases q <;> tauto
  have n (p : Fin 3) : b p = a 0 ∨ b p = a 1 ∨ b p = a 2 := by
    obtain ⟨q, eq⟩ := (same (b p)).mpr ⟨p, rfl⟩
    fin_cases q <;> tauto
  have m0 := m 0
  have m1 := m 1
  have m2 := m 2
  have n0 := n 0
  have n1 := n 1
  have n2 := n 2
  funext p
  simp only [← Fin.val_inj] at m0 m1 m2 n0 n1 n2
  change (a 0).val < (a 1).val at a01
  change (a 1).val < (a 2).val at a12
  change (b 0).val < (b 1).val at b01
  change (b 1).val < (b 2).val at b12
  fin_cases p
  · apply Fin.ext
    change (a 0).val = (b 0).val
    omega
  · apply Fin.ext
    change (a 1).val = (b 1).val
    omega
  · apply Fin.ext
    change (a 2).val = (b 2).val
    omega

/-- Every color has exactly the same ordered two-flank rank arrangement. -/
theorem flankRanks30_common (trace : AllowableHalfPeriod30)
    (blocks : ThreeBlockHalfPeriod30 trace) (tight : TightCriticalProfile30 trace) :
    ∀ c, flankRanks30 trace blocks tight c = flankRanks30 trace blocks tight 0 := by
  let f := flankRanks30 trace blocks tight
  have diag (c : Color) (p : Fin 3) :
      (flankLeft30 (f c) p).val + (flankRight30 (f (rotateColor30 c)) p).val = 5 :=
    flankRanks30_diagonal trace blocks tight c p
  have sorted (c : Color) : flankLeft30 (f c) 0 < flankLeft30 (f c) 1 ∧
      flankLeft30 (f c) 1 < flankLeft30 (f c) 2 := by
    have h01 := flankRanks30_transfer trace blocks tight c 0 1 (by decide)
    have h12 := flankRanks30_transfer trace blocks tight c 1 2 (by decide)
    have d1 := diag c 1
    have d2 := diag c 2
    have ne01 : flankLeft30 (f c) 0 ≠ flankLeft30 (f c) 1 := fun h => (by decide : (0 : Fin 6) ≠ 1) ((f c).injective h)
    have ne12 : flankLeft30 (f c) 1 ≠ flankLeft30 (f c) 2 := fun h => (by decide : (1 : Fin 6) ≠ 2) ((f c).injective h)
    change (flankLeft30 (f c) 0).val + (flankRight30 (f (rotateColor30 c)) 1).val ≤ 5 at h01
    change (flankLeft30 (f c) 1).val + (flankRight30 (f (rotateColor30 c)) 2).val ≤ 5 at h12
    have ne01 := Fin.val_ne_iff.mpr ne01
    have ne12 := Fin.val_ne_iff.mpr ne12
    change (flankLeft30 (f c) 0).val < (flankLeft30 (f c) 1).val ∧
      (flankLeft30 (f c) 1).val < (flankLeft30 (f c) 2).val
    omega
  have sameLeft (c : Color) : flankLeft30 (f c) = flankLeft30 (f 0) :=
    sorted_triple_eq30 _ _ (sorted c).1 (sorted c).2 (sorted 0).1 (sorted 0).2
      (cyclic_flank_common_membership30 f diag c)
  intro c
  apply Equiv.ext
  intro k
  change f c k = f 0 k
  by_cases low : k.val < 3
  · exact congrFun (sameLeft c) ⟨k.val, low⟩
  · let p : Fin 3 := ⟨k.val - 3, by have := k.isLt; omega⟩
    have eq : (⟨3 + p.val, by have := p.isLt; omega⟩ : Fin 6) = k := Fin.ext (by dsimp [p]; omega)
    have d : (f c k).val + (flankLeft30 (f 1) p).val = 5 := by
      have h := diag 1 p
      change (flankLeft30 (f 1) p).val + (f 0 ⟨3 + p.val, by omega⟩).val = 5 at h
      have hc := diag (rotateColor30 c) p
      have hcc := diag (rotateColor30 (rotateColor30 c)) p
      have table : ∀ c : Color, rotateColor30 (rotateColor30 (rotateColor30 c)) = c := by decide +kernel
      rw [table] at hcc
      rw [show flankRight30 (f c) p = f c k from congrArg (f c) eq,
        congrFun (sameLeft (rotateColor30 (rotateColor30 c))) p,
        ← congrFun (sameLeft 1) p] at hcc
      omega
    have d0 := diag 1 p
    change (flankLeft30 (f 1) p).val + (f 0 ⟨3 + p.val, by omega⟩).val = 5 at d0
    rw [eq] at d0
    apply Fin.ext
    omega

theorem flankRanks30_sorted (trace : AllowableHalfPeriod30)
    (blocks : ThreeBlockHalfPeriod30 trace) (tight : TightCriticalProfile30 trace) (c : Color) :
    flankLeft30 (flankRanks30 trace blocks tight c) 0 < flankLeft30 (flankRanks30 trace blocks tight c) 1 ∧
    flankLeft30 (flankRanks30 trace blocks tight c) 1 < flankLeft30 (flankRanks30 trace blocks tight c) 2 := by
  let f := flankRanks30 trace blocks tight
  have h01 := flankRanks30_transfer trace blocks tight c 0 1 (by decide)
  have h12 := flankRanks30_transfer trace blocks tight c 1 2 (by decide)
  have d1 := flankRanks30_diagonal trace blocks tight c 1
  have d2 := flankRanks30_diagonal trace blocks tight c 2
  have ne01 : flankLeft30 (f c) 0 ≠ flankLeft30 (f c) 1 := fun h => (by decide : (0 : Fin 6) ≠ 1) ((f c).injective h)
  have ne12 : flankLeft30 (f c) 1 ≠ flankLeft30 (f c) 2 := fun h => (by decide : (1 : Fin 6) ≠ 2) ((f c).injective h)
  have ne01 := Fin.val_ne_iff.mpr ne01
  have ne12 := Fin.val_ne_iff.mpr ne12
  change (flankLeft30 (f c) 0).val + (flankRight30 (f (rotateColor30 c)) 1).val ≤ 5 at h01
  change (flankLeft30 (f c) 1).val + (flankRight30 (f (rotateColor30 c)) 2).val ≤ 5 at h12
  change (flankLeft30 (f c) 1).val + (flankRight30 (f (rotateColor30 c)) 1).val = 5 at d1
  change (flankLeft30 (f c) 2).val + (flankRight30 (f (rotateColor30 c)) 2).val = 5 at d2
  change (flankLeft30 (f c) 0).val < (flankLeft30 (f c) 1).val ∧
    (flankLeft30 (f c) 1).val < (flankLeft30 (f c) 2).val
  omega

theorem flankRanks30_complementary (trace : AllowableHalfPeriod30)
    (blocks : ThreeBlockHalfPeriod30 trace) (tight : TightCriticalProfile30 trace) (c : Color) (p : Fin 3) :
    (flankLeft30 (flankRanks30 trace blocks tight c) p).val +
      (flankRight30 (flankRanks30 trace blocks tight c) p).val = 5 := by
  have h := flankRanks30_diagonal trace blocks tight c p
  rw [flankRanks30_common trace blocks tight c,
    flankRanks30_common trace blocks tight (rotateColor30 c)] at h
  rw [flankRanks30_common trace blocks tight c]
  exact h

private theorem snapshot_injective30 (trace : AllowableHalfPeriod30)
    (blocks : ThreeBlockHalfPeriod30 trace) (c : Color) :
    Function.Injective (colorRankSnapshot30 trace blocks c) := by
  intro a b eq
  let V := (colorLeftView30 trace blocks c).view
  exact firstTenLabel_injective V ((V.order (firstTenCenterEntry30 V 9).time.succ).symm.injective eq)

/-- A nineteen-halving color forces one of four explicit flank triples,
and the same triple holds for every color. Ranks are zero based. -/
theorem tight_score19_global_flank_templates (trace : AllowableHalfPeriod30)
    (blocks : ThreeBlockHalfPeriod30 trace) (tight : TightCriticalProfile30 trace)
    (maxColor : Color) (maximum : monochromaticMiddleCount trace blocks maxColor = 19) :
    ∀ c : Color,
      let e := flankRanks30 trace blocks tight c
      ((flankLeft30 e 0).val, (flankLeft30 e 1).val, (flankLeft30 e 2).val) ∈
        ({(0, 2, 4), (0, 3, 4), (1, 2, 5), (1, 3, 5)} : Finset (ℕ × ℕ × ℕ)) := by
  let e := flankRanks30 trace blocks tight maxColor
  have ext := tight_score19_extreme_ranks trace blocks tight maxColor maximum
  change ((colorRankSnapshot30 trace blocks maxColor 0).val = 10 ∧
    (colorRankSnapshot30 trace blocks maxColor 1).val = 19) ∨
    ((colorRankSnapshot30 trace blocks maxColor 0).val = 19 ∧
      (colorRankSnapshot30 trace blocks maxColor 1).val = 10) at ext
  have firstPos := flankRanks30_spec trace blocks tight maxColor 0
  have lastPos := flankRanks30_spec trace blocks tight maxColor 5
  have ends : ((e 0).val = 0 ∧ (e 5).val = 1) ∨ ((e 0).val = 1 ∧ (e 5).val = 0) := by
    have rankAt (k : Fin 6) (r : Fin 10)
        (same : (colorRankSnapshot30 trace blocks maxColor r).val = (flankSlot30 k).val) :
        (e k).val = r.val := by
      have h := (snapshot_injective30 trace blocks maxColor) ((flankRanks30_spec trace blocks tight maxColor k).trans (Fin.ext same).symm)
      exact congrArg (fun i : Fin 10 => i.val) h
    rcases ext with h | h
    · exact Or.inl ⟨rankAt 0 0 h.1, rankAt 5 1 h.2⟩
    · exact Or.inr ⟨rankAt 0 1 h.2, rankAt 5 0 h.1⟩
  have d0 := flankRanks30_complementary trace blocks tight maxColor 0
  have d1 := flankRanks30_complementary trace blocks tight maxColor 1
  have d2 := flankRanks30_complementary trace blocks tight maxColor 2
  have order := flankRanks30_sorted trace blocks tight maxColor
  change (e 0).val < (e 1).val ∧ (e 1).val < (e 2).val at order
  change (e 0).val + (e 3).val = 5 at d0
  change (e 1).val + (e 4).val = 5 at d1
  change (e 2).val + (e 5).val = 5 at d2
  have distinct (a b : Fin 6) (ne : a ≠ b) : (e a).val ≠ (e b).val :=
    fun h => ne (e.injective (Fin.ext h))
  have ne10 := distinct 1 0 (by decide)
  have ne13 := distinct 1 3 (by decide)
  have ne15 := distinct 1 5 (by decide)
  have one : ((e 0).val, (e 1).val, (e 2).val) ∈
      ({(0, 2, 4), (0, 3, 4), (1, 2, 5), (1, 3, 5)} : Finset (ℕ × ℕ × ℕ)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    omega
  intro c
  dsimp only
  have common : flankRanks30 trace blocks tight c = e :=
    (flankRanks30_common trace blocks tight c).trans (flankRanks30_common trace blocks tight maxColor).symm
  rw [common]
  exact one

/-- Once any color attains nineteen, the fourth rank is in a middle
flank slot and the fifth rank is in an inner flank slot for every color. -/
theorem tight_score19_global_middle_inner (trace : AllowableHalfPeriod30)
    (blocks : ThreeBlockHalfPeriod30 trace) (tight : TightCriticalProfile30 trace)
    (maxColor : Color) (maximum : monochromaticMiddleCount trace blocks maxColor = 19) (c : Color) :
    ((colorRankSnapshot30 trace blocks c 3).val = 11 ∨ (colorRankSnapshot30 trace blocks c 3).val = 18) ∧
    ((colorRankSnapshot30 trace blocks c 4).val = 12 ∨ (colorRankSnapshot30 trace blocks c 4).val = 17) := by
  let e := flankRanks30 trace blocks tight c
  have patterns := tight_score19_global_flank_templates trace blocks tight maxColor maximum c
  change ((e 0).val, (e 1).val, (e 2).val) ∈
    ({(0, 2, 4), (0, 3, 4), (1, 2, 5), (1, 3, 5)} : Finset (ℕ × ℕ × ℕ)) at patterns
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at patterns
  have d0 := flankRanks30_complementary trace blocks tight c 0
  have d1 := flankRanks30_complementary trace blocks tight c 1
  have d2 := flankRanks30_complementary trace blocks tight c 2
  change (e 0).val + (e 3).val = 5 at d0
  change (e 1).val + (e 4).val = 5 at d1
  change (e 2).val + (e 5).val = 5 at d2
  have atRank (k : Fin 6) (r : Fin 10) (same : (e k).val = r.val) :
      (colorRankSnapshot30 trace blocks c r).val = (flankSlot30 k).val := by
    have eq : (Fin.castLE (by decide) (e k) : Fin 10) = r := Fin.ext same
    have h := flankRanks30_spec trace blocks tight c k
    change colorRankSnapshot30 trace blocks c (Fin.castLE (by decide) (e k)) = _ at h
    rw [eq] at h
    exact congrArg (fun i : Fin 30 => i.val) h
  rcases patterns with h | h | h | h
  · exact ⟨Or.inr (atRank 4 3 (by omega)), Or.inl (atRank 2 4 h.2.2)⟩
  · exact ⟨Or.inl (atRank 1 3 h.2.1), Or.inl (atRank 2 4 h.2.2)⟩
  · exact ⟨Or.inr (atRank 4 3 (by omega)), Or.inr (atRank 3 4 (by omega))⟩
  · exact ⟨Or.inl (atRank 1 3 h.2.1), Or.inr (atRank 3 4 (by omega))⟩

theorem tight_score19_global_rank_caps (trace : AllowableHalfPeriod30)
    (blocks : ThreeBlockHalfPeriod30 trace) (tight : TightCriticalProfile30 trace)
    (maxColor : Color) (maximum : monochromaticMiddleCount trace blocks maxColor = 19) (c : Color) :
    let G := firstTenCenterGraph (colorLeftView30 trace blocks c).view false
    rankOut G 3 ≤ 2 ∧ rankOut G 4 ≤ 3 := by
  have slots := tight_score19_global_middle_inner trace blocks tight maxColor maximum c
  have left3 := tight_rankOut_halving_le_snapshot_slot trace blocks tight c 3 false
  have right3 := tight_rankOut_halving_le_snapshot_slot trace blocks tight c 3 true
  have left4 := tight_rankOut_halving_le_snapshot_slot trace blocks tight c 4 false
  have right4 := tight_rankOut_halving_le_snapshot_slot trace blocks tight c 4 true
  let G := firstTenCenterGraph (colorLeftView30 trace blocks c).view false
  change rankOut G 3 ≤ (colorRankSnapshot30 trace blocks c 3).val - 9 at left3
  change rankOut G 3 ≤ 20 - (colorRankSnapshot30 trace blocks c 3).val at right3
  change rankOut G 4 ≤ (colorRankSnapshot30 trace blocks c 4).val - 9 at left4
  change rankOut G 4 ≤ 20 - (colorRankSnapshot30 trace blocks c 4).val at right4
  change rankOut G 3 ≤ 2 ∧ rankOut G 4 ≤ 3
  omega

/-- At the fifth rank's inner flank slot, a foreign halving in the
relevant time interval forces the combined fourth/fifth score below five. -/
theorem tight_score19_foreign_forces_flank_loss (trace : AllowableHalfPeriod30)
    (blocks : ThreeBlockHalfPeriod30 trace) (tight : TightCriticalProfile30 trace)
    (maxColor : Color) (maximum : monochromaticMiddleCount trace blocks maxColor = 19)
    (c : Color) (front : Bool)
    (side : if front then (colorRankSnapshot30 trace blocks c 4).val = 17
      else (colorRankSnapshot30 trace blocks c 4).val = 12)
    (foreign : ForeignMiddleWitness30 (colorLeftView30 trace blocks c).view 4
      (firstTenCenterEntry30 (colorLeftView30 trace blocks c).view 9).time.succ front) :
    let G := firstTenCenterGraph (colorLeftView30 trace blocks c).view false
    rankOut G 3 + rankOut G 4 ≤ 4 := by
  have caps := tight_score19_global_rank_caps trace blocks tight maxColor maximum c
  have strict := tight_rankOut_strict_snapshot_of_foreign trace blocks tight c 4 front foreign
  let G := firstTenCenterGraph (colorLeftView30 trace blocks c).view false
  change rankOut G 3 + rankOut G 4 ≤ 4
  change rankOut G 3 ≤ 2 ∧ rankOut G 4 ≤ 3 at caps
  cases front
  · change (colorRankSnapshot30 trace blocks c 4).val = 12 at side
    change rankOut G 4 + 1 ≤ (colorRankSnapshot30 trace blocks c 4).val - 9 at strict
    rw [side] at strict
    omega
  · change (colorRankSnapshot30 trace blocks c 4).val = 17 at side
    change rankOut G 4 + 1 ≤ 20 - (colorRankSnapshot30 trace blocks c 4).val at strict
    rw [side] at strict
    omega

/-- The precise rank contributions needed in the terminal propagation:
a score of nineteen saturates all components, while a score of eighteen
with one suppressed component saturates the other relevant component. -/
theorem tight_terminal_component_saturation30 (trace : AllowableHalfPeriod30)
    (blocks : ThreeBlockHalfPeriod30 trace) (tight : TightCriticalProfile30 trace)
    (maxColor : Color) (maximum : monochromaticMiddleCount trace blocks maxColor = 19) (c : Color) :
    let G := firstTenCenterGraph (colorLeftView30 trace blocks c).view false
    (monochromaticMiddleCount trace blocks c = 19 →
      rankOut G 3 = 2 ∧ rankOut G 4 = 3 ∧ rankBottomContribution G = 3) ∧
    (monochromaticMiddleCount trace blocks c = 18 → rankOut G 4 ≤ 2 → rankBottomContribution G = 3) ∧
    (monochromaticMiddleCount trace blocks c = 18 → rankBottomContribution G ≤ 2 → rankOut G 4 = 3) := by
  let V := (colorLeftView30 trace blocks c).view
  let G := firstTenCenterGraph V false
  have descending := firstTenCenterGraph_descending V false
  have allowance := firstTenCenterGraph_allowance V false
  have high : rankHighContribution G ≤ 11 := rank_high_bound11 G descending allowance
  have bottom : rankBottomContribution G ≤ 3 := rank_bottom_bound3 G descending
  have caps := tight_score19_global_rank_caps trace blocks tight maxColor maximum c
  change rankOut G 3 ≤ 2 ∧ rankOut G 4 ≤ 3 at caps
  have total : monochromaticMiddleCount trace blocks c = rankHighContribution G +
      rankOut G 3 + rankOut G 4 + rankBottomContribution G := by
    rw [← rank_components G descending]
    exact ((colorLeftView30 trace blocks c).graph_card false).symm
  change (_ → rankOut G 3 = 2 ∧ rankOut G 4 = 3 ∧ rankBottomContribution G = 3) ∧
    (_ → rankOut G 4 ≤ 2 → rankBottomContribution G = 3) ∧
    (_ → rankBottomContribution G ≤ 2 → rankOut G 4 = 3)
  omega

/-- A hypothetical score above the target has one common explicit flank
layout and the individual rank bounds needed for the terminal local claims. -/
theorem tight_above_target_template_reduction30 (trace : AllowableHalfPeriod30)
    (blocks : ThreeBlockHalfPeriod30 trace) (tight : TightCriticalProfile30 trace)
    (high : 54 < ∑ c : Color, monochromaticMiddleCount trace blocks c) :
    ∃ pattern : ℕ × ℕ × ℕ,
      pattern ∈ ({(0, 2, 4), (0, 3, 4), (1, 2, 5), (1, 3, 5)} : Finset (ℕ × ℕ × ℕ)) ∧
      ∀ c : Color,
        let e := flankRanks30 trace blocks tight c
        let G := firstTenCenterGraph (colorLeftView30 trace blocks c).view false
        ((flankLeft30 e 0).val, (flankLeft30 e 1).val, (flankLeft30 e 2).val) = pattern ∧
          rankOut G 3 ≤ 2 ∧ rankOut G 4 ≤ 3 := by
  have existsMax : ∃ c : Color, monochromaticMiddleCount trace blocks c = 19 := by
    by_contra! absent
    have upper (c : Color) : monochromaticMiddleCount trace blocks c ≤ 18 := by
      have cap := tight_monochromatic_halving_le19 trace blocks tight c
      have ne := absent c
      omega
    rw [Fin.sum_univ_three] at high
    have h0 := upper 0
    have h1 := upper 1
    have h2 := upper 2
    omega
  obtain ⟨maxColor, maximum⟩ := existsMax
  let e := flankRanks30 trace blocks tight 0
  refine ⟨((flankLeft30 e 0).val, (flankLeft30 e 1).val, (flankLeft30 e 2).val),
    tight_score19_global_flank_templates trace blocks tight maxColor maximum 0, ?_⟩
  intro c
  refine ⟨?_, tight_score19_global_rank_caps trace blocks tight maxColor maximum c⟩
  rw [flankRanks30_common trace blocks tight c]

end HalvingLines
