module

public import HalvingLinesMiddleGates
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section

set_option backward.privateInPublic true


namespace HalvingLines

open scoped BigOperators

abbrev Color := Fin 3

/-- Positions and swaps in the three-block half-period use zero-based labels. -/
def blockOfPosition (i : Fin 30) : Color := ⟨i.val / 10, by omega⟩

def cutRank (p : Fin 4) (c : Color) : Color :=
  if p = 0 then c
  else if p = 1 then if c = 0 then 1 else if c = 1 then 0 else 2
  else if p = 2 then if c = 0 then 2 else if c = 1 then 0 else 1
  else c.rev

def phaseLeft (p : Fin 3) : Color := if p = 2 then 1 else 0

def phaseRight (p : Fin 3) : Color := if p = 0 then 1 else 2

/-- A half-period with block orders ABC, BAC, BCA, CBA at the four cuts. -/
structure ThreeBlockHalfPeriod30 (trace : AllowableHalfPeriod30) where
  color : Fin 30 → Color
  cut : Fin 4 → Fin 436
  cut_mono : Monotone cut
  first_cut : cut 0 = 0
  last_cut : cut 3 = Fin.last 435
  color_at_cut (p : Fin 4) (i : Fin 30) :
    cutRank p (color (trace.order (cut p) i)) = blockOfPosition i

private def swapLabels (trace : AllowableHalfPeriod30) (t : Fin 435) : Finset (Fin 30) :=
  {trace.order t.castSucc (trace.gate t).castSucc, trace.order t.castSucc (trace.gate t).succ}

def precedes (trace : AllowableHalfPeriod30) (k : Fin 436) (a b : Fin 30) : Prop :=
  (trace.order k).symm a < (trace.order k).symm b

private instance (trace : AllowableHalfPeriod30) (k : Fin 436) (a b : Fin 30) :
    Decidable (precedes trace k a b) := inferInstanceAs (Decidable (_ < _))

private theorem precedes_step (trace : AllowableHalfPeriod30) (t : Fin 435)
    (a b : Fin 30) : precedes trace t.succ a b ↔
      if swapLabels trace t = {a, b} then precedes trace t.castSucc b a
      else precedes trace t.castSucc a b := by
  let g := trace.gate t
  let prev := trace.order t.castSucc
  let after := trace.order t.succ
  have inverse (x : Fin 30) : after.symm x = Equiv.swap g.castSucc g.succ (prev.symm x) := by
    apply after.injective
    rw [Equiv.apply_symm_apply]
    change x = trace.order t.succ (Equiv.swap g.castSucc g.succ (prev.symm x))
    rw [trace.adjacent]
    change x = prev (Equiv.swap g.castSucc g.succ (Equiv.swap g.castSucc g.succ (prev.symm x)))
    simp only [Equiv.swap_apply_self, Equiv.apply_symm_apply]
  have distinct : prev g.castSucc ≠ prev g.succ := by
    intro eq
    have h := congrArg Fin.val (prev.injective eq)
    simp at h
  have pair : swapLabels trace t = {a, b} ↔
      (prev.symm a = g.castSucc ∧ prev.symm b = g.succ) ∨
        (prev.symm a = g.succ ∧ prev.symm b = g.castSucc) := by
    change ({prev g.castSucc, prev g.succ} : Finset (Fin 30)) = {a, b} ↔ _
    rw [unordered_pair_eq distinct]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl ⟨by simpa using congrArg prev.symm h1.symm,
          by simpa using congrArg prev.symm h2.symm⟩
      · exact Or.inr ⟨by simpa using congrArg prev.symm h2.symm,
          by simpa using congrArg prev.symm h1.symm⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl ⟨by simpa using (congrArg prev h1).symm,
          by simpa using (congrArg prev h2).symm⟩
      · exact Or.inr ⟨by simpa using (congrArg prev h2).symm,
          by simpa using (congrArg prev h1).symm⟩
  change after.symm a < after.symm b ↔ _
  rw [inverse a, inverse b, adjacent_order]
  simp only [pair, precedes]
  split_ifs <;> rfl

private theorem precedes_interval (trace : AllowableHalfPeriod30) (a b : Fin 30)
    (start finish : Fin 436) (ordered : start ≤ finish)
    (no_swap : ∀ t : Fin 435, start.val ≤ t.val → t.val < finish.val →
      swapLabels trace t ≠ {a, b}) :
    precedes trace start a b ↔ precedes trace finish a b := by
  have go (k : ℕ) (hk : k ≤ finish.val) (hs : start.val ≤ k) :
      precedes trace start a b ↔ precedes trace ⟨k, by omega⟩ a b := by
    induction k with
    | zero =>
      have eq : start = (⟨0, by decide⟩ : Fin 436) := Fin.ext (by change start.val = 0; omega)
      rw [eq]
    | succ k ih =>
      by_cases h : start.val ≤ k
      · let t : Fin 435 := ⟨k, by omega⟩
        have ht := no_swap t h (by dsimp [t]; omega)
        have step := precedes_step trace t a b
        rw [ite_eq_right ht] at step
        exact (ih (by omega) h).trans step.symm
      · have eq : start = (⟨k + 1, by omega⟩ : Fin 436) :=
          Fin.ext (by change start.val = k + 1; omega)
        rw [eq]
  exact go finish.val le_rfl ordered

theorem precedes_at_interval_of_swap (trace : AllowableHalfPeriod30)
    (start finish : Fin 436) (t : Fin 435) (hs : start.val ≤ t.val) (hf : t.val < finish.val) :
    precedes trace start (trace.order t.castSucc (trace.gate t).castSucc)
      (trace.order t.castSucc (trace.gate t).succ) ∧
    ¬ precedes trace finish (trace.order t.castSucc (trace.gate t).castSucc)
      (trace.order t.castSucc (trace.gate t).succ) := by
  let a := trace.order t.castSucc (trace.gate t).castSucc
  let b := trace.order t.castSucc (trace.gate t).succ
  have before : precedes trace t.castSucc a b := by
    simp [precedes, a, b, Fin.lt_def]
  have after : ¬ precedes trace t.succ a b := by
    rw [precedes_step, ite_eq_left (show swapLabels trace t = {a, b} from rfl)]
    simp [precedes, a, b, Fin.lt_def]
  refine ⟨?_, ?_⟩
  · apply (precedes_interval trace a b start t.castSucc hs ?_).mpr before
    intro s _ hst heq
    have eq := trace.noRepeat (show swapLabels trace s = swapLabels trace t from heq)
    subst s
    exact (lt_irrefl _ hst)
  · intro pos
    apply after
    apply (precedes_interval trace a b t.succ finish (by change t.val + 1 ≤ finish.val; omega) ?_).mpr pos
    intro s hts _ heq
    have eq := trace.noRepeat (show swapLabels trace s = swapLabels trace t from heq)
    subst s
    change t.val + 1 ≤ t.val at hts
    omega

private theorem cutRank_inj (p : Fin 4) : Function.Injective (cutRank p) := by
  unfold Function.Injective
  revert p
  decide +kernel

private theorem precedes_at_cut (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace)
    (p : Fin 4) (a b : Fin 30) (colors : blocks.color a ≠ blocks.color b) :
    precedes trace (blocks.cut p) a b ↔ cutRank p (blocks.color a) < cutRank p (blocks.color b) := by
  let i := (trace.order (blocks.cut p)).symm a
  let j := (trace.order (blocks.cut p)).symm b
  have hi : cutRank p (blocks.color a) = blockOfPosition i := by
    simpa [i] using blocks.color_at_cut p i
  have hj : cutRank p (blocks.color b) = blockOfPosition j := by
    simpa [j] using blocks.color_at_cut p j
  have hn : blockOfPosition i ≠ blockOfPosition j := by
    intro eq
    exact colors (cutRank_inj p (hi.trans (eq.trans hj.symm)))
  change i < j ↔ _
  rw [hi, hj]
  have hn' : (blockOfPosition i).val ≠ (blockOfPosition j).val := fun e => hn (Fin.ext e)
  simp only [Fin.lt_def, blockOfPosition] at hn' ⊢
  omega

private theorem changed_colors (p : Fin 3) (a b : Color)
    (h1 : cutRank p.castSucc a < cutRank p.castSucc b)
    (h2 : ¬ cutRank p.succ a < cutRank p.succ b) : a = phaseLeft p ∧ b = phaseRight p := by
  revert p a b
  decide +kernel

/-- In each phase, different-color swaps use exactly the two active colors,
in the direction determined by the before and after block orders. -/
theorem threeBlock_swap_direction (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace)
    (p : Fin 3) (t : Fin 435) (start : (blocks.cut p.castSucc).val ≤ t.val)
    (finish : t.val < (blocks.cut p.succ).val)
    (different : blocks.color (trace.order t.castSucc (trace.gate t).castSucc) ≠
      blocks.color (trace.order t.castSucc (trace.gate t).succ)) :
    blocks.color (trace.order t.castSucc (trace.gate t).castSucc) = phaseLeft p ∧
    blocks.color (trace.order t.castSucc (trace.gate t).succ) = phaseRight p := by
  obtain ⟨h1, h2⟩ := precedes_at_interval_of_swap trace _ _ t start finish
  apply changed_colors
  · exact (precedes_at_cut trace blocks _ _ _ different).mp h1
  · exact fun h => h2 ((precedes_at_cut trace blocks _ _ _ different).mpr h)

private def prefixWeight (g : Fin 29) (c : Color) (i : Fin 30) (x : Color) : ℕ :=
  if i.val ≤ g.val ∧ x = c then 1 else 0

private def prefixColorCount (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace)
    (time : Fin 436) (g : Fin 29) (c : Color) : ℕ :=
  ∑ i : Fin 30, prefixWeight g c i (blocks.color (trace.order time i))

/-- Weight 1 for a swap at the chosen gate between different colors. -/
def bichromaticGateWeight (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace)
    (g : Fin 29) (t : Fin 435) : ℕ :=
  if trace.gate t = g ∧ blocks.color (trace.order t.castSucc (trace.gate t).castSucc) ≠
      blocks.color (trace.order t.castSucc (trace.gate t).succ) then 1 else 0

private theorem sum_without_two {α : Type} [Fintype α] [DecidableEq α]
    (f : α → ℕ) (a b : α) (hne : a ≠ b) :
    (∑ i, f i) = (∑ i ∈ ((Finset.univ.erase a).erase b), f i) + f a + f b := by
  have ha := Finset.sum_erase_add Finset.univ f (Finset.mem_univ a)
  have hb := Finset.sum_erase_add (Finset.univ.erase a) f
    (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ b⟩)
  omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem local_prefix_delta (g j : Fin 29) (c a b : Color)
    (direction : a ≠ b → a = c ∧ b ≠ c) :
    prefixWeight g c j.castSucc a + prefixWeight g c j.succ b =
      prefixWeight g c j.castSucc b + prefixWeight g c j.succ a +
        (if j = g ∧ a ≠ b then 1 else 0) := by
  revert g j c a b
  decide +kernel

private theorem prefix_delta_step (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace)
    (p : Fin 3) (g : Fin 29) (t : Fin 435) (hs : (blocks.cut p.castSucc).val ≤ t.val)
    (hf : t.val < (blocks.cut p.succ).val) :
    prefixColorCount trace blocks t.castSucc g (phaseLeft p) =
      prefixColorCount trace blocks t.succ g (phaseLeft p) + bichromaticGateWeight trace blocks g t := by
  let j := trace.gate t
  let a := j.castSucc
  let b := j.succ
  let c := phaseLeft p
  let prior := fun i : Fin 30 => prefixWeight g c i (blocks.color (trace.order t.castSucc i))
  let later := fun i : Fin 30 => prefixWeight g c i (blocks.color (trace.order t.succ i))
  have hne : a ≠ b := by
    intro eq
    have h := congrArg Fin.val eq
    change j.val = j.val + 1 at h
    omega
  have remaining : (∑ i ∈ ((Finset.univ.erase a).erase b), prior i) =
      ∑ i ∈ ((Finset.univ.erase a).erase b), later i := by
    apply Finset.sum_congr rfl
    intro i hi
    have hia : i ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    have hib : i ≠ b := (Finset.mem_erase.mp hi).1
    dsimp [prior, later]
    rw [trace.adjacent, Equiv.swap_apply_of_ne_of_ne hia hib]
  have hleft : later a = prefixWeight g c a (blocks.color (trace.order t.castSucc b)) := by
    dsimp [later]
    rw [trace.adjacent]
    change prefixWeight g c a (blocks.color (trace.order t.castSucc (Equiv.swap a b a))) = _
    rw [Equiv.swap_apply_left]
  have hright : later b = prefixWeight g c b (blocks.color (trace.order t.castSucc a)) := by
    dsimp [later]
    rw [trace.adjacent]
    change prefixWeight g c b (blocks.color (trace.order t.castSucc (Equiv.swap a b b))) = _
    rw [Equiv.swap_apply_right]
  have changeTerms := local_prefix_delta g j c
    (blocks.color (trace.order t.castSucc a)) (blocks.color (trace.order t.castSucc b)) (by
      intro different
      obtain ⟨hl, hr⟩ := threeBlock_swap_direction trace blocks p t hs hf different
      exact ⟨hl, fun eq => different (hl.trans eq.symm)⟩)
  change prior a + prior b = _ at changeTerms
  rw [← hleft, ← hright] at changeTerms
  change prior a + prior b = later a + later b + bichromaticGateWeight trace blocks g t at changeTerms
  change (∑ i, prior i) = (∑ i, later i) + _
  rw [sum_without_two prior a b hne, sum_without_two later a b hne, remaining]
  simpa only [Nat.add_assoc] using
    congrArg (fun k => (∑ i ∈ ((Finset.univ.erase a).erase b), later i) + k) changeTerms

private theorem sum_from_steps (f w : ℕ → ℕ) {a b : ℕ} (hab : a ≤ b)
    (h : ∀ i, a ≤ i → i < b → f i = f (i + 1) + w i) :
    f a = f b + ∑ i ∈ Finset.Ico a b, w i := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst a
    simp
  | succ b ih =>
    by_cases hb : a ≤ b
    · have old := ih hb (fun i hi hj => h i hi (by omega))
      have step := h b hb (by omega)
      rw [Finset.sum_Ico_succ_top hb]
      omega
    · have : a = b + 1 := by omega
      subst a
      simp

private def prefixAtCut (p : Fin 4) (g : Fin 29) (c : Color) : ℕ :=
  ∑ i : Fin 30, if i.val ≤ g.val ∧ blockOfPosition i = cutRank p c then 1 else 0

private theorem prefix_at_cut (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace)
    (p : Fin 4) (g : Fin 29) (c : Color) :
    prefixColorCount trace blocks (blocks.cut p) g c = prefixAtCut p g c := by
  unfold prefixColorCount prefixAtCut
  apply Finset.sum_congr rfl
  intro i _
  have colors : blocks.color (trace.order (blocks.cut p) i) = c ↔
      blockOfPosition i = cutRank p c := by
    rw [← blocks.color_at_cut p i]
    exact (cutRank_inj p).eq_iff.symm
  simp [prefixWeight, colors]

/-- Number of active-color swaps across this cut in one block-swap phase. -/
def phaseGateTarget (p : Fin 3) (g : Fin 29) : ℕ :=
  let k := g.val + 1
  if p = 1 then min (k - 10) (30 - k) else min k (20 - k)

private theorem expected_prefix_delta (p : Fin 3) (g : Fin 29) :
    prefixAtCut p.castSucc g (phaseLeft p) =
      prefixAtCut p.succ g (phaseLeft p) + phaseGateTarget p g := by
  revert p g
  decide +kernel

private def gateWeightNat (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace)
    (g : Fin 29) (t : ℕ) : ℕ := if h : t < 435 then bichromaticGateWeight trace blocks g ⟨t, h⟩ else 0

private theorem phase_count (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace)
    (p : Fin 3) (g : Fin 29) :
    (∑ t ∈ Finset.Ico (blocks.cut p.castSucc).val (blocks.cut p.succ).val,
      gateWeightNat trace blocks g t) = phaseGateTarget p g := by
  let f := fun t : ℕ => prefixColorCount trace blocks ⟨min t 435, by omega⟩ g (phaseLeft p)
  have f_at (t : Fin 436) : f t.val = prefixColorCount trace blocks t g (phaseLeft p) := by
    have ht : t.val ≤ 435 := by omega
    simp [f, min_eq_left ht]
  have hmono : (blocks.cut p.castSucc).val ≤ (blocks.cut p.succ).val :=
    blocks.cut_mono (by simp [Fin.le_def])
  have telescoped := sum_from_steps f (gateWeightNat trace blocks g) hmono (by
    intro t hs hf
    have ht : t < 435 := by omega
    let i : Fin 435 := ⟨t, ht⟩
    have before : f t = prefixColorCount trace blocks i.castSucc g (phaseLeft p) :=
      f_at i.castSucc
    have after : f (t + 1) = prefixColorCount trace blocks i.succ g (phaseLeft p) := f_at i.succ
    rw [before, after]
    simp only [gateWeightNat, dite_eq_left ht]
    exact prefix_delta_step trace blocks p g i hs hf)
  rw [f_at, f_at, prefix_at_cut, prefix_at_cut, expected_prefix_delta] at telescoped
  omega

/-- All bichromatic steps of one phase at a specified gate. -/
def phaseGateSteps30 (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace)
    (p : Fin 3) (g : Fin 29) : Finset (Fin 435) :=
  Finset.univ.filter fun t =>
    (blocks.cut p.castSucc).val ≤ t.val ∧ t.val < (blocks.cut p.succ).val ∧
    trace.gate t = g ∧ blocks.color (trace.order t.castSucc (trace.gate t).castSucc) ≠
      blocks.color (trace.order t.castSucc (trace.gate t).succ)

theorem phaseGateSteps30_card (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace)
    (p : Fin 3) (g : Fin 29) : (phaseGateSteps30 trace blocks p g).card = phaseGateTarget p g := by
  let s := (blocks.cut p.castSucc).val
  let u := (blocks.cut p.succ).val
  let w (t : ℕ) := if s ≤ t ∧ t < u then gateWeightNat trace blocks g t else 0
  have asSum : (phaseGateSteps30 trace blocks p g).card = ∑ t : Fin 435, w t.val := by
    rw [phaseGateSteps30, Finset.card_filter]
    apply Finset.sum_congr rfl
    intro t _
    let G := trace.gate t = g ∧
      blocks.color (trace.order t.castSucc (trace.gate t).castSucc) ≠
        blocks.color (trace.order t.castSucc (trace.gate t).succ)
    change (if s ≤ t.val ∧ t.val < u ∧ G then 1 else 0) = w t.val
    by_cases h : s ≤ t.val ∧ t.val < u
    · simp only [w, ite_eq_left h, gateWeightNat, dite_eq_left t.isLt, bichromaticGateWeight]
      simp only [h.1, h.2, true_and]
      rfl
    · have n : ¬ (s ≤ t.val ∧ t.val < u ∧ G) := fun hg => h ⟨hg.1, hg.2.1⟩
      simp only [w, ite_eq_right n, ite_eq_right h]
  have range : ((Finset.range 435).filter fun t => s ≤ t ∧ t < u) = Finset.Ico s u := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    have bound : u ≤ 435 := Nat.le_of_lt_succ (blocks.cut p.succ).isLt
    omega
  rw [asSum, Fin.sum_univ_eq_sum_range]
  change (∑ t ∈ Finset.range 435, if s ≤ t ∧ t < u then gateWeightNat trace blocks g t else 0) = _
  rw [← Finset.sum_filter, range]
  exact phase_count trace blocks p g

/-- The bichromatic gate counts follow from the three block orders, with no
per-gate count hypothesis. The middle gate gets five swaps in each phase. -/
theorem bichromatic_gate_profile (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace)
    (g : Fin 29) :
    (∑ t : Fin 435, bichromaticGateWeight trace blocks g t) =
      phaseGateTarget 0 g + phaseGateTarget 1 g + phaseGateTarget 2 g := by
  let w := gateWeightNat trace blocks g
  have mono01 : (blocks.cut 0).val ≤ (blocks.cut 1).val := blocks.cut_mono (by decide)
  have mono12 : (blocks.cut 1).val ≤ (blocks.cut 2).val := blocks.cut_mono (by decide)
  have mono23 : (blocks.cut 2).val ≤ (blocks.cut 3).val := blocks.cut_mono (by decide)
  have split0 := Finset.sum_Ico_consecutive w mono01 mono12
  have split1 := Finset.sum_Ico_consecutive w (le_trans mono01 mono12) mono23
  have h0 := phase_count trace blocks (0 : Fin 3) g
  have h1 := phase_count trace blocks (1 : Fin 3) g
  have h2 := phase_count trace blocks (2 : Fin 3) g
  change (∑ t ∈ Finset.Ico (blocks.cut 0).val (blocks.cut 1).val, w t) = _ at h0
  change (∑ t ∈ Finset.Ico (blocks.cut 1).val (blocks.cut 2).val, w t) = _ at h1
  change (∑ t ∈ Finset.Ico (blocks.cut 2).val (blocks.cut 3).val, w t) = _ at h2
  rw [← split0, h0, h1, h2, blocks.first_cut, blocks.last_cut] at split1
  have all : (∑ t : Fin 435, bichromaticGateWeight trace blocks g t) =
      ∑ t ∈ Finset.Ico 0 435, w t := by
    rw [Nat.Ico_zero_eq_range, ← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro t _
    simp [w, gateWeightNat, t.isLt]
  rw [all]
  exact split1.symm

theorem bichromatic_middle_count (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace) :
    (∑ t : Fin 435, bichromaticGateWeight trace blocks 14 t) = 15 := by
  rw [bichromatic_gate_profile]
  decide +kernel

/-- The four-position center has three internal gates. The two-position
center has one. -/
def centerWidth (wide : Bool) : ℕ := if wide then 3 else 1

def centerStart (wide : Bool) : ℕ := if wide then 13 else 14

private def clippedPosition (start width : ℕ) (i : Fin 30) : ℕ :=
  min (i.val - start) width

def inBandGates (start width : ℕ) (g : Fin 29) : Prop :=
  start ≤ g.val ∧ g.val < start + width

instance (start width : ℕ) (g : Fin 29) : Decidable (inBandGates start width g) :=
  inferInstanceAs (Decidable (_ ∧ _))

abbrev inCenterGates (wide : Bool) (g : Fin 29) : Prop :=
  inBandGates (centerStart wide) (centerWidth wide) g

def initiallyFirstTen (trace : AllowableHalfPeriod30) (x : Fin 30) : Prop :=
  ((trace.order 0).symm x).val < 10

private instance (trace : AllowableHalfPeriod30) (x : Fin 30) :
    Decidable (initiallyFirstTen trace x) := inferInstanceAs (Decidable (_ < _))

def swapEndpoint (trace : AllowableHalfPeriod30) (t : Fin 435) (right : Bool) : Fin 30 :=
  trace.order t.castSucc (if right then (trace.gate t).succ else (trace.gate t).castSucc)

theorem precedes_before_pair30 (trace : AllowableHalfPeriod30) (a b : Fin 30) (t : Fin 435)
    (pair : ({swapEndpoint trace t false, swapEndpoint trace t true} : Finset (Fin 30)) = {a, b})
    (j : Fin 436) (before : j.val ≤ t.val) :
    precedes trace j a b ↔ precedes trace 0 a b := by
  apply (precedes_interval trace a b 0 j (Nat.zero_le _) ?_).symm
  intro s _ hs h
  have eq : s = t := trace.noRepeat (h.trans pair.symm)
  subst s
  omega

theorem precedes_after_pair30 (trace : AllowableHalfPeriod30) (a b : Fin 30) (t : Fin 435)
    (pair : ({swapEndpoint trace t false, swapEndpoint trace t true} : Finset (Fin 30)) = {a, b})
    (j : Fin 436) (after : t.val < j.val) :
    precedes trace j a b ↔ precedes trace (Fin.last 435) a b := by
  apply precedes_interval trace a b j (Fin.last 435) (by exact Nat.le_of_lt_succ j.isLt)
  intro s hs _ h
  have eq : s = t := trace.noRepeat (h.trans pair.symm)
  subst s
  omega

def motionWeight (trace : AllowableHalfPeriod30) (start width : ℕ) (movingRight : Bool)
    (label : Fin 30) (t : Fin 435) : ℕ :=
  if inBandGates start width (trace.gate t) ∧ label = swapEndpoint trace t (!movingRight) then 1 else 0

def firstTenBandMotionCount (trace : AllowableHalfPeriod30) (start width : ℕ) (movingRight : Bool)
    (label : Fin 30) : ℕ :=
  ∑ t : Fin 435, if initiallyFirstTen trace (swapEndpoint trace t movingRight) then
    motionWeight trace start width movingRight label t else 0

abbrev firstTenMotionCount (trace : AllowableHalfPeriod30) (wide movingRight : Bool) (label : Fin 30) : ℕ :=
  firstTenBandMotionCount trace (centerStart wide) (centerWidth wide) movingRight label

private theorem clipped_swap (start width : ℕ) (g : Fin 29) (i : Fin 30) :
    clippedPosition start width i + (if inBandGates start width g ∧ i = g.castSucc then 1 else 0) =
      clippedPosition start width (Equiv.swap g.castSucc g.succ i) +
        (if inBandGates start width g ∧ i = g.succ then 1 else 0) := by
  have adjacent : g.castSucc ≠ g.succ := by
    intro eq
    have h := congrArg Fin.val eq
    change g.val = g.val + 1 at h
    omega
  by_cases left : i = g.castSucc
  · subst i
    simp only [Equiv.swap_apply_left, adjacent, and_false, and_true]
    unfold clippedPosition inBandGates
    change min (g.val - start) width + (if start ≤ g.val ∧ g.val < start + width then 1 else 0) =
      min (g.val + 1 - start) width
    split <;> omega
  by_cases right : i = g.succ
  · subst i
    simp only [Equiv.swap_apply_right, Ne.symm adjacent, and_false, and_true]
    unfold clippedPosition inBandGates
    change min (g.val + 1 - start) width =
      min (g.val - start) width + (if start ≤ g.val ∧ g.val < start + width then 1 else 0)
    split <;> omega
  simp [Equiv.swap_apply_of_ne_of_ne left right, left, right]

private theorem position_step (trace : AllowableHalfPeriod30) (t : Fin 435) (x : Fin 30) :
    (trace.order t.succ).symm x = Equiv.swap (trace.gate t).castSucc (trace.gate t).succ
      ((trace.order t.castSucc).symm x) := by
  apply (trace.order t.succ).injective
  rw [Equiv.apply_symm_apply, trace.adjacent, Equiv.swap_apply_self, Equiv.apply_symm_apply]

private theorem clip_motion (trace : AllowableHalfPeriod30) (start width : ℕ) (label : Fin 30)
    (t : Fin 435) :
    clippedPosition start width ((trace.order t.castSucc).symm label) + motionWeight trace start width true label t =
    clippedPosition start width ((trace.order t.succ).symm label) + motionWeight trace start width false label t := by
  rw [position_step]
  have eq (i : Fin 30) : (trace.order t.castSucc).symm label = i ↔ label = trace.order t.castSucc i := by
    constructor
    · intro h
      simpa using congrArg (trace.order t.castSucc) h
    · intro h
      simpa using congrArg (trace.order t.castSucc).symm h
  simpa only [motionWeight, swapEndpoint, Bool.not_true, Bool.not_false, Bool.false_eq_true,
    ite_false, ite_true, eq] using clipped_swap start width (trace.gate t) ((trace.order t.castSucc).symm label)

/-- For an initially leftmost block, outgoing same-block swaps in either
center are bounded by incoming same-block swaps plus the number of gates.
This is the movement inequality behind the ranked digraph allowance. -/
theorem firstTen_band_motion_allowance (trace : AllowableHalfPeriod30) (start width : ℕ) (label : Fin 30)
    (initial : initiallyFirstTen trace label) :
    firstTenBandMotionCount trace start width true label ≤ width + firstTenBandMotionCount trace start width false label := by
  let f := fun t : Fin 436 => clippedPosition start width ((trace.order t).symm label)
  have right_le : firstTenBandMotionCount trace start width true label ≤ ∑ t : Fin 435, motionWeight trace start width true label t := by
    apply Finset.sum_le_sum
    intro t _
    split_ifs <;> omega
  have left_eq : firstTenBandMotionCount trace start width false label = ∑ t : Fin 435, motionWeight trace start width false label t := by
    apply Finset.sum_congr rfl
    intro t _
    by_cases hl : label = swapEndpoint trace t true
    · have earlier := (precedes_at_interval_of_swap trace 0 (Fin.last 435) t
        (Nat.zero_le _) t.isLt).1
      have hleft : initiallyFirstTen trace (swapEndpoint trace t false) := by
        rw [hl] at initial
        change ((trace.order 0).symm (swapEndpoint trace t false)).val < 10
        change ((trace.order 0).symm (swapEndpoint trace t true)).val < 10 at initial
        change ((trace.order 0).symm (swapEndpoint trace t false)).val <
          ((trace.order 0).symm (swapEndpoint trace t true)).val at earlier
        omega
      rw [ite_eq_left hleft]
    · simp [motionWeight, hl]
  have moves : (∑ t : Fin 435, f t.castSucc) + (∑ t : Fin 435, motionWeight trace start width true label t) =
      (∑ t : Fin 435, f t.succ) + (∑ t : Fin 435, motionWeight trace start width false label t) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun t _ => clip_motion trace start width label t)
  have before := Fin.sum_univ_castSucc f
  have after := Fin.sum_univ_succ f
  have cap : f (Fin.last 435) ≤ width := min_le_right _ _
  rw [left_eq]
  omega

theorem firstTen_motion_allowance (trace : AllowableHalfPeriod30) (wide : Bool) (label : Fin 30)
    (initial : initiallyFirstTen trace label) :
    firstTenMotionCount trace wide true label ≤ centerWidth wide + firstTenMotionCount trace wide false label :=
  firstTen_band_motion_allowance trace (centerStart wide) (centerWidth wide) label initial

end HalvingLines
