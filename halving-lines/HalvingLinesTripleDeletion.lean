module

public import HalvingLinesThreeExtremes

@[expose] public section


namespace HalvingLines

open AllowableHalfPeriod

structure TripleDeletion {n m : ℕ} (trace : AllowableHalfPeriod (n + 3) m)
    (removed : Finset (Fin (n + 4))) where
  steps : ℕ
  reduced : AllowableHalfPeriod n steps
  lift : Fin steps ↪o Fin m
  ranks (j : Fin steps) : Fin (n + 1) ↪o Fin (n + 4)
  retained (j : Fin steps) (i : Fin (n + 4)) :
    i ∈ Set.range (ranks j) ↔ trace.order (lift j).castSucc i ∉ removed
  leftRank (j : Fin steps) : ranks j (reduced.gate j).castSucc = (trace.gate (lift j)).castSucc
  rightRank (j : Fin steps) : ranks j (reduced.gate j).succ = (trace.gate (lift j)).succ

theorem exists_tripleDeletion {n m : ℕ} (trace : AllowableHalfPeriod (n + 3) m)
    (x y z : Fin (n + 4)) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    Nonempty (TripleDeletion trace {x, y, z}) := by
  obtain ⟨y', yEq⟩ := Fin.exists_succAbove_eq xy.symm
  obtain ⟨z', zEq⟩ := Fin.exists_succAbove_eq xz.symm
  have different : z' ≠ y' := by
    intro eq
    rw [eq, yEq] at zEq
    exact yz zEq
  obtain ⟨z'', zEq'⟩ := Fin.exists_succAbove_eq different
  obtain ⟨m₁, T₁, l₁, _, gate₁, order₁, _⟩ := exists_omittedHalfPeriod trace x
  obtain ⟨m₂, T₂, l₂, _, gate₂, order₂, _⟩ := exists_omittedHalfPeriod T₁ y'
  obtain ⟨m₃, T₃, l₃, _, gate₃, order₃, _⟩ := exists_omittedHalfPeriod T₂ z''
  let lift := l₃.trans (l₂.trans l₁)
  let a (j : Fin m₃) := (trace.order (l₁ (l₂ (l₃ j))).castSucc).symm x
  let b (j : Fin m₃) := (T₁.order (l₂ (l₃ j)).castSucc).symm y'
  let c (j : Fin m₃) := (T₂.order (l₃ j).castSucc).symm z''
  let ranks (j : Fin m₃) := (c j).succAboveOrderEmb.trans
    ((b j).succAboveOrderEmb.trans (a j).succAboveOrderEmb)
  have expanded (j : Fin m₃) (i : Fin (n + 1)) :
      trace.order (lift j).castSucc (ranks j i) =
        x.succAbove (y'.succAbove (z''.succAbove (T₃.order j.castSucc i))) := by
    change trace.order (l₁ (l₂ (l₃ j))).castSucc
      ((a j).succAbove ((b j).succAbove ((c j).succAbove i))) = _
    rw [← order₁, ← order₂, ← order₃]
  refine ⟨{
    steps := m₃
    reduced := T₃
    lift := lift
    ranks := ranks
    retained := ?_
    leftRank := ?_
    rightRank := ?_ }⟩
  · intro j i
    constructor
    · rintro ⟨u, rfl⟩
      rw [expanded]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨x.succAbove_ne _, ?_, ?_⟩
      · rw [← yEq]
        exact fun eq => y'.succAbove_ne _ (Fin.succAbove_right_injective eq)
      · rw [← zEq, ← zEq']
        intro eq
        apply z''.succAbove_ne _
        exact Fin.succAbove_right_injective (Fin.succAbove_right_injective eq)
    · intro off
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at off
      have offX : i ≠ a j := fun eq => off.1 ((trace.order (lift j).castSucc).symm_apply_eq.mp eq.symm).symm
      obtain ⟨i₁, rfl⟩ := Fin.exists_succAbove_eq offX
      have first : trace.order (lift j).castSucc ((a j).succAbove i₁) =
          x.succAbove (T₁.order (l₂ (l₃ j)).castSucc i₁) := (order₁ (l₂ (l₃ j)) i₁).symm
      have offY : i₁ ≠ b j := by
        intro eq
        apply off.2.1
        rw [first, eq]
        change x.succAbove ((T₁.order (l₂ (l₃ j)).castSucc)
          ((T₁.order (l₂ (l₃ j)).castSucc).symm y')) = y
        rw [Equiv.apply_symm_apply, yEq]
      obtain ⟨i₂, rfl⟩ := Fin.exists_succAbove_eq offY
      have offZ : i₂ ≠ c j := by
        intro eq
        apply off.2.2
        rw [first, ← order₂ (l₃ j) i₂, eq]
        change x.succAbove (y'.succAbove ((T₂.order (l₃ j).castSucc)
          ((T₂.order (l₃ j).castSucc).symm z''))) = z
        rw [Equiv.apply_symm_apply, zEq', zEq]
      obtain ⟨i₃, rfl⟩ := Fin.exists_succAbove_eq offZ
      exact ⟨i₃, rfl⟩
  · intro j
    change (a j).succAbove ((b j).succAbove ((c j).succAbove (T₃.gate j).castSucc)) = _
    rw [(gate₃ j).1, (gate₂ (l₃ j)).1, (gate₁ (l₂ (l₃ j))).1]
    rfl
  · intro j
    change (a j).succAbove ((b j).succAbove ((c j).succAbove (T₃.gate j).succ)) = _
    rw [(gate₃ j).2, (gate₂ (l₃ j)).2, (gate₁ (l₂ (l₃ j))).2]
    rfl

namespace TripleDeletion

private theorem region_card {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α ↪ β) (removed : Finset β) (U : Finset β) (V : Finset α)
    (range : ∀ y, y ∈ Set.range f ↔ y ∉ removed)
    (matchesRegion : ∀ x, f x ∈ U ↔ x ∈ V) : U.card = V.card + (removed ∩ U).card := by
  have kept : U.filter (fun y => y ∉ removed) = V.map f := by
    ext y
    rw [Finset.mem_filter, Finset.mem_map]
    constructor
    · rintro ⟨inU, notRemoved⟩
      obtain ⟨x, rfl⟩ := (range y).mpr notRemoved
      exact ⟨x, (matchesRegion x).mp inU, rfl⟩
    · rintro ⟨x, inV, rfl⟩
      exact ⟨(matchesRegion x).mpr inV, (range (f x)).mp ⟨x, rfl⟩⟩
  have removedRegion : U.filter (fun y => y ∈ removed) = removed ∩ U := by
    ext y
    simp [and_comm]
  have partition := Finset.card_filter_add_card_filter_not (s := U) (fun y => y ∈ removed)
  rw [kept, removedRegion, Finset.card_map] at partition
  omega

def removedRanks {n m : ℕ} {trace : AllowableHalfPeriod (n + 3) m} {removed : Finset (Fin (n + 4))}
    (D : TripleDeletion trace removed) (j : Fin D.steps) : Finset (Fin (n + 4)) :=
  removed.image (trace.order (D.lift j).castSucc).symm

theorem mem_removedRanks {n m : ℕ} {trace : AllowableHalfPeriod (n + 3) m} {removed : Finset (Fin (n + 4))}
    (D : TripleDeletion trace removed) (j : Fin D.steps) (i : Fin (n + 4)) :
    i ∈ D.removedRanks j ↔ trace.order (D.lift j).castSucc i ∈ removed := by
  unfold removedRanks
  rw [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, eq⟩
    rw [← eq, Equiv.apply_symm_apply]
    exact hx
  · intro h
    exact ⟨_, h, Equiv.symm_apply_apply _ _⟩

def beforeRemoved {n m : ℕ} {trace : AllowableHalfPeriod (n + 3) m} {removed : Finset (Fin (n + 4))}
    (D : TripleDeletion trace removed) (j : Fin D.steps) : Finset (Fin (n + 4)) :=
  D.removedRanks j ∩ Finset.Iio (trace.gate (D.lift j)).castSucc

def afterRemoved {n m : ℕ} {trace : AllowableHalfPeriod (n + 3) m} {removed : Finset (Fin (n + 4))}
    (D : TripleDeletion trace removed) (j : Fin D.steps) : Finset (Fin (n + 4)) :=
  D.removedRanks j ∩ Finset.Ioi (trace.gate (D.lift j)).succ

theorem rank_count_left {n m : ℕ} {trace : AllowableHalfPeriod (n + 3) m}
    {removed : Finset (Fin (n + 4))} (D : TripleDeletion trace removed) (j : Fin D.steps) :
    (trace.gate (D.lift j)).val = (D.reduced.gate j).val + (D.beforeRemoved j).card := by
  let f := D.ranks j
  let i := (D.reduced.gate j).castSucc
  have counts := region_card f.toEmbedding (D.removedRanks j) (Finset.Iio (f i)) (Finset.Iio i)
    (fun y => (D.retained j y).trans (not_congr (D.mem_removedRanks j y)).symm)
    (fun y => by simp [f.lt_iff_lt])
  change (Finset.Iio (D.ranks j (D.reduced.gate j).castSucc)).card = _ at counts
  rw [D.leftRank, Fin.card_Iio, Fin.card_Iio] at counts
  exact counts

theorem rank_count_right {n m : ℕ} {trace : AllowableHalfPeriod (n + 3) m}
    {removed : Finset (Fin (n + 4))} (D : TripleDeletion trace removed) (j : Fin D.steps) :
    n + 2 - (trace.gate (D.lift j)).val = (n - 1 - (D.reduced.gate j).val) + (D.afterRemoved j).card := by
  let f := D.ranks j
  let i := (D.reduced.gate j).succ
  have counts := region_card f.toEmbedding (D.removedRanks j) (Finset.Ioi (f i)) (Finset.Ioi i)
    (fun y => (D.retained j y).trans (not_congr (D.mem_removedRanks j y)).symm)
    (fun y => by simp [f.lt_iff_lt])
  change (Finset.Ioi (D.ranks j (D.reduced.gate j).succ)).card = _ at counts
  rw [D.rightRank, Fin.card_Ioi, Fin.card_Ioi] at counts
  change n + 4 - 1 - ((trace.gate (D.lift j)).val + 1) =
    n + 1 - 1 - ((D.reduced.gate j).val + 1) + (D.afterRemoved j).card at counts
  omega

theorem endpoints_retained {n m : ℕ} {trace : AllowableHalfPeriod (n + 3) m}
    {removed : Finset (Fin (n + 4))} (D : TripleDeletion trace removed) (j : Fin D.steps) :
    Disjoint (trace.swappedPair (D.lift j)) removed := by
  apply Finset.disjoint_left.mpr
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | h
  · apply (D.retained j _).mp
    exact ⟨_, D.leftRank j⟩
  · rw [Finset.mem_singleton.mp h]
    apply (D.retained j _).mp
    exact ⟨_, D.rightRank j⟩

end TripleDeletion

end HalvingLines
