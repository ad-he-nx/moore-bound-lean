module

public import HalvingLinesRound4

@[expose] public section


namespace HalvingLines

open scoped BigOperators

def criticalColorSteps (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace)
    (mono : Bool) (k : ℕ) : Finset (Fin 435) :=
  Finset.univ.filter fun t => gateSmallerSide (trace.gate t) < k ∧
    (if mono then blocks.color (swapEndpoint trace t false) = blocks.color (swapEndpoint trace t true)
    else blocks.color (swapEndpoint trace t false) ≠ blocks.color (swapEndpoint trace t true))

def bichromaticCriticalCount (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace)
    (k : ℕ) : ℕ := (criticalColorSteps trace blocks false k).card

def monochromaticCriticalCount (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace)
    (k : ℕ) : ℕ := (criticalColorSteps trace blocks true k).card

theorem critical_profile_partition (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace)
    (k : ℕ) :
    bichromaticCriticalCount trace blocks k + monochromaticCriticalCount trace blocks k =
      criticalGateCount trace k := by
  let src := Finset.univ.filter fun t : Fin 435 => gateSmallerSide (trace.gate t) < k
  let mono := fun t : Fin 435 => blocks.color (swapEndpoint trace t false) = blocks.color (swapEndpoint trace t true)
  have hMono : src.filter mono = criticalColorSteps trace blocks true k := by
    ext t
    simp [src, mono, criticalColorSteps]
  have hBi : src.filter (fun t => ¬ mono t) = criticalColorSteps trace blocks false k := by
    ext t
    simp [src, mono, criticalColorSteps]
  unfold bichromaticCriticalCount monochromaticCriticalCount criticalGateCount
  rw [← hMono, ← hBi, Nat.add_comm, Finset.card_filter_add_card_filter_not]

theorem bichromatic_critical_profile_gates (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace)
    (k : ℕ) : bichromaticCriticalCount trace blocks k =
      ∑ g : Fin 29, if gateSmallerSide g < k then ∑ p : Fin 3, phaseGateTarget p g else 0 := by
  unfold bichromaticCriticalCount criticalColorSteps
  rw [Finset.card_filter]
  calc
    _ = ∑ t : Fin 435, ∑ g : Fin 29,
        if gateSmallerSide g < k then bichromaticGateWeight trace blocks g t else 0 := by
      apply Finset.sum_congr rfl
      intro t _
      rw [Finset.sum_eq_single (trace.gate t)]
      · simp [bichromaticGateWeight, swapEndpoint, ite_and]
      · intro g _ ne
        by_cases h : gateSmallerSide g < k <;>
          simp [h, bichromaticGateWeight, Ne.symm ne]
      · simp
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro g _
      by_cases h : gateSmallerSide g < k
      · simp only [h, ite_true, bichromatic_gate_profile trace blocks, Fin.sum_univ_three]
      · simp [h]

private theorem bichromatic_critical_profile_table (k : Fin 15) :
    (∑ g : Fin 29, if gateSmallerSide g < k.val then ∑ p : Fin 3, phaseGateTarget p g else 0) =
      if k.val ≤ 10 then 3 * (k.val + 1).choose 2 else 165 + 30 * (k.val - 10) := by
  revert k
  decide +kernel

theorem bichromatic_critical_profile (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace)
    (k : Fin 15) :
    bichromaticCriticalCount trace blocks k.val =
      if k.val ≤ 10 then 3 * (k.val + 1).choose 2 else 165 + 30 * (k.val - 10) := by
  rw [bichromatic_critical_profile_gates, bichromatic_critical_profile_table]

theorem monochromatic_critical_counts_tight (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace)
    (tight : TightCriticalProfile30 trace) :
    monochromaticCriticalCount trace blocks 10 = 0 ∧
      monochromaticCriticalCount trace blocks 11 = 6 ∧
      monochromaticCriticalCount trace blocks 12 = 18 ∧
      monochromaticCriticalCount trace blocks 13 = 36 := by
  have total10 : criticalGateCount trace 10 = 165 := tight (9 : Fin 13)
  have total11 : criticalGateCount trace 11 = 201 := tight (10 : Fin 13)
  have total12 : criticalGateCount trace 12 = 243 := tight (11 : Fin 13)
  have total13 : criticalGateCount trace 13 = 291 := tight (12 : Fin 13)
  have bi10 : bichromaticCriticalCount trace blocks 10 = 165 :=
    bichromatic_critical_profile trace blocks (10 : Fin 15)
  have bi11 : bichromaticCriticalCount trace blocks 11 = 195 :=
    bichromatic_critical_profile trace blocks (11 : Fin 15)
  have bi12 : bichromaticCriticalCount trace blocks 12 = 225 :=
    bichromatic_critical_profile trace blocks (12 : Fin 15)
  have bi13 : bichromaticCriticalCount trace blocks 13 = 255 :=
    bichromatic_critical_profile trace blocks (13 : Fin 15)
  have split10 := critical_profile_partition trace blocks 10
  have split11 := critical_profile_partition trace blocks 11
  have split12 := critical_profile_partition trace blocks 12
  have split13 := critical_profile_partition trace blocks 13
  omega

/-- At the level-10 minimum, all same-color swaps lie in the middle third. -/
theorem same_color_swaps_in_middle_third (trace : AllowableHalfPeriod30) (blocks : ThreeBlockHalfPeriod30 trace)
    (minimum : criticalGateCount trace 10 = 165) (t : Fin 435)
    (same : blocks.color (swapEndpoint trace t false) = blocks.color (swapEndpoint trace t true)) :
    10 ≤ (trace.gate t).val ∧ (trace.gate t).val < 19 := by
  have bi : bichromaticCriticalCount trace blocks 10 = 165 :=
    bichromatic_critical_profile trace blocks (10 : Fin 15)
  have total := critical_profile_partition trace blocks 10
  have empty : criticalColorSteps trace blocks true 10 = ∅ := by
    apply Finset.card_eq_zero.mp
    change monochromaticCriticalCount trace blocks 10 = 0
    omega
  have depth : 10 ≤ gateSmallerSide (trace.gate t) := by
    by_contra! low
    have member : t ∈ criticalColorSteps trace blocks true 10 := by
      simp [criticalColorSteps, low, same]
    simp [empty] at member
  unfold gateSmallerSide at depth
  have := (trace.gate t).isLt
  omega

/-- At a tight three-block trace, the low gate counts follow from the
level-10 count. A change of half-period only needs to preserve levels at
least 10 before this restoration. -/
theorem sameCriticalProfile30_of_ge10 (trace normalized : AllowableHalfPeriod30)
    (blocks : ThreeBlockHalfPeriod30 normalized) (tight : TightCriticalProfile30 trace)
    (preserves : ∀ k ≥ 10, criticalGateCount trace k = criticalGateCount normalized k) :
    SameCriticalProfile30 trace normalized := by
  intro k
  by_cases high : 10 ≤ k
  · exact preserves k high
  have minimum : criticalGateCount normalized 10 = 165 :=
    (preserves 10 le_rfl).symm.trans (tight (9 : Fin 13))
  have empty : criticalColorSteps normalized blocks true k = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro t ht
    have hit := (Finset.mem_filter.mp ht).2
    have same : blocks.color (swapEndpoint normalized t false) = blocks.color (swapEndpoint normalized t true) :=
      hit.2
    have pos := same_color_swaps_in_middle_third normalized blocks minimum t same
    unfold gateSmallerSide at hit
    omega
  have none : monochromaticCriticalCount normalized blocks k = 0 := by
    simp [monochromaticCriticalCount, empty]
  have hnorm := bichromatic_critical_profile normalized blocks (⟨k, by omega⟩ : Fin 15)
  have split := critical_profile_partition normalized blocks k
  have hsource : criticalGateCount trace k = 3 * (k + 1).choose 2 := by
    cases k with
    | zero => simp [criticalGateCount]
    | succ j =>
      have hj : j < 13 := by omega
      have source := tight ⟨j, hj⟩
      change criticalGateCount trace (j + 1) = lowEdgeMinimum j at source
      rw [source]
      have eq : j + 2 - 10 = 0 := by omega
      simp [lowEdgeMinimum, eq]
  change bichromaticCriticalCount normalized blocks k =
    (if k ≤ 10 then 3 * (k + 1).choose 2 else 165 + 30 * (k - 10)) at hnorm
  rw [ite_eq_left (show k ≤ 10 by omega)] at hnorm
  omega

end HalvingLines
