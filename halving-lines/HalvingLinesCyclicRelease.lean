module

public import HalvingLinesReleaseOrder

@[expose] public section


namespace HalvingLines

open AllowableHalfPeriod
open scoped BigOperators

set_option maxRecDepth 5000

private theorem shift_position_before (trace : AllowableHalfPeriod30) (s : Fin 435)
    (side : Bool) (x : Fin 30) (j : Fin 436) (h : s.val + j.val ≤ 435) :
    sidePosition (trace.shift s) side x j = sidePosition trace side x ⟨s.val + j.val, by omega⟩ := by
  unfold sidePosition position
  rw [shift_order_before trace s j h]

private theorem shift_initial_position (trace : AllowableHalfPeriod30) (s : Fin 435)
    (side : Bool) (x : Fin 30) :
    sidePosition (trace.shift s) side x 0 = sidePosition trace side x s.castSucc := by
  have h := shift_position_before trace s side x 0 (by
    simp only [Fin.val_zero, Nat.add_zero]
    exact s.isLt.le)
  refine h.trans ?_
  congr 1

private theorem shift_pair_before (trace : AllowableHalfPeriod30) (s v : Fin 435) (h : s.val + v.val < 435) :
    (trace.shift s).swappedPair v = trace.swappedPair ⟨s.val + v.val, h⟩ := by
  rw [shift_pair]
  congr 1
  apply Fin.ext
  change (s.val + v.val) % 435 = s.val + v.val
  exact Nat.mod_eq_of_lt h

private theorem sidePosition_final_opposite (trace : AllowableHalfPeriod30)
    (side : Bool) (x : Fin 30) :
    sidePosition trace side x (Fin.last 435) = sidePosition trace (!side) x 0 := by
  rw [sidePosition_final]
  cases side
  · rfl
  · exact Fin.rev_rev _

private theorem shifted_initial_early_labels (trace : AllowableHalfPeriod30)
    (perfect : PerfectOuterSchedule30 trace) (early : Bool) (x : Fin 30) :
    let V := trace.shift (perfect.liberation.time early 0)
    (sidePosition V early x 0).val < 10 ↔ ∃ i : Fin 10, outerLabel30 trace early i = x := by
  let s := perfect.liberation.time early 0
  let V := trace.shift s
  change (sidePosition V early x 0).val < 10 ↔ ∃ i : Fin 10, outerLabel30 trace early i = x
  rw [shift_initial_position trace s]
  have stays (i : Fin 10) : (sidePosition trace early (outerLabel30 trace early i) s.castSucc).val < 10 :=
    perfect.liberation.confined early i _ ((perfect.liberation.increasing perfect.unconfined early).monotone (Fin.zero_le i))
  exact (and_iff_right (Nat.zero_le _)).symm.trans (band_labels trace early early s.castSucc 0
    (fun i => ⟨Nat.zero_le _, stays i⟩) x)

private theorem shifted_initial_late_not_early (trace : AllowableHalfPeriod30)
    (perfect : PerfectOuterSchedule30 trace) (early : Bool) (x : Fin 30)
    (inside : (sidePosition (trace.shift (perfect.liberation.time early 0)) (!early) x 0).val < 10) :
    ¬ ∃ i : Fin 10, outerLabel30 trace early i = x := by
  intro member
  have e := (shifted_initial_early_labels trace perfect early x).mpr member
  have rev := sidePosition_other_value (trace.shift (perfect.liberation.time early 0)) early x 0
  omega

private theorem zone_of_swapped_occupant (trace : AllowableHalfPeriod30) (side : Bool) (v : Fin 435) (x : Fin 30)
    (hit : x ∈ trace.swappedPair v) (inside : (sidePosition trace side x v.castSucc).val < 10) :
    (sideGate30 trace side v).val < 10 := by
  rw [side_pair_eq trace side v, Finset.mem_insert, Finset.mem_singleton] at hit
  rcases hit with h | h
  · rw [h, sidePosition_near] at inside
    exact inside
  · rw [h, sidePosition_far] at inside
    change (sideGate30 trace side v).val + 1 < 10 at inside
    omega

private theorem shifted_late_zone_no_confined (trace : AllowableHalfPeriod30)
    (perfect : PerfectOuterSchedule30 trace) (early : Bool) (cut : Fin 10)
    (preRun : ∀ i : Fin 10, i < cut → ∀ j : Fin 10, perfect.liberation.time (!early) i < perfect.liberation.time early j)
    (postRun : ∀ i : Fin 10, cut ≤ i → ∀ j : Fin 10, perfect.liberation.time early j < perfect.liberation.time (!early) i) :
    ∀ t, ¬ ConfinedSwap30 (trace.shift (perfect.liberation.time early 0)) t := by
  let s := perfect.liberation.time early 0
  let V := trace.shift s
  have wrapGone (side : Bool) (x : Fin 30) (original : (sidePosition V side x 0).val < 10) :
      10 ≤ (sidePosition trace side x (Fin.last 435)).val := by
    rw [sidePosition_final_opposite]
    by_cases same : side = early
    · subst side
      obtain ⟨i, rfl⟩ := (shifted_initial_early_labels trace perfect early x).mp original
      have h := side_opposite_label_initial trace (!early) i
      rw [Bool.not_not] at h
      omega
    · have other : side = !early := by cases early <;> cases side <;> first | rfl | exact (same rfl).elim
      subst side
      rw [Bool.not_not]
      exact Nat.le_of_not_gt (fun h => shifted_initial_late_not_early trace perfect early x original
        ((side_initial_lt10_iff trace early x).mp h))
  intro t
  rintro ⟨side, first, second⟩
  let a := swapEndpoint V t false
  let b := swapEndpoint V t true
  change ConfinedOn30 V side a t.castSucc at first
  change ConfinedOn30 V side b t.castSucc at second
  have a0 := first 0 (Fin.zero_le _)
  have b0 := second 0 (Fin.zero_le _)
  by_cases active : s.val + t.val < 435
  · let v : Fin 435 := ⟨s.val + t.val, active⟩
    have samePair : trace.swappedPair v = {a, b} := (shift_pair_before trace s t active).symm
    by_cases facing : side = early
    · subst side
      obtain ⟨i, hi⟩ := (shifted_initial_early_labels trace perfect early a).mp a0
      obtain ⟨j, hj⟩ := (shifted_initial_early_labels trace perfect early b).mp b0
      have lift (x : Fin 30) (k : Fin 10) (equal : outerLabel30 trace early k = x)
          (conf : ConfinedOn30 V early x t.castSucc) : ConfinedOn30 trace early x v.castSucc := by
        intro r rv
        by_cases firstPart : r ≤ s.castSucc
        · rw [← equal]
          exact perfect.liberation.confined early k r (firstPart.trans
            ((perfect.liberation.increasing perfect.unconfined early).monotone (Fin.zero_le k)))
        · let off : Fin 436 := ⟨r.val - s.val, by have := r.isLt; omega⟩
          have offLe : off ≤ t.castSucc := by
            change r.val - s.val ≤ t.val
            change r.val ≤ s.val + t.val at rv
            omega
          have before : s.val + off.val ≤ 435 := by
            change s.val + (r.val - s.val) ≤ 435
            have := r.isLt
            omega
          have eq : (⟨s.val + off.val, by omega⟩ : Fin 436) = r := Fin.ext (by
            change s.val + (r.val - s.val) = r.val
            change ¬ r.val ≤ s.val at firstPart
            omega)
          have stays := conf off offLe
          rw [shift_position_before trace s early x off before, eq] at stays
          exact stays
      have confA := lift a i hi first
      have confB := lift b j hj second
      have ne : a ≠ b := by
        intro eq
        have p := V.order t.castSucc |>.injective eq
        have val := congrArg (fun i : Fin 30 => i.val) p
        change (V.gate t).val = (V.gate t).val + 1 at val
        omega
      rcases (unordered_pair_eq ne).mp (samePair.symm.trans (side_pair_eq trace false v)) with h | h
      · rw [h.1] at confA
        rw [h.2] at confB
        exact perfect.unconfined v ⟨early, confA, confB⟩
      · rw [h.1] at confA
        rw [h.2] at confB
        exact perfect.unconfined v ⟨early, confB, confA⟩
    · have other : side = !early := by cases early <;> cases side <;> first | rfl | exact (facing rfl).elim
      subst side
      have near := first _ le_rfl
      have pos := shift_position_before trace s (!early) a t.castSucc (by
        change s.val + t.val ≤ 435
        exact active.le)
      rw [pos] at near
      have zone := zone_of_swapped_occupant trace (!early) v a (by rw [samePair]; simp) near
      obtain ⟨d, _, time⟩ := suffix_zone_entry_after trace perfect early cut preRun postRun v
        (show s ≤ v from Nat.le_add_right _ _) zone
      let x := outerLabel30 trace early d.labelRank
      have hit : x ∈ trace.swappedPair v := by
        have eq := (discovery30 trace early d).endpoint
        rw [time] at eq
        change x = swapEndpoint trace v early at eq
        cases early <;> simp [eq, AllowableHalfPeriod.swappedPair, swapEndpoint]
      rw [samePair, Finset.mem_insert, Finset.mem_singleton] at hit
      rcases hit with eq | eq
      · exact shifted_initial_late_not_early trace perfect early a a0 ⟨d.labelRank, eq⟩
      · exact shifted_initial_late_not_early trace perfect early b b0 ⟨d.labelRank, eq⟩
  · let w : Fin 436 := ⟨435 - s.val, by omega⟩
    have before : s.val + w.val ≤ 435 := by
      change s.val + (435 - s.val) ≤ 435
      have := s.isLt
      omega
    have wrap : (⟨s.val + w.val, by omega⟩ : Fin 436) = Fin.last 435 := Fin.ext (by
      change s.val + (435 - s.val) = 435
      have := s.isLt
      omega)
    have wt : w ≤ t.castSucc := by change 435 - s.val ≤ t.val; omega
    have conf := first w wt
    rw [shift_position_before trace s side a w before, wrap] at conf
    exact (not_lt_of_ge (wrapGone side a a0)) conf

private theorem suffix_occupant_remains (trace : AllowableHalfPeriod30)
    (perfect : PerfectOuterSchedule30 trace) (early : Bool) (cut : Fin 10)
    (preRun : ∀ i : Fin 10, i < cut → ∀ j : Fin 10, perfect.liberation.time (!early) i < perfect.liberation.time early j)
    (postRun : ∀ i : Fin 10, cut ≤ i → ∀ j : Fin 10, perfect.liberation.time early j < perfect.liberation.time (!early) i)
    (x : Fin 30) (j : Fin 436)
    (lo : (perfect.liberation.time early 0).castSucc ≤ j) (hi : j ≤ (perfect.liberation.time early 9).succ)
    (initial : (sidePosition trace (!early) x (perfect.liberation.time early 0).castSucc).val < 10) :
    (sidePosition trace (!early) x j).val < 10 := by
  by_contra! outside
  obtain ⟨v, low, high, prior, hit⟩ := exists_transition_between30
    (fun r => 10 ≤ (sidePosition trace (!early) x r).val) _ j lo (by omega) outside
  have gate := (exit_gate trace (!early) x v 10 (Nat.lt_of_not_ge (prior _ low le_rfl)) hit).2
  have noSwap := suffix_zone_unchanged trace perfect early cut preRun postRun v low
    (Fin.succ_le_succ_iff.mp (high.trans hi))
  omega

/-- Choose the cut just before the first release in the middle run.
The shifted trace has separated releases and the same gate profile. -/
theorem separated_perfect_of_minimum (trace : AllowableHalfPeriod30) (perfect : PerfectOuterSchedule30 trace)
    (minimum : criticalGateCount trace 10 = 165) :
    ∃ normalized : AllowableHalfPeriod30,
      (∀ k, criticalGateCount trace k = criticalGateCount normalized k) ∧
      ∃ (p : PerfectOuterSchedule30 normalized) (early : Bool),
        ∀ i j, p.liberation.time early i < p.liberation.time (!early) j := by
  obtain ⟨early, cut, preRun, postRun⟩ := perfect_release_runs trace perfect
  let s := perfect.liberation.time early 0
  let last := perfect.liberation.time early 9
  let V := trace.shift s
  have same (k : ℕ) : criticalGateCount trace k = criticalGateCount V k :=
    (shift_criticalGateCount trace s k).symm
  have unconfined := shifted_late_zone_no_confined trace perfect early cut preRun postRun
  have Vminimum : criticalGateCount V 10 = 165 := (same 10).symm.trans minimum
  obtain ⟨lib⟩ := exists_liberation30 V
  let p : PerfectOuterSchedule30 V := {
    liberation := lib
    unconfined := unconfined
    critical_eq := (critical10_discovery_saturation V unconfined Vminimum).1
    savings_eq := doubleCredit_saturates V lib unconfined Vminimum }
  refine ⟨V, same, p, early, ?_⟩
  intro i j
  let mark : Fin 436 := ⟨last.val + 1 - s.val, by have := last.isLt; omega⟩
  have sLast : s ≤ last :=
    (perfect.liberation.increasing perfect.unconfined early).monotone (by decide)
  have marked : s.val + mark.val = last.val + 1 := by change s.val + (last.val + 1 - s.val) = _; omega
  have left : (lib.time early i).succ ≤ mark := by
    have init := outerLabel_sidePosition V early i
    have ini : (sidePosition V early (outerLabel30 V early i) 0).val < 10 := by omega
    obtain ⟨k, eq⟩ := (shifted_initial_early_labels trace perfect early _).mp ini
    let r := perfect.liberation.time early k
    let off : Fin 436 := ⟨r.val + 1 - s.val, by have := r.isLt; omega⟩
    have bounds := (perfect.liberation.increasing perfect.unconfined early).monotone
    have sr : s ≤ r := bounds (Fin.zero_le k)
    have rl : r ≤ last := bounds (Nat.le_of_lt_succ k.isLt)
    have add : s.val + off.val = r.val + 1 := by change s.val + (r.val + 1 - s.val) = _; omega
    have valid : s.val + off.val ≤ 435 := by rw [add]; exact Nat.succ_le_of_lt r.isLt
    have cast : (⟨s.val + off.val, by omega⟩ : Fin 436) = r.succ := Fin.ext add
    have free : 10 ≤ (sidePosition V early (outerLabel30 V early i) off).val := by
      rw [shift_position_before trace s early _ off valid, cast, ← eq]
      exact perfect.liberation.free early k
    by_contra! late
    have ofm : off ≤ mark := by change r.val + 1 - s.val ≤ last.val + 1 - s.val; omega
    exact (not_lt_of_ge free) (lib.confined early i _ (ofm.trans (Nat.le_of_lt_succ late)))
  have right : mark ≤ (lib.time (!early) j).castSucc := by
    by_contra! earlyExit
    let x := outerLabel30 V (!early) j
    let v := (lib.time (!early) j).succ
    have vm : v ≤ mark := Nat.succ_le_of_lt earlyExit
    have valid : s.val + v.val ≤ 435 := by
      have := last.isLt
      change v.val ≤ mark.val at vm
      omega
    let state : Fin 436 := ⟨s.val + v.val, by omega⟩
    have lo : s.castSucc ≤ state := Nat.le_add_right _ _
    have hi : state ≤ last.succ := by change s.val + v.val ≤ last.val + 1; omega
    have init := outerLabel_sidePosition V (!early) j
    have shiftInit := shift_initial_position trace s (!early) x
    have inside : (sidePosition trace (!early) x s.castSucc).val < 10 := by
      have h : (sidePosition V (!early) x 0).val < 10 := by
        change (sidePosition V (!early) (outerLabel30 V (!early) j) 0).val < 10
        omega
      rw [shiftInit] at h
      exact h
    have remains := suffix_occupant_remains trace perfect early cut preRun postRun x state lo hi inside
    have now := lib.free (!early) j
    change 10 ≤ (sidePosition V (!early) x v).val at now
    rw [shift_position_before trace s (!early) x v valid] at now
    exact (not_lt_of_ge now) remains
  exact Nat.lt_of_succ_le (left.trans right)

/-- The tight-profile three-block premise is proved by separation and
cyclic rotation at the known outer minimum. -/
theorem tight_three_block_realization30 : TightThreeBlockRealization30 := by
  intro trace tight
  obtain ⟨perfectTrace, count, ⟨perfect⟩⟩ := exists_perfectOuterSchedule30 trace (tight (9 : Fin 13))
  have minimum : criticalGateCount perfectTrace 10 = 165 :=
    (count 10 le_rfl).symm.trans (tight (9 : Fin 13))
  obtain ⟨separatedTrace, count', p, early, separated⟩ :=
    separated_perfect_of_minimum perfectTrace perfect minimum
  obtain ⟨blocksTrace, count'', ⟨blocks⟩⟩ :=
    threeBlockHalfPeriod30_of_separated separatedTrace p early separated
  exact ⟨blocksTrace, sameCriticalProfile30_of_ge10 trace blocksTrace blocks tight
    (fun k hk => (count k hk).trans ((count' k).trans (count'' k))), ⟨blocks⟩⟩

theorem crossingLowerBound30_of_monochromatic (analysis : TightMonochromaticAnalysis30) : CrossingLowerBound30 :=
  crossingLowerBound30_of_round4_premises tight_three_block_realization30 analysis

theorem counterexample_of_monochromatic (analysis : TightMonochromaticAnalysis30) : Counterexample :=
  counterexample_of_crossingLowerBound30 (crossingLowerBound30_of_monochromatic analysis)

end HalvingLines
