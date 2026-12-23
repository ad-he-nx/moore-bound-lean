module

public import HalvingLinesDiscoveries

@[expose] public section


namespace HalvingLines

open AllowableHalfPeriod

theorem band_labels (trace : AllowableHalfPeriod30) (side source : Bool)
    (j : Fin 436) (start : ℕ)
    (inside : ∀ i : Fin 10, start ≤ (sidePosition trace side (outerLabel30 trace source i) j).val ∧
      (sidePosition trace side (outerLabel30 trace source i) j).val < start + 10) (x : Fin 30) :
    (start ≤ (sidePosition trace side x j).val ∧ (sidePosition trace side x j).val < start + 10) ↔
      ∃ i : Fin 10, outerLabel30 trace source i = x := by
  let pos (x : Fin 30) := (sidePosition trace side x j).val
  have posInj : Function.Injective pos := by
    intro a b eq
    have same : sidePosition trace side a j = sidePosition trace side b j := Fin.ext eq
    apply (trace.order j).symm.injective
    cases side
    · exact same
    · exact Fin.rev_inj.mp same
  let atBand (i : Fin 10) : Fin 10 := ⟨pos (outerLabel30 trace source i) - start,
    by have h := inside i; change start ≤ pos _ ∧ pos _ < start + 10 at h; omega⟩
  have rankInj : Function.Injective atBand := by
    intro a b eq
    apply outerLabel_injective trace source
    apply posInj
    have ha := inside a
    have hb := inside b
    change start ≤ pos _ ∧ pos _ < start + 10 at ha hb
    have v := congrArg Fin.val eq
    change pos (outerLabel30 trace source a) - start = pos (outerLabel30 trace source b) - start at v
    omega
  constructor
  · intro h
    change start ≤ pos x ∧ pos x < start + 10 at h
    let target : Fin 10 := ⟨pos x - start, by omega⟩
    obtain ⟨i, hi⟩ := Finite.injective_iff_surjective.mp rankInj target
    refine ⟨i, posInj ?_⟩
    have hi' := congrArg Fin.val hi
    change pos (outerLabel30 trace source i) - start = pos x - start at hi'
    have bound := (inside i).1
    change start ≤ pos (outerLabel30 trace source i) at bound
    omega
  · rintro ⟨i, rfl⟩
    exact inside i

private theorem band_position (p : Fin 30) (c : Color) :
    blockOfPosition p = c ↔ c.val * 10 ≤ p.val ∧ p.val < c.val * 10 + 10 := by
  rw [← Fin.val_inj]
  change p.val / 10 = c.val ↔ _
  omega

/-- Separated liberation orders suffice for the full three-block cut
structure. Reflection puts the side released first on the left. -/
theorem threeBlockHalfPeriod30_of_separated (trace : AllowableHalfPeriod30)
    (perfect : PerfectOuterSchedule30 trace) (early : Bool)
    (separated : ∀ i j, perfect.liberation.time early i < perfect.liberation.time (!early) j) :
    ∃ normalized : AllowableHalfPeriod30,
      (∀ k, criticalGateCount trace k = criticalGateCount normalized k) ∧
      Nonempty (ThreeBlockHalfPeriod30 normalized) := by
  let D := if early then trace.mirror else trace
  let s := (perfect.liberation.time early 9).succ
  let t := (perfect.liberation.time (!early) 9).succ
  let col (x : Fin 30) : Color := blockOfPosition (D.position x 0)
  have view (x : Fin 30) (j : Fin 436) : D.position x j = sidePosition trace early x j := by
    cases early
    · rfl
    · exact mirror_position trace x j
  let A (x : Fin 30) := ∃ i : Fin 10, outerLabel30 trace early i = x
  let C (x : Fin 30) := ∃ i : Fin 10, outerLabel30 trace (!early) i = x
  have initialLeft (i : Fin 10) : (sidePosition trace early (outerLabel30 trace early i) 0).val < 10 := by
    rw [outerLabel_sidePosition]
    omega
  have initialRight (i : Fin 10) :
      20 ≤ (sidePosition trace early (outerLabel30 trace (!early) i) 0).val ∧
      (sidePosition trace early (outerLabel30 trace (!early) i) 0).val < 30 := by
    have h := sidePosition_other_value trace (!early) (outerLabel30 trace (!early) i) 0
    rw [Bool.not_not, outerLabel_sidePosition] at h
    omega
  have aColor (x : Fin 30) : col x = 0 ↔ A x := by
    change blockOfPosition (D.position x 0) = 0 ↔ _
    rw [band_position, view]
    exact band_labels trace early early 0 0 (fun i => ⟨Nat.zero_le _, initialLeft i⟩) x
  have cColor (x : Fin 30) : col x = 2 ↔ C x := by
    change blockOfPosition (D.position x 0) = 2 ↔ _
    rw [band_position, view]
    exact band_labels trace early (!early) 0 20 initialRight x
  have colorsDisjoint (x : Fin 30) (a : A x) (c : C x) : False :=
    (by decide : (0 : Color) ≠ 2) (((aColor x).mpr a).symm.trans ((cColor x).mpr c))
  have cuts := separated_release_cuts trace perfect early separated
  have rightAtS (x : Fin 30) : (20 ≤ (sidePosition trace early x s).val ∧
      (sidePosition trace early x s).val < 30) ↔ C x := by
    apply band_labels trace early (!early) s 20
    intro i
    have h := (cuts i).1
    rw [sidePosition_other_value trace early] at h
    change 29 - (sidePosition trace early (outerLabel30 trace (!early) i) s).val < 10 at h
    have b := (sidePosition trace early (outerLabel30 trace (!early) i) s).isLt
    exact ⟨by omega, b⟩
  have rightAtT (x : Fin 30) : (20 ≤ (sidePosition trace early x t).val ∧
      (sidePosition trace early x t).val < 30) ↔ A x := by
    apply band_labels trace early early t 20
    intro i
    have h := (cuts i).2.2.1
    rw [sidePosition_other_value trace early] at h
    change 29 - (sidePosition trace early (outerLabel30 trace early i) t).val < 10 at h
    have b := (sidePosition trace early (outerLabel30 trace early i) t).isLt
    exact ⟨by omega, b⟩
  have middleAtS (x : Fin 30) : (10 ≤ (sidePosition trace early x s).val ∧
      (sidePosition trace early x s).val < 20) ↔ A x := by
    apply band_labels trace early early s 10
    intro i
    refine ⟨(cuts i).2.1, ?_⟩
    by_contra! h
    let a := outerLabel30 trace early i
    exact colorsDisjoint a ⟨i, rfl⟩
      ((rightAtS a).mp ⟨h, (sidePosition trace early a s).isLt⟩)
  have middleAtT (x : Fin 30) : (10 ≤ (sidePosition trace early x t).val ∧
      (sidePosition trace early x t).val < 20) ↔ C x := by
    apply band_labels trace early (!early) t 10
    intro i
    refine ⟨(cuts i).2.2.2, ?_⟩
    by_contra! h
    let c := outerLabel30 trace (!early) i
    exact colorsDisjoint c ((rightAtT c).mp ⟨h, (sidePosition trace early c t).isLt⟩) ⟨i, rfl⟩
  let cut (p : Fin 4) : Fin 436 :=
    if p = 0 then 0 else if p = 1 then s else if p = 2 then t else Fin.last 435
  have st : s ≤ t := Fin.succ_le_succ_iff.mpr (separated 9 9).le
  refine ⟨D, ?_, ⟨⟨col, cut, ?_, rfl, rfl, ?_⟩⟩⟩
  · intro k
    cases early
    · rfl
    · exact (mirror_criticalGateCount trace k).symm
  · apply Fin.monotone_iff_le_succ.mpr
    intro j
    fin_cases j
    · exact Fin.zero_le s
    · exact st
    · exact Fin.le_last t
  · have one : ∀ c : Color, c ≠ 0 → c ≠ 2 → c = 1 := by decide +kernel
    intro p i
    fin_cases p
    · change blockOfPosition (D.position (D.order 0 i) 0) = blockOfPosition i
      simp [position]
    · let x := D.order s i
      have pos : sidePosition trace early x s = i := by rw [← view]; exact (D.order s).symm_apply_apply i
      change cutRank 1 (col x) = blockOfPosition i
      by_cases a : col x = 0
      · have h := (middleAtS x).mpr ((aColor x).mp a)
        rw [pos] at h
        rw [a]
        exact ((band_position i 1).mpr h).symm
      by_cases c : col x = 2
      · have h := (rightAtS x).mpr ((cColor x).mp c)
        rw [pos] at h
        rw [c]
        exact ((band_position i 2).mpr h).symm
      have bound : i.val < 10 := by
        by_contra! ge
        by_cases upper : i.val < 20
        · exact a ((aColor x).mpr ((middleAtS x).mp (by rw [pos]; exact ⟨ge, upper⟩)))
        · exact c ((cColor x).mpr ((rightAtS x).mp (by rw [pos]; exact ⟨Nat.le_of_not_gt upper, i.isLt⟩)))
      rw [one _ a c]
      exact ((band_position i 0).mpr ⟨Nat.zero_le _, bound⟩).symm
    · let x := D.order t i
      have pos : sidePosition trace early x t = i := by rw [← view]; exact (D.order t).symm_apply_apply i
      change cutRank 2 (col x) = blockOfPosition i
      by_cases a : col x = 0
      · have h := (rightAtT x).mpr ((aColor x).mp a)
        rw [pos] at h
        rw [a]
        exact ((band_position i 2).mpr h).symm
      by_cases c : col x = 2
      · have h := (middleAtT x).mpr ((cColor x).mp c)
        rw [pos] at h
        rw [c]
        exact ((band_position i 1).mpr h).symm
      have bound : i.val < 10 := by
        by_contra! ge
        by_cases upper : i.val < 20
        · exact c ((cColor x).mpr ((middleAtT x).mp (by rw [pos]; exact ⟨ge, upper⟩)))
        · exact a ((aColor x).mpr ((rightAtT x).mp (by rw [pos]; exact ⟨Nat.le_of_not_gt upper, i.isLt⟩)))
      rw [one _ a c]
      exact ((band_position i 0).mpr ⟨Nat.zero_le _, bound⟩).symm
    · change (blockOfPosition (D.position (D.order (Fin.last 435) i) 0)).rev = blockOfPosition i
      rw [D.reversal]
      simp only [position, Equiv.symm_apply_apply]
      revert i
      decide +kernel

/-- Remaining liberation-order step. It suffices to normalize a perfect
schedule to one whose two outer blocks are released consecutively. -/
def SeparatedPerfectRealization30 : Prop :=
  ∀ trace : AllowableHalfPeriod30, PerfectOuterSchedule30 trace →
    ∃ normalized : AllowableHalfPeriod30,
      (∀ k ≥ 10, criticalGateCount trace k = criticalGateCount normalized k) ∧
      ∃ (perfect : PerfectOuterSchedule30 normalized) (early : Bool),
        ∀ i j, perfect.liberation.time early i < perfect.liberation.time (!early) j

theorem perfectThreeBlockRealization30_of_separated (h : SeparatedPerfectRealization30) :
    PerfectThreeBlockRealization30 := by
  intro trace perfect
  obtain ⟨normalized, same, perfect', early, separated⟩ := h trace perfect
  obtain ⟨D, same', blocks⟩ := threeBlockHalfPeriod30_of_separated normalized perfect' early separated
  exact ⟨D, fun k hk => (same k hk).trans (same' k), blocks⟩

theorem crossingLowerBound30_of_separated_and_monochromatic
    (separate : SeparatedPerfectRealization30) (analysis : TightMonochromaticAnalysis30) :
    CrossingLowerBound30 :=
  crossingLowerBound30_of_perfect_and_monochromatic
    (perfectThreeBlockRealization30_of_separated separate) analysis

theorem counterexample_of_separated_and_monochromatic
    (separate : SeparatedPerfectRealization30) (analysis : TightMonochromaticAnalysis30) : Counterexample :=
  counterexample_of_crossingLowerBound30 (crossingLowerBound30_of_separated_and_monochromatic separate analysis)

end HalvingLines
