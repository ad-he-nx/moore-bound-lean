module

public import FifoFeedback.DiscreteInformation

@[expose] public section

set_option backward.privateInPublic true


/-! # One-shot channel packing on countable alphabets -/

namespace FifoFeedback

open MeasureTheory Set
open scoped ENNReal BigOperators

private noncomputable def testFailure {X Y : Type*} [MeasurableSpace Y]
    (p : PMF X) (κ : X → PMF Y) (test : X → Set Y) : ℝ≥0∞ :=
  ∑' x, p x * (κ x).toMeasure (test x)ᶜ

private theorem choose_channel_word {X Y : Type*} [Countable X] [Countable Y]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (p : PMF X) (κ : X → PMF Y) (test : X → Set Y) (G : Set X) (covered : Set Y)
    {η : ℝ≥0∞}
    (h : testFailure p κ test + (p.bind κ).toMeasure covered < η * p.toMeasure G) :
    ∃ x ∈ G, (κ x).toMeasure (test x \ covered)ᶜ < η := by
  let err (x : X) := (κ x).toMeasure (test x \ covered)ᶜ
  have hupper : (∑' x, p x * err x) ≤ testFailure p κ test + (p.bind κ).toMeasure covered := by
    calc
      _ ≤ ∑' x, p x * ((κ x).toMeasure (test x)ᶜ + (κ x).toMeasure covered) := by
        apply ENNReal.tsum_le_tsum
        intro x
        apply mul_le_mul' le_rfl
        change (κ x).toMeasure (test x \ covered)ᶜ ≤ _
        rw [show (test x \ covered)ᶜ = (test x)ᶜ ∪ covered by ext y; simp; tauto]
        exact measure_union_le _ _
      _ = _ := by
        simp_rw [mul_add, ENNReal.tsum_add, testFailure,
          PMF.toMeasure_bind_apply _ _ _ (covered.to_countable.measurableSet)]
  by_contra! hn
  have hlower : η * p.toMeasure G ≤ ∑' x, p x * err x := by
    rw [p.toMeasure_apply (G.to_countable.measurableSet), ← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro x
    by_cases hx : x ∈ G
    · rw [indicator_of_mem hx, mul_comm η]
      exact mul_le_mul' le_rfl (hn x hx)
    · rw [indicator_of_notMem hx, mul_zero]
      exact zero_le
  exact (not_le_of_gt h) (hlower.trans hupper)

private structure Packing {X Y : Type*} [MeasurableSpace Y] (κ : X → PMF Y)
    (Q : PMF Y) (G : Set X) (η a : ℝ≥0∞) (n : ℕ) where
  word : Fin n → X
  region : Fin n → Set Y
  good : ∀ i, word i ∈ G
  fail : ∀ i, (κ (word i)).toMeasure (region i)ᶜ ≤ η
  small : ∀ i, Q.toMeasure (region i) ≤ a
  disjoint : Pairwise (fun i j => Disjoint (region i) (region j))

private theorem Packing.cover_le {X Y : Type*} [MeasurableSpace Y]
    {κ : X → PMF Y} {Q : PMF Y} {G : Set X} {η a : ℝ≥0∞} {n : ℕ}
    (P : Packing κ Q G η a n) :
    Q.toMeasure (⋃ i, P.region i) ≤ (n : ℝ≥0∞) * a := by
  refine (measure_iUnion_le _).trans ?_
  rw [tsum_fintype]
  calc
    _ ≤ ∑ _ : Fin n, a := Finset.sum_le_sum (fun i _ => P.small i)
    _ = _ := by simp [nsmul_eq_mul]

private def Packing.extend {X Y : Type*} [MeasurableSpace Y]
    {κ : X → PMF Y} {Q : PMF Y} {G : Set X} {η a : ℝ≥0∞} {n : ℕ}
    (P : Packing κ Q G η a n) (x : X) (hx : x ∈ G) (D : Set Y)
    (hf : (κ x).toMeasure Dᶜ ≤ η) (hs : Q.toMeasure D ≤ a)
    (hd : ∀ i, Disjoint D (P.region i)) : Packing κ Q G η a (n + 1) where
  word := Fin.snoc P.word x
  region := Fin.snoc P.region D
  good i := by refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [hx, P.good]
  fail i := by refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [hf, P.fail]
  small i := by refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [hs, P.small]
  disjoint := by
    intro i j
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · simp
      · intro _
        simpa using hd j'
    · refine Fin.lastCases ?_ (fun j' => ?_) j
      · intro _
        simpa using (hd i').symm
      · intro hij
        simpa using P.disjoint (fun he => hij (congrArg Fin.castSucc he))

private theorem packing_exists {X Y : Type*} [Countable X] [Countable Y]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (p : PMF X) (κ : X → PMF Y) (test : X → Set Y) (G : Set X)
    {η a : ℝ≥0∞} {M : ℕ}
    (hsmall : ∀ x, (p.bind κ).toMeasure (test x) ≤ a)
    (h : testFailure p κ test + (M : ℝ≥0∞) * a < η * p.toMeasure G) :
    Nonempty (Packing κ (p.bind κ) G η a M) := by
  have hpack (n : ℕ) (hn : n ≤ M) : Nonempty (Packing κ (p.bind κ) G η a n) := by
    induction n with
    | zero =>
      exact ⟨⟨Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
        fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩⟩
    | succ n ih =>
      obtain ⟨P⟩ := ih (Nat.le_of_succ_le hn)
      let U := ⋃ i, P.region i
      have hU : (p.bind κ).toMeasure U ≤ (M : ℝ≥0∞) * a :=
        P.cover_le.trans (mul_le_mul' (by exact_mod_cast Nat.le_of_succ_le hn) le_rfl)
      obtain ⟨x, hx, hf⟩ := choose_channel_word p κ test G U ((add_le_add le_rfl hU).trans_lt h)
      let D := test x \ U
      have hD : (p.bind κ).toMeasure D ≤ a :=
        (measure_mono sdiff_subset).trans (hsmall x)
      have hsep (i : Fin n) : Disjoint D (P.region i) := by
        apply Set.disjoint_left.mpr
        intro y hy hy'
        exact hy.2 (mem_iUnion.mpr ⟨i, hy'⟩)
      exact ⟨P.extend x hx D hf.le hD hsep⟩
  exact hpack M le_rfl

/-- An input distribution, a cost-admissible set, and a decoding test give
a deterministic code with per-message error at most the prescribed value. -/
theorem one_shot_packing {X Y : Type*} [Countable X] [Countable Y]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (p : PMF X) (κ : X → PMF Y) (test : X → Set Y) (G : Set X)
    {η a : ℝ≥0∞} {M : ℕ} (hM : 0 < M)
    (hsmall : ∀ x, (p.bind κ).toMeasure (test x) ≤ a)
    (h : (∑' x, p x * (κ x).toMeasure (test x)ᶜ) + (M : ℝ≥0∞) * a < η * p.toMeasure G) :
    ∃ (word : Fin M → X) (decode : Y → Fin M),
      (∀ i, word i ∈ G) ∧ ∀ i, (κ (word i)).toMeasure {y | decode y ≠ i} ≤ η := by
  classical
  obtain ⟨P⟩ := packing_exists p κ test G hsmall h
  let decode (y : Y) := if hh : ∃ i, y ∈ P.region i then Classical.choose hh else ⟨0, hM⟩
  refine ⟨P.word, decode, P.good, ?_⟩
  intro i
  have hin : {y | decode y ≠ i} ⊆ (P.region i)ᶜ := by
    intro y hy hregion
    have hsome : ∃ j, y ∈ P.region j := ⟨i, hregion⟩
    have hy' : y ∈ P.region (decode y) := by
      rw [show decode y = Classical.choose hsome from dif_pos hsome]
      exact Classical.choose_spec hsome
    exact (Set.disjoint_left.mp (P.disjoint hy)) hy' hregion
  exact (measure_mono hin).trans (P.fail i)

theorem threshold_test_mass {Y : Type*} [Countable Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (P Q : PMF Y) (a : ℝ≥0∞) : Q.toMeasure {y | Q y ≤ a * P y} ≤ a := by
  let A := {y | Q y ≤ a * P y}
  rw [Q.toMeasure_apply (A.to_countable.measurableSet)]
  calc
    _ ≤ ∑' y, a * P y := by
      apply ENNReal.tsum_le_tsum
      intro y
      by_cases hy : y ∈ A
      · rw [indicator_of_mem hy]
        exact hy
      · rw [indicator_of_notMem hy]
        exact zero_le
    _ = _ := by rw [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]

end FifoFeedback
