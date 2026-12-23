module

public import FifoFeedback.KernelInformation
public import Mathlib.Probability.Kernel.Composition.MeasureComp

@[expose] public section

set_option backward.privateInPublic true


/-! # One-shot channel packing for measurable alphabets -/

namespace FifoFeedback

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators ProbabilityTheory

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

private theorem measurable_choose_word (P : Measure X) [IsProbabilityMeasure P]
    (K : Kernel X Y) [IsMarkovKernel K] (T : X → Set Y)
    (hT : MeasurableSet {z : X × Y | z.2 ∈ T z.1}) {G : Set X} (hG : MeasurableSet G)
    {U : Set Y} (hU : MeasurableSet U) {ε : ℝ≥0∞}
    (h : (∫⁻ x, K x (T x)ᶜ ∂P) + (K ∘ₘ P) U < ε * P G) :
    ∃ x ∈ G, K x (T x \ U)ᶜ < ε := by
  by_contra! hn
  have hm : Measurable (fun x => K x (T x)ᶜ) := by
    exact Kernel.measurable_kernel_prodMk_left (κ := K) hT.compl
  have he (x : X) : (T x \ U)ᶜ = (T x)ᶜ ∪ U := by
    ext y
    simp
    tauto
  have hlower : ε * P G ≤ ∫⁻ x, K x (T x \ U)ᶜ ∂P := by
    rw [← lintegral_indicator_const hG]
    apply lintegral_mono
    intro x
    by_cases hx : x ∈ G
    · simpa only [indicator_of_mem hx] using hn x hx
    · simp [hx]
  have hupper : (∫⁻ x, K x (T x \ U)ᶜ ∂P) ≤ (∫⁻ x, K x (T x)ᶜ ∂P) + (K ∘ₘ P) U := by
    calc
      _ ≤ ∫⁻ x, (K x (T x)ᶜ + K x U) ∂P :=
        lintegral_mono (fun x => by rw [he]; exact measure_union_le _ _)
      _ = _ := by rw [lintegral_add_left hm, Measure.bind_apply hU K.aemeasurable]
  exact (not_le_of_gt h) (hlower.trans hupper)

private structure MeasurablePacking (K : Kernel X Y) (Q : Measure Y) (G : Set X)
    (ε a : ℝ≥0∞) (n : ℕ) where
  word : Fin n → X
  region : Fin n → Set Y
  good : ∀ i, word i ∈ G
  measurable_region : ∀ i, MeasurableSet (region i)
  fail : ∀ i, K (word i) (region i)ᶜ ≤ ε
  small : ∀ i, Q (region i) ≤ a
  disjoint : Pairwise (fun i j => Disjoint (region i) (region j))

private theorem MeasurablePacking.cover_le {K : Kernel X Y} {Q : Measure Y} {G : Set X}
    {ε a : ℝ≥0∞} {n : ℕ} (P : MeasurablePacking K Q G ε a n) :
    Q (⋃ i, P.region i) ≤ (n : ℝ≥0∞) * a := by
  refine (measure_iUnion_le _).trans ?_
  rw [tsum_fintype]
  calc
    _ ≤ ∑ _ : Fin n, a := Finset.sum_le_sum (fun i _ => P.small i)
    _ = _ := by simp [nsmul_eq_mul]

private def MeasurablePacking.extend {K : Kernel X Y} {Q : Measure Y} {G : Set X}
    {ε a : ℝ≥0∞} {n : ℕ} (P : MeasurablePacking K Q G ε a n) (x : X) (hx : x ∈ G)
    (D : Set Y) (hD : MeasurableSet D) (hf : K x Dᶜ ≤ ε) (hs : Q D ≤ a)
    (hd : ∀ i, Disjoint D (P.region i)) : MeasurablePacking K Q G ε a (n + 1) where
  word := Fin.snoc P.word x
  region := Fin.snoc P.region D
  good i := by refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [hx, P.good]
  measurable_region i := by
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [hD, P.measurable_region]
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

private theorem measurable_packing_exists (P : Measure X) [IsProbabilityMeasure P]
    (K : Kernel X Y) [IsMarkovKernel K] (T : X → Set Y)
    (hT : MeasurableSet {z : X × Y | z.2 ∈ T z.1}) {G : Set X} (hG : MeasurableSet G)
    {ε a : ℝ≥0∞} {M : ℕ} (hsmall : ∀ x, (K ∘ₘ P) (T x) ≤ a)
    (h : (∫⁻ x, K x (T x)ᶜ ∂P) + (M : ℝ≥0∞) * a < ε * P G) :
    Nonempty (MeasurablePacking K (K ∘ₘ P) G ε a M) := by
  have hpack (n : ℕ) (hn : n ≤ M) : Nonempty (MeasurablePacking K (K ∘ₘ P) G ε a n) := by
    induction n with
    | zero =>
      exact ⟨⟨Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
        fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩⟩
    | succ n ih =>
      obtain ⟨R⟩ := ih (Nat.le_of_succ_le hn)
      let U := ⋃ i, R.region i
      have hU : MeasurableSet U := MeasurableSet.iUnion R.measurable_region
      have hmass : (K ∘ₘ P) U ≤ (M : ℝ≥0∞) * a :=
        R.cover_le.trans (mul_le_mul' (by exact_mod_cast Nat.le_of_succ_le hn) le_rfl)
      obtain ⟨x, hx, hf⟩ := measurable_choose_word P K T hT hG hU
        ((add_le_add le_rfl hmass).trans_lt h)
      let D := T x \ U
      have hD : MeasurableSet D := (measurable_prodMk_left hT).diff hU
      have hsmallD : (K ∘ₘ P) D ≤ a :=
        (measure_mono sdiff_subset).trans (hsmall x)
      have hsep (i : Fin n) : Disjoint D (R.region i) :=
        Set.disjoint_left.mpr (fun _ hy hy' => hy.2 (mem_iUnion.mpr ⟨i, hy'⟩))
      exact ⟨R.extend x hx D hD hf.le hsmallD hsep⟩
  exact hpack M le_rfl

/-- Deterministic packing from a measurable family of decoding tests. -/
theorem measurable_one_shot_packing (P : Measure X) [IsProbabilityMeasure P]
    (K : Kernel X Y) [IsMarkovKernel K] (T : X → Set Y)
    (hT : MeasurableSet {z : X × Y | z.2 ∈ T z.1}) {G : Set X} (hG : MeasurableSet G)
    {ε a : ℝ≥0∞} {M : ℕ} (hM : 0 < M) (hsmall : ∀ x, (K ∘ₘ P) (T x) ≤ a)
    (h : (∫⁻ x, K x (T x)ᶜ ∂P) + (M : ℝ≥0∞) * a < ε * P G) :
    ∃ (word : Fin M → X) (decode : Y → Fin M), Measurable decode ∧
      (∀ i, word i ∈ G) ∧ ∀ i, K (word i) {y | decode y ≠ i} ≤ ε := by
  classical
  obtain ⟨R⟩ := measurable_packing_exists P K T hT hG hsmall h
  let i₀ : Fin M := ⟨0, hM⟩
  let decode (y : Y) := if hh : ∃ i, y ∈ R.region i then Classical.choose hh else i₀
  have hdecoder (i : Fin M) (y : Y) (hy : y ∈ R.region i) : decode y = i := by
    have hsome : ∃ j, y ∈ R.region j := ⟨i, hy⟩
    have hy' : y ∈ R.region (decode y) := by
      rw [show decode y = Classical.choose hsome from dif_pos hsome]
      exact Classical.choose_spec hsome
    by_contra hn
    exact (Set.disjoint_left.mp (R.disjoint hn)) hy' hy
  have hpre (j : Fin M) : decode ⁻¹' {j} =
      R.region j ∪ (if i₀ = j then (⋃ i, R.region i)ᶜ else ∅) := by
    ext y
    by_cases hy : ∃ i, y ∈ R.region i
    · obtain ⟨i, hi⟩ := hy
      have hex : ∃ i, y ∈ R.region i := ⟨i, hi⟩
      by_cases hij : i = j
      · subst j
        simp [hdecoder i y hi, hi]
      · have hnj : y ∉ R.region j := fun hj => Set.disjoint_left.mp (R.disjoint hij) hi hj
        by_cases hj : i₀ = j <;> simp [hdecoder i y hi, hij, hnj, hj, hex]
    · have hnot (i : Fin M) : y ∉ R.region i := fun hi => hy ⟨i, hi⟩
      by_cases hj : i₀ = j <;> simp [decode, hj, hnot]
  have hm : Measurable decode := by
    apply measurable_to_countable'
    intro j
    rw [hpre]
    apply (R.measurable_region j).union
    split
    · exact (MeasurableSet.iUnion R.measurable_region).compl
    · exact MeasurableSet.empty
  refine ⟨R.word, decode, hm, R.good, fun i => ?_⟩
  have hin : {y | decode y ≠ i} ⊆ (R.region i)ᶜ :=
    fun y hy hr => hy (hdecoder i y hr)
  exact (measure_mono hin).trans (R.fail i)

end FifoFeedback
