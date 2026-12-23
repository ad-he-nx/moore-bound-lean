module

public import FifoFeedback.IidLimits
public import FifoFeedback.AdditiveOutput
public import FifoFeedback.Packing
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

@[expose] public section


/-! # The memoryless additive channel on finite blocks -/

namespace FifoFeedback

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

def blockAdd {n : ℕ} (w s : Block n) : Block n := fun i => w i + s i

noncomputable def additiveBlock (F : PMF ℕ) {n : ℕ} (w : Block n) : PMF (Block n) :=
  (iidBlock F n).map (blockAdd w)

theorem additiveBlock_apply (F : PMF ℕ) {n : ℕ} (w s : Block n) :
    additiveBlock F w (blockAdd w s) = iidBlock F n s := by
  classical
  rw [additiveBlock, PMF.map_apply, tsum_eq_single s]
  · simp
  · intro t ht
    rw [if_neg]
    intro h
    apply ht
    funext i
    have he := congrFun h i
    change w i + s i = w i + t i at he
    omega

private theorem iidBlock_additive (W F : PMF ℕ) (n : ℕ) :
    (iidBlock W n).bind (additiveBlock F) = iidBlock (additiveOutput W F) n := by
  induction n with
  | zero =>
    simp only [iidBlock, PMF.pure_bind, additiveBlock, PMF.pure_map]
    exact congrArg PMF.pure (Subsingleton.elim _ _)
  | succ n ih =>
    have he (w : Block n) (x : ℕ) :
        additiveBlock F (Fin.snoc w x : Block (n + 1)) =
          (additiveBlock F w).bind (fun y => (shiftLaw F x).map (fun s => Fin.snoc y s)) := by
      simp only [additiveBlock, iidBlock, PMF.map_bind, PMF.map_comp, Function.comp_def, PMF.bind_map, shiftLaw]
      congr 1
      funext s
      congr 1
      funext t i
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [blockAdd]
    have hswap (w : Block n) :
        W.bind (fun x => additiveBlock F (Fin.snoc w x : Block (n + 1))) =
          (additiveBlock F w).bind
            (fun y => (additiveOutput W F).map (fun s => Fin.snoc y s)) := by
      simp_rw [he]
      rw [PMF.bind_comm]
      simp only [additiveOutput, PMF.map_bind]
    rw [iidBlock, PMF.bind_bind, iidBlock, ← ih, PMF.bind_bind]
    simp only [PMF.bind_map, Function.comp_def, hswap]

theorem additiveBlock_output (W F : PMF ℕ) (n : ℕ) :
    (iidBlock W n).bind (additiveBlock F) = iidBlock (additiveOutput W F) n :=
  iidBlock_additive W F n

theorem iidBlock_toReal_log (p : PMF ℕ) {n : ℕ} {a : Block n}
    (ha : a ∈ (iidBlock p n).support) :
    Real.log (iidBlock p n a).toReal = ∑ i, Real.log (p (a i)).toReal := by
  rw [iidBlock_apply, ENNReal.toReal_prod, Real.log_prod]
  intro i _
  have h0 : p (a i) ≠ 0 := by
    intro hz
    apply ha
    rw [iidBlock_apply, Finset.prod_eq_zero (Finset.mem_univ i) hz]
  exact ENNReal.toReal_ne_zero.mpr ⟨h0, p.apply_ne_top _⟩

theorem iidBlock_nat_avg_tendsto (p : PMF ℕ) {g : ℕ → ℝ} (hg : Integrable g p.toMeasure)
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ => (iidBlock p n).toMeasure {a |
      δ ≤ |(∑ i : Fin n, g (a i)) / (n : ℝ) - ∫ k, g k ∂p.toMeasure|}) atTop (𝓝 0) := by
  have hconv := iidSchedule_slln p hg
  have hmeas (n : ℕ) :
      AEStronglyMeasurable (fun x : Schedule => (∑ i ∈ Finset.range n, g (x i)) / (n : ℝ))
        (iidSchedule p) :=
    ((Finset.measurable_sum _ (fun i _ => (measurable_of_countable g).comp
      (measurable_pi_apply i))).div_const _).aestronglyMeasurable
  have hm := tendstoInMeasure_of_tendsto_ae hmeas hconv
  have h := tendstoInMeasure_iff_dist.mp hm δ hδ
  apply h.congr
  intro n
  rw [← iidSchedule_prefix p n, Measure.map_apply (takePrefix_measurable n)
    (({a : Block n | δ ≤ |(∑ i : Fin n, g (a i)) / (n : ℝ) - ∫ k, g k ∂p.toMeasure|}).to_countable.measurableSet)]
  congr 1
  ext x
  change δ ≤ dist _ _ ↔ δ ≤ |(∑ i : Fin n, g (x i.val)) / (n : ℝ) - _|
  rw [Real.dist_eq]
  have heq := Fin.sum_univ_eq_sum_range (n := n) (fun i => g (x i))
  change (∑ i : Fin n, g (x i.val)) = _ at heq
  rw [heq]

theorem iid_information_bad_tendsto (p : PMF ℕ) (hp : mean p ≠ ⊤) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ => (iidBlock p n).toMeasure {a |
      δ ≤ |(∑ i : Fin n, -Real.log (p (a i)).toReal) / (n : ℝ) - entropy p|})
      atTop (𝓝 0) := by
  have h := iidBlock_nat_avg_tendsto p (information_integral hp).1 hδ
  rwa [(information_integral hp).2] at h

theorem iid_cost_bad_tendsto (p : PMF ℕ) (hp : mean p ≠ ⊤) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ => (iidBlock p n).toMeasure {a |
      δ ≤ |(∑ i : Fin n, (a i : ℝ)) / (n : ℝ) - (mean p).toReal|}) atTop (𝓝 0) := by
  have h := iidBlock_nat_avg_tendsto p (mean_integral hp).1 hδ
  rwa [(mean_integral hp).2] at h

theorem expect_iid_coord (p : PMF ℕ) {n : ℕ} (i : Fin n) :
    (iidBlock p n).map (fun v => v i) = p := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [iidBlock, PMF.map_bind, PMF.map_comp]
      have h (v : Block n) :
          (fun a : Block (n + 1) => a (Fin.last n)) ∘ (fun x => Fin.snoc v x) = id := by
        funext x
        simp
      simp_rw [h, PMF.map_id, PMF.bind_const]
    · simp only [iidBlock, PMF.map_bind, PMF.map_comp]
      have h (v : Block n) :
          (fun a : Block (n + 1) => a j.castSucc) ∘ (fun x => Fin.snoc v x) = Function.const ℕ (v j) := by
        funext x
        simp [Function.const]
      simp_rw [h, PMF.map_const]
      exact ih j

theorem iidBlock_expected_sum (p : PMF ℕ) (n : ℕ) :
    (∑' a, iidBlock p n a * (∑ i : Fin n, (a i : ℝ≥0∞))) = n * mean p := by
  simp only [Finset.mul_sum]
  simp only [← tsum_fintype (L := SummationFilter.unconditional _)]
  rw [ENNReal.tsum_comm]
  simp only [tsum_fintype]
  have h (i : Fin n) : ∑' a, iidBlock p n a * (a i : ℝ≥0∞) = mean p := by
    rw [← expect_map _ (fun a : Block n => a i) (fun k : ℕ => (k : ℝ≥0∞)), expect_iid_coord]
    rfl
  simp_rw [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem additiveBlock_expected_sum (p : PMF ℕ) {n : ℕ} (w : Block n) :
    (∑' a, additiveBlock p w a * (∑ i : Fin n, (a i : ℝ≥0∞))) =
      (∑ i : Fin n, (w i : ℝ≥0∞)) + n * mean p := by
  rw [additiveBlock, expect_map]
  simp only [blockAdd, Nat.cast_add, Finset.sum_add_distrib, mul_add, ENNReal.tsum_add,
    ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, iidBlock_expected_sum]

end FifoFeedback
