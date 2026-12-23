module

public import FifoFeedback.BlockProbability
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

@[expose] public section


/-!
# Closure of realizable block laws in slots

Each inverse coordinate is a continuous function of finitely many output
coordinates. The limiting input weights are nonnegative, and Tonelli's
identity gives total mass one from the limiting output law.
-/

namespace FifoFeedback

open Filter
open scoped BigOperators ENNReal Topology

private theorem outputWeights_split {n : ℕ} (f : ℕ → ℝ) (α : Block n → ℝ)
    {d : Block n} (hd : Monotone d) :
    outputWeights f α d =
      (∑ a ∈ (Finset.Iic d).erase d, α a * transition f a d) + α d * f 0 ^ n := by
  classical
  unfold outputWeights
  rw [← Finset.sum_erase_add _ _ (Finset.mem_Iic.mpr (le_refl d)), transition_diagonal f hd]

private theorem input_weights_tendsto {n : ℕ} {p : PMF ℕ} (h₀ : p 0 ≠ 0)
    {α : ℕ → PMF (Block n)} (hα : ∀ j, Ordered (α j)) {q : PMF (Block n)}
    (hout : ∀ d, Tendsto (fun j => (blockOutput p (α j) d).toReal) atTop (𝓝 (q d).toReal)) :
    ∀ d, ∃ x : ℝ, Tendsto (fun j => (α j d).toReal) atTop (𝓝 x) := by
  classical
  let f (k : ℕ) := (p k).toReal
  let w (d : Block n) := ∑ i, d i
  have hpow : f 0 ^ n ≠ 0 :=
    pow_ne_zero n (ENNReal.toReal_ne_zero.mpr ⟨h₀, p.apply_ne_top _⟩)
  have H (m : ℕ) :
      ∀ d, w d = m → ∃ x : ℝ, Tendsto (fun j => (α j d).toReal) atTop (𝓝 x) := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro d hd
      by_cases hmon : Monotone d
      · let r := (Finset.Iic d).erase d
        let L (a : Block n) := limUnder atTop (fun j => (α j a).toReal)
        have hL (a : Block n) (ha : a ∈ r) :
            Tendsto (fun j => (α j a).toReal) atTop (𝓝 (L a)) := by
          obtain ⟨hne, hle⟩ := Finset.mem_erase.mp ha
          have hlt : w a < w d :=
            sum_lt_sum_of_lt (Finset.mem_Iic.mp hle) hne
          exact tendsto_nhds_limUnder (ih (w a) (hd ▸ hlt) a rfl)
        have hsum :
            Tendsto (fun j => ∑ a ∈ r, (α j a).toReal * transition f a d) atTop
              (𝓝 (∑ a ∈ r, L a * transition f a d)) :=
          tendsto_finsetSum _ (fun a ha => (hL a ha).mul_const _)
        refine ⟨((q d).toReal - ∑ a ∈ r, L a * transition f a d) / f 0 ^ n, ?_⟩
        have h := ((hout d).sub hsum).div_const (f 0 ^ n)
        apply h.congr
        intro j
        simp only [blockOutput_toReal]
        change (outputWeights f (fun a => (α j a).toReal) d -
          ∑ a ∈ r, (α j a).toReal * transition f a d) / f 0 ^ n = (α j d).toReal
        rw [outputWeights_split _ _ hmon, add_sub_cancel_left, mul_div_cancel_right₀ _ hpow]
      · refine ⟨0, ?_⟩
        simpa only [(hα _).eq_zero hmon, ENNReal.toReal_zero] using
          (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  exact fun d => H (w d) d rfl

/-- Pointwise limits of realizable ordered block laws are realizable whenever
the limiting output is a probability law. -/
theorem exists_blockOutput_of_tendsto {n : ℕ} {p : PMF ℕ} (h₀ : p 0 ≠ 0)
    {α : ℕ → PMF (Block n)} (hα : ∀ j, Ordered (α j)) {q : PMF (Block n)}
    (hout : ∀ d, Tendsto (fun j => (blockOutput p (α j) d).toReal) atTop (𝓝 (q d).toReal)) :
    ∃ β : PMF (Block n), Ordered β ∧ blockOutput p β = q := by
  classical
  choose L hL using input_weights_tendsto h₀ hα hout
  let w (a : Block n) := ENNReal.ofReal (L a)
  have hLnonneg (a : Block n) : 0 ≤ L a :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds (hL a) (fun _ => ENNReal.toReal_nonneg)
  have hwreal (a : Block n) : (w a).toReal = L a := ENNReal.toReal_ofReal (hLnonneg a)
  have hwt (a : Block n) : w a ≠ ⊤ := ENNReal.ofReal_ne_top
  have hkernel (d : Block n) : ∑' a, w a * serviceTransition p a d = q d := by
    rw [tsum_eq_sum (s := Finset.Iic d)]
    · have hfinite (a : Block n) : w a * serviceTransition p a d ≠ ⊤ :=
        ENNReal.mul_ne_top (hwt a) ((serviceTransition p a).apply_ne_top d)
      apply (ENNReal.toReal_eq_toReal_iff'
        (ENNReal.sum_ne_top.mpr (fun a _ => hfinite a)) (q.apply_ne_top d)).mp
      rw [ENNReal.toReal_sum (fun a _ => hfinite a)]
      simp_rw [ENNReal.toReal_mul, hwreal, serviceTransition_toReal]
      apply tendsto_nhds_unique _ (hout d)
      simpa only [blockOutput_toReal, outputWeights] using
        (tendsto_finsetSum (Finset.Iic d) fun a _ =>
          (hL a).mul_const (transition (fun i => (p i).toReal) a d))
    · intro a ha
      rw [serviceTransition_eq_zero_of_not_le p (fun h => ha (Finset.mem_Iic.mpr h)), mul_zero]
  have hmass : ∑' a, w a = 1 := by
    calc
      ∑' a, w a = ∑' a, w a * ∑' d, serviceTransition p a d := by simp
      _ = ∑' d, ∑' a, w a * serviceTransition p a d := by
        simp_rw [← ENNReal.tsum_mul_left]
        exact ENNReal.tsum_comm
      _ = 1 := by simp_rw [hkernel, PMF.tsum_coe]
  let β : PMF (Block n) := ⟨w, ENNReal.summable.hasSum_iff.mpr hmass⟩
  refine ⟨β, ?_, PMF.ext hkernel⟩
  intro a ha
  by_contra! hmon
  have hz : L a = 0 := by
    apply tendsto_nhds_unique (hL a)
    simpa only [(hα _).eq_zero hmon, ENNReal.toReal_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  exact ha (by change w a = 0; simp [w, hz])

end FifoFeedback
