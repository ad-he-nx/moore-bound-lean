module

public import FifoFeedback.Operational
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section


/-!
# A finite-mean entropy estimate

The pointwise exponential comparison gives both finiteness of entropy
and a bound on each tail, with an arbitrarily small coefficient on the
first moment.
-/

namespace FifoFeedback

open Filter
open scoped ENNReal Topology BigOperators

noncomputable def entropyTerm (x : ℝ) : ℝ := -x * Real.log x

noncomputable def entropy (p : PMF ℕ) : ℝ :=
  ∑' k, entropyTerm (p k).toReal

theorem entropyTerm_nonneg {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ entropyTerm x :=
  mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hx) (Real.log_nonpos hx hx1)

/-- The exponential reference estimate for a single mass. -/
theorem entropyTerm_le (a : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    entropyTerm x ≤ a * x + Real.exp (-a - 1) := by
  by_cases h0 : x = 0
  · simp [h0, entropyTerm, Real.exp_nonneg]
  have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm h0)
  have hlog := Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos (-a - 1)) hxpos)
  have hscaled := mul_le_mul_of_nonneg_left hlog hx
  rw [Real.log_div (Real.exp_ne_zero _) h0, Real.log_exp] at hscaled
  have he : x * (Real.exp (-a - 1) / x - 1) = Real.exp (-a - 1) - x := by
    field_simp
  rw [he] at hscaled
  unfold entropyTerm
  nlinarith

theorem mean_hasSum {p : PMF ℕ} (h : mean p ≠ ⊤) :
    HasSum (fun k : ℕ => (p k).toReal * (k : ℝ)) (mean p).toReal := by
  have hs := ENNReal.summable_toReal h
  have he := ENNReal.tsum_toReal_eq (f := fun k : ℕ => p k * (k : ℝ≥0∞))
    (fun k => ENNReal.mul_ne_top (p.apply_ne_top k) (ENNReal.natCast_ne_top k))
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hs he
  exact hs.hasSum_iff.mpr he.symm

theorem pmf_real_hasSum {X : Type*} (p : PMF X) :
    HasSum (fun x => (p x).toReal) 1 := by
  apply (ENNReal.summable_toReal p.tsum_coe_ne_top).hasSum_iff.mpr
  have h := ENNReal.tsum_toReal_eq p.apply_ne_top
  simpa only [PMF.tsum_coe, ENNReal.toReal_one] using h.symm

private theorem summable_reference {η : ℝ} (hη : 0 < η) :
    Summable (fun k : ℕ => Real.exp (-(η * k) - 1)) := by
  have hratio : Real.exp (-η) < 1 := by
    rw [← Real.exp_zero, Real.exp_lt_exp]
    linarith
  have h := (summable_geometric_of_lt_one (Real.exp_pos (-η)).le hratio).mul_right
    (Real.exp (-1))
  rw [show (fun k : ℕ => Real.exp (-(η * k) - 1)) =
      (fun k : ℕ => Real.exp (-η) ^ k * Real.exp (-1)) from funext (fun k => by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        ring)]
  exact h

theorem entropy_summable {p : PMF ℕ} (hp : mean p ≠ ⊤) :
    Summable (fun k : ℕ => entropyTerm (p k).toReal) := by
  have h := (mean_hasSum hp).summable.add (summable_reference (η := 1) (by norm_num))
  apply h.of_nonneg_of_le
  · intro k
    exact entropyTerm_nonneg ENNReal.toReal_nonneg
      (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one k))
  · intro k
    simpa [mul_comm] using entropyTerm_le (k : ℝ) (ENNReal.toReal_nonneg (a := p k))

theorem entropy_tail_le {p : PMF ℕ} (hp : mean p ≠ ⊤) {η : ℝ} (hη : 0 < η)
    (N : ℕ) :
    (∑' k : ℕ, entropyTerm (p (k + N)).toReal) ≤
      η * (mean p).toReal + ∑' k : ℕ, Real.exp (-(η * (k + N : ℕ)) - 1) := by
  let moment (k : ℕ) := (p k).toReal * (k : ℝ)
  let ref (k : ℕ) := Real.exp (-(η * k) - 1)
  have hm : HasSum moment (mean p).toReal := mean_hasSum hp
  have hst := (summable_nat_add_iff N).mpr (entropy_summable hp)
  have hmt := (summable_nat_add_iff N).mpr hm.summable
  have hrt := (summable_nat_add_iff N).mpr (summable_reference hη)
  have hcmp := hst.tsum_le_tsum (fun k => ?_) ((hmt.mul_left η).add hrt)
  · rw [(hmt.mul_left η).tsum_add hrt, hmt.tsum_mul_left] at hcmp
    have hmt_le : (∑' k : ℕ, moment (k + N)) ≤ (mean p).toReal := by
      rw [← hm.tsum_eq, ← hm.summable.sum_add_tsum_nat_add N]
      exact le_add_of_nonneg_left (Finset.sum_nonneg (fun _ _ => by dsimp [moment]; positivity))
    exact hcmp.trans (add_le_add (mul_le_mul_of_nonneg_left hmt_le hη.le) le_rfl)
  · have h := entropyTerm_le (η * (k + N : ℕ)) (ENNReal.toReal_nonneg (a := p (k + N)))
    change entropyTerm (p (k + N)).toReal ≤ η * ((p (k + N)).toReal * (k + N : ℕ)) +
      Real.exp (-(η * (k + N : ℕ)) - 1)
    rwa [show η * ((p (k + N)).toReal * (k + N : ℕ)) =
      (η * (k + N : ℕ)) * (p (k + N)).toReal by ring]

private theorem entropyTerm_continuous : Continuous entropyTerm := by
  have heq : entropyTerm = Real.negMulLog := by
    funext x
    simp [entropyTerm, Real.negMulLog_eq_neg]
  rw [heq]
  exact Real.continuous_negMulLog

private theorem entropy_tail_nonneg (p : PMF ℕ) (N : ℕ) :
    0 ≤ ∑' k : ℕ, entropyTerm (p (k + N)).toReal :=
  tsum_nonneg (fun k => entropyTerm_nonneg ENNReal.toReal_nonneg
    (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one (k + N))))

/-- On a common finite first-moment bound, coordinatewise convergence of
slotted probability laws implies convergence of their entropies. -/
theorem entropy_tendsto {p : ℕ → PMF ℕ} {q : PMF ℕ} {M : ℝ}
    (hp : ∀ j, mean (p j) ≠ ⊤) (hq : mean q ≠ ⊤)
    (hMp : ∀ j, (mean (p j)).toReal ≤ M) (hMq : (mean q).toReal ≤ M)
    (h : ∀ k, Tendsto (fun j => (p j k).toReal) atTop (𝓝 (q k).toReal)) :
    Tendsto (fun j => entropy (p j)) atTop (𝓝 (entropy q)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hM : 0 ≤ M := ENNReal.toReal_nonneg.trans hMq
  let η := ε / (4 * (M + 1))
  have hη : 0 < η := by dsimp [η]; positivity
  have hcost : η * M ≤ ε / 4 := by
    calc
      _ ≤ η * (M + 1) := mul_le_mul_of_nonneg_left (by linarith) hη.le
      _ = _ := by dsimp [η]; field_simp [show M + 1 ≠ 0 by linarith]
  let ref (k : ℕ) := Real.exp (-(η * k) - 1)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_sum_nat_add ref) (ε / 4) (by positivity)
  have hRef : (∑' k : ℕ, ref (k + N)) < ε / 4 := by
    have ht := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg (fun _ => Real.exp_nonneg _))] at ht
    exact ht
  have htail (u : PMF ℕ) (hu : mean u ≠ ⊤) (hm : (mean u).toReal ≤ M) :
      (∑' k : ℕ, entropyTerm (u (k + N)).toReal) < ε / 2 := by
    have hb := entropy_tail_le hu hη N
    change _ ≤ η * (mean u).toReal + ∑' k : ℕ, ref (k + N) at hb
    have hc := (mul_le_mul_of_nonneg_left hm hη.le).trans hcost
    linarith
  have hs :
      Tendsto (fun j => ∑ k ∈ Finset.range N, entropyTerm (p j k).toReal) atTop
        (𝓝 (∑ k ∈ Finset.range N, entropyTerm (q k).toReal)) :=
    tendsto_finsetSum _ (fun k _ => (entropyTerm_continuous.tendsto _).comp (h k))
  filter_upwards [(Metric.tendsto_nhds.mp hs) (ε / 2) (by positivity)] with j hj
  rw [Real.dist_eq] at hj ⊢
  have hb₁ := htail (p j) (hp j) (hMp j)
  have hb₂ := htail q hq hMq
  have hn₁ := entropy_tail_nonneg (p j) N
  have hn₂ := entropy_tail_nonneg q N
  have hd (u : PMF ℕ) (hu : mean u ≠ ⊤) :
      entropy u = (∑ k ∈ Finset.range N, entropyTerm (u k).toReal) +
        ∑' k : ℕ, entropyTerm (u (k + N)).toReal :=
    ((entropy_summable hu).sum_add_tsum_nat_add N).symm
  rw [hd (p j) (hp j), hd q hq]
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hj
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

end FifoFeedback
