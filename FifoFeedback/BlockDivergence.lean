module

public import FifoFeedback.BlockClosure
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section


/-!
# Vanishing block divergence implies exact realization

The divergence is expressed as the sum of nonnegative contributions
`x * log (x / y) + y - x`. This agrees with relative entropy for
probability masses, with the usual convention at zero target mass.
-/

namespace FifoFeedback

open Filter
open scoped ENNReal Topology

theorem hellinger_le_massDivergence {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    (Real.sqrt x - Real.sqrt y) ^ 2 ≤ x * Real.log (x / y) + y - x := by
  by_cases hx0 : x = 0
  · subst x
    simp [Real.sq_sqrt hy.le]
  have hxp : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.2 hxp
  have hsy : 0 < Real.sqrt y := Real.sqrt_pos.2 hy
  have hlog := Real.log_le_sub_one_of_pos (div_pos hsy hsx)
  have hlog' : Real.sqrt x * Real.log (Real.sqrt y / Real.sqrt x) ≤
      Real.sqrt y - Real.sqrt x := by
    calc
      _ ≤ Real.sqrt x * (Real.sqrt y / Real.sqrt x - 1) :=
        mul_le_mul_of_nonneg_left hlog hsx.le
      _ = _ := by field_simp
  have hscaled := mul_le_mul_of_nonneg_left hlog' (show 0 ≤ 2 * Real.sqrt x by positivity)
  have hlogeq : Real.log (x / y) = -2 * Real.log (Real.sqrt y / Real.sqrt x) := by
    rw [Real.log_div hx0 hy.ne', Real.log_div hsy.ne' hsx.ne',
      Real.log_sqrt hy.le, Real.log_sqrt hx]
    ring
  rw [hlogeq]
  nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy.le]

private theorem sq_div_four_le_hellinger {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hx1 : x ≤ 1) (hy1 : y ≤ 1) :
    (x - y) ^ 2 / 4 ≤ (Real.sqrt x - Real.sqrt y) ^ 2 := by
  have hsum : 0 ≤ Real.sqrt x + Real.sqrt y := by positivity
  have hsum₂ : Real.sqrt x + Real.sqrt y ≤ 2 := by
    have hx' := Real.sqrt_le_sqrt hx1
    have hy' := Real.sqrt_le_sqrt hy1
    simp only [Real.sqrt_one] at hx' hy'
    linarith
  have hprod : x - y = (Real.sqrt x - Real.sqrt y) * (Real.sqrt x + Real.sqrt y) := by
    nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy]
  rw [hprod, mul_pow]
  have hpow := pow_le_pow_left₀ hsum hsum₂ 2
  nlinarith [mul_le_mul_of_nonneg_left hpow (sq_nonneg (Real.sqrt x - Real.sqrt y))]

noncomputable def massDivergence (x y : ℝ≥0∞) : ℝ≥0∞ :=
  if y = 0 then
    if x = 0 then 0 else ⊤
  else
    ENNReal.ofReal (x.toReal * Real.log (x.toReal / y.toReal) + y.toReal - x.toReal)

noncomputable def blockDivergence {α : Type*} (P Q : PMF α) : ℝ≥0∞ :=
  ∑' x, massDivergence (P x) (Q x)

theorem support_of_finite_divergence {α : Type*} {P Q : PMF α}
    (h : blockDivergence P Q ≠ ⊤) {x : α} (hp : P x ≠ 0) : Q x ≠ 0 := by
  intro hq
  have he : massDivergence (P x) (Q x) = ⊤ := by simp [massDivergence, hp, hq]
  exact h (ENNReal.tsum_eq_top_of_eq_top ⟨x, he⟩)

theorem coordinate_sq_le_blockDivergence {α : Type*} (P Q : PMF α) (x : α) :
    ENNReal.ofReal (((P x).toReal - (Q x).toReal) ^ 2 / 4) ≤ blockDivergence P Q := by
  calc
    _ ≤ massDivergence (P x) (Q x) := by
      by_cases hq : Q x = 0
      · by_cases hp : P x = 0 <;> simp [massDivergence, hq, hp]
      · rw [massDivergence, if_neg hq]
        apply ENNReal.ofReal_le_ofReal
        refine (sq_div_four_le_hellinger ENNReal.toReal_nonneg ENNReal.toReal_nonneg ?_ ?_).trans
          (hellinger_le_massDivergence ENNReal.toReal_nonneg
            (ENNReal.toReal_pos hq (Q.apply_ne_top x)))
        · simpa using ENNReal.toReal_mono ENNReal.one_ne_top (P.coe_le_one x)
        · simpa using ENNReal.toReal_mono ENNReal.one_ne_top (Q.coe_le_one x)
    _ ≤ _ := by unfold blockDivergence; exact ENNReal.le_tsum (f := fun a => massDivergence (P a) (Q a)) x

theorem pmf_coordinate_tendsto_of_blockDivergence {α : Type*} {P : ℕ → PMF α} {Q : PMF α}
    (h : Tendsto (fun j => blockDivergence (P j) Q) atTop (𝓝 0)) (x : α) :
    Tendsto (fun j => (P j x).toReal) atTop (𝓝 (Q x).toReal) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hp : (0 : ℝ≥0∞) < ENNReal.ofReal (ε ^ 2 / 8) :=
    ENNReal.ofReal_pos.mpr (by positivity)
  filter_upwards [(ENNReal.tendsto_nhds_zero.mp h) _ hp] with j hj
  rw [Real.dist_eq]
  have hsm : ENNReal.ofReal (ε ^ 2 / 8) < ENNReal.ofReal (ε ^ 2 / 4) := by
    apply (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < ε ^ 2 / 4)).mpr
    nlinarith
  have hlt := ((coordinate_sq_le_blockDivergence (P j) Q x).trans hj).trans_lt hsm
  have hr := (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < ε ^ 2 / 4)).mp hlt
  rw [← sq_abs ((P j x).toReal - (Q x).toReal)] at hr
  by_contra! hge
  have hsq := pow_le_pow_left₀ hε.le hge 2
  linarith

theorem exists_blockOutput_of_vanishing_divergence {n : ℕ} {p : PMF ℕ} (h₀ : p 0 ≠ 0)
    {α : ℕ → PMF (Block n)} (hα : ∀ j, Ordered (α j)) {q : PMF (Block n)}
    (h : Tendsto (fun j => blockDivergence (blockOutput p (α j)) q) atTop (𝓝 0)) :
    ∃ β : PMF (Block n), Ordered β ∧ blockOutput p β = q :=
  exists_blockOutput_of_tendsto h₀ hα (pmf_coordinate_tendsto_of_blockDivergence h)

end FifoFeedback
