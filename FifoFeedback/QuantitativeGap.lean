module

public import FifoFeedback.BlockExtraction

@[expose] public section


/-! # A finite obstruction to product-block realization -/

namespace FifoFeedback

open Filter
open scoped ENNReal Topology

theorem positive_divergence_of_unrealizable_block {k : ℕ} {p q : PMF ℕ} (hp0 : p 0 ≠ 0)
    (h : ¬ ∃ α : PMF (Block k), Ordered α ∧ gapOutput p α = iidBlock q k) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ α : PMF (Block k), Ordered α →
      δ ≤ blockDivergence (gapOutput p α) (iidBlock q k) := by
  by_contra! hn
  have hv (j : ℕ) : 0 < ENNReal.ofReal (1 / ((j : ℝ) + 1)) := by positivity
  choose α hα hsmall using fun j => hn _ (hv j)
  have ht : Tendsto (fun j : ℕ => ENNReal.ofReal (1 / ((j : ℝ) + 1))) atTop (𝓝 0) := by
    have hl := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 1)
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp hl
  exact h (exists_gapOutput_of_vanishing_divergence hp0 hα
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => zero_le)
      (fun j => (hsmall j).le)))

theorem linear_divergence_of_unrealizable_block {k : ℕ} {p q : PMF ℕ} (hp0 : p 0 ≠ 0)
    (h : ¬ ∃ α : PMF (Block k), Ordered α ∧ gapOutput p α = iidBlock q k) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ (r : ℕ) (α : PMF (Block (r * k))), Ordered α →
      (r : ℝ≥0∞) * δ ≤ blockDivergence (gapOutput p α) (iidBlock q (r * k)) := by
  obtain ⟨δ, hδ, hbound⟩ := positive_divergence_of_unrealizable_block hp0 h
  refine ⟨δ, hδ, fun r α hα => le_of_not_gt ?_⟩
  intro hsmall
  obtain ⟨β, hβ, hD⟩ := exists_small_divergence_block p q r hα hsmall
  exact (not_le_of_gt hD) (hbound β hβ)

end FifoFeedback
