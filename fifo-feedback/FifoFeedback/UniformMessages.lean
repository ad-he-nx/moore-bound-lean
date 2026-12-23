module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions

@[expose] public section

namespace FifoFeedback

open scoped ENNReal

/-- Each of the finitely many messages has probability one over the alphabet size. -/
noncomputable def uniformMessages (α : Type) [Fintype α] [Nonempty α] : PMF α :=
  PMF.ofFintype (fun _ => (Fintype.card α : ℝ≥0∞)⁻¹) (by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by exact_mod_cast Fintype.card_ne_zero) (by simp))

@[simp] theorem uniformMessages_apply {α : Type} [Fintype α] [Nonempty α] (a : α) :
    uniformMessages α a = (Fintype.card α : ℝ≥0∞)⁻¹ := rfl

end FifoFeedback

