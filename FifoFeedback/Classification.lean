module

public import FifoFeedback.ExactBlockCoding
public import FifoFeedback.OperationalRate
public import FifoFeedback.ExactBlocks
public import FifoFeedback.ExactRigidity

@[expose] public section


/-! # Fixed-rate operational implication for slotted service -/

namespace FifoFeedback

open scoped ENNReal

theorem deterministic_or_geometric_of_capacityAt_eq (p : PMF ℕ) (hp0 : p 0 = 0)
    (hp : mean p ≠ ⊤) {rate : ℝ} (hr : interior p rate)
    (heq : capacityAt p .none rate = capacityAt p .full rate) :
    DeterministicService p ∨ ShiftedGeometricService p := by
  let m := 1 / rate - (mean p).toReal
  have hm : 0 < m := by
    apply sub_pos.mpr
    apply (lt_div_iff₀ hr.1).mpr
    simpa only [mul_comm] using hr.2
  have hbudget : m + (mean p).toReal = 1 / rate := by dsimp [m]; ring
  obtain ⟨W, hW, hopt⟩ := optimalOutputEntropy_attained p hp hm.le
  obtain ⟨β, hβ, hline⟩ := optimalOutputEntropy_supporting_slope p hp hm
  have hU : 0 < optimalOutputEntropy p m - entropy p := by
    have h := (shift_divergence_le_of_support p W hp hm.le hW hopt hline 0).1
    simp only [Nat.cast_zero, zero_sub] at h
    nlinarith [mul_pos hβ hm]
  have hex := exact_blocks_of_capacityAt_eq_upper p W hp hm hr.1 hβ.le hbudget
    hW hopt hline hU (heq.trans (capacityAt_full_eq_variational p hp hp0 hm hr.1 hbudget))
  exact deterministic_or_geometric_of_normalized_exact_blocks p W hp0 hp hm hβ hW hopt hline hex

/-- The fixed-rate slotted classification of Theorem 1.1. -/
theorem slottedFixedRateClassification : SlottedFixedRateClassification := by
  intro p rate hp0 hp hr
  refine ⟨deterministic_or_geometric_of_capacityAt_eq p hp0 hp hr, ?_⟩
  intro hmem
  let m := 1 / rate - (mean p).toReal
  have hm : 0 < m := by
    apply sub_pos.mpr
    apply (lt_div_iff₀ hr.1).mpr
    simpa only [mul_comm] using hr.2
  have hbudget : m + (mean p).toReal = 1 / rate := by dsimp [m]; ring
  rw [capacityAt_none_eq_variational_of_memoryless p hp0 hp hmem hm hr.1 hbudget,
    capacityAt_full_eq_variational p hp hp0 hm hr.1 hbudget]

/-- The slotted classification after independent rate optimization. -/
theorem slottedOptimizedClassification : SlottedOptimizedClassification := by
  intro p hp0 hp
  obtain ⟨m, β, hm, hβ, hcap, hvalue, hline⟩ := capacity_full_eq_at_maximizing_budget p hp0 hp
  constructor
  · intro heq
    obtain ⟨W, hW, hopt⟩ := optimalOutputEntropy_attained p hp hm.le
    have hblocks := exact_blocks_of_capacity_eq_upper p W hp hm hβ hW hopt hline hvalue
      (heq.trans hcap)
    exact deterministic_or_geometric_of_normalized_exact_blocks p W hp0 hp hm hβ hW hopt hline hblocks
  · intro hmem
    apply le_antisymm (capacity_le_full _ _)
    let b := m + (mean p).toReal
    have hb : 0 < b := add_pos_of_pos_of_nonneg hm ENNReal.toReal_nonneg
    let rate := 1 / b
    have hr : 0 < rate := one_div_pos.mpr hb
    have hbudget : m + (mean p).toReal = 1 / rate := by
      change b = 1 / (1 / b)
      simp
    have hc := capacityAt_none_eq_variational_of_memoryless p hp0 hp hmem hm hr hbudget
    rw [hvalue, show rate * (β * (m + (mean p).toReal)) = β by
      change (1 / b) * (β * b) = β
      rw [mul_comm β b, ← mul_assoc, one_div, inv_mul_cancel₀ hb.ne', one_mul]] at hc
    rw [hcap, ← hc]
    exact capacityAt_le_capacity p .none hr

theorem capacityAt_lt_full_of_other_service (p : PMF ℕ) (hp0 : p 0 = 0) (hp : mean p ≠ ⊤)
    {rate : ℝ} (hr : interior p rate)
    (hother : ¬ (DeterministicService p ∨ ShiftedGeometricService p)) :
    capacityAt p .none rate < capacityAt p .full rate :=
  lt_of_le_of_ne (capacityAt_le_full _ _ _) fun heq =>
    hother ((slottedFixedRateClassification p rate hp0 hp hr).mp heq)

theorem capacity_lt_full_of_other_service (p : PMF ℕ) (hp0 : p 0 = 0) (hp : mean p ≠ ⊤)
    (hother : ¬ (DeterministicService p ∨ ShiftedGeometricService p)) :
    capacity p .none < capacity p .full :=
  lt_of_le_of_ne (capacity_le_full _ _) fun heq =>
    hother ((slottedOptimizedClassification p hp0 hp).mp heq)

end FifoFeedback
