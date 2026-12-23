module

public import GraybillDeal.NormalBridge
public import GraybillDeal.SizeTwoDomination

@[expose] public section

set_option backward.isDefEq.respectTransparency false


/-! # The all-design Graybill–Deal theorem -/

open MeasureTheory Set
open scoped Classical

namespace GraybillDeal
noncomputable section

/-- The preprint's estimator. The correction and step depend only on the sample sizes. -/
def improvedEstimator (m n : ℕ) : Samples m n → ℝ :=
  let p : ℝ := (m-1 : ℕ)
  let q : ℝ := (n-1 : ℕ)
  if 3 ≤ m ∧ 3 ≤ n then estimator (correctionA p q) (uniformStep p q)
  else estimator (sizeTwoCorrection p q) (sizeTwoStep p q)

/-- The estimator in (B.1), with the constants of Section 6.2, in the raw normal experiment. -/
theorem sizeTwo_estimator_dominates {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    let p : ℝ := (m-1 : ℕ)
    let q : ℝ := (n-1 : ℕ)
    DominatesGraybillDeal (estimator (m := m) (n := n) (sizeTwoCorrection p q) (sizeTwoStep p q)) := by
  let p : ℝ := (m-1 : ℕ)
  let q : ℝ := (n-1 : ℕ)
  have hp : 1 ≤ p := by
    unfold p
    exact_mod_cast (show 1 ≤ m-1 by omega)
  have hq : 1 ≤ q := by
    unfold q
    exact_mod_cast (show 1 ≤ n-1 by omega)
  have hK := add_pos (C_pos hp hq)
    (sizeTwoMix_pos (zero_lt_one.trans_le hp) (zero_lt_one.trans_le hq))
  exact estimator_dominates_of_normalized hm hn (measurable_sizeTwoCorrection p q)
    (sizeTwoCorrection_degreeZero p q) hK.le (abs_sizeTwoCorrection_le hp hq)
    (sizeTwoStep_weight hp hq) (fun _ hw => sizeTwo_normalized_improvement hp hq hw.1 hw.2)

/-- The explicit estimator satisfies all conclusions of Theorem 1 for every design. -/
theorem improvedEstimator_dominates {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    DominatesGraybillDeal (improvedEstimator m n) := by
  unfold improvedEstimator
  split_ifs with h
  · exact regular_estimator_dominates h.1 h.2
  · exact sizeTwo_estimator_dominates hm hn

/-- Theorem 1 of the preprint, including all designs with a size-two sample. -/
theorem graybillDeal_inadmissible : DominationClaim := by
  intro m n hm hn
  exact ⟨improvedEstimator m n, improvedEstimator_dominates hm hn⟩

end
end GraybillDeal
