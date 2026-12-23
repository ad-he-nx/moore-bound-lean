module

public import FifoFeedback.UniformMessages

public import FifoFeedback.CausalInformation
public import FifoFeedback.Support

@[expose] public section

set_option backward.privateInPublic true


/-! # A finite-block converse for slotted FIFO codes -/

namespace FifoFeedback

open Filter
open scoped ENNReal BigOperators Topology

namespace Code

noncomputable def outputLaw {n M : ℕ} (c : Code n M) (p : PMF ℕ) : PMF (Block n) :=
  (c.jointDepartureLaw p n).map Prod.snd

noncomputable def messageInformation {n M : ℕ} (c : Code n M) (p : PMF ℕ) : ℝ≥0∞ :=
  blockDivergence (c.jointDepartureLaw p n)
    (productLaw (FifoFeedback.uniformMessages (Fin (M + 1))) (c.outputLaw p))

theorem information_add_output_deficit {n M : ℕ} (c : Code n M) (p q : PMF ℕ) :
    c.messageInformation p + blockDivergence (c.outputLaw p) (referenceDepartures q n) =
      blockDivergence (c.jointDepartureLaw p n) (referenceLaw M n q) := by
  rw [referenceLaw_product]
  have h := blockDivergence_information_deficit (c.jointDepartureLaw p n) (referenceDepartures q n)
  rw [c.jointDepartureLaw_fst p n] at h
  exact h.symm

private def success {n M : ℕ} (c : Code n M) (x : History M n) : Bool :=
  decide (x.1 = c.decode x.2)

theorem jointDepartureLaw_from_outcome {n M : ℕ} (c : Code n M) (p : PMF ℕ) :
    c.jointDepartureLaw p n = (c.outcomeLaw p).map (fun x => (x.1, x.2.2)) := by
  simp only [jointDepartureLaw, outcomeLaw, PMF.map_bind, PMF.map_comp, Function.comp_def, outputs]

theorem outputLaw_eq_departureLaw {n M : ℕ} (c : Code n M) (p : PMF ℕ) :
    c.outputLaw p = c.departureLaw p := by
  rw [outputLaw, jointDepartureLaw_from_outcome, PMF.map_comp]
  rfl

private theorem error_eq_failure {n M : ℕ} (c : Code n M) (p : PMF ℕ) :
    c.error p = ((c.jointDepartureLaw p n).map c.success) false := by
  classical
  rw [jointDepartureLaw_from_outcome, PMF.map_comp, PMF.map_apply, error]
  apply tsum_congr
  intro x
  by_cases h : c.decode x.2.2 = x.1
  · simp [success, h]
  · have hn : x.1 ≠ c.decode x.2.2 := Ne.symm h
    simp [success, h, hn]

theorem error_ne_top {n M : ℕ} (c : Code n M) (p : PMF ℕ) : c.error p ≠ ⊤ := by
  rw [error_eq_failure]
  exact PMF.apply_ne_top _ _

theorem error_le_one {n M : ℕ} (c : Code n M) (p : PMF ℕ) : c.error p ≤ 1 := by
  rw [error_eq_failure]
  exact PMF.coe_le_one _ _

private theorem success_toReal {n M : ℕ} (c : Code n M) (p : PMF ℕ) :
    (((c.jointDepartureLaw p n).map c.success) true).toReal = 1 - (c.error p).toReal := by
  let z := (c.jointDepartureLaw p n).map c.success
  have h : z true + z false = 1 := by
    simpa [tsum_fintype, Fintype.sum_bool] using z.tsum_coe
  have hr := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_add (z.apply_ne_top _) (z.apply_ne_top _), ENNReal.toReal_one] at hr
  rw [error_eq_failure]
  change (z true).toReal = 1 - (z false).toReal
  linarith

private theorem independent_success {n M : ℕ} (c : Code n M) (q : PMF (Block n)) :
    ((productLaw (FifoFeedback.uniformMessages (Fin (M + 1))) q).map c.success) true =
      ((M + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  classical
  rw [PMF.map_apply, ENNReal.tsum_prod', ENNReal.tsum_comm]
  have hsum (d : Block n) :
      (∑' u : Fin (M + 1),
        @ite ℝ≥0∞ (true = c.success (u, d)) (Classical.propDecidable _)
          (productLaw (FifoFeedback.uniformMessages _) q (u, d)) 0) =
        ((M + 1 : ℕ) : ℝ≥0∞)⁻¹ * q d := by
    rw [tsum_eq_single (c.decode d)]
    · simp [success, productLaw_apply]
    · intro u hu
      simp [success, hu]
  calc
    _ = ∑' d, ((M + 1 : ℕ) : ℝ≥0∞)⁻¹ * q d := tsum_congr hsum
    _ = _ := by rw [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]

/-- A one-event form of Fano's inequality, with a constant two-nat
remainder. The reference probability of correct decoding is 1/M. -/
theorem weak_fano {n M : ℕ} (c : Code n M) (p : PMF ℕ) :
    ENNReal.ofReal ((1 - (c.error p).toReal) * Real.log ((M + 1 : ℕ) : ℝ) - 2) ≤
      c.messageInformation p := by
  let P := (c.jointDepartureLaw p n).map c.success
  let Q := (productLaw (FifoFeedback.uniformMessages (Fin (M + 1))) (c.outputLaw p)).map c.success
  have hq : Q true = ((M + 1 : ℕ) : ℝ≥0∞)⁻¹ := independent_success c (c.outputLaw p)
  have hq0 : Q true ≠ 0 := by rw [hq]; simp
  have hqp := ENNReal.toReal_pos hq0 (Q.apply_ne_top true)
  have hqlog : Real.log (Q true).toReal = -Real.log ((M + 1 : ℕ) : ℝ) := by
    rw [hq, ENNReal.toReal_inv, ENNReal.toReal_natCast, Real.log_inv]
  have hx : (P true).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top (P.coe_le_one true)
  have hent : -(P true).toReal * Real.log (P true).toReal ≤ 1 := by
    have h := entropyTerm_le 0 (ENNReal.toReal_nonneg (a := P true))
    have h' : Real.exp (-(0 : ℝ) - 1) ≤ 1 := by
      rw [← Real.exp_zero, Real.exp_le_exp]
      norm_num
    unfold entropyTerm at h
    linarith
  calc
    _ ≤ massDivergence (P true) (Q true) := by
      rw [massDivergence, if_neg hq0, real_log_term ENNReal.toReal_nonneg hqp, hqlog,
        ← success_toReal c p]
      apply ENNReal.ofReal_le_ofReal
      have hy : 0 ≤ (Q true).toReal := ENNReal.toReal_nonneg
      linarith
    _ ≤ blockDivergence P Q := ENNReal.le_tsum (f := fun b => massDivergence (P b) (Q b)) true
    _ ≤ _ := blockDivergence_map_le _ _ _

/-- The entropy supporting line bounds information and output deficit for
each finite causal code under its stated expected time budget. -/
theorem information_deficit_bound {n M : ℕ} (c : Code n M) (p w : PMF ℕ)
    (hp : mean p ≠ ⊤) {m β T : ℝ} (hm : 0 ≤ m) (hβ : 0 ≤ β) (hT0 : 0 ≤ T)
    (hw : mean w ≤ ENNReal.ofReal m)
    (hopt : entropy (additiveOutput w p) = optimalOutputEntropy p m)
    (hline : ∀ x, 0 ≤ x → optimalOutputEntropy p x ≤ optimalOutputEntropy p m + β * (x - m))
    (hT : c.expectedTime p ≤ ENNReal.ofReal T) :
    c.messageInformation p + blockDivergence (c.outputLaw p) (referenceDepartures (additiveOutput w p) n) ≤
      ENNReal.ofReal ((n : ℝ) * (optimalOutputEntropy p m - entropy p) +
        β * (T - (n : ℝ) * (m + (mean p).toReal))) := by
  let q := additiveOutput w p
  let a := optimalOutputEntropy p m - entropy p - β * m
  have hbound (k : ℕ) : 0 ≤ a + β * k ∧
      blockDivergence (shiftLaw p k) q ≤ ENNReal.ofReal (a + β * k) := by
    have h := shift_divergence_le_of_support p w hp hm hw hopt hline k
    have he : optimalOutputEntropy p m - entropy p + β * ((k : ℝ) - m) = a + β * k := by
      dsimp [a]
      ring
    simpa only [q, he] using h
  have ha : 0 ≤ a := by simpa using (hbound 0).1
  let I := ∑ j ∈ Finset.range n, c.expectedIdle p j
  have hcost : I + n * mean p ≤ ENNReal.ofReal T := by
    rw [← c.expectedLast_eq_sum p n, c.expectedLast_eq_time]
    exact hT
  have hIfin : I ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_self_add.trans hcost)
  have hcast := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcost
  rw [ENNReal.toReal_add hIfin (ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) hp),
    ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hT0] at hcast
  rw [information_add_output_deficit]
  refine (departureDivergence_le c p q ha hβ (fun k => (hbound k).2) n).trans ?_
  change n * ENNReal.ofReal a + ENNReal.ofReal β * I ≤ _
  rw [← ENNReal.ofReal_toReal hIfin, ← ENNReal.ofReal_mul hβ,
    ← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul (Nat.cast_nonneg n),
    ← ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg n) ha) (mul_nonneg hβ ENNReal.toReal_nonneg)]
  apply ENNReal.ofReal_le_ofReal
  have h := mul_le_mul_of_nonneg_left (show I.toReal ≤ T - (n : ℝ) * (mean p).toReal by linarith) hβ
  dsimp [a]
  linarith

end Code

end FifoFeedback
