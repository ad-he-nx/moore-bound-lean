module

public import FifoFeedback.CountMonotonicity
public import FifoFeedback.EntropyContact
public import FifoFeedback.IdleSupport
public import FifoFeedback.SlottedRigidity

@[expose] public section


/-! # Normalized rigidity from exact blocks and the count balance -/

namespace FifoFeedback

open MeasureTheory
open scoped ENNReal

/-- The analytic rigidity conclusion with the precise queue balance as an
explicit hypothesis. The exact two blocks supply full idle support. -/
theorem geometric_of_countBalance_and_exact_blocks
    (F W : PMF ℕ) (hF : mean F ≠ ⊤) (hf0 : F 0 ≠ 0)
    {m β : ℝ} (hm : 0 < m) (hβ : 0 < β) (hW : mean W ≤ ENNReal.ofReal m)
    (hopt : entropy (additiveOutput W F) = optimalOutputEntropy F m)
    (hline : ∀ x, 0 ≤ x → optimalOutputEntropy F x ≤ optimalOutputEntropy F m + β * (x - m))
    (hL : ∃ L : ℕ, 0 < L ∧ F L ≠ 0)
    {α : PMF (Block 2)} {δ : PMF (Block 1)}
    (hα : Ordered α) (hδ : Ordered δ)
    (hαout : gapOutput F α = iidBlock (additiveOutput W F) 2)
    (hδout : gapOutput F δ = iidBlock (additiveOutput W F) 1)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp1 : p < 1)
    {μ : Measure CountSchedule} [IsProbabilityMeasure μ]
    (hb : CountBalance p μ F (additiveOutput W F))
    (hrem : ∀ t k A, MeasurableSet A → hb.remainder t k A = serviceRemainder μ F t k A) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∀ n : ℕ, (F n).toReal = θ * (1 - θ) ^ n := by
  let Q := additiveOutput W F
  obtain ⟨hmeanW, hQ, hcontact⟩ := optimizer_contact F W hF hf0 hm.le hβ hW hopt hline
  have hWpos : mean W ≠ 0 := by
    intro h
    rw [h, ENNReal.toReal_zero] at hmeanW
    exact hm.ne' hmeanW.symm
  obtain ⟨r, hr, hrT, -, htilt⟩ := countBalance_tilt hb hp0 hp1 hL (hQ 1)
  have hmono := countBalance_antitone hb hrem hp0 hp1 hL (hQ 1)
  have hf (j : ℕ) : F j ≠ 0 := by
    intro h
    exact hQ j (by rw [htilt, h, mul_zero])
  have hfull := idle_full_support_of_two_blocks F W hf hWpos hα hδ hαout hδout
  have hreal (j : ℕ) : 0 < (F j).toReal := ENNReal.toReal_pos (hf j) (F.apply_ne_top j)
  have hp : 0 < p.toReal :=
    ENNReal.toReal_pos hp0 (ne_of_lt (hp1.trans ENNReal.one_lt_top))
  have hr' : 1 < r.toReal := by
    simpa using (ENNReal.toReal_strict_mono hrT hr)
  have hr0 : 0 < r.toReal := zero_lt_one.trans hr'
  have ht (j : ℕ) : (Q j).toReal = p.toReal * r.toReal ^ j * (F j).toReal := by
    change ((additiveOutput W F) j).toReal = _
    rw [htilt, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow]
  let mF := (mean F).toReal
  let A := optimalOutputEntropy F m - β * m + Real.log p.toReal + mF * Real.log r.toReal
  apply geometric_of_affine_contact_and_tilt W F (A := A)
    (κ := β + Real.log r.toReal) (m := mF) hp hr' hreal
    (fun _ _ h => ENNReal.toReal_mono (F.apply_ne_top _) (hmono h)) (mean_hasSum hF) _ ht
  intro w
  have hfin := (shift_divergence_le_of_support F W hF hm.le hW hopt hline w).2
  have hcross := shifted_cross_hasSum hF hQ w (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hfin)
  rw [hcontact w (hfull w)] at hcross
  have hsum := (hcross.add ((pmf_real_hasSum F).mul_right (Real.log p.toReal +
      (w : ℝ) * Real.log r.toReal))).add ((mean_hasSum hF).mul_right (Real.log r.toReal))
  have hterm (j : ℕ) :
      (F j).toReal * -Real.log (Q (w + j)).toReal +
        (F j).toReal * (Real.log p.toReal + (w : ℝ) * Real.log r.toReal) +
        (F j).toReal * (j : ℝ) * Real.log r.toReal =
      (F j).toReal * -Real.log (F (w + j)).toReal := by
    rw [ht, Real.log_mul (mul_ne_zero hp.ne' (pow_ne_zero _ hr0.ne')) (hreal _).ne',
      Real.log_mul hp.ne' (pow_ne_zero _ hr0.ne'), Real.log_pow, Nat.cast_add]
    ring
  have he : (fun j : ℕ =>
      (F j).toReal * -Real.log (Q (w + j)).toReal +
        (F j).toReal * (Real.log p.toReal + (w : ℝ) * Real.log r.toReal) +
        ((F j).toReal * (j : ℝ)) * Real.log r.toReal) =
      fun j => (F j).toReal * -Real.log (F (w + j)).toReal := funext hterm
  change HasSum _ _ at hsum
  rw [he] at hsum
  convert hsum using 1
  dsimp [A, mF]
  ring

end FifoFeedback
