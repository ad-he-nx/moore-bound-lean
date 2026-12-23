module

public import FifoFeedback.AdditiveOutput
public import FifoFeedback.Entropy

@[expose] public section


/-! # Mixtures of idle-time laws -/

namespace FifoFeedback

open scoped ENNReal

noncomputable def mixLaw {X : Type*} (p q : PMF X) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) : PMF X :=
  ⟨fun x => ENNReal.ofReal a * p x + ENNReal.ofReal b * q x,
    ENNReal.summable.hasSum_iff.mpr (by
      rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left,
        PMF.tsum_coe, PMF.tsum_coe, mul_one, mul_one, ← ENNReal.ofReal_add ha hb,
        hab, ENNReal.ofReal_one])⟩

@[simp] theorem mixLaw_apply {X : Type*} (p q : PMF X) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (x : X) :
    mixLaw p q ha hb hab x = ENNReal.ofReal a * p x + ENNReal.ofReal b * q x := rfl

theorem mixLaw_toReal {X : Type*} (p q : PMF X) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (x : X) :
    (mixLaw p q ha hb hab x).toReal = a * (p x).toReal + b * (q x).toReal := by
  rw [mixLaw_apply, ENNReal.toReal_add
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (p.apply_ne_top x))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (q.apply_ne_top x)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]

theorem mean_mixLaw (p q : PMF ℕ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    mean (mixLaw p q ha hb hab) = ENNReal.ofReal a * mean p + ENNReal.ofReal b * mean q := by
  simp_rw [mean, mixLaw_apply, add_mul, mul_assoc, ENNReal.tsum_add, ENNReal.tsum_mul_left]

theorem additiveOutput_mixLaw (p q s : PMF ℕ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    additiveOutput (mixLaw p q ha hb hab) s =
      mixLaw (additiveOutput p s) (additiveOutput q s) ha hb hab := by
  ext k
  simp_rw [additiveOutput, PMF.bind_apply, mixLaw_apply, add_mul, mul_assoc,
    ENNReal.tsum_add, ENNReal.tsum_mul_left]
  simp_rw [PMF.bind_apply]

theorem entropy_mixLaw_ge {p q : PMF ℕ} (hp : mean p ≠ ⊤) (hq : mean q ≠ ⊤)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a * entropy p + b * entropy q ≤ entropy (mixLaw p q ha hb hab) := by
  let w := mixLaw p q ha hb hab
  have hw : mean w ≠ ⊤ := by
    rw [mean_mixLaw]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hp,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hq⟩
  have hsp := (entropy_summable hp).mul_left a
  have hsq := (entropy_summable hq).mul_left b
  have h := (hsp.add hsq).tsum_le_tsum (fun k => ?_) (entropy_summable hw)
  · rw [hsp.tsum_add hsq, (entropy_summable hp).tsum_mul_left,
      (entropy_summable hq).tsum_mul_left] at h
    exact h
  · have hpoint := Real.concaveOn_negMulLog.2
      (x := (p k).toReal) (y := (q k).toReal) ENNReal.toReal_nonneg ENNReal.toReal_nonneg ha hb hab
    simpa only [w, entropyTerm, Real.negMulLog_eq_neg, neg_mul, mixLaw_toReal,
      smul_eq_mul] using hpoint

end FifoFeedback
