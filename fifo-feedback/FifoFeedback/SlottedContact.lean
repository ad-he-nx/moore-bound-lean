module

public import FifoFeedback.Harmonic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

@[expose] public section

set_option backward.privateInPublic true


/-!
# Consequences of affine entropy contact in slots

For a positive decreasing service mass, affine cross entropy makes
the adjusted log mass harmonic for the normalized service differences.
-/

namespace FifoFeedback

open scoped BigOperators

noncomputable def logMassCorrection (f : ℕ → ℝ) (κ : ℝ) (w : ℕ) : ℝ :=
  -Real.log (f w) - κ * w

def IsPeriod (h : ℕ → ℝ) (d : ℕ) : Prop :=
  ∀ w, h (w + d) = h w

theorem IsPeriod.add {h : ℕ → ℝ} {d e : ℕ} (hd : IsPeriod h d) (he : IsPeriod h e) :
    IsPeriod h (d + e) := by
  intro w
  rw [← Nat.add_assoc, he, hd]

theorem IsPeriod.sub {h : ℕ → ℝ} {d e : ℕ} (hd : IsPeriod h d) (he : IsPeriod h e)
    (hle : d ≤ e) : IsPeriod h (e - d) := by
  intro w
  have h := hd (w + (e - d))
  rw [Nat.add_assoc, Nat.sub_add_cancel hle, he] at h
  exact h.symm

theorem IsPeriod.mul {h : ℕ → ℝ} {d : ℕ} (hd : IsPeriod h d) (k : ℕ) :
    IsPeriod h (k * d) := by
  induction k with
  | zero => intro w; simp
  | succ k ih => simpa only [Nat.succ_mul] using ih.add hd

private noncomputable def differenceLaw (f : ℕ → ℝ) (j : ℕ) : ℝ :=
  match j with
  | 0 => 0
  | j + 1 => (f j - f (j + 1)) / f 0

private theorem differenceLaw_nonneg {f : ℕ → ℝ} (hf : 0 < f 0) (hm : Antitone f) :
    ∀ j, 0 ≤ differenceLaw f j := by
  intro j
  cases j with
  | zero => rfl
  | succ j => exact div_nonneg (sub_nonneg.mpr (hm (Nat.le_succ j))) hf.le

private theorem differenceLaw_hasSum {f : ℕ → ℝ} (hf : f 0 ≠ 0) (hs : HasSum f 1) :
    HasSum (differenceLaw f) 1 := by
  have htail : HasSum (fun j => f (j + 1)) (1 - f 0) := by
    simpa only [Finset.sum_range_one] using (hasSum_nat_add_iff' 1).mpr hs
  have hd := (hs.sub htail).div_const (f 0)
  rw [sub_sub_cancel, div_self hf] at hd
  apply (hasSum_nat_add_iff' 1).mp
  simpa only [Finset.sum_range_one, differenceLaw, sub_zero] using hd

private theorem affine_hasSum_correction {f : ℕ → ℝ} {A κ m : ℝ}
    (hs : HasSum f 1) (hmean : HasSum (fun i : ℕ => f i * (i : ℝ)) m)
    (hJ : ∀ w : ℕ, HasSum (fun j : ℕ => f j * (-Real.log (f (w + j)))) (A + κ * w))
    (w : ℕ) :
    HasSum (fun j => f j * logMassCorrection f κ (w + j)) (A - κ * m) := by
  have hlin : HasSum (fun j : ℕ => f j * (κ * (w + j : ℕ))) (κ * (w + m)) := by
    have heq : (fun j : ℕ => f j * (κ * (w + j : ℕ))) =
        fun j => (f j * (w : ℝ) + f j * (j : ℝ)) * κ := by
      funext j
      push_cast
      ring
    rw [heq, show κ * ((w : ℝ) + m) = (1 * w + m) * κ by ring]
    exact ((hs.mul_right (w : ℝ)).add hmean).mul_right κ
  have heq : (fun j => f j * logMassCorrection f κ (w + j)) =
      fun j => f j * (-Real.log (f (w + j))) - f j * (κ * (w + j : ℕ)) := by
    funext j
    simp only [logMassCorrection, mul_sub]
  rw [heq, show A - κ * m = A + κ * w - κ * ((w : ℝ) + m) by ring]
  exact (hJ w).sub hlin

private theorem correction_upper {f : ℕ → ℝ} {A κ : ℝ}
    (hf : ∀ i, 0 < f i) (hm : Antitone f) (hs : HasSum f 1)
    (hJ : ∀ w : ℕ, HasSum (fun j : ℕ => f j * (-Real.log (f (w + j)))) (A + κ * w)) :
    ∀ w, logMassCorrection f κ w ≤ A := by
  intro w
  have hc := hs.mul_right (-Real.log (f w))
  have h := hc.summable.tsum_le_tsum (fun j => ?_) (hJ w).summable
  · rw [hc.tsum_eq, (hJ w).tsum_eq, one_mul] at h
    unfold logMassCorrection
    linarith
  · apply mul_le_mul_of_nonneg_left _ (hf j).le
    apply neg_le_neg
    exact Real.log_le_log (hf _) (hm (Nat.le_add_right _ _))

private theorem correction_lower {f : ℕ → ℝ} {A κ m : ℝ}
    (hf : ∀ i, 0 < f i) (hs : HasSum f 1)
    (hc : ∀ w, HasSum (fun j => f j * logMassCorrection f κ (w + j)) (A - κ * m))
    (hup : ∀ w, logMassCorrection f κ w ≤ A) :
    ∀ w, A - κ * m / f 0 ≤ logMassCorrection f κ w := by
  intro w
  let h := logMassCorrection f κ
  let v (j : ℕ) := if j = 0 then f 0 * h w else f j * A
  have htail : HasSum (fun j => f (j + 1)) (1 - f 0) := by
    simpa only [Finset.sum_range_one] using (hasSum_nat_add_iff' 1).mpr hs
  have hv : HasSum v ((1 - f 0) * A + f 0 * h w) := by
    have hvTail : HasSum (fun j => v (j + 1)) ((1 - f 0) * A) := by
      simpa [v] using htail.mul_right A
    simpa [Finset.sum_range_one, v] using (hasSum_nat_add_iff 1).mp hvTail
  have hle := (hc w).summable.tsum_le_tsum (fun j => ?_) hv.summable
  · rw [(hc w).tsum_eq, hv.tsum_eq] at hle
    change A - κ * m / f 0 ≤ h w
    apply (sub_le_iff_le_add).mpr
    have hpos := hf 0
    have hx : (A - h w) * f 0 ≤ κ * m := by nlinarith
    have := (le_div_iff₀ hpos).mpr hx
    linarith
  · by_cases hj : j = 0
    · simp [v, hj, h]
    · change f j * h (w + j) ≤ v j
      rw [show v j = f j * A from if_neg hj]
      exact mul_le_mul_of_nonneg_left (hup _) (hf j).le

private theorem correction_harmonic {f : ℕ → ℝ} {κ B : ℝ}
    (hf : f 0 ≠ 0)
    (hc : ∀ w, HasSum (fun j => f j * logMassCorrection f κ (w + j)) B) :
    ∀ w, average (differenceLaw f) (logMassCorrection f κ) w = logMassCorrection f κ w := by
  intro w
  let h := logMassCorrection f κ
  have htail : HasSum (fun j => f (j + 1) * h (w + (j + 1))) (B - f 0 * h w) := by
    simpa only [Finset.sum_range_one, Nat.add_zero] using (hasSum_nat_add_iff' 1).mpr (hc w)
  have hshift : HasSum (fun j => f j * h (w + (j + 1))) B := by
    rw [show (fun j => f j * h (w + (j + 1))) = (fun j => f j * h (w + 1 + j)) from
      funext (fun j => by rw [show w + (j + 1) = w + 1 + j by omega])]
    exact hc (w + 1)
  have hdiff := (hshift.sub htail).div_const (f 0)
  have hsum : HasSum (fun j => differenceLaw f j * h (w + j)) (h w) := by
    apply (hasSum_nat_add_iff' 1).mp
    rw [Finset.sum_range_one]
    simp only [differenceLaw, zero_mul, add_zero, sub_zero]
    have heq : (fun n => (f n - f (n + 1)) / f 0 * h (w + (n + 1))) =
        fun n => (f n * h (w + (n + 1)) - f (n + 1) * h (w + (n + 1))) / f 0 := by
      funext n
      simp only [div_mul_eq_mul_div, sub_mul]
    rw [heq, show h w = (B - (B - f 0 * h w)) / f 0 by
      rw [sub_sub_cancel, mul_div_cancel_left₀ _ hf]]
    exact hdiff
  exact hsum.tsum_eq

/-- Every strict decrease of the service mass gives a period of its adjusted
logarithm under the affine entropy contact condition. -/
theorem service_drop_is_period {f : ℕ → ℝ} {A κ m : ℝ}
    (hf : ∀ i, 0 < f i) (hm : Antitone f) (hs : HasSum f 1)
    (hmean : HasSum (fun i : ℕ => f i * (i : ℝ)) m)
    (hJ : ∀ w : ℕ, HasSum (fun j : ℕ => f j * (-Real.log (f (w + j)))) (A + κ * w))
    {j : ℕ} (hj : f (j + 1) < f j) :
    IsPeriod (logMassCorrection f κ) (j + 1) := by
  have hc := affine_hasSum_correction hs hmean hJ
  have hup := correction_upper hf hm hs hJ
  have hlo := correction_lower hf hs hc hup
  let C := max |A| |A - κ * m / f 0|
  have hB (w : ℕ) : |logMassCorrection f κ w| ≤ C := by
    apply abs_le.mpr
    constructor
    · have h := (neg_abs_le (A - κ * m / f 0)).trans (hlo w)
      exact (neg_le_neg (le_max_right _ _)).trans h
    · exact (hup w).trans ((le_abs_self A).trans (le_max_left _ _))
  intro w
  exact harmonic_period (differenceLaw_nonneg (hf 0) hm)
    (differenceLaw_hasSum (hf 0).ne' hs) hB
    (correction_harmonic (hf 0).ne' hc)
    (j := j + 1) (div_pos (sub_pos.mpr hj) (hf 0)) w

end FifoFeedback
