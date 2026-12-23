module

public import FifoFeedback.Queue
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Pi.Interval
public import Mathlib.Data.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section


/-!
# The slotted finite-block inverse

The finite sum is over every arrival vector dominated by the proposed
departure vector. Each omitted vector has zero transition weight. The
signed weights may in particular be differences of probability masses.
-/

namespace FifoFeedback

open scoped BigOperators

abbrev Block (n : ℕ) := Fin n → ℕ

/-- Extend a finite vector by zeros. Only the prefix is used by a queue block. -/
def extendBlock {n : ℕ} (a : Block n) (i : ℕ) : ℕ :=
  if hi : i < n then a ⟨i, hi⟩ else 0

@[simp] theorem extendBlock_apply {n : ℕ} (a : Block n) (i : Fin n) :
    extendBlock a i = a i := by simp [extendBlock, i.isLt]

def departureBlock {n : ℕ} (a s : Block n) : Block n :=
  fun i => departure (extendBlock a) (extendBlock s) (i.val + 1)

/-- Departure time immediately preceding the indexed packet. -/
def previous {n : ℕ} (d : Block n) (i : Fin n) : ℕ :=
  if hi : 0 < i.val then d ⟨i.val - 1, by omega⟩ else 0

theorem previous_le_self {n : ℕ} {d : Block n} (hd : Monotone d) (i : Fin n) :
    previous d i ≤ d i := by
  unfold previous
  split
  · exact hd (show i.val - 1 ≤ i.val by omega)
  · omega

@[simp] theorem previous_departureBlock {n : ℕ} (a s : Block n) (i : Fin n) :
    previous (departureBlock a s) i = departure (extendBlock a) (extendBlock s) i := by
  unfold previous
  split
  · unfold departureBlock
    congr 1
    change i.val - 1 + 1 = i.val
    omega
  · have hz : i.val = 0 := by omega
    simp [hz]

theorem departureBlock_recurrence {n : ℕ} (a s : Block n) (i : Fin n) :
    departureBlock a s i = max (a i) (previous (departureBlock a s) i) + s i := by
  rw [previous_departureBlock]
  change departure (extendBlock a) (extendBlock s) (i.val + 1) = _
  rw [departure_succ, extendBlock_apply, extendBlock_apply]

theorem departureBlock_mono {n : ℕ} (a s : Block n) : Monotone (departureBlock a s) := by
  intro i j hij
  apply departure_mono
  exact Nat.add_le_add_right hij _

theorem eq_departureBlock_of_recurrence {n : ℕ} {a s d : Block n}
    (h : ∀ i, d i = max (a i) (previous d i) + s i) :
    d = departureBlock a s := by
  funext i
  have H (k : ℕ) : ∀ (j : Fin n), j.val = k → d j = departureBlock a s j := by
    induction k with
    | zero =>
      intro j hj
      rw [h j, departureBlock_recurrence]
      simp [previous, hj]
    | succ k ih =>
      intro j hj
      rw [h j, departureBlock_recurrence]
      have hp : 0 < j.val := by omega
      simpa only [previous, dif_pos hp] using
        congrArg (fun u => max (a j) u + s j)
          (ih ⟨j.val - 1, by omega⟩ (show j.val - 1 = k by omega))
  exact H i.val i rfl

def serviceVector {n : ℕ} (a d : Block n) : Block n :=
  fun i => d i - max (a i) (previous d i)

theorem departureBlock_eq_iff {n : ℕ} {a s d : Block n} :
    departureBlock a s = d ↔
      (∀ i, max (a i) (previous d i) ≤ d i) ∧ s = serviceVector a d := by
  constructor
  · rintro rfl
    refine ⟨fun i => ?_, ?_⟩
    · rw [departureBlock_recurrence]
      exact Nat.le_add_right _ _
    · funext i
      simp [serviceVector, departureBlock_recurrence a s i]
  · rintro ⟨h, rfl⟩
    symm
    apply eq_departureBlock_of_recurrence
    intro i
    exact (Nat.add_sub_of_le (h i)).symm

noncomputable def transition {n : ℕ} (f : ℕ → ℝ) (a d : Block n) : ℝ :=
  if ∀ i, max (a i) (previous d i) ≤ d i then ∏ i, f (serviceVector a d i) else 0

theorem transition_eq_zero_of_not_le {n : ℕ} (f : ℕ → ℝ) {a d : Block n}
    (h : ¬a ≤ d) : transition f a d = 0 := by
  classical
  rw [transition, if_neg]
  intro h'
  exact h fun i => (le_max_left _ _).trans (h' i)

@[simp] theorem transition_diagonal {n : ℕ} (f : ℕ → ℝ) {d : Block n}
    (hd : Monotone d) : transition f d d = f 0 ^ n := by
  classical
  have h (i : Fin n) : max (d i) (previous d i) = d i :=
    max_eq_left (previous_le_self hd i)
  simp [transition, serviceVector, h]

noncomputable def outputWeights {n : ℕ} (f : ℕ → ℝ) (α : Block n → ℝ)
    (d : Block n) : ℝ :=
  ∑ a ∈ Finset.Iic d, α a * transition f a d

theorem sum_lt_sum_of_lt {n : ℕ} {a d : Block n} (had : a ≤ d) (hne : a ≠ d) :
    (∑ i, a i) < ∑ i, d i := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, a j ≠ d j := by
    by_contra! h
    exact hne (funext h)
  exact Finset.sum_lt_sum (fun i _ => had i) ⟨j, Finset.mem_univ _, lt_of_le_of_ne (had j) hj⟩

/-- A signed input supported on ordered schedules is determined by its output. -/
theorem outputWeights_inj {n : ℕ} {f : ℕ → ℝ} (h₀ : f 0 ≠ 0)
    {α β : Block n → ℝ} (hα : ∀ a, ¬Monotone a → α a = 0)
    (hβ : ∀ a, ¬Monotone a → β a = 0)
    (hout : ∀ d, Monotone d → outputWeights f α d = outputWeights f β d) :
    α = β := by
  classical
  have H (m : ℕ) : ∀ d : Block n, (∑ i, d i) = m → α d = β d := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro d hd
      by_cases hmon : Monotone d
      · have hh := hout d hmon
        unfold outputWeights at hh
        rw [← Finset.sum_erase_add _ _ (Finset.mem_Iic.mpr (le_refl d)),
          ← Finset.sum_erase_add _ _ (Finset.mem_Iic.mpr (le_refl d))] at hh
        have he :
            (∑ a ∈ (Finset.Iic d).erase d, α a * transition f a d) =
              ∑ a ∈ (Finset.Iic d).erase d, β a * transition f a d := by
          apply Finset.sum_congr rfl
          intro a ha
          obtain ⟨hne, hle⟩ := Finset.mem_erase.mp ha
          have hlt := sum_lt_sum_of_lt (Finset.mem_Iic.mp hle) hne
          rw [ih _ (by simpa [hd] using hlt) a rfl]
        rw [he, add_right_inj, transition_diagonal f hmon] at hh
        exact mul_right_cancel₀ (pow_ne_zero n h₀) hh
      · rw [hα d hmon, hβ d hmon]
  funext d
  exact H _ d rfl

end FifoFeedback
