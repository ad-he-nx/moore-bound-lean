module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

set_option backward.privateInPublic true


/-!
# Periods of bounded harmonic sequences

The proof uses the variance identity and iterated averaging. It applies to
arbitrary probability weights on the nonnegative integers.
-/

namespace FifoFeedback

open scoped BigOperators

private def Bounded (h : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, ∀ w, |h w| ≤ C

private theorem bounded_const (c : ℝ) : Bounded (fun _ => c) :=
  ⟨|c|, fun _ => le_rfl⟩

private theorem bounded_add {h k : ℕ → ℝ} (hh : Bounded h) (hk : Bounded k) :
    Bounded (fun w => h w + k w) := by
  obtain ⟨C, hC⟩ := hh
  obtain ⟨D, hD⟩ := hk
  exact ⟨C + D, fun w => (abs_add_le _ _).trans (add_le_add (hC w) (hD w))⟩

private theorem bounded_sub {h k : ℕ → ℝ} (hh : Bounded h) (hk : Bounded k) :
    Bounded (fun w => h w - k w) := by
  obtain ⟨C, hC⟩ := hh
  obtain ⟨D, hD⟩ := hk
  exact ⟨C + D, fun w => (abs_sub _ _).trans (add_le_add (hC w) (hD w))⟩

private theorem bounded_mul_const {h : ℕ → ℝ} (hh : Bounded h) (c : ℝ) :
    Bounded (fun w => h w * c) := by
  obtain ⟨C, hC⟩ := hh
  exact ⟨C * |c|, fun w => by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hC w) (abs_nonneg _)⟩

private theorem bounded_sq {h : ℕ → ℝ} (hh : Bounded h) :
    Bounded (fun w => h w ^ 2) := by
  obtain ⟨C, hC⟩ := hh
  refine ⟨C ^ 2, fun w => ?_⟩
  change |h w ^ 2| ≤ C ^ 2
  rw [abs_of_nonneg (sq_nonneg _), ← sq_abs (h w)]
  exact pow_le_pow_left₀ (abs_nonneg _) (hC w) _

noncomputable def average (p h : ℕ → ℝ) (w : ℕ) : ℝ :=
  ∑' j, p j * h (w + j)

section Average

variable {p : ℕ → ℝ} (hp : ∀ j, 0 ≤ p j) (hs : HasSum p 1)

include hp hs

private theorem summable_average {h : ℕ → ℝ} (hh : Bounded h) (w : ℕ) :
    Summable (fun j => p j * h (w + j)) := by
  obtain ⟨C, hC⟩ := hh
  apply Summable.of_norm_bounded (hs.summable.mul_right C)
  intro j
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp j)]
  exact mul_le_mul_of_nonneg_left (hC _) (hp j)

omit hp in
private theorem average_const (c : ℝ) (w : ℕ) :
    average p (fun _ => c) w = c := by
  simp [average, tsum_mul_right, hs.tsum_eq]

private theorem average_mono {h k : ℕ → ℝ} (hh : Bounded h) (hk : Bounded k)
    (hle : ∀ w, h w ≤ k w) (w : ℕ) :
    average p h w ≤ average p k w :=
  (summable_average hp hs hh w).tsum_le_tsum
    (fun j => mul_le_mul_of_nonneg_left (hle _) (hp j)) (summable_average hp hs hk w)

private theorem average_bounded {h : ℕ → ℝ} (hh : Bounded h) : Bounded (average p h) := by
  obtain ⟨C, hC⟩ := hh
  refine ⟨C, fun w => abs_le.mpr ⟨?_, ?_⟩⟩
  · rw [← average_const hs (-C) w]
    exact average_mono hp hs (bounded_const _) ⟨C, hC⟩ (fun i => (abs_le.mp (hC i)).1) w
  · rw [← average_const hs C w]
    exact average_mono hp hs ⟨C, hC⟩ (bounded_const _) (fun i => (abs_le.mp (hC i)).2) w

private theorem average_add {h k : ℕ → ℝ} (hh : Bounded h) (hk : Bounded k) (w : ℕ) :
    average p (fun x => h x + k x) w = average p h w + average p k w := by
  simp only [average, mul_add]
  exact (summable_average hp hs hh w).tsum_add (summable_average hp hs hk w)

private theorem average_sub {h k : ℕ → ℝ} (hh : Bounded h) (hk : Bounded k) (w : ℕ) :
    average p (fun x => h x - k x) w = average p h w - average p k w := by
  simp only [average, mul_sub]
  exact (summable_average hp hs hh w).tsum_sub (summable_average hp hs hk w)

omit hp hs in
private theorem average_mul_const (h : ℕ → ℝ) (c : ℝ) (w : ℕ) :
    average p (fun x => h x * c) w = average p h w * c := by
  simp only [average, ← mul_assoc, tsum_mul_right]

private theorem average_variance {h : ℕ → ℝ} (hh : Bounded h) (w : ℕ) :
    average p (fun x => (h x - average p h w) ^ 2) w =
      average p (fun x => h x ^ 2) w - (average p h w) ^ 2 := by
  have heq : (fun x => (h x - average p h w) ^ 2) =
      fun x => (h x ^ 2 - h x * (2 * average p h w)) + (average p h w) ^ 2 := by
    funext x
    ring
  rw [heq, average_add hp hs
    (bounded_sub (bounded_sq hh) (bounded_mul_const hh _)) (bounded_const _),
    average_sub hp hs (bounded_sq hh) (bounded_mul_const hh _),
    average_mul_const, average_const hs]
  ring

omit hs in
private theorem average_nonneg {h : ℕ → ℝ} (hh : ∀ w, 0 ≤ h w) (w : ℕ) :
    0 ≤ average p h w :=
  tsum_nonneg (fun j => mul_nonneg (hp j) (hh _))

private theorem average_sq_le {h : ℕ → ℝ} (hh : Bounded h) (w : ℕ) :
    (average p h w) ^ 2 ≤ average p (fun x => h x ^ 2) w := by
  have hz := average_nonneg hp (fun x => sq_nonneg (h x - average p h w)) w
  rw [average_variance hp hs hh] at hz
  exact sub_nonneg.mp hz

private theorem average_one_term_le {h : ℕ → ℝ} (hh : Bounded h) (hn : ∀ w, 0 ≤ h w)
    (j w : ℕ) : p j * h (w + j) ≤ average p h w :=
  (summable_average hp hs hh w).le_tsum j (fun i _ => mul_nonneg (hp i) (hn _))

/-- Each increment of positive mass is a period of any bounded harmonic
sequence. The lower bound on iterated energy grows linearly unless the
squared difference across that increment vanishes. -/
theorem harmonic_period {h : ℕ → ℝ} {C : ℝ} (hC : ∀ w, |h w| ≤ C)
    (hharm : ∀ w, average p h w = h w) {j : ℕ} (hj : 0 < p j) (w : ℕ) :
    h (w + j) = h w := by
  let h₂ (x : ℕ) := h x ^ 2
  let u (x : ℕ) := h (x + j) - h x
  let g (x : ℕ) := u x ^ 2
  have hBound : Bounded h := ⟨C, hC⟩
  have hu : Bounded u := bounded_sub ⟨C, fun x => hC (x + j)⟩ hBound
  have hg : Bounded g := bounded_sq hu
  have hu_harm (x : ℕ) : average p u x = u x := by
    have shift : average p (fun y => h (y + j)) x = average p h (x + j) := by
      unfold average
      congr 1
      funext k
      change p k * h (x + k + j) = _
      rw [show x + k + j = x + j + k by omega]
    rw [show u = (fun y => h (y + j) - h y) by rfl,
      average_sub hp hs ⟨C, fun y => hC (y + j)⟩ hBound, shift, hharm, hharm]
  have hsub (x : ℕ) : g x ≤ average p g x := by
    simpa only [g, hu_harm] using average_sq_le hp hs hu x
  have henergy (x : ℕ) : h₂ x + p j * g x ≤ average p h₂ x := by
    have hpoint := average_one_term_le hp hs
      (bounded_sq (bounded_sub hBound (bounded_const (h x))))
      (fun y => sq_nonneg (h y - h x)) j x
    have hvar := average_variance hp hs hBound x
    rw [hharm x] at hvar
    rw [hvar] at hpoint
    change p j * g x ≤ average p h₂ x - h₂ x at hpoint
    linarith
  let V : ℕ → ℕ → ℝ := fun n => (average p)^[n] h₂
  have hv_succ (n : ℕ) : V (n + 1) = average p (V n) :=
    Function.iterate_succ_apply' _ _ _
  have hv_bounded (n : ℕ) : Bounded (V n) := by
    induction n with
    | zero => exact bounded_sq hBound
    | succ n ih => rw [hv_succ]; exact average_bounded hp hs ih
  have hv_upper (n x : ℕ) : V n x ≤ C ^ 2 := by
    induction n generalizing x with
    | zero =>
      change h x ^ 2 ≤ C ^ 2
      rw [← sq_abs (h x)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hC x) _
    | succ n ih =>
      rw [hv_succ, ← average_const hs (C ^ 2) x]
      exact average_mono hp hs (hv_bounded n) (bounded_const _) ih x
  have hv_lower (n x : ℕ) : h₂ x + g x * ((n : ℝ) * p j) ≤ V n x := by
    induction n generalizing x with
    | zero => simp [V]
    | succ n ih =>
      have hmon := average_mono hp hs
        (bounded_add (bounded_sq hBound) (bounded_mul_const hg ((n : ℝ) * p j)))
        (hv_bounded n) ih x
      rw [average_add hp hs (bounded_sq hBound) (bounded_mul_const hg _),
        average_mul_const, ← hv_succ] at hmon
      have hn : 0 ≤ (n : ℝ) * p j := mul_nonneg (Nat.cast_nonneg _) (hp j)
      have hmono := mul_le_mul_of_nonneg_right (hsub x) hn
      have he := henergy x
      push_cast
      nlinarith
  by_contra hne
  have hgpos : 0 < g w := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have hgp : 0 < g w * p j := mul_pos hgpos hj
  obtain ⟨n, hn⟩ := exists_nat_gt (C ^ 2 / (g w * p j))
  have hbig := (div_lt_iff₀ hgp).mp hn
  have hupper := hv_upper n w
  have hlower := hv_lower n w
  have h₂_nonneg : 0 ≤ h₂ w := sq_nonneg _
  nlinarith

end Average

end FifoFeedback
