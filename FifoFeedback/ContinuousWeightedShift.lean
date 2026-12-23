module

public import FifoFeedback.ContinuousHarmonic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section


/-! # Positive time-shift eigenmeasures -/

namespace FifoFeedback

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology Pointwise

private theorem eigen_of_difference {Ω : Type*} [MeasurableSpace Ω]
    (T : ℝ≥0 → Measure Ω → Measure Ω) (μ : Measure Ω)
    (hadd : ∀ s t ρ, T (s + t) ρ = T t (T s ρ))
    (hsmul : ∀ t (c : ℝ≥0∞) ρ, T t (c • ρ) = c • T t ρ)
    {a b : ℝ≥0} {r₁ r₂ : ℝ≥0∞} (hab : a ≤ b)
    (hr₁ : r₁ ≠ 0) (hr₁t : r₁ ≠ ⊤) (hr₂ : r₂ ≠ 0) (hr₂t : r₂ ≠ ⊤)
    (ha : T a μ = r₁ • μ) (hb : T b μ = r₂ • μ) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ T (b - a) μ = c • μ := by
  have h : r₁ • T (b - a) μ = r₂ • μ := by
    rw [← hsmul, ← ha, ← hadd, add_tsub_cancel_of_le hab, hb]
  refine ⟨r₁⁻¹ * r₂, mul_ne_zero (by simpa using hr₁t) hr₂,
    ENNReal.mul_ne_top (by simpa using hr₁) hr₂t, ?_⟩
  simpa only [smul_smul, ENNReal.inv_mul_cancel hr₁ hr₁t, one_smul] using
    congrArg (fun M : Measure Ω => r₁⁻¹ • M) h

private theorem small_positive_differences (A : Set ℝ≥0)
    (hA : MeasurableSet ((fun x : ℝ≥0 => (x : ℝ)) '' A))
    (hm : 0 < volume ((fun x : ℝ≥0 => (x : ℝ)) '' A)) :
    ∃ ε : ℝ≥0, 0 < ε ∧ ∀ t : ℝ≥0, t < ε → ∃ a ∈ A, a + t ∈ A := by
  let C : Set ℝ := (fun x : ℝ≥0 => (x : ℝ)) '' A
  have hn : C - C ∈ 𝓝 (0 : ℝ) :=
    Measure.sub_mem_nhds_zero_of_addHaar_pos volume C hA hm
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hn
  let ε : ℝ≥0 := ⟨r, hr.le⟩
  refine ⟨ε, hr, fun t ht => ?_⟩
  have ht' : (t : ℝ) ∈ C - C := hball (by
    simpa [Metric.mem_ball, Real.dist_eq, abs_of_nonneg t.2] using (show (t : ℝ) < r from ht))
  obtain ⟨_, ⟨b, hb, rfl⟩, _, ⟨a, ha, rfl⟩, he⟩ := Set.mem_sub.mp ht'
  refine ⟨a, ha, ?_⟩
  have h : a + t = b := by
    apply Subtype.ext
    change (a : ℝ) + (t : ℝ) = b
    linarith
  rwa [h]

/-- A positive-measure set of finite positive eigenvalues forces the
eigenmeasure identity at every time of the semigroup. -/
theorem weightedShift_eigen_all {Ω : Type*} [MeasurableSpace Ω]
    (T : ℝ≥0 → Measure Ω → Measure Ω) (μ : Measure Ω)
    (hadd : ∀ s t ρ, T (s + t) ρ = T t (T s ρ))
    (hzero : T 0 μ = μ)
    (hsmul : ∀ t (c : ℝ≥0∞) ρ, T t (c • ρ) = c • T t ρ)
    (A : Set ℝ≥0) (hA : MeasurableSet ((fun x : ℝ≥0 => (x : ℝ)) '' A))
    (hm : 0 < volume ((fun x : ℝ≥0 => (x : ℝ)) '' A))
    (hgood : ∀ t ∈ A, ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ T t μ = c • μ) :
    ∀ t, ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ T t μ = c • μ := by
  obtain ⟨ε, hε, hsmall⟩ := small_positive_differences A hA hm
  have hs (t : ℝ≥0) (ht : t < ε) : ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧ T t μ = c • μ := by
    obtain ⟨a, ha, hb⟩ := hsmall t ht
    obtain ⟨r, hr, hrt, hra⟩ := hgood a ha
    obtain ⟨s, hs', hst, hsb⟩ := hgood (a + t) hb
    simpa only [add_tsub_cancel_left] using
      eigen_of_difference T μ hadd hsmul (show a ≤ a + t from le_self_add) hr hrt hs' hst hra hsb
  intro t
  obtain ⟨N, hN⟩ := exists_nat_gt (t / ε)
  have hN' : (0 : ℝ≥0) < N := (zero_le.trans_lt hN)
  let v := t / (N : ℝ≥0)
  have hv : v < ε := by
    dsimp [v]
    exact (div_lt_iff₀ hN').mpr (by simpa only [mul_comm] using (div_lt_iff₀ hε).mp hN)
  obtain ⟨c, hc, hct, he⟩ := hs v hv
  have hiterate (n : ℕ) : T (n • v) μ = c ^ n • μ := by
    induction n with
    | zero => simpa using hzero
    | succ n ih => rw [succ_nsmul, hadd, ih, hsmul, he, smul_smul, pow_succ]
  have hNv : N • v = t := by rw [nsmul_eq_mul, mul_comm]; exact div_mul_cancel₀ _ hN'.ne'
  refine ⟨c ^ N, pow_ne_zero _ hc, ENNReal.pow_ne_top hct, ?_⟩
  rw [← hNv, hiterate]

/-- A nondecreasing positive real multiplicative function on time is exponential. -/
theorem monotone_time_multiplicative_exp (r : ℝ≥0 → ℝ) (hr : ∀ t, 0 < r t)
    (hm : Monotone r) (hadd : ∀ s t, r (s + t) = r s * r t) :
    ∃ γ : ℝ, 0 ≤ γ ∧ ∀ t : ℝ≥0, r t = Real.exp (γ * t) := by
  let g (x : ℝ≥0) := Real.log (r x)
  have hg (s t : ℝ≥0) : g (s + t) = g s + g t := by
    unfold g
    rw [hadd, Real.log_mul (hr s).ne' (hr t).ne']
  have hg0 : g 0 = 0 := by have h := hg 0 0; rw [zero_add] at h; linarith
  have hgmon : Monotone g := fun a b hab => Real.log_le_log (hr a) (hm hab)
  let γ := g 1
  have hγ : 0 ≤ γ := hg0 ▸ hgmon zero_le
  have hn (n : ℕ) (x : ℝ≥0) : g (n • x) = n * g x := by
    induction n with
    | zero => simp [hg0]
    | succ n ih => rw [succ_nsmul, hg, ih, Nat.cast_succ, add_mul, one_mul]
  have hgRat (a b : ℕ) (hb : 0 < b) :
      g ((a : ℝ≥0) / (b : ℝ≥0)) = γ * ((a : ℝ) / (b : ℝ)) := by
    have he : b • ((a : ℝ≥0) / (b : ℝ≥0)) = a := by
      rw [nsmul_eq_mul, mul_comm, div_mul_cancel₀ _ (by exact_mod_cast hb.ne')]
    have hh := hn b ((a : ℝ≥0) / (b : ℝ≥0))
    rw [he] at hh
    have hgₙ : g (a : ℝ≥0) = (a : ℝ) * γ := by
      simpa [nsmul_eq_mul, γ] using hn a 1
    rw [hgₙ] at hh
    have hb' : (0 : ℝ) < b := by exact_mod_cast hb
    rw [← mul_div_assoc]
    apply (eq_div_iff hb'.ne').mpr
    linarith
  have heq (t : ℝ≥0) : g t = γ * t := by
    apply le_antisymm
    · by_contra! h
      have he : ∃ b : ℕ, 0 < b ∧ γ / b < g t - γ * t := by
        obtain ⟨n, hn⟩ := exists_nat_gt (max 0 (γ / (g t - γ * t)))
        have hb : (0 : ℝ) < n := (le_max_left _ _).trans_lt hn
        exact ⟨n, by exact_mod_cast hb, (div_lt_iff₀ hb).mpr
          (by simpa only [mul_comm] using (div_lt_iff₀ (by linarith)).mp ((le_max_right _ _).trans_lt hn))⟩
      obtain ⟨b, hb, hb'⟩ := he
      let a := ⌊(b : ℝ≥0) * t⌋₊ + 1
      have hfloor := Nat.lt_floor_add_one ((b : ℝ≥0) * t)
      have hrat : t ≤ (a : ℝ≥0) / b := by
        apply (le_div_iff₀ (by exact_mod_cast hb)).mpr
        simpa [a, mul_comm] using hfloor.le
      have hbound : ((a : ℝ) / b) ≤ t + 1 / (b : ℝ) := by
        have hf := Nat.floor_le (show (0 : ℝ≥0) ≤ (b : ℝ≥0) * t from zero_le)
        have hf' : (⌊(b : ℝ≥0) * t⌋₊ : ℝ) ≤ (b : ℝ) * (t : ℝ) := by exact_mod_cast hf
        have hbR : (0 : ℝ) < b := by exact_mod_cast hb
        apply (div_le_iff₀ hbR).mpr
        rw [add_mul, one_div, inv_mul_cancel₀ hbR.ne']
        dsimp [a]; push_cast; linarith
      have hh := hgmon hrat
      rw [hgRat a b hb] at hh
      have := mul_le_mul_of_nonneg_left hbound hγ
      rw [mul_add, mul_one_div] at this
      linarith
    · by_contra! h
      have he : ∃ b : ℕ, 0 < b ∧ γ / b < γ * t - g t := by
        obtain ⟨n, hn⟩ := exists_nat_gt (max 0 (γ / (γ * t - g t)))
        have hb : (0 : ℝ) < n := (le_max_left _ _).trans_lt hn
        exact ⟨n, by exact_mod_cast hb, (div_lt_iff₀ hb).mpr
          (by simpa only [mul_comm] using (div_lt_iff₀ (by linarith)).mp ((le_max_right _ _).trans_lt hn))⟩
      obtain ⟨b, hb, hb'⟩ := he
      let a := ⌊(b : ℝ≥0) * t⌋₊
      have hrat : (a : ℝ≥0) / b ≤ t := by
        apply (div_le_iff₀ (by exact_mod_cast hb)).mpr
        simpa [a, mul_comm] using (Nat.floor_le (show 0 ≤ (b : ℝ≥0) * t from zero_le))
      have hbound : (t : ℝ) ≤ (a : ℝ) / b + 1 / (b : ℝ) := by
        have hf := Nat.lt_floor_add_one ((b : ℝ≥0) * t)
        have hf' : (b : ℝ) * (t : ℝ) < (a : ℝ) + 1 := by exact_mod_cast hf
        have hbR : (0 : ℝ) < b := by exact_mod_cast hb
        have hh := (le_div_iff₀ hbR).mpr (by simpa [mul_comm] using hf'.le)
        rwa [add_div] at hh
      have hh := hgmon hrat
      rw [hgRat a b hb] at hh
      have := mul_le_mul_of_nonneg_left hbound hγ
      rw [mul_add, mul_one_div] at this
      linarith
  exact ⟨γ, hγ, fun t => (Real.exp_log (hr t)).symm.trans (congrArg Real.exp (heq t))⟩

end FifoFeedback
