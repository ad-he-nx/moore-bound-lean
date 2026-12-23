module

public import FifoFeedback.ConditionalRigidity
public import FifoFeedback.ScheduleBalance
public import FifoFeedback.NormalizeEntropy

@[expose] public section


/-! # Rigidity of exact independent departure blocks -/

namespace FifoFeedback

open MeasureTheory
open scoped ENNReal

theorem geometric_of_all_exact_blocks
    (F W : PMF ℕ) (hF : mean F ≠ ⊤) (hf0 : F 0 ≠ 0)
    {m β : ℝ} (hm : 0 < m) (hβ : 0 < β) (hW : mean W ≤ ENNReal.ofReal m)
    (hopt : entropy (additiveOutput W F) = optimalOutputEntropy F m)
    (hline : ∀ x, 0 ≤ x → optimalOutputEntropy F x ≤ optimalOutputEntropy F m + β * (x - m))
    (hL : ∃ L : ℕ, 0 < L ∧ F L ≠ 0)
    (h : ∀ n, ∃ α : PMF (Block n), Ordered α ∧
      gapOutput F α = iidBlock (additiveOutput W F) n) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∀ n : ℕ, (F n).toReal = θ * (1 - θ) ^ n := by
  obtain ⟨hmean, hQ, -⟩ := optimizer_contact F W hF hf0 hm.le hβ hW hopt hline
  have hWp : W 0 ≠ 0 := fun h => hQ 0 (by rw [additiveOutput_zero, h, zero_mul])
  have hWp' : W 0 < 1 := by
    by_contra! h0
    have hh : W 0 = 1 := le_antisymm (W.coe_le_one _) h0
    have hW0 : W = PMF.pure 0 := by
      ext k
      by_cases hk : k = 0
      · simp [hk, hh]
      · have hsupport := (W.apply_eq_one_iff 0).mp hh
        have hz : W k = 0 := by
          by_contra! hne
          have hmem : k ∈ W.support := hne
          rw [hsupport, Set.mem_singleton_iff] at hmem
          exact hk hmem
        simp [hz, PMF.pure_apply, hk]
    rw [hW0, mean_pure, Nat.cast_zero, ENNReal.toReal_zero] at hmean
    exact hm.ne' hmean.symm
  obtain ⟨E⟩ := exact_schedule_exists F (additiveOutput W F) hf0 h
  have hWf := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hW
  have hQf : mean (additiveOutput W F) ≠ ⊤ := by
    rw [mean_additiveOutput]
    exact ENNReal.add_ne_top.mpr ⟨hWf, hF⟩
  have hmeanQ : (mean F).toReal < (mean (additiveOutput W F)).toReal := by
    rw [mean_additiveOutput, ENNReal.toReal_add hWf hF, hmean]
    linarith
  obtain ⟨μ, hμ, hb, hrem⟩ := exact_schedule_countBalance E hf0
    (E.locallyFinite hF hQf hmeanQ) hWp hWp'
  let _ := hμ
  obtain ⟨α, hα, hαout⟩ := h 2
  obtain ⟨δ, hδ, hδout⟩ := h 1
  exact geometric_of_countBalance_and_exact_blocks F W hF hf0 hm hβ hW hopt hline hL
    hα hδ hαout hδout hWp hWp' hb hrem

theorem deterministic_or_geometric_of_normalized_exact_blocks
    (p W : PMF ℕ) (hp0 : p 0 = 0) (hp : mean p ≠ ⊤)
    {m β : ℝ} (hm : 0 < m) (hβ : 0 < β) (hW : mean W ≤ ENNReal.ofReal m)
    (hopt : entropy (additiveOutput W p) = optimalOutputEntropy p m)
    (hline : ∀ x, 0 ≤ x → optimalOutputEntropy p x ≤ optimalOutputEntropy p m + β * (x - m))
    (h : ∀ n, ∃ α : PMF (Block n), Ordered α ∧
      gapOutput (normalizeService p) α =
        iidBlock ((additiveOutput W p).map (fun k => k - serviceFloor p)) n) :
    DeterministicService p ∨ ShiftedGeometricService p := by
  let F := normalizeService p
  by_cases hL : ∃ L : ℕ, 0 < L ∧ F L ≠ 0
  · right
    have hFn := normalizeService_mean_finite hp
    have hWf := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hW
    have hopt' : entropy (additiveOutput W F) = optimalOutputEntropy F m := by
      rw [optimalOutputEntropy_normalize p hp hm.le, entropy_additive_normalize p W hp hWf]
      exact hopt
    have hline' (x : ℝ) (hx : 0 ≤ x) :
        optimalOutputEntropy F x ≤ optimalOutputEntropy F m + β * (x - m) := by
      rw [optimalOutputEntropy_normalize p hp hx, optimalOutputEntropy_normalize p hp hm.le]
      exact hline x hx
    have h' : ∀ n, ∃ α : PMF (Block n), Ordered α ∧ gapOutput F α = iidBlock (additiveOutput W F) n := by
      simpa only [additiveOutput_normalize_map] using h
    obtain ⟨θ, hθ, hθ1, hg⟩ := geometric_of_all_exact_blocks F W hFn
      (normalizeService_zero_ne_zero p) hm hβ hW hopt' hline' hL h'
    exact shiftedGeometric_of_normalizeService p hp0 hθ hθ1 hg
  · left
    push Not at hL
    have hmass : F 0 = 1 := by
      rw [← F.tsum_coe, tsum_eq_single 0]
      intro k hk
      exact hL k (Nat.pos_of_ne_zero hk)
    have hFpure : F = PMF.pure 0 := by
      ext k
      by_cases hk : k = 0
      · simp [hk, hmass]
      · simp [hL k (Nat.pos_of_ne_zero hk), PMF.pure_apply, hk]
    refine ⟨serviceFloor p, serviceFloor_pos hp0, ?_⟩
    have hs : shiftLaw F (serviceFloor p) = p := service_as_shift p
    rw [hFpure, shiftLaw, PMF.pure_map, Nat.add_zero] at hs
    exact hs.symm

end FifoFeedback
