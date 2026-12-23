module

public import FifoFeedback.ExactRigidity
public import FifoFeedback.GeometricOptimal
public import FifoFeedback.InflateBlocks

@[expose] public section


/-! # Classification of normalized exact product-block realizations -/

namespace FifoFeedback

open scoped ENNReal

/-- A service law admits all exact independent departure blocks for an
optimal additive output at the specified positive idle budget. -/
def OptimalProductBlocks (F : PMF ℕ) (m : ℝ) : Prop :=
  ∃ W : PMF ℕ, mean W ≤ ENNReal.ofReal m ∧
    entropy (additiveOutput W F) = optimalOutputEntropy F m ∧
    ∀ n, ∃ α : PMF (Block n), Ordered α ∧
      gapOutput F α = iidBlock (additiveOutput W F) n

private theorem pureZero_additive (W : PMF ℕ) : additiveOutput W (PMF.pure 0) = W := by
  have he : shiftLaw (PMF.pure 0) = PMF.pure := by
    funext k
    simp [shiftLaw, PMF.pure_map]
  rw [additiveOutput, he, PMF.bind_pure]

private theorem pureZero_departure {n : ℕ} {a : Block n} (ha : Monotone a) :
    departureBlock a (fun _ => 0) = a := by
  symm
  apply eq_departureBlock_of_recurrence
  intro i
  simp only [add_zero]
  exact (max_eq_left (previous_le_self ha i)).symm

private theorem pureZero_optimalProductBlocks {m : ℝ} (hm : 0 < m) :
    OptimalProductBlocks (PMF.pure 0) m := by
  have hfin : mean (PMF.pure 0) ≠ ⊤ := by simp [mean_pure]
  obtain ⟨W, hW, hopt⟩ := optimalOutputEntropy_attained (PMF.pure 0) hfin hm.le
  refine ⟨W, hW, hopt, fun n => ?_⟩
  let g := departureBlock (n := n) (fun _ => 0)
  let α := (iidBlock W n).map g
  have hα : Ordered α := by
    intro a ha
    obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ha
    exact departureBlock_mono _ _
  refine ⟨α, hα, ?_⟩
  rw [pureZero_additive, gapOutput, blockOutput, PMF.map_bind]
  simp only [serviceTransition, iidBlock_pure, PMF.pure_map]
  have he : (α.bind (fun a => PMF.pure (departureGaps (departureBlock a (fun _ => 0))))) =
      α.map departureGaps := by
    change (α.map (fun a => departureGaps (departureBlock a (fun _ => 0)))) = _
    apply pmf_map_congr_support
    intro a ha
    rw [pureZero_departure (hα a ha)]
  rw [he, PMF.map_comp]
  have h : departureGaps ∘ g = id := funext departures_of_gaps_inverse
  rw [h, PMF.map_id]

/-- For each positive idle budget, a finite-mean normalized service law
admits all entropy-optimal product blocks exactly when it is deterministic
or geometric. This statement concerns block laws and their input schedules. -/
theorem normalized_optimalProductBlocks_iff (F : PMF ℕ) (hF : mean F ≠ ⊤)
    (hf0 : F 0 ≠ 0) {m : ℝ} (hm : 0 < m) :
    OptimalProductBlocks F m ↔
      F = PMF.pure 0 ∨ (∃ s : ℝ, 0 < s ∧ s < 1 ∧
        ∀ k : ℕ, (F k).toReal = s * (1 - s) ^ k) := by
  constructor
  · rintro ⟨W, hW, hopt, hblocks⟩
    by_cases hL : ∃ L : ℕ, 0 < L ∧ F L ≠ 0
    · right
      obtain ⟨β, hβ, hline⟩ := optimalOutputEntropy_supporting_slope F hF hm
      exact geometric_of_all_exact_blocks F W hF hf0 hm hβ hW hopt hline hL hblocks
    · left
      push Not at hL
      have h0 : F 0 = 1 := by
        rw [← F.tsum_coe, tsum_eq_single 0]
        exact fun k hk => hL k (Nat.pos_of_ne_zero hk)
      ext k
      by_cases hk : k = 0
      · simp [hk, h0]
      · simp [hL k (Nat.pos_of_ne_zero hk), PMF.pure_apply, hk]
  · rintro (rfl | ⟨s, hs, hs1, h⟩)
    · exact pureZero_optimalProductBlocks hm
    · have he : F = geometricLaw (1 - s) (sub_nonneg.mpr hs1.le) (by linarith) := by
        ext k
        apply (ENNReal.toReal_eq_toReal_iff' (F.apply_ne_top _) ((geometricLaw _ _ _).apply_ne_top _)).mp
        rw [h, geometricLaw_toReal, sub_sub_cancel]
      rw [he]
      obtain ⟨W, hW, hopt, hblocks⟩ := geometric_optimal_exact_blocks hs hs1 hm
      exact ⟨W, hW.le, hopt, hblocks⟩

private theorem normalizeService_pure (b : ℕ) :
    normalizeService (PMF.pure b) = PMF.pure 0 := by
  have hb : serviceFloor (PMF.pure b) = b := by
    have h := serviceFloor_mass_ne_zero (PMF.pure b)
    exact (PMF.mem_support_pure_iff _ _).mp h
  rw [normalizeService, PMF.pure_map, hb, Nat.sub_self]

private theorem normalizeService_shiftedGeometric {p : PMF ℕ}
    (hp : ShiftedGeometricService p) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧
      ∀ k : ℕ, ((normalizeService p) k).toReal = s * (1 - s) ^ k := by
  obtain ⟨shift, s, hs, hs1, h⟩ := hp
  have hfloor : serviceFloor p = shift + 1 := by
    have hpos : p (shift + 1) ≠ 0 := by
      intro h0
      have hh := h (shift + 1)
      rw [if_pos (by omega), h0, ENNReal.toReal_zero,
        show shift + 1 - shift - 1 = 0 by omega, pow_zero, mul_one] at hh
      exact hs.ne' hh.symm
    have hle : serviceFloor p ≤ shift + 1 := serviceFloor_le_of_mem_support hpos
    apply le_antisymm hle
    by_contra! hlt
    have hh := h (serviceFloor p)
    rw [if_neg (by omega)] at hh
    exact (ENNReal.toReal_ne_zero.mpr ⟨serviceFloor_mass_ne_zero p, p.apply_ne_top _⟩) hh
  refine ⟨s, hs, hs1, fun k => ?_⟩
  rw [normalizeService_apply, hfloor, h, if_pos (by omega),
    show shift + 1 + k - shift - 1 = k by omega]

/-- The exact-block classification for positive-integer service after
normalizing by its deterministic service floor. -/
theorem slotted_optimalProductBlocks_iff (p : PMF ℕ) (hp0 : p 0 = 0)
    (hp : mean p ≠ ⊤) {m : ℝ} (hm : 0 < m) :
    OptimalProductBlocks (normalizeService p) m ↔
      DeterministicService p ∨ ShiftedGeometricService p := by
  rw [normalized_optimalProductBlocks_iff _ (normalizeService_mean_finite hp)
    (normalizeService_zero_ne_zero p) hm]
  constructor
  · rintro (h | ⟨s, hs, hs1, h⟩)
    · left
      refine ⟨serviceFloor p, serviceFloor_pos hp0, ?_⟩
      have hh := normalizeService_reinflate p
      rw [h, PMF.pure_map, Nat.zero_add] at hh
      exact hh.symm
    · exact Or.inr (shiftedGeometric_of_normalizeService p hp0 hs hs1 h)
  · rintro (⟨b, -, rfl⟩ | h)
    · exact Or.inl (normalizeService_pure b)
    · exact Or.inr (normalizeService_shiftedGeometric h)

/-- The exact-block classification in the original slot coordinates.
The realizing arrival vectors have strictly increasing timestamps. -/
theorem slotted_strict_optimalProductBlocks_iff (p : PMF ℕ) (hp0 : p 0 = 0)
    (hp : mean p ≠ ⊤) {m : ℝ} (hm : 0 < m) :
    (∃ W : PMF ℕ, mean W ≤ ENNReal.ofReal m ∧
      entropy (additiveOutput W p) = optimalOutputEntropy p m ∧
      ∀ n, ∃ α : PMF (Block n), (∀ a ∈ α.support, StrictMono a) ∧
        gapOutput p α = iidBlock (additiveOutput W p) n) ↔
      DeterministicService p ∨ ShiftedGeometricService p := by
  rw [← slotted_optimalProductBlocks_iff p hp0 hp hm]
  constructor
  · rintro ⟨W, hW, hopt, hblocks⟩
    have hWf := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hW
    refine ⟨W, hW, ?_, fun n => ?_⟩
    · rw [entropy_additive_normalize p W hp hWf, optimalOutputEntropy_normalize p hp hm.le]
      exact hopt
    · obtain ⟨α, -, hαout⟩ := hblocks n
      let d := serviceFloor p
      refine ⟨α.map (normalizeBlock d), ?_, ?_⟩
      · intro a ha
        obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ha
        exact normalizeBlock_ordered _ _
      · rw [← normalized_gapOutput, hαout]
        change (iidBlock (additiveOutput W p) n).map (fun a i => a i - d) = _
        rw [iidBlock_map_nat _ (fun k => k - d), additiveOutput_normalize_map]
  · rintro ⟨W, hW, hopt, hblocks⟩
    have hWf := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hW
    refine ⟨W, hW, ?_, fun n => ?_⟩
    · rw [← entropy_additive_normalize p W hp hWf, ← optimalOutputEntropy_normalize p hp hm.le]
      exact hopt
    · obtain ⟨α, hα, hαout⟩ := hblocks n
      exact exists_strict_original_block hp0 hα hαout

end FifoFeedback
