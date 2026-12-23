module

public import FifoFeedback.Residual
public import FifoFeedback.AdditiveOutput

@[expose] public section


/-!
# Normalizing a slotted service law

The minimum point of positive mass becomes zero, where the finite
departure inverse needs a nonzero diagonal transition.
-/

namespace FifoFeedback

open scoped ENNReal

theorem exists_mass_ne_zero (p : PMF ℕ) : ∃ k, p k ≠ 0 := by
  by_contra! h
  exact p.coe_ne_zero (funext h)

noncomputable def serviceFloor (p : PMF ℕ) : ℕ :=
  Nat.find (exists_mass_ne_zero p)

theorem serviceFloor_mass_ne_zero (p : PMF ℕ) : p (serviceFloor p) ≠ 0 :=
  Nat.find_spec (exists_mass_ne_zero p)

theorem mass_eq_zero_below_serviceFloor {p : PMF ℕ} {k : ℕ} (hk : k < serviceFloor p) :
    p k = 0 := by
  by_contra h
  exact (not_lt_of_ge (Nat.find_min' (exists_mass_ne_zero p) h)) hk

theorem serviceFloor_le_of_mem_support {p : PMF ℕ} {k : ℕ} (hk : k ∈ p.support) :
    serviceFloor p ≤ k :=
  Nat.find_min' (exists_mass_ne_zero p) hk

theorem serviceFloor_pos {p : PMF ℕ} (hp : p 0 = 0) : 0 < serviceFloor p := by
  by_contra! h
  have heq : serviceFloor p = 0 := by omega
  apply serviceFloor_mass_ne_zero p
  rwa [heq]

noncomputable def normalizeService (p : PMF ℕ) : PMF ℕ :=
  p.map (fun k => k - serviceFloor p)

theorem normalizeService_zero (p : PMF ℕ) :
    normalizeService p 0 = p (serviceFloor p) := by
  classical
  rw [normalizeService, PMF.map_apply, tsum_eq_single (serviceFloor p)]
  · simp
  · intro k hk
    by_cases hlt : k < serviceFloor p
    · simp [mass_eq_zero_below_serviceFloor hlt]
    · have hgt : serviceFloor p < k := lt_of_le_of_ne (le_of_not_gt hlt) hk.symm
      rw [if_neg]
      omega

theorem normalizeService_zero_ne_zero (p : PMF ℕ) :
    normalizeService p 0 ≠ 0 := by
  rw [normalizeService_zero]
  exact serviceFloor_mass_ne_zero p

theorem normalizeService_reinflate (p : PMF ℕ) :
    (normalizeService p).map (fun k => k + serviceFloor p) = p := by
  rw [normalizeService, PMF.map_comp]
  exact (pmf_map_congr_support p (g := id) (fun _ hk =>
    Nat.sub_add_cancel (serviceFloor_le_of_mem_support hk))).trans (PMF.map_id p)

theorem normalizeService_apply (p : PMF ℕ) (k : ℕ) :
    normalizeService p k = p (serviceFloor p + k) := by
  classical
  rw [normalizeService, PMF.map_apply, tsum_eq_single (serviceFloor p + k)]
  · have h : k = serviceFloor p + k - serviceFloor p := by omega
    rw [if_pos h]
  · intro j hj
    by_cases hlt : j < serviceFloor p
    · simp [mass_eq_zero_below_serviceFloor hlt]
    · rw [if_neg]
      omega

theorem shiftedGeometric_of_normalizeService (p : PMF ℕ) (hp0 : p 0 = 0)
    {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1)
    (hg : ∀ n : ℕ, (normalizeService p n).toReal = θ * (1 - θ) ^ n) :
    ShiftedGeometricService p := by
  let shift := serviceFloor p - 1
  have hfloor := serviceFloor_pos hp0
  refine ⟨shift, θ, hθ, hθ1, fun k => ?_⟩
  by_cases hk : shift < k
  · rw [if_pos hk]
    have h : serviceFloor p + (k - shift - 1) = k := by dsimp [shift] at *; omega
    have hh := hg (k - shift - 1)
    rwa [normalizeService_apply, h] at hh
  · rw [if_neg hk, mass_eq_zero_below_serviceFloor (by dsimp [shift] at *; omega),
      ENNReal.toReal_zero]

private theorem extend_block_prefix_eq {n : ℕ} (a : Block n) (j : ℕ) (hj : j < n) :
    extendBlock a j = a ⟨j, hj⟩ :=
  extendBlock_apply a ⟨j, hj⟩

def normalizeBlock {n : ℕ} (d : ℕ) (a : Block n) : Block n :=
  fun i => normalizeArrivals d (extendBlock a) i

def normalizeTime {n : ℕ} (d : ℕ) (a : Block n) : Block n :=
  fun i => a i - d

theorem normalizeBlock_ordered {n : ℕ} (d : ℕ) (a : Block n) :
    Monotone (normalizeBlock d a) :=
  (normalizeArrivals_mono d (extendBlock a)).comp (fun _ _ h => h)

theorem normalizeService_mean (p : PMF ℕ) :
    mean (normalizeService p) + (serviceFloor p : ℝ≥0∞) = mean p := by
  have h := congrArg mean (normalizeService_reinflate p)
  have he : (normalizeService p).map (fun k => k + serviceFloor p) =
      shiftLaw (normalizeService p) (serviceFloor p) := by
    rw [shiftLaw]
    congr 1
    funext k
    exact Nat.add_comm _ _
  rw [he, mean_shiftLaw, add_comm] at h
  exact h

theorem normalize_gaps {n : ℕ} (p : PMF ℕ) (a s : Block n)
    (hs : ∀ i : Fin n, serviceFloor p ≤ s i) :
    normalizeTime (serviceFloor p) (departureGaps (departureBlock a s)) =
      departureGaps (departureBlock (normalizeBlock (serviceFloor p) a)
        (normalizeTime (serviceFloor p) s)) := by
  let d := serviceFloor p
  let S (j : ℕ) := if h : j < n then s ⟨j, h⟩ else d
  let A := extendBlock a
  have hS (j : ℕ) : d ≤ S j := by
    unfold S
    split
    · exact hs _
    · exact le_rfl
  have hfull (i : ℕ) (hi : i ≤ n) :
      departure A S i = departure (extendBlock a) (extendBlock s) i := by
    apply departure_congr_prefix (fun _ _ => rfl)
    intro j hj
    have h := hj.trans_le hi
    change (if h : j < n then s ⟨j, h⟩ else d) = _
    rw [dif_pos h, extend_block_prefix_eq _ _ h]
  have hnorm (i : ℕ) (hi : i ≤ n) :
      departure (normalizeArrivals d A) (fun j => S j - d) i =
        departure (extendBlock (normalizeBlock d a)) (extendBlock (normalizeTime d s)) i := by
    apply departure_congr_prefix
    · intro j hj
      rw [extend_block_prefix_eq _ _ (hj.trans_le hi)]
      rfl
    · intro j hj
      have h := hj.trans_le hi
      change (if h : j < n then s ⟨j, h⟩ else d) - d = _
      rw [dif_pos h, extend_block_prefix_eq _ _ h]
      rfl
  funext i
  change departureGaps (departureBlock a s) i - d =
    departureGaps (departureBlock (normalizeBlock d a) (normalizeTime d s)) i
  rw [departureGaps_departureBlock, departureGaps_departureBlock,
    ← hfull _ (Nat.succ_le_of_lt i.isLt), ← hfull _ i.isLt.le,
    ← hnorm _ (Nat.succ_le_of_lt i.isLt), ← hnorm _ i.isLt.le]
  rw [← departure_normalize d A S hS (i.val + 1), ← departure_normalize d A S hS i.val, Nat.succ_mul]
  simp only [Nat.succ_eq_add_one]
  have hmono := departure_mono (normalizeArrivals d A) (fun j => S j - d) (Nat.le_succ i.val)
  omega

theorem iidBlock_map_nat (p : PMF ℕ) (f : ℕ → ℕ) (n : ℕ) :
    (iidBlock p n).map (fun a i => f (a i)) = iidBlock (p.map f) n := by
  induction n with
  | zero =>
    rw [iidBlock, PMF.pure_map, iidBlock]
    exact congrArg PMF.pure (Subsingleton.elim _ _)
  | succ n ih =>
    rw [iidBlock, PMF.map_bind, iidBlock, ← ih, PMF.bind_map]
    congr 1
    funext a
    simp only [Function.comp_apply]
    rw [PMF.map_comp, PMF.map_comp]
    apply congrArg (fun g : ℕ → Block (n + 1) => p.map g)
    funext s i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

theorem normalized_gapOutput (p : PMF ℕ) {n : ℕ} (α : PMF (Block n)) :
    (gapOutput p α).map (normalizeTime (serviceFloor p)) =
      gapOutput (normalizeService p) (α.map (normalizeBlock (serviceFloor p))) := by
  simp only [gapOutput, blockOutput, serviceTransition, PMF.map_bind, PMF.map_comp,
    Function.comp_def, PMF.bind_map]
  congr 1
  funext a
  rw [normalizeService, ← iidBlock_map_nat]
  rw [PMF.map_comp]
  apply pmf_map_congr_support
  intro s hs
  apply normalize_gaps
  intro i
  apply serviceFloor_le_of_mem_support
  intro h0
  have he := iidBlock_apply p s
  rw [Finset.prod_eq_zero (Finset.mem_univ i) h0] at he
  exact hs he

theorem normalized_reference (p : PMF ℕ) (n : ℕ) :
    (iidBlock p n).map (normalizeTime (serviceFloor p)) = iidBlock (normalizeService p) n :=
  iidBlock_map_nat p (fun k => k - serviceFloor p) n

end FifoFeedback
