module

public import FifoFeedback.NormalizeEntropy

@[expose] public section


/-! # Restoring strictly increasing slotted arrivals -/

namespace FifoFeedback

def inflateBlock {n : ℕ} (d : ℕ) (a : Block n) : Block n :=
  fun i => a i + i.val * d

def addToBlock {n : ℕ} (d : ℕ) (s : Block n) : Block n :=
  fun i => s i + d

theorem inflateBlock_strict {n d : ℕ} (hd : 0 < d) {a : Block n} (ha : Monotone a) :
    StrictMono (inflateBlock d a) := by
  intro i j hij
  exact Nat.add_lt_add_of_le_of_lt (ha hij.le) (Nat.mul_lt_mul_of_pos_right hij hd)

theorem inflateBlock_gaps {n d : ℕ} (a s : Block n) :
    departureGaps (departureBlock (inflateBlock d a) (addToBlock d s)) =
      addToBlock d (departureGaps (departureBlock a s)) := by
  have h (j : ℕ) (hj : j ≤ n) :
      departure (extendBlock (inflateBlock d a)) (extendBlock (addToBlock d s)) j =
        departure (extendBlock a) (extendBlock s) j + j * d := by
    rw [← departure_inflate]
    apply departure_congr_prefix
    · intro k hk
      have hkn : k < n := hk.trans_le hj
      rw [show extendBlock (inflateBlock d a) k = inflateBlock d a ⟨k, hkn⟩ from extendBlock_apply _ (⟨k, hkn⟩ : Fin n)]
      change a ⟨k, hkn⟩ + k * d = extendBlock a k + k * d
      rw [show extendBlock a k = a ⟨k, hkn⟩ from extendBlock_apply _ (⟨k, hkn⟩ : Fin n)]
    · intro k hk
      have hkn : k < n := hk.trans_le hj
      rw [show extendBlock (addToBlock d s) k = addToBlock d s ⟨k, hkn⟩ from extendBlock_apply _ (⟨k, hkn⟩ : Fin n)]
      change s ⟨k, hkn⟩ + d = extendBlock s k + d
      rw [show extendBlock s k = s ⟨k, hkn⟩ from extendBlock_apply _ (⟨k, hkn⟩ : Fin n)]
  funext i
  change departureGaps (departureBlock (inflateBlock d a) (addToBlock d s)) i =
    departureGaps (departureBlock a s) i + d
  rw [departureGaps_departureBlock, departureGaps_departureBlock,
    h (i.val + 1) (Nat.succ_le_of_lt i.isLt), h i.val i.isLt.le,
    Nat.add_mul, one_mul]
  have hmono : departure (extendBlock a) (extendBlock s) i.val ≤
      departure (extendBlock a) (extendBlock s) (i.val + 1) :=
    departure_mono (extendBlock a) (extendBlock s) (Nat.le_succ i.val)
  omega

theorem inflateBlock_output (F : PMF ℕ) {n : ℕ} (α : PMF (Block n)) (d : ℕ) :
    gapOutput (F.map (fun k => k + d)) (α.map (inflateBlock d)) =
      (gapOutput F α).map (addToBlock d) := by
  simp only [gapOutput, blockOutput, serviceTransition, PMF.map_bind, PMF.map_comp,
    PMF.bind_map, Function.comp_def]
  congr 1
  funext a
  rw [← iidBlock_map_nat, PMF.map_comp]
  apply congrArg (fun f : Block n → Block n => (iidBlock F n).map f)
  funext s
  exact inflateBlock_gaps a s

theorem exists_strict_original_block {p w : PMF ℕ} (hp0 : p 0 = 0) {n : ℕ}
    {α : PMF (Block n)} (hα : Ordered α)
    (hout : gapOutput (normalizeService p) α = iidBlock (additiveOutput w (normalizeService p)) n) :
    ∃ A : PMF (Block n), (∀ a ∈ A.support, StrictMono a) ∧
      gapOutput p A = iidBlock (additiveOutput w p) n := by
  let d := serviceFloor p
  refine ⟨α.map (inflateBlock d), ?_, ?_⟩
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ha
    exact inflateBlock_strict (serviceFloor_pos hp0) (hα _ hb)
  · conv_lhs => rw [← normalizeService_reinflate p]
    rw [inflateBlock_output, hout]
    change (iidBlock (additiveOutput w (normalizeService p)) n).map
      (fun a i => a i + d) = _
    rw [iidBlock_map_nat _ (fun k => k + d)]
    congr 1
    rw [← additiveOutput_normalize_shift p w, shiftLaw]
    congr 1
    funext k
    exact Nat.add_comm _ _

end FifoFeedback
