module

public import FifoFeedback.ServiceFloor
public import FifoFeedback.Optimizer
public import FifoFeedback.Support

@[expose] public section


/-! # Translation of the variational optimization by the service floor -/

namespace FifoFeedback

open scoped ENNReal

theorem service_as_shift (p : PMF ℕ) :
    shiftLaw (normalizeService p) (serviceFloor p) = p := by
  rw [shiftLaw, show (fun k : ℕ => serviceFloor p + k) = (fun k => k + serviceFloor p)
    from funext (fun _ => Nat.add_comm _ _)]
  exact normalizeService_reinflate p

theorem normalizeService_mean_finite {p : PMF ℕ} (hp : mean p ≠ ⊤) :
    mean (normalizeService p) ≠ ⊤ := by
  rw [← normalizeService_mean p] at hp
  exact (ENNReal.add_ne_top.mp hp).1

theorem additiveOutput_normalize_shift (p w : PMF ℕ) :
    shiftLaw (additiveOutput w (normalizeService p)) (serviceFloor p) = additiveOutput w p := by
  let F := normalizeService p
  let d := serviceFloor p
  have hh : shiftLaw (additiveOutput w F) d = additiveOutput w (shiftLaw F d) := by
    simp only [shiftLaw, additiveOutput, PMF.map_bind, PMF.map_comp, Function.comp_def]
    congr 1
    funext k
    rw [shiftLaw, PMF.map_comp]
    apply congrArg (fun f : ℕ → ℕ => F.map f)
    funext j
    change d + (k + j) = k + (d + j)
    ac_rfl
  exact hh.trans (congrArg (additiveOutput w) (service_as_shift p))

theorem additiveOutput_normalize_map (p w : PMF ℕ) :
    (additiveOutput w p).map (fun k => k - serviceFloor p) =
      additiveOutput w (normalizeService p) := by
  have h := additiveOutput_normalize_shift p w
  rw [← h, shiftLaw, PMF.map_comp]
  have he : (fun k => k - serviceFloor p) ∘ (fun k => serviceFloor p + k) = id := by
    funext k
    simp
  rw [he, PMF.map_id]

theorem entropy_normalize (p : PMF ℕ) (hp : mean p ≠ ⊤) :
    entropy (normalizeService p) = entropy p := by
  rw [← entropy_shiftLaw (normalizeService p) (normalizeService_mean_finite hp) (serviceFloor p),
    service_as_shift]

theorem entropy_additive_normalize (p w : PMF ℕ) (hp : mean p ≠ ⊤) (hw : mean w ≠ ⊤) :
    entropy (additiveOutput w (normalizeService p)) = entropy (additiveOutput w p) := by
  have hfin : mean (additiveOutput w (normalizeService p)) ≠ ⊤ := by
    rw [mean_additiveOutput]
    exact ENNReal.add_ne_top.mpr ⟨hw, normalizeService_mean_finite hp⟩
  rw [← entropy_shiftLaw _ hfin (serviceFloor p), additiveOutput_normalize_shift]

theorem optimalOutputEntropy_normalize (p : PMF ℕ) (hp : mean p ≠ ⊤) {m : ℝ} (hm : 0 ≤ m) :
    optimalOutputEntropy (normalizeService p) m = optimalOutputEntropy p m := by
  apply le_antisymm
  · obtain ⟨w, hw, hopt⟩ := optimalOutputEntropy_attained (normalizeService p)
      (normalizeService_mean_finite hp) hm
    rw [← hopt, entropy_additive_normalize p w hp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hw)]
    exact entropy_le_optimalOutputEntropy p hp hm hw
  · obtain ⟨w, hw, hopt⟩ := optimalOutputEntropy_attained p hp hm
    rw [← hopt, ← entropy_additive_normalize p w hp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hw)]
    exact entropy_le_optimalOutputEntropy _ (normalizeService_mean_finite hp) hm hw

end FifoFeedback
