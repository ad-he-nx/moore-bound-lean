module

public import CookBorromean.SupportedTranslation
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.UniformSpace.HeineCantor

@[expose] public section

set_option backward.isDefEq.respectTransparency false


open Set

namespace CookBorromean.SupportedTranslation

noncomputable section

/-- An ambient PL map supported in an open corridor, acting as an exact
translation near the source. -/
structure Transport (U : Set Space) (a b : Space) where
  homeo : Space ≃ₜ Space
  affine : Blocking.AffineCover homeo
  uniform : UniformContinuous homeo
  uniformSymm : UniformContinuous homeo.symm
  fixes : ∀ x, x ∉ U → homeo x = x
  support : Set Space
  support_closed : IsClosed support
  support_subset : support ⊆ U
  fixesOffSupport : ∀ x, x ∉ support → homeo x = x
  radius : ℝ
  radius_pos : 0 < radius
  translates : ∀ x, dist x a ≤ radius → homeo x = x + (b - a)

/-- Carry a small neighborhood along a path by a finite sequence of local
PL translations. Self-intersections of the chosen path are allowed. -/
theorem exists_transport {U : Set Space} (hU : IsOpen U) {a b : Space}
    (h : JoinedIn U a b) : Nonempty (Transport U a b) := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨R, hR, hthick⟩ := (isCompact_range p.continuous).exists_cthickening_subset_open
    hU (range_subset_iff.mpr hp)
  let r := R / 6
  have hr : 0 < r := by dsimp [r]; positivity
  let K := Metric.cthickening R (range p)
  have hb (t : unitInterval) : Metric.closedBall (p t) (6 * r) ⊆ K := by
    have he : 6 * r = R := by dsimp [r]; ring
    rw [he]
    exact Metric.closedBall_subset_cthickening (mem_range_self t) R
  obtain ⟨ε, hε, hmod⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous p.continuous) (r / 2) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  let n : ℝ := N + 1
  have hn : 0 < n := by dsimp [n]; positivity
  let sample (j : ℕ) : unitInterval :=
    ⟨min 1 (j / n), le_min zero_le_one (div_nonneg (Nat.cast_nonneg _) hn.le), min_le_left _ _⟩
  have hzero : sample 0 = 0 := by
    apply Subtype.ext
    change min 1 ((0 : ℕ) / n) = 0
    simp
  have hone : sample (N + 1) = 1 := by
    apply Subtype.ext
    change min 1 ((↑(N + 1) : ℝ) / n) = 1
    rw [Nat.cast_add, Nat.cast_one]
    change min 1 (n / n) = 1
    simp [hn.ne']
  have hstep (j : ℕ) : ‖p (sample (j + 1)) - p (sample j)‖ ≤ r / 2 := by
    rw [← dist_eq_norm]
    apply (hmod ?_).le
    rw [Subtype.dist_eq, Real.dist_eq]
    change |min 1 (↑(j + 1) / n) - min 1 (j / n)| < ε
    have hh := abs_min_sub_min_le_max (1 : ℝ) (↑(j + 1) / n) 1 (j / n)
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg (↑(j + 1) / n - (j : ℝ) / n))] at hh
    rw [← sub_div, Nat.cast_add, Nat.cast_one, add_sub_cancel_left,
      abs_of_pos (one_div_pos.mpr hn)] at hh
    simpa only [Nat.cast_add, Nat.cast_one] using hh.trans_lt hN
  let hop (j : ℕ) : Space ≃ₜ Space := move (p (sample j)) hr (hstep j)
  let build : ℕ → Space ≃ₜ Space :=
    Nat.rec (Homeomorph.refl Space) (fun j H => H.trans (hop j))
  have hbuild (j : ℕ) :
      Nonempty (Blocking.AffineCover (build j)) ∧
        UniformContinuous (build j) ∧ UniformContinuous (build j).symm ∧
        (∀ x, x ∉ K → build j x = x) ∧
        ∀ x, dist x a ≤ r → build j x = x + (p (sample j) - a) := by
    induction j with
    | zero =>
      refine ⟨⟨Blocking.AffineCover.identity⟩, uniformContinuous_id, uniformContinuous_id,
        fun _ _ => rfl, fun x _ => ?_⟩
      change x = x + (p (sample 0) - a)
      rw [hzero, p.source, sub_self, add_zero]
    | succ j ih =>
      change Nonempty (Blocking.AffineCover ((build j).trans (hop j))) ∧
        UniformContinuous ((build j).trans (hop j)) ∧
        UniformContinuous ((build j).trans (hop j)).symm ∧ _
      obtain ⟨⟨C⟩, huc, huci, hfix, hexact⟩ := ih
      refine ⟨⟨C.comp (affineCover (p (sample j)) hr (hstep j))⟩,
        (uniformContinuous_move (p (sample j)) hr (hstep j)).comp huc,
        huci.comp (uniformContinuous_move_symm (p (sample j)) hr (hstep j)), ?_, ?_⟩
      · intro x hx
        change hop j (build j x) = x
        rw [hfix x hx]
        exact apply_of_dist_gt _ hr _ (lt_of_not_ge fun h => hx (hb _ h))
      · intro x hx
        change hop j (build j x) = _
        have hh : dist (build j x) (p (sample j)) ≤ r := by
          rw [hexact x hx, dist_eq_norm]
          have he : x + (p (sample j) - a) - p (sample j) = x - a := by abel
          rw [he, ← dist_eq_norm]
          exact hx
        change move (p (sample j)) hr (hstep j) (build j x) = _
        rw [apply_of_dist_le _ hr _ hh, hexact x hx]
        abel
  obtain ⟨⟨C⟩, huc, huci, hf, ht⟩ := hbuild (N + 1)
  refine ⟨⟨build (N + 1), C, huc, huci, fun x hx => hf x (fun hk => hx (hthick hk)),
    K, Metric.isClosed_cthickening, hthick, hf, r, hr, fun x hx => ?_⟩⟩
  simpa only [hone, p.target] using ht x hx

end
end CookBorromean.SupportedTranslation
