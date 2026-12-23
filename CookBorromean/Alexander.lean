module

public import CookBorromean.IterationBasics

@[expose] public section

set_option backward.privateInPublic true
set_option backward.isDefEq.respectTransparency false


open Set Filter
open scoped Topology

namespace CookBorromean

noncomputable section

theorem FixedOutsideBall.displacement {h : Space ≃ₜ Space} {R : ℝ}
    (hh : FixedOutsideBall h R) (hR : 0 ≤ R) (x : Space) :
    dist (h x) x ≤ 2 * R := by
  by_cases hx : R < ‖x‖
  · rw [hh x hx, dist_self]
    positivity
  · have hy : ‖h x‖ ≤ R := by
      by_contra! hy
      have he := hh.symm (h x) hy
      rw [h.symm_apply_apply] at he
      exact hx (he.symm ▸ hy)
    have ht := dist_triangle (h x) (0 : Space) x
    rw [dist_zero_right, dist_zero_left] at ht
    linarith only [ht, hy, le_of_not_gt hx]

namespace AmbientIsotopy

private def scaled (h : Space → Space) (tx : unitInterval × Space) : Space :=
  if tx.1.val = 0 then tx.2 else tx.1.val • h (tx.1.val⁻¹ • tx.2)

private theorem dist_scaled {h : Space ≃ₜ Space} {R : ℝ} (hh : FixedOutsideBall h R)
    (hR : 0 ≤ R) (tx : unitInterval × Space) :
    dist tx.2 (scaled h tx) ≤ (2 * R) * tx.1.val := by
  by_cases ht : tx.1.val = 0
  · simp [scaled, ht]
  · rw [scaled, if_neg ht, dist_comm]
    have he : tx.2 = tx.1.val • (tx.1.val⁻¹ • tx.2) := by
      rw [smul_smul, mul_inv_cancel₀ ht, one_smul]
    conv_lhs => enter [2]; rw [he]
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg tx.1.property.1,
      ← dist_eq_norm, mul_comm (2 * R)]
    exact mul_le_mul_of_nonneg_left (hh.displacement hR _) tx.1.property.1

theorem continuous_scaled {h : Space ≃ₜ Space} {R : ℝ}
    (hh : FixedOutsideBall h R) (hR : 0 ≤ R) : Continuous (scaled h) := by
  rw [continuous_iff_continuousAt]
  intro tx
  let τ : unitInterval × Space → ℝ := fun p => p.1.val
  have hτ : Continuous τ := continuous_subtype_val.comp continuous_fst
  by_cases ht : τ tx = 0
  · have hbound : Tendsto (fun p => (2 * R) * τ p) (𝓝 tx) (𝓝 0) := by
      simpa only [ht, mul_zero] using (hτ.continuousAt (x := tx)).tendsto.const_mul (2 * R)
    have hdist : Tendsto (fun p => dist p.2 (scaled h p)) (𝓝 tx) (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
        (fun _ => dist_nonneg) (dist_scaled hh hR)
    have hs := (continuous_snd.continuousAt (x := tx)).tendsto.congr_dist hdist
    simpa only [ContinuousAt, scaled, show tx.1.val = 0 from ht, if_true] using hs
  · have hcont : ContinuousAt (fun p => τ p • h ((τ p)⁻¹ • p.2)) tx :=
      hτ.continuousAt.smul (h.continuous.continuousAt.comp
        ((hτ.continuousAt.inv₀ ht).smul continuous_snd.continuousAt))
    apply hcont.congr
    filter_upwards [hτ.continuousAt.eventually_ne ht] with p hp
    exact (if_neg hp).symm

/-- The Alexander isotopy for an ambient homeomorphism fixed outside a ball. -/
def alexander (h : Space ≃ₜ Space) {R : ℝ} (hh : FixedOutsideBall h R) (hR : 0 ≤ R) :
    AmbientIsotopy where
  toHomeomorph := {
    toFun := fun tx => (tx.1, scaled h tx)
    invFun := fun tx => (tx.1, scaled h.symm tx)
    left_inv := fun tx => by
      apply Prod.ext
      · rfl
      by_cases ht : tx.1.val = 0
      · simp [scaled, ht]
      · change scaled h.symm (tx.1, scaled h tx) = tx.2
        simp only [scaled, ht, if_false, smul_smul, inv_mul_cancel₀ ht, one_smul,
          Homeomorph.symm_apply_apply, mul_inv_cancel₀ ht]
    right_inv := fun tx => by
      apply Prod.ext
      · rfl
      by_cases ht : tx.1.val = 0
      · simp [scaled, ht]
      · change scaled h (tx.1, scaled h.symm tx) = tx.2
        simp only [scaled, ht, if_false, smul_smul, inv_mul_cancel₀ ht, one_smul,
          Homeomorph.apply_symm_apply, mul_inv_cancel₀ ht]
    continuous_toFun := continuous_fst.prodMk (continuous_scaled hh hR)
    continuous_invFun := continuous_fst.prodMk (continuous_scaled hh.symm hR) }
  preservesTime _ _ := rfl
  startsAtIdentity x := by change scaled h (0, x) = x; simp [scaled]

@[simp] theorem alexander_end (h : Space ≃ₜ Space) {R : ℝ} (hh : FixedOutsideBall h R)
    (hR : 0 ≤ R) (x : Space) : ((alexander h hh hR).toHomeomorph (1, x)).2 = h x := by
  change scaled h (1, x) = h x
  simp [scaled]

/-- Compose the two ambient homeomorphisms at each common time. -/
def thenApply (A B : AmbientIsotopy) : AmbientIsotopy where
  toHomeomorph := A.toHomeomorph.trans B.toHomeomorph
  preservesTime t x := by
    change (B.toHomeomorph (A.toHomeomorph (t, x))).1 = t
    rw [show A.toHomeomorph (t, x) = (t, (A.toHomeomorph (t, x)).2) from Prod.ext (A.preservesTime t x) rfl,
      B.preservesTime]
  startsAtIdentity x := by
    have he : A.toHomeomorph (0, x) = (0, x) :=
      Prod.ext (A.preservesTime 0 x) (A.startsAtIdentity x)
    change (B.toHomeomorph (A.toHomeomorph (0, x))).2 = x
    rw [he, B.startsAtIdentity]

theorem thenApply_imageAtEnd (A B : AmbientIsotopy) (s : Set Space) :
    (A.thenApply B).imageAtEnd s = B.imageAtEnd (A.imageAtEnd s) := by
  unfold imageAtEnd
  rw [image_image]
  apply image_congr
  intro x _
  change (B.toHomeomorph (A.toHomeomorph (1, x))).2 =
    (B.toHomeomorph (1, (A.toHomeomorph (1, x)).2)).2
  congr 2
  exact Prod.ext (A.preservesTime 1 x) rfl

end AmbientIsotopy

theorem IsUnknot.move_of_fixedOutside {P : EmbeddedCircle} (hP : IsUnknot P)
    (h : Space ≃ₜ Space) {R : ℝ} (hh : FixedOutsideBall h R) : IsUnknot (P.move h) := by
  obtain ⟨A, hA⟩ := hP
  have hf : FixedOutsideBall h (max 0 R) := fun x hx => hh x ((le_max_right 0 R).trans_lt hx)
  let B := AmbientIsotopy.alexander h hf (le_max_left 0 R)
  refine ⟨A.thenApply B, ?_⟩
  rw [AmbientIsotopy.thenApply_imageAtEnd, hA, EmbeddedCircle.carrier_move]
  exact image_congr fun x _ => AmbientIsotopy.alexander_end h hf _ x

end
end CookBorromean
