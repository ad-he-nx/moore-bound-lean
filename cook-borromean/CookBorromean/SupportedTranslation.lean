module

public import CookBorromean.AmbientPatch

@[expose] public section

set_option backward.privateInPublic true
set_option backward.isDefEq.respectTransparency false


open Set
open scoped NNReal BigOperators

namespace CookBorromean.SupportedTranslation

noncomputable section

private abbrev Branch := Option (Fin 3 × Bool)

private def constant (x : ℝ) : Space →ᵃ[ℝ] ℝ := AffineMap.const ℝ Space x

private def face (c : Space) (r : ℝ) : Branch → Space →ᵃ[ℝ] ℝ
  | none => constant 1
  | some (i, b) => constant 2 -
      ((if b then 1 else -1) / r) • ((EuclideanSpace.projₗ i).toAffineMap - constant (c i))

private theorem face_apply (c : Space) (r : ℝ) (i : Fin 3) (b : Bool) (x : Space) :
    face c r (some (i, b)) x = 2 - ((if b then 1 else -1) / r) * (x i - c i) := rfl

private theorem face_dist (c : Space) {r : ℝ} (hr : 0 < r) (j : Branch) (x y : Space) :
    |face c r j x - face c r j y| ≤ dist x y / r := by
  rcases j with _ | ⟨i, b⟩
  · change |(1 : ℝ) - 1| ≤ _
    simpa using div_nonneg (dist_nonneg (x := x) (y := y)) hr.le
  · rw [face_apply, face_apply]
    have h (a : ℝ) :
        2 - a * (x i - c i) - (2 - a * (y i - c i)) = -a * (x i - y i) := by ring
    rw [h, abs_mul, abs_neg, abs_div, abs_of_pos hr]
    cases b <;> norm_num
    all_goals
      rw [mul_comm r⁻¹, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right (Blocking.coordinate_abs_sub_le x y i) hr.le

private def minimum (c : Space) (r : ℝ) (x : Space) : ℝ :=
  (Finset.univ.image fun j : Branch => face c r j x).min' ⟨1, Finset.mem_image.mpr ⟨none, by simp, rfl⟩⟩

private theorem minimum_le (c : Space) (r : ℝ) (x : Space) (j : Branch) :
    minimum c r x ≤ face c r j x :=
  Finset.min'_le _ _ (Finset.mem_image.mpr ⟨j, by simp, rfl⟩)

private theorem exists_minimum (c : Space) (r : ℝ) (x : Space) :
    ∃ j : Branch, face c r j x = minimum c r x := by
  exact (Finset.mem_image.mp (Finset.min'_mem _ _)).imp fun _ h => h.2

private theorem minimum_eq (c : Space) (r : ℝ) (x : Space) (j : Branch)
    (hj : ∀ k, face c r j x ≤ face c r k x) : minimum c r x = face c r j x := by
  obtain ⟨k, hk⟩ := exists_minimum c r x
  exact le_antisymm (minimum_le c r x j) (hk ▸ hj k)

private def cutoff (c : Space) (r : ℝ) (x : Space) : ℝ := max 0 (minimum c r x)

theorem cutoff_dist (c : Space) {r : ℝ} (hr : 0 < r) (x y : Space) :
    |cutoff c r x - cutoff c r y| ≤ dist x y / r := by
  have h (a b : Space) : minimum c r a - minimum c r b ≤ dist a b / r := by
    obtain ⟨j, hj⟩ := exists_minimum c r b
    rw [← hj]
    exact (sub_le_sub_right (minimum_le c r a j) _).trans
      ((le_abs_self _).trans (face_dist c hr j a b))
  unfold cutoff
  have hh := abs_max_sub_max_le_max (0 : ℝ) (minimum c r x) 0 (minimum c r y)
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg (minimum c r x - minimum c r y))] at hh
  refine hh.trans (abs_le.mpr ⟨?_, h x y⟩)
  have hy := h y x
  rw [dist_comm y x] at hy
  linarith

private theorem cutoff_eq_one (c : Space) {r : ℝ} (hr : 0 < r) {x : Space}
    (hx : dist x c ≤ r) : cutoff c r x = 1 := by
  have h (j : Branch) : 1 ≤ face c r j x := by
    rcases j with _ | ⟨i, b⟩
    · exact le_rfl
    · have hc := (Blocking.coordinate_abs_sub_le x c i).trans hx
      obtain ⟨hl, hu⟩ := abs_le.mp hc
      rw [face_apply]
      have he (a : ℝ) : a / r * (x i - c i) = (a * (x i - c i)) / r := by ring
      rw [he]
      apply (le_sub_comm.mp ?_)
      change _ / r ≤ 2 - 1
      apply (div_le_iff₀ hr).mpr
      cases b
      · change -1 * (x i - c i) ≤ (2 - 1) * r
        linarith
      · change 1 * (x i - c i) ≤ (2 - 1) * r
        linarith
  have he := minimum_eq c r x none h
  rw [cutoff, he]
  norm_num [face, constant]

private theorem coord_bound_dist (c x : Space) {r : ℝ} (hr : 0 < r)
    (h : ∀ i : Fin 3, |x i - c i| ≤ 2 * r) : dist x c ≤ 6 * r := by
  rw [EuclideanSpace.dist_eq, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ ∑ _i : Fin 3, (2 * r) ^ 2 := Finset.sum_le_sum fun i _ => by
      rw [Real.dist_eq]
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 (h i)
    _ ≤ _ := by simp; nlinarith [sq_nonneg r]

private theorem cutoff_eq_zero (c : Space) {r : ℝ} (hr : 0 < r) {x : Space}
    (hx : 6 * r < dist x c) : cutoff c r x = 0 := by
  have hn : ¬ ∀ i : Fin 3, |x i - c i| ≤ 2 * r := fun h =>
    (not_le_of_gt hx) (coord_bound_dist c x hr h)
  obtain ⟨i, hi⟩ := not_forall.mp hn
  have hi' := lt_of_not_ge hi
  have he : ∃ b : Bool, face c r (some (i, b)) x ≤ 0 := by
    rcases le_or_gt 0 (x i - c i) with hs | hs
    · rw [abs_of_nonneg hs] at hi'
      refine ⟨true, ?_⟩
      rw [face_apply]
      change 2 - (1 / r) * (x i - c i) ≤ 0
      apply sub_nonpos.mpr
      convert (le_div_iff₀ hr).mpr hi'.le using 1
      ring
    · rw [abs_of_neg hs] at hi'
      refine ⟨false, ?_⟩
      rw [face_apply]
      change 2 - (-1 / r) * (x i - c i) ≤ 0
      apply sub_nonpos.mpr
      convert (le_div_iff₀ hr).mpr hi'.le using 1
      ring
  obtain ⟨b, hb⟩ := he
  exact max_eq_left ((minimum_le c r x (some (i, b))).trans hb)

theorem displacement_lip {f : Space → ℝ} {r : ℝ} (hr : 0 < r)
    {w : Space} (hw : ‖w‖ ≤ r / 2) (hf : ∀ x y, |f x - f y| ≤ dist x y / r) :
    LipschitzWith (1 / 2) (fun x => f x • w) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]
  have h := mul_le_mul (hf x y) hw (norm_nonneg _) (div_nonneg dist_nonneg hr.le)
  norm_num at ⊢
  calc
    _ ≤ dist x y / r * (r / 2) := h
    _ = (1 / 2) * dist x y := by field_simp

/-- A short translation on the inner ball, supported in the ball of six times its radius. -/
def move (c : Space) {r : ℝ} (hr : 0 < r) {w : Space} (hw : ‖w‖ ≤ r / 2) : Space ≃ₜ Space :=
  Blocking.nearIdentity (fun x => cutoff c r x • w) (displacement_lip hr hw (cutoff_dist c hr))

theorem apply_of_dist_le (c : Space) {r : ℝ} (hr : 0 < r) {w : Space} (hw : ‖w‖ ≤ r / 2)
    {x : Space} (hx : dist x c ≤ r) : move c hr hw x = x + w := by
  simp [move, cutoff_eq_one c hr hx]

theorem apply_of_dist_gt (c : Space) {r : ℝ} (hr : 0 < r) {w : Space} (hw : ‖w‖ ≤ r / 2)
    {x : Space} (hx : 6 * r < dist x c) : move c hr hw x = x := by
  simp [move, cutoff_eq_zero c hr hx]

theorem uniformContinuous_move (c : Space) {r : ℝ} (hr : 0 < r) {w : Space}
    (hw : ‖w‖ ≤ r / 2) : UniformContinuous (move c hr hw) :=
  (Blocking.nearIdentity_lip _ _).uniformContinuous

theorem uniformContinuous_move_symm (c : Space) {r : ℝ} (hr : 0 < r) {w : Space}
    (hw : ‖w‖ ≤ r / 2) : UniformContinuous (move c hr hw).symm :=
  (Blocking.nearIdentity_symm_lip _ _).uniformContinuous

private def affineMove (f : Space →ᵃ[ℝ] ℝ) (w : Space) : Space →ᵃ[ℝ] Space :=
  AffineMap.id ℝ Space + (f.linear.smulRight w).toAffineMap + AffineMap.const ℝ Space (f 0 • w)

private theorem affineMove_apply (f : Space →ᵃ[ℝ] ℝ) (w x : Space) :
    affineMove f w x = x + f x • w := by
  change x + f.linear x • w + f 0 • w = x + f x • w
  rw [add_assoc, ← add_smul]
  congr 2
  exact (congrFun f.decomp x).symm

private def branchMove (c : Space) {r : ℝ} (hr : 0 < r) {w : Space} (hw : ‖w‖ ≤ r / 2)
    (j : Branch) : Space ≃ᵃ[ℝ] Space :=
  AffineEquiv.ofBijective (φ := affineMove (face c r j) w) (by
    let h := Blocking.nearIdentity (fun x => face c r j x • w)
      (displacement_lip hr hw (face_dist c hr j))
    have he : (affineMove (face c r j) w : Space → Space) = h :=
      funext (affineMove_apply (face c r j) w)
    rw [he]
    exact h.bijective)

/-- Closed affine pieces for the compactly supported translation and its collar. -/
def affineCover (c : Space) {r : ℝ} (hr : 0 < r) {w : Space} (hw : ‖w‖ ≤ r / 2) :
    Blocking.AffineCover (move c hr hw) where
  Piece := Branch × Bool
  finitePieces := inferInstance
  Face := Option Branch
  finiteFaces := inferInstance
  lower j
    | none => if j.2 then constant 0 else face c r j.1
    | some _ => face c r j.1
  upper j
    | none => if j.2 then face c r j.1 else constant 0
    | some k => face c r k
  formula j := if j.2 then branchMove c hr hw j.1 else AffineEquiv.refl ℝ Space
  covers x := by
    obtain ⟨j, hj⟩ := exists_minimum c r x
    by_cases h : 0 ≤ face c r j x
    · refine ⟨(j, true), ?_⟩
      rintro (_ | k)
      · exact h
      · exact hj ▸ minimum_le c r x k
    · refine ⟨(j, false), ?_⟩
      rintro (_ | k)
      · exact (lt_of_not_ge h).le
      · exact hj ▸ minimum_le c r x k
  agrees j x h := by
    rcases j with ⟨j, b⟩
    have he : minimum c r x = face c r j x := minimum_eq c r x j (fun k => h (some k))
    cases b
    · have hh : face c r j x ≤ 0 := h none
      simp [move, cutoff, he, max_eq_left hh]
    · have hh : 0 ≤ face c r j x := h none
      change x + cutoff c r x • w = affineMove (face c r j) w x
      rw [affineMove_apply, cutoff, he, max_eq_right hh]

end
end CookBorromean.SupportedTranslation
