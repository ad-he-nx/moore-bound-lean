module

public import CookBorromean.Alexander
public import CookBorromean.PlacementBasics

@[expose] public section

set_option backward.privateInPublic true
set_option backward.isDefEq.respectTransparency false


open Filter Set
open scoped Topology

namespace CookBorromean

noncomputable section

namespace PolygonalUnknot

private abbrev Plane := ℝ × ℝ

private def euclid (x : Plane) : ℝ := ‖Complex.equivRealProdCLM.symm x‖

private theorem sup_le_euclid (x : Plane) : ‖x‖ ≤ euclid x := by
  have h := Complex.equivRealProd_apply_le (Complex.equivRealProdCLM.symm x)
  change ‖Complex.equivRealProdCLM (Complex.equivRealProdCLM.symm x)‖ ≤ euclid x at h
  rwa [Complex.equivRealProdCLM.apply_symm_apply] at h

private theorem euclid_le (x : Plane) : euclid x ≤ 2 * ‖x‖ := by
  let z := Complex.equivRealProdCLM.symm x
  have hz₁ : z.re = x.1 := congrArg Prod.fst (Complex.equivRealProdCLM.apply_symm_apply x)
  have hz₂ : z.im = x.2 := congrArg Prod.snd (Complex.equivRealProdCLM.apply_symm_apply x)
  have h := Complex.norm_le_abs_re_add_abs_im z
  rw [hz₁, hz₂] at h
  exact h.trans (by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, two_mul]
    exact add_le_add (le_max_left _ _) (le_max_right _ _))

private def gauge (t : unitInterval) (x : Plane) : ℝ :=
  (1 - t.val) * ‖x‖ + t.val * euclid x

private theorem continuous_gauge : Continuous (fun tx : unitInterval × Plane => gauge tx.1 tx.2) := by
  unfold gauge euclid
  exact (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
    continuous_snd.norm).add ((continuous_subtype_val.comp continuous_fst).mul
    (Complex.equivRealProdCLM.symm.continuous.comp continuous_snd).norm))

private theorem gauge_bounds (t : unitInterval) (x : Plane) :
    ‖x‖ ≤ gauge t x ∧ gauge t x ≤ 2 * ‖x‖ := by
  unfold gauge
  obtain ⟨ht₀, ht₁⟩ := t.property
  exact ⟨by linarith only [mul_le_mul_of_nonneg_left (sup_le_euclid x) ht₀],
    by nlinarith only [mul_le_mul_of_nonneg_left (euclid_le x) ht₀,
      mul_nonneg (sub_nonneg.mpr ht₁) (norm_nonneg x)]⟩

private theorem gauge_pos {t : unitInterval} {x : Plane} (hx : x ≠ 0) : 0 < gauge t x :=
  (norm_pos_iff.mpr hx).trans_le (gauge_bounds t x).1

private theorem gauge_smul (t : unitInterval) {r : ℝ} (hr : 0 ≤ r) (x : Plane) :
    gauge t (r • x) = r * gauge t x := by
  unfold gauge euclid
  rw [Complex.equivRealProdCLM.symm.map_smul, norm_smul, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hr]
  ring

private def factor (inv : Bool) (t : unitInterval) (x : Plane) : ℝ :=
  if inv then ‖x‖ / gauge t x else gauge t x / ‖x‖

private def radial (inv : Bool) (tx : unitInterval × Plane) : Plane :=
  factor inv tx.1 tx.2 • tx.2

private theorem factor_pos (inv : Bool) (t : unitInterval) {x : Plane} (hx : x ≠ 0) :
    0 < factor inv t x := by
  unfold factor
  split
  · exact div_pos (norm_pos_iff.mpr hx) (gauge_pos hx)
  · exact div_pos (gauge_pos hx) (norm_pos_iff.mpr hx)

private theorem factor_le (inv : Bool) (t : unitInterval) (x : Plane) : factor inv t x ≤ 2 := by
  by_cases hx : x = 0
  · subst x
    cases inv <;> simp [factor, gauge, euclid]
  · cases inv
    · exact (div_le_iff₀ (norm_pos_iff.mpr hx)).mpr (gauge_bounds t x).2
    · exact (div_le_iff₀ (gauge_pos hx)).mpr ((gauge_bounds t x).1.trans (by linarith [(gauge_pos (t := t) hx).le]))

private theorem factor_smul (inv : Bool) (t : unitInterval) {r : ℝ} (hr : 0 < r) (x : Plane) :
    factor inv t (r • x) = factor inv t x := by
  unfold factor
  rw [gauge_smul t hr.le, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  split <;> rw [mul_div_mul_left _ _ hr.ne']

private theorem radial_inverse (inv : Bool) (t : unitInterval) (x : Plane) :
    radial (!inv) (t, radial inv (t, x)) = x := by
  by_cases hx : x = 0
  · subst x
    simp [radial]
  · have hr := factor_pos inv t hx
    change factor (!inv) t (factor inv t x • x) • (factor inv t x • x) = x
    rw [factor_smul _ _ hr, smul_smul]
    have hnorm : ‖x‖ ≠ 0 := (norm_pos_iff.mpr hx).ne'
    have hg : gauge t x ≠ 0 := (gauge_pos hx).ne'
    have he : factor (!inv) t x * factor inv t x = 1 := by
      cases inv <;> dsimp [factor] <;> field_simp
    rw [he, one_smul]

private theorem radial_bound (inv : Bool) (tx : unitInterval × Plane) :
    ‖radial inv tx‖ ≤ 2 * ‖tx.2‖ := by
  by_cases hx : tx.2 = 0
  · simp [radial, hx]
  · rw [radial, norm_smul, Real.norm_eq_abs, abs_of_pos (factor_pos inv tx.1 hx)]
    exact mul_le_mul_of_nonneg_right (factor_le inv tx.1 tx.2) (norm_nonneg _)

private theorem continuous_radial (inv : Bool) : Continuous (radial inv) := by
  rw [continuous_iff_continuousAt]
  intro tx
  by_cases hx : tx.2 = 0
  · have hlim : Tendsto (fun p : unitInterval × Plane => 2 * ‖p.2‖) (𝓝 tx) (𝓝 0) := by
      simpa only [hx, norm_zero, mul_zero] using
        (continuous_snd.continuousAt (x := tx)).tendsto.norm.const_mul (2 : ℝ)
    have h : Tendsto (fun p => ‖radial inv p‖) (𝓝 tx) (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
        (fun _ => norm_nonneg _) (radial_bound inv)
    have hzero : radial inv tx = 0 := by simp [radial, hx]
    rw [ContinuousAt, hzero]
    exact tendsto_zero_iff_norm_tendsto_zero.mpr h
  · unfold radial factor
    cases inv
    · exact (continuous_gauge.continuousAt.div continuous_snd.norm.continuousAt
        (norm_pos_iff.mpr hx).ne').smul continuous_snd.continuousAt
    · exact (continuous_snd.norm.continuousAt.div continuous_gauge.continuousAt
        (gauge_pos hx).ne').smul continuous_snd.continuousAt

private def plane (x : Space) : Plane := (x 0, x 1)

private def lift (inv : Bool) (tx : unitInterval × Space) : Space :=
  let y := radial inv (tx.1, plane tx.2)
  point y.1 y.2 (tx.2 2)

private theorem lift_plane (inv : Bool) (t : unitInterval) (x : Space) :
    plane (lift inv (t, x)) = radial inv (t, plane x) := by
  simp [plane, lift]

private theorem lift_inverse (inv : Bool) (t : unitInterval) (x : Space) :
    lift (!inv) (t, lift inv (t, x)) = x := by
  have h := lift_plane (!inv) t (lift inv (t, x))
  rw [lift_plane inv, radial_inverse] at h
  apply point_ext
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h
  · simp [lift]

private theorem continuous_lift (inv : Bool) : Continuous (lift inv) := by
  have hp : Continuous plane := (continuous_coordinate 0).prodMk (continuous_coordinate 1)
  have h := (continuous_radial inv).comp (continuous_fst.prodMk (hp.comp continuous_snd))
  exact continuous_point h.fst h.snd ((continuous_coordinate 2).comp continuous_snd)

private theorem lift_zero (x : Space) : lift false (0, x) = x := by
  have h (u : Plane) : radial false (0, u) = u := by
    by_cases hu : u = 0
    · simp [hu, radial]
    · have hn := (norm_pos_iff.mpr hu).ne'
      simp [radial, factor, gauge, hn]
  simp [lift, h, plane]

private def squareIsotopy : AmbientIsotopy where
  toHomeomorph := {
    toFun := fun tx => (tx.1, lift false tx)
    invFun := fun tx => (tx.1, lift true tx)
    left_inv := fun tx => Prod.ext rfl (lift_inverse false tx.1 tx.2)
    right_inv := fun tx => Prod.ext rfl (lift_inverse true tx.1 tx.2)
    continuous_toFun := continuous_fst.prodMk (continuous_lift false)
    continuous_invFun := continuous_fst.prodMk (continuous_lift true) }
  preservesTime _ _ := rfl
  startsAtIdentity := lift_zero

private def endpoint : Space ≃ₜ Space where
  toFun x := lift false (1, x)
  invFun x := lift true (1, x)
  left_inv := lift_inverse false 1
  right_inv := lift_inverse true 1
  continuous_toFun := (continuous_lift false).comp (continuous_const.prodMk continuous_id)
  continuous_invFun := (continuous_lift true).comp (continuous_const.prodMk continuous_id)

private def square : Set Space := {x | ‖plane x‖ = 1 ∧ x 2 = 0}

private theorem norm_euclid_eq {x : Space} (hx : x 2 = 0) : euclid (plane x) = ‖x‖ := by
  let z := Complex.equivRealProdCLM.symm (plane x)
  have hz₁ : z.re = x 0 := congrArg Prod.fst (Complex.equivRealProdCLM.apply_symm_apply (plane x))
  have hz₂ : z.im = x 1 := congrArg Prod.snd (Complex.equivRealProdCLM.apply_symm_apply (plane x))
  change ‖z‖ = ‖x‖
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  change Complex.normSq z = ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 + ‖x 2‖ ^ 2
  rw [Complex.normSq_apply, hz₁, hz₂, hx]
  simp only [Real.norm_eq_abs, sq_abs, abs_zero]
  ring

private theorem norm_radial_end (x : Plane) : ‖radial false (1, x)‖ = euclid x := by
  by_cases hx : x = 0
  · simp [hx, radial, euclid]
  · rw [radial, norm_smul, Real.norm_eq_abs, abs_of_pos (factor_pos false 1 hx)]
    change (gauge 1 x / ‖x‖) * ‖x‖ = _
    rw [div_mul_cancel₀ _ (norm_pos_iff.mpr hx).ne']
    simp [gauge]

private theorem endpoint_image : endpoint '' roundCircle 0 1 = square := by
  have hround (x : Space) : x ∈ roundCircle 0 1 ↔ euclid (plane x) = 1 ∧ x 2 = 0 := by
    change (dist x 0 = 1 ∧ x 2 = 0) ↔ _
    rw [dist_zero_right]
    exact and_congr_left (fun hz => by rw [norm_euclid_eq hz])
  have he (x : Space) : endpoint x ∈ square ↔ x ∈ roundCircle 0 1 := by
    rw [hround]
    change ‖plane (lift false (1, x))‖ = 1 ∧ lift false (1, x) 2 = 0 ↔ _
    rw [lift_plane, norm_radial_end]
    simp [lift]
  exact Subset.antisymm (by rintro _ ⟨x, hx, rfl⟩; exact (he x).mpr hx)
    (fun y hy => ⟨endpoint.symm y, (he _).mp (by simpa only [endpoint.apply_symm_apply]), endpoint.apply_symm_apply y⟩)

private def side (i : Fin 2) (k : ℝ) (t : ℝ) : Space :=
  if i = 0 then point k t 0 else point t k 0

private theorem side_eq (i : Fin 2) (k : ℝ) :
    segment ℝ (side i k (-1)) (side i k 1) = (side i k) '' Icc (-1) 1 := by
  let d : Space := if i = 0 then point 0 1 0 else point 1 0 0
  let f : ℝ →ᵃ[ℝ] Space := (LinearMap.toSpanSingleton ℝ Space d).toAffineMap +
    AffineMap.const ℝ ℝ (side i k 0)
  have he (t : ℝ) : f t = side i k t := by
    change t • d + side i k 0 = side i k t
    fin_cases i <;> apply point_ext <;> simp [side, d]
  have hs := image_segment (𝕜 := ℝ) f (-1) 1
  rw [segment_eq_Icc (by norm_num : (-1 : ℝ) ≤ 1)] at hs
  simpa only [he] using hs.symm

private theorem square_polygonal :
    ∃ u v : Fin 4 → Space, square = ⋃ i, segment ℝ (u i) (v i) := by
  let J := Fin 2 × Bool
  let k (b : Bool) : ℝ := if b then 1 else -1
  let e : J ≃ Fin 4 := Fintype.equivFinOfCardEq (by decide)
  let u (j : Fin 4) := side (e.symm j).1 (k (e.symm j).2) (-1)
  let v (j : Fin 4) := side (e.symm j).1 (k (e.symm j).2) 1
  refine ⟨u, v, ?_⟩
  have he (j : Fin 4) : segment ℝ (u j) (v j) =
      side (e.symm j).1 (k (e.symm j).2) '' Icc (-1) 1 := side_eq _ _
  simp_rw [he]
  ext x
  constructor
  · intro hx
    have hn : max |x 0| |x 1| = 1 := hx.1
    have h₀ : |x 0| ≤ 1 := (le_max_left _ _).trans hn.le
    have h₁ : |x 1| ≤ 1 := (le_max_right _ _).trans hn.le
    have hh : (∃ b : Bool, x 0 = k b) ∨ ∃ b : Bool, x 1 = k b := by
      have hsign (a : ℝ) (h : |a| = 1) : ∃ b : Bool, a = k b := by
        rcases le_or_gt 0 a with ha | ha
        · exact ⟨true, by simpa [k, abs_of_nonneg ha] using h⟩
        · have hn : -a = 1 := by simpa [abs_of_neg ha] using h
          exact ⟨false, by simp [k]; linarith⟩
      rcases le_total |x 0| |x 1| with h | h
      · exact Or.inr (hsign _ ((max_eq_right h).symm.trans hn))
      · exact Or.inl (hsign _ ((max_eq_left h).symm.trans hn))
    rcases hh with ⟨b, hb⟩ | ⟨b, hb⟩
    · refine mem_iUnion.mpr ⟨e (0, b), x 1, abs_le.mp h₁, ?_⟩
      rw [e.symm_apply_apply]
      apply point_ext <;> simp [side, hb, hx.2]
    · refine mem_iUnion.mpr ⟨e (1, b), x 0, abs_le.mp h₀, ?_⟩
      rw [e.symm_apply_apply]
      apply point_ext <;> simp [side, hb, hx.2]
  · intro hx
    obtain ⟨j, t, ht, rfl⟩ := mem_iUnion.mp hx
    have ht' : |t| ≤ 1 := abs_le.mpr ht
    let i := (e.symm j).1
    let b := (e.symm j).2
    have hk : |k b| = 1 := by cases b <;> norm_num [k]
    change max |side i (k b) t 0| |side i (k b) t 1| = 1 ∧ side i (k b) t 2 = 0
    by_cases hi : i = 0
    · simp [side, hi, hk, max_eq_left ht']
    · simp [side, hi, hk, max_eq_right ht']

/-- An embedded polygonal unknot, obtained by a radial ambient isotopy from
the round unit circle to the boundary of a square. -/
theorem exists_polygonal_unknot : ∃ P : EmbeddedCircle, IsPolygonal P ∧ IsUnknot P := by
  let C : EmbeddedCircle := ⟨roundParam 0 1, roundParam_isEmbedding 0 zero_lt_one⟩
  let P := C.move endpoint
  have hC : C.carrier = roundCircle 0 1 := range_roundParam 0 zero_lt_one
  have hP : P.carrier = square := by
    rw [EmbeddedCircle.carrier_move, hC, endpoint_image]
  obtain ⟨u, v, huv⟩ := square_polygonal
  refine ⟨P, ⟨4, u, v, hP.trans huv⟩, squareIsotopy, ?_⟩
  change endpoint '' roundCircle 0 1 = P.carrier
  exact endpoint_image.trans hP.symm

end PolygonalUnknot
end
end CookBorromean
