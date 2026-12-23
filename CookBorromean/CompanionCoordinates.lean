module

public import CookBorromean.BlockingSamples

@[expose] public section

set_option backward.privateInPublic true
set_option backward.isDefEq.respectTransparency false


/-! A small scalar perturbation on a compact box extends to the ambient space
by an infimum of Lipschitz cones. Finite nets yield piecewise affine charts. -/

open Set
open scoped NNReal

namespace CookBorromean.Blocking

noncomputable section

set_option maxHeartbeats 1000000

private abbrev V := Fin 3 → ℝ
private abbrev toV := EuclideanSpace.equiv (Fin 3) ℝ
private def κ : ℝ≥0 := 1 / 8

private theorem toV_lip : LipschitzWith 1 toV := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => by
    exact PiLp.norm_apply_le (x - y) i

private def cone (q : V → ℝ) (a x : V) : ℝ := q a + κ * dist a x

private theorem cone_lip (q : V → ℝ) (a : V) : LipschitzWith κ (cone q a) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [cone, Real.dist_eq, add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg κ.coe_nonneg]
  exact mul_le_mul_of_nonneg_left
    (by simpa only [dist_comm a x, dist_comm a y] using abs_dist_sub_le x y a) κ.coe_nonneg

private def envelope (q : V → ℝ) (S : Set V) (x : V) : ℝ :=
  sInf ((fun a => cone q a x) '' S)

private theorem cone_bddBelow {q : V → ℝ} {S : Set V} (hS : IsCompact S)
    (hq : LipschitzOnWith κ q S) (x : V) :
    BddBelow ((fun a => cone q a x) '' S) :=
  (hS.image_of_continuousOn (hq.continuousOn.add (continuousOn_const.mul
    (continuous_id.dist continuous_const).continuousOn))).bddBelow

private theorem envelope_lip {q : V → ℝ} {S : Set V} (hS : IsCompact S) (hne : S.Nonempty)
    (hq : LipschitzOnWith κ q S) : LipschitzWith κ (envelope q S) := by
  apply LipschitzWith.of_dist_le_mul
  have h (x y : V) : envelope q S x ≤ envelope q S y + κ * dist x y := by
    rw [← sub_le_iff_le_add]
    apply le_csInf (hne.image _)
    rintro _ ⟨a, ha, rfl⟩
    have hle : envelope q S x ≤ cone q a x :=
      csInf_le (cone_bddBelow hS hq x) (mem_image_of_mem _ ha)
    have hcone := le_of_abs_le ((cone_lip q a).dist_le_mul x y)
    change _ ≤ cone q a y
    linarith
  intro x y
  rw [Real.dist_eq, abs_le]
  have hy := h y x
  rw [dist_comm y x] at hy
  exact ⟨by linarith, by linarith [h x y]⟩

private theorem envelope_eqOn {q : V → ℝ} {S : Set V} (hS : IsCompact S)
    (hq : LipschitzOnWith κ q S) : EqOn (envelope q S) q S := by
  intro x hx
  apply le_antisymm
  · simpa [cone] using! csInf_le (cone_bddBelow hS hq x) (mem_image_of_mem (fun a => cone q a x) hx)
  · apply le_csInf ((show S.Nonempty from ⟨x, hx⟩).image _)
    rintro _ ⟨a, ha, rfl⟩
    have hh := hq.dist_le_mul x hx a ha
    rw [Real.dist_eq] at hh
    have hh' := le_of_abs_le hh
    change _ ≤ q a + κ * dist a x
    rw [dist_comm a x]
    linarith

private def affineEnvelope (q : V → ℝ) {A : Finset V} (hA : A.Nonempty) (x : Space) : ℝ :=
  A.inf' hA (fun a => cone q a (toV x))

private theorem affineEnvelope_lip (q : V → ℝ) {A : Finset V} (hA : A.Nonempty) :
    LipschitzWith κ (affineEnvelope q hA) := by
  apply LipschitzWith.of_dist_le_mul
  have h (x y : Space) : affineEnvelope q hA x ≤ affineEnvelope q hA y + κ * dist x y := by
    obtain ⟨a, ha, he⟩ := Finset.exists_mem_eq_inf' hA (fun a => cone q a (toV y))
    change affineEnvelope q hA x ≤ (A.inf' hA (fun a => cone q a (toV y))) + _
    rw [he]
    have hx : affineEnvelope q hA x ≤ cone q a (toV x) := Finset.inf'_le _ ha
    have hl := ((cone_lip q a).comp toV_lip).dist_le_mul x y
    simp only [Function.comp_apply, mul_one, Real.dist_eq] at hl
    linarith [le_of_abs_le hl]
  intro x y
  rw [Real.dist_eq, abs_le]
  have hy := h y x
  rw [dist_comm y x] at hy
  exact ⟨by linarith, by linarith [h x y]⟩

private theorem exists_envelope_approx {q : V → ℝ} {S : Set V} (hS : IsCompact S)
    (hne : S.Nonempty) (hq : LipschitzOnWith κ q S) {η : ℝ} (hη : 0 < η) :
    ∃ (A : Finset V) (hA : A.Nonempty), ∀ x,
      |affineEnvelope q hA x - envelope q S (toV x)| ≤ η := by
  obtain ⟨U, hU, hfin, hcover⟩ := hS.finite_cover_balls hη
  let A := hfin.toFinset
  have hA : A.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    obtain ⟨a, ha, _⟩ := mem_iUnion₂.mp (hcover hx)
    exact ⟨a, hfin.mem_toFinset.mpr ha⟩
  refine ⟨A, hA, fun x => ?_⟩
  have hlow : envelope q S (toV x) ≤ affineEnvelope q hA x := by
    apply Finset.le_inf' hA
    intro a ha
    exact csInf_le (cone_bddBelow hS hq _) (mem_image_of_mem _ (hU (hfin.mem_toFinset.mp ha)))
  rw [abs_of_nonneg (sub_nonneg.mpr hlow), sub_le_iff_le_add, ← sub_le_iff_le_add']
  apply le_csInf (hne.image _)
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨p, hp, hpa⟩ := mem_iUnion₂.mp (hcover ha)
  have hpA : p ∈ A := hfin.mem_toFinset.mpr hp
  have hd : dist a p < η := hpa
  have hh := hq.dist_le_mul p (hU hp) a ha
  rw [Real.dist_eq] at hh
  have hle : affineEnvelope q hA x ≤ cone q p (toV x) := Finset.inf'_le _ hpA
  unfold cone at hle ⊢
  norm_num [κ] at hh hle ⊢
  change affineEnvelope q hA x ≤ q a + 1 / 8 * dist a (toV x) + η
  change affineEnvelope q hA x ≤ q p + 1 / 8 * dist p (toV x) at hle
  rw [dist_comm a p] at hd
  linarith [dist_triangle p a (toV x), le_of_abs_le hh]

private abbrev FaceIndex := Fin 3 × Bool

private def face (q : V → ℝ) (a : V) (i : FaceIndex) : Space →ᵃ[ℝ] ℝ :=
  let c : ℝ := if i.2 then κ else -κ
  (c • EuclideanSpace.projₗ i.1).toAffineMap + AffineMap.const ℝ Space (q a - c * a i.1)

private theorem face_apply (q : V → ℝ) (a : V) (i : FaceIndex) (x : Space) :
    face q a i x = q a + (if i.2 then (κ : ℝ) else -κ) * (x i.1 - a i.1) := by
  change _ * x i.1 + (q a - _ * a i.1) = _
  ring

private theorem face_lip (q : V → ℝ) (a : V) (i : FaceIndex) : LipschitzWith κ (face q a i) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, face_apply, face_apply, add_sub_add_left_eq_sub, ← mul_sub]
  have h : (x i.1 - a i.1) - (y i.1 - a i.1) = x i.1 - y i.1 := by ring
  rw [h, abs_mul]
  cases i.2 <;> simp [abs_of_nonneg κ.coe_nonneg] <;>
    exact mul_le_mul_of_nonneg_left (coordinate_abs_sub_le x y i.1) κ.coe_nonneg

private theorem face_le_cone (q : V → ℝ) (a : V) (i : FaceIndex) (x : Space) :
    face q a i x ≤ cone q a (toV x) := by
  rw [face_apply]
  unfold cone
  have h : |x i.1 - a i.1| ≤ dist a (toV x) := by
    rw [dist_comm, dist_eq_norm, ← Real.norm_eq_abs]
    exact norm_le_pi_norm ((toV x) - a) i.1
  apply add_le_add_right
  cases i.2
  · rw [if_neg (by simp), neg_mul, ← mul_neg]
    exact mul_le_mul_of_nonneg_left ((neg_le_abs _).trans h) κ.coe_nonneg
  · rw [if_pos (by simp)]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans h) κ.coe_nonneg

private theorem exists_face_eq (q : V → ℝ) (a : V) (x : Space) :
    ∃ i, face q a i x = cone q a (toV x) := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i : Fin 3 => |x i - a i|)
  have hnorm : dist a (toV x) = |x i - a i| := by
    rw [dist_comm, dist_eq_norm]
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr
      intro j
      rw [Real.norm_eq_abs, ← hi]
      exact Finset.le_sup' (fun j : Fin 3 => |x j - a j|) (Finset.mem_univ j)
    · exact norm_le_pi_norm ((toV x) - a) i
  by_cases h : 0 ≤ x i - a i
  · refine ⟨(i, true), ?_⟩
    rw [face_apply, cone, hnorm, abs_of_nonneg h]
    rfl
  · refine ⟨(i, false), ?_⟩
    rw [face_apply, cone, hnorm, abs_of_nonpos (le_of_not_ge h)]
    change q a + -(κ : ℝ) * _ = _
    ring

private theorem scalar_lip {f : Space → ℝ} (hf : LipschitzWith κ f) :
    LipschitzWith (1 / 2) (fun x => f x • diagonal) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm, ← sub_smul, norm_smul, ← dist_eq_norm]
  have h := hf.dist_le_mul x y
  have h' := mul_le_mul h norm_diagonal (norm_nonneg _) (by positivity : 0 ≤ (κ : ℝ) * dist x y)
  norm_num [κ] at h' ⊢
  linarith [dist_nonneg (x := x) (y := y)]

private def branch (q : V → ℝ) (a : V) (i : FaceIndex) : Space →ᵃ[ℝ] Space :=
  AffineMap.id ℝ Space + (AffineMap.lineMap 0 diagonal).comp (face q a i)

private theorem branch_apply (q : V → ℝ) (a : V) (i : FaceIndex) (x : Space) :
    branch q a i x = x + face q a i x • diagonal := by
  simp [branch, AffineMap.lineMap_apply_module']

private def branchEquiv (q : V → ℝ) (a : V) (i : FaceIndex) : Space ≃ᵃ[ℝ] Space :=
  AffineEquiv.ofBijective (φ := branch q a i) (by
    let H := nearIdentity _ (scalar_lip (face_lip q a i))
    have he : (branch q a i : Space → Space) = H := funext (branch_apply q a i)
    exact he ▸ H.bijective)

private def affineChart (q : V → ℝ) {A : Finset V} (hA : A.Nonempty) : Space ≃ₜ Space :=
  nearIdentity _ (scalar_lip (affineEnvelope_lip q hA))

private def affineChart_cover (q : V → ℝ) {A : Finset V} (hA : A.Nonempty) :
    AffineCover (affineChart q hA) where
  Piece := ↥A × (↥A → FaceIndex)
  finitePieces := inferInstance
  Face := (↥A × FaceIndex) ⊕ ↥A
  finiteFaces := inferInstance
  lower p := Sum.elim (fun j => face q j.1.val j.2) (fun _ => face q p.1.val (p.2 p.1))
  upper p := Sum.elim (fun j => face q j.1.val (p.2 j.1)) (fun j => face q j.val (p.2 j))
  formula p := branchEquiv q p.1.val (p.2 p.1)
  covers x := by
    choose f hf using fun a : ↥A => exists_face_eq q a.val x
    obtain ⟨a, ha, he⟩ := Finset.exists_mem_eq_inf' hA (fun a => cone q a (toV x))
    let j : ↥A := ⟨a, ha⟩
    refine ⟨(j, f), ?_⟩
    rintro (⟨k, i⟩ | k)
    · change face q k.val i x ≤ face q k.val (f k) x
      rw [hf]
      exact face_le_cone q _ _ _
    · change face q j.val (f j) x ≤ face q k.val (f k) x
      rw [hf, hf, ← he]
      exact Finset.inf'_le _ k.property
  agrees p x h := by
    have hf (a : ↥A) : face q a.val (p.2 a) x = cone q a.val (toV x) := by
      obtain ⟨i, hi⟩ := exists_face_eq q a.val x
      exact le_antisymm (face_le_cone q _ _ _) (hi ▸ h (Sum.inl (a, i)))
    have he : affineEnvelope q hA x = face q p.1.val (p.2 p.1) x := by
      apply le_antisymm
      · rw [hf]
        exact Finset.inf'_le _ p.1.property
      · apply Finset.le_inf' hA
        intro a ha
        exact (h (Sum.inr ⟨a, ha⟩)).trans_eq (hf ⟨a, ha⟩)
    change x + affineEnvelope q hA x • diagonal = branch q p.1.val (p.2 p.1) x
    rw [branch_apply, he]

theorem exists_boxCoordinates {q : V → ℝ} {S : Set V} (hS : IsCompact S) (hne : S.Nonempty)
    (hq : LipschitzOnWith κ q S) :
    ∃ D : BoxCoordinates, ∀ x, toV x ∈ S → ∀ i, D.chart x i = x i + q (toV x) := by
  let G := fun x : Space => envelope q S (toV x) • diagonal
  have hG : LipschitzWith (1 / 2) G := scalar_lip
    (by simpa only [mul_one] using! (envelope_lip hS hne hq).comp toV_lip)
  let F := nearIdentity G hG
  refine ⟨⟨F, nearIdentity_lip _ _, nearIdentity_symm_lip _ _, ?_⟩, ?_⟩
  · intro η hη
    obtain ⟨A, hA, happrox⟩ := exists_envelope_approx hS hne hq (show 0 < η / 6 by positivity)
    let H := affineChart q hA
    have hLip : LipschitzWith 2 H.symm := nearIdentity_symm_lip _ (scalar_lip (affineEnvelope_lip q hA))
    let C := affineChart_cover q hA
    have hf (x : Space) : dist (H x) (F x) < η := by
      change dist (x + affineEnvelope q hA x • diagonal) (x + envelope q S (toV x) • diagonal) < η
      rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]
      have h := mul_le_mul (happrox x) norm_diagonal (norm_nonneg _) (by positivity : 0 ≤ η / 6)
      linarith
    refine ⟨H, nearIdentity_lip _ _, hLip, ⟨C⟩, ⟨C.symm⟩, hf, fun y => ?_⟩
    have hh := hLip.dist_le_mul y (H (F.symm y))
    rw [Homeomorph.symm_apply_apply, NNReal.coe_ofNat] at hh
    have ht := hf (F.symm y)
    rw [Homeomorph.apply_symm_apply, dist_comm] at ht
    linarith
  · intro x hx i
    have hi : diagonal i = 1 := by fin_cases i <;> rfl
    have he : envelope q S (toV x) = q (toV x) := envelope_eqOn hS hq hx
    change (x + envelope q S (toV x) • diagonal) i = _
    rw [PiLp.add_apply, PiLp.smul_apply, hi, he, smul_eq_mul, mul_one]

end
end CookBorromean.Blocking
