module

public import CookBorromean.AmbientPatch
public import CookBorromean.BlockingBoxes

@[expose] public section

set_option backward.privateInPublic true
set_option backward.isDefEq.respectTransparency false


open Set
open scoped NNReal BigOperators

namespace CookBorromean

noncomputable section

/-- Scalar multiplication by a nonzero real is a linear equivalence. -/
def realScaleEquiv {E : Type*} [AddCommGroup E] [Module ℝ E] (r : ℝ) (hr : r ≠ 0) : E ≃ₗ[ℝ] E where
  toFun x := r • x
  invFun x := r⁻¹ • x
  left_inv x := by
    change r⁻¹ • (r • x) = x
    rw [smul_smul, inv_mul_cancel₀ hr, one_smul]
  right_inv x := by
    change r • (r⁻¹ • x) = x
    rw [smul_smul, mul_inv_cancel₀ hr, one_smul]
  map_add' x y := smul_add _ _ _
  map_smul' a x := by
    change r • (a • x) = a • (r • x)
    exact smul_comm _ _ _

/-- A scalar function and its finite affine pieces, with a common Lipschitz bound
for the function and all of its affine formulas. -/
structure ScalarPieces (f : Space → ℝ) (K : ℝ) where
  Piece : Type
  finitePieces : Finite Piece
  Face : Type
  finiteFaces : Finite Face
  lower : Piece → Face → (Space →ᵃ[ℝ] ℝ)
  upper : Piece → Face → (Space →ᵃ[ℝ] ℝ)
  formula : Piece → Space →ᵃ[ℝ] ℝ
  covers : ∀ x, ∃ p, ∀ h, lower p h x ≤ upper p h x
  agrees : ∀ p x, (∀ h, lower p h x ≤ upper p h x) → f x = formula p x
  bound : ∀ x y, |f x - f y| ≤ K * dist x y
  branchBound : ∀ p x y, |formula p x - formula p y| ≤ K * dist x y

namespace ScalarPieces

def ofAffine (f : Space →ᵃ[ℝ] ℝ) {K : ℝ}
    (hb : ∀ x y, |f x - f y| ≤ K * dist x y) : ScalarPieces f K where
  Piece := Unit
  finitePieces := inferInstance
  Face := Empty
  finiteFaces := inferInstance
  lower _ h := h.elim
  upper _ h := h.elim
  formula _ := f
  covers _ := ⟨(), fun h => h.elim⟩
  agrees _ _ _ := rfl
  bound := hb
  branchBound _ := hb

def const (a : ℝ) {K : ℝ} (hK : 0 ≤ K) : ScalarPieces (fun _ => a) K :=
  ofAffine (AffineMap.const ℝ Space a) (fun x y => by
    change |a - a| ≤ _
    simp [mul_nonneg hK (dist_nonneg (x := x) (y := y))])

/-- Affine branch selection at the cut where the two functions agree. -/
private def select {f g : Space → ℝ} {K : ℝ}
    (C : ScalarPieces f K) (D : ScalarPieces g K) (largest : Bool) :
    ScalarPieces (fun x => if largest then max (f x) (g x) else min (f x) (g x)) K where
  Piece := C.Piece × D.Piece × Bool
  finitePieces := by
    letI := C.finitePieces
    letI := D.finitePieces
    infer_instance
  Face := C.Face ⊕ D.Face ⊕ Unit
  finiteFaces := by
    letI := C.finiteFaces
    letI := D.finiteFaces
    infer_instance
  lower p := Sum.elim (C.lower p.1) (Sum.elim (D.lower p.2.1) fun _ =>
    if p.2.2 = largest then D.formula p.2.1 else C.formula p.1)
  upper p := Sum.elim (C.upper p.1) (Sum.elim (D.upper p.2.1) fun _ =>
    if p.2.2 = largest then C.formula p.1 else D.formula p.2.1)
  formula p := if p.2.2 then C.formula p.1 else D.formula p.2.1
  covers x := by
    obtain ⟨p, hp⟩ := C.covers x
    obtain ⟨q, hq⟩ := D.covers x
    rcases le_total (C.formula p x) (D.formula q x) with h | h
    · refine ⟨(p, q, !largest), ?_⟩
      rintro (i | j | u)
      · exact hp i
      · exact hq j
      · cases largest <;> exact h
    · refine ⟨(p, q, largest), ?_⟩
      rintro (i | j | u)
      · exact hp i
      · exact hq j
      · cases largest <;> exact h
  agrees p x h := by
    rcases p with ⟨p, q, b⟩
    have hf := C.agrees p x (fun j => h (.inl j))
    have hg := D.agrees q x (fun j => h (.inr (.inl j)))
    have hj := h (.inr (.inr ()))
    rw [hf, hg]
    cases largest <;> cases b
    · exact min_eq_right hj
    · exact min_eq_left hj
    · exact max_eq_right hj
    · exact max_eq_left hj
  bound x y := by
    cases largest
    · exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le (C.bound x y) (D.bound x y))
    · exact (abs_max_sub_max_le_max _ _ _ _).trans (max_le (C.bound x y) (D.bound x y))
  branchBound p x y := by
    cases p.2.2
    · exact D.branchBound _ x y
    · exact C.branchBound _ x y

def min {f g : Space → ℝ} {K : ℝ} (C : ScalarPieces f K) (D : ScalarPieces g K) :
    ScalarPieces (fun x => min (f x) (g x)) K := select C D false

def max {f g : Space → ℝ} {K : ℝ} (C : ScalarPieces f K) (D : ScalarPieces g K) :
    ScalarPieces (fun x => max (f x) (g x)) K := select C D true

def neg {f : Space → ℝ} {K : ℝ} (C : ScalarPieces f K) : ScalarPieces (fun x => -f x) K where
  Piece := C.Piece
  finitePieces := C.finitePieces
  Face := C.Face
  finiteFaces := C.finiteFaces
  lower := C.lower
  upper := C.upper
  formula j := -C.formula j
  covers := C.covers
  agrees j x hj := congrArg Neg.neg (C.agrees j x hj)
  bound x y := by simpa only [neg_sub_neg, abs_sub_comm, dist_comm y x] using C.bound y x
  branchBound j x y := by
    change |-(C.formula j x) - -(C.formula j y)| ≤ _
    simpa only [neg_sub_neg, abs_sub_comm, dist_comm y x] using C.branchBound j y x

end ScalarPieces

namespace AffineClamp

private abbrev K : ℝ := 1 / 6

def assemble : (Fin 3 → ℝ) →ₗ[ℝ] Space :=
  (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap

@[simp] theorem assemble_apply (v : Fin 3 → ℝ) (i : Fin 3) : assemble v i = v i := rfl

theorem vector_lip {g : Fin 3 → Space → ℝ}
    (h : ∀ i x y, |g i x - g i y| ≤ K * dist x y) :
    LipschitzWith (1 / 2) (fun x => assemble (fun i => g i x)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [EuclideanSpace.dist_eq, Real.sqrt_le_iff]
  change 0 ≤ (1 / 2 : ℝ≥0).toReal * dist x y ∧
    (∑ i : Fin 3, dist (g i x) (g i y) ^ 2) ≤ ((1 / 2 : ℝ≥0).toReal * dist x y) ^ 2
  norm_num
  have hp : 0 ≤ (1 / 6 : ℝ) * dist x y := by positivity
  calc
    _ ≤ ∑ _ : Fin 3, ((1 / 6 : ℝ) * dist x y) ^ 2 := Finset.sum_le_sum fun i _ => by
      rw [Real.dist_eq]
      exact (sq_le_sq₀ (abs_nonneg _) hp).mpr (h i x y)
    _ ≤ _ := by simp; nlinarith [sq_nonneg (dist x y)]

private def formula {g : Fin 3 → Space → ℝ} (C : ∀ i, ScalarPieces (g i) K)
    (p : ∀ i, (C i).Piece) : Space →ᵃ[ℝ] Space :=
  AffineMap.id ℝ Space + assemble.toAffineMap.comp (AffineMap.pi (fun i => (C i).formula (p i)))

private theorem formula_apply {g : Fin 3 → Space → ℝ} (C : ∀ i, ScalarPieces (g i) K)
    (p : ∀ i, (C i).Piece) (x : Space) :
    formula C p x = x + assemble (fun i => (C i).formula (p i) x) := rfl

def move (g : Fin 3 → Space → ℝ) (C : ∀ i, ScalarPieces (g i) K) : Space ≃ₜ Space :=
  Blocking.nearIdentity _ (vector_lip (fun i => (C i).bound))

@[simp] theorem move_apply (g : Fin 3 → Space → ℝ) (C : ∀ i, ScalarPieces (g i) K)
    (x : Space) : move g C x = x + assemble (fun i => g i x) := rfl

def moveCover (g : Fin 3 → Space → ℝ) (C : ∀ i, ScalarPieces (g i) K) :
    Blocking.AffineCover (move g C) where
  Piece := ∀ i, (C i).Piece
  finitePieces := by
    letI (i : Fin 3) : Finite (C i).Piece := (C i).finitePieces
    infer_instance
  Face := Σ i, (C i).Face
  finiteFaces := by
    letI (i : Fin 3) : Finite (C i).Face := (C i).finiteFaces
    infer_instance
  lower p h := (C h.1).lower (p h.1) h.2
  upper p h := (C h.1).upper (p h.1) h.2
  formula p := AffineEquiv.ofBijective (φ := formula C p) (by
    let h := Blocking.nearIdentity _ (vector_lip (fun i => (C i).branchBound (p i)))
    have he : (formula C p : Space → Space) = h := funext (formula_apply C p)
    rw [he]
    exact h.bijective)
  covers x := by
    choose p hp using fun i => (C i).covers x
    exact ⟨p, fun h => hp h.1 h.2⟩
  agrees p x hp := by
    change move g C x = formula C p x
    rw [move_apply, formula_apply]
    congr 2
    funext i
    exact (C i).agrees (p i) x (fun j => hp ⟨i, j⟩)

private def margin (Q : Blocking.Cube) (i : Fin 3) (b : Bool) : Space →ᵃ[ℝ] ℝ :=
  if b then K • (AffineMap.const ℝ Space (Q.upper i) - (EuclideanSpace.projₗ i).toAffineMap)
  else K • ((EuclideanSpace.projₗ i).toAffineMap - AffineMap.const ℝ Space (Q.lower i))

private theorem margin_bound (Q : Blocking.Cube) (i : Fin 3) (b : Bool) (x y : Space) :
    |margin Q i b x - margin Q i b y| ≤ K * dist x y := by
  have hp : 0 ≤ K := by norm_num [K]
  cases b
  · change |K * (x i - Q.lower i) - K * (y i - Q.lower i)| ≤ _
    rw [show K * (x i - Q.lower i) - K * (y i - Q.lower i) = K * (x i - y i) by ring,
      abs_mul, abs_of_nonneg hp]
    exact mul_le_mul_of_nonneg_left (Blocking.coordinate_abs_sub_le x y i) hp
  · change |K * (Q.upper i - x i) - K * (Q.upper i - y i)| ≤ _
    rw [show K * (Q.upper i - x i) - K * (Q.upper i - y i) = K * (y i - x i) by ring,
      abs_mul, abs_of_nonneg hp, abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (Blocking.coordinate_abs_sub_le x y i) hp

private def wall (Q : Blocking.Cube) (i : Fin 3) (x : Space) : ℝ :=
  min (margin Q i false x) (margin Q i true x)

private def wallPieces (Q : Blocking.Cube) (i : Fin 3) : ScalarPieces (wall Q i) K :=
  (ScalarPieces.ofAffine _ (margin_bound Q i false)).min (ScalarPieces.ofAffine _ (margin_bound Q i true))

def cap (Q : Blocking.Cube) (x : Space) : ℝ :=
  max 0 (min (wall Q 0 x) (min (wall Q 1 x) (wall Q 2 x)))

private def capPieces (Q : Blocking.Cube) : ScalarPieces (cap Q) K :=
  (ScalarPieces.const 0 (by norm_num [K])).max
    ((wallPieces Q 0).min ((wallPieces Q 1).min (wallPieces Q 2)))

theorem cap_nonneg (Q : Blocking.Cube) (x : Space) : 0 ≤ cap Q x := le_max_left _ _

theorem cap_eq_zero (Q : Blocking.Cube) {x : Space} (hx : x ∉ Q.core) : cap Q x = 0 := by
  have hh : ∃ i : Fin 3, wall Q i x ≤ 0 := by
    obtain ⟨i, hi⟩ : ∃ i, ¬ (Q.lower i < x i ∧ x i < Q.upper i) := not_forall.mp hx
    refine ⟨i, ?_⟩
    rcases not_and_or.mp hi with hl | hu
    · exact (min_le_left _ _).trans (show K * (x i - Q.lower i) ≤ 0 by
        have := le_of_not_gt hl
        unfold K
        linarith)
    · exact (min_le_right _ _).trans (show K * (Q.upper i - x i) ≤ 0 by
        have := le_of_not_gt hu
        unfold K
        linarith)
  obtain ⟨i, hi⟩ := hh
  unfold cap
  apply max_eq_left
  fin_cases i
  · exact (min_le_left _ _).trans hi
  · exact ((min_le_right _ _).trans (min_le_left _ _)).trans hi
  · exact ((min_le_right _ _).trans (min_le_right _ _)).trans hi

theorem le_cap (Q : Blocking.Cube) (x : Space) {d : ℝ}
    (h : ∀ i : Fin 3, Q.lower i + d ≤ x i ∧ x i + d ≤ Q.upper i) :
    K * d ≤ cap Q x := by
  have hw (i : Fin 3) : K * d ≤ wall Q i x := by
    obtain ⟨hl, hu⟩ := h i
    apply le_min
    · change K * d ≤ K * (x i - Q.lower i)
      unfold K
      linarith
    · change K * d ≤ K * (Q.upper i - x i)
      unfold K
      linarith
  exact (le_min (hw 0) (le_min (hw 1) (hw 2))).trans (le_max_right _ _)

private def clamped (Q : Blocking.Cube) (f : Fin 3 → Space →ᵃ[ℝ] ℝ) (i : Fin 3)
    (x : Space) : ℝ := max (-cap Q x) (min (cap Q x) (f i x))

private def clampedPieces (Q : Blocking.Cube) (f : Fin 3 → Space →ᵃ[ℝ] ℝ)
    (hf : ∀ i x y, |f i x - f i y| ≤ K * dist x y) (i : Fin 3) :
    ScalarPieces (clamped Q f i) K :=
  (capPieces Q).neg.max ((capPieces Q).min (ScalarPieces.ofAffine (f i) (hf i)))

/-- Apply a small affine displacement on the region where it fits in the
collar. Each coordinate is clamped to the available margin. -/
def extend (Q : Blocking.Cube) (f : Fin 3 → Space →ᵃ[ℝ] ℝ)
    (hf : ∀ i x y, |f i x - f i y| ≤ K * dist x y) : Space ≃ₜ Space :=
  move (clamped Q f) (clampedPieces Q f hf)

def extendCover (Q : Blocking.Cube) (f : Fin 3 → Space →ᵃ[ℝ] ℝ)
    (hf : ∀ i x y, |f i x - f i y| ≤ K * dist x y) :
    Blocking.AffineCover (extend Q f hf) :=
  moveCover (clamped Q f) (clampedPieces Q f hf)

theorem extend_fixes (Q : Blocking.Cube) (f : Fin 3 → Space →ᵃ[ℝ] ℝ)
    (hf : ∀ i x y, |f i x - f i y| ≤ K * dist x y) {x : Space} (hx : x ∉ Q.core) :
    extend Q f hf x = x := by
  rw [extend, move_apply]
  have he (i : Fin 3) : clamped Q f i x = 0 := by
    simp [clamped, cap_eq_zero Q hx]
  have h : (fun i => clamped Q f i x) = 0 := funext he
  rw [h, map_zero, add_zero]

theorem extend_exact (Q : Blocking.Cube) (f : Fin 3 → Space →ᵃ[ℝ] ℝ)
    (hf : ∀ i x y, |f i x - f i y| ≤ K * dist x y) {x : Space}
    (hx : ∀ i, |f i x| ≤ cap Q x) :
    extend Q f hf x = x + assemble (fun i => f i x) := by
  rw [extend, move_apply]
  congr 2
  funext i
  obtain ⟨hl, hu⟩ := abs_le.mp (hx i)
  simp [clamped, min_eq_right hu, max_eq_right hl]

end AffineClamp
end
end CookBorromean
