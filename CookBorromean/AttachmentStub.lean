module

public import CookBorromean.RoutedChart
public import CookBorromean.AffineClamp
public import Mathlib.Order.Interval.Set.Infinite

@[expose] public section

set_option backward.privateInPublic true
set_option backward.isDefEq.respectTransparency false


open Set

namespace CookBorromean

noncomputable section

def transverseLine : Set Space := {x | x 0 = 0 ∧ x 2 = 0}

/-- Near a regular point the curve is exactly an affine line. -/
def RegularPoint (P : EmbeddedCircle) (p : Space) : Prop :=
  ∃ e : Space ≃ᵃ[ℝ] Space, ∃ O : Set Space, IsOpen O ∧ e 0 = p ∧ p ∈ O ∧
    ∀ x, e x ∈ O → (e x ∈ P.carrier ↔ x ∈ transverseLine)

def attachmentPoints (P : EmbeddedCircle) (Z : Set Space) : Set Space :=
  {p ∈ P.carrier \ Z | RegularPoint P p}

private theorem axis_y (t : ℝ) : point 0 t 0 ∈ transverseLine := by
  simp [transverseLine]

theorem attachmentPoints_infinite {P : EmbeddedCircle} {Z O : Set Space} (hZ : IsClosed Z)
    (ho : IsOpen O) (hne : (O ∩ attachmentPoints P Z).Nonempty) :
    (O ∩ attachmentPoints P Z).Infinite := by
  obtain ⟨p, hpO, hp⟩ := hne
  obtain ⟨e, U, hU, he, hpU, hline⟩ := hp.2
  let g : ℝ → Space := fun t => e (point 0 t 0)
  have hg : Continuous g := e.continuous_of_finiteDimensional.comp
    (continuous_point continuous_const continuous_id continuous_const)
  have hg0 : g 0 = p := by
    change e (point 0 0 0) = p
    have hzero : point 0 0 0 = (0 : Space) := by apply point_ext <;> simp
    rw [hzero, he]
  have ho' : IsOpen (g ⁻¹' ((O ∩ U) \ Z)) := ((ho.inter hU).sdiff hZ).preimage hg
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp ho' 0 (by
    change g 0 ∈ (O ∩ U) \ Z
    rw [hg0]
    exact ⟨⟨hpO, hpU⟩, hp.1.2⟩)
  have hinj : Function.Injective g := fun a b h => by
    simpa using congrArg (fun x : Space => x 1) (e.injective h)
  apply ((Ioo_infinite (show -r < r by linarith)).image hinj.injOn).mono
  rintro _ ⟨t, ht, rfl⟩
  have ht' : t ∈ Metric.ball (0 : ℝ) r := by simpa [Metric.mem_ball, Real.dist_eq, abs_lt] using ht
  have htU : g t ∈ (O ∩ U) \ Z := hsub ht'
  refine ⟨htU.1.1, ⟨(hline _ htU.1.2).mpr (axis_y t), htU.2⟩, ?_⟩
  let E := (AffineEquiv.constVAdd ℝ Space (point 0 t 0)).trans e
  refine ⟨E, U, hU, ?_, htU.1.2, ?_⟩
  · change e (point 0 t 0 + 0) = _
    rw [add_zero]
  · intro x hx
    change e (point 0 t 0 + x) ∈ U at hx
    change e (point 0 t 0 + x) ∈ P.carrier ↔ x ∈ transverseLine
    rw [hline _ hx]
    change 0 + x 0 = 0 ∧ 0 + x 2 = 0 ↔ x 0 = 0 ∧ x 2 = 0
    simp

/-- A finite family of infinite sets admits distinct representatives. -/
theorem exists_distinct_choices {ι α : Type*} [Fintype ι] [Nonempty α]
    (S : ι → Set α) (hs : ∀ i, (S i).Infinite) :
    ∃ f : ι → α, Function.Injective f ∧ ∀ i, f i ∈ S i := by
  classical
  have hh (T : Finset ι) : ∃ f : ι → α, Set.InjOn f T ∧ ∀ i ∈ T, f i ∈ S i := by
    induction T using Finset.induction_on with
    | empty => exact ⟨fun _ => Classical.choice inferInstance, by simp, by simp⟩
    | @insert j T hj ih =>
      obtain ⟨f, hf, hm⟩ := ih
      obtain ⟨x, hx, hxt⟩ := (hs j).exists_notMem_finset (T.image f)
      refine ⟨Function.update f j x, ?_, ?_⟩
      · intro a ha b hb hab
        change a ∈ insert j T at ha
        change b ∈ insert j T at hb
        by_cases haj : a = j
        · subst a
          by_cases hbj : b = j
          · exact hbj.symm
          · have hb' := (Finset.mem_insert.mp hb).resolve_left hbj
            rw [Function.update_self, Function.update_of_ne hbj] at hab
            exact (hxt (Finset.mem_image.mpr ⟨b, hb', hab.symm⟩)).elim
        · have ha' := (Finset.mem_insert.mp ha).resolve_left haj
          by_cases hbj : b = j
          · subst b
            rw [Function.update_self, Function.update_of_ne haj] at hab
            exact (hxt (Finset.mem_image.mpr ⟨a, ha', hab⟩)).elim
          · have hb' := (Finset.mem_insert.mp hb).resolve_left hbj
            rw [Function.update_of_ne haj, Function.update_of_ne hbj] at hab
            exact hf ha' hb' hab
      · intro i hi
        by_cases he : i = j
        · subst i
          rwa [Function.update_self]
        · rw [Function.update_of_ne he]
          exact hm i ((Finset.mem_insert.mp hi).resolve_left he)
  obtain ⟨f, hf, hm⟩ := hh Finset.univ
  exact ⟨f, fun a b => hf (Finset.mem_univ a) (Finset.mem_univ b), fun i => hm i (Finset.mem_univ i)⟩

def axialGuard : Set Space := segment ℝ (point (-1) 0 0) (point 2 0 0)

theorem axialGuard_eq : axialGuard = (fun t : ℝ => point t 0 0) '' Icc (-1) 2 := by
  let f := (LinearMap.toSpanSingleton ℝ Space (point 1 0 0)).toAffineMap
  have he (t : ℝ) : f t = point t 0 0 := by
    change t • point 1 0 0 = point t 0 0
    apply point_ext <;> simp
  have hh := image_segment (𝕜 := ℝ) f (-1) 2
  rw [segment_eq_Icc (by norm_num : (-1 : ℝ) ≤ 2)] at hh
  simpa only [axialGuard, he] using hh.symm

theorem axialGuard_subset_box : axialGuard ⊆ Detour.box := by
  rw [axialGuard_eq]
  rintro _ ⟨t, ht, rfl⟩
  exact ⟨by simpa using ht, by simp, by simp⟩

private theorem transverseLine_inter_box : transverseLine ∩ Detour.box = Detour.transverseSegment := by
  ext x
  constructor
  · rintro ⟨hx, hb⟩
    refine ⟨x 1, hb.2.1, ?_⟩
    apply point_ext
    · simpa using hx.1.symm
    · simp
    · simpa using hx.2.symm
  · rintro ⟨t, ht, rfl⟩
    exact ⟨axis_y t, by simpa [Detour.box, ht]⟩

/-- The initial affine stub can be placed in an arbitrarily small open
neighborhood of a regular point. -/
theorem exists_affineStub {P : EmbeddedCircle} {p : Space} (hp : RegularPoint P p)
    {U : Set Space} (hU : IsOpen U) (hpU : p ∈ U) :
    ∃ e : Space ≃ᵃ[ℝ] Space, e 0 = p ∧ e '' Detour.box ⊆ U ∧
      e ⁻¹' P.carrier ∩ Detour.box = Detour.transverseSegment := by
  obtain ⟨e, O, hO, he, hpo, hline⟩ := hp
  have h : IsOpen (e ⁻¹' (O ∩ U)) :=
    (hO.inter hU).preimage e.continuous_of_finiteDimensional
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp h 0 (by exact ⟨he.symm ▸ hpo, he.symm ▸ hpU⟩)
  let t := r / 16
  have ht : 0 < t := by dsimp [t]; positivity
  let hscale := AffineEquiv.homothetyUnitsMulHom (0 : Space) (Units.mk0 t ht.ne')
  let E := hscale.trans e
  have heval (x : Space) : E x = e (t • x) := by
    change e (hscale x) = _
    rw [AffineEquiv.coe_homothetyUnitsMulHom_apply, AffineMap.homothety_apply]
    simp
  have hbox (x : Space) (hx : x ∈ Detour.box) : e (t • x) ∈ O ∩ U := by
    apply hsub
    let Q : Blocking.Cube := ⟨fun _ => -1, 3, by norm_num⟩
    have hbox : Detour.box ⊆ Q.carrier := by
      intro y hy i
      fin_cases i
      · obtain ⟨hl, hu⟩ := hy.1
        simp [Q, Blocking.Cube.upper]
        exact ⟨hl, by linarith⟩
      · exact ⟨hy.2.1.1, hy.2.1.2.trans (by norm_num [Q, Blocking.Cube.upper])⟩
      · exact ⟨hy.2.2.1, hy.2.2.2.trans (by norm_num [Q, Blocking.Cube.upper])⟩
    have h0 : (0 : Space) ∈ Q.carrier := fun i => by norm_num [Q, Blocking.Cube.upper]
    have hnorm : ‖x‖ ≤ 9 := by
      have hh := Q.dist_le (hbox hx) h0
      norm_num [Q] at hh
      simpa only [dist_zero_right] using hh
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    exact (mul_le_mul_of_nonneg_left hnorm ht.le).trans_lt (by dsimp [t]; linarith)
  refine ⟨E, by rw [heval, smul_zero, he], ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [heval]
    exact (hbox x hx).2
  · rw [← transverseLine_inter_box]
    ext x
    refine and_congr_left fun hx => ?_
    change E x ∈ P.carrier ↔ x ∈ transverseLine
    rw [heval, hline _ (hbox x hx).1]
    change t * x 0 = 0 ∧ t * x 2 = 0 ↔ x 0 = 0 ∧ x 2 = 0
    simp [ht.ne']

private def thinLinear (t : ℝ) (ht : t ≠ 0) : Space ≃ₗ[ℝ] Space :=
  let e := WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)
  (e.trans (LinearEquiv.piCongrRight (fun i => realScaleEquiv (E := ℝ)
    (if i = 0 then 1 else t) (by split <;> simp [ht])))).trans e.symm

private theorem thin_apply (t : ℝ) (ht : t ≠ 0) (x : Space) (i : Fin 3) :
    thinLinear t ht x i = (if i = 0 then 1 else t) * x i := rfl

private theorem thin_mem_box {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) {x : Space} (hx : x ∈ Detour.box) :
    thinLinear t ht.ne' x ∈ Detour.box := by
  change thinLinear t ht.ne' x 0 ∈ Icc (-1) 2 ∧ thinLinear t ht.ne' x 1 ∈ Icc (-1) 1 ∧
    thinLinear t ht.ne' x 2 ∈ Icc (-1) 1
  simp only [thin_apply, if_true, if_neg (by decide : (1 : Fin 3) ≠ 0),
    if_neg (by decide : (2 : Fin 3) ≠ 0), one_mul]
  refine ⟨hx.1, ?_, ?_⟩
  · have hy := abs_le.mpr hx.2.1
    apply abs_le.mp
    rw [abs_mul, abs_of_pos ht]
    exact mul_le_one₀ ht₁ (abs_nonneg _) hy
  · have hz := abs_le.mpr hx.2.2
    apply abs_le.mp
    rw [abs_mul, abs_of_pos ht]
    exact mul_le_one₀ ht₁ (abs_nonneg _) hz

private theorem thin_mem_transverse {t : ℝ} (ht : t ≠ 0) {x : Space} :
    thinLinear t ht x ∈ transverseLine ↔ x ∈ transverseLine := by
  simp [transverseLine, thin_apply, ht]

/-- Thinning the stub transversely preserves its guard and transverse
intersection and puts the whole box in any open neighborhood of the guard. -/
theorem exists_thinStub (P : EmbeddedCircle) (e : Space ≃ᵃ[ℝ] Space)
    (hJ : e ⁻¹' P.carrier ∩ Detour.box = Detour.transverseSegment)
    {U : Set Space} (hU : IsOpen U) (hguard : e '' axialGuard ⊆ U) :
    ∃ E : Space ≃ᵃ[ℝ] Space, E '' Detour.box ⊆ U ∧
      E ⁻¹' P.carrier ∩ Detour.box = Detour.transverseSegment ∧
      ∀ t : ℝ, E (point t 0 0) = e (point t 0 0) := by
  have hK : IsCompact axialGuard := by
    rw [axialGuard, ← Path.range_segment]
    exact isCompact_range (Path.segment _ _).continuous
  obtain ⟨r, hr, hsub⟩ := hK.exists_thickening_subset_open
    (hU.preimage e.continuous_of_finiteDimensional) (fun x hx => hguard (mem_image_of_mem _ hx))
  let t := min 1 (r / 4)
  have ht : 0 < t := lt_min zero_lt_one (by positivity)
  have ht₁ : t ≤ 1 := min_le_left _ _
  let A := thinLinear t ht.ne'
  let E := A.toAffineEquiv.trans e
  refine ⟨E, ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    change A x ∈ e ⁻¹' U
    apply hsub
    let a := point (x 0) 0 0
    have ha : a ∈ axialGuard := by rw [axialGuard_eq]; exact ⟨x 0, hx.1, rfl⟩
    apply Metric.ball_subset_thickening ha r
    have hdist : dist (A x) a ≤ 2 * t := by
      rw [EuclideanSpace.dist_eq, Real.sqrt_le_iff, Fin.sum_univ_three]
      refine ⟨by positivity, ?_⟩
      change dist (A x 0) (a 0) ^ 2 + dist (A x 1) (a 1) ^ 2 + dist (A x 2) (a 2) ^ 2 ≤ _
      simp only [A, thin_apply, if_true, if_neg (by decide : (1 : Fin 3) ≠ 0),
        if_neg (by decide : (2 : Fin 3) ≠ 0), a, point_x, point_y, point_z, one_mul,
        dist_self, zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_add, Real.dist_eq, sub_zero, sq_abs]
      have hy := (sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr (abs_le.mpr hx.2.1)
      have hz := (sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr (abs_le.mpr hx.2.2)
      rw [sq_abs] at hy hz
      nlinarith only [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hy),
        mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hz), sq_nonneg t]
    have ht' : t ≤ r / 4 := min_le_right _ _
    exact hdist.trans_lt (by linarith)
  · rw [← transverseLine_inter_box]
    ext x
    refine and_congr_left fun hx => ?_
    have ha := thin_mem_box ht ht₁ hx
    have h (y : Space) (hy : y ∈ Detour.box) : e y ∈ P.carrier ↔ y ∈ transverseLine := by
      have he : e y ∈ P.carrier ∧ y ∈ Detour.box ↔ y ∈ transverseLine ∧ y ∈ Detour.box := by
        change y ∈ e ⁻¹' P.carrier ∩ Detour.box ↔ y ∈ transverseLine ∩ Detour.box
        rw [hJ, transverseLine_inter_box]
      exact ⟨fun hh => (he.mp ⟨hh, hy⟩).1, fun hh => (he.mpr ⟨hh, hy⟩).1⟩
    change e (A x) ∈ P.carrier ↔ x ∈ transverseLine
    exact (h _ ha).trans (thin_mem_transverse ht.ne')
  · intro s
    change e (A (point s 0 0)) = _
    apply congrArg e
    apply point_ext <;> simp [A, thin_apply]

end
end CookBorromean
