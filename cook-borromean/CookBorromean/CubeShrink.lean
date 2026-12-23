module

public import CookBorromean.AffineClamp
public import Mathlib.Topology.MetricSpace.Thickening

@[expose] public section

set_option backward.privateInPublic true
set_option backward.isDefEq.respectTransparency false


open Set Filter
open scoped Topology BigOperators

namespace CookBorromean

noncomputable section

/-- An ambient PL homeomorphism fixed on the complement of a set. -/
structure RelativePL (U : Set Space) where
  homeo : Space ≃ₜ Space
  affine : Blocking.AffineCover homeo
  fixes : ∀ x, x ∉ U → homeo x = x

namespace RelativePL

def refl (U : Set Space) : RelativePL U :=
  ⟨Homeomorph.refl Space, Blocking.AffineCover.identity, fun _ _ => rfl⟩

def trans {U : Set Space} (h k : RelativePL U) : RelativePL U where
  homeo := h.homeo.trans k.homeo
  affine := h.affine.comp k.affine
  fixes x hx := by change k.homeo (h.homeo x) = x; rw [h.fixes x hx, k.fixes x hx]

def symm {U : Set Space} (h : RelativePL U) : RelativePL U :=
  ⟨h.homeo.symm, h.affine.symm, AmbientPatch.symm_fixes h.fixes⟩

def mono {U V : Set Space} (h : RelativePL U) (hs : U ⊆ V) : RelativePL V :=
  ⟨h.homeo, h.affine, fun x hx => h.fixes x fun h => hx (hs h)⟩

def conjugate {U : Set Space} (h : RelativePL U) (e : Space ≃ₜ Space)
    (C : Blocking.AffineCover e) : RelativePL (e '' U) where
  homeo := (e.symm.trans h.homeo).trans e
  affine := (C.symm.comp h.affine).comp C
  fixes x hx := by
    change e (h.homeo (e.symm x)) = x
    rw [h.fixes _ (fun hy => hx ⟨e.symm x, hy, e.apply_symm_apply x⟩), e.apply_symm_apply]

def patch {ι : Type*} {V : ι → Set Space} (h : ∀ i, RelativePL (V i)) (L : List ι) :
    RelativePL (⋃ i, V i) where
  homeo := AmbientPatch.homeomorphs (fun i => (h i).homeo) L
  affine := AmbientPatch.affineCover_homeomorphs _ (fun i => (h i).affine) L
  fixes x hx := by
    rw [AmbientPatch.homeomorphs_apply]
    exact AmbientPatch.maps_eq_self (fun i => (h i).fixes) _ fun i _ hy =>
      hx (mem_iUnion.mpr ⟨i, hy⟩)

theorem patch_eq {ι : Type*} {V : ι → Set Space} (h : ∀ i, RelativePL (V i))
    (hd : Pairwise fun i j => Disjoint (V i) (V j)) {L : List ι} (hL : L.Nodup)
    {i : ι} (hi : i ∈ L) {x : Space} (hx : x ∈ V i) :
    (patch h L).homeo x = (h i).homeo x := by
  change AmbientPatch.homeomorphs (fun i => (h i).homeo) L x = _
  rw [AmbientPatch.homeomorphs_apply]
  exact AmbientPatch.maps_eq_local hd (fun i => (h i).fixes)
    (fun i => AmbientPatch.homeomorph_mapsTo (h i).fixes) hL hi hx

end RelativePL

namespace Blocking

private def scaleDisplacement (v : Space) (k : ℝ) (i : Fin 3) : Space →ᵃ[ℝ] ℝ :=
  (k - 1) • ((EuclideanSpace.projₗ i).toAffineMap - AffineMap.const ℝ Space (v i))

private theorem scaleDisplacement_bound (v : Space) {k : ℝ} (hk₀ : 1 - 1 / 6 ≤ k) (hk : k ≤ 1)
    (i : Fin 3) (x y : Space) :
    |scaleDisplacement v k i x - scaleDisplacement v k i y| ≤ (1 / 6) * dist x y := by
  change |(k - 1) * (x i - v i) - (k - 1) * (y i - v i)| ≤ _
  rw [show (k - 1) * (x i - v i) - (k - 1) * (y i - v i) = (k - 1) * (x i - y i) by ring,
    abs_mul, abs_of_nonpos (sub_nonpos.mpr hk)]
  exact mul_le_mul (by linarith) (coordinate_abs_sub_le x y i) (abs_nonneg _) (by positivity)

theorem Cube.abs_coord_sub_le_width (Q : Cube) {x y : Space} (hx : x ∈ Q.carrier)
    (hy : y ∈ Q.carrier) (i : Fin 3) : |x i - y i| ≤ Q.width := by
  obtain ⟨hxl, hxu⟩ := hx i
  obtain ⟨hyl, hyu⟩ := hy i
  unfold Cube.upper at hxu hyu
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem Cube.homothety_mem (Q : Cube) {x v : Space} (hx : x ∈ Q.carrier) (hv : v ∈ Q.carrier)
    {k : ℝ} (hk : k ∈ Icc 0 1) : AffineMap.homothety v k x ∈ Q.carrier := by
  intro i
  have he : AffineMap.homothety v k x i = k * x i + (1 - k) * v i := by
    rw [AffineMap.homothety_apply]
    change k * (x i - v i) + v i = _
    ring
  rw [he]
  obtain ⟨hxl, hxu⟩ := hx i
  obtain ⟨hvl, hvu⟩ := hv i
  constructor
  · nlinarith [mul_nonneg hk.1 (sub_nonneg.mpr hxl),
      mul_nonneg (sub_nonneg.mpr hk.2) (sub_nonneg.mpr hvl)]
  · nlinarith [mul_nonneg hk.1 (sub_nonneg.mpr hxu),
      mul_nonneg (sub_nonneg.mpr hk.2) (sub_nonneg.mpr hvu)]

/-- Perform a small homothety on the whole inner cube and fix the outside of
its collar. Repeating this move gives any required small size. -/
theorem exists_collar_squeeze (Q : Cube) {v : Space} (hv : v ∈ Q.carrier)
    {d : ℝ} (hd : 0 ≤ d) {k : ℝ} (hk₀ : 1 - 1 / 6 ≤ k) (hk₁ : k ≤ 1)
    (hk : (1 - k) * Q.width ≤ d / 6) :
    ∃ h : RelativePL (Q.enlarge d hd).core,
      EqOn h.homeo (AffineMap.homothety v k) Q.carrier := by
  let D := Q.enlarge d hd
  let f := scaleDisplacement v k
  have hf := scaleDisplacement_bound v hk₀ hk₁
  refine ⟨⟨AffineClamp.extend D f hf, AffineClamp.extendCover D f hf,
    fun x hx => AffineClamp.extend_fixes D f hf hx⟩, ?_⟩
  intro x hx
  rw [AffineClamp.extend_exact D f hf]
  · ext i
    rw [AffineMap.homothety_apply]
    change x i + (k - 1) * (x i - v i) = k * (x i - v i) + v i
    ring
  · intro i
    have he : |f i x| ≤ (1 - k) * Q.width := by
      change |(k - 1) * (x i - v i)| ≤ _
      rw [abs_mul, abs_of_nonpos (sub_nonpos.mpr hk₁), neg_sub]
      exact mul_le_mul_of_nonneg_left (Q.abs_coord_sub_le_width hx hv i) (sub_nonneg.mpr hk₁)
    have hc := AffineClamp.le_cap D x (d := d) (fun j => by
      obtain ⟨hl, hu⟩ := hx j
      change Q.lower j - d + d ≤ x j ∧ x j + d ≤ Q.lower j - d + (Q.width + 2 * d)
      unfold Cube.upper at hu
      exact ⟨by linarith, by linarith⟩)
    exact he.trans (hk.trans (by simpa [div_eq_mul_inv, mul_comm] using hc))

theorem exists_collar_squeeze_pow (Q : Cube) {v : Space} (hv : v ∈ Q.carrier)
    {d : ℝ} (hd : 0 ≤ d) {k : ℝ} (hk₀ : 1 - 1 / 6 ≤ k) (hk₁ : k ≤ 1)
    (hk : (1 - k) * Q.width ≤ d / 6) (n : ℕ) :
    ∃ h : RelativePL (Q.enlarge d hd).core,
      EqOn h.homeo (AffineMap.homothety v (k ^ n)) Q.carrier := by
  obtain ⟨h, hh⟩ := exists_collar_squeeze Q hv hd hk₀ hk₁ hk
  have hk' : 0 ≤ k := by linarith
  induction n with
  | zero =>
    exact ⟨RelativePL.refl _, fun x _ => by simp [RelativePL.refl]⟩
  | succ n ih =>
    obtain ⟨g, hg⟩ := ih
    refine ⟨g.trans h, fun x hx => ?_⟩
    change h.homeo (g.homeo x) = _
    rw [hg hx, hh (Q.homothety_mem hx hv ⟨pow_nonneg hk' _, pow_le_one₀ hk' hk₁⟩),
      ← AffineMap.homothety_mul_apply, pow_succ']
    
/-- Any positive contraction factor is obtained by finitely many collar moves. -/
theorem exists_collar_squeeze_scale (Q : Cube) {v : Space} (hv : v ∈ Q.carrier)
    {d : ℝ} (hd : 0 < d) {s : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1) :
    ∃ h : RelativePL (Q.enlarge d hd.le).core,
      EqOn h.homeo (AffineMap.homothety v s) Q.carrier := by
  let η := min (1 / 6 : ℝ) (d / (6 * Q.width))
  have hη : 0 < η := lt_min (by norm_num) (div_pos hd (mul_pos (by norm_num) Q.width_pos))
  have hη₁ : η ≤ 1 / 6 := min_le_left _ _
  have hηd : η * Q.width ≤ d / 6 := by
    have hh : η ≤ d / (6 * Q.width) := min_le_right _ _
    have hp : 0 < 6 * Q.width := mul_pos (by norm_num) Q.width_pos
    have hh' := (le_div_iff₀ hp).mp hh
    nlinarith only [hh']
  let k := 1 - η
  have hk₀ : 1 - 1 / 6 ≤ k := by dsimp [k]; linarith
  have hk : 0 < k := by linarith
  have hk₁ : k < 1 := by dsimp [k]; linarith
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one hk.le hk₁
  have hex : ∃ n : ℕ, k ^ n ≤ s := ((hp.eventually (gt_mem_nhds hs)).mono fun _ h => h.le).exists
  let n := Nat.find hex
  have hn : k ^ n ≤ s := Nat.find_spec hex
  cases h : n with
  | zero =>
    rw [h, pow_zero] at hn
    have he : s = 1 := le_antisymm hs₁ hn
    subst s
    exact ⟨RelativePL.refl _, fun x _ => by simp [RelativePL.refl]⟩
  | succ m =>
    have hm : s ≤ k ^ m := (lt_of_not_ge (Nat.find_min hex (show m < n by omega))).le
    have hpm : 0 < k ^ m := pow_pos hk _
    let t := s / k ^ m
    have htk : k ≤ t := (le_div_iff₀ hpm).mpr (by
      rw [mul_comm]
      simpa only [h, pow_succ] using hn)
    have ht₁ : t ≤ 1 := (div_le_one hpm).mpr hm
    have hc : (1 - k) * Q.width ≤ d / 6 := by simpa [k] using hηd
    have hct : (1 - t) * Q.width ≤ d / 6 :=
      (mul_le_mul_of_nonneg_right (sub_le_sub_left htk _) Q.width_pos.le).trans hc
    obtain ⟨g, hg⟩ := exists_collar_squeeze_pow Q hv hd.le hk₀ hk₁.le hc m
    obtain ⟨f, hf⟩ := exists_collar_squeeze Q hv hd.le (hk₀.trans htk) ht₁ hct
    refine ⟨g.trans f, fun x hx => ?_⟩
    change f.homeo (g.homeo x) = _
    rw [hg hx, hf (Q.homothety_mem hx hv ⟨hpm.le, pow_le_one₀ hk.le hk₁.le⟩),
      ← AffineMap.homothety_mul_apply, show t * k ^ m = s from div_mul_cancel₀ _ hpm.ne']

theorem Cube.core_nonempty (Q : Cube) : Q.core.Nonempty := by
  let v := AffineClamp.assemble (fun i => Q.lower i + Q.width / 2)
  refine ⟨v, fun i => ?_⟩
  change Q.lower i < Q.lower i + Q.width / 2 ∧
    Q.lower i + Q.width / 2 < Q.lower i + Q.width
  exact ⟨by linarith [Q.width_pos], by linarith [Q.width_pos]⟩

/-- An enlarged cube fits in any open neighborhood of its compact carrier. -/
theorem Cube.exists_enlarge_subset (Q : Cube) {O : Set Space} (ho : IsOpen O)
    (hQ : Q.carrier ⊆ O) : ∃ d : ℝ, ∃ hd : 0 < d, (Q.enlarge d hd.le).carrier ⊆ O := by
  obtain ⟨r, hr, hth⟩ := Q.isCompact_carrier.exists_thickening_subset_open ho hQ
  let d := r / 6
  have hd : 0 < d := by dsimp [d]; positivity
  refine ⟨d, hd, fun x hx => hth ?_⟩
  let y := AffineClamp.assemble (fun i => max (Q.lower i) (min (Q.upper i) (x i)))
  have hy : y ∈ Q.carrier := fun i => ⟨le_max_left _ _, max_le
    (le_add_of_nonneg_right Q.width_pos.le) (min_le_left _ _)⟩
  have habs (i : Fin 3) : |x i - y i| ≤ d := by
    obtain ⟨hl, hu⟩ := hx i
    change Q.lower i - d ≤ x i at hl
    change x i ≤ Q.lower i - d + (Q.width + 2 * d) at hu
    have hqu : Q.lower i ≤ Q.upper i := le_add_of_nonneg_right Q.width_pos.le
    change |x i - max (Q.lower i) (min (Q.upper i) (x i))| ≤ d
    rcases le_total (x i) (Q.lower i) with h | h
    · rw [max_eq_left ((min_le_right _ _).trans h)]
      exact abs_le.mpr ⟨by linarith, by linarith [hd]⟩
    · rcases le_total (x i) (Q.upper i) with h' | h'
      · rw [min_eq_right h', max_eq_right h, sub_self, abs_zero]
        exact hd.le
      · rw [min_eq_left h', max_eq_right hqu]
        unfold Cube.upper at h' ⊢
        exact abs_le.mpr ⟨by linarith [hd], by linarith⟩
  have hh : dist x y ≤ 3 * d := by
    rw [EuclideanSpace.dist_eq, Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    calc
      _ ≤ ∑ _i : Fin 3, d ^ 2 := Finset.sum_le_sum fun i _ => by
        rw [Real.dist_eq]
        exact (sq_le_sq₀ (abs_nonneg _) hd.le).mpr (habs i)
      _ ≤ _ := by simp; nlinarith [sq_nonneg d]
  exact Metric.ball_subset_thickening hy r (show dist x y < r from
    hh.trans_lt (by dsimp [d]; linarith))

end Blocking
end
end CookBorromean
