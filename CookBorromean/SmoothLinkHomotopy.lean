module

public import CookBorromean.Round6
public import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Topology.TietzeExtension

@[expose] public section

set_option backward.privateInPublic true
set_option backward.isDefEq.respectTransparency false


/-! Smooth approximation of a continuous link homotopy with smooth endpoints. -/

open Set Metric
open scoped ContDiff

namespace CookBorromean

noncomputable section

private def cylinderInclusion (p : unitInterval × Circle) : ℝ × ℂ := (p.1.val, p.2.val)

private theorem cylinder_closedEmbedding : Topology.IsClosedEmbedding cylinderInclusion := by
  have h : Continuous cylinderInclusion :=
    continuous_subtype_val.fst'.prodMk continuous_subtype_val.snd'
  apply h.isClosedEmbedding
  intro p q h
  exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))

private theorem approximate_on_cylinder (f : C(unitInterval × Circle, Space)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : ℝ × ℂ → Space, ContDiff ℝ ∞ g ∧ ∀ p, dist (g (cylinderInclusion p)) (f p) < ε := by
  letI : TietzeExtension Space := TietzeExtension.of_homeo
    (EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph
  obtain ⟨F, hF⟩ := ContinuousMap.exists_extension' cylinder_closedEmbedding f
  let K := range cylinderInclusion
  have hK : IsCompact K := isCompact_range cylinder_closedEmbedding.continuous
  have hU := (hK.cthickening (r := 1)).uniformContinuousOn_of_continuous F.continuous.continuousOn
  obtain ⟨δ, hδ, hnear⟩ := Metric.uniformContinuousOn_iff.mp hU (ε / 2) (half_pos hε)
  obtain ⟨g, hg, hclose⟩ := F.continuous.exists_contDiff_dist_le_of_forall_mem_ball_dist_le
    (lt_min one_pos hδ)
  refine ⟨g, hg, fun p => ?_⟩
  let a := cylinderInclusion p
  have ha : a ∈ K := mem_range_self p
  have he : F a = f p := congrFun hF p
  rw [← he]
  refine (hclose a (ε / 2) (fun x hx => ?_)).trans_lt (half_lt_self hε)
  rw [mem_ball, lt_min_iff] at hx
  exact (hnear x (mem_cthickening_of_dist_le x a 1 K ha hx.1.le) a
    (self_subset_cthickening _ ha) hx.2).le

/-- One common positive separation for all distinct components and all times. -/
theorem LinkHomotopy.exists_uniform_clearance {ι : Type*} [Fintype ι]
    {L U : ι → Loop} (H : LinkHomotopy L U) :
    ∃ δ > 0, ∀ i j, i ≠ j → ∀ t s u, δ < dist (H.component i (t, s)) (H.component j (t, u)) := by
  classical
  let A := {p : ι × ι // p.1 ≠ p.2}
  have bound (p : A) : ∃ δ > 0, ∀ t s u,
      δ ≤ dist (H.component p.val.1 (t, s)) (H.component p.val.2 (t, u)) := by
    let d (q : unitInterval × Circle × Circle) :=
      dist (H.component p.val.1 (q.1, q.2.1)) (H.component p.val.2 (q.1, q.2.2))
    have hd : Continuous d :=
      ((H.component p.val.1).continuous.comp (continuous_fst.prodMk continuous_snd.fst)).dist
      ((H.component p.val.2).continuous.comp (continuous_fst.prodMk continuous_snd.snd))
    obtain ⟨v, ⟨q, rfl⟩, hv⟩ := (isCompact_range hd).exists_isLeast (range_nonempty d)
    refine ⟨d q, dist_pos.mpr fun he => ?_, fun t s u => hv (mem_range_self (t, s, u))⟩
    exact disjoint_left.mp (H.disjointAt q.1 p.property) (mem_range_self q.2.1) ⟨q.2.2, he.symm⟩
  choose d hd hdist using bound
  obtain ⟨δ, hδ, hsmall⟩ := Blocking.exists_pos_lt_finite (Finset.univ : Finset A) d
    (fun a _ => hd a)
  exact ⟨δ, hδ, fun i j hij t s u => (hsmall ⟨(i, j), hij⟩ (Finset.mem_univ _)).trans_le
    (hdist ⟨(i, j), hij⟩ t s u)⟩

/-- If the two endpoints extend smoothly off the circle, replace a continuous
link homotopy by one with the same endpoints that extends smoothly off the
whole time cylinder. Uniform clearance keeps the components disjoint. -/
theorem LinkHomotopy.exists_smooth_relative {ι : Type*} [Fintype ι] {L U : ι → Loop}
    (H : LinkHomotopy L U) (L₀ U₀ : ι → ℂ → Space)
    (hL : ∀ i, ContDiff ℝ ∞ (L₀ i)) (hU : ∀ i, ContDiff ℝ ∞ (U₀ i))
    (eL : ∀ i (z : Circle), L₀ i z = L i z) (eU : ∀ i (z : Circle), U₀ i z = U i z) :
    ∃ (G : LinkHomotopy L U) (F : ι → ℝ × ℂ → Space),
      (∀ i, ContDiff ℝ ∞ (F i)) ∧ ∀ i t z, F i (t.val, z.val) = G.component i (t, z) := by
  obtain ⟨δ, hδ, hsep⟩ := H.exists_uniform_clearance
  have hε : 0 < δ / 8 := by positivity
  choose f hf hclose using fun i => approximate_on_cylinder (H.component i).toContinuousMap hε
  let F (i : ι) (p : ℝ × ℂ) := f i p +
    (1 - p.1) • (L₀ i p.2 - f i (0, p.2)) + p.1 • (U₀ i p.2 - f i (1, p.2))
  have hF (i : ι) : ContDiff ℝ ∞ (F i) := by
    have c (a : ℝ) : ContDiff ℝ ∞ (fun p : ℝ × ℂ => f i (a, p.2)) :=
      (hf i).comp (contDiff_const.prodMk contDiff_snd)
    exact ((hf i).add ((contDiff_const.sub contDiff_fst).smul ((hL i).snd'.sub (c 0)))).add
      (contDiff_fst.smul ((hU i).snd'.sub (c 1)))
  have hbound (i : ι) (t : unitInterval) (z : Circle) :
      dist (F i (t.val, z.val)) (H.component i (t, z)) < δ / 2 := by
    have h₀ := hclose i (0, z)
    have h₁ := hclose i (1, z)
    change dist (f i (0, z.val)) (H.component i (0, z)) < δ / 8 at h₀
    change dist (f i (1, z.val)) (H.component i (1, z)) < δ / 8 at h₁
    have e₀ : H.component i (0, z) = L i z := (H.component i).map_zero_left z
    have e₁ : H.component i (1, z) = U i z := (H.component i).map_one_left z
    rw [e₀, ← eL i z, dist_comm, dist_eq_norm] at h₀
    rw [e₁, ← eU i z, dist_comm, dist_eq_norm] at h₁
    have hmid := hclose i (t, z)
    change dist (f i (t.val, z.val)) (H.component i (t, z)) < δ / 8 at hmid
    rw [dist_eq_norm] at hmid
    let a := L₀ i z.val - f i (0, z.val)
    let b := U₀ i z.val - f i (1, z.val)
    let p := f i (t.val, z.val) - H.component i (t, z)
    have hle : ‖p + (1 - t.val) • a + t.val • b‖ ≤ ‖p‖ + (1 - t.val) * ‖a‖ + t.val * ‖b‖ := by
      refine (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)|>.trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr t.property.2), abs_of_nonneg t.property.1]
    have ha : (1 - t.val) * ‖a‖ ≤ (1 - t.val) * (δ / 8) :=
      mul_le_mul_of_nonneg_left h₀.le (sub_nonneg.mpr t.property.2)
    have hb : t.val * ‖b‖ ≤ t.val * (δ / 8) := mul_le_mul_of_nonneg_left h₁.le t.property.1
    rw [dist_eq_norm]
    change ‖f i (t.val, z.val) + (1 - t.val) • a + t.val • b - H.component i (t, z)‖ < _
    rw [show f i (t.val, z.val) + (1 - t.val) • a + t.val • b - H.component i (t, z) =
      p + (1 - t.val) • a + t.val • b by dsimp only [p]; abel]
    have hp : ‖p‖ < δ / 8 := hmid
    linarith only [hle, ha, hb, hp, hδ, sub_mul (1 : ℝ) t.val (δ / 8)]
  let G : LinkHomotopy L U := {
    component i := {
      toFun p := F i (cylinderInclusion p)
      continuous_toFun := (hF i).continuous.comp cylinder_closedEmbedding.continuous
      map_zero_left z := by
        change F i (0, z.val) = L i z
        dsimp only [F]
        simp [eL, sub_eq_add_neg]
      map_one_left z := by
        change F i (1, z.val) = U i z
        dsimp only [F]
        simp [eU, sub_eq_add_neg] }
    disjointAt t i j hij := by
      apply disjoint_left.mpr
      rintro _ ⟨s, rfl⟩ ⟨u, he⟩
      have he' : F j (t.val, u.val) = F i (t.val, s.val) := he
      have ht := dist_triangle (H.component i (t, s)) (F i (t.val, s.val)) (H.component j (t, u))
      rw [dist_comm (H.component i (t, s)) (F i (t.val, s.val)), ← he'] at ht
      have hs := hbound i t s
      rw [← he'] at hs
      linarith only [hsep i j hij t s u, hs, hbound j t u, ht] }
  exact ⟨G, F, hF, fun _ _ _ => rfl⟩

namespace Borromean

theorem ellipseMap_contDiff (i : Fin 3) : ContDiff ℝ ∞ (ellipseMap i) := by
  have hx : ContDiff ℝ ∞ (fun z : ℂ => 2 * z.re) := contDiff_const.mul Complex.reCLM.contDiff
  have hy : ContDiff ℝ ∞ (fun z : ℂ => z.im) := Complex.imCLM.contDiff
  have hp {x y z : ℂ → ℝ} (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y) (hz : ContDiff ℝ ∞ z) :
      ContDiff ℝ ∞ (fun p => point (x p) (y p) (z p)) := by
    apply contDiff_piLp'
    intro j
    fin_cases j
    · exact hx
    · exact hy
    · exact hz
  fin_cases i
  · exact hp hx hy contDiff_const
  · exact hp contDiff_const hx hy
  · exact hp hy contDiff_const hx

/-- A putative unlinking of a realization would also give a smooth link
homotopy from the explicit model to distinct constant loops. -/
theorem model_smoothly_contracts_of_placement_unlinks {L : Fin 3 → Loop}
    (hL : PairwiseDisjointComponents L) (hB : IsModelPlacement L) (h : LinkHomotopicToUnlink L) :
    ∃ c : Fin 3 → Space, Function.Injective c ∧
      ∃ (G : LinkHomotopy model (fun i => ContinuousMap.const Circle (c i)))
        (F : Fin 3 → ℝ × ℂ → Space), (∀ i, ContDiff ℝ ∞ (F i)) ∧
          ∀ i t z, F i (t.val, z.val) = G.component i (t, z) := by
  obtain ⟨c, hc, ⟨G⟩⟩ := model_contracts_of_placement_unlinks hL hB h
  exact ⟨c, hc, G.exists_smooth_relative ellipseMap (fun i _ => c i) ellipseMap_contDiff
    (fun _ => contDiff_const) (fun _ _ => rfl) (fun _ _ => rfl)⟩

end Borromean

end
end CookBorromean
