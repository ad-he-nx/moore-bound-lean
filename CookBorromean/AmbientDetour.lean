module

public import CookBorromean.DetourAffine
public import CookBorromean.IterationBasics
public import Mathlib.Topology.Piecewise

@[expose] public section

set_option backward.privateInPublic true
set_option backward.isDefEq.respectTransparency false


open Filter Set
open scoped Topology

namespace CookBorromean.Detour

noncomputable section

/-- Extend the closed-box map by the identity, including at zero thickness. -/
def ambientMap (δ : ℝ) : Space → Space := by
  classical
  exact box.piecewise (map δ) id

theorem ambientMap_of_mem (δ : ℝ) {p : Space} (hp : p ∈ box) :
    ambientMap δ p = map δ p := by
  classical
  exact piecewise_eq_of_mem _ _ _ hp

theorem ambientMap_of_not_mem (δ : ℝ) {p : Space} (hp : p ∉ box) :
    ambientMap δ p = p := by
  classical
  exact piecewise_eq_of_notMem _ _ _ hp

theorem continuous_ambientMap {δ : ℝ} (hδ : 0 ≤ δ) (hhalf : δ ≤ 1 / 2) :
    Continuous (ambientMap δ) := by
  classical
  exact (continuous_map δ).piecewise (fun _ hp => map_fixes_frontier hδ hhalf hp) continuous_id

private def ambientInverse {δ : ℝ} (hδ : 0 < δ) (hhalf : δ ≤ 1 / 2) (p : Space) : Space := by
  classical
  exact if hp : p ∈ box then ((homeomorph hδ hhalf).symm ⟨p, hp⟩).val else p

theorem continuous_ambientInverse {δ : ℝ} (hδ : 0 < δ) (hhalf : δ ≤ 1 / 2) :
    Continuous (ambientInverse hδ hhalf) := by
  have hc : ContinuousOn (ambientInverse hδ hhalf) box := by
    rw [continuousOn_iff_continuous_restrict]
    convert continuous_subtype_val.comp (homeomorph hδ hhalf).symm.continuous using 1
    funext p
    exact dif_pos p.property
  have hd : ContinuousOn (ambientInverse hδ hhalf) (interior box)ᶜ := by
    refine continuous_id.continuousOn.congr fun p hp => ?_
    by_cases hb : p ∈ box
    · rw [ambientInverse, dif_pos hb]
      have hf : p ∈ frontier box := ⟨subset_closure hb, hp⟩
      have he : homeomorph hδ hhalf ⟨p, hb⟩ = ⟨p, hb⟩ :=
        Subtype.ext (map_fixes_frontier hδ.le hhalf hf)
      exact congrArg Subtype.val ((homeomorph hδ hhalf).symm_apply_eq.mpr he.symm)
    · exact dif_neg hb
  have hu : box ∪ (interior box)ᶜ = univ := by
    ext p
    simp only [mem_union, mem_compl_iff, mem_univ, iff_true]
    by_cases hp : p ∈ interior box
    · exact Or.inl (interior_subset hp)
    · exact Or.inr hp
  rw [← continuousOn_univ, ← hu]
  exact ContinuousOn.union_of_isClosed hc hd isCompact_box.isClosed isOpen_interior.isClosed_compl

/-- The detour extends to an ambient homeomorphism for positive thickness. -/
def ambient {δ : ℝ} (hδ : 0 < δ) (hhalf : δ ≤ 1 / 2) : Space ≃ₜ Space where
  toFun := ambientMap δ
  invFun := ambientInverse hδ hhalf
  left_inv p := by
    by_cases hp : p ∈ box
    · rw [ambientMap_of_mem δ hp, ambientInverse, dif_pos (mapsTo_box hδ hhalf hp)]
      exact congrArg Subtype.val ((homeomorph hδ hhalf).symm_apply_apply ⟨p, hp⟩)
    · rw [ambientMap_of_not_mem δ hp, ambientInverse, dif_neg hp]
  right_inv p := by
    by_cases hp : p ∈ box
    · rw [ambientInverse, dif_pos hp, ambientMap_of_mem δ ((homeomorph hδ hhalf).symm ⟨p, hp⟩).property]
      exact congrArg Subtype.val ((homeomorph hδ hhalf).apply_symm_apply ⟨p, hp⟩)
    · rw [ambientInverse, dif_neg hp, ambientMap_of_not_mem δ hp]
  continuous_toFun := continuous_ambientMap hδ.le hhalf
  continuous_invFun := continuous_ambientInverse hδ hhalf

@[simp] theorem ambient_apply {δ : ℝ} (hδ : 0 < δ) (hhalf : δ ≤ 1 / 2) (p : Space) :
    ambient hδ hhalf p = ambientMap δ p := rfl

theorem ambient_symm_of_not_mem {δ : ℝ} (hδ : 0 < δ) (hhalf : δ ≤ 1 / 2)
    {p : Space} (hp : p ∉ box) : (ambient hδ hhalf).symm p = p :=
  dif_neg hp

theorem ambient_symm_of_mem {δ : ℝ} (hδ : 0 < δ) (hhalf : δ ≤ 1 / 2)
    {p : Space} (hp : p ∈ box) :
    (ambient hδ hhalf).symm p = ((homeomorph hδ hhalf).symm ⟨p, hp⟩).val :=
  dif_pos hp

theorem ambient_symm_mapsTo_box {δ : ℝ} (hδ : 0 < δ) (hhalf : δ ≤ 1 / 2) :
    MapsTo (ambient hδ hhalf).symm box box := fun _ hp => by
  rw [ambient_symm_of_mem hδ hhalf hp]
  exact ((homeomorph hδ hhalf).symm ⟨_, hp⟩).property

theorem ambient_symm_apply_transverse {δ y : ℝ} (hδ : 0 < δ) (hhalf : δ ≤ 1 / 2)
    (hy : y ∈ Icc (-1 : ℝ) 1) : (ambient hδ hhalf).symm (point 0 y 0) = spikePoint δ y := by
  have hp : point 0 y 0 ∈ box := by simpa [box, hy]
  rw [ambient_symm_of_mem hδ hhalf hp, homeomorph_symm_apply_transverse hδ hhalf hy]

theorem ambient_uniform {δ : ℝ} (hδ : 0 ≤ δ) (p : Space) :
    dist (ambientMap δ p) (ambientMap 0 p) ≤ δ := by
  by_cases hp : p ∈ box
  · rw [ambientMap_of_mem δ hp, ambientMap_of_mem 0 hp]
    exact map_uniform hδ hp
  · simpa only [ambientMap_of_not_mem _ hp, dist_self] using hδ

theorem uniformContinuous_ambientMap_zero : UniformContinuous (ambientMap 0) := by
  obtain ⟨R, hR⟩ := isCompact_box.isBounded.subset_closedBall (0 : Space)
  refine FixedOutsideBall.uniformContinuous (R := R) ?_
    (continuous_ambientMap (by norm_num) (by norm_num))
  intro p hp
  apply ambientMap_of_not_mem
  intro h
  exact (not_le_of_gt hp) (by simpa using hR h)

theorem tendstoUniformly_ambient {δ : ℕ → ℝ} (hδ : ∀ m, 0 < δ m)
    (hhalf : ∀ m, δ m ≤ 1 / 2) (hlim : Tendsto δ atTop (𝓝 0)) :
    TendstoUniformly (fun m x => ambient (hδ m) (hhalf m) x) (ambientMap 0) atTop := by
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with m hm x
  rw [dist_comm]
  exact (ambient_uniform (hδ m).le x).trans_lt hm

end
end CookBorromean.Detour
