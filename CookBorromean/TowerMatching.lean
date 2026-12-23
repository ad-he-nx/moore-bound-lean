module

public import CookBorromean.IterationBasics
public import Mathlib.Topology.Algebra.InfiniteSum.Real

@[expose] public section

set_option backward.isDefEq.respectTransparency false


open Filter Set
open scoped Topology BigOperators

namespace CookBorromean

noncomputable section

/-- A summable bound on the successive changes controls the uniform limit by its tails. -/
theorem uniform_limit_of_summable_steps {F : ℕ → Space → Space} {d : ℕ → ℝ}
    (hd : Summable d) (hstep : ∀ n x, dist (F (n + 1) x) (F n x) ≤ d n) :
    ∃ f, TendstoUniformly F f atTop ∧
      ∀ n x, dist (F n x) (f x) ≤ ∑' k, d (n + k) := by
  have hs (x : Space) (n : ℕ) : dist (F n x) (F (n + 1) x) ≤ d n := by
    rw [dist_comm]
    exact hstep n x
  have hlim (x : Space) : ∃ y, Tendsto (fun n => F n x) atTop (𝓝 y) :=
    cauchySeq_tendsto_of_complete (cauchySeq_of_dist_le_of_summable d (hs x) hd)
  choose f hf using hlim
  have htail (n : ℕ) (x : Space) : dist (F n x) (f x) ≤ ∑' k, d (n + k) :=
    dist_le_tsum_of_dist_le_of_tendsto d (hs x) hd (hf x) n
  refine ⟨f, Metric.tendstoUniformly_iff.mpr fun ε hε => ?_, htail⟩
  have he (n : ℕ) : (∑' k, d (n + k)) = (∑' k, d k) - ∑ k ∈ Finset.range n, d k := by
    have h := hd.sum_add_tsum_nat_add n
    simp_rw [Nat.add_comm n]
    exact eq_sub_of_add_eq' h
  have hzero : Tendsto (fun n => ∑' k, d (n + k)) atTop (𝓝 0) := by
    simpa only [he, sub_self] using (tendsto_const_nhds (x := ∑' k, d k)).sub hd.hasSum.tendsto_sum_nat
  filter_upwards [hzero.eventually (gt_mem_nhds hε)] with n hn x
  rw [dist_comm]
  exact (htail n x).trans_lt hn

namespace TowerMatching

/-- Aligned model and target towers and their finite-stage ambient matchings.
A change acts inside the matched parent of any point it moves. -/
structure Stages where
  Index : ℕ → Type
  model : ∀ n, Index n → Set Space
  target : ∀ n, Index n → Set Space
  modelClosed : ∀ n, IsClosed (⋃ i, model n i)
  targetClosed : ∀ n, IsClosed (⋃ i, target n i)
  modelNested : Antitone (fun n => ⋃ i, model n i)
  targetNested : Antitone (fun n => ⋃ i, target n i)
  modelBound : ℕ → ℝ
  targetBound : ℕ → ℝ
  modelSummable : Summable modelBound
  targetSummable : Summable targetBound
  modelNonneg : ∀ n, 0 ≤ modelBound n
  targetNonneg : ∀ n, 0 ≤ targetBound n
  modelDist : ∀ n i, ∀ x ∈ model n i, ∀ y ∈ model n i, dist x y ≤ modelBound n
  targetDist : ∀ n i, ∀ x ∈ target n i, ∀ y ∈ target n i, dist x y ≤ targetBound n
  stage : ℕ → Space ≃ₜ Space
  mapsCell : ∀ n i, stage n '' model n i = target n i
  localChange : ∀ n x, stage (n + 1) x = stage n x ∨
    ∃ i, x ∈ model n i ∧ stage (n + 1) x ∈ target n i

namespace Stages

variable (T : Stages)

private theorem stage_mem_cell_iff (n : ℕ) (i : T.Index n) (x : Space) :
    T.stage n x ∈ T.target n i ↔ x ∈ T.model n i := by
  rw [← T.mapsCell n i]
  exact (T.stage n).injective.mem_set_image

private theorem forward_step (n : ℕ) (x : Space) :
    dist (T.stage (n + 1) x) (T.stage n x) ≤ T.targetBound n := by
  rcases T.localChange n x with he | ⟨i, hi, hnext⟩
  · rw [he, dist_self]
    exact T.targetNonneg n
  · exact T.targetDist n i _ hnext _ ((T.stage_mem_cell_iff n i x).mpr hi)

private theorem inverse_step (n : ℕ) (y : Space) :
    dist ((T.stage (n + 1)).symm y) ((T.stage n).symm y) ≤ T.modelBound n := by
  let x := (T.stage (n + 1)).symm y
  have hx : T.stage (n + 1) x = y := (T.stage (n + 1)).apply_symm_apply y
  rcases T.localChange n x with he | ⟨i, hi, hnext⟩
  · have he' : x = (T.stage n).symm y := (T.stage n).apply_eq_iff_eq_symm_apply.mp (he.symm.trans hx)
    change dist x ((T.stage n).symm y) ≤ T.modelBound n
    rw [he', dist_self]
    exact T.modelNonneg n
  · exact T.modelDist n i _ hi _ ((T.stage_mem_cell_iff n i _).mp (by simpa [hx] using hnext))

private theorem stage_mem_level_iff {n m : ℕ} (hnm : n ≤ m) (x : Space) :
    T.stage m x ∈ (⋃ i, T.target n i) ↔ x ∈ (⋃ i, T.model n i) := by
  induction m, hnm using Nat.le_induction with
  | base => simp only [mem_iUnion, T.stage_mem_cell_iff n]
  | succ m hnm ih =>
    rcases T.localChange m x with he | ⟨i, hi, hnext⟩
    · exact he ▸ ih
    · exact iff_of_true (T.targetNested hnm (mem_iUnion.mpr ⟨i, hnext⟩))
        (T.modelNested hnm (mem_iUnion.mpr ⟨i, hi⟩))

/-- The ambient matching of the two intersections, with forward and inverse tail bounds.
Outside the model intersection the stages eventually agree with the limit locally. -/
theorem exists_limit :
    ∃ H : Space ≃ₜ Space,
      (∀ n x, dist (T.stage n x) (H x) ≤ ∑' k, T.targetBound (n + k)) ∧
      (∀ n x, dist ((T.stage n).symm x) (H.symm x) ≤ ∑' k, T.modelBound (n + k)) ∧
      TendstoUniformly (fun n x => T.stage n x) H atTop ∧
      TendstoUniformly (fun n x => (T.stage n).symm x) H.symm atTop ∧
      H '' (⋂ n, ⋃ i, T.model n i) = (⋂ n, ⋃ i, T.target n i) ∧
      (∀ n m, n ≤ m → EqOn (T.stage m) H (⋃ i, T.model n i)ᶜ) := by
  obtain ⟨f, hf, hfBound⟩ := uniform_limit_of_summable_steps (F := fun n x => T.stage n x)
    T.targetSummable T.forward_step
  obtain ⟨g, hg, hgBound⟩ := uniform_limit_of_summable_steps (F := fun n x => (T.stage n).symm x)
    T.modelSummable T.inverse_step
  obtain ⟨H, hH, hHi⟩ := Iteration.homeomorph_of_uniform_limits T.stage hf hg
  have he : (H : Space → Space) = f := funext hH
  have hei : (H.symm : Space → Space) = g := funext hHi
  have hHf : TendstoUniformly (fun n x => T.stage n x) H atTop := he ▸ hf
  have hHg : TendstoUniformly (fun n x => (T.stage n).symm x) H.symm atTop := hei ▸ hg
  refine ⟨H, he ▸ hfBound, hei ▸ hgBound, hHf, hHg, ?_, ?_⟩
  · apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      refine mem_iInter.mpr fun n => (T.targetClosed n).mem_of_tendsto (hHf.tendsto_at x) ?_
      exact eventually_atTop.mpr ⟨n, fun m hm =>
        (T.stage_mem_level_iff hm x).mpr (mem_iInter.mp hx n)⟩
    · intro y hy
      refine ⟨H.symm y, mem_iInter.mpr fun n =>
        (T.modelClosed n).mem_of_tendsto (hHg.tendsto_at y) ?_, H.apply_symm_apply y⟩
      refine eventually_atTop.mpr ⟨n, fun m hm => (T.stage_mem_level_iff hm _).mp ?_⟩
      simpa only [Homeomorph.apply_symm_apply] using mem_iInter.mp hy n
  · intro n m hnm x hx
    have hs : ∀ k, n ≤ k → T.stage k x = T.stage n x := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => rfl
      | succ k hk ih =>
        rcases T.localChange k x with he | ⟨i, hi, _⟩
        · exact he.trans ih
        · exact (hx (T.modelNested hk (mem_iUnion.mpr ⟨i, hi⟩))).elim
    refine (hs m hnm).trans (tendsto_nhds_unique ?_ (hHf.tendsto_at x))
    exact tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨n, fun k hk => (hs k hk).symm⟩)

end Stages
end TowerMatching
end
end CookBorromean
