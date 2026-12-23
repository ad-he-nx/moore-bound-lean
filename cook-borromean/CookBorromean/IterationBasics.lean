module

public import CookBorromean.Round0
public import Mathlib.Topology.UniformSpace.UniformApproximation
public import Mathlib.Tactic.Linarith

@[expose] public section

set_option backward.isDefEq.respectTransparency false


/-!
# Uniform limits for the ambient iteration

These lemmas control maps on all of Euclidean space. The geometric bounds are
pointwise bounds with constants independent of the point.
-/

open Filter Set
open scoped Topology

namespace CookBorromean

namespace EmbeddedCircle

/-- Transport the given parametrization by an ambient homeomorphism. -/
noncomputable def move (P : EmbeddedCircle) (h : Space ≃ₜ Space) : EmbeddedCircle :=
  ⟨(⟨h, h.continuous⟩ : C(Space, Space)).comp P.toLoop, h.isEmbedding.comp P.isEmbedding⟩

@[simp] theorem move_apply (P : EmbeddedCircle) (h : Space ≃ₜ Space) (s : Circle) :
    (P.move h).toLoop s = h (P.toLoop s) := rfl

@[simp] theorem move_refl (P : EmbeddedCircle) : P.move (Homeomorph.refl Space) = P := rfl

@[simp] theorem move_trans (P : EmbeddedCircle) (h k : Space ≃ₜ Space) :
    (P.move h).move k = P.move (h.trans k) := rfl

theorem carrier_move (P : EmbeddedCircle) (h : Space ≃ₜ Space) :
    (P.move h).carrier = h '' P.carrier := Set.range_comp h P.toLoop

theorem compact_carrier (P : EmbeddedCircle) : IsCompact P.carrier :=
  isCompact_range P.toLoop.continuous

theorem nonempty_carrier (P : EmbeddedCircle) : P.carrier.Nonempty :=
  ⟨P.toLoop 1, mem_range_self 1⟩

end EmbeddedCircle

/-- The map is the identity outside the closed ball of radius R about the origin. -/
def FixedOutsideBall (f : Space → Space) (R : ℝ) : Prop :=
  ∀ x, R < ‖x‖ → f x = x

theorem FixedOutsideBall.symm {h : Space ≃ₜ Space} {R : ℝ} (hh : FixedOutsideBall h R) :
    FixedOutsideBall h.symm R := by
  intro x hx
  exact h.symm_apply_eq.mpr (hh x hx).symm

theorem FixedOutsideBall.uniformContinuous {f : Space → Space} {R : ℝ}
    (hf : FixedOutsideBall f R) (hc : Continuous f) : UniformContinuous f := by
  have hcompact := (isCompact_closedBall (0 : Space) (R + 1)).uniformContinuousOn_of_continuous
    hc.continuousOn
  apply Metric.uniformContinuous_iff.mpr
  intro ε hε
  obtain ⟨d, hd, hmod⟩ := Metric.uniformContinuousOn_iff.mp hcompact ε hε
  refine ⟨min d (min ε 1), lt_min hd (lt_min hε zero_lt_one), ?_⟩
  intro x y hxy
  obtain ⟨hxd, hxe, hx1⟩ := lt_min_iff.mp hxy |>.imp_right lt_min_iff.mp
  have inBall (a b : Space) (hb : ‖b‖ ≤ R) (hab : dist a b < 1) :
      a ∈ Metric.closedBall (0 : Space) (R + 1) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have htri := dist_triangle a b (0 : Space)
    rw [dist_zero_right, dist_zero_right] at htri
    linarith
  by_cases hx : R < ‖x‖
  · by_cases hy : R < ‖y‖
    · simpa only [hf x hx, hf y hy] using hxe
    · have hy' := le_of_not_gt hy
      exact hmod x (inBall x y hy' hx1) y
        (inBall y y hy' (by simp)) hxd
  · have hx' := le_of_not_gt hx
    exact hmod x (inBall x x hx' (by simp)) y
      (inBall y x hx' (by rwa [dist_comm])) hxd

private theorem finite_prefix_modulus {F : ℕ → Space → Space}
    (hF : ∀ n, UniformContinuous (F n)) {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    ∃ d > 0, ∀ n < N, ∀ x y, dist x y < d → dist (F n x) (F n y) < ε := by
  induction N with
  | zero =>
    exact ⟨1, zero_lt_one, fun n hn => (Nat.not_lt_zero n hn).elim⟩
  | succ N ih =>
    obtain ⟨d, hd, hmod⟩ := ih
    obtain ⟨d', hd', hmod'⟩ := Metric.uniformContinuous_iff.mp (hF N) ε hε
    refine ⟨min d d', lt_min hd hd', fun n hn x y hxy => ?_⟩
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hn) with hn' | rfl
    · exact hmod n hn' x y ((lt_min_iff.mp hxy).1)
    · exact hmod' ((lt_min_iff.mp hxy).2)

/-- A uniformly convergent family of continuous maps with common bounded support
admits one uniform modulus for the entire family. -/
theorem common_modulus_of_uniform_limit {F : ℕ → Space → Space} {f : Space → Space} {R : ℝ}
    (hF : ∀ n, Continuous (F n)) (hfix : ∀ n, FixedOutsideBall (F n) R)
    (hlim : TendstoUniformly F f atTop) {ε : ℝ} (hε : 0 < ε) :
    ∃ d > 0, ∀ n x y, dist x y < d → dist (F n x) (F n y) < ε := by
  have hf : FixedOutsideBall f R := by
    intro x hx
    exact tendsto_nhds_unique (hlim.tendsto_at x)
      (by simpa only [hfix _ x hx] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => x) atTop (𝓝 x)))
  have hε' : 0 < ε / 3 := by linarith
  obtain ⟨d, hd, hmod⟩ := Metric.uniformContinuous_iff.mp
    (hf.uniformContinuous (hlim.continuous ((Eventually.of_forall hF).frequently))) (ε / 3) hε'
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendstoUniformly_iff.mp hlim (ε / 3) hε')
  obtain ⟨d', hd', hpre⟩ := finite_prefix_modulus
    (fun n => (hfix n).uniformContinuous (hF n)) hε N
  refine ⟨min d d', lt_min hd hd', fun n x y hxy => ?_⟩
  rcases lt_or_ge n N with hn | hn
  · exact hpre n hn x y (lt_min_iff.mp hxy).2
  have hx : dist (F n x) (f x) < ε / 3 := by rw [dist_comm]; exact hN n hn x
  have hy := hN n hn y
  have hmid := hmod (lt_min_iff.mp hxy).1
  linarith [dist_triangle (F n x) (f x) (F n y), dist_triangle (f x) (f y) (F n y)]

namespace Iteration

/-- The geometric scale used after the initial stage. -/
noncomputable def budget (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n

@[simp] theorem budget_zero : budget 0 = 1 := by simp [budget]
theorem budget_succ (n : ℕ) : budget (n + 1) = budget n / 2 := by
  rw [budget, pow_succ]
  unfold budget
  ring

theorem budget_pos (n : ℕ) : 0 < budget n := by unfold budget; positivity

theorem budget_tendsto : Tendsto budget atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

theorem uniform_limit_of_geometric_steps {F : ℕ → Space → Space} {C : ℝ}
    (hstep : ∀ n x, dist (F (n + 1) x) (F n x) ≤ C * budget n) :
    ∃ f, TendstoUniformly F f atTop := by
  have h (x : Space) (n : ℕ) :
      dist (F n x) (F (n + 1) x) ≤ C * (1 / 2 : ℝ) ^ n := by
    rw [dist_comm]
    exact hstep n x
  have hlim (x : Space) : ∃ y, Tendsto (fun n => F n x) atTop (𝓝 y) :=
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ _ (by norm_num) (h x))
  choose f hf using hlim
  refine ⟨f, Metric.tendstoUniformly_iff.mpr fun ε hε => ?_⟩
  have hC : Tendsto (fun n => C * budget n / (1 - 1 / 2)) atTop (𝓝 0) := by
    simpa using (budget_tendsto.const_mul C).div_const (1 - 1 / 2)
  filter_upwards [hC.eventually (gt_mem_nhds hε)] with n hn x
  rw [dist_comm]
  exact (dist_le_of_le_geometric_of_tendsto _ _ (by norm_num) (h x) (hf x) n).trans_lt hn

/-- Uniform limits of the forward maps and their inverses give a homeomorphism. -/
theorem homeomorph_of_uniform_limits (H : ℕ → Space ≃ₜ Space) {f g : Space → Space}
    (hf : TendstoUniformly (fun n x => H n x) f atTop)
    (hg : TendstoUniformly (fun n x => (H n).symm x) g atTop) :
    ∃ K : Space ≃ₜ Space, (∀ x, K x = f x) ∧ (∀ x, K.symm x = g x) := by
  have hfc := hf.continuous (Eventually.of_forall fun n => (H n).continuous).frequently
  have hgc := hg.continuous (Eventually.of_forall fun n => (H n).symm.continuous).frequently
  have hleft (x : Space) : g (f x) = x := by
    have he := hg.tendsto_comp (hgc.continuousAt (x := f x)) (hf.tendsto_at x)
    exact tendsto_nhds_unique (by simpa only [Homeomorph.symm_apply_apply] using he)
      tendsto_const_nhds
  have hright (x : Space) : f (g x) = x := by
    have he := hf.tendsto_comp (hfc.continuousAt (x := g x)) (hg.tendsto_at x)
    exact tendsto_nhds_unique (by simpa only [Homeomorph.apply_symm_apply] using he)
      tendsto_const_nhds
  exact ⟨⟨⟨f, g, hleft, hright⟩, hfc, hgc⟩, fun _ => rfl, fun _ => rfl⟩

end Iteration

end CookBorromean
