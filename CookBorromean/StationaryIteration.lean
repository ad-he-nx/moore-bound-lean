module

public import CookBorromean.Iteration
public import CookBorromean.PlacementBasics

@[expose] public section

set_option backward.privateInPublic true
set_option backward.isDefEq.respectTransparency false


/-! Clearance and homotopy in the complement of finitely many stationary tests. -/

open Filter Set
open scoped Topology

namespace CookBorromean.Iteration

noncomputable section

variable {tests : Set (Set Space)} {T : System (.stationary tests)}

theorem Result.stationary_intersects (I : Result T) (C : tests)
    (hc : IsCompact C.val) (hne : C.val.Nonempty) (n : ℕ)
    (hnear : minSeparation (I.curve n).carrier C.val ≤ I.scale n) :
    (I.limitCurve.carrier ∩ C.val).Nonempty := by
  by_contra h
  let gap := minSeparation I.limitCurve.carrier C.val
  have hgap : 0 < gap := minSeparation_pos_of_disjoint I.limitCurve.compact_carrier hc
    I.limitCurve.nonempty_carrier hne (Set.disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp h))
  have hsmall : 0 < gap / 3 := by linarith
  have hprop (m : ℕ) (hm : n ≤ m) : minSeparation (I.curve m).carrier C.val ≤ I.scale m := by
    induction m, hm using Nat.le_induction with
    | base => exact hnear
    | succ k hk ih => exact (I.placement k C ih).le
  have hScale := I.scale_tendsto.eventually (gt_mem_nhds hsmall)
  have hUniform := Metric.tendstoUniformly_iff.mp I.forward_tendsto (gap / 3) hsmall
  obtain ⟨m, hm, hscale, huniform⟩ := ((eventually_ge_atTop n).and (hScale.and hUniform)).exists
  obtain ⟨p, ⟨s, rfl⟩, q, hq, hd⟩ := exists_minSeparation_pair (I.curve m).compact_carrier
    hc (I.curve m).nonempty_carrier hne
  have ha : dist (I.limitCurve.toLoop s) ((I.curve m).toLoop s) < gap / 3 :=
    huniform (T.initial.toLoop s)
  have hb : dist ((I.curve m).toLoop s) q ≤ I.scale m := hd.trans_le (hprop m hm)
  have hl : gap ≤ dist (I.limitCurve.toLoop s) q := minSeparation_le_dist (mem_range_self s) hq
  linarith [dist_triangle (I.limitCurve.toLoop s) ((I.curve m).toLoop s) q]

private theorem Result.stationary_trace_avoids (I : Result T) (C : tests)
    (hc : IsCompact C.val) (hne : C.val.Nonempty) (hD : Disjoint I.limitCurve.carrier C.val)
    (n : ℕ) (t : unitInterval) (s : Circle) : I.homotopy n (t, s) ∉ C.val := by
  have hclear : I.scale (n + 1) < minSeparation (I.curve (n + 1)).carrier C.val := by
    by_contra! hnear
    exact (Set.disjoint_iff_inter_eq_empty.mp hD ▸ I.stationary_intersects C hc hne (n + 1) hnear).ne_empty rfl
  intro hmem
  obtain ⟨p, hp, hdist⟩ := I.trace n t s
  have h := minSeparation_le_dist hp hmem
  rw [dist_comm] at h
  change I.scale (n + 1) < minSeparation (T.initial.move (I.stage (n + 1))).carrier C.val at hclear
  linarith [I.scale_pos (n + 1)]

/-- A homotopy in the complement of a set, with specified parametrizations. -/
structure AvoidingHomotopy (U : Set Space) (f g : Loop) where
  homotopy : ContinuousMap.Homotopy f g
  avoids : ∀ z, homotopy z ∉ U

namespace AvoidingHomotopy

def trans {U : Set Space} {f g h : Loop}
    (A : AvoidingHomotopy U f g) (B : AvoidingHomotopy U g h) : AvoidingHomotopy U f h where
  homotopy := A.homotopy.trans B.homotopy
  avoids := by
    rintro ⟨t, s⟩
    rw [ContinuousMap.Homotopy.trans_apply]
    split
    · exact A.avoids _
    · exact B.avoids _

def refl {U : Set Space} (f : Loop) (h : Disjoint (range f) U) : AvoidingHomotopy U f f :=
  ⟨ContinuousMap.Homotopy.refl f, fun z => Set.disjoint_left.mp h (mem_range_self z.2)⟩

def symm {U : Set Space} {f g : Loop} (A : AvoidingHomotopy U f g) : AvoidingHomotopy U g f :=
  ⟨A.homotopy.symm, fun z => A.avoids (unitInterval.symm z.1, z.2)⟩

end AvoidingHomotopy

private def Result.toStageAvoiding (I : Result T) (U : Set Space)
    (h₀ : Disjoint (range (I.curve 0).toLoop) U)
    (hstep : ∀ n z, I.homotopy n z ∉ U) :
    ∀ n, AvoidingHomotopy U (I.curve 0).toLoop (I.curve n).toLoop
  | 0 => .refl _ h₀
  | n + 1 => (I.toStageAvoiding U h₀ hstep n).trans ⟨I.homotopy n, hstep n⟩

theorem Result.stationary_homotopy (I : Result T) (C : Finset (Set Space))
    (hC : ∀ c ∈ C, c ∈ tests ∧ IsCompact c ∧ c.Nonempty)
    (hD : Disjoint I.limitCurve.carrier (⋃ c ∈ C, c)) :
    Nonempty (AvoidingHomotopy (⋃ c ∈ C, c) T.initial.toLoop I.limitCurve.toLoop) := by
  let U := ⋃ c ∈ C, c
  have hsteps (n : ℕ) (z : unitInterval × Circle) : I.homotopy n z ∉ U := by
    intro hz
    obtain ⟨c, hc, hzc⟩ := mem_iUnion₂.mp hz
    obtain ⟨ht, hcomp, hne⟩ := hC c hc
    have hsub : c ⊆ U := subset_iUnion₂_of_subset c hc Subset.rfl
    exact I.stationary_trace_avoids ⟨c, ht⟩ hcomp hne (hD.mono_right hsub) n z.1 z.2 hzc
  have h₀ : Disjoint (range (I.curve 0).toLoop) U := by
    rw [Set.disjoint_left]
    rintro _ ⟨s, rfl⟩
    exact fun h => hsteps 0 (0, s) ((I.homotopy 0).apply_zero s ▸ h)
  have hU : IsCompact U := C.finite_toSet.isCompact_biUnion fun c hc => (hC c hc).2.1
  by_cases hu : U.Nonempty
  · let gap := minSeparation I.limitCurve.carrier U
    have hgap : 0 < gap := minSeparation_pos_of_disjoint I.limitCurve.compact_carrier hU
      I.limitCurve.nonempty_carrier hu hD
    obtain ⟨n, hn⟩ := (Metric.tendstoUniformly_iff.mp I.forward_tendsto gap hgap).exists
    let H := straightHomotopy (I.curve n).toLoop I.limitCurve.toLoop
    have hH (z : unitInterval × Circle) : H z ∉ U := by
      intro hz
      have hl : gap ≤ dist (I.limitCurve.toLoop z.2) (H z) :=
        minSeparation_le_dist (mem_range_self z.2) hz
      rw [dist_comm] at hl
      have he := straightHomotopy_dist_target (I.curve n).toLoop I.limitCurve.toLoop z.1 z.2
      exact (not_lt_of_ge hl) (he.trans_lt (by rw [dist_comm]; exact hn (T.initial.toLoop z.2)))
    simpa only [I.curve_zero] using
      (show Nonempty (AvoidingHomotopy U (I.curve 0).toLoop I.limitCurve.toLoop) from
        ⟨(I.toStageAvoiding U h₀ hsteps n).trans ⟨H, hH⟩⟩)
  · exact ⟨⟨straightHomotopy _ _, by change ∀ z, _ ∉ U; rw [not_nonempty_iff_eq_empty.mp hu]; simp⟩⟩

end
end CookBorromean.Iteration
