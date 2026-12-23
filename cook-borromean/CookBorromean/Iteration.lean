module

public import CookBorromean.IterationBasics
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

set_option backward.privateInPublic true
set_option backward.isDefEq.respectTransparency false


/-!
# The conditional ambient iteration of Sections 5 and 6

A one-step construction supplies a family of candidates. The next scale is
chosen using a common modulus for the candidate inverses. Only then is the
candidate selected using its trace and relative-placement error.
-/

open Filter Set
open scoped Topology

namespace CookBorromean.Iteration

noncomputable section

/-- Both placement modes share the scale choice and ambient convergence. -/
inductive TargetMode where
  | moving
  | stationary (tests : Set (Set Space))

abbrev TargetMode.Index : TargetMode → Type
  | .moving => RigidMotion
  | .stationary tests => tests

def TargetMode.target : (mode : TargetMode) → EmbeddedCircle → mode.Index → Set Space
  | .moving, P, g => ((show RigidMotion from g) : Space → Space) '' P.carrier
  | .stationary _, _, C => Subtype.val C

variable {mode : TargetMode}

/-- The one-step geometric input. The displacement and support bounds are
uniform in the candidate index. The placement estimate concerns both moving copies. -/
structure StepCandidates (P : EmbeddedCircle) (Z : Set Space)
    (admissible : EmbeddedCircle → Prop) (L b : ℝ) (mode : TargetMode := .moving) where
  move : ℕ → Space ≃ₜ Space
  error : ℕ → ℝ
  error_tendsto : Tendsto error atTop (𝓝 0)
  inverseLimit : Space → Space
  inverse_tendsto : TendstoUniformly (fun m x => (move m).symm x) inverseLimit atTop
  displacement : ∀ m x, dist (move m x) x ≤ L * b
  fixesFar : ∀ m x, (∀ y ∈ P.carrier, L * b < dist x y) → move m x = x
  fixesProtected : ∀ m, EqOn (move m) id Z
  preserves : ∀ m, admissible (P.move (move m))
  homotopy : ∀ m, ContinuousMap.Homotopy P.toLoop (P.move (move m)).toLoop
  trace : ∀ m t s, ∃ y ∈ (P.move (move m)).carrier, dist (homotopy m (t, s)) y ≤ error m
  placement : ∀ m (g : mode.Index), minSeparation P.carrier (mode.target P g) ≤ b →
    minSeparation (P.move (move m)).carrier (mode.target (P.move (move m)) g) ≤ 2 * error m

/-- Initial data and the one-step existence hypothesis for the iteration. -/
structure System (mode : TargetMode := .moving) where
  initial : EmbeddedCircle
  fixedSet : Set Space
  admissible : EmbeddedCircle → Prop
  initial_admissible : admissible initial
  L : ℝ
  L_pos : 0 < L
  initialScale : ℝ
  initialScale_pos : 0 < initialScale
  candidates : ∀ P b, admissible P → 0 < b → Nonempty (StepCandidates P fixedSet admissible L b mode)

private def scaleConstant (T : System mode) : ℝ := max 1 T.initialScale
private def inverseConstant (T : System mode) : ℝ := max 1 (T.L * T.initialScale)

private def radius (T : System mode) (R : ℝ) (n : ℕ) : ℝ :=
  R + 2 * T.L * scaleConstant T * (1 - budget n)

private theorem radius_succ (T : System mode) (R : ℝ) (n : ℕ) :
    radius T R (n + 1) = radius T R n + T.L * scaleConstant T * budget n := by
  unfold radius
  rw [budget_succ]
  ring

private theorem budget_le_one (n : ℕ) : budget n ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

private theorem scaleConstant_pos (T : System mode) : 0 < scaleConstant T :=
  zero_lt_one.trans_le (le_max_left _ _)

private theorem radius_ge (T : System mode) (R : ℝ) (n : ℕ) : R ≤ radius T R n := by
  unfold radius
  exact le_add_of_nonneg_right (mul_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) T.L_pos.le) (scaleConstant_pos T).le) (sub_nonneg.mpr (budget_le_one n)))

private theorem radius_le (T : System mode) (R : ℝ) (n : ℕ) :
    radius T R n ≤ R + 2 * T.L * scaleConstant T := by
  unfold radius
  have h : 0 ≤ 2 * T.L * scaleConstant T := by
    exact mul_nonneg (mul_nonneg (by norm_num) T.L_pos.le) (scaleConstant_pos T).le
  nlinarith [mul_nonneg h (budget_pos n).le]

private structure Stage (T : System mode) (R : ℝ) (n : ℕ) where
  H : Space ≃ₜ Space
  b : ℝ
  b_pos : 0 < b
  b_le : b ≤ scaleConstant T * budget n
  fixed : FixedOutsideBall H (radius T R n)
  protected_fixed : EqOn H id T.fixedSet
  admissible : T.admissible (T.initial.move H)
  inverse_modulus : ∀ x y, dist x y ≤ T.L * b →
    dist (H.symm x) (H.symm y) ≤ inverseConstant T * budget n

private def firstStage (T : System mode) (R : ℝ) : Stage T R 0 where
  H := Homeomorph.refl Space
  b := T.initialScale
  b_pos := T.initialScale_pos
  b_le := by simpa only [budget_zero, mul_one] using! le_max_right 1 T.initialScale
  fixed := fun _ _ => rfl
  protected_fixed := fun _ _ => rfl
  admissible := by simpa using! T.initial_admissible
  inverse_modulus := fun x y h => by
    rw [budget_zero, mul_one]
    exact h.trans (le_max_right 1 _)

private theorem stage_carrier_norm {T : System mode} {R : ℝ} {n : ℕ} (S : Stage T R n)
    (hR : ∀ y ∈ T.initial.carrier, ‖y‖ ≤ R) :
    ∀ y ∈ (T.initial.move S.H).carrier, ‖y‖ ≤ radius T R n := by
  intro y hy
  rw [EmbeddedCircle.carrier_move] at hy
  obtain ⟨z, hz, rfl⟩ := hy
  by_contra! hn
  have he := S.fixed.symm (S.H z) hn
  rw [Homeomorph.symm_apply_apply] at he
  rw [← he] at hn
  exact (not_lt_of_ge ((hR z hz).trans (radius_ge T R n))) hn

private structure Advance {T : System mode} {R : ℝ} {n : ℕ} (S : Stage T R n) where
  next : Stage T R (n + 1)
  displacement : ∀ x, dist (next.H x) (S.H x) ≤ T.L * S.b
  inverse_displacement : ∀ x, dist (next.H.symm x) (S.H.symm x) ≤ inverseConstant T * budget n
  homotopy : ContinuousMap.Homotopy (T.initial.move S.H).toLoop (T.initial.move next.H).toLoop
  trace : ∀ t s, ∃ y ∈ (T.initial.move next.H).carrier, dist (homotopy (t, s)) y < next.b / 3
  placement : ∀ g : mode.Index,
    minSeparation (T.initial.move S.H).carrier (mode.target (T.initial.move S.H) g) ≤ S.b →
    minSeparation (T.initial.move next.H).carrier (mode.target (T.initial.move next.H) g) < next.b

private theorem advance_exists {T : System mode} {R : ℝ} {n : ℕ} (S : Stage T R n)
    (hR : ∀ y ∈ T.initial.carrier, ‖y‖ ≤ R) : Nonempty (Advance S) := by
  let P := T.initial.move S.H
  obtain ⟨C⟩ := T.candidates P S.b S.admissible S.b_pos
  have hfix (m : ℕ) : FixedOutsideBall (C.move m) (radius T R n + T.L * S.b) := by
    intro x hx
    apply C.fixesFar
    intro y hy
    have hnorm := stage_carrier_norm S hR y hy
    have htri := dist_triangle x y (0 : Space)
    simp only [dist_zero_right] at htri
    linarith
  obtain ⟨e, he, hprev⟩ := Metric.uniformContinuous_iff.mp
    (S.fixed.symm.uniformContinuous S.H.symm.continuous) (budget (n + 1)) (budget_pos _)
  obtain ⟨d, hd, hcommon⟩ := common_modulus_of_uniform_limit
    (fun m => (C.move m).symm.continuous) (fun m => (hfix m).symm) C.inverse_tendsto he
  let b' := min (budget (n + 1)) (d / (2 * T.L))
  have hb' : 0 < b' :=
    lt_min (budget_pos _) (div_pos hd (mul_pos (by norm_num) T.L_pos))
  have hbscale : b' ≤ budget (n + 1) := min_le_left _ _
  have hbd : T.L * b' < d := by
    calc
      T.L * b' ≤ T.L * (d / (2 * T.L)) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) T.L_pos.le
      _ = d / 2 := by field_simp [T.L_pos.ne']
      _ < d := by linarith
  -- The scale and its inverse modulus are now fixed. Select the thin candidate.
  obtain ⟨m, hm⟩ := (C.error_tendsto.eventually (gt_mem_nhds (show 0 < b' / 3 by linarith))).exists
  have hr : radius T R n + T.L * S.b ≤ radius T R (n + 1) := by
    rw [radius_succ]
    exact add_le_add_right (by simpa only [mul_assoc] using!
      mul_le_mul_of_nonneg_left S.b_le T.L_pos.le) _
  let S' : Stage T R (n + 1) :=
    { H := S.H.trans (C.move m)
      b := b'
      b_pos := hb'
      b_le := hbscale.trans (by
        simpa only [one_mul] using!
          mul_le_mul_of_nonneg_right (le_max_left 1 T.initialScale) (budget_pos (n + 1)).le)
      fixed := fun x hx => by
        have hx' := hr.trans_lt hx
        have hx₀ : radius T R n < ‖x‖ := by
          have := mul_pos T.L_pos S.b_pos
          linarith
        change C.move m (S.H x) = x
        rw [S.fixed x hx₀, hfix m x hx']
      protected_fixed := fun x hx => by
        change C.move m (S.H x) = x
        exact (congrArg (C.move m) (S.protected_fixed hx)).trans (C.fixesProtected m hx)
      admissible := C.preserves m
      inverse_modulus := fun x y hxy => by
        change dist (S.H.symm ((C.move m).symm x)) (S.H.symm ((C.move m).symm y)) ≤ _
        refine (hprev (hcommon m x y (hxy.trans_lt hbd))).le.trans ?_
        simpa only [one_mul] using!
          mul_le_mul_of_nonneg_right (le_max_left 1 (T.L * T.initialScale)) (budget_pos (n + 1)).le }
  refine ⟨{ next := S', displacement := fun x => C.displacement m (S.H x)
            inverse_displacement := ?_, homotopy := C.homotopy m, trace := ?_, placement := ?_ }⟩
  · intro x
    apply S.inverse_modulus
    simpa only [Homeomorph.apply_symm_apply, dist_comm] using! C.displacement m ((C.move m).symm x)
  · intro t s
    obtain ⟨y, hy, hd'⟩ := C.trace m t s
    exact ⟨y, hy, hd'.trans_lt hm⟩
  · intro g hg
    exact (C.placement m g hg).trans_lt (by linarith)

private noncomputable def advance {T : System mode} {R : ℝ} {n : ℕ} (S : Stage T R n)
    (hR : ∀ y ∈ T.initial.carrier, ‖y‖ ≤ R) : Advance S :=
  Classical.choice (advance_exists S hR)

private noncomputable def stages (T : System mode) (R : ℝ)
    (hR : ∀ y ∈ T.initial.carrier, ‖y‖ ≤ R) : ∀ n, Stage T R n
  | 0 => firstStage T R
  | n + 1 => (advance (stages T R hR n) hR).next

/-- The convergent iteration, with the homotopy trace and placement bounds
retained at every stage. -/
structure Result (T : System mode) where
  stage : ℕ → Space ≃ₜ Space
  stage_zero : stage 0 = Homeomorph.refl Space
  stage_admissible : ∀ n, T.admissible (T.initial.move (stage n))
  stage_fixesProtected : ∀ n, EqOn (stage n) id T.fixedSet
  scale : ℕ → ℝ
  scale_zero : scale 0 = T.initialScale
  scale_pos : ∀ n, 0 < scale n
  scale_tendsto : Tendsto scale atTop (𝓝 0)
  limit : Space ≃ₜ Space
  forward_tendsto : TendstoUniformly (fun n x => stage n x) (fun x => limit x) atTop
  inverse_tendsto : TendstoUniformly (fun n x => (stage n).symm x) (fun x => limit.symm x) atTop
  bounded_support : ∃ R, FixedOutsideBall limit R
  fixesProtected : EqOn limit id T.fixedSet
  homotopy : ∀ n, ContinuousMap.Homotopy (T.initial.move (stage n)).toLoop
    (T.initial.move (stage (n + 1))).toLoop
  trace : ∀ n t s, ∃ y ∈ (T.initial.move (stage (n + 1))).carrier,
    dist (homotopy n (t, s)) y < scale (n + 1) / 3
  placement : ∀ n (g : mode.Index),
    minSeparation (T.initial.move (stage n)).carrier (mode.target (T.initial.move (stage n)) g) ≤ scale n →
    minSeparation (T.initial.move (stage (n + 1))).carrier
      (mode.target (T.initial.move (stage (n + 1))) g) < scale (n + 1)

def Result.curve {T : System mode} (I : Result T) (n : ℕ) : EmbeddedCircle :=
  T.initial.move (I.stage n)

def Result.limitCurve {T : System mode} (I : Result T) : EmbeddedCircle :=
  T.initial.move I.limit

theorem Result.curve_zero {T : System mode} (I : Result T) : I.curve 0 = T.initial := by
  simp [Result.curve, I.stage_zero]

theorem Result.hasCompactSupport {T : System mode} (I : Result T) :
    HasCompactSupport (fun x => I.limit x - x) := by
  obtain ⟨R, hR⟩ := I.bounded_support
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space) R) ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  exact le_of_not_gt fun h => hx (sub_eq_zero.mpr (hR x h))

theorem Result.fixedSet_subset_limitCurve {T : System mode} (I : Result T)
    (h : T.fixedSet ⊆ T.initial.carrier) : T.fixedSet ⊆ I.limitCurve.carrier := by
  intro x hx
  rw [Result.limitCurve, EmbeddedCircle.carrier_move]
  exact ⟨x, h hx, I.fixesProtected hx⟩

set_option maxHeartbeats 800000 in
/-- Build the ambient iteration from the one-step hypothesis. -/
theorem build (T : System mode) : Nonempty (Result T) := by
  obtain ⟨R, hR⟩ := T.initial.compact_carrier.isBounded.exists_norm_le
  let S := stages T R hR
  let A := fun n => advance (S n) hR
  have hfstep (n : ℕ) (x : Space) :
      dist ((S (n + 1)).H x) ((S n).H x) ≤ (T.L * scaleConstant T) * budget n := by
    refine ((A n).displacement x).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (S n).b_le T.L_pos.le
  obtain ⟨f, hf⟩ := uniform_limit_of_geometric_steps (F := fun n x => (S n).H x) hfstep
  have hgstep (n : ℕ) (x : Space) :
      dist ((S (n + 1)).H.symm x) ((S n).H.symm x) ≤ inverseConstant T * budget n :=
    (A n).inverse_displacement x
  obtain ⟨g, hg⟩ := uniform_limit_of_geometric_steps (F := fun n x => (S n).H.symm x) hgstep
  obtain ⟨K, hK, hKinv⟩ := homeomorph_of_uniform_limits (fun n => (S n).H) hf hg
  have hfun : (fun x => K x) = f := funext hK
  have hinv : (fun x => K.symm x) = g := funext hKinv
  refine ⟨{ stage := fun n => (S n).H, stage_zero := rfl
            stage_admissible := fun n => (S n).admissible
            stage_fixesProtected := fun n => (S n).protected_fixed
            scale := fun n => (S n).b, scale_zero := rfl, scale_pos := fun n => (S n).b_pos
            scale_tendsto := ?_, limit := K, forward_tendsto := by rw [hfun]; exact hf
            inverse_tendsto := by rw [hinv]; exact hg, bounded_support := ?_, fixesProtected := ?_
            homotopy := fun n => (A n).homotopy, trace := fun n => (A n).trace
            placement := fun n => (A n).placement }⟩
  · exact squeeze_zero (fun n => (S n).b_pos.le) (fun n => (S n).b_le)
      (by simpa using budget_tendsto.const_mul (scaleConstant T))
  · refine ⟨R + 2 * T.L * scaleConstant T, fun x hx => ?_⟩
    rw [hK]
    have he (n : ℕ) : (S n).H x = x := (S n).fixed x ((radius_le T R n).trans_lt hx)
    exact tendsto_nhds_unique (hf.tendsto_at x) (by simpa only [he] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => x) atTop (𝓝 x)))
  · intro x hx
    change K x = x
    rw [hK]
    have he (n : ℕ) : (S n).H x = x := (S n).protected_fixed hx
    exact tendsto_nhds_unique (hf.tendsto_at x) (by simpa only [he] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => x) atTop (𝓝 x)))

end

end CookBorromean.Iteration
