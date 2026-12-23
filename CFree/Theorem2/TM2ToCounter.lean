module
-- Adapted from Qiyuan (Alex) Gu’s CFree for Lean 4.35.0. See NOTICE.md and licenses/Apache-2.0.txt.

public import CFree.Theorem2.CounterMachineLemma
public import Mathlib.Computability.TuringMachine.ToPartrec
public import Mathlib.Computability.PartrecCode

@[expose] public section

set_option backward.privateInPublic true


/-!
# Section 3.1: Universal Counter Machine from Mathlib's `Turing.PartrecToTM2`

This module constructs:
- `CounterMachine.toRaw`: raw primitive-recursive-friendly representation of a counter machine.
- A fixed universal 8-register deterministic counter-machine core simulating `Turing.PartrecToTM2.tr`
  on a fixed universal `Turing.ToPartrec.Code` evaluating `(Nat.Partrec.Code.ofNatCode e).eval a`.
- `univTreeMachine (e : ℕ)`: the wrapped counter machine obtained by prepending an `e`-step
  increment chain on `regE` to the fixed core.
- `primrec_univTreeMachine_raw`: `Primrec (fun e : ℕ => (univTreeMachine e).toRaw)`.
- `univTreeMachine_spec` and `exists_univTreeMachine_of_computable`: connecting `univTreeMachine e`
  to `TreeSubroutine.wrap` for any computable tree `D : List ℕ → Bool`.
-/

namespace CFree

/-! ### Raw Representation of a Counter Machine -/

/-- Raw encoding of a `RegOp` as `(tag, regIndex)`. -/
def RegOp.toRaw {R : ℕ} : RegOp R → ℕ × ℕ
  | .inc r => (0, r.1)
  | .dec r => (1, r.1)
  | .isZero r => (2, r.1)
  | .noop => (3, 0)

/-- Raw representation of a `CounterMachine` as `(numStates, numRegs, rawArrows)`. -/
def CounterMachine.toRaw (M : CounterMachine) : ℕ × ℕ × List (ℕ × ℕ × ℕ × ℕ) :=
  (M.numStates, M.numRegs,
    M.arrows.map fun a => (a.src.1, a.dst.1, a.op.toRaw.1, a.op.toRaw.2))

/-! ### Abstract Deterministic Counter Machines (`DetCM`) and Ray-Lifting -/

section DetCM

/-- A deterministic instruction at a control state of a counter machine. -/
inductive DetInstr (Q : Type) (R : ℕ) where
  | halt
  | noop (next : Q)
  | inc (r : Fin R) (next : Q)
  | branch (r : Fin R) (onDec : Q) (onZero : Q)

/-- A deterministic counter machine with abstract state space `Q` and `R` registers. -/
structure DetCM (Q : Type) (R : ℕ) where
  prog : Q → DetInstr Q R

/-- Standard natural-number one-step transition function for a `DetCM`. -/
def DetCM.step {Q : Type} {R : ℕ} (M : DetCM Q R) (c : Q × (Fin R → ℕ)) :
    Option (Q × (Fin R → ℕ)) :=
  match M.prog c.1 with
  | .halt => none
  | .noop q' => some (q', c.2)
  | .inc r q' => some (q', Function.update c.2 r (c.2 r + 1))
  | .branch r qDec qZero =>
    if c.2 r = 0 then some (qZero, c.2)
    else some (qDec, Function.update c.2 r (c.2 r - 1))

/-- Lift natural-number register values into `RegVal` along fixed ray copy indices. -/
def liftRegs {R : ℕ} (copies : Fin R → ℕ) (v : Fin R → ℕ) : Fin R → RegVal :=
  fun r => RegVal.ray (copies r) (v r)

/-- Compile a single `DetInstr` at state `src : Fin N` to 0, 1, or 2 `Arrow`s. -/
def DetInstr.toArrows {Q : Type} {N R : ℕ} (e : Q ≃ Fin N) (src : Fin N) :
    DetInstr Q R → List (Arrow N R)
  | .halt => []
  | .noop q' => [⟨src, e q', .noop⟩]
  | .inc r q' => [⟨src, e q', .inc r⟩]
  | .branch r qDec qZero => [⟨src, e qDec, .dec r⟩, ⟨src, e qZero, .isZero r⟩]

/-- Compile a `DetCM Q R` to a concrete `List (Arrow N R)` via `e : Q ≃ Fin N`. -/
def DetCM.compileArrows {Q : Type} {N R : ℕ} (M : DetCM Q R) (e : Q ≃ Fin N) :
    List (Arrow N R) :=
  (List.finRange N).flatMap fun src => (M.prog (e.symm src)).toArrows e src

private lemma toArrows_src {Q : Type} {N R : ℕ} (e : Q ≃ Fin N) (src : Fin N)
    (ins : DetInstr Q R) {a : Arrow N R} (ha : a ∈ ins.toArrows e src) :
    a.src = src := by
  cases ins <;> simp [DetInstr.toArrows] at ha
  · subst ha; rfl
  · subst ha; rfl
  · rcases ha with rfl | rfl <;> rfl

private lemma toArrows_det {Q : Type} {N R : ℕ} (e : Q ≃ Fin N) (src : Fin N)
    (ins : DetInstr Q R) (i j : Fin (ins.toArrows e src).length)
    (c c₁ c₂ : Fin N × (Fin R → RegVal))
    (h1 : ((ins.toArrows e src)[i]).ValidStep c c₁)
    (h2 : ((ins.toArrows e src)[j]).ValidStep c c₂) :
    i = j := by
  cases ins with
  | halt => exact Fin.elim0 (by simpa [DetInstr.toArrows] using i)
  | noop q' =>
    have hi : i.1 = 0 := by have := i.2; simp [DetInstr.toArrows] at this; omega
    have hj : j.1 = 0 := by have := j.2; simp [DetInstr.toArrows] at this; omega
    exact Fin.ext (hi.trans hj.symm)
  | inc r q' =>
    have hi : i.1 = 0 := by have := i.2; simp [DetInstr.toArrows] at this; omega
    have hj : j.1 = 0 := by have := j.2; simp [DetInstr.toArrows] at this; omega
    exact Fin.ext (hi.trans hj.symm)
  | branch r qDec qZero =>
    rcases i with ⟨iv, hi'⟩
    rcases j with ⟨jv, hj'⟩
    simp only [DetInstr.toArrows, List.length_cons, List.length_nil] at hi' hj'
    have hi : iv = 0 ∨ iv = 1 := by omega
    have hj : jv = 0 ∨ jv = 1 := by omega
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · rfl
    · exfalso
      simp only [DetInstr.toArrows] at h1 h2
      dsimp [Arrow.ValidStep, RegOp.ValidStep] at h1 h2
      rw [h2.2.2.1] at h1; simp at h1
    · exfalso
      simp only [DetInstr.toArrows] at h1 h2
      dsimp [Arrow.ValidStep, RegOp.ValidStep] at h1 h2
      rw [h1.2.2.1] at h2; simp at h2
    · rfl

private lemma flatMap_det_aux {N R : ℕ} (L : List (Fin N)) (hNodup : L.Nodup)
    (f : Fin N → List (Arrow N R))
    (hsrc : ∀ src ∈ L, ∀ a ∈ f src, a.src = src)
    (hdet : ∀ src ∈ L, ∀ (i j : Fin (f src).length) (c c₁ c₂ : Fin N × (Fin R → RegVal)),
      ((f src)[i]).ValidStep c c₁ → ((f src)[j]).ValidStep c c₂ → i = j) :
    ∀ (i j : Fin (L.flatMap f).length) (c c₁ c₂ : Fin N × (Fin R → RegVal)),
      ((L.flatMap f)[i]).ValidStep c c₁ → ((L.flatMap f)[j]).ValidStep c c₂ → i = j := by
  induction L with
  | nil =>
    intro i; exact Fin.elim0 (by simpa using i)
  | cons a t ih =>
    rw [List.nodup_cons] at hNodup
    intro i j c c₁ c₂ h1 h2
    have hflat : (a :: t).flatMap f = f a ++ t.flatMap f := List.flatMap_cons
    have hi1 : i.1 < (f a ++ t.flatMap f).length := by rw [← hflat]; exact i.2
    have hj1 : j.1 < (f a ++ t.flatMap f).length := by rw [← hflat]; exact j.2
    have hv1 : ((f a ++ t.flatMap f)[i.1]'hi1).ValidStep c c₁ := by
      have hEq : (f a ++ t.flatMap f)[i.1]'hi1 = ((a :: t).flatMap f)[i] := by
        simp only [List.flatMap_cons]; rfl
      rw [hEq]; exact h1
    have hv2 : ((f a ++ t.flatMap f)[j.1]'hj1).ValidStep c c₂ := by
      have hEq : (f a ++ t.flatMap f)[j.1]'hj1 = ((a :: t).flatMap f)[j] := by
        simp only [List.flatMap_cons]; rfl
      rw [hEq]; exact h2
    by_cases hia : i.1 < (f a).length <;> by_cases hja : j.1 < (f a).length
    · rw [List.getElem_append_left hia] at hv1
      rw [List.getElem_append_left hja] at hv2
      have hEq := hdet a (by simp) ⟨i.1, hia⟩ ⟨j.1, hja⟩ c c₁ c₂ hv1 hv2
      exact Fin.ext (by simpa using congrArg Fin.val hEq)
    · exfalso
      rw [List.getElem_append_left hia] at hv1
      rw [List.getElem_append_right (by omega)] at hv2
      have hs1 : c.1 = a := hv1.1.trans (hsrc a (by simp) _ (List.getElem_mem hia))
      have hmem : (t.flatMap f)[j.1 - (f a).length]'(by rw [List.length_append] at hj1; omega) ∈
          t.flatMap f := List.getElem_mem _
      rw [List.mem_flatMap] at hmem
      rcases hmem with ⟨b, hbt, hfb⟩
      have hs2 : c.1 = b := hv2.1.trans (hsrc b (by simp [hbt]) _ hfb)
      have hab : a = b := hs1.symm.trans hs2
      subst hab; exact hNodup.1 hbt
    · exfalso
      rw [List.getElem_append_right (by omega)] at hv1
      rw [List.getElem_append_left hja] at hv2
      have hs2 : c.1 = a := hv2.1.trans (hsrc a (by simp) _ (List.getElem_mem hja))
      have hmem : (t.flatMap f)[i.1 - (f a).length]'(by rw [List.length_append] at hi1; omega) ∈
          t.flatMap f := List.getElem_mem _
      rw [List.mem_flatMap] at hmem
      rcases hmem with ⟨b, hbt, hfb⟩
      have hs1 : c.1 = b := hv1.1.trans (hsrc b (by simp [hbt]) _ hfb)
      have hab : a = b := hs2.symm.trans hs1
      subst hab; exact hNodup.1 hbt
    · rw [List.getElem_append_right (by omega)] at hv1
      rw [List.getElem_append_right (by omega)] at hv2
      have hi' : i.1 - (f a).length < (t.flatMap f).length := by rw [List.length_append] at hi1; omega
      have hj' : j.1 - (f a).length < (t.flatMap f).length := by rw [List.length_append] at hj1; omega
      have hEq := ih hNodup.2
        (fun src hs => hsrc src (by simp [hs]))
        (fun src hs => hdet src (by simp [hs]))
        ⟨i.1 - (f a).length, hi'⟩ ⟨j.1 - (f a).length, hj'⟩ c c₁ c₂ hv1 hv2
      have hval := congrArg Fin.val hEq
      dsimp at hval
      exact Fin.ext (by omega)

lemma DetCM.compileArrows_det {Q : Type} {N R : ℕ} (M : DetCM Q R) (e : Q ≃ Fin N) :
    ∀ (i j : Fin (M.compileArrows e).length) (c c₁ c₂ : Fin N × (Fin R → RegVal)),
      ((M.compileArrows e)[i]).ValidStep c c₁ → ((M.compileArrows e)[j]).ValidStep c c₂ → i = j :=
  flatMap_det_aux (List.finRange N) (List.nodup_finRange N)
    (fun src => (M.prog (e.symm src)).toArrows e src)
    (fun src _ _ ha => toArrows_src e src _ ha)
    (fun src _ => toArrows_det e src _)

lemma DetCM.compileArrows_no_out {Q : Type} {N R : ℕ} (M : DetCM Q R) (e : Q ≃ Fin N)
    {q : Q} (hhalt : M.prog q = .halt) :
    ∀ a ∈ M.compileArrows e, a.src ≠ e q := by
  intro a ha hsrc
  unfold compileArrows at ha
  rw [List.mem_flatMap] at ha
  rcases ha with ⟨src, _, hmem⟩
  have h1 : a.src = src := toArrows_src e src _ hmem
  have h2 : src = e q := h1.symm.trans hsrc
  subst h2
  simp [hhalt, DetInstr.toArrows] at hmem

lemma DetCM.compileArrows_step_fwd {Q : Type} {N R : ℕ} (M : DetCM Q R) (e : Q ≃ Fin N)
    (copies : Fin R → ℕ) {q q' : Q} {v v' : Fin R → ℕ}
    (hstep : M.step (q, v) = some (q', v')) :
    ∃ idx : Fin (M.compileArrows e).length,
      ((M.compileArrows e)[idx]).ValidStep (e q, liftRegs copies v) (e q', liftRegs copies v') := by
  have hmem_of : ∀ a : Arrow N R, a ∈ (M.prog q).toArrows e (e q) →
      a.ValidStep (e q, liftRegs copies v) (e q', liftRegs copies v') →
      ∃ idx : Fin (M.compileArrows e).length,
        ((M.compileArrows e)[idx]).ValidStep (e q, liftRegs copies v) (e q', liftRegs copies v') := by
    intro a ha hv
    have hin : a ∈ M.compileArrows e := by
      unfold compileArrows
      rw [List.mem_flatMap]
      refine ⟨e q, List.mem_finRange _, ?_⟩
      simpa using ha
    rw [List.mem_iff_getElem] at hin
    rcases hin with ⟨k, hk, hget⟩
    exact ⟨⟨k, hk⟩, by simpa [hget] using hv⟩
  dsimp only [DetCM.step] at hstep
  cases hp : M.prog q with
  | halt => rw [hp] at hstep; simp at hstep
  | noop qnext =>
    rw [hp] at hstep; simp at hstep; rcases hstep with ⟨rfl, rfl⟩
    exact hmem_of ⟨e q, e qnext, .noop⟩ (by simp [hp, DetInstr.toArrows]) ⟨rfl, rfl, rfl⟩
  | inc r qnext =>
    rw [hp] at hstep; simp at hstep; rcases hstep with ⟨rfl, rfl⟩
    refine hmem_of ⟨e q, e qnext, .inc r⟩ (by simp [hp, DetInstr.toArrows]) ⟨rfl, rfl, ?_⟩
    funext j
    by_cases hj : j = r
    · subst hj; simp [liftRegs, RegVal.succ]
    · simp [liftRegs, Function.update_of_ne hj]
  | branch r qDec qZero =>
    rw [hp] at hstep
    by_cases hz : v r = 0
    · simp [hz] at hstep; rcases hstep with ⟨rfl, rfl⟩
      refine hmem_of ⟨e q, e qZero, .isZero r⟩ (by simp [hp, DetInstr.toArrows]) ⟨rfl, rfl, ?_, rfl⟩
      simp [liftRegs, hz, RegVal.pred]
    · simp [hz] at hstep; rcases hstep with ⟨rfl, rfl⟩
      refine hmem_of ⟨e q, e qDec, .dec r⟩ (by simp [hp, DetInstr.toArrows]) ⟨rfl, rfl, ?_, ?_⟩
      · obtain ⟨m, hm⟩ : ∃ m, v r = m + 1 := ⟨v r - 1, by omega⟩
        simp [liftRegs, hm, RegVal.pred]
      · intro j hj; simp [liftRegs, Function.update_of_ne hj]

lemma DetCM.compileArrows_step_bwd {Q : Type} {N R : ℕ} (M : DetCM Q R) (e : Q ≃ Fin N)
    (copies : Fin R → ℕ) {q : Q} {v : Fin R → ℕ} {c' : Fin N × (Fin R → RegVal)}
    {idx : Fin (M.compileArrows e).length}
    (hv : ((M.compileArrows e)[idx]).ValidStep (e q, liftRegs copies v) c') :
    ∃ q' v', M.step (q, v) = some (q', v') ∧ c' = (e q', liftRegs copies v') := by
  change ((M.compileArrows e)[idx.1]'idx.2).ValidStep _ _ at hv
  have ha : (M.compileArrows e)[idx.1]'idx.2 ∈ (List.finRange N).flatMap
      (fun src => (M.prog (e.symm src)).toArrows e src) := List.getElem_mem idx.2
  rw [List.mem_flatMap] at ha
  rcases ha with ⟨src, _, hmem⟩
  have hsrc : src = e q := (toArrows_src e src _ hmem).symm.trans hv.1.symm
  subst hsrc
  rw [Equiv.symm_apply_apply] at hmem
  cases hp : M.prog q with
  | halt => rw [hp] at hmem; simp [DetInstr.toArrows] at hmem
  | noop qnext =>
    rw [hp] at hmem; simp [DetInstr.toArrows] at hmem
    rw [hmem] at hv
    refine ⟨qnext, v, by simp [DetCM.step, hp], Prod.ext hv.2.1 hv.2.2⟩
  | inc r qnext =>
    rw [hp] at hmem; simp [DetInstr.toArrows] at hmem
    rw [hmem] at hv
    refine ⟨qnext, Function.update v r (v r + 1), by simp [DetCM.step, hp], Prod.ext hv.2.1 ?_⟩
    rw [hv.2.2]
    funext j
    by_cases hj : j = r
    · subst hj; simp [liftRegs, RegVal.succ]
    · simp [liftRegs, Function.update_of_ne hj]
  | branch r qDec qZero =>
    rw [hp] at hmem; simp [DetInstr.toArrows] at hmem
    rcases hmem with hEq | hEq <;> rw [hEq] at hv
    · dsimp [Arrow.ValidStep, RegOp.ValidStep] at hv
      have hnz : v r ≠ 0 := by
        intro hz; simp [liftRegs, hz, RegVal.pred] at hv
      obtain ⟨m, hm⟩ : ∃ m, v r = m + 1 := ⟨v r - 1, by omega⟩
      refine ⟨qDec, Function.update v r (v r - 1), by simp [DetCM.step, hp, hnz], Prod.ext hv.2.1 ?_⟩
      funext j
      by_cases hj : j = r
      · subst hj
        have hp' := hv.2.2.1
        simp [liftRegs, hm, RegVal.pred] at hp'
        simp [liftRegs, hm, hp']
      · rw [hv.2.2.2 j hj]; simp [liftRegs, Function.update_of_ne hj]
    · dsimp [Arrow.ValidStep, RegOp.ValidStep] at hv
      have hz : v r = 0 := by
        cases hvr : v r with
        | zero => rfl
        | succ m => simp [liftRegs, hvr, RegVal.pred] at hv
      exact ⟨qZero, v, by simp [DetCM.step, hp, hz], Prod.ext hv.2.1 hv.2.2.2⟩

/-- Forward execution: `StateTransition.Reaches M.step` compiles to a concrete finite run. -/
lemma DetCM.reaches_to_run {Q : Type} {N R : ℕ} (M : DetCM Q R) (e : Q ≃ Fin N)
    (copies : Fin R → ℕ) {c₀ c₁ : Q × (Fin R → ℕ)}
    (hreach : StateTransition.Reaches M.step c₀ c₁) :
    ∃ (len : ℕ) (cfg : Fin (len + 1) → Fin N × (Fin R → RegVal))
      (arr : Fin len → Fin (M.compileArrows e).length),
      (∀ i : Fin len, ((M.compileArrows e)[arr i]).ValidStep (cfg i.castSucc) (cfg i.succ)) ∧
      cfg 0 = (e c₀.1, liftRegs copies c₀.2) ∧
      cfg (Fin.last len) = (e c₁.1, liftRegs copies c₁.2) := by
  induction hreach using Relation.ReflTransGen.head_induction_on with
  | refl =>
    exact ⟨0, fun _ => (e c₁.1, liftRegs copies c₁.2), fun i => Fin.elim0 i, fun i => Fin.elim0 i, rfl, rfl⟩
  | @head a b hab _ ih =>
    rcases a with ⟨qa, va⟩
    rcases b with ⟨qb, vb⟩
    obtain ⟨idx, hstep⟩ := M.compileArrows_step_fwd e copies hab
    obtain ⟨len, cfg, arr, hval, h0, hlast⟩ := ih
    refine ⟨len + 1,
      fun i => if h : i.1 = 0 then (e qa, liftRegs copies va) else cfg ⟨i.1 - 1, by omega⟩,
      fun i => if h : i.1 = 0 then idx else arr ⟨i.1 - 1, by omega⟩,
      ?_, rfl, ?_⟩
    · intro i
      by_cases hi : i.1 = 0
      · simp only [hi, ↓reduceDIte, Fin.val_castSucc, Fin.val_succ]
        have h1 : ¬ (0 + 1 = 0) := by omega
        simp only [h1, ↓reduceDIte, Nat.add_sub_cancel]
        have hzero : (⟨0, by omega⟩ : Fin (len + 1)) = 0 := Fin.ext rfl
        rw [hzero, h0]; exact hstep
      · have hsucc : ¬ (i.1 + 1 = 0) := by omega
        simp only [hi, hsucc, ↓reduceDIte, Fin.val_castSucc, Fin.val_succ]
        have hsub' : (⟨i.1 + 1 - 1, by omega⟩ : Fin (len + 1)) = (⟨i.1 - 1, by omega⟩ : Fin len).succ :=
          Fin.ext (by dsimp; omega)
        have hcast : (⟨i.1 - 1, by omega⟩ : Fin (len + 1)) = (⟨i.1 - 1, by omega⟩ : Fin len).castSucc :=
          Fin.ext rfl
        rw [hsub', hcast]
        exact hval ⟨i.1 - 1, by omega⟩
    · have hne : ¬ (len + 1 = 0) := by omega
      simp only [Fin.val_last, hne, ↓reduceDIte, Nat.add_sub_cancel]
      exact hlast

/-- Soundness / uniqueness: any concrete run from `(e c₀.1, liftRegs copies c₀.2)` ending at a halting
    state `e q_target` must end at `(e c_end.1, liftRegs copies c_end.2)`. -/
lemma DetCM.reaches_sound {Q : Type} {N R : ℕ} (M : DetCM Q R) (e : Q ≃ Fin N)
    (copies : Fin R → ℕ) {c₀ c_end : Q × (Fin R → ℕ)} {q_target : Q}
    (hreach : StateTransition.Reaches M.step c₀ c_end)
    (hEndHalt : M.prog c_end.1 = .halt)
    (hTgtHalt : M.prog q_target = .halt)
    {len : ℕ} {cfg : Fin (len + 1) → Fin N × (Fin R → RegVal)}
    {arr : Fin len → Fin (M.compileArrows e).length}
    (hval : ∀ i : Fin len, ((M.compileArrows e)[arr i]).ValidStep (cfg i.castSucc) (cfg i.succ))
    (h0 : cfg 0 = (e c₀.1, liftRegs copies c₀.2))
    (hlast : (cfg (Fin.last len)).1 = e q_target) :
    q_target = c_end.1 ∧ cfg (Fin.last len) = (e c_end.1, liftRegs copies c_end.2) := by
  induction hreach using Relation.ReflTransGen.head_induction_on generalizing len with
  | refl =>
    cases len with
    | zero =>
      have hcfg : cfg (Fin.last 0) = (e c_end.1, liftRegs copies c_end.2) := h0
      have hq : e c_end.1 = e q_target := (congrArg Prod.fst hcfg).symm.trans hlast
      exact ⟨(e.injective hq).symm, hcfg⟩
    | succ len' =>
      exfalso
      have hv0 := hval 0
      rw [show (0 : Fin (len' + 1)).castSucc = 0 from rfl, h0] at hv0
      obtain ⟨q', v', hs, _⟩ := M.compileArrows_step_bwd e copies hv0
      simp [DetCM.step, hEndHalt] at hs
  | @head a b hab hrest ih =>
    rcases a with ⟨qa, va⟩
    rcases b with ⟨qb, vb⟩
    cases len with
    | zero =>
      exfalso
      have hq : e qa = e q_target := (congrArg Prod.fst h0).symm.trans hlast
      have hqa : qa = q_target := e.injective hq
      subst hqa
      have : M.step (qa, va) = none := by simp [DetCM.step, hTgtHalt]
      rw [this] at hab; cases hab
    | succ len' =>
      have hv0 := hval 0
      rw [show (0 : Fin (len' + 1)).castSucc = 0 from rfl, h0] at hv0
      obtain ⟨q', v', hs, hc1⟩ := M.compileArrows_step_bwd e copies hv0
      have hEq : (q', v') = (qb, vb) := Option.some.inj (hs.symm.trans hab)
      rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      exact ih
        (cfg := fun i => cfg i.succ)
        (arr := fun i => arr i.succ)
        (fun i => hval i.succ)
        hc1
        hlast

end DetCM

/-! ### Universal `Turing.ToPartrec.Code` Evaluating `(Nat.Partrec.Code.ofNatCode e).eval a` -/

section UnivCode

open Turing Turing.PartrecToTM2

private lemma partrec_univEval :
    Partrec₂ (fun e a : ℕ => (Nat.Partrec.Code.ofNatCode e).eval a) := by
  have h1 : Computable (fun e : ℕ => Nat.Partrec.Code.ofNatCode e) := by
    rw [← Nat.Partrec.Code.ofNatCode_eq]
    exact Computable.ofNat Nat.Partrec.Code
  exact Nat.Partrec.Code.eval_part.comp (h1.comp Computable.fst) Computable.snd

lemma exists_univToPartrecCode :
    ∃ c : Turing.ToPartrec.Code, ∀ e a : ℕ,
      c.eval [e, a] = pure <$> (Nat.Partrec.Code.ofNatCode e).eval a := by
  have hp' : @Nat.Partrec' 2 (fun v => (Nat.Partrec.Code.ofNatCode v.head).eval v.tail.head) :=
    Nat.Partrec'.part_iff₂.mpr partrec_univEval
  obtain ⟨c, hc⟩ := Turing.ToPartrec.Code.exists_code hp'
  refine ⟨c, fun e a => ?_⟩
  have h := hc ⟨[e, a], rfl⟩
  simpa [List.Vector.head, List.Vector.tail] using h

/-- Fixed universal `Turing.ToPartrec.Code` evaluating `(ofNatCode e).eval a` on input `[e, a]`. -/
noncomputable def univCode : Turing.ToPartrec.Code :=
  Classical.choose exists_univToPartrecCode

lemma univCode_spec (e a : ℕ) :
    univCode.eval [e, a] = pure <$> (Nat.Partrec.Code.ofNatCode e).eval a :=
  Classical.choose_spec exists_univToPartrecCode e a

/-- Transparent alias for the TM2 statement type. -/
abbrev LocalStmt := Turing.TM2.Stmt (fun _ : K' => Γ') Λ' (Option Γ')

/-- Transparent alias for the TM2 configuration type. -/
abbrev LocalCfg := Turing.TM2.Cfg (fun _ : K' => Γ') Λ' (Option Γ')

/-- Transparent alias for `PartrecToTM2.tr`. -/
def localTr (q : Λ') : LocalStmt := PartrecToTM2.tr q

/-- The finite set of accessible `TM2` labels for `univCode`. -/
noncomputable def univLabelSet : Finset Λ' :=
  PartrecToTM2.codeSupp univCode Cont'.halt

/-- The finite set of accessible `TM2` statements (and all sub-statements) for `univCode`. -/
noncomputable def univStmtSet : Finset LocalStmt :=
  open scoped Classical in
  univLabelSet.biUnion fun q => Turing.TM2.stmts₁ (localTr q)

abbrev UnivStmt := { s : LocalStmt // s ∈ univStmtSet }

lemma univLabelSet_supports :
    @Turing.TM2.Supports _ _ _ _ ⟨PartrecToTM2.trNormal univCode Cont'.halt⟩
      localTr univLabelSet :=
  PartrecToTM2.tr_supports univCode Cont'.halt

lemma tr_mem_univStmtSet {q : Λ'} (hq : q ∈ univLabelSet) :
    localTr q ∈ univStmtSet := by
  classical
  unfold univStmtSet
  rw [Finset.mem_biUnion]
  exact ⟨q, hq, Turing.TM2.stmts₁_self⟩

lemma univStmtSet_sub {s₁ s₂ : LocalStmt} (h₂ : s₂ ∈ univStmtSet)
    (h₁ : s₁ ∈ Turing.TM2.stmts₁ s₂) : s₁ ∈ univStmtSet := by
  classical
  unfold univStmtSet at h₂ ⊢
  rw [Finset.mem_biUnion] at h₂ ⊢
  rcases h₂ with ⟨q, hq, hs₂⟩
  exact ⟨q, hq, Turing.TM2.stmts₁_trans hs₂ h₁⟩

lemma univStmtSet_supportsStmt {s : LocalStmt} (hs : s ∈ univStmtSet) :
    Turing.TM2.SupportsStmt univLabelSet s := by
  classical
  unfold univStmtSet at hs
  rw [Finset.mem_biUnion] at hs
  rcases hs with ⟨q, hq, hq'⟩
  exact Turing.TM2.stmts₁_supportsStmt_mono hq' (univLabelSet_supports.2 q hq)

noncomputable def univInitStmt : UnivStmt :=
  ⟨localTr (PartrecToTM2.trNormal univCode Cont'.halt),
    tr_mem_univStmtSet univLabelSet_supports.1⟩

end UnivCode

/-! ### Base-5 Stack Encoding and Binary `trNat` Lemma -/

section StackCoding

open Turing Turing.PartrecToTM2

/-- Map `Γ'` into `{1, 2, 3, 4}` for base-5 stack coding. -/
def symCode : Γ' → ℕ
  | .consₗ => 1
  | .cons => 2
  | .bit0 => 3
  | .bit1 => 4

/-- Inverse of `symCode` on `Fin 5` (`0` = empty stack `none`). -/
def codeToOpt : Fin 5 → Option Γ'
  | ⟨0, _⟩ => none
  | ⟨1, _⟩ => some .consₗ
  | ⟨2, _⟩ => some .cons
  | ⟨3, _⟩ => some .bit0
  | ⟨4, _⟩ => some .bit1

/-- Base-5 encoding of a stack `List Γ'` (head is least significant digit, empty stack is `0`). -/
def encStack : List Γ' → ℕ
  | [] => 0
  | x :: xs => 5 * encStack xs + symCode x

lemma symCode_pos (x : Γ') : 1 ≤ symCode x := by cases x <;> decide
lemma symCode_lt (x : Γ') : symCode x < 5 := by cases x <;> decide

lemma codeToOpt_symCode (x : Γ') :
    codeToOpt ⟨symCode x, symCode_lt x⟩ = some x := by
  cases x <;> rfl

lemma encStack_div_five (L : List Γ') : encStack L / 5 = encStack L.tail := by
  cases L with
  | nil => rfl
  | cons x xs =>
    simp only [encStack, List.tail_cons]
    have hlt := symCode_lt x
    omega

lemma encStack_mod_five (L : List Γ') :
    codeToOpt ⟨encStack L % 5, Nat.mod_lt _ (by omega)⟩ = L.head? := by
  cases L with
  | nil => rfl
  | cons x xs =>
    simp only [encStack, List.head?_cons]
    have hlt := symCode_lt x
    have hmod : (5 * encStack xs + symCode x) % 5 = symCode x := by omega
    have hfin : (⟨(5 * encStack xs + symCode x) % 5, Nat.mod_lt _ (by omega)⟩ : Fin 5) =
        ⟨symCode x, hlt⟩ := Fin.ext hmod
    rw [hfin, codeToOpt_symCode]

/-- Recursive binary characterization of `PartrecToTM2.trNat`. -/
lemma trNat_eq_of_pos {n : ℕ} (hn : 0 < n) :
    trNat n = (if n % 2 = 0 then Γ'.bit0 else Γ'.bit1) :: trNat (n / 2) := by
  have hcast : ((n : Num) : ℕ) = n := by
    simp
  rcases hnum : (n : Num) with _ | p
  · rw [hnum] at hcast; simp [Num.cast_zero'] at hcast; omega
  · have hnp : (p : ℕ) = n := by rw [← hcast, hnum]; exact Num.cast_pos p
    cases p with
    | one =>
      have hn1 : n = 1 := by rw [← hnp]; exact PosNum.cast_one'
      subst hn1; simp [trNat, trNum, trPosNum]
    | bit0 q =>
      have hn2 : n = 2 * (q : ℕ) := by
        rw [← hnp, PosNum.cast_bit0]; omega
      have hmod : n % 2 = 0 := by omega
      have hdiv : n / 2 = (q : ℕ) := by omega
      simp only [trNat, hnum, trNum, trPosNum, hmod, ↓reduceIte, hdiv]
      have hqnum : ((q : ℕ) : Num) = Num.pos q := by
        rw [PosNum.cast_to_nat, PosNum.cast_to_num]
      rw [hqnum]
    | bit1 q =>
      have hn2 : n = 2 * (q : ℕ) + 1 := by
        rw [← hnp, PosNum.cast_bit1]; omega
      have hmod : n % 2 ≠ 0 := by omega
      have hdiv : n / 2 = (q : ℕ) := by omega
      simp only [trNat, hnum, trNum, trPosNum, hmod, ↓reduceIte, hdiv]
      have hqnum : ((q : ℕ) : Num) = Num.pos q := by
        rw [PosNum.cast_to_nat, PosNum.cast_to_num]
      rw [hqnum]

end StackCoding

/-! ### The Fixed 8-Register Universal TM2 Simulator (`UnivQ`, `univDetCM`) -/

section UnivSimulator

open Turing Turing.PartrecToTM2

/-- Number of registers of the universal subroutine (`3 ≤ 8`). -/
abbrev univNumRegs : ℕ := 8

def rA : Fin univNumRegs := ⟨0, by decide⟩
def rTmp : Fin univNumRegs := ⟨1, by decide⟩
def rCopyA : Fin univNumRegs := ⟨2, by decide⟩
def rE : Fin univNumRegs := ⟨3, by decide⟩
def rMain : Fin univNumRegs := ⟨4, by decide⟩
def rRev : Fin univNumRegs := ⟨5, by decide⟩
def rAux : Fin univNumRegs := ⟨6, by decide⟩
def rStack : Fin univNumRegs := ⟨7, by decide⟩

@[simp] lemma rA_ne_rTmp : rA ≠ rTmp := by decide
@[simp] lemma rTmp_ne_rA : rTmp ≠ rA := by decide
@[simp] lemma rA_ne_rCopyA : rA ≠ rCopyA := by decide
@[simp] lemma rCopyA_ne_rA : rCopyA ≠ rA := by decide
@[simp] lemma rTmp_ne_rCopyA : rTmp ≠ rCopyA := by decide
@[simp] lemma rCopyA_ne_rTmp : rCopyA ≠ rTmp := by decide
@[simp] lemma rA_ne_rE : rA ≠ rE := by decide
@[simp] lemma rE_ne_rA : rE ≠ rA := by decide
@[simp] lemma rTmp_ne_rE : rTmp ≠ rE := by decide
@[simp] lemma rE_ne_rTmp : rE ≠ rTmp := by decide
@[simp] lemma rCopyA_ne_rE : rCopyA ≠ rE := by decide
@[simp] lemma rE_ne_rCopyA : rE ≠ rCopyA := by decide
@[simp] lemma rMain_ne_rTmp : rMain ≠ rTmp := by decide
@[simp] lemma rTmp_ne_rMain : rTmp ≠ rMain := by decide
@[simp] lemma rRev_ne_rTmp : rRev ≠ rTmp := by decide
@[simp] lemma rTmp_ne_rRev : rTmp ≠ rRev := by decide
@[simp] lemma rMain_ne_rRev : rMain ≠ rRev := by decide
@[simp] lemma rRev_ne_rMain : rRev ≠ rMain := by decide
@[simp] lemma rMain_ne_rA : rMain ≠ rA := by decide
@[simp] lemma rA_ne_rMain : rA ≠ rMain := by decide
@[simp] lemma rMain_ne_rCopyA : rMain ≠ rCopyA := by decide
@[simp] lemma rCopyA_ne_rMain : rCopyA ≠ rMain := by decide
@[simp] lemma rMain_ne_rE : rMain ≠ rE := by decide
@[simp] lemma rE_ne_rMain : rE ≠ rMain := by decide
@[simp] lemma rRev_ne_rCopyA : rRev ≠ rCopyA := by decide
@[simp] lemma rCopyA_ne_rRev : rCopyA ≠ rRev := by decide
@[simp] lemma rRev_ne_rE : rRev ≠ rE := by decide
@[simp] lemma rE_ne_rRev : rE ≠ rRev := by decide
@[simp] lemma rRev_ne_rA : rRev ≠ rA := by decide
@[simp] lemma rA_ne_rRev : rA ≠ rRev := by decide

/-- Register assigned to each TM2 stack `k : K'`. -/
def stackReg : K' → Fin univNumRegs
  | .main => rMain
  | .rev => rRev
  | .aux => rAux
  | .stack => rStack

lemma stackReg_ne_rTmp (k : K') : stackReg k ≠ rTmp := by cases k <;> decide
lemma stackReg_ne_rA (k : K') : stackReg k ≠ rA := by cases k <;> decide

/-- Register holding the number being binary-encoded (`rCopyA` for `a`, `rE` for `e`). -/
def encReg (isE : Bool) : Fin univNumRegs :=
  if isE then rE else rCopyA

lemma encReg_ne_rTmp (isE : Bool) : encReg isE ≠ rTmp := by cases isE <;> decide
lemma encReg_ne_rA (isE : Bool) : encReg isE ≠ rA := by cases isE <;> decide
lemma encReg_ne_stackReg (isE : Bool) (k : K') : encReg isE ≠ stackReg k := by
  cases isE <;> cases k <;> decide

/-- `Fintype` instance for `K'`. -/
instance instFintypeK' : Fintype K' :=
  Fintype.ofEquiv (Fin 4)
    { toFun := fun i => match i with
        | ⟨0, _⟩ => .main | ⟨1, _⟩ => .rev | ⟨2, _⟩ => .aux | ⟨3, _⟩ => .stack
      invFun := fun k => match k with
        | .main => ⟨0, by decide⟩ | .rev => ⟨1, by decide⟩
        | .aux => ⟨2, by decide⟩ | .stack => ⟨3, by decide⟩
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun k => by cases k <;> rfl }

/-- High-level control locations of the universal simulator. -/
inductive MainQ where
  | start
  | pushConsA
  | encLoop (isE : Bool)
  | revToMain (isE : Bool)
  | pushConsE
  | tmExec (s : UnivStmt) (var : Option Γ')
  | checkResult
  | accept
  | reject

/-- Continuation tag for `PopOp`. -/
inductive PopCont where
  | revToMain (isE : Bool)
  | tmPop (s : UnivStmt) (var : Option Γ')
  | tmPeek (s : UnivStmt) (var : Option Γ')
  | checkResult

/-- Full finite state space of the fixed universal simulator. -/
inductive UnivQ where
  | main (q : MainQ)
  | copyDec
  | copyIncTmp
  | copyIncCopy
  | copyBack
  | copyBackInc
  | pushMul (k : K') (x : Γ') (ret : MainQ) (step : Fin 6)
  | pushAdd (k : K') (x : Γ') (ret : MainQ) (rem : Fin 4)
  | pushBack (k : K') (ret : MainQ) (step : Fin 2)
  | popDiv (k : K') (cont : PopCont) (step : Fin 6)
  | popBack (k : K') (cont : PopCont) (rem : Fin 5) (step : Fin 2)
  | div2Check (isE : Bool) (step : Fin 4)
  | div2Back (isE : Bool) (bit : Bool) (step : Fin 2)

noncomputable instance instFintypeMainQ : Fintype MainQ := by
  classical
  let T := Fin 6 ⊕ Bool ⊕ Bool ⊕ (UnivStmt × Option Γ')
  refine Fintype.ofEquiv T
    { toFun := fun t => match t with
        | .inl ⟨0, _⟩ => .start
        | .inl ⟨1, _⟩ => .pushConsA
        | .inl ⟨2, _⟩ => .pushConsE
        | .inl ⟨3, _⟩ => .checkResult
        | .inl ⟨4, _⟩ => .accept
        | .inl ⟨5, _⟩ => .reject
        | .inr (.inl b) => .encLoop b
        | .inr (.inr (.inl b)) => .revToMain b
        | .inr (.inr (.inr (s, v))) => .tmExec s v
      invFun := fun q => match q with
        | .start => .inl ⟨0, by decide⟩
        | .pushConsA => .inl ⟨1, by decide⟩
        | .pushConsE => .inl ⟨2, by decide⟩
        | .checkResult => .inl ⟨3, by decide⟩
        | .accept => .inl ⟨4, by decide⟩
        | .reject => .inl ⟨5, by decide⟩
        | .encLoop b => .inr (.inl b)
        | .revToMain b => .inr (.inr (.inl b))
        | .tmExec s v => .inr (.inr (.inr (s, v)))
      left_inv := fun t => by
        rcases t with i | b | b | ⟨s, v⟩
        · fin_cases i <;> rfl
        · rfl
        · rfl
        · rfl
      right_inv := fun q => by cases q <;> rfl }

noncomputable instance instFintypePopCont : Fintype PopCont := by
  classical
  let T := Unit ⊕ Bool ⊕ (UnivStmt × Option Γ') ⊕ (UnivStmt × Option Γ')
  refine Fintype.ofEquiv T
    { toFun := fun t => match t with
        | .inl () => .checkResult
        | .inr (.inl b) => .revToMain b
        | .inr (.inr (.inl (s, v))) => .tmPop s v
        | .inr (.inr (.inr (s, v))) => .tmPeek s v
      invFun := fun c => match c with
        | .checkResult => .inl ()
        | .revToMain b => .inr (.inl b)
        | .tmPop s v => .inr (.inr (.inl (s, v)))
        | .tmPeek s v => .inr (.inr (.inr (s, v)))
      left_inv := fun t => by rcases t with ⟨⟩ | b | ⟨s, v⟩ | ⟨s, v⟩ <;> rfl
      right_inv := fun c => by cases c <;> rfl }

noncomputable instance instFintypeUnivQ : Fintype UnivQ := by
  classical
  let T :=
    MainQ ⊕ Fin 5 ⊕
    (K' × Γ' × MainQ × Fin 6) ⊕
    (K' × Γ' × MainQ × Fin 4) ⊕
    (K' × MainQ × Fin 2) ⊕
    (K' × PopCont × Fin 6) ⊕
    (K' × PopCont × Fin 5 × Fin 2) ⊕
    (Bool × Fin 4) ⊕
    (Bool × Bool × Fin 2)
  refine Fintype.ofEquiv T
    { toFun := fun t => match t with
        | .inl q => .main q
        | .inr (.inl ⟨0, _⟩) => .copyDec
        | .inr (.inl ⟨1, _⟩) => .copyIncTmp
        | .inr (.inl ⟨2, _⟩) => .copyIncCopy
        | .inr (.inl ⟨3, _⟩) => .copyBack
        | .inr (.inl ⟨4, _⟩) => .copyBackInc
        | .inr (.inr (.inl (k, x, r, s))) => .pushMul k x r s
        | .inr (.inr (.inr (.inl (k, x, r, s)))) => .pushAdd k x r s
        | .inr (.inr (.inr (.inr (.inl (k, r, s))))) => .pushBack k r s
        | .inr (.inr (.inr (.inr (.inr (.inl (k, c, s)))))) => .popDiv k c s
        | .inr (.inr (.inr (.inr (.inr (.inr (.inl (k, c, rm, s))))))) => .popBack k c rm s
        | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (b, s)))))))) => .div2Check b s
        | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (b1, b2, s)))))))) => .div2Back b1 b2 s
      invFun := fun q => match q with
        | .main m => .inl m
        | .copyDec => .inr (.inl ⟨0, by decide⟩)
        | .copyIncTmp => .inr (.inl ⟨1, by decide⟩)
        | .copyIncCopy => .inr (.inl ⟨2, by decide⟩)
        | .copyBack => .inr (.inl ⟨3, by decide⟩)
        | .copyBackInc => .inr (.inl ⟨4, by decide⟩)
        | .pushMul k x r s => .inr (.inr (.inl (k, x, r, s)))
        | .pushAdd k x r s => .inr (.inr (.inr (.inl (k, x, r, s))))
        | .pushBack k r s => .inr (.inr (.inr (.inr (.inl (k, r, s)))))
        | .popDiv k c s => .inr (.inr (.inr (.inr (.inr (.inl (k, c, s))))))
        | .popBack k c rm s => .inr (.inr (.inr (.inr (.inr (.inr (.inl (k, c, rm, s)))))))
        | .div2Check b s => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (b, s))))))))
        | .div2Back b1 b2 s => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (b1, b2, s))))))))
      left_inv := fun t => by
        rcases t with q | i | ⟨k, x, r, s⟩ | ⟨k, x, r, s⟩ | ⟨k, r, s⟩ |
          ⟨k, c, s⟩ | ⟨k, c, rm, s⟩ | ⟨b, s⟩ | ⟨b1, b2, s⟩
        · rfl
        · fin_cases i <;> rfl
        all_goals rfl
      right_inv := fun q => by cases q <;> rfl }

/-- Dispatch destination after popping `o : Option Γ'` for a given `PopCont`. -/
noncomputable def dispatchPop (cont : PopCont) (o : Option Γ') : UnivQ :=
  match cont with
  | .revToMain isE =>
    match o with
    | none => if isE then .main (.tmExec univInitStmt none) else .main .pushConsE
    | some x => .pushMul .main x (.revToMain isE) ⟨0, by decide⟩
  | .tmPop s var =>
    match hs : s.1 with
    | .pop _ f q =>
      have hq : q ∈ univStmtSet := univStmtSet_sub s.2 (by
        classical
        rw [hs, Turing.TM2.stmts₁]
        exact Finset.mem_insert_of_mem Turing.TM2.stmts₁_self)
      .main (.tmExec ⟨q, hq⟩ (f var o))
    | _ => .main .reject
  | .tmPeek s var =>
    match hs : s.1 with
    | .peek k f q =>
      have hq : q ∈ univStmtSet := univStmtSet_sub s.2 (by
        classical
        rw [hs, Turing.TM2.stmts₁]
        exact Finset.mem_insert_of_mem Turing.TM2.stmts₁_self)
      match o with
      | none => .main (.tmExec ⟨q, hq⟩ (f var none))
      | some x => .pushMul k x (.tmExec ⟨q, hq⟩ (f var (some x))) ⟨0, by decide⟩
    | _ => .main .reject
  | .checkResult =>
    match o with
    | some .bit1 => .main .accept
    | _ => .main .reject

/-- Transition table of the fixed universal 8-register counter-machine simulator. -/
noncomputable def univProg : UnivQ → DetInstr UnivQ univNumRegs
  | .main .start => .noop .copyDec
  | .main .pushConsA => .noop (.pushMul .main .cons (.encLoop false) ⟨0, by decide⟩)
  | .main (.encLoop isE) => .noop (.div2Check isE ⟨0, by decide⟩)
  | .main (.revToMain isE) => .noop (.popDiv .rev (.revToMain isE) ⟨0, by decide⟩)
  | .main .pushConsE => .noop (.pushMul .main .cons (.encLoop true) ⟨0, by decide⟩)
  | .main (.tmExec s var) =>
    match hs : s.1 with
    | .push k f q =>
      have hq : q ∈ univStmtSet := univStmtSet_sub s.2 (by
        classical
        rw [hs, Turing.TM2.stmts₁]
        exact Finset.mem_insert_of_mem Turing.TM2.stmts₁_self)
      .noop (.pushMul k (f var) (.tmExec ⟨q, hq⟩ var) ⟨0, by decide⟩)
    | .pop k _ _ => .noop (.popDiv k (.tmPop s var) ⟨0, by decide⟩)
    | .peek k _ _ => .noop (.popDiv k (.tmPeek s var) ⟨0, by decide⟩)
    | .load f q =>
      have hq : q ∈ univStmtSet := univStmtSet_sub s.2 (by
        classical
        rw [hs, Turing.TM2.stmts₁]
        exact Finset.mem_insert_of_mem Turing.TM2.stmts₁_self)
      .noop (.main (.tmExec ⟨q, hq⟩ (f var)))
    | .branch p q₁ q₂ =>
      have hq₁ : q₁ ∈ univStmtSet := univStmtSet_sub s.2 (by
        classical
        rw [hs, Turing.TM2.stmts₁]
        exact Finset.mem_insert_of_mem (Finset.mem_union_left _ Turing.TM2.stmts₁_self))
      have hq₂ : q₂ ∈ univStmtSet := univStmtSet_sub s.2 (by
        classical
        rw [hs, Turing.TM2.stmts₁]
        exact Finset.mem_insert_of_mem (Finset.mem_union_right _ Turing.TM2.stmts₁_self))
      .noop (.main (.tmExec (if p var then ⟨q₁, hq₁⟩ else ⟨q₂, hq₂⟩) var))
    | .goto f =>
      have hsup : Turing.TM2.SupportsStmt univLabelSet (Turing.TM2.Stmt.goto f : LocalStmt) := by
        rw [← hs]; exact univStmtSet_supportsStmt s.2
      have hmem : localTr (f var) ∈ univStmtSet := tr_mem_univStmtSet (hsup var)
      .noop (.main (.tmExec ⟨localTr (f var), hmem⟩ var))
    | .halt => .noop (.main .checkResult)
  | .main .checkResult => .noop (.popDiv .main .checkResult ⟨0, by decide⟩)
  | .main .accept => .halt
  | .main .reject => .halt
  | .copyDec => .branch rA .copyIncTmp .copyBack
  | .copyIncTmp => .inc rTmp .copyIncCopy
  | .copyIncCopy => .inc rCopyA .copyDec
  | .copyBack => .branch rTmp .copyBackInc (.main .pushConsA)
  | .copyBackInc => .inc rA .copyBack
  | .pushMul k x ret ⟨0, _⟩ =>
    .branch (stackReg k) (.pushMul k x ret ⟨1, by decide⟩)
      (.pushAdd k x ret ⟨symCode x - 1, by have := symCode_pos x; have := symCode_lt x; omega⟩)
  | .pushMul k x ret ⟨1, _⟩ => .inc rTmp (.pushMul k x ret ⟨2, by decide⟩)
  | .pushMul k x ret ⟨2, _⟩ => .inc rTmp (.pushMul k x ret ⟨3, by decide⟩)
  | .pushMul k x ret ⟨3, _⟩ => .inc rTmp (.pushMul k x ret ⟨4, by decide⟩)
  | .pushMul k x ret ⟨4, _⟩ => .inc rTmp (.pushMul k x ret ⟨5, by decide⟩)
  | .pushMul k x ret ⟨5, _⟩ => .inc rTmp (.pushMul k x ret ⟨0, by decide⟩)
  | .pushAdd k _ ret ⟨0, _⟩ => .inc rTmp (.pushBack k ret ⟨0, by decide⟩)
  | .pushAdd k x ret ⟨1, _⟩ => .inc rTmp (.pushAdd k x ret ⟨0, by decide⟩)
  | .pushAdd k x ret ⟨2, _⟩ => .inc rTmp (.pushAdd k x ret ⟨1, by decide⟩)
  | .pushAdd k x ret ⟨3, _⟩ => .inc rTmp (.pushAdd k x ret ⟨2, by decide⟩)
  | .pushBack k ret ⟨0, _⟩ => .branch rTmp (.pushBack k ret ⟨1, by decide⟩) (.main ret)
  | .pushBack k ret ⟨1, _⟩ => .inc (stackReg k) (.pushBack k ret ⟨0, by decide⟩)
  | .popDiv k cont ⟨0, _⟩ => .branch (stackReg k) (.popDiv k cont ⟨1, by decide⟩) (.popBack k cont ⟨0, by decide⟩ ⟨0, by decide⟩)
  | .popDiv k cont ⟨1, _⟩ => .branch (stackReg k) (.popDiv k cont ⟨2, by decide⟩) (.popBack k cont ⟨1, by decide⟩ ⟨0, by decide⟩)
  | .popDiv k cont ⟨2, _⟩ => .branch (stackReg k) (.popDiv k cont ⟨3, by decide⟩) (.popBack k cont ⟨2, by decide⟩ ⟨0, by decide⟩)
  | .popDiv k cont ⟨3, _⟩ => .branch (stackReg k) (.popDiv k cont ⟨4, by decide⟩) (.popBack k cont ⟨3, by decide⟩ ⟨0, by decide⟩)
  | .popDiv k cont ⟨4, _⟩ => .branch (stackReg k) (.popDiv k cont ⟨5, by decide⟩) (.popBack k cont ⟨4, by decide⟩ ⟨0, by decide⟩)
  | .popDiv k cont ⟨5, _⟩ => .inc rTmp (.popDiv k cont ⟨0, by decide⟩)
  | .popBack k cont rem ⟨0, _⟩ => .branch rTmp (.popBack k cont rem ⟨1, by decide⟩) (dispatchPop cont (codeToOpt rem))
  | .popBack k cont rem ⟨1, _⟩ => .inc (stackReg k) (.popBack k cont rem ⟨0, by decide⟩)
  | .div2Check isE ⟨0, _⟩ => .branch (encReg isE) (.div2Check isE ⟨1, by decide⟩) (.main (.revToMain isE))
  | .div2Check isE ⟨1, _⟩ => .branch (encReg isE) (.div2Check isE ⟨2, by decide⟩) (.div2Back isE true ⟨0, by decide⟩)
  | .div2Check isE ⟨2, _⟩ => .inc rTmp (.div2Check isE ⟨3, by decide⟩)
  | .div2Check isE ⟨3, _⟩ => .branch (encReg isE) (.div2Check isE ⟨1, by decide⟩) (.div2Back isE false ⟨0, by decide⟩)
  | .div2Back isE bit ⟨0, _⟩ =>
    .branch rTmp (.div2Back isE bit ⟨1, by decide⟩)
      (.pushMul .rev (if bit then .bit1 else .bit0) (.encLoop isE) ⟨0, by decide⟩)
  | .div2Back isE bit ⟨1, _⟩ => .inc (encReg isE) (.div2Back isE bit ⟨0, by decide⟩)

noncomputable def univDetCM : DetCM UnivQ univNumRegs := ⟨univProg⟩

/-! ### Correctness Proofs for Each Gadget in `univDetCM` -/

private abbrev UReaches (c₁ c₂ : UnivQ × (Fin univNumRegs → ℕ)) : Prop :=
  StateTransition.Reaches univDetCM.step c₁ c₂

private lemma ureaches_step {c₁ c₂ c₃ : UnivQ × (Fin univNumRegs → ℕ)}
    (h1 : univDetCM.step c₁ = some c₂) (h2 : UReaches c₂ c₃) : UReaches c₁ c₃ :=
  Relation.ReflTransGen.head h1 h2

private lemma ureaches_single {c₁ c₂ : UnivQ × (Fin univNumRegs → ℕ)}
    (h1 : univDetCM.step c₁ = some c₂) : UReaches c₁ c₂ :=
  Relation.ReflTransGen.single h1

/-- Helper: transfer `n` units from `rSrc` to `rDst` in a 2-state loop. -/
private lemma transfer_loop {q0 q1 qOut : UnivQ} {rSrc rDst : Fin univNumRegs}
    (hne : rSrc ≠ rDst)
    (h0 : univProg q0 = .branch rSrc q1 qOut)
    (h1 : univProg q1 = .inc rDst q0)
    (n : ℕ) (v : Fin univNumRegs → ℕ) (hv : v rSrc = n) :
    UReaches (q0, v) (qOut, Function.update (Function.update v rSrc 0) rDst (v rDst + n)) := by
  induction n generalizing v with
  | zero =>
    refine ureaches_single ?_
    simp only [DetCM.step, univDetCM, h0, hv, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, true_and]
    funext j
    by_cases hj1 : j = rDst
    · subst hj1; simp
    · by_cases hj2 : j = rSrc
      · subst hj2; simp [Function.update_of_ne hj1, hv]
      · simp [Function.update_of_ne hj1, Function.update_of_ne hj2]
  | succ n ih =>
    let v1 := Function.update v rSrc n
    let v2 := Function.update v1 rDst (v rDst + 1)
    have hs1 : univDetCM.step (q0, v) = some (q1, v1) := by
      simp [DetCM.step, univDetCM, h0, hv, v1]
    have hs2 : univDetCM.step (q1, v1) = some (q0, v2) := by
      simp [DetCM.step, univDetCM, h1, v2, v1, Function.update_of_ne hne.symm]
    have htail := ih v2 (by simp [v2, v1, Function.update_of_ne hne])
    have hEq : Function.update (Function.update v2 rSrc 0) rDst (v2 rDst + n) =
        Function.update (Function.update v rSrc 0) rDst (v rDst + (n + 1)) := by
      funext j
      by_cases hj1 : j = rDst
      · subst hj1; simp [v2]; omega
      · by_cases hj2 : j = rSrc
        · subst hj2; simp [Function.update_of_ne hj1]
        · simp [v2, v1, Function.update_of_ne hj1, Function.update_of_ne hj2]
    rw [hEq] at htail
    exact ureaches_step hs1 (ureaches_step hs2 htail)

/-- Correctness of `copyA`: copies `rA` to `rCopyA` while preserving `rA` and keeping `rTmp = 0`. -/
private lemma copyA_reaches (v : Fin univNumRegs → ℕ)
    (hTmp : v rTmp = 0) (hCopy : v rCopyA = 0) :
    UReaches (.main .start, v) (.main .pushConsA, Function.update v rCopyA (v rA)) := by
  have hdec : ∀ (n : ℕ) (w : Fin univNumRegs → ℕ), w rA = n →
      UReaches (.copyDec, w) (.copyBack,
        Function.update (Function.update (Function.update w rA 0) rTmp (w rTmp + n))
          rCopyA (w rCopyA + n)) := by
    intro n
    induction n with
    | zero =>
      intro w hw
      refine ureaches_single ?_
      simp only [DetCM.step, univDetCM, univProg, hw, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, true_and]
      funext j
      by_cases h1 : j = rCopyA
      · subst h1; simp
      · by_cases h2 : j = rTmp
        · subst h2; simp
        · by_cases h3 : j = rA
          · subst h3; simp [hw]
          · simp [Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h3]
    | succ n ih =>
      intro w hw
      let w1 := Function.update w rA n
      let w2 := Function.update w1 rTmp (w rTmp + 1)
      let w3 := Function.update w2 rCopyA (w rCopyA + 1)
      have hs1 : univDetCM.step (.copyDec, w) = some (.copyIncTmp, w1) := by
        simp [DetCM.step, univDetCM, univProg, hw, w1]
      have hs2 : univDetCM.step (.copyIncTmp, w1) = some (.copyIncCopy, w2) := by
        simp [DetCM.step, univDetCM, univProg, w2, w1]
      have hs3 : univDetCM.step (.copyIncCopy, w2) = some (.copyDec, w3) := by
        simp [DetCM.step, univDetCM, univProg, w3, w2, w1]
      have htail := ih w3 (by simp [w3, w2, w1])
      have hEq : Function.update (Function.update (Function.update w3 rA 0) rTmp (w3 rTmp + n))
            rCopyA (w3 rCopyA + n) =
          Function.update (Function.update (Function.update w rA 0) rTmp (w rTmp + (n + 1)))
            rCopyA (w rCopyA + (n + 1)) := by
        funext j
        by_cases h1 : j = rCopyA
        · subst h1; simp [w3]; omega
        · by_cases h2 : j = rTmp
          · subst h2; simp [w3, w2]; omega
          · by_cases h3 : j = rA
            · subst h3; simp
            · simp [w3, w2, w1, Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h3]
      rw [hEq] at htail
      exact ureaches_step hs1 (ureaches_step hs2 (ureaches_step hs3 htail))
  have hs0 : univDetCM.step (.main .start, v) = some (.copyDec, v) := rfl
  let wMid := Function.update (Function.update (Function.update v rA 0) rTmp (v rTmp + v rA))
    rCopyA (v rCopyA + v rA)
  have h1 := hdec (v rA) v rfl
  have h2 := transfer_loop (q0 := .copyBack) (q1 := .copyBackInc) (qOut := .main .pushConsA)
    (rSrc := rTmp) (rDst := rA) rTmp_ne_rA rfl rfl (v rA) wMid
    (by simp [wMid, hTmp])
  have hEnd : Function.update (Function.update wMid rTmp 0) rA (wMid rA + v rA) =
      Function.update v rCopyA (v rA) := by
    funext j
    by_cases h1 : j = rA
    · subst h1; simp [wMid]
    · by_cases h2 : j = rTmp
      · subst h2; simp [hTmp]
      · by_cases h3 : j = rCopyA
        · subst h3; simp [wMid, hCopy]
        · simp [wMid, Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h3]
  rw [hEnd] at h2
  exact ureaches_step hs0 (h1.trans h2)

/-- Correctness of `PushOp`: pushes `x : Γ'` onto stack `k` (i.e. `r_k := 5 * r_k + symCode x`),
    requiring and restoring `rTmp = 0`. -/
private lemma push_reaches (k : K') (x : Γ') (ret : MainQ) (v : Fin univNumRegs → ℕ)
    (hTmp : v rTmp = 0) :
    UReaches (.pushMul k x ret ⟨0, by decide⟩, v)
      (.main ret, Function.update v (stackReg k) (5 * v (stackReg k) + symCode x)) := by
  have hne := stackReg_ne_rTmp k
  have hmul : ∀ (n : ℕ) (w : Fin univNumRegs → ℕ), w (stackReg k) = n →
      UReaches (.pushMul k x ret ⟨0, by decide⟩, w)
        (.pushAdd k x ret ⟨symCode x - 1, by have := symCode_pos x; have := symCode_lt x; omega⟩,
          Function.update (Function.update w (stackReg k) 0) rTmp (w rTmp + 5 * n)) := by
    intro n
    induction n with
    | zero =>
      intro w hw
      refine ureaches_single ?_
      simp only [DetCM.step, univDetCM, univProg, hw, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, true_and]
      funext j
      by_cases hj1 : j = rTmp
      · subst hj1; simp
      · by_cases hj2 : j = stackReg k
        · subst hj2; simp [Function.update_of_ne hj1, hw]
        · simp [Function.update_of_ne hj1, Function.update_of_ne hj2]
    | succ n ih =>
      intro w hw
      let w0 := Function.update w (stackReg k) n
      let w1 := Function.update w0 rTmp (w rTmp + 1)
      let w2 := Function.update w1 rTmp (w rTmp + 2)
      let w3 := Function.update w2 rTmp (w rTmp + 3)
      let w4 := Function.update w3 rTmp (w rTmp + 4)
      let w5 := Function.update w4 rTmp (w rTmp + 5)
      have hs0 : univDetCM.step (.pushMul k x ret ⟨0, by decide⟩, w) =
          some (.pushMul k x ret ⟨1, by decide⟩, w0) := by
        simp [DetCM.step, univDetCM, univProg, hw, w0]
      have hs1 : univDetCM.step (.pushMul k x ret ⟨1, by decide⟩, w0) =
          some (.pushMul k x ret ⟨2, by decide⟩, w1) := by
        simp [DetCM.step, univDetCM, univProg, w1, w0, Function.update_of_ne hne.symm]
      have hs2 : univDetCM.step (.pushMul k x ret ⟨2, by decide⟩, w1) =
          some (.pushMul k x ret ⟨3, by decide⟩, w2) := by
        simp [DetCM.step, univDetCM, univProg, w2, w1]
      have hs3 : univDetCM.step (.pushMul k x ret ⟨3, by decide⟩, w2) =
          some (.pushMul k x ret ⟨4, by decide⟩, w3) := by
        simp [DetCM.step, univDetCM, univProg, w3, w2]
      have hs4 : univDetCM.step (.pushMul k x ret ⟨4, by decide⟩, w3) =
          some (.pushMul k x ret ⟨5, by decide⟩, w4) := by
        simp [DetCM.step, univDetCM, univProg, w4, w3]
      have hs5 : univDetCM.step (.pushMul k x ret ⟨5, by decide⟩, w4) =
          some (.pushMul k x ret ⟨0, by decide⟩, w5) := by
        simp [DetCM.step, univDetCM, univProg, w5, w4]
      have htail := ih w5 (by simp [w5, w4, w3, w2, w1, w0, Function.update_of_ne hne])
      have hEq : Function.update (Function.update w5 (stackReg k) 0) rTmp (w5 rTmp + 5 * n) =
          Function.update (Function.update w (stackReg k) 0) rTmp (w rTmp + 5 * (n + 1)) := by
        funext j
        by_cases hj1 : j = rTmp
        · subst hj1; simp [w5]; omega
        · by_cases hj2 : j = stackReg k
          · subst hj2; simp [Function.update_of_ne hj1]
          · simp [w5, w4, w3, w2, w1, w0, Function.update_of_ne hj1, Function.update_of_ne hj2]
      rw [hEq] at htail
      exact ureaches_step hs0 (ureaches_step hs1 (ureaches_step hs2
        (ureaches_step hs3 (ureaches_step hs4 (ureaches_step hs5 htail)))))
  have hadd : ∀ (w : Fin univNumRegs → ℕ),
      UReaches (.pushAdd k x ret ⟨symCode x - 1, by have := symCode_pos x; have := symCode_lt x; omega⟩, w)
        (.pushBack k ret ⟨0, by decide⟩, Function.update w rTmp (w rTmp + symCode x)) := by
    intro w
    cases x
    · refine ureaches_single ?_
      simp [DetCM.step, univDetCM, univProg, symCode]
    · refine ureaches_step (c₂ := (.pushAdd k .cons ret ⟨0, by decide⟩, Function.update w rTmp (w rTmp + 1))) ?_ ?_
      · simp [DetCM.step, univDetCM, univProg, symCode]
      · refine ureaches_single ?_
        simp [DetCM.step, univDetCM, univProg, symCode]
    · refine ureaches_step (c₂ := (.pushAdd k .bit0 ret ⟨1, by decide⟩, Function.update w rTmp (w rTmp + 1))) ?_ ?_
      · simp [DetCM.step, univDetCM, univProg, symCode]
      refine ureaches_step (c₂ := (.pushAdd k .bit0 ret ⟨0, by decide⟩, Function.update w rTmp (w rTmp + 2))) ?_ ?_
      · simp [DetCM.step, univDetCM, univProg]
      · refine ureaches_single ?_
        simp [DetCM.step, univDetCM, univProg, symCode]
    · refine ureaches_step (c₂ := (.pushAdd k .bit1 ret ⟨2, by decide⟩, Function.update w rTmp (w rTmp + 1))) ?_ ?_
      · simp [DetCM.step, univDetCM, univProg, symCode]
      refine ureaches_step (c₂ := (.pushAdd k .bit1 ret ⟨1, by decide⟩, Function.update w rTmp (w rTmp + 2))) ?_ ?_
      · simp [DetCM.step, univDetCM, univProg]
      refine ureaches_step (c₂ := (.pushAdd k .bit1 ret ⟨0, by decide⟩, Function.update w rTmp (w rTmp + 3))) ?_ ?_
      · simp [DetCM.step, univDetCM, univProg]
      · refine ureaches_single ?_
        simp [DetCM.step, univDetCM, univProg, symCode]
  let wA := Function.update (Function.update v (stackReg k) 0) rTmp (v rTmp + 5 * v (stackReg k))
  let wB := Function.update wA rTmp (wA rTmp + symCode x)
  have h1 := hmul (v (stackReg k)) v rfl
  have h2 := hadd wA
  have h3 := transfer_loop (q0 := .pushBack k ret ⟨0, by decide⟩) (q1 := .pushBack k ret ⟨1, by decide⟩)
    (qOut := .main ret) (rSrc := rTmp) (rDst := stackReg k) hne.symm rfl rfl
    (5 * v (stackReg k) + symCode x) wB (by simp [wB, wA, hTmp])
  have hEnd : Function.update (Function.update wB rTmp 0) (stackReg k)
        (wB (stackReg k) + (5 * v (stackReg k) + symCode x)) =
      Function.update v (stackReg k) (5 * v (stackReg k) + symCode x) := by
    funext j
    by_cases hj1 : j = stackReg k
    · subst hj1; simp [wB, wA, Function.update_of_ne hne]
    · by_cases hj2 : j = rTmp
      · subst hj2; simp [Function.update_of_ne hj1, hTmp]
      · simp [wB, wA, Function.update_of_ne hj1, Function.update_of_ne hj2]
  rw [hEnd] at h3
  exact (h1.trans h2).trans h3

/-- Correctness of `PopOp`: divides `stackReg k` by 5, restoring `rTmp = 0` and dispatching
    on `codeToOpt (v (stackReg k) % 5)`. -/
private lemma pop_reaches (k : K') (cont : PopCont) (v : Fin univNumRegs → ℕ)
    (hTmp : v rTmp = 0) :
    UReaches (.popDiv k cont ⟨0, by decide⟩, v)
      (dispatchPop cont (codeToOpt ⟨v (stackReg k) % 5, Nat.mod_lt _ (by omega)⟩),
        Function.update v (stackReg k) (v (stackReg k) / 5)) := by
  have hne := stackReg_ne_rTmp k
  have hdiv : ∀ (n : ℕ) (w : Fin univNumRegs → ℕ), w (stackReg k) = n →
      UReaches (.popDiv k cont ⟨0, by decide⟩, w)
        (.popBack k cont ⟨n % 5, Nat.mod_lt _ (by omega)⟩ ⟨0, by decide⟩,
          Function.update (Function.update w (stackReg k) 0) rTmp (w rTmp + n / 5)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro w hw
      by_cases hlt : n < 5
      · have hdiv0 : n / 5 = 0 := Nat.div_eq_of_lt hlt
        have hEqW : Function.update (Function.update w (stackReg k) 0) rTmp (w rTmp + n / 5) =
            Function.update w (stackReg k) 0 := by
          funext j
          by_cases hj1 : j = rTmp
          · subst hj1; simp [hdiv0, Function.update_of_ne hne.symm]
          · simp [Function.update_of_ne hj1]
        rw [hEqW]
        have hcases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
        rcases hcases with rfl | rfl | rfl | rfl | rfl
        · refine ureaches_single ?_
          simp only [DetCM.step, univDetCM, univProg, hw, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, true_and]
          funext j; by_cases hj : j = stackReg k <;> simp [hj, hw]
        · refine ureaches_step (c₂ := (.popDiv k cont ⟨1, by decide⟩, Function.update w (stackReg k) 0)) ?_ ?_
          · simp [DetCM.step, univDetCM, univProg, hw]
          · refine ureaches_single ?_
            simp [DetCM.step, univDetCM, univProg]
        · refine ureaches_step (c₂ := (.popDiv k cont ⟨1, by decide⟩, Function.update w (stackReg k) 1)) ?_ ?_
          · simp [DetCM.step, univDetCM, univProg, hw]
          refine ureaches_step (c₂ := (.popDiv k cont ⟨2, by decide⟩, Function.update w (stackReg k) 0)) ?_ ?_
          · simp [DetCM.step, univDetCM, univProg]
          · refine ureaches_single ?_
            simp [DetCM.step, univDetCM, univProg]
        · refine ureaches_step (c₂ := (.popDiv k cont ⟨1, by decide⟩, Function.update w (stackReg k) 2)) ?_ ?_
          · simp [DetCM.step, univDetCM, univProg, hw]
          refine ureaches_step (c₂ := (.popDiv k cont ⟨2, by decide⟩, Function.update w (stackReg k) 1)) ?_ ?_
          · simp [DetCM.step, univDetCM, univProg]
          refine ureaches_step (c₂ := (.popDiv k cont ⟨3, by decide⟩, Function.update w (stackReg k) 0)) ?_ ?_
          · simp [DetCM.step, univDetCM, univProg]
          · refine ureaches_single ?_
            simp [DetCM.step, univDetCM, univProg]
        · refine ureaches_step (c₂ := (.popDiv k cont ⟨1, by decide⟩, Function.update w (stackReg k) 3)) ?_ ?_
          · simp [DetCM.step, univDetCM, univProg, hw]
          refine ureaches_step (c₂ := (.popDiv k cont ⟨2, by decide⟩, Function.update w (stackReg k) 2)) ?_ ?_
          · simp [DetCM.step, univDetCM, univProg]
          refine ureaches_step (c₂ := (.popDiv k cont ⟨3, by decide⟩, Function.update w (stackReg k) 1)) ?_ ?_
          · simp [DetCM.step, univDetCM, univProg]
          refine ureaches_step (c₂ := (.popDiv k cont ⟨4, by decide⟩, Function.update w (stackReg k) 0)) ?_ ?_
          · simp [DetCM.step, univDetCM, univProg]
          · refine ureaches_single ?_
            simp [DetCM.step, univDetCM, univProg]
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
        let w1 := Function.update w (stackReg k) (m + 4)
        let w2 := Function.update w (stackReg k) (m + 3)
        let w3 := Function.update w (stackReg k) (m + 2)
        let w4 := Function.update w (stackReg k) (m + 1)
        let w5 := Function.update w (stackReg k) m
        let w6 := Function.update w5 rTmp (w rTmp + 1)
        have hs0 : univDetCM.step (.popDiv k cont ⟨0, by decide⟩, w) = some (.popDiv k cont ⟨1, by decide⟩, w1) := by
          simp [DetCM.step, univDetCM, univProg, hw, w1]
        have hs1 : univDetCM.step (.popDiv k cont ⟨1, by decide⟩, w1) = some (.popDiv k cont ⟨2, by decide⟩, w2) := by
          simp [DetCM.step, univDetCM, univProg, w1, w2]
        have hs2 : univDetCM.step (.popDiv k cont ⟨2, by decide⟩, w2) = some (.popDiv k cont ⟨3, by decide⟩, w3) := by
          simp [DetCM.step, univDetCM, univProg, w2, w3]
        have hs3 : univDetCM.step (.popDiv k cont ⟨3, by decide⟩, w3) = some (.popDiv k cont ⟨4, by decide⟩, w4) := by
          simp [DetCM.step, univDetCM, univProg, w3, w4]
        have hs4 : univDetCM.step (.popDiv k cont ⟨4, by decide⟩, w4) = some (.popDiv k cont ⟨5, by decide⟩, w5) := by
          simp [DetCM.step, univDetCM, univProg, w4, w5]
        have hs5 : univDetCM.step (.popDiv k cont ⟨5, by decide⟩, w5) = some (.popDiv k cont ⟨0, by decide⟩, w6) := by
          simp [DetCM.step, univDetCM, univProg, w6, w5, Function.update_of_ne hne.symm]
        have htail := ih m (by omega) w6 (by simp [w6, w5, Function.update_of_ne hne])
        have hmod : (m + 5) % 5 = m % 5 := by omega
        have hdiv' : (m + 5) / 5 = m / 5 + 1 := by omega
        have hfin : (⟨m % 5, Nat.mod_lt _ (by omega)⟩ : Fin 5) = ⟨(m + 5) % 5, Nat.mod_lt _ (by omega)⟩ :=
          Fin.ext hmod.symm
        have hEqW : Function.update (Function.update w6 (stackReg k) 0) rTmp (w6 rTmp + m / 5) =
            Function.update (Function.update w (stackReg k) 0) rTmp (w rTmp + (m + 5) / 5) := by
          funext j
          by_cases hj1 : j = rTmp
          · subst hj1; simp [w6, hdiv']; omega
          · by_cases hj2 : j = stackReg k
            · subst hj2; simp [Function.update_of_ne hj1]
            · simp [w6, w5, Function.update_of_ne hj1, Function.update_of_ne hj2]
        rw [hfin, hEqW] at htail
        exact ureaches_step hs0 (ureaches_step hs1 (ureaches_step hs2
          (ureaches_step hs3 (ureaches_step hs4 (ureaches_step hs5 htail)))))
  let rem : Fin 5 := ⟨v (stackReg k) % 5, Nat.mod_lt _ (by omega)⟩
  let wMid := Function.update (Function.update v (stackReg k) 0) rTmp (v rTmp + v (stackReg k) / 5)
  have h1 := hdiv (v (stackReg k)) v rfl
  have h2 := transfer_loop (q0 := .popBack k cont rem ⟨0, by decide⟩)
    (q1 := .popBack k cont rem ⟨1, by decide⟩)
    (qOut := dispatchPop cont (codeToOpt rem))
    (rSrc := rTmp) (rDst := stackReg k) hne.symm rfl rfl
    (v (stackReg k) / 5) wMid (by simp [wMid, hTmp])
  have hEnd : Function.update (Function.update wMid rTmp 0) (stackReg k)
        (wMid (stackReg k) + v (stackReg k) / 5) =
      Function.update v (stackReg k) (v (stackReg k) / 5) := by
    funext j
    by_cases hj1 : j = stackReg k
    · subst hj1; simp [wMid, Function.update_of_ne hne]
    · by_cases hj2 : j = rTmp
      · subst hj2; simp [Function.update_of_ne hj1, hTmp]
      · simp [wMid, Function.update_of_ne hj1, Function.update_of_ne hj2]
  rw [hEnd] at h2
  exact h1.trans h2

/-- Correctness of `encLoop`: pushes `(trNat (v (encReg isE))).reverse` onto `rRev`
    and clears `encReg isE` to `0`, transitioning to `.main (.revToMain isE)`. -/
private lemma encLoop_reaches (isE : Bool) (n : ℕ) (Lrev : List Γ') (v : Fin univNumRegs → ℕ)
    (hN : v (encReg isE) = n) (hRev : v rRev = encStack Lrev) (hTmp : v rTmp = 0) :
    UReaches (.main (.encLoop isE), v)
      (.main (.revToMain isE),
        Function.update (Function.update v (encReg isE) 0) rRev
          (encStack ((trNat n).reverse ++ Lrev))) := by
  have hneTmp := encReg_ne_rTmp isE
  have hneRev : encReg isE ≠ rRev := encReg_ne_stackReg isE .rev
  have hdiv2 : ∀ (m : ℕ) (w : Fin univNumRegs → ℕ), w (encReg isE) = m →
      UReaches (.div2Check isE ⟨1, by decide⟩, w)
        (.div2Back isE (decide (m % 2 = 0)) ⟨0, by decide⟩,
          Function.update (Function.update w (encReg isE) 0) rTmp (w rTmp + (m + 1) / 2)) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro w hm
      cases m with
      | zero =>
        refine ureaches_single ?_
        simp only [DetCM.step, univDetCM, univProg, hm, ↓reduceIte, Option.some.injEq, Prod.mk.injEq]
        refine ⟨rfl, ?_⟩
        funext j
        by_cases hj1 : j = rTmp
        · subst hj1; simp
        · by_cases hj2 : j = encReg isE
          · subst hj2; simp [Function.update_of_ne hj1, hm]
          · simp [Function.update_of_ne hj1, Function.update_of_ne hj2]
      | succ m' =>
        cases m' with
        | zero =>
          let w1 := Function.update w (encReg isE) 0
          let w2 := Function.update w1 rTmp (w rTmp + 1)
          have hs1 : univDetCM.step (.div2Check isE ⟨1, by decide⟩, w) = some (.div2Check isE ⟨2, by decide⟩, w1) := by
            simp [DetCM.step, univDetCM, univProg, hm, w1]
          have hs2 : univDetCM.step (.div2Check isE ⟨2, by decide⟩, w1) = some (.div2Check isE ⟨3, by decide⟩, w2) := by
            simp [DetCM.step, univDetCM, univProg, w2, w1, Function.update_of_ne hneTmp.symm]
          have hs3 : univDetCM.step (.div2Check isE ⟨3, by decide⟩, w2) =
              some (.div2Back isE false ⟨0, by decide⟩, w2) := by
            simp [DetCM.step, univDetCM, univProg, w2, w1, Function.update_of_ne hneTmp]
          exact ureaches_step hs1 (ureaches_step hs2 (ureaches_single (by simpa [w2, w1] using hs3)))
        | succ m'' =>
          let w1 := Function.update w (encReg isE) (m'' + 1)
          let w2 := Function.update w1 rTmp (w rTmp + 1)
          let w3 := Function.update w2 (encReg isE) m''
          have hs1 : univDetCM.step (.div2Check isE ⟨1, by decide⟩, w) = some (.div2Check isE ⟨2, by decide⟩, w1) := by
            simp [DetCM.step, univDetCM, univProg, hm, w1]
          have hs2 : univDetCM.step (.div2Check isE ⟨2, by decide⟩, w1) = some (.div2Check isE ⟨3, by decide⟩, w2) := by
            simp [DetCM.step, univDetCM, univProg, w2, w1, Function.update_of_ne hneTmp.symm]
          have hs3 : univDetCM.step (.div2Check isE ⟨3, by decide⟩, w2) = some (.div2Check isE ⟨1, by decide⟩, w3) := by
            simp [DetCM.step, univDetCM, univProg, w3, w2, w1, Function.update_of_ne hneTmp]
          have htail := ih m'' (by omega) w3 (by simp [w3])
          have hpar : decide ((m'' + 2) % 2 = 0) = decide (m'' % 2 = 0) := by
            simp
          have hEqW : Function.update (Function.update w3 (encReg isE) 0) rTmp (w3 rTmp + (m'' + 1) / 2) =
              Function.update (Function.update w (encReg isE) 0) rTmp (w rTmp + (m'' + 2 + 1) / 2) := by
            funext j
            by_cases hj1 : j = rTmp
            · subst hj1; simp [w3, w2, Function.update_of_ne hneTmp.symm]; omega
            · by_cases hj2 : j = encReg isE
              · subst hj2; simp [Function.update_of_ne hj1]
              · simp [w3, w2, w1, Function.update_of_ne hj1, Function.update_of_ne hj2]
          rw [← hpar, hEqW] at htail
          exact ureaches_step hs1 (ureaches_step hs2 (ureaches_step hs3 htail))
  induction n using Nat.strong_induction_on generalizing Lrev v with
  | h n ih =>
    cases n with
    | zero =>
      have hs0 : univDetCM.step (.main (.encLoop isE), v) = some (.div2Check isE ⟨0, by decide⟩, v) := rfl
      have hs1 : univDetCM.step (.div2Check isE ⟨0, by decide⟩, v) = some (.main (.revToMain isE), v) := by
        simp [DetCM.step, univDetCM, univProg, hN]
      have hEq : Function.update (Function.update v (encReg isE) 0) rRev
            (encStack ((trNat 0).reverse ++ Lrev)) = v := by
        funext j
        by_cases hj1 : j = rRev
        · subst hj1; simp [trNat_zero, hRev]
        · by_cases hj2 : j = encReg isE
          · subst hj2; simp [Function.update_of_ne hj1, hN]
          · simp [Function.update_of_ne hj1, Function.update_of_ne hj2]
      rw [hEq]
      exact ureaches_step hs0 (ureaches_single hs1)
    | succ m =>
      have hs0 : univDetCM.step (.main (.encLoop isE), v) = some (.div2Check isE ⟨0, by decide⟩, v) := rfl
      let v1 := Function.update v (encReg isE) m
      have hs1 : univDetCM.step (.div2Check isE ⟨0, by decide⟩, v) = some (.div2Check isE ⟨1, by decide⟩, v1) := by
        simp [DetCM.step, univDetCM, univProg, hN, v1]
      have h2 := hdiv2 m v1 (by simp [v1])
      let bit : Bool := decide (m % 2 = 0)
      let sym : Γ' := if bit then .bit1 else .bit0
      let v2 := Function.update (Function.update v1 (encReg isE) 0) rTmp (v1 rTmp + (m + 1) / 2)
      have h3 := transfer_loop (q0 := .div2Back isE bit ⟨0, by decide⟩)
        (q1 := .div2Back isE bit ⟨1, by decide⟩)
        (qOut := .pushMul .rev sym (.encLoop isE) ⟨0, by decide⟩)
        (rSrc := rTmp) (rDst := encReg isE) hneTmp.symm rfl rfl
        ((m + 1) / 2) v2 (by simp [v2, v1, Function.update_of_ne hneTmp.symm, hTmp])
      let v3 := Function.update v (encReg isE) ((m + 1) / 2)
      have hv3Eq : Function.update (Function.update v2 rTmp 0) (encReg isE) (v2 (encReg isE) + (m + 1) / 2) = v3 := by
        funext j
        by_cases hj1 : j = encReg isE
        · subst hj1; simp [v2, v3, Function.update_of_ne hneTmp]
        · by_cases hj2 : j = rTmp
          · subst hj2; simp [v3, Function.update_of_ne hj1, hTmp]
          · simp [v2, v1, v3, Function.update_of_ne hj1, Function.update_of_ne hj2]
      rw [hv3Eq] at h3
      have h4 := push_reaches .rev sym (.encLoop isE) v3
        (by simp [v3, Function.update_of_ne hneTmp.symm, hTmp])
      let v4 := Function.update v3 rRev (encStack (sym :: Lrev))
      have hv4Eq : Function.update v3 (stackReg .rev) (5 * v3 (stackReg .rev) + symCode sym) = v4 := by
        simp [stackReg, v4, v3, Function.update_of_ne hneRev.symm, hRev, encStack]
      rw [hv4Eq] at h4
      have h5 := ih ((m + 1) / 2) (by omega) (sym :: Lrev) v4
        (by simp [v4, v3, Function.update_of_ne hneRev])
        (by simp [v4])
        (by simp [v4, v3, Function.update_of_ne hneTmp.symm, hTmp])
      have hsymEq : sym = (if (m + 1) % 2 = 0 then Γ'.bit0 else Γ'.bit1) := by
        dsimp [sym, bit]
        by_cases hpar : m % 2 = 0
        · have hne : (m + 1) % 2 ≠ 0 := by omega
          simp [hpar, hne]
        · have hev : (m + 1) % 2 = 0 := by omega
          simp [hpar, hev]
      have htr : (trNat (m + 1)).reverse ++ Lrev = (trNat ((m + 1) / 2)).reverse ++ (sym :: Lrev) := by
        rw [trNat_eq_of_pos (by omega), ← hsymEq]
        simp [List.reverse_cons]
      have hEnd : Function.update (Function.update v4 (encReg isE) 0) rRev
            (encStack ((trNat ((m + 1) / 2)).reverse ++ (sym :: Lrev))) =
          Function.update (Function.update v (encReg isE) 0) rRev
            (encStack ((trNat (m + 1)).reverse ++ Lrev)) := by
        rw [htr]
        funext j
        by_cases hj1 : j = rRev
        · subst hj1; simp
        · by_cases hj2 : j = encReg isE
          · subst hj2; simp [Function.update_of_ne hj1]
          · simp [v4, v3, Function.update_of_ne hj1, Function.update_of_ne hj2]
      rw [hEnd] at h5
      exact ureaches_step hs0 (ureaches_step hs1 ((h2.trans h3).trans (h4.trans h5)))

/-- Correctness of `revToMain`: moves all symbols from `rRev` to `rMain` in reversed order. -/
private lemma revToMain_reaches (isE : Bool) (Lrev Lmain : List Γ') (v : Fin univNumRegs → ℕ)
    (hRev : v rRev = encStack Lrev) (hMain : v rMain = encStack Lmain) (hTmp : v rTmp = 0) :
    UReaches (.main (.revToMain isE), v)
      (if isE then .main (.tmExec univInitStmt none) else .main .pushConsE,
        Function.update (Function.update v rRev 0) rMain (encStack (Lrev.reverse ++ Lmain))) := by
  induction Lrev generalizing Lmain v with
  | nil =>
    have hs0 : univDetCM.step (.main (.revToMain isE), v) =
        some (.popDiv .rev (.revToMain isE) ⟨0, by decide⟩, v) := rfl
    have h1 := pop_reaches .rev (.revToMain isE) v hTmp
    have hpopMod : codeToOpt ⟨v (stackReg .rev) % 5, Nat.mod_lt _ (by omega)⟩ = none := by
      simp [stackReg, hRev, encStack, codeToOpt]
    have hpopDiv : v (stackReg .rev) / 5 = 0 := by
      simp [stackReg, hRev, encStack]
    have hEnd : Function.update v (stackReg .rev) (v (stackReg .rev) / 5) =
        Function.update (Function.update v rRev 0) rMain (encStack ([].reverse ++ Lmain)) := by
      rw [hpopDiv]
      funext j
      by_cases hj1 : j = rMain
      · subst hj1; simp [stackReg, hMain]
      · by_cases hj2 : j = rRev
        · subst hj2; simp [stackReg]
        · simp [stackReg, Function.update_of_ne hj1, Function.update_of_ne hj2]
    rw [hpopMod, hEnd] at h1
    exact ureaches_step hs0 (by simpa [dispatchPop] using h1)
  | cons x xs ih =>
    have hs0 : univDetCM.step (.main (.revToMain isE), v) =
        some (.popDiv .rev (.revToMain isE) ⟨0, by decide⟩, v) := rfl
    have h1 := pop_reaches .rev (.revToMain isE) v hTmp
    have hpopMod : codeToOpt ⟨v (stackReg .rev) % 5, Nat.mod_lt _ (by omega)⟩ = some x := by
      have h := encStack_mod_five (x :: xs)
      dsimp at h
      rw [← h]
      congr 1
      exact Fin.ext (by rw [show v (stackReg .rev) = encStack (x :: xs) from hRev])
    have hpopDiv : v (stackReg .rev) / 5 = encStack xs := by
      rw [show v (stackReg .rev) = encStack (x :: xs) from hRev]
      simpa using encStack_div_five (x :: xs)
    rw [hpopMod, hpopDiv] at h1
    dsimp [dispatchPop] at h1
    let v1 := Function.update v rRev (encStack xs)
    have h2 := push_reaches .main x (.revToMain isE) v1 (by simp [v1, hTmp])
    let v2 := Function.update v1 rMain (encStack (x :: Lmain))
    have hv2Eq : Function.update v1 (stackReg .main) (5 * v1 (stackReg .main) + symCode x) = v2 := by
      simp [stackReg, v2, v1, hMain, encStack]
    rw [hv2Eq] at h2
    have h3 := ih (x :: Lmain) v2 (by simp [v2, v1]) (by simp [v2]) (by simp [v2, v1, hTmp])
    have hEnd : Function.update (Function.update v2 rRev 0) rMain (encStack (xs.reverse ++ (x :: Lmain))) =
        Function.update (Function.update v rRev 0) rMain (encStack ((x :: xs).reverse ++ Lmain)) := by
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
      funext j
      by_cases hj1 : j = rMain
      · subst hj1; simp
      · by_cases hj2 : j = rRev
        · subst hj2; simp
        · simp [v2, v1, Function.update_of_ne hj1, Function.update_of_ne hj2]
    rw [hEnd] at h3
    exact ureaches_step hs0 ((h1.trans h2).trans h3)

/-- Register snapshot representing a TM2 stack configuration `stk : K' → List Γ'`
    while keeping `rA = a` and all scratch registers `0`. -/
def tmRegs (a : ℕ) (stk : K' → List Γ') : Fin univNumRegs → ℕ :=
  fun r =>
    if r = rA then a
    else if r = rMain then encStack (stk .main)
    else if r = rRev then encStack (stk .rev)
    else if r = rAux then encStack (stk .aux)
    else if r = rStack then encStack (stk .stack)
    else 0

lemma tmRegs_rA (a : ℕ) (stk : K' → List Γ') : tmRegs a stk rA = a := rfl
lemma tmRegs_rTmp (a : ℕ) (stk : K' → List Γ') : tmRegs a stk rTmp = 0 := rfl
lemma tmRegs_stackReg (a : ℕ) (stk : K' → List Γ') (k : K') :
    tmRegs a stk (stackReg k) = encStack (stk k) := by
  cases k <;> rfl

lemma tmRegs_update_stack (a : ℕ) (stk : K' → List Γ') (k : K') (L : List Γ') :
    Function.update (tmRegs a stk) (stackReg k) (encStack L) =
      tmRegs a (Function.update stk k L) := by
  funext r
  by_cases hr : r = stackReg k
  · subst hr; simp [tmRegs_stackReg]
  · rw [Function.update_of_ne hr]
    cases k <;> fin_cases r <;> first | exact absurd rfl hr | rfl

/-- Initialization phase: from `(main .start, initRegs a e)` reaches
    `(main (.tmExec univInitStmt none), tmRegs a (K'.elim (trList [e, a]) [] [] []))`. -/
private lemma init_reaches (e a : ℕ) :
    let v0 : Fin univNumRegs → ℕ := fun r => if r = rA then a else if r = rE then e else 0
    UReaches (.main .start, v0)
      (.main (.tmExec univInitStmt none),
        tmRegs a (K'.elim (PartrecToTM2.trList [e, a]) [] [] [])) := by
  intro v0
  have h1 := copyA_reaches v0 (by simp [v0]) (by simp [v0])
  let v1 := Function.update v0 rCopyA a
  have hv1 : Function.update v0 rCopyA (v0 rA) = v1 := by simp [v0, v1]
  rw [hv1] at h1
  have hs2 : univDetCM.step (.main .pushConsA, v1) =
      some (.pushMul .main .cons (.encLoop false) ⟨0, by decide⟩, v1) := rfl
  have h2 := push_reaches .main .cons (.encLoop false) v1 (by simp [v1, v0])
  let v2 := Function.update v1 rMain (encStack [.cons])
  have hv2 : Function.update v1 (stackReg .main) (5 * v1 (stackReg .main) + symCode .cons) = v2 := by
    simp [stackReg, v2, v1, v0, encStack]
  rw [hv2] at h2
  have h3 := encLoop_reaches false a [] v2 (by simp [encReg, v2, v1]) (by simp [v2, v1, v0, encStack])
    (by simp [v2, v1, v0])
  let v3 := Function.update (Function.update v2 rCopyA 0) rRev (encStack (trNat a).reverse)
  have hv3 : Function.update (Function.update v2 (encReg false) 0) rRev
      (encStack ((trNat a).reverse ++ [])) = v3 := by simp [encReg, v3]
  rw [hv3] at h3
  have h4 := revToMain_reaches false (trNat a).reverse [.cons] v3
    (by simp [v3]) (by simp [v3, v2]) (by simp [v3, v2, v1, v0])
  let v4 := Function.update (Function.update v3 rRev 0) rMain (encStack (trList [a]))
  have hv4 : Function.update (Function.update v3 rRev 0) rMain
      (encStack ((trNat a).reverse.reverse ++ [.cons])) = v4 := by
    simp [v4, trList]
  simp only [Bool.false_eq_true, ↓reduceIte, hv4] at h4
  have hs5 : univDetCM.step (.main .pushConsE, v4) =
      some (.pushMul .main .cons (.encLoop true) ⟨0, by decide⟩, v4) := rfl
  have h5 := push_reaches .main .cons (.encLoop true) v4 (by simp [v4, v3, v2, v1, v0])
  let v5 := Function.update v4 rMain (encStack (.cons :: trList [a]))
  have hv5 : Function.update v4 (stackReg .main) (5 * v4 (stackReg .main) + symCode .cons) = v5 := by
    simp [stackReg, v5, v4, encStack]
  rw [hv5] at h5
  have h6 := encLoop_reaches true e [] v5
    (by simp [encReg, v5, v4, v3, v2, v1, v0])
    (by simp [v5, v4, encStack])
    (by simp [v5, v4, v3, v2, v1, v0])
  let v6 := Function.update (Function.update v5 rE 0) rRev (encStack (trNat e).reverse)
  have hv6 : Function.update (Function.update v5 (encReg true) 0) rRev
      (encStack ((trNat e).reverse ++ [])) = v6 := by simp [encReg, v6]
  rw [hv6] at h6
  have h7 := revToMain_reaches true (trNat e).reverse (.cons :: trList [a]) v6
    (by simp [v6]) (by simp [v6, v5]) (by simp [v6, v5, v4, v3, v2, v1, v0])
  have hEnd : Function.update (Function.update v6 rRev 0) rMain
        (encStack ((trNat e).reverse.reverse ++ (.cons :: trList [a]))) =
      tmRegs a (K'.elim (PartrecToTM2.trList [e, a]) [] [] []) := by
    funext r
    fin_cases r <;> simp [v6, v5, v4, v3, v2, v1, v0, tmRegs, trList, encStack,
      rA, rCopyA, rE, rMain, rRev, rAux, rStack]
  simp only [↓reduceIte, hEnd] at h7
  exact h1.trans (ureaches_step hs2 (h2.trans (h3.trans (h4.trans
    (ureaches_step hs5 (h5.trans (h6.trans h7)))))))

/-- Map a TM2 configuration `c : LocalCfg` (whose label lies in `Finset.insertNone univLabelSet`)
    to the corresponding `UnivQ` control state. -/
noncomputable def simState (c : LocalCfg) (hc : c.l ∈ Finset.insertNone univLabelSet) : UnivQ :=
  match hl : c.l with
  | none => .main .checkResult
  | some q =>
    have hq : q ∈ univLabelSet := Finset.some_mem_insertNone.mp (hl ▸ hc)
    .main (.tmExec ⟨localTr q, tr_mem_univStmtSet hq⟩ c.var)

/-- Statement-level simulation: executing `TM2.stepAux s var stk` matches `univDetCM`. -/
private lemma stepAux_reaches (a : ℕ) (s : LocalStmt) (hs : s ∈ univStmtSet)
    (var : Option Γ') (stk : K' → List Γ') :
    let c' := Turing.TM2.stepAux s var stk
    ∃ hc' : c'.l ∈ Finset.insertNone univLabelSet,
      UReaches (.main (.tmExec ⟨s, hs⟩ var), tmRegs a stk)
        (simState c' hc', tmRegs a c'.stk) := by
  induction s generalizing var stk with
  | push k f q ih =>
    have hq : q ∈ univStmtSet := univStmtSet_sub hs (by
      classical
      rw [Turing.TM2.stmts₁]
      exact Finset.mem_insert_of_mem Turing.TM2.stmts₁_self)
    have h0 : univDetCM.step (.main (.tmExec ⟨.push k f q, hs⟩ var), tmRegs a stk) =
        some (.pushMul k (f var) (.tmExec ⟨q, hq⟩ var) ⟨0, by decide⟩, tmRegs a stk) := by
      simp [DetCM.step, univDetCM, univProg]
    have h1 := push_reaches k (f var) (.tmExec ⟨q, hq⟩ var) (tmRegs a stk) (tmRegs_rTmp a stk)
    have hupd : Function.update (tmRegs a stk) (stackReg k)
          (5 * tmRegs a stk (stackReg k) + symCode (f var)) =
        tmRegs a (Function.update stk k (f var :: stk k)) := by
      rw [tmRegs_stackReg, ← encStack, tmRegs_update_stack]
    rw [hupd] at h1
    obtain ⟨hc', h2⟩ := ih hq var (Function.update stk k (f var :: stk k))
    exact ⟨hc', ureaches_step h0 (h1.trans h2)⟩
  | pop k f q ih =>
    have hq : q ∈ univStmtSet := univStmtSet_sub hs (by
      classical
      rw [Turing.TM2.stmts₁]
      exact Finset.mem_insert_of_mem Turing.TM2.stmts₁_self)
    have h0 : univDetCM.step (.main (.tmExec ⟨.pop k f q, hs⟩ var), tmRegs a stk) =
        some (.popDiv k (.tmPop ⟨.pop k f q, hs⟩ var) ⟨0, by decide⟩, tmRegs a stk) := by
      simp [DetCM.step, univDetCM, univProg]
    have h1 := pop_reaches k (.tmPop ⟨.pop k f q, hs⟩ var) (tmRegs a stk) (tmRegs_rTmp a stk)
    have hmod : codeToOpt ⟨tmRegs a stk (stackReg k) % 5, Nat.mod_lt _ (by omega)⟩ = (stk k).head? := by
      convert encStack_mod_five (stk k) using 2
      exact Fin.ext (by rw [tmRegs_stackReg])
    have hdiv : tmRegs a stk (stackReg k) / 5 = encStack (stk k).tail := by
      rw [tmRegs_stackReg]; exact encStack_div_five (stk k)
    rw [hmod, hdiv, tmRegs_update_stack] at h1
    have hdisp : dispatchPop (.tmPop ⟨.pop k f q, hs⟩ var) (stk k).head? =
        .main (.tmExec ⟨q, hq⟩ (f var (stk k).head?)) := by
      simp [dispatchPop]
    rw [hdisp] at h1
    obtain ⟨hc', h2⟩ := ih hq (f var (stk k).head?) (Function.update stk k (stk k).tail)
    exact ⟨hc', ureaches_step h0 (h1.trans h2)⟩
  | peek k f q ih =>
    have hq : q ∈ univStmtSet := univStmtSet_sub hs (by
      classical
      rw [Turing.TM2.stmts₁]
      exact Finset.mem_insert_of_mem Turing.TM2.stmts₁_self)
    have h0 : univDetCM.step (.main (.tmExec ⟨.peek k f q, hs⟩ var), tmRegs a stk) =
        some (.popDiv k (.tmPeek ⟨.peek k f q, hs⟩ var) ⟨0, by decide⟩, tmRegs a stk) := by
      simp [DetCM.step, univDetCM, univProg]
    have h1 := pop_reaches k (.tmPeek ⟨.peek k f q, hs⟩ var) (tmRegs a stk) (tmRegs_rTmp a stk)
    have hmod : codeToOpt ⟨tmRegs a stk (stackReg k) % 5, Nat.mod_lt _ (by omega)⟩ = (stk k).head? := by
      convert encStack_mod_five (stk k) using 2
      exact Fin.ext (by rw [tmRegs_stackReg])
    have hdiv : tmRegs a stk (stackReg k) / 5 = encStack (stk k).tail := by
      rw [tmRegs_stackReg]; exact encStack_div_five (stk k)
    rw [hmod, hdiv, tmRegs_update_stack] at h1
    cases hsk : stk k with
    | nil =>
      have hupd : Function.update stk k (stk k).tail = stk := by
        rw [hsk]; simp [Function.update_eq_self_iff, hsk]
      rw [hupd] at h1
      have hdisp : dispatchPop (.tmPeek ⟨.peek k f q, hs⟩ var) (stk k).head? =
          .main (.tmExec ⟨q, hq⟩ (f var none)) := by
        simp [dispatchPop, hsk]
      rw [hdisp] at h1
      obtain ⟨hc', h2⟩ := ih hq (f var none) stk
      refine ⟨by simpa [Turing.TM2.stepAux, hsk] using hc', ?_⟩
      have hstep := ureaches_step h0 (h1.trans h2)
      simpa [Turing.TM2.stepAux, hsk] using hstep
    | cons x xs =>
      have hdisp : dispatchPop (.tmPeek ⟨.peek k f q, hs⟩ var) (stk k).head? =
          .pushMul k x (.tmExec ⟨q, hq⟩ (f var (some x))) ⟨0, by decide⟩ := by
        simp [dispatchPop, hsk]
      rw [hdisp] at h1
      have h2 := push_reaches k x (.tmExec ⟨q, hq⟩ (f var (some x)))
        (tmRegs a (Function.update stk k (stk k).tail)) (tmRegs_rTmp a _)
      have hrestore : Function.update (tmRegs a (Function.update stk k (stk k).tail)) (stackReg k)
            (5 * tmRegs a (Function.update stk k (stk k).tail) (stackReg k) + symCode x) =
          tmRegs a stk := by
        rw [tmRegs_stackReg, Function.update_self, hsk, List.tail_cons, ← encStack,
          tmRegs_update_stack, Function.update_idem]
        congr 1; funext k'
        by_cases hk : k' = k
        · subst hk; simp [hsk]
        · simp [Function.update_of_ne hk]
      rw [hrestore] at h2
      obtain ⟨hc', h3⟩ := ih hq (f var (some x)) stk
      refine ⟨by simpa [Turing.TM2.stepAux, hsk] using hc', ?_⟩
      have hstep := ureaches_step h0 ((h1.trans h2).trans h3)
      simpa [Turing.TM2.stepAux, hsk] using hstep
  | load f q ih =>
    have hq : q ∈ univStmtSet := univStmtSet_sub hs (by
      classical
      rw [Turing.TM2.stmts₁]
      exact Finset.mem_insert_of_mem Turing.TM2.stmts₁_self)
    have h0 : univDetCM.step (.main (.tmExec ⟨.load f q, hs⟩ var), tmRegs a stk) =
        some (.main (.tmExec ⟨q, hq⟩ (f var)), tmRegs a stk) := by
      simp [DetCM.step, univDetCM, univProg]
    obtain ⟨hc', h1⟩ := ih hq (f var) stk
    exact ⟨hc', ureaches_step h0 h1⟩
  | branch p q₁ q₂ ih₁ ih₂ =>
    have hq₁ : q₁ ∈ univStmtSet := univStmtSet_sub hs (by
      classical
      rw [Turing.TM2.stmts₁]
      exact Finset.mem_insert_of_mem (Finset.mem_union_left _ Turing.TM2.stmts₁_self))
    have hq₂ : q₂ ∈ univStmtSet := univStmtSet_sub hs (by
      classical
      rw [Turing.TM2.stmts₁]
      exact Finset.mem_insert_of_mem (Finset.mem_union_right _ Turing.TM2.stmts₁_self))
    have h0 : univDetCM.step (.main (.tmExec ⟨.branch p q₁ q₂, hs⟩ var), tmRegs a stk) =
        some (.main (.tmExec (if p var then ⟨q₁, hq₁⟩ else ⟨q₂, hq₂⟩) var), tmRegs a stk) := by
      simp [DetCM.step, univDetCM, univProg]
    cases hp : p var
    · simp only [hp, Bool.false_eq_true, ↓reduceIte] at h0
      obtain ⟨hc', h1⟩ := ih₂ hq₂ var stk
      exact ⟨by simpa [Turing.TM2.stepAux, hp] using hc',
        by simpa [Turing.TM2.stepAux, hp] using ureaches_step h0 h1⟩
    · simp only [hp, ↓reduceIte] at h0
      obtain ⟨hc', h1⟩ := ih₁ hq₁ var stk
      exact ⟨by simpa [Turing.TM2.stepAux, hp] using hc',
        by simpa [Turing.TM2.stepAux, hp] using ureaches_step h0 h1⟩
  | goto f =>
    have hsup : Turing.TM2.SupportsStmt univLabelSet (Turing.TM2.Stmt.goto f : LocalStmt) := univStmtSet_supportsStmt hs
    have hmem : f var ∈ univLabelSet := hsup var
    have hc' : (Turing.TM2.stepAux (.goto f) var stk).l ∈ Finset.insertNone univLabelSet :=
      Finset.some_mem_insertNone.mpr hmem
    refine ⟨hc', ureaches_single ?_⟩
    simp [DetCM.step, univDetCM, univProg, simState, Turing.TM2.stepAux]
  | halt =>
    have hc' : (Turing.TM2.stepAux .halt var stk).l ∈ Finset.insertNone univLabelSet := by
      simp [Turing.TM2.stepAux]
    refine ⟨hc', ureaches_single ?_⟩
    simp [DetCM.step, univDetCM, univProg, simState, Turing.TM2.stepAux]

/-- Multi-step TM2 simulation along `StateTransition.Reaches (TM2.step localTr)`. -/
private lemma tm2_reaches_sim (a : ℕ) {c₁ c₂ : LocalCfg}
    (hreach : StateTransition.Reaches (Turing.TM2.step localTr) c₁ c₂)
    (hc₁ : c₁.l ∈ Finset.insertNone univLabelSet) :
    ∃ hc₂ : c₂.l ∈ Finset.insertNone univLabelSet,
      UReaches (simState c₁ hc₁, tmRegs a c₁.stk) (simState c₂ hc₂, tmRegs a c₂.stk) := by
  induction hreach using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨hc₁, Relation.ReflTransGen.refl⟩
  | @head x y hxy _ ih =>
    rcases x with ⟨lx, vx, sx⟩
    cases lx with
    | none =>
      simp only [Turing.TM2.step, Option.mem_def] at hxy
      cases hxy
    | some q =>
      have hq : q ∈ univLabelSet := Finset.some_mem_insertNone.mp hc₁
      have hyEq : y = Turing.TM2.stepAux (localTr q) vx sx := by
        simp only [Turing.TM2.step, Option.mem_def] at hxy
        exact (Option.some.inj hxy).symm
      subst hyEq
      obtain ⟨hy, hstep⟩ := stepAux_reaches a (localTr q) (tr_mem_univStmtSet hq) vx sx
      obtain ⟨hc₂, hrest⟩ := ih hy
      have hsimEq : simState ⟨some q, vx, sx⟩ hc₁ =
          .main (.tmExec ⟨localTr q, tr_mem_univStmtSet hq⟩ vx) := by
        simp [simState]
      rw [hsimEq]
      exact ⟨hc₂, hstep.trans hrest⟩

/-- Complete simulation of `univDetCM` on input `(e, a)` when `(ofNatCode e).eval a = some b`. -/
lemma univDetCM_eval_reaches (e a : ℕ) (b : Bool)
    (hEval : (Nat.Partrec.Code.ofNatCode e).eval a = Part.some (if b then 1 else 0)) :
    let v0 : Fin univNumRegs → ℕ := fun r => if r = rA then a else if r = rE then e else 0
    ∃ vEnd : Fin univNumRegs → ℕ,
      vEnd rA = a ∧
      UReaches (.main .start, v0) (if b then .main .accept else .main .reject, vEnd) := by
  intro v0
  have htrEval := PartrecToTM2.tr_eval univCode [e, a]
  rw [univCode_spec, hEval] at htrEval
  have hmem : (PartrecToTM2.halt [if b then 1 else 0] : LocalCfg) ∈
      StateTransition.eval (Turing.TM2.step localTr) (PartrecToTM2.init univCode [e, a] : LocalCfg) := by
    change PartrecToTM2.halt [if b then 1 else 0] ∈
      StateTransition.eval (Turing.TM2.step PartrecToTM2.tr) (PartrecToTM2.init univCode [e, a])
    rw [htrEval]
    simp only [Part.map_eq_map, Part.map_some, pure]
    exact Part.mem_some _
  obtain ⟨hTMreach, _⟩ := StateTransition.mem_eval.mp hmem
  have hInit := init_reaches e a
  let cInit : LocalCfg := PartrecToTM2.init univCode [e, a]
  let cHalt : LocalCfg := PartrecToTM2.halt [if b then 1 else 0]
  have hInitMem : cInit.l ∈ Finset.insertNone univLabelSet :=
    Finset.some_mem_insertNone.mpr univLabelSet_supports.1
  obtain ⟨hHaltMem, hSim⟩ := tm2_reaches_sim a (c₁ := cInit) (c₂ := cHalt) hTMreach hInitMem
  have hInitSt : simState cInit hInitMem = .main (.tmExec univInitStmt none) := by
    simp [simState, cInit, PartrecToTM2.init, univInitStmt, localTr]
  rw [hInitSt] at hSim
  have hHaltSt : simState cHalt hHaltMem = .main .checkResult := by
    simp [simState, cHalt, PartrecToTM2.halt]
  rw [hHaltSt] at hSim
  let vHalt := tmRegs a cHalt.stk
  have hsChk : univDetCM.step (.main .checkResult, vHalt) =
      some (.popDiv .main .checkResult ⟨0, by decide⟩, vHalt) := rfl
  have hPop := pop_reaches .main .checkResult vHalt (tmRegs_rTmp a _)
  let vEnd := Function.update vHalt (stackReg .main) (vHalt (stackReg .main) / 5)
  have hvEndA : vEnd rA = a := by
    simp [vEnd, stackReg, vHalt, tmRegs_rA]
  have hDisp : dispatchPop .checkResult
        (codeToOpt ⟨vHalt (stackReg .main) % 5, Nat.mod_lt _ (by omega)⟩) =
      if b then .main .accept else .main .reject := by
    have hmod : codeToOpt ⟨vHalt (stackReg .main) % 5, Nat.mod_lt _ (by omega)⟩ =
        (cHalt.stk .main).head? := by
      convert encStack_mod_five (cHalt.stk .main) using 2
      exact Fin.ext (by dsimp [vHalt]; rw [tmRegs_stackReg])
    rw [hmod]
    cases b
    · simp [cHalt, PartrecToTM2.halt, trList, trNat_zero, dispatchPop]
    · simp [cHalt, PartrecToTM2.halt, trList, trNat, trNum, trPosNum, dispatchPop]
  rw [hDisp] at hPop
  exact ⟨vEnd, hvEndA, hInit.trans (hSim.trans (ureaches_step hsChk hPop))⟩

/-! ### Fixed Compiled Core and `e`-Prefix Machine -/

/-- Number of states of the fixed universal simulator core. -/
noncomputable def fixedNumStates : ℕ := Fintype.card UnivQ

lemma fixedNumStates_pos : 0 < fixedNumStates := by
  unfold fixedNumStates
  exact Fintype.card_pos_iff.mpr ⟨.main .start⟩

/-- Equivalence `UnivQ ≃ Fin fixedNumStates` mapping `.main .start` to `0`. -/
noncomputable def univStateEquiv : UnivQ ≃ Fin fixedNumStates :=
  let e0 : UnivQ ≃ Fin fixedNumStates := Fintype.equivFin UnivQ
  e0.trans (Equiv.swap (e0 (.main .start)) ⟨0, fixedNumStates_pos⟩)

lemma univStateEquiv_start :
    univStateEquiv (.main .start) = ⟨0, fixedNumStates_pos⟩ := by
  dsimp only [univStateEquiv]
  exact Equiv.swap_apply_left _ _

noncomputable def fixedAccept : Fin fixedNumStates :=
  univStateEquiv (.main .accept)

lemma fixedAccept_ne_zero : fixedAccept ≠ ⟨0, fixedNumStates_pos⟩ := by
  intro h
  have : univStateEquiv (.main .accept) = univStateEquiv (.main .start) := by
    rw [univStateEquiv_start]; exact h
  have hEq := univStateEquiv.injective this
  cases hEq

noncomputable def fixedArrows : List (Arrow fixedNumStates univNumRegs) :=
  univDetCM.compileArrows univStateEquiv

/-- Sub-arrows for parameter `e`: an `e`-step `inc rE` chain followed by shifted `fixedArrows`. -/
noncomputable def univSubArrows (e : ℕ) : List (Arrow (e + fixedNumStates) univNumRegs) :=
  ((List.finRange e).map fun i =>
    ⟨⟨i.1, by omega⟩, ⟨i.1 + 1, by have := fixedNumStates_pos; omega⟩, .inc rE⟩) ++
  (fixedArrows.map fun a =>
    ⟨⟨e + a.src.1, by omega⟩, ⟨e + a.dst.1, by omega⟩, a.op⟩)

lemma univSubArrows_length (e : ℕ) :
    (univSubArrows e).length = e + fixedArrows.length := by
  unfold univSubArrows
  simp

lemma univSubArrows_getElem_lt (e i : ℕ) (hi : i < e) (h : i < (univSubArrows e).length) :
    (univSubArrows e)[i]'h =
      ⟨⟨i, by omega⟩, ⟨i + 1, by have := fixedNumStates_pos; omega⟩, .inc rE⟩ := by
  simp only [univSubArrows]
  rw [List.getElem_append_left (by simp; exact hi)]
  simp

lemma univSubArrows_getElem_ge (e i : ℕ) (hge : e ≤ i) (h : i < (univSubArrows e).length) :
    let m : Fin fixedArrows.length := ⟨i - e, by have := univSubArrows_length e; omega⟩
    (univSubArrows e)[i]'h =
      ⟨⟨e + (fixedArrows[m]).src.1, by omega⟩,
       ⟨e + (fixedArrows[m]).dst.1, by omega⟩,
       (fixedArrows[m]).op⟩ := by
  dsimp only
  simp only [univSubArrows]
  rw [List.getElem_append_right (by simp; exact hge)]
  simp

/-- Pure data-only wrapper matching `TreeSubroutine.wrap` verbatim, independent of `D`. -/
noncomputable def univTreeMachine (e : ℕ) : CounterMachine :=
  let numStates := e + fixedNumStates
  let Q := univNumRegs + 17 + numStates
  let stE : Fin Q := ⟨0, by omega⟩
  let stClear : (r : ℕ) → r < univNumRegs → Fin Q := fun r hr => ⟨r, by omega⟩
  let stXferA1 : Fin Q := ⟨univNumRegs + 0, by omega⟩
  let stXferA1Inc : Fin Q := ⟨univNumRegs + 1, by omega⟩
  let stXfer1A : Fin Q := ⟨univNumRegs + 2, by omega⟩
  let stXfer1AInc : Fin Q := ⟨univNumRegs + 3, by omega⟩
  let stChoice : Fin Q := ⟨univNumRegs + 4, by omega⟩
  let stAppDbl1 : Fin Q := ⟨univNumRegs + 5, by omega⟩
  let stAppDbl1a : Fin Q := ⟨univNumRegs + 6, by omega⟩
  let stAppDbl1b : Fin Q := ⟨univNumRegs + 7, by omega⟩
  let stAppAdd1 : Fin Q := ⟨univNumRegs + 8, by omega⟩
  let stAppBack1 : Fin Q := ⟨univNumRegs + 9, by omega⟩
  let stAppBack1a : Fin Q := ⟨univNumRegs + 10, by omega⟩
  let stAppLoopV : Fin Q := ⟨univNumRegs + 11, by omega⟩
  let stAppDbl2 : Fin Q := ⟨univNumRegs + 12, by omega⟩
  let stAppDbl2a : Fin Q := ⟨univNumRegs + 13, by omega⟩
  let stAppDbl2b : Fin Q := ⟨univNumRegs + 14, by omega⟩
  let stAppBack2 : Fin Q := ⟨univNumRegs + 15, by omega⟩
  let stAppBack2a : Fin Q := ⟨univNumRegs + 16, by omega⟩
  let stSub : Fin numStates → Fin Q := fun q => ⟨univNumRegs + 17 + q.1, by omega⟩
  let subStart : Fin numStates := ⟨0, by have := fixedNumStates_pos; omega⟩
  let subAccept : Fin numStates := ⟨e + fixedAccept.1, by omega⟩
  let base : List (Arrow Q univNumRegs) :=
    [ ⟨stSub subAccept, stE, .noop⟩,
      ⟨stSub subAccept, stE, .noop⟩,
      ⟨stChoice, stAppDbl1, .noop⟩,
      ⟨stChoice, stChoice, .inc ⟨1, by decide⟩⟩,
      ⟨stE, stClear 1 (by decide), .noop⟩,
      ⟨stXferA1, stXferA1Inc, .dec ⟨0, by decide⟩⟩,
      ⟨stXferA1Inc, stXferA1, .inc ⟨1, by decide⟩⟩,
      ⟨stXferA1, stXfer1A, .isZero ⟨0, by decide⟩⟩,
      ⟨stXfer1A, stXfer1AInc, .dec ⟨1, by decide⟩⟩,
      ⟨stXfer1AInc, stXfer1A, .inc ⟨0, by decide⟩⟩,
      ⟨stXfer1A, stChoice, .isZero ⟨1, by decide⟩⟩,
      ⟨stAppDbl1, stAppDbl1a, .dec ⟨0, by decide⟩⟩,
      ⟨stAppDbl1a, stAppDbl1b, .inc ⟨2, by decide⟩⟩,
      ⟨stAppDbl1b, stAppDbl1, .inc ⟨2, by decide⟩⟩,
      ⟨stAppDbl1, stAppAdd1, .isZero ⟨0, by decide⟩⟩,
      ⟨stAppAdd1, stAppBack1, .inc ⟨2, by decide⟩⟩,
      ⟨stAppBack1, stAppBack1a, .dec ⟨2, by decide⟩⟩,
      ⟨stAppBack1a, stAppBack1, .inc ⟨0, by decide⟩⟩,
      ⟨stAppBack1, stAppLoopV, .isZero ⟨2, by decide⟩⟩,
      ⟨stAppLoopV, stAppDbl2, .dec ⟨1, by decide⟩⟩,
      ⟨stAppLoopV, stSub subStart, .isZero ⟨1, by decide⟩⟩,
      ⟨stAppDbl2, stAppDbl2a, .dec ⟨0, by decide⟩⟩,
      ⟨stAppDbl2a, stAppDbl2b, .inc ⟨2, by decide⟩⟩,
      ⟨stAppDbl2b, stAppDbl2, .inc ⟨2, by decide⟩⟩,
      ⟨stAppDbl2, stAppBack2, .isZero ⟨0, by decide⟩⟩,
      ⟨stAppBack2, stAppBack2a, .dec ⟨2, by decide⟩⟩,
      ⟨stAppBack2a, stAppBack2, .inc ⟨0, by decide⟩⟩,
      ⟨stAppBack2, stAppLoopV, .isZero ⟨2, by decide⟩⟩ ]
  let clr : List (Arrow Q univNumRegs) :=
    (List.finRange (univNumRegs - 1)).flatMap fun i =>
      let r : ℕ := i.1 + 1
      have hr : r < univNumRegs := by omega
      let cur : Fin Q := stClear r hr
      let nxt : Fin Q := if h : r + 1 < univNumRegs then stClear (r + 1) h else stXferA1
      [⟨cur, cur, .dec ⟨r, hr⟩⟩, ⟨cur, nxt, .isZero ⟨r, hr⟩⟩]
  let lifted : List (Arrow Q univNumRegs) :=
    (univSubArrows e).map fun a => ⟨stSub a.src, stSub a.dst, a.op⟩
  { numStates := Q
    numRegs := univNumRegs
    arrows := base ++ clr ++ lifted }

/-! ### Prefix-Chain Lemmas for `univSubArrows e` -/

private lemma univSubArrows_no_out_accept (e : ℕ) :
    ∀ a ∈ univSubArrows e, a.src ≠ ⟨e + fixedAccept.1, by omega⟩ := by
  intro a ha hsrc
  unfold univSubArrows at ha
  rw [List.mem_append] at ha
  rcases ha with hchain | hshift
  · rw [List.mem_map] at hchain
    rcases hchain with ⟨i, _, rfl⟩
    have := congrArg Fin.val hsrc; dsimp at this; omega
  · rw [List.mem_map] at hshift
    rcases hshift with ⟨b, hb, rfl⟩
    have hval := congrArg Fin.val hsrc; dsimp at hval
    have hbsrc : b.src = fixedAccept := Fin.ext (by omega)
    exact univDetCM.compileArrows_no_out univStateEquiv (q := .main .accept) rfl b hb hbsrc

private lemma univSubArrows_det (e : ℕ) :
    ∀ (i j : Fin (univSubArrows e).length)
      (c c₁ c₂ : Fin (e + fixedNumStates) × (Fin univNumRegs → RegVal)),
      ((univSubArrows e)[i]).ValidStep c c₁ →
      ((univSubArrows e)[j]).ValidStep c c₂ → i = j := by
  intro i j c c₁ c₂ h1 h2
  have htot := univSubArrows_length e
  by_cases hi : i.1 < e <;> by_cases hj : j.1 < e
  · have hEi : (univSubArrows e)[i] =
        ⟨⟨i.1, by omega⟩, ⟨i.1 + 1, by have := fixedNumStates_pos; omega⟩, .inc rE⟩ :=
      univSubArrows_getElem_lt e i.1 hi i.2
    have hEj : (univSubArrows e)[j] =
        ⟨⟨j.1, by omega⟩, ⟨j.1 + 1, by have := fixedNumStates_pos; omega⟩, .inc rE⟩ :=
      univSubArrows_getElem_lt e j.1 hj j.2
    rw [hEi] at h1; rw [hEj] at h2
    have := congrArg Fin.val (h1.1.symm.trans h2.1); dsimp at this
    exact Fin.ext this
  · have hEi := univSubArrows_getElem_lt e i.1 hi i.2
    have hEj := univSubArrows_getElem_ge e j.1 (by omega) j.2
    change ((univSubArrows e)[i.1]'i.2).ValidStep c c₁ at h1
    change ((univSubArrows e)[j.1]'j.2).ValidStep c c₂ at h2
    rw [hEi] at h1; rw [hEj] at h2
    have := congrArg Fin.val (h1.1.symm.trans h2.1); dsimp at this; omega
  · have hEi := univSubArrows_getElem_ge e i.1 (by omega) i.2
    have hEj := univSubArrows_getElem_lt e j.1 hj j.2
    change ((univSubArrows e)[i.1]'i.2).ValidStep c c₁ at h1
    change ((univSubArrows e)[j.1]'j.2).ValidStep c c₂ at h2
    rw [hEi] at h1; rw [hEj] at h2
    have := congrArg Fin.val (h1.1.symm.trans h2.1); dsimp at this; omega
  · let mi : Fin fixedArrows.length := ⟨i.1 - e, by omega⟩
    let mj : Fin fixedArrows.length := ⟨j.1 - e, by omega⟩
    have hEi := univSubArrows_getElem_ge e i.1 (by omega) i.2
    have hEj := univSubArrows_getElem_ge e j.1 (by omega) j.2
    change ((univSubArrows e)[i.1]'i.2).ValidStep c c₁ at h1
    change ((univSubArrows e)[j.1]'j.2).ValidStep c c₂ at h2
    rw [hEi] at h1; rw [hEj] at h2
    have hsrc : (fixedArrows[mi]).src = (fixedArrows[mj]).src := Fin.ext (by
      have := congrArg Fin.val (h1.1.symm.trans h2.1)
      dsimp [mi, mj] at this ⊢; omega)
    have hmi_mj : mi = mj := univDetCM.compileArrows_det univStateEquiv mi mj
      ((fixedArrows[mi]).src, c.2) ((fixedArrows[mi]).dst, c₁.2) ((fixedArrows[mj]).dst, c₂.2)
      ⟨rfl, rfl, h1.2.2⟩ ⟨hsrc, rfl, h2.2.2⟩
    have hval := congrArg Fin.val hmi_mj
    dsimp [mi, mj] at hval
    exact Fin.ext (by omega)

/-- Forward execution of the `e`-step prefix chain followed by a run of `fixedArrows`. -/
private lemma univSubArrows_complete (e a : ℕ) (D : List ℕ → Bool)
    (hEval : (Nat.Partrec.Code.ofNatCode e).eval a = Part.some (if D (decodeSeq a) then 1 else 0))
    (hD : D (decodeSeq a) = true) :
    ∃ (len : ℕ) (cfg : Fin (len + 1) → Fin (e + fixedNumStates) × (Fin univNumRegs → RegVal))
      (arr : Fin len → Fin (univSubArrows e).length),
      (∀ i : Fin len, ((univSubArrows e)[arr i]).ValidStep (cfg i.castSucc) (cfg i.succ)) ∧
      cfg 0 = (⟨0, by have := fixedNumStates_pos; omega⟩,
        fun r => RegVal.ray 0 (if r.1 = 0 then a else 0)) ∧
      (cfg (Fin.last len)).1 = ⟨e + fixedAccept.1, by omega⟩ ∧
      (∀ r : Fin univNumRegs, ∃ n, (cfg (Fin.last len)).2 r = RegVal.ray 0 n) ∧
      (cfg (Fin.last len)).2 ⟨0, by decide⟩ = RegVal.ray 0 a := by
  have hEval' : (Nat.Partrec.Code.ofNatCode e).eval a = Part.some (if true then 1 else 0) := by
    simpa [hD] using hEval
  obtain ⟨vEnd, hvEndA, hReach⟩ := univDetCM_eval_reaches e a true hEval'
  simp only [↓reduceIte] at hReach
  obtain ⟨subLen, subCfg, subArr, subVal, subStart, subEnd⟩ :=
    univDetCM.reaches_to_run univStateEquiv (fun _ => 0) hReach
  let baseV : ℕ → Fin univNumRegs → ℕ :=
    fun k r => if r = rA then a else if r = rE then k else 0
  let liftSubCfg (c : Fin fixedNumStates × (Fin univNumRegs → RegVal)) :
      Fin (e + fixedNumStates) × (Fin univNumRegs → RegVal) :=
    (⟨e + c.1.1, by omega⟩, c.2)
  have hchainLen : (univSubArrows e).length = e + fixedArrows.length := univSubArrows_length e
  have hfixLen : fixedArrows.length = (univDetCM.compileArrows univStateEquiv).length := rfl
  refine ⟨e + subLen,
    fun i =>
      if h : i.1 < e then (⟨i.1, by omega⟩, liftRegs (fun _ => 0) (baseV i.1))
      else liftSubCfg (subCfg ⟨i.1 - e, by omega⟩),
    fun i =>
      if h : i.1 < e then ⟨i.1, by omega⟩
      else ⟨e + (subArr ⟨i.1 - e, by omega⟩).1, by
        have := (subArr ⟨i.1 - e, by omega⟩).2; omega⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i.1 < e
    · simp only [hi, ↓reduceDIte, Fin.val_castSucc, Fin.val_succ]
      have hget := univSubArrows_getElem_lt e i.1 hi (by omega)
      change ((univSubArrows e)[i.1]'(by omega)).ValidStep _ _
      rw [hget]
      by_cases hi1 : i.1 + 1 < e
      · simp only [hi1, ↓reduceDIte]
        refine ⟨rfl, rfl, ?_⟩
        funext r
        by_cases hr : r = rE
        · subst hr; simp [liftRegs, baseV, RegVal.succ]
        · simp [liftRegs, baseV, hr]
      · simp only [hi1, ↓reduceDIte]
        have heq : i.1 + 1 = e := by omega
        have hcfg0 : subCfg ⟨i.1 + 1 - e, by omega⟩ = subCfg 0 :=
          congrArg subCfg (Fin.ext (by dsimp; omega))
        rw [hcfg0, subStart]
        refine ⟨rfl, Fin.ext (by dsimp [liftSubCfg]; rw [univStateEquiv_start]; dsimp; omega), ?_⟩
        dsimp only [liftSubCfg]
        funext r
        by_cases hr : r = rE
        · subst hr; simp [liftRegs, baseV, RegVal.succ, heq]
        · simp [liftRegs, baseV, hr]
    · have hi1 : ¬ (i.1 + 1 < e) := by omega
      simp only [hi, hi1, ↓reduceDIte, Fin.val_castSucc, Fin.val_succ]
      have hj : i.1 - e < subLen := by omega
      have hget := univSubArrows_getElem_ge e (e + (subArr ⟨i.1 - e, hj⟩).1) (by omega)
        (by have := (subArr ⟨i.1 - e, hj⟩).2; omega)
      change ((univSubArrows e)[e + (subArr ⟨i.1 - e, hj⟩).1]'(by
        have := (subArr ⟨i.1 - e, hj⟩).2; omega)).ValidStep _ _
      rw [hget]
      have hv := subVal ⟨i.1 - e, hj⟩
      have hcfg1 : subCfg ⟨i.1 - e, by omega⟩ = subCfg (⟨i.1 - e, hj⟩ : Fin subLen).castSucc :=
        congrArg subCfg (Fin.ext rfl)
      have hcfg2 : subCfg ⟨i.1 + 1 - e, by omega⟩ = subCfg (⟨i.1 - e, hj⟩ : Fin subLen).succ :=
        congrArg subCfg (Fin.ext (by dsimp; omega))
      let mFin : Fin fixedArrows.length :=
        ⟨e + (subArr ⟨i.1 - e, hj⟩).1 - e, by have := (subArr ⟨i.1 - e, hj⟩).2; omega⟩
      have hmEq : mFin = subArr ⟨i.1 - e, hj⟩ := Fin.ext (by dsimp [mFin]; omega)
      rw [hcfg1, hcfg2]
      have hsrcEq : (fixedArrows[mFin]).src =
          (univDetCM.compileArrows univStateEquiv)[subArr ⟨i.1 - e, hj⟩].src :=
        congrArg (fun idx : Fin fixedArrows.length => (fixedArrows[idx]).src) hmEq
      have hdstEq : (fixedArrows[mFin]).dst =
          (univDetCM.compileArrows univStateEquiv)[subArr ⟨i.1 - e, hj⟩].dst :=
        congrArg (fun idx : Fin fixedArrows.length => (fixedArrows[idx]).dst) hmEq
      have hopEq : (fixedArrows[mFin]).op =
          (univDetCM.compileArrows univStateEquiv)[subArr ⟨i.1 - e, hj⟩].op :=
        congrArg (fun idx : Fin fixedArrows.length => (fixedArrows[idx]).op) hmEq
      refine ⟨Fin.ext (by dsimp only [liftSubCfg]; rw [hsrcEq]; exact congrArg (fun x : Fin fixedNumStates => e + x.1) hv.1),
        Fin.ext (by dsimp only [liftSubCfg]; rw [hdstEq]; exact congrArg (fun x : Fin fixedNumStates => e + x.1) hv.2.1),
        by dsimp only [liftSubCfg]; rw [hopEq]; exact hv.2.2⟩
  · by_cases he : 0 < e
    · simp only [Fin.val_zero, he, ↓reduceDIte]
      apply Prod.ext
      · exact Fin.ext rfl
      · funext r
        by_cases hr0 : r.1 = 0
        · have hrA : r = rA := Fin.ext hr0; subst hrA; simp [liftRegs, baseV, rA]
        · have hrA : r ≠ rA := fun h => hr0 (congrArg Fin.val h)
          simp [liftRegs, baseV, hr0, hrA]
    · have he0 : e = 0 := by omega
      simp only [Fin.val_zero, he, ↓reduceDIte]
      have hcfg0 : subCfg ⟨0 - e, by omega⟩ = subCfg 0 := congrArg subCfg (Fin.ext (by simp))
      rw [hcfg0, subStart]
      apply Prod.ext
      · apply Fin.ext; dsimp [liftSubCfg]; rw [univStateEquiv_start]; simp [he0]
      · dsimp only [liftSubCfg]
        funext r
        by_cases hr0 : r.1 = 0
        · have hrA : r = rA := Fin.ext hr0; subst hrA; simp [liftRegs, rA]
        · have hrA : r ≠ rA := fun h => hr0 (congrArg Fin.val h)
          simp [liftRegs, hr0, hrA, he0]
  · have hnot : ¬ (e + subLen < e) := by omega
    simp only [Fin.val_last, hnot, ↓reduceDIte]
    have hlast : subCfg ⟨e + subLen - e, by omega⟩ = subCfg (Fin.last subLen) :=
      congrArg subCfg (Fin.ext (by dsimp; omega))
    rw [hlast, subEnd]; rfl
  · intro r
    have hnot : ¬ (e + subLen < e) := by omega
    simp only [Fin.val_last, hnot, ↓reduceDIte]
    have hlast : subCfg ⟨e + subLen - e, by omega⟩ = subCfg (Fin.last subLen) :=
      congrArg subCfg (Fin.ext (by dsimp; omega))
    rw [hlast, subEnd]
    exact ⟨vEnd r, rfl⟩
  · have hnot : ¬ (e + subLen < e) := by omega
    simp only [Fin.val_last, hnot, ↓reduceDIte]
    have hlast : subCfg ⟨e + subLen - e, by omega⟩ = subCfg (Fin.last subLen) :=
      congrArg subCfg (Fin.ext (by dsimp; omega))
    rw [hlast, subEnd]
    change liftRegs (fun _ => 0) vEnd rA = RegVal.ray 0 a
    simp [liftRegs, hvEndA]

/-- Soundness of `univSubArrows e` on arbitrary ray copies. -/
private lemma univSubArrows_sound (e : ℕ) (D : List ℕ → Bool)
    (hEval : ∀ a : ℕ, (Nat.Partrec.Code.ofNatCode e).eval a =
      Part.some (if D (decodeSeq a) then 1 else 0)) :
    ∀ (copies : Fin univNumRegs → ℕ) (a : ℕ) (len : ℕ)
      (cfg : Fin (len + 1) → Fin (e + fixedNumStates) × (Fin univNumRegs → RegVal))
      (arr : Fin len → Fin (univSubArrows e).length),
      (∀ i : Fin len, ((univSubArrows e)[arr i]).ValidStep (cfg i.castSucc) (cfg i.succ)) →
      cfg 0 = (⟨0, by have := fixedNumStates_pos; omega⟩,
        fun r => RegVal.ray (copies r) (if r.1 = 0 then a else 0)) →
      (cfg (Fin.last len)).1 = ⟨e + fixedAccept.1, by omega⟩ →
      D (decodeSeq a) = true ∧
      (cfg (Fin.last len)).2 ⟨0, by decide⟩ = RegVal.ray (copies ⟨0, by decide⟩) a := by
  intro copies a len cfg arr hval h0 hlast
  have hstep_cases : ∀ (idx : Fin (univSubArrows e).length)
      (c₁ c₂ : Fin (e + fixedNumStates) × (Fin univNumRegs → RegVal)),
      ((univSubArrows e)[idx]).ValidStep c₁ c₂ →
      (c₁.1.1 < e → c₂.1.1 = c₁.1.1 + 1 ∧ c₂.2 = Function.update c₁.2 rE (c₁.2 rE).succ) ∧
      (e ≤ c₁.1.1 → ∃ m : Fin fixedArrows.length,
        ∃ q₁ q₂ : Fin fixedNumStates,
          c₁.1.1 = e + q₁.1 ∧ c₂.1.1 = e + q₂.1 ∧
          (fixedArrows[m]).ValidStep (q₁, c₁.2) (q₂, c₂.2)) := by
    intro idx c₁ c₂ hv
    have hmem : (univSubArrows e)[idx] ∈ univSubArrows e := List.getElem_mem idx.2
    unfold univSubArrows at hmem
    rw [List.mem_append] at hmem
    rcases hmem with hch | hsh
    · rw [List.mem_map] at hch
      rcases hch with ⟨k, _, hEq⟩
      have hv' : (⟨⟨k.1, by omega⟩, ⟨k.1 + 1, by have := fixedNumStates_pos; omega⟩, .inc rE⟩ :
          Arrow (e + fixedNumStates) univNumRegs).ValidStep c₁ c₂ := hEq ▸ hv
      constructor
      · intro _
        have h1 := congrArg Fin.val hv'.1
        have h2 := congrArg Fin.val hv'.2.1
        dsimp at h1 h2
        exact ⟨by omega, hv'.2.2⟩
      · intro hge
        have h1 := congrArg Fin.val hv'.1; dsimp at h1; omega
    · rw [List.mem_map] at hsh
      rcases hsh with ⟨b, hb, hEq⟩
      have hv' : (⟨⟨e + b.src.1, by omega⟩, ⟨e + b.dst.1, by omega⟩, b.op⟩ :
          Arrow (e + fixedNumStates) univNumRegs).ValidStep c₁ c₂ := hEq ▸ hv
      rw [List.mem_iff_getElem] at hb
      rcases hb with ⟨m, hm, rfl⟩
      constructor
      · intro hlt
        have h1 := congrArg Fin.val hv'.1; dsimp at h1; omega
      · intro _
        have h1 := congrArg Fin.val hv'.1
        have h2 := congrArg Fin.val hv'.2.1
        dsimp at h1 h2
        exact ⟨⟨m, hm⟩, (fixedArrows[m]'hm).src, (fixedArrows[m]'hm).dst, h1, h2, rfl, rfl, hv'.2.2⟩
  let baseV : ℕ → Fin univNumRegs → ℕ :=
    fun k r => if r = rA then a else if r = rE then k else 0
  have hchain : ∀ k (hk : k ≤ e) (hkl : k ≤ len),
      cfg ⟨k, by omega⟩ = (⟨k, by have := fixedNumStates_pos; omega⟩, liftRegs copies (baseV k)) := by
    intro k hk hkl
    induction k with
    | zero =>
      have hz : (⟨0, by omega⟩ : Fin (len + 1)) = 0 := Fin.ext rfl
      rw [hz, h0]
      apply Prod.ext
      · exact Fin.ext rfl
      · funext r
        by_cases hr0 : r.1 = 0
        · have hrA : r = rA := Fin.ext hr0; subst hrA; simp [liftRegs, baseV, rA]
        · have hrA : r ≠ rA := fun h => hr0 (congrArg Fin.val h)
          simp [liftRegs, baseV, hr0, hrA]
    | succ k ih =>
      have hprev := ih (by omega) (by omega)
      have hv := hval ⟨k, by omega⟩
      have hcast : (⟨k, by omega⟩ : Fin len).castSucc = ⟨k, by omega⟩ := Fin.ext rfl
      have hsucc : (⟨k, by omega⟩ : Fin len).succ = ⟨k + 1, by omega⟩ := Fin.ext rfl
      rw [hcast, hsucc, hprev] at hv
      obtain ⟨h1, h2⟩ := (hstep_cases _ _ _ hv).1 (by dsimp; omega)
      apply Prod.ext
      · exact Fin.ext (by dsimp at h1 ⊢; omega)
      · rw [h2]
        funext r
        by_cases hr : r = rE
        · subst hr; simp [liftRegs, baseV, RegVal.succ]
        · simp [liftRegs, baseV, hr]
  have hge_e : e ≤ len := by
    by_contra hlt
    have hfin := hchain len (by omega) le_rfl
    have hfl : (⟨len, by omega⟩ : Fin (len + 1)) = Fin.last len := Fin.ext rfl
    rw [hfl] at hfin
    have h1 := congrArg (fun x : Fin (e + fixedNumStates) × (Fin univNumRegs → RegVal) => x.1.1) hfin
    rw [hlast] at h1; dsimp at h1; omega
  let subLen := len - e
  have hge_all : ∀ k : Fin (subLen + 1), e ≤ (cfg ⟨e + k.1, by omega⟩).1.1 := by
    intro k
    induction k using Fin.induction with
    | zero =>
      have := hchain e le_rfl hge_e
      have h1 := congrArg (fun x : Fin (e + fixedNumStates) × (Fin univNumRegs → RegVal) => x.1.1) this
      simpa using h1.ge
    | succ k ih =>
      have hv := hval ⟨e + k.1, by omega⟩
      have hcast : (⟨e + k.1, by omega⟩ : Fin len).castSucc = ⟨e + k.1, by omega⟩ := Fin.ext rfl
      have hsucc : (⟨e + k.1, by omega⟩ : Fin len).succ = ⟨e + (k.1 + 1), by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hcast, hsucc] at hv
      obtain ⟨_, _, q₂, _, hq₂, _⟩ := (hstep_cases _ _ _ hv).2 ih
      change e ≤ (cfg ⟨e + (k.1 + 1), by omega⟩).1.1
      omega
  let subCfg : Fin (subLen + 1) → Fin fixedNumStates × (Fin univNumRegs → RegVal) :=
    fun k => (⟨(cfg ⟨e + k.1, by omega⟩).1.1 - e, by
      have := (cfg ⟨e + k.1, by omega⟩).1.2; have := fixedNumStates_pos; omega⟩,
      (cfg ⟨e + k.1, by omega⟩).2)
  have hstepSub : ∀ k : Fin subLen, ∃ m : Fin (univDetCM.compileArrows univStateEquiv).length,
      ((univDetCM.compileArrows univStateEquiv)[m]).ValidStep (subCfg k.castSucc) (subCfg k.succ) := by
    intro k
    have hv := hval ⟨e + k.1, by omega⟩
    have hcast : (⟨e + k.1, by omega⟩ : Fin len).castSucc = ⟨e + k.1, by omega⟩ := Fin.ext rfl
    have hsucc : (⟨e + k.1, by omega⟩ : Fin len).succ = ⟨e + (k.1 + 1), by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hcast, hsucc] at hv
    obtain ⟨m, q₁, q₂, hq₁, hq₂, hvm⟩ := (hstep_cases _ _ _ hv).2 (hge_all k.castSucc)
    refine ⟨m, ?_⟩
    have heq1 : (subCfg k.castSucc).1 = q₁ := Fin.ext (by dsimp [subCfg]; omega)
    have heq2 : (subCfg k.succ).1 = q₂ := Fin.ext (by dsimp [subCfg]; omega)
    exact ⟨heq1.trans hvm.1, heq2.trans hvm.2.1, hvm.2.2⟩
  choose subArr hsubVal using hstepSub
  have hsub0 : subCfg 0 = (univStateEquiv (.main .start), liftRegs copies (baseV e)) := by
    have hc := hchain e le_rfl hge_e
    apply Prod.ext
    · rw [univStateEquiv_start]
      apply Fin.ext
      dsimp [subCfg]
      have h1 := congrArg (fun x : Fin (e + fixedNumStates) × (Fin univNumRegs → RegVal) => x.1.1) hc
      dsimp at h1; omega
    · dsimp [subCfg]
      have h2 := congrArg Prod.snd hc
      simpa using h2
  have hsubLast : (subCfg (Fin.last subLen)).1 = univStateEquiv (.main .accept) := by
    apply Fin.ext
    dsimp [subCfg, fixedAccept]
    have hidx : (⟨e + subLen, by omega⟩ : Fin (len + 1)) = Fin.last len := Fin.ext (by dsimp [subLen]; omega)
    rw [hidx, hlast]; dsimp [fixedAccept]; omega
  obtain ⟨vEnd, hvEndA, hReach⟩ := univDetCM_eval_reaches e a (D (decodeSeq a)) (hEval a)
  have hEndHalt : univDetCM.prog (if D (decodeSeq a) then .main .accept else .main .reject) = .halt := by
    cases D (decodeSeq a) <;> rfl
  obtain ⟨hTgtEq, hCfgEnd⟩ := univDetCM.reaches_sound univStateEquiv copies hReach hEndHalt rfl
    hsubVal hsub0 hsubLast
  have hDtrue : D (decodeSeq a) = true := by
    cases hD : D (decodeSeq a)
    · simp [hD] at hTgtEq
    · rfl
  refine ⟨hDtrue, ?_⟩
  have hidx : (⟨e + subLen, by omega⟩ : Fin (len + 1)) = Fin.last len := Fin.ext (by dsimp [subLen]; omega)
  have h2 := congrArg Prod.snd hCfgEnd
  dsimp [subCfg] at h2
  rw [hidx] at h2
  change (cfg (Fin.last len)).2 rA = RegVal.ray (copies rA) a
  rw [h2]
  simp [liftRegs, hvEndA]

end UnivSimulator

/-! ### Main Theorems: `univTreeMachine_spec`, `primrec_univTreeMachine_raw`, and Corollary -/

/-- **Main Specification**: If `e` is a `Nat.Partrec.Code` index deciding `D ∘ decodeSeq`,
    then `univTreeMachine e = sub.wrap` for a `TreeSubroutine D`. -/
theorem univTreeMachine_spec (e : ℕ) (D : List ℕ → Bool)
    (hEval : ∀ a : ℕ, (Nat.Partrec.Code.ofNatCode e).eval a =
      Part.some (if D (decodeSeq a) then 1 else 0)) :
    ∃ sub : TreeSubroutine D, univTreeMachine e = sub.wrap := by
  let sub : TreeSubroutine D :=
    { numRegs := univNumRegs
      hRegs := by decide
      numStates := e + fixedNumStates
      start := ⟨0, by have := fixedNumStates_pos; omega⟩
      accept := ⟨e + fixedAccept.1, by omega⟩
      hStartNeAccept := by
        intro h
        have h1 := congrArg Fin.val h; dsimp at h1
        have h2 : fixedAccept.1 ≠ 0 := fun hz => fixedAccept_ne_zero (Fin.ext hz)
        omega
      arrows := univSubArrows e
      no_out_accept := univSubArrows_no_out_accept e
      det := univSubArrows_det e
      sound := univSubArrows_sound e D hEval
      complete := fun a hD => univSubArrows_complete e a D (hEval a) hD }
  exact ⟨sub, rfl⟩

/-- `e ↦ (univTreeMachine e).toRaw` is primitive recursive. -/
theorem primrec_univTreeMachine_raw :
    Primrec (fun e : ℕ => (univTreeMachine e).toRaw) := by
  let C : ℕ := univNumRegs + 17
  let baseRaw : ℕ → List (ℕ × ℕ × ℕ × ℕ) := fun e =>
    [ (C + (e + fixedAccept.1), 0, 3, 0),
      (C + (e + fixedAccept.1), 0, 3, 0),
      (univNumRegs + 4, univNumRegs + 5, 3, 0),
      (univNumRegs + 4, univNumRegs + 4, 0, 1),
      (0, 1, 3, 0),
      (univNumRegs + 0, univNumRegs + 1, 1, 0),
      (univNumRegs + 1, univNumRegs + 0, 0, 1),
      (univNumRegs + 0, univNumRegs + 2, 2, 0),
      (univNumRegs + 2, univNumRegs + 3, 1, 1),
      (univNumRegs + 3, univNumRegs + 2, 0, 0),
      (univNumRegs + 2, univNumRegs + 4, 2, 1),
      (univNumRegs + 5, univNumRegs + 6, 1, 0),
      (univNumRegs + 6, univNumRegs + 7, 0, 2),
      (univNumRegs + 7, univNumRegs + 5, 0, 2),
      (univNumRegs + 5, univNumRegs + 8, 2, 0),
      (univNumRegs + 8, univNumRegs + 9, 0, 2),
      (univNumRegs + 9, univNumRegs + 10, 1, 2),
      (univNumRegs + 10, univNumRegs + 9, 0, 0),
      (univNumRegs + 9, univNumRegs + 11, 2, 2),
      (univNumRegs + 11, univNumRegs + 12, 1, 1),
      (univNumRegs + 11, C + 0, 2, 1),
      (univNumRegs + 12, univNumRegs + 13, 1, 0),
      (univNumRegs + 13, univNumRegs + 14, 0, 2),
      (univNumRegs + 14, univNumRegs + 12, 0, 2),
      (univNumRegs + 12, univNumRegs + 15, 2, 0),
      (univNumRegs + 15, univNumRegs + 16, 1, 2),
      (univNumRegs + 16, univNumRegs + 15, 0, 0),
      (univNumRegs + 15, univNumRegs + 11, 2, 2) ]
  let clearRaw : List (ℕ × ℕ × ℕ × ℕ) :=
    (List.finRange (univNumRegs - 1)).flatMap fun i =>
      let r : ℕ := i.1 + 1
      let nxt : ℕ := if r + 1 < univNumRegs then r + 1 else univNumRegs + 0
      [(r, r, 1, r), (r, nxt, 2, r)]
  let fixedRaw : List (ℕ × ℕ × ℕ × ℕ) :=
    fixedArrows.map fun a => (a.src.1, a.dst.1, a.op.toRaw.1, a.op.toRaw.2)
  let rawFn : ℕ → ℕ × ℕ × List (ℕ × ℕ × ℕ × ℕ) := fun e =>
    (C + (e + fixedNumStates), univNumRegs,
      baseRaw e ++ clearRaw ++
        ((List.range e).map fun i => (C + i, C + (i + 1), 0, rE.1)) ++
        (fixedRaw.map fun t => (C + (e + t.1), C + (e + t.2.1), t.2.2.1, t.2.2.2)))
  have hEq : (fun e : ℕ => (univTreeMachine e).toRaw) = rawFn := by
    funext e
    dsimp only [CounterMachine.toRaw, univTreeMachine, rawFn]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    dsimp only
    unfold univSubArrows
    simp only [List.map_append, List.append_assoc]
    refine congrArg₂ (· ++ ·) (by simp [baseRaw, RegOp.toRaw, C]) ?_
    refine congrArg₂ (· ++ ·) ?_ (congrArg₂ (· ++ ·) ?_ ?_)
    · simp only [clearRaw, List.map_flatMap]
      congr 1; funext i
      split_ifs <;> simp [RegOp.toRaw]
    · simp only [List.map_map]
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        simp [RegOp.toRaw, C]
    · simp only [fixedRaw, List.map_map]
      apply List.map_congr_left
      intro a _
      simp [C]
  rw [hEq]
  have hStates : Primrec (fun e : ℕ => C + (e + fixedNumStates)) :=
    Primrec.nat_add.comp (Primrec.const C) (Primrec.nat_add.comp Primrec.id (Primrec.const fixedNumStates))
  have hAcc : Primrec (fun e : ℕ => C + (e + fixedAccept.1)) :=
    Primrec.nat_add.comp (Primrec.const C) (Primrec.nat_add.comp Primrec.id (Primrec.const fixedAccept.1))
  have hAccArrow : Primrec (fun e : ℕ => (C + (e + fixedAccept.1), 0, 3, 0)) :=
    hAcc.pair (Primrec.const (0, 3, 0))
  have hBase : Primrec baseRaw := by
    let tail26 : List (ℕ × ℕ × ℕ × ℕ) :=
      [ (univNumRegs + 4, univNumRegs + 5, 3, 0),
        (univNumRegs + 4, univNumRegs + 4, 0, 1),
        (0, 1, 3, 0),
        (univNumRegs + 0, univNumRegs + 1, 1, 0),
        (univNumRegs + 1, univNumRegs + 0, 0, 1),
        (univNumRegs + 0, univNumRegs + 2, 2, 0),
        (univNumRegs + 2, univNumRegs + 3, 1, 1),
        (univNumRegs + 3, univNumRegs + 2, 0, 0),
        (univNumRegs + 2, univNumRegs + 4, 2, 1),
        (univNumRegs + 5, univNumRegs + 6, 1, 0),
        (univNumRegs + 6, univNumRegs + 7, 0, 2),
        (univNumRegs + 7, univNumRegs + 5, 0, 2),
        (univNumRegs + 5, univNumRegs + 8, 2, 0),
        (univNumRegs + 8, univNumRegs + 9, 0, 2),
        (univNumRegs + 9, univNumRegs + 10, 1, 2),
        (univNumRegs + 10, univNumRegs + 9, 0, 0),
        (univNumRegs + 9, univNumRegs + 11, 2, 2),
        (univNumRegs + 11, univNumRegs + 12, 1, 1),
        (univNumRegs + 11, C + 0, 2, 1),
        (univNumRegs + 12, univNumRegs + 13, 1, 0),
        (univNumRegs + 13, univNumRegs + 14, 0, 2),
        (univNumRegs + 14, univNumRegs + 12, 0, 2),
        (univNumRegs + 12, univNumRegs + 15, 2, 0),
        (univNumRegs + 15, univNumRegs + 16, 1, 2),
        (univNumRegs + 16, univNumRegs + 15, 0, 0),
        (univNumRegs + 15, univNumRegs + 11, 2, 2) ]
    have hb : baseRaw = fun e => (C + (e + fixedAccept.1), 0, 3, 0) ::
        (C + (e + fixedAccept.1), 0, 3, 0) :: tail26 := rfl
    rw [hb]
    exact Primrec.list_cons.comp hAccArrow (Primrec.list_cons.comp hAccArrow (Primrec.const tail26))
  have hChain : Primrec (fun e : ℕ => (List.range e).map fun i => (C + i, C + (i + 1), 0, rE.1)) := by
    refine Primrec.list_map Primrec.list_range ?_
    exact (Primrec.nat_add.comp (Primrec.const C) Primrec.snd).pair
      ((Primrec.nat_add.comp (Primrec.const C) (Primrec.succ.comp Primrec.snd)).pair
        (Primrec.const (0, rE.1)))
  have hShift : Primrec (fun e : ℕ => fixedRaw.map fun t => (C + (e + t.1), C + (e + t.2.1), t.2.2.1, t.2.2.2)) := by
    refine Primrec.list_map (Primrec.const fixedRaw) ?_
    exact (Primrec.nat_add.comp (Primrec.const C)
        (Primrec.nat_add.comp Primrec.fst (Primrec.fst.comp Primrec.snd))).pair
      ((Primrec.nat_add.comp (Primrec.const C)
          (Primrec.nat_add.comp Primrec.fst (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))).pair
        ((Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).pair
          (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))))
  have hArrows : Primrec (fun e : ℕ =>
      baseRaw e ++ clearRaw ++
        ((List.range e).map fun i => (C + i, C + (i + 1), 0, rE.1)) ++
        (fixedRaw.map fun t => (C + (e + t.1), C + (e + t.2.1), t.2.2.1, t.2.2.2))) :=
    Primrec.list_append.comp
      (Primrec.list_append.comp
        (Primrec.list_append.comp hBase (Primrec.const clearRaw))
        hChain)
      hShift
  exact hStates.pair ((Primrec.const univNumRegs).pair hArrows)

/-! ### Primitivity of `decodeSeq` and Corollary for Computable Trees -/

lemma primrec_stripTwos : Primrec stripTwos := by
  let step : Unit → List (ℕ × ℕ) → Option (ℕ × ℕ) := fun _ ih =>
    let n := ih.length
    if n = 0 then some (0, 0)
    else if n % 2 = 0 then
      (ih[n / 2]?).map fun p => (p.1, p.2 + 1)
    else
      some (n / 2, 0)
  have hstep : Primrec₂ step := by
    have hlen : Primrec (fun x : Unit × List (ℕ × ℕ) => x.2.length) :=
      Primrec.list_length.comp Primrec.snd
    have hhalf : Primrec (fun x : Unit × List (ℕ × ℕ) => x.2.length / 2) :=
      Primrec.nat_div.comp hlen (Primrec.const 2)
    have hget : Primrec (fun x : Unit × List (ℕ × ℕ) => x.2[x.2.length / 2]?) :=
      Primrec.list_getElem?.comp Primrec.snd hhalf
    have hmap : Primrec (fun x : Unit × List (ℕ × ℕ) =>
        (x.2[x.2.length / 2]?).map fun p => (p.1, p.2 + 1)) :=
      Primrec.option_map hget
        ((Primrec.fst.comp Primrec.snd).pair (Primrec.succ.comp (Primrec.snd.comp Primrec.snd)))
    have hodd : Primrec (fun x : Unit × List (ℕ × ℕ) => some (x.2.length / 2, 0)) :=
      Primrec.option_some.comp (hhalf.pair (Primrec.const 0))
    have hevenCond : PrimrecPred (fun x : Unit × List (ℕ × ℕ) => x.2.length % 2 = 0) :=
      Primrec.eq.comp (Primrec.nat_mod.comp hlen (Primrec.const 2)) (Primrec.const 0)
    have hzeroCond : PrimrecPred (fun x : Unit × List (ℕ × ℕ) => x.2.length = 0) :=
      Primrec.eq.comp hlen (Primrec.const 0)
    exact Primrec.ite hzeroCond (Primrec.const (some (0, 0)))
      (Primrec.ite hevenCond hmap hodd)
  have hrec := Primrec.nat_strong_rec (fun (_ : Unit) n => stripTwos n) hstep fun _ n => by
    cases n with
    | zero => simp [step, stripTwos]
    | succ m =>
      have hne : m + 1 ≠ 0 := by omega
      simp only [step, List.length_map, List.length_range, hne, ↓reduceIte]
      by_cases hev : (m + 1) % 2 = 0
      · have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (by omega) (by omega)
        simp only [hev, ↓reduceIte, List.getElem?_map, List.getElem?_range hlt, Option.map_some]
        conv_rhs => unfold stripTwos
        simp [hev]
      · simp only [hev, ↓reduceIte]
        conv_rhs => unfold stripTwos
        simp [hev]
  exact hrec.comp (Primrec.const ()) Primrec.id

lemma primrec_decodeSeq : Primrec decodeSeq := by
  let step : Unit → List (List ℕ) → Option (List ℕ) := fun _ ih =>
    let n := ih.length
    if n = 0 then some []
    else
      let p := stripTwos n
      (ih[p.1]?).map fun l => l ++ [p.2]
  have hstep : Primrec₂ step := by
    have hlen : Primrec (fun x : Unit × List (List ℕ) => x.2.length) :=
      Primrec.list_length.comp Primrec.snd
    have hst : Primrec (fun x : Unit × List (List ℕ) => stripTwos x.2.length) :=
      primrec_stripTwos.comp hlen
    have hget : Primrec (fun x : Unit × List (List ℕ) => x.2[(stripTwos x.2.length).1]?) :=
      Primrec.list_getElem?.comp Primrec.snd (Primrec.fst.comp hst)
    have hmap : Primrec (fun x : Unit × List (List ℕ) =>
        (x.2[(stripTwos x.2.length).1]?).map fun l => l ++ [(stripTwos x.2.length).2]) :=
      Primrec.option_map hget
        (Primrec.list_concat.comp Primrec.snd (Primrec.snd.comp (hst.comp Primrec.fst)))
    have hzeroCond : PrimrecPred (fun x : Unit × List (List ℕ) => x.2.length = 0) :=
      Primrec.eq.comp hlen (Primrec.const 0)
    exact Primrec.ite hzeroCond (Primrec.const (some [])) hmap
  have hrec := Primrec.nat_strong_rec (fun (_ : Unit) n => decodeSeq n) hstep fun _ n => by
    cases n with
    | zero => simp [step, decodeSeq]
    | succ m =>
      have hne : m + 1 ≠ 0 := by omega
      have hlt : (stripTwos (m + 1)).1 < m + 1 := stripTwos_fst_lt (m + 1) (by omega)
      simp only [step, List.length_map, List.length_range, hne, ↓reduceIte,
        List.getElem?_map, List.getElem?_range hlt, Option.map_some]
      conv_rhs => unfold decodeSeq
  exact hrec.comp (Primrec.const ()) Primrec.id

/-- **Corollary**: Every computable tree `D : List ℕ → Bool` is realized by `univTreeMachine e`
    for some index `e : ℕ`. -/
theorem exists_univTreeMachine_of_computable (D : List ℕ → Bool) (hD : Computable D) :
    ∃ e : ℕ, ∃ sub : TreeSubroutine D, univTreeMachine e = sub.wrap := by
  let f : ℕ → ℕ := fun a => if D (decodeSeq a) then 1 else 0
  have hf : Computable f := by
    have hDd : Computable (fun a => D (decodeSeq a)) := hD.comp primrec_decodeSeq.to_comp
    have hcond : Computable (fun a => cond (D (decodeSeq a)) 1 0) :=
      Computable.cond hDd (Computable.const 1) (Computable.const 0)
    exact hcond.of_eq fun a => by dsimp [f]; cases D (decodeSeq a) <;> rfl
  have hpart : Nat.Partrec (fun a => Part.some (f a)) := by
    exact Partrec.nat_iff.mp hf
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp hpart
  let e : ℕ := c.encodeCode
  have hEval : ∀ a : ℕ, (Nat.Partrec.Code.ofNatCode e).eval a =
      Part.some (if D (decodeSeq a) then 1 else 0) := by
    intro a
    have hof : Nat.Partrec.Code.ofNatCode e = c := by
      change Denumerable.ofNat Nat.Partrec.Code (Encodable.encode c) = c
      exact Denumerable.ofNat_encode c
    rw [hof, hc]
  exact ⟨e, univTreeMachine_spec e D hEval⟩

end CFree
