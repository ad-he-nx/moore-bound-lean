module
-- Adapted from Qiyuan (Alex) Gu’s CFree for Lean 4.35.0. See NOTICE.md and licenses/Apache-2.0.txt.

public import CFree.Theorem2.TM2ToCounter
public import CFree.Theorem2.KleenePi11
public import CFree.Theorem2.CliqueEncoding
public import Mathlib.Computability.Halting

@[expose] public section


/-!
# Counter-machine and halting-tree lemmas for the lower bound

Extracted from Q. Gu, CFree/Theorem2.lean (Apache-2.0). The declarations
are moved into UP0533.Machines to make the lower bound independently
checkable without the profile-tree computation for the upper bound.
-/

namespace UP0533.Machines
open CFree Nat.Partrec

lemma rawOfCounterMachine_eq_toRaw (M : CounterMachine) :
    rawOfCounterMachine M = M.toRaw := by
  unfold rawOfCounterMachine CounterMachine.toRaw
  congr 2
  refine List.map_congr_left fun a _ => ?_
  rcases a with ⟨s, d, op⟩
  cases op <;> rfl

/-- The finite list `C_D` of finite connected forbidden graphs built from the code `e` of a
total `0/1`-valued program deciding membership in a tree `D`. -/
noncomputable def treeForbidden (e : ℕ) : List FinGraph := encodeMachine (univTreeMachine e)

theorem primrec_treeForbidden : Primrec treeForbidden := by
  have h : treeForbidden = fun e => encodeRawMachine (univTreeMachine e).toRaw := by
    funext e
    simp only [treeForbidden, encodeMachine, rawOfCounterMachine_eq_toRaw]
  rw [h]
  exact primrec_encodeRawMachine.comp primrec_univTreeMachine_raw

/-- Gu's reduction for a machine with a subroutine deciding membership in a tree. -/
theorem theorem2_of_wrap {D : List ℕ → Bool} (hTree : IsNatTree fun s => D s = true)
    (M : CounterMachine) (sub : TreeSubroutine D) (hM : M = sub.wrap) :
    (∀ F ∈ encodeMachine M, F.Connected ∧ F.HasEdge) ∧
    (IsWellFoundedTree (fun s => D s = true) ↔ HasStrongUniversal (encodeMachine M)) ∧
    (HasBranch (fun s => D s = true) → ¬ HasWeakUniversal (encodeMachine M)) := by
  subst hM
  have hneg : HasBranch (fun s => D s = true) → ¬ HasWeakUniversal (encodeMachine sub.wrap) := by
    intro hb
    obtain ⟨runs, hinj⟩ := wrap_branch_runs hb sub
    exact not_hasWeakUniversal_encodeMachine _ runs hinj
  refine ⟨encodeMachine_connected _, ⟨fun hwf => ?_, fun hU hb => ?_⟩, hneg⟩
  · exact hasStrongUniversal_encodeMachine _ (wrap_infRun_countable hTree hwf sub)
  · exact hneg hb (hasStrongUniversal_imp_weak hU)

/-- Gu's reduction for a program code `e` deciding `D ∘ decodeSeq`. -/
theorem theorem2_of_code (e : ℕ) {D : List ℕ → Bool} (hTree : IsNatTree fun s => D s = true)
    (hEval : ∀ a : ℕ, (Code.ofNatCode e).eval a =
      Part.some (if D (decodeSeq a) then 1 else 0)) :
    (∀ F ∈ treeForbidden e, F.Connected ∧ F.HasEdge) ∧
    (IsWellFoundedTree (fun s => D s = true) ↔ HasStrongUniversal (treeForbidden e)) ∧
    (HasBranch (fun s => D s = true) → ¬ HasWeakUniversal (treeForbidden e)) := by
  obtain ⟨sub, hsub⟩ := univTreeMachine_spec e D hEval
  exact theorem2_of_wrap hTree _ sub hsub

/-- The tree `{[]} ∪ {0^d : program c has not halted on input 0 within d steps}`. -/
def haltTree (c : ℕ) (s : List ℕ) : Bool :=
  s.all (fun x => x == 0) && (Code.evaln s.length (Denumerable.ofNat Code c) 0).isNone

theorem computable_haltTree : Computable fun p : ℕ × List ℕ => haltTree p.1 p.2 := by
  have h1 : Primrec fun p : ℕ × List ℕ => p.2.all (fun x => x == 0) := by
    have h : ∀ l : List ℕ, l.all (fun x => x == 0) =
        l.foldr (fun b s => (b == 0) && s) true := by
      intro l; induction l <;> simp [*]
    simp_rw [h]
    exact Primrec.list_foldr Primrec.snd (Primrec.const true)
      ((Primrec.and.comp (Primrec.beq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 0))
        (Primrec.snd.comp Primrec.snd)).to₂)
  have h2 : Primrec fun p : ℕ × List ℕ =>
      (Code.evaln p.2.length (Denumerable.ofNat Code p.1) 0).isNone :=
    (Primrec.option_casesOn (Code.primrec_evaln.comp
      (Primrec.pair (Primrec.pair (Primrec.list_length.comp Primrec.snd)
        ((Primrec.ofNat Code).comp Primrec.fst)) (Primrec.const 0)))
      (Primrec.const true) (Primrec.const false).to₂).of_eq fun p => by
        cases Code.evaln p.2.length (Denumerable.ofNat Code p.1) 0 <;> rfl
  exact (Primrec.and.comp h1 h2).to_comp

theorem isNatTree_haltTree (c : ℕ) : IsNatTree fun s => haltTree c s = true := by
  intro s t hts hs
  simp only [haltTree, Bool.and_eq_true, List.all_eq_true, Option.isNone_iff_eq_none] at hs ⊢
  refine ⟨fun x hx => hs.1 x (hts.subset hx), ?_⟩
  cases ht : Code.evaln t.length (Denumerable.ofNat Code c) 0 with
  | none => rfl
  | some x =>
    have := Code.evaln_mono (hts.length_le) (show x ∈ Code.evaln t.length _ 0 from ht)
    rw [hs.2] at this
    exact absurd this (by simp)

theorem haltTree_wellFounded_iff (c : ℕ) :
    IsWellFoundedTree (fun s => haltTree c s = true) ↔
      (Code.eval (Denumerable.ofNat Code c) 0).Dom := by
  constructor
  · intro hwf
    by_contra hdom
    refine hwf ⟨fun _ => 0, fun d => ?_⟩
    simp only [haltTree, Bool.and_eq_true, List.all_eq_true, List.mem_ofFn, List.length_ofFn,
      Option.isNone_iff_eq_none]
    refine ⟨?_, ?_⟩
    · rintro x ⟨i, rfl⟩
      rfl
    · cases h : Code.evaln d (Denumerable.ofNat Code c) 0 with
      | none => rfl
      | some x =>
        exact absurd (Part.dom_iff_mem.mpr ⟨x, Code.evaln_sound h⟩) hdom
  · intro hdom ⟨f, hf⟩
    obtain ⟨x, hx⟩ := Part.dom_iff_mem.mp hdom
    obtain ⟨k, hk⟩ := Code.evaln_complete.mp hx
    have := hf k
    simp only [haltTree, Bool.and_eq_true, List.length_ofFn, Option.isNone_iff_eq_none] at this
    rw [show Code.evaln k (Denumerable.ofNat Code c) 0 = some x from hk] at this
    exact absurd this.2 (by simp)

end UP0533.Machines
