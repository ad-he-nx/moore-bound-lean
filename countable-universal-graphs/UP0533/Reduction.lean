module
-- Adapted from Qiyuan (Alex) Gu’s CFree for Lean 4.35.0. See NOTICE.md and licenses/Apache-2.0.txt.

public import UP0533.Connected
public import UP0533.Quotients
public import UP0533.Machines
public import CFree.Section7

@[expose] public section


/-!
# Uniform reduction with a prescribed clique

The program construction is adapted from Q. Gu's CFree.theorem2_uniform
(Apache-2.0). We specialize at n+s, subtract s during evaluation, and use
the resulting lower bound on program size to force a clique of order s.
-/

namespace UP0533
open CFree Nat.Partrec UP0533.Machines

theorem const_bound (n : ℕ) : n ≤ Encodable.encode (Code.const n) := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [Code.const]
    exact Nat.lt_of_le_of_lt ih (Code.encode_lt_comp _ _).2

theorem curry_bound (c : Code) (n s : ℕ) :
    s ≤ Encodable.encode (c.curry (n+s)) := by
  have h := const_bound (n+s)
  have p := (Code.encode_lt_pair (Code.const (n+s)) Code.id).1
  have q := (Code.encode_lt_comp c (Code.pair (Code.const (n+s)) Code.id)).2
  unfold Code.curry
  omega

/-- All instances have the requested geometry, including the negative instances. -/
def Promise (s : ℕ) (C : Family) : Prop := ∀ F ∈ C, Restricted s F

theorem Promise.connected {s : ℕ} {C : Family} (h : Promise s C) : ConnectedList C :=
  fun F hF => (h F hF).1

theorem Promise.edge {s : ℕ} {C : Family} (h : Promise s C) :
    ∀ F ∈ C, F.Connected ∧ F.HasEdge :=
  fun F hF => ⟨(h F hF).1,(h F hF).2.1⟩

theorem padded_reduction (s : ℕ) (T : ℕ → List ℕ → Bool)
    (hT : Computable fun p : ℕ × List ℕ => T p.1 p.2)
    (hTree : ∀ n, IsNatTree fun t => T n t = true) :
    ∃ f : ℕ → Family, Primrec f ∧ ∀ n, Promise s (f n) ∧
      (IsWellFoundedTree (fun t => T n t = true) ↔ HasStrongUniversal (f n)) ∧
      (HasBranch (fun t => T n t = true) → ¬ HasWeakUniversal (f n)) := by
  let g : ℕ → ℕ := fun p => if T (p.unpair.1 - s) (decodeSeq p.unpair.2) then 1 else 0
  have hg : Computable g := by
    have h1 : Computable fun p : ℕ => T (p.unpair.1 - s) (decodeSeq p.unpair.2) :=
      hT.comp ((Primrec.nat_sub.to_comp.comp (Computable.fst.comp Computable.unpair)
        (Computable.const s)).pair (primrec_decodeSeq.to_comp.comp
          (Computable.snd.comp Computable.unpair)))
    exact (Computable.cond h1 (Computable.const 1) (Computable.const 0)).of_eq fun p => by
      dsimp only [g]; cases T (p.unpair.1 - s) (decodeSeq p.unpair.2) <;> rfl
  obtain ⟨c, hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp hg)
  let code : ℕ → ℕ := fun n => Encodable.encode (Code.curry c (n+s))
  have hcode : Primrec code :=
    Primrec.encode.comp (Code.primrec₂_curry.comp (Primrec.const c)
      (Primrec.nat_add.comp Primrec.id (Primrec.const s)))
  refine ⟨fun n => treeForbidden (code n), primrec_treeForbidden.comp hcode, fun n => ?_⟩
  have hev (a : ℕ) : (Code.ofNatCode (code n)).eval a =
      Part.some (if T n (decodeSeq a) then 1 else 0) := by
    have hof : Code.ofNatCode (code n) = Code.curry c (n+s) := by
      change Denumerable.ofNat Code (Encodable.encode (Code.curry c (n+s))) = Code.curry c (n+s)
      exact Denumerable.ofNat_encode _
    rw [hof, Code.eval_curry, hc]
    change Part.some (g (Nat.pair (n+s) a)) = _
    simp only [g, Nat.unpair_pair, Nat.add_sub_cancel]
  have hsize : s ≤ cliqueSize (univTreeMachine (code n)) :=
    (curry_bound c n s).trans (Geometry.code_le_clique (code n))
  exact ⟨Geometry.machine_bounds _ hsize, (theorem2_of_code (code n) (hTree n) hev).2⟩

/-- A single reduction controls the diagram obstruction, the minimum size
of a covering family, the infinite-only convention and weak universality. -/
theorem gap_reduction (s : ℕ) (A : ℕ → Prop) (hA : IsPi11 A) :
    ∃ f : ℕ → Family, Primrec f ∧ ∀ n, Promise s (f n) ∧
      (A n ↔ HasStrongUniversal (f n)) ∧
      (A n ↔ HasInfStrongUniversal (f n)) ∧
      (A n ↔ Passes (f n)) ∧
      (A n ↔ ¬ FiniteDiagrams.Split (translate (f n))) ∧
      (A n ↔ CountablyCovered (f n)) ∧
      (∀ k : ℕ, 0 < k → (A n ↔ FiniteDiagrams.Thresholds.AtMost (translate (f n)) k)) ∧
      (¬ A n → NeedsContinuum (f n) ∧ ¬ HasWeakUniversal (f n)) := by
  obtain ⟨T, ht, htree, he⟩ := isPi11_iff_computableTree.mp hA
  obtain ⟨f, hf, hall⟩ := padded_reduction s T ht htree
  refine ⟨f, hf, fun n => ?_⟩
  obtain ⟨hp, hy, hn⟩ := hall n
  have hc := hp.connected
  have iffU := (he n).trans hy
  refine ⟨hp, iffU, iffU.trans (section7_connected_iff hp.edge).1.symm,
    iffU.trans (criterion_iff _), iffU.trans (single_iff_no_split hc),
    iffU.trans (single_iff_countably_covered hc),
    fun k hk => iffU.trans (single_iff_bounded hc hk), ?_⟩
  intro h
  exact ⟨gap hc (mt iffU.mpr h), hn (Classical.byContradiction fun nb => h ((he n).mpr nb))⟩

/-- No algorithm is correct even under the geometric promise. -/
theorem undecidable_restricted (s : ℕ) :
    ¬ ∃ d : Family → Bool, Computable d ∧
      ∀ C, Promise s C → (d C = true ↔ HasStrongUniversal C) := by
  rintro ⟨d,hd,h⟩
  obtain ⟨f, hf, hs⟩ := padded_reduction s haltTree computable_haltTree isNatTree_haltTree
  apply ComputablePred.halting_problem 0
  refine ComputablePred.computable_iff.mpr
    ⟨fun c => d (f (Encodable.encode c)), hd.comp (hf.to_comp.comp Computable.encode), ?_⟩
  funext c
  apply propext
  rw [h _ (hs _).1, ← (hs _).2.1, haltTree_wellFounded_iff, Denumerable.ofNat_encode]

end UP0533
