module
-- Adapted from Qiyuan (Alex) Gu’s CFree for Lean 4.35.0. See NOTICE.md and licenses/Apache-2.0.txt.

public import UP0533.Core
public import CFree.Theorem1.TreePrimrecC

@[expose] public section


/-!
# Completeness for the finite-diagram test

The effective upper bound uses Gu's computable tree. Only well-foundedness
is transported between trees. There is no identification of tree nodes.
The invalid-code case in the proof of index_isPi11 follows Q. Gu's
CFree.strongUniversalIndex_isPi11 (Apache-2.0).
-/

namespace UP0533
open CFree

theorem computable_tree :
    Primrec (fun p : Family × List ℕ => criterionTree p.1 p.2) ∧
    ∀ C : Family, IsNatTree (fun t => criterionTree C t = true) ∧
      (Passes C ↔ IsWellFoundedTree (fun t => criterionTree C t = true)) :=
  ⟨primrec_criterionTree, fun C => ⟨isNatTree_criterionTree C,
    (criterion_iff C).symm.trans (theorem1_wellFoundedTree C)⟩⟩

/-- Invalid graph codes are rejected. -/
def DiagramIndex (n : ℕ) : Prop :=
  ∃ C : Family, Encodable.decode n = some C ∧ Passes C

theorem on_codes (C : Family) : DiagramIndex (Encodable.encode C) ↔ HasStrongUniversal C := by
  unfold DiagramIndex
  simp only [Encodable.encodek, Option.some.injEq, exists_eq_left' ]
  exact (criterion_iff C).symm

theorem index_isPi11 : IsPi11 DiagramIndex := by
  let T : ℕ → List ℕ → Bool := fun n s =>
    Option.casesOn (motive := fun _ => Bool) (Encodable.decode (α := List FinGraph) n) true
      (fun C => criterionTree C s)
  have hT : Computable fun p : ℕ × List ℕ => T p.1 p.2 :=
    Computable.option_casesOn (Computable.decode.comp Computable.fst) (Computable.const true)
      ((computable_criterionTree.comp
        (Computable.snd.pair (Computable.snd.comp Computable.fst))).to₂)
  refine isPi11_iff_computableTree.mpr ⟨T, hT, fun n => ?_, fun n => ?_⟩
  · rcases h : (Encodable.decode n : Option (List FinGraph)) with _ | C
    · intro s t _ _
      simp only [T, h]
    · intro s t hts hs
      simp only [T, h] at hs ⊢
      exact isNatTree_criterionTree C s t hts hs
  · rcases h : (Encodable.decode n : Option (List FinGraph)) with _ | C
    · have hT' : (fun s => T n s = true) = fun _ => True := by
        funext s; simp only [T, h]
      rw [hT']
      constructor
      · rintro ⟨C, hC, _⟩
        rw [h] at hC
        exact absurd hC (by simp)
      · intro hwf
        exact absurd ⟨fun _ => 0, fun _ => trivial⟩ hwf
    · have hT' : (fun s => T n s = true) = fun s => criterionTree C s = true := by
        funext s; simp only [T, h]
      rw [hT', ← (computable_tree.2 C).2]
      constructor
      · rintro ⟨C', hC', hU⟩
        rw [h] at hC'
        cases hC'
        exact hU
      · intro hU
        exact ⟨C, h, hU⟩

/-- A positive answer and a continuum minimum exclude each other. -/
theorem continuum_iff {C : Family} (hc : ConnectedList C) :
    NeedsContinuum C ↔ ¬ HasStrongUniversal C := by
  refine ⟨fun h hu => ?_, gap hc⟩
  obtain ⟨ι, U, c, cov, inj⟩ := (single_iff_countably_covered hc).mp hu
  obtain ⟨g, ig⟩ := h.2 ι U cov
  exact FiniteDiagrams.cantor (c ∘ g) fun _ _ he => ig (inj he)

/-- The upper bound is for the full index set. The lower bound always
lands in the promised input class, for any fixed clique order. -/
theorem pi11_complete (s : ℕ) :
    IsPi11 DiagramIndex ∧
    ∀ A : ℕ → Prop, IsPi11 A →
      ∃ f : ℕ → Family, Primrec f ∧ (∀ n, Promise s (f n)) ∧
        (∀ n, A n ↔ DiagramIndex (Encodable.encode (f n))) ∧
        (∀ n, ¬ A n ↔ NeedsContinuum (f n)) ∧
        ManyOneReducible A DiagramIndex := by
  refine ⟨index_isPi11, fun A hA => ?_⟩
  obtain ⟨f, hf, hall⟩ := gap_reduction s A hA
  have he (n : ℕ) : A n ↔ DiagramIndex (Encodable.encode (f n)) :=
    (hall n).2.1.trans (on_codes _).symm
  exact ⟨f, hf, fun n => (hall n).1, he, fun n =>
    (not_congr (hall n).2.1).trans (continuum_iff (hall n).1.connected).symm,
    ⟨fun n => Encodable.encode (f n), Computable.encode.comp hf.to_comp, he⟩⟩

end UP0533
