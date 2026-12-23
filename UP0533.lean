module

public import UP0533.Completeness
public import UP0533.General

@[expose] public section


/-!
# On the Existence of Countable Universal Graphs

The statements use ordinary forbidden copies and induced embeddings.
UP0533.finite_families and UP0533.arbitrary_families give the finite-set
formulation on arbitrary vertex types. UP0533.end_to_end combines the
classification, complexity and decision problem for concrete finite inputs.
-/

namespace UP0533

/-- A single statement tying the coded classification to the universal-host
question and to the decision problem under connected geometric restrictions. -/
theorem end_to_end (s : ℕ) :
    (∀ C : Family, CFree.HasStrongUniversal C ↔
      FiniteDiagrams.Abstract.ExistsHost (translate C)) ∧
    (∀ C : Family, CFree.HasStrongUniversal C ↔ Passes C) ∧
    (∀ C : Family, CFree.HasStrongUniversal C ↔
      WellFounded (FiniteDiagrams.TestTree.Before (C.map diagram))) ∧
    (∀ C : Family, CFree.HasStrongUniversal C ↔ DiagramIndex (Encodable.encode C)) ∧
    CFree.IsPi11 DiagramIndex ∧
    (∀ A : ℕ → Prop, CFree.IsPi11 A →
      ∃ f : ℕ → Family, Primrec f ∧ (∀ n, Promise s (f n)) ∧
        (∀ n, A n ↔ DiagramIndex (Encodable.encode (f n))) ∧
        (∀ n, ¬ A n ↔ NeedsContinuum (f n)) ∧
        ManyOneReducible A DiagramIndex) ∧
    ¬ ∃ d : Family → Bool, Computable d ∧
      ∀ C, Promise s C → (d C = true ↔ CFree.HasStrongUniversal C) :=
  ⟨host_iff, criterion_iff, order_iff, fun C => (on_codes C).symm,
    (pi11_complete s).1, (pi11_complete s).2, undecidable_restricted s⟩

end UP0533
