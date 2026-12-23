module

public import UP0533.Reduction

@[expose] public section


/-!
# The classification and decision problem for strong universality
-/

namespace UP0533

/-- The diagram criterion and a computable lower bound in the same graph model.
The quantification over k is uniform in the same family of graphs. -/
theorem solution (s : ℕ) :
    (∀ C : Family, CFree.HasStrongUniversal C ↔ Passes C) ∧
    (∀ C : Family, CFree.HasStrongUniversal C ↔
      WellFounded (FiniteDiagrams.TestTree.Before (C.map diagram))) ∧
    (¬ ∃ d : Family → Bool, Computable d ∧
      ∀ C, Promise s C → (d C = true ↔ CFree.HasStrongUniversal C)) ∧
    ∀ A : ℕ → Prop, CFree.IsPi11 A →
      ∃ f : ℕ → Family, Primrec f ∧ ∀ n, Promise s (f n) ∧
        (A n ↔ CFree.HasStrongUniversal (f n)) ∧
        (A n ↔ CountablyCovered (f n)) ∧
        (∀ k : ℕ, 0 < k → (A n ↔ FiniteDiagrams.Thresholds.AtMost (translate (f n)) k)) ∧
        (¬ A n → NeedsContinuum (f n) ∧ ¬ CFree.HasWeakUniversal (f n)) := by
  refine ⟨criterion_iff, order_iff, undecidable_restricted s, fun A hA => ?_⟩
  obtain ⟨f, hf, hall⟩ := gap_reduction s A hA
  refine ⟨f, hf, fun n => ?_⟩
  obtain ⟨hp,hu,_,_,_,hc,hk,hn⟩ := hall n
  exact ⟨hp,hu,hc,hk,hn⟩

/-- Undecidability directly in terms of the two diagram tests. -/
theorem no_diagram_decider (s : ℕ) :
    ¬ ∃ d : Family → Bool, Computable d ∧
      ∀ C, Promise s C → (d C = true ↔ Passes C) := by
  rintro ⟨d,hd,h⟩
  exact undecidable_restricted s ⟨d,hd,fun C hp => (h C hp).trans (criterion_iff C).symm⟩

theorem no_countable_cover_decider (s : ℕ) :
    ¬ ∃ d : Family → Bool, Computable d ∧
      ∀ C, Promise s C → (d C = true ↔ CountablyCovered C) := by
  rintro ⟨d,hd,h⟩
  exact undecidable_restricted s ⟨d,hd,fun C hp =>
    (h C hp).trans (single_iff_countably_covered hp.connected).symm⟩

theorem no_bounded_cover_decider (s k : ℕ) (hk : 0 < k) :
    ¬ ∃ d : Family → Bool, Computable d ∧
      ∀ C, Promise s C → (d C = true ↔ FiniteDiagrams.Thresholds.AtMost (translate C) k) := by
  rintro ⟨d,hd,h⟩
  exact undecidable_restricted s ⟨d,hd,fun C hp =>
    (h C hp).trans (single_iff_bounded hp.connected hk).symm⟩

end UP0533
