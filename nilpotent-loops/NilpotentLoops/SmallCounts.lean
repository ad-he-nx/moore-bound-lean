module

public import NilpotentLoops.Exceptional

/-! Closed counts for the small bases used by the extension catalogues. -/

@[expose] public section

namespace NilpotentLoops

open Loop

theorem single_representative_count {n : Nat} [NeZero n] (r : Representative n)
    (h : ∀ T : nilpotentTables n, Nonempty (Iso r.law T.1.1)) :
    nilpotentClassCount n = 1 := by
  let e : Fin 1 ≃ UnmarkedClasses n :=
    Representative.allClassesEquiv (fun _ => r) (fun T => ⟨0, h T⟩)
      (fun _ _ _ => Subsingleton.elim _ _)
  have hc := Fintype.card_congr e.symm
  simpa [nilpotentClassCount] using hc

theorem orderOne_count : nilpotentClassCount 1 = 1 := by
  apply single_representative_count
    ⟨Fin 1, triv, by simp, inferInstance, ⟨0, fun x y => Subsingleton.elim x y⟩⟩
  intro T
  obtain ⟨e⟩ := T.1.1.card_one_iso (by simp)
  exact ⟨e.symm⟩

theorem orderTwo_count : nilpotentClassCount 2 = 1 := by
  apply single_representative_count
    ⟨_, cyc 2, by simp, inferInstance, cyc_nilpotent 2⟩
  intro T
  obtain ⟨e⟩ := T.1.1.card_two_iso (by simp)
  exact ⟨e.symm⟩

theorem orderThree_count : nilpotentClassCount 3 = 1 := by
  apply single_representative_count
    ⟨_, cyc 3, by simp, inferInstance, cyc_nilpotent 3⟩
  intro T
  obtain ⟨e⟩ := T.1.1.card_three_iso (by simp)
  exact ⟨e.symm⟩

def orderFourRep (i : Fin 2) : Representative 4 :=
  Fin.cases
    ⟨_, cyc 4, by simp, inferInstance, cyc_nilpotent 4⟩
    (fun _ => ⟨_, klein, by simp, inferInstance, klein_nilpotent⟩) i

theorem orderFour_count : nilpotentClassCount 4 = 2 := by
  have complete (T : nilpotentTables 4) :
      ∃ i : Fin 2, Nonempty (Iso (orderFourRep i).law T.1.1) := by
    rcases T.1.1.order_four_iso (by simp) T.2 with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
    · exact ⟨0, ⟨e.symm⟩⟩
    · exact ⟨1, ⟨e.symm⟩⟩
  have distinct (i j : Fin 2)
      (h : Nonempty (Iso (orderFourRep i).law (orderFourRep j).law)) : i = j := by
    fin_cases i <;> fin_cases j
    · rfl
    · exact (no_iso_cyclic4_klein h).elim
    · obtain ⟨e⟩ := h
      exact (no_iso_cyclic4_klein ⟨e.symm⟩).elim
    · rfl
  have hc := Fintype.card_congr
    (Representative.allClassesEquiv orderFourRep complete distinct).symm
  simpa [nilpotentClassCount] using hc

end NilpotentLoops
