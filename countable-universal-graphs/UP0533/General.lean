module

public import UP0533.Translation
public import CFree.Section7

@[expose] public section


/-!
# Finite sets of forbidden graphs on arbitrary vertex types

Finite constraints use the finite-diagram criterion. When a forbidden
graph is countably infinite, the test is Gu's labelled-graph criterion.
Uncountable constraints cannot occur in a countable graph. We treat both
conventions for the word "countable".
-/

namespace UP0533
open SimpleGraph CFree
universe u

abbrev Forbidden := Σ W : Type u, SimpleGraph W

def AvoidSet (S : Finset Forbidden.{u}) {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ F ∈ S, ¬ Nonempty (F.2.Copy G)

def UniversalFor (S : Finset Forbidden.{u}) : Prop :=
  ∃ (V : Type) (U : SimpleGraph V), Countable V ∧ AvoidSet S U ∧
    ∀ (W : Type) [Countable W] (G : SimpleGraph W), AvoidSet S G → Nonempty (G ↪g U)

def InfiniteUniversalFor (S : Finset Forbidden.{u}) : Prop :=
  ∃ (V : Type) (U : SimpleGraph V), Countable V ∧ Infinite V ∧ AvoidSet S U ∧
    ∀ (W : Type) [Countable W] [Infinite W] (G : SimpleGraph W),
      AvoidSet S G → Nonempty (G ↪g U)

theorem avoid_set_iff (S : Finset Forbidden.{u}) {V : Type} (G : SimpleGraph V) :
    AvoidSet S G ↔ AvoidsGen S.toList G := by
  simp only [AvoidSet, AvoidsGen, Finset.mem_toList, SimpleGraph.Free,
    SimpleGraph.IsContained]

theorem set_iff (S : Finset Forbidden.{u}) :
    UniversalFor S ↔ HasStrongUniversalGen S.toList := by
  simp only [UniversalFor, HasStrongUniversalGen, avoid_set_iff]

theorem set_inf_iff (S : Finset Forbidden.{u}) :
    InfiniteUniversalFor S ↔ HasInfStrongUniversalGen S.toList := by
  simp only [InfiniteUniversalFor, HasInfStrongUniversalGen, avoid_set_iff]

def MixedTest (C : Family) (I : List (SimpleGraph ℕ)) : Prop :=
  (I = [] ∧ Passes C) ∨ (I ≠ [] ∧ Theorem3Criterion C I)

def InfiniteTest (C : Family) (I : List (SimpleGraph ℕ)) : Prop :=
  (∀ F ∈ C, F.HasEdge) ∧ (∀ F ∈ I, ∃ u v, F.Adj u v) ∧
  ((I = [] ∧ Passes (C.map stripIsolated)) ∨ (I ≠ [] ∧ Theorem3InfCriterion C I))

theorem mixed_iff (C : Family) (I : List (SimpleGraph ℕ)) :
    HasStrongUniversalGen (finInfToGen C I) ↔ MixedTest C I := by
  by_cases e : I = []
  · subst I
    have h : HasStrongUniversalGen (finInfToGen C []) ↔ HasStrongUniversal C := by
      simp only [HasStrongUniversalGen, HasStrongUniversal, IsStrongUniversal,
        avoidsGen_finInfToGen_iff,List.not_mem_nil,false_implies,implies_true,and_true]
    simpa [MixedTest] using h.trans (criterion_iff C)
  · simpa [MixedTest, e] using theorem3_infinite_forbidden C I e

theorem infinite_iff (C : Family) (I : List (SimpleGraph ℕ)) :
    HasInfStrongUniversalGen (finInfToGen C I) ↔ InfiniteTest C I := by
  have edges (h : HasInfStrongUniversalGen (finInfToGen C I)) :
      (∀ F ∈ C, F.HasEdge) ∧ (∀ F ∈ I, ∃ u v, F.Adj u v) := by
    constructor
    · intro F hF
      by_contra hn
      apply (section7_edgeless_gen (C := finInfToGen C I) ?_).2 h
      exact ⟨⟨Fin F.n,F.toSimpleGraph⟩,
        List.mem_append_left _ (List.mem_map.mpr ⟨F,hF,rfl⟩),
        inferInstance,fun i j he => hn ⟨i,j,he⟩⟩
    · intro F hF
      by_contra hn
      apply (section7_edgeless_gen (C := finInfToGen C I) ?_).2 h
      exact ⟨⟨ℕ,F⟩,List.mem_append_right _ (List.mem_map.mpr ⟨F,hF,rfl⟩),
        inferInstance,fun i j he => hn ⟨i,j,he⟩⟩
  have aux (cf : ∀ F ∈ C, F.HasEdge) (ci : ∀ F ∈ I, ∃ u v, F.Adj u v) :
      HasInfStrongUniversalGen (finInfToGen C I) ↔
      ((I = [] ∧ Passes (C.map stripIsolated)) ∨
        (I ≠ [] ∧ Theorem3InfCriterion C I)) := by
    by_cases e : I = []
    · subst I
      have h : HasInfStrongUniversalGen (finInfToGen C []) ↔ HasInfStrongUniversal C := by
        simp only [HasInfStrongUniversalGen, HasInfStrongUniversal,
          avoidsGen_finInfToGen_iff,List.not_mem_nil,false_implies,implies_true,and_true]
      simpa using h.trans ((section7_finite_stripIsolated cf).1.trans (criterion_iff _))
    · simpa [e] using section7_infinite_forbidden C I e cf ci
  exact ⟨fun h => ⟨(edges h).1,(edges h).2,(aux (edges h).1 (edges h).2).mp h⟩,
    fun h => (aux h.1 h.2.1).mpr h.2.2⟩

/-- A single choice of presentation works for all three statements.
Uncountable members have no effect, and both tests are independent
of a choice of universal host. -/
theorem arbitrary_families (S : Finset Forbidden.{u}) :
    ∃ (C : Family) (I : List (SimpleGraph ℕ)),
      (∀ (V : Type) [Countable V] (G : SimpleGraph V),
        AvoidSet S G ↔ AvoidsFin C G ∧ ∀ F ∈ I, F.Free G) ∧
      (I ≠ [] ↔ ∃ F ∈ S, Countable F.1 ∧ Infinite F.1) ∧
      (UniversalFor S ↔ MixedTest C I) ∧
      (InfiniteUniversalFor S ↔ InfiniteTest C I) := by
  obtain ⟨C,I,e,hi⟩ := exists_finInf_decomposition.{u,0} S.toList
  refine ⟨C,I,fun V _ G => (avoid_set_iff S G).trans
    ((e V G).trans (avoidsGen_finInfToGen_iff C I G)), ?_, ?_, ?_⟩
  · simpa only [Finset.mem_toList] using hi
  · exact (set_iff S).trans ((hasStrongUniversalGen_congr e).trans (mixed_iff C I))
  · exact (set_inf_iff S).trans ((hasInfStrongUniversalGen_congr e).trans (infinite_iff C I))

/-- The finite-constraint statement with no connectedness or nonemptiness hypothesis. -/
theorem finite_families (S : Finset Forbidden.{u}) (hf : ∀ F ∈ S, Finite F.1) :
    ∃ C : Family,
      (∀ (V : Type) [Countable V] (G : SimpleGraph V), AvoidSet S G ↔ AvoidsFin C G) ∧
      (UniversalFor S ↔ Passes C) ∧
      (InfiniteUniversalFor S ↔ (∀ F ∈ C, F.HasEdge) ∧ Passes (C.map stripIsolated)) := by
  obtain ⟨C,I,h,hi,hU,hV⟩ := arbitrary_families S
  have e : I = [] := by
    by_contra hn
    obtain ⟨F,hF,_,inf⟩ := hi.mp hn
    exact inf.not_finite (hf F hF)
  subst I
  refine ⟨C, ?_, ?_, ?_⟩
  · simpa using h
  · simpa [MixedTest] using hU
  · simpa [InfiniteTest] using hV

end UP0533
