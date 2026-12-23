module

public import CFree.Defs
public import Thresholds

@[expose] public section


/-!
# Translating finite forbidden graphs

The input consists of Boolean adjacency matrices on finite ordinals. The
translation writes both orientations of each edge in a finite diagram.
All three equivalences below allow empty vertex types. In particular no
existence of a distinguished vertex is needed to translate a forbidden copy.
-/

namespace UP0533
open SimpleGraph FiniteDiagrams.Abstract

abbrev Family := List CFree.FinGraph

/-- A concrete input to the finite-diagram tests, with no labels. -/
def diagram (F : CFree.FinGraph) : FiniteDiagrams.Raw where
  vs := List.range F.n
  arcs := (List.finRange F.n).flatMap fun i =>
    ((List.finRange F.n).filter (F.adj i)).map fun j => (i.val, j.val)

def translate (C : Family) := FiniteDiagrams.Raw.constraints (C.map diagram)

theorem arcs_iff (F : CFree.FinGraph) (i j : Fin F.n) :
    (i.val, j.val) ∈ (diagram F).arcs ↔ F.toSimpleGraph.Adj i j := by
  constructor
  · intro h
    obtain ⟨x, _, hm⟩ := List.mem_flatMap.mp h
    obtain ⟨y, hy, e⟩ := List.mem_map.mp hm
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    obtain rfl := Fin.ext e₁
    obtain rfl := Fin.ext e₂
    exact (List.mem_filter.mp hy).2
  · intro h
    exact List.mem_flatMap.mpr ⟨i, by simp,
      List.mem_map.mpr ⟨j, List.mem_filter.mpr ⟨by simp, h⟩, rfl⟩⟩

theorem edge_iff (F : CFree.FinGraph) (i j : Fin F.n) :
    (diagram F).graph.E i.val j.val ↔ F.toSimpleGraph.Adj i j := by
  rw [FiniteDiagrams.Raw.edges, arcs_iff, arcs_iff]
  constructor
  · rintro ⟨_, _, _, h | h⟩
    · exact h
    · exact h.symm
  · intro h
    exact ⟨List.mem_range.mpr i.isLt, List.mem_range.mpr j.isLt,
      fun e => h.ne (Fin.ext e), .inl h⟩

variable {α β : Type}

def simple (G : SimpleGraph α) : Simple α where
  Adj := G.Adj
  sym := fun h => h.symm
  loop := fun _ h => h.ne rfl

def graph (A : Simple α) : SimpleGraph α where
  Adj := A.Adj
  symm := ⟨fun _ _ h => A.sym h⟩
  loopless := ⟨A.loop⟩

theorem countable_iff (α : Type) :
    _root_.Countable α ↔ FiniteDiagrams.Abstract.Countable α := by
  constructor
  · intro h
    exact Countable.exists_injective_nat α
  · rintro ⟨f, hf⟩
    exact ⟨f, hf⟩

theorem induced_iff (G : SimpleGraph α) (H : SimpleGraph β) :
    Nonempty (G ↪g H) ↔ Induced (simple G) (simple H) := by
  constructor
  · rintro ⟨f⟩
    exact ⟨f, f.injective, fun _ _ => f.map_rel_iff.symm⟩
  · rintro ⟨f, hf, he⟩
    exact ⟨⟨⟨f, hf⟩, fun {x y} => (he x y).symm⟩⟩

theorem copy_iff (F : CFree.FinGraph) (G : SimpleGraph α) :
    Nonempty (F.toSimpleGraph.Copy G) ↔
      Ordinary (view (diagram F).graph) (simple G) := by
  let up : Fin F.n → {x // (diagram F).graph.V x} :=
    fun i => ⟨i.val, List.mem_range.mpr i.isLt⟩
  let down : {x // (diagram F).graph.V x} → Fin F.n :=
    fun x => ⟨x.val, List.mem_range.mp x.property⟩
  constructor
  · rintro ⟨f⟩
    refine ⟨fun x => f (down x), ?_, fun x y h =>
      f.toHom.map_rel' ((edge_iff F (down x) (down y)).mp h)⟩
    intro x y he
    exact Subtype.ext (congrArg Fin.val (f.injective he))
  · rintro ⟨f, hf, he⟩
    refine ⟨⟨⟨fun i => f (up i), fun {i j} h => he _ _ ((edge_iff F i j).mpr h)⟩, ?_⟩⟩
    intro i j h
    exact Fin.ext (congrArg Subtype.val (hf h))

theorem avoids_iff (C : Family) (G : SimpleGraph α) :
    CFree.AvoidsFin C G ↔ Avoids (translate C) (simple G) := by
  constructor
  · intro h D hD
    obtain ⟨R, hR, rfl⟩ := List.mem_map.mp hD
    obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hR
    exact fun hc => h F hF ((copy_iff F G).mpr hc)
  · intro h F hF hc
    exact h (diagram F).finite (List.mem_map.mpr
      ⟨diagram F, List.mem_map.mpr ⟨F, hF, rfl⟩, rfl⟩) ((copy_iff F G).mp hc)

/-- Equivalence on all countable vertex types in the input universe. -/
theorem host_iff (C : Family) :
    CFree.HasStrongUniversal C ↔ ExistsHost (translate C) := by
  constructor
  · rintro ⟨α, U, hu, ha, h⟩
    refine ⟨α, simple U, (countable_iff α).mp hu, (avoids_iff C U).mp ha, ?_⟩
    intro β X hx hX
    let inst : _root_.Countable β := (countable_iff β).mpr hx
    exact (induced_iff (graph X) U).mp (h β (graph X) ((avoids_iff C (graph X)).mpr hX))
  · rintro ⟨α, U, hu, ha, h⟩
    refine ⟨α, graph U, (countable_iff α).mpr hu, (avoids_iff C (graph U)).mpr ha, ?_⟩
    intro β hb X hX
    exact (induced_iff X (graph U)).mpr
      (h β (simple X) ((countable_iff β).mp hb) ((avoids_iff C X).mp hX))

theorem host_nat_iff (C : Family) :
    CFree.HasStrongUniversal C ↔ FiniteDiagrams.HasUniversal (translate C) :=
  (host_iff C).trans (existsHost_iff _)

/-- The finite-diagram obstruction test, including the empty forbidden graph. -/
def Passes (C : Family) : Prop :=
  FiniteDiagrams.Free (translate C) FiniteDiagrams.empty ∧
  FiniteDiagrams.JointEmbedding (translate C) ∧ ¬ FiniteDiagrams.Split (translate C)

theorem criterion_iff (C : Family) : CFree.HasStrongUniversal C ↔ Passes C :=
  (host_iff C).trans (criterion _)

theorem order_iff (C : Family) :
    CFree.HasStrongUniversal C ↔ WellFounded (FiniteDiagrams.TestTree.Before (C.map diagram)) :=
  (host_iff C).trans (wellOrder_criterion _)

end UP0533
