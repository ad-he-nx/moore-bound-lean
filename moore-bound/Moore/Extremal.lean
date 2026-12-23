module

public import Moore.Counting
public import Mathlib.Data.Nat.Lattice

@[expose] public section

set_option backward.isDefEq.respectTransparency false


namespace Moore

/-- The short-walk condition is the usual extended graph distance bound for all pairs. -/
theorem diameterAtMostThree_iff_edist {V : Type*} (G : SimpleGraph V) :
    DiameterAtMostThree G ↔ ∀ u v, G.edist u v ≤ 3 := by
  constructor
  · intro h u v
    obtain ⟨p, hp⟩ := h u v
    exact p.edist_le.trans (by exact_mod_cast hp)
  · intro h u v
    have hfinite : G.edist u v ≠ ⊤ := ne_of_lt ((h u v).trans_lt (ENat.coe_lt_top 3))
    obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top hfinite
    refine ⟨p, ?_⟩
    have hlen : (p.length : ℕ∞) ≤ (3 : ℕ∞) := hp.le.trans (h u v)
    exact_mod_cast hlen

theorem feasibleOrder_one (d : ℕ) : FeasibleOrder d 1 := by
  classical
  refine ⟨by decide, ⊥, ?_, ?_⟩
  · apply (degreeAtMost_iff (⊥ : SimpleGraph (Fin 1)) d).2
    intro v
    rw [SimpleGraph.bot_degree]
    exact Nat.zero_le d
  · intro u v
    have h : u = v := Subsingleton.elim _ _
    subst v
    exact ⟨SimpleGraph.Walk.nil, Nat.zero_le 3⟩

theorem feasibleOrder_le_mooreBound {d n : ℕ} (h : FeasibleOrder d n) : n ≤ mooreBound d := by
  classical
  obtain ⟨hn, G, hdegree, hdiam⟩ := h
  have hcap := (degreeAtMost_iff G d).1 hdegree
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  simpa using card_le_mooreBound hcap hdiam

private theorem feasibleOrder_bddAbove (d : ℕ) : BddAbove {n | FeasibleOrder d n} :=
  ⟨mooreBound d, fun _ h => feasibleOrder_le_mooreBound h⟩

theorem extremalOrder_feasible (d : ℕ) : FeasibleOrder d (extremalOrder d) :=
  Nat.sSup_mem ⟨1, feasibleOrder_one d⟩ (feasibleOrder_bddAbove d)

theorem le_extremalOrder_of_feasible {d n : ℕ} (h : FeasibleOrder d n) : n ≤ extremalOrder d :=
  le_csSup (feasibleOrder_bddAbove d) h

/-- Reindexing an admissible graph by `Fin n` preserves the hypotheses. -/
theorem feasibleOrder_card {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hdegree : ∀ v, G.degree v ≤ d) (hdiam : DiameterAtMostThree G) :
    FeasibleOrder d (Fintype.card V) := by
  classical
  let e := (Fintype.equivFin V).symm
  let H := G.comap e.toEmbedding
  let i : H ≃g G := SimpleGraph.Iso.comap e G
  refine ⟨Fintype.card_pos, H, ?_, ?_⟩
  · intro v
    have hc := (degreeAtMost_iff G d).2 hdegree
    exact (Nat.card_congr (i.mapNeighborSet v)).le.trans (hc (i v))
  · intro u v
    obtain ⟨p, hp⟩ := hdiam (i u) (i v)
    let q := p.map i.symm.toHom
    refine ⟨q.copy (by simp) (by simp), ?_⟩
    simpa [q] using hp

theorem card_le_extremalOrder {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hdegree : ∀ v, G.degree v ≤ d) (hdiam : DiameterAtMostThree G) :
    Fintype.card V ≤ extremalOrder d :=
  le_extremalOrder_of_feasible (feasibleOrder_card G hdegree hdiam)

end Moore
