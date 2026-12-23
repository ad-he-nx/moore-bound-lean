module

public import UP0533.Translation
public import Mathlib.Combinatorics.SimpleGraph.Sum

@[expose] public section


/-!
# Connected forbidden graphs and the cardinality gap

A connected graph mapping to a disjoint sum maps wholly to one summand.
Consequently the finite-diagram test for joint embedding is automatic.
This gives a gap between a single host and continuum many hosts, with
no computability assumption on the graphs in a covering family.
-/

namespace UP0533
open SimpleGraph FiniteDiagrams FiniteDiagrams.Thresholds

variable {α β γ : Type} {G : SimpleGraph α} {H : SimpleGraph β} {K : SimpleGraph γ}

/-- A copy in a disjoint sum of graphs factors through one of its summands. -/
theorem copy_sum (hc : K.Connected) (f : K.Copy (G ⊕g H)) :
    Nonempty (K.Copy G) ∨ Nonempty (K.Copy H) := by
  have reach (x y : γ) : (G ⊕g H).Reachable (f x) (f y) :=
    (hc.preconnected x y).map f.toHom
  obtain ⟨x⟩ := hc.nonempty
  cases hx : f x with
  | inl a =>
    have left (y : γ) : ∃ b : α, f y = Sum.inl b := by
      cases hy : f y with
      | inl b => exact ⟨b, rfl⟩
      | inr b =>
        have r := reach x y
        rw [hx, hy] at r
        exact (not_reachable_sum_inl_inr a b r).elim
    choose g hg using left
    refine Or.inl ⟨⟨⟨g, ?_⟩, ?_⟩⟩
    · intro u v e
      have h : (G ⊕g H).Adj (f u) (f v) := f.toHom.map_rel' e
      rw [hg, hg] at h
      exact sum_adj_inl.mp h
    · intro u v h
      change g u = g v at h
      apply f.injective
      change f u = f v
      rw [hg, hg, h]
  | inr a =>
    have right (y : γ) : ∃ b : β, f y = Sum.inr b := by
      cases hy : f y with
      | inr b => exact ⟨b, rfl⟩
      | inl b =>
        have r := reach y x
        rw [hx, hy] at r
        exact (not_reachable_sum_inl_inr b a r).elim
    choose g hg using right
    refine Or.inr ⟨⟨⟨g, ?_⟩, ?_⟩⟩
    · intro u v e
      have h : (G ⊕g H).Adj (f u) (f v) := f.toHom.map_rel' e
      rw [hg, hg] at h
      exact sum_adj_inr.mp h
    · intro u v h
      change g u = g v at h
      apply f.injective
      change f u = f v
      rw [hg, hg, h]

variable {C : Family}

def ConnectedList (C : Family) := ∀ F ∈ C, F.Connected

theorem avoids_sum (hc : ConnectedList C) (hg : CFree.AvoidsFin C G)
    (hh : CFree.AvoidsFin C H) : CFree.AvoidsFin C (G ⊕g H) := by
  rintro F hF ⟨f⟩
  exact (copy_sum (hc F hF) f).elim (hg F hF) (hh F hF)

theorem free_empty (hc : ConnectedList C) :
    Free (translate C) empty := by
  apply empty_iff.mpr
  intro D hD
  obtain ⟨R, hR, rfl⟩ := List.mem_map.mp hD
  obtain ⟨F, hF, rfl⟩ := List.mem_map.mp hR
  obtain ⟨i⟩ := (show F.toSimpleGraph.Connected from hc F hF).nonempty
  exact ⟨i.val, List.mem_range.mpr i.isLt⟩

theorem joint (hc : ConnectedList C) : JointEmbedding (translate C) := by
  intro D B d b marked
  let G := graph (Abstract.view D.g)
  let H := graph (Abstract.view B.g)
  have hg : CFree.AvoidsFin C G := (avoids_iff C G).mpr (Abstract.avoids_iff.mpr D.free)
  have hh : CFree.AvoidsFin C H := (avoids_iff C H).mpr (Abstract.avoids_iff.mpr B.free)
  have h := (avoids_iff C (G ⊕g H)).mp (avoids_sum hc hg hh)
  obtain ⟨U, i, j⟩ := Abstract.represent (simple (G ⊕g H)) ((countable_iff _).mp inferInstance)
  have a : Abstract.Induced (Abstract.view D.g) (simple (G ⊕g H)) :=
    (induced_iff G _).mp ⟨SimpleGraph.Embedding.sumInl⟩
  have z : Abstract.Induced (Abstract.view B.g) (simple (G ⊕g H)) :=
    (induced_iff H _).mp ⟨SimpleGraph.Embedding.sumInr⟩
  obtain ⟨f, hf⟩ := Abstract.induced_iff.mp (a.trans i)
  obtain ⟨g, hk⟩ := Abstract.induced_iff.mp (z.trans i)
  exact mark_iff.mp marked
    (joint_at (Abstract.avoids_iff.mp (h.down j)) hf hk (by rw [d, b]; rfl))

theorem single_iff_no_split (hc : ConnectedList C) :
    CFree.HasStrongUniversal C ↔ ¬ Split (translate C) :=
  (criterion_iff C).trans ⟨fun h => h.2.2, fun h => ⟨free_empty hc, joint hc, h⟩⟩

def CountablyCovered (C : Family) : Prop :=
  ∃ (ι : Type) (U : ι → FiniteDiagrams.Graph) (c : ι → ℕ),
    Covers (translate C) U ∧ FiniteDiagrams.Injective c

def NeedsContinuum (C : Family) : Prop :=
  (∃ U : Bits → FiniteDiagrams.Graph, Covers (translate C) U) ∧
  ∀ (ι : Type) (U : ι → FiniteDiagrams.Graph), Covers (translate C) U →
    ∃ f : Bits → ι, FiniteDiagrams.Injective f

theorem single_iff_countably_covered (hc : ConnectedList C) :
    CFree.HasStrongUniversal C ↔ CountablyCovered C :=
  (single_iff_no_split hc).trans (countable_cover_iff _).symm

theorem single_iff_bounded (hc : ConnectedList C) {k : ℕ} (hk : 0 < k) :
    CFree.HasStrongUniversal C ↔ AtMost (translate C) k := by
  constructor
  · intro h
    obtain ⟨U, hu, hall⟩ := (host_nat_iff C).mp h
    exact ⟨Unit, fun _ => U, fun _ => ⟨0,hk⟩,
      ⟨fun _ => hu, fun G hG => ⟨(), hall G hG⟩⟩, fun _ _ _ => rfl⟩
  · intro h
    exact (single_iff_no_split hc).mpr ((threshold _ _).mp h).1

theorem gap (hc : ConnectedList C) (h : ¬ CFree.HasStrongUniversal C) :
    NeedsContinuum C :=
  continuum_case (Classical.byContradiction fun ns => h ((single_iff_no_split hc).mpr ns))

end UP0533
