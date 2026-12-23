module
-- Adapted from Qiyuan (Alex) Gu’s CFree for Lean 4.35.0. See NOTICE.md and licenses/Apache-2.0.txt.

public import CFree.Defs
public import CFree.Theorem3

@[expose] public section


/-!
# Section 7: Boundary Convention (Countably Infinite Graphs)

This module formalizes Section 7 of `PROOF.md`, covering the convention where "countable" means
countably infinite (`Countable V ∧ Infinite V`):
1. `section7_edgeless` and `section7_edgeless_gen`: if any countable forbidden graph has no edges
   (including the 0-vertex graph), no countably infinite `C`-free graph exists, so no countably
   infinite strong or weak universal graph exists.
2. `stripIsolated`: removes all isolated vertices from a `FinGraph`, with `stripIsolated_hasEdge`,
   `stripIsolated_eq_of_connected`, `section7_finite_stripIsolated`, and `section7_connected_iff`.
3. `Theorem3InfCriterion` and `section7_infinite_forbidden`: characterization of countably
   infinite strong universality when `C_inf ≠ []` and every forbidden graph has at least one edge.
-/

universe u

namespace CFree

open SimpleGraph

/-! ### 1. Edgeless Forbidden Graphs -/

section Edgeless

/-- If `C` contains an edgeless finite graph (including the 0-vertex graph), no infinite graph
can avoid `C`. -/
lemma no_infinite_of_edgeless {C : List FinGraph} (h : ∃ F ∈ C, ¬ F.HasEdge)
    {V : Type*} [Infinite V] (G : SimpleGraph V) : ¬ AvoidsFin C G := by
  rcases h with ⟨F, hF, hno⟩
  intro hav
  let emb : Fin F.n ↪ V :=
    (⟨Fin.val, Fin.val_injective⟩ : Fin F.n ↪ ℕ).trans (Infinite.natEmbedding V)
  refine hav F hF ⟨{
    toHom := ⟨emb, fun {i j} hadj => False.elim (hno ⟨i, j, hadj⟩)⟩
    injective' := emb.injective
  }⟩

/-- **Section 7 (Edgeless finite forbidden graph)**: if some `F ∈ C` has no edges (including
`F.n = 0`), there is no countably infinite `C`-free graph, and hence neither a countably
infinite strong universal nor a countably infinite weak universal graph exists. -/
theorem section7_edgeless {C : List FinGraph} (h : ∃ F ∈ C, ¬ F.HasEdge) :
    (∀ (V : Type) [Countable V] [Infinite V] (G : SimpleGraph V), ¬ AvoidsFin C G) ∧
    ¬ HasInfStrongUniversal C ∧ ¬ HasInfWeakUniversal C := by
  refine ⟨fun V _ _ G => no_infinite_of_edgeless h G, ?_, ?_⟩
  · rintro ⟨U_V, U, _, _, hav, _⟩
    exact no_infinite_of_edgeless h U hav
  · rintro ⟨U_V, U, _, _, hav, _⟩
    exact no_infinite_of_edgeless h U hav

/-- If `C` contains a countable edgeless graph (finite or countably infinite), no infinite graph
can avoid `C`. -/
lemma no_infinite_of_edgeless_gen {C : List (Σ W : Type u, SimpleGraph W)}
    (h : ∃ F ∈ C, Countable F.1 ∧ ∀ u v, ¬ F.2.Adj u v)
    {V : Type*} [Infinite V] (G : SimpleGraph V) : ¬ AvoidsGen C G := by
  rcases h with ⟨F, hF, hcnt, hno⟩
  intro hav
  obtain ⟨e, he⟩ := @Countable.exists_injective_nat F.1 hcnt
  let emb : F.1 ↪ V := (⟨e, he⟩ : F.1 ↪ ℕ).trans (Infinite.natEmbedding V)
  refine hav F hF ⟨{
    toHom := ⟨emb, fun {u v} hadj => False.elim (hno u v hadj)⟩
    injective' := emb.injective
  }⟩

/-- **Section 7 (General edgeless countable forbidden graph)**: if `C` contains a countable
edgeless graph, there is no countably infinite `C`-free graph, and hence no countably infinite
strong universal graph exists. -/
theorem section7_edgeless_gen {C : List (Σ W : Type u, SimpleGraph W)}
    (h : ∃ F ∈ C, Countable F.1 ∧ ∀ u v, ¬ F.2.Adj u v) :
    (∀ (V : Type) [Countable V] [Infinite V] (G : SimpleGraph V), ¬ AvoidsGen C G) ∧
    ¬ HasInfStrongUniversalGen C := by
  refine ⟨fun V _ _ G => no_infinite_of_edgeless_gen h G, ?_⟩
  rintro ⟨U_V, U, _, _, hav, _⟩
  exact no_infinite_of_edgeless_gen h U hav

end Edgeless

/-! ### 2. Stripping Isolated Vertices (Finite Forbidden Lists) -/

section StripIsolated

/-- The list of non-isolated vertices of a `FinGraph`. -/
def nonIsolatedList (F : FinGraph) : List (Fin F.n) :=
  (List.finRange F.n).filter fun i => (List.finRange F.n).any fun j => F.adj i j

lemma mem_nonIsolatedList {F : FinGraph} {i : Fin F.n} :
    i ∈ nonIsolatedList F ↔ ∃ j : Fin F.n, F.toSimpleGraph.Adj i j := by
  simp only [nonIsolatedList, List.mem_filter, List.mem_finRange, true_and, List.any_eq_true]
  rfl

lemma nodup_nonIsolatedList (F : FinGraph) : (nonIsolatedList F).Nodup :=
  (List.nodup_finRange F.n).filter _

/-- Remove all isolated vertices from a concrete finite graph `F`, keeping only vertices that
have at least one neighbor. -/
def stripIsolated (F : FinGraph) : FinGraph where
  n := (nonIsolatedList F).length
  adj a b := F.adj ((nonIsolatedList F)[a.1]'a.2) ((nonIsolatedList F)[b.1]'b.2)
  symm _ _ := F.symm _ _
  loopless _ := F.loopless _

/-- Canonical strong embedding `(stripIsolated F).toSimpleGraph ↪g F.toSimpleGraph`. -/
def stripIsolatedEmb (F : FinGraph) : (stripIsolated F).toSimpleGraph ↪g F.toSimpleGraph where
  toFun a := (nonIsolatedList F)[a.1]'a.2
  inj' a b h := by
    have hval : a.1 = b.1 :=
      ((List.Nodup.getElem_inj_iff (nodup_nonIsolatedList F)).mp h)
    exact Fin.ext hval
  map_rel_iff' := Iff.rfl

/-- Every vertex of `stripIsolated F` has at least one neighbor in `stripIsolated F`. -/
lemma stripIsolated_no_isolated (F : FinGraph) (a : Fin (stripIsolated F).n) :
    ∃ b : Fin (stripIsolated F).n, (stripIsolated F).toSimpleGraph.Adj a b := by
  have hi : (nonIsolatedList F)[a.1]'a.2 ∈ nonIsolatedList F := List.getElem_mem a.2
  obtain ⟨j, hadj⟩ := mem_nonIsolatedList.mp hi
  have hj : j ∈ nonIsolatedList F := mem_nonIsolatedList.mpr ⟨_, F.toSimpleGraph.adj_symm hadj⟩
  obtain ⟨b, hb, hbj⟩ := List.mem_iff_getElem.mp hj
  refine ⟨⟨b, hb⟩, ?_⟩
  change F.adj ((nonIsolatedList F)[a.1]'a.2) ((nonIsolatedList F)[b]'hb) = true
  rw [hbj]
  exact hadj

/-- Stripping isolated vertices preserves having an edge. -/
theorem stripIsolated_hasEdge {F : FinGraph} (h : F.HasEdge) : (stripIsolated F).HasEdge := by
  rcases h with ⟨i, j, hadj⟩
  have hi : i ∈ nonIsolatedList F := mem_nonIsolatedList.mpr ⟨j, hadj⟩
  have hj : j ∈ nonIsolatedList F := mem_nonIsolatedList.mpr ⟨i, F.toSimpleGraph.adj_symm hadj⟩
  obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.mp hi
  obtain ⟨b, hb, rfl⟩ := List.mem_iff_getElem.mp hj
  exact ⟨⟨a, ha⟩, ⟨b, hb⟩, hadj⟩

/-- A connected graph with at least one edge has no isolated vertices, so `stripIsolated F = F`. -/
theorem stripIsolated_eq_of_connected {F : FinGraph} (hconn : F.Connected) (hedge : F.HasEdge) :
    stripIsolated F = F := by
  rcases hedge with ⟨u, v, huv⟩
  have hall : ∀ w : Fin F.n, ∃ x : Fin F.n, F.toSimpleGraph.Adj w x := by
    intro w
    by_cases hwu : w = u
    · subst hwu; exact ⟨v, huv⟩
    · obtain ⟨p⟩ := hconn.preconnected w u
      cases p with
      | nil => exact absurd rfl hwu
      | cons hadj _ => exact ⟨_, hadj⟩
  have hlist : nonIsolatedList F = List.finRange F.n := by
    unfold nonIsolatedList
    apply List.filter_eq_self.mpr
    intro w _
    obtain ⟨x, hx⟩ := hall w
    exact List.any_eq_true.mpr ⟨x, List.mem_finRange x, hx⟩
  rw [FinGraph.ext_iff]
  have hlen : (stripIsolated F).n = F.n := by
    change (nonIsolatedList F).length = F.n
    rw [hlist, List.length_finRange]
  refine ⟨hlen, fun a b => ?_⟩
  change F.adj ((nonIsolatedList F)[a.1]'a.2) ((nonIsolatedList F)[b.1]'b.2) =
    F.adj (a.cast hlen) (b.cast hlen)
  have hget : ∀ (k : Fin (stripIsolated F).n), (nonIsolatedList F)[k.1]'k.2 = k.cast hlen := by
    intro k
    have hk : k.1 < (List.finRange F.n).length := by rw [← hlist]; exact k.2
    have h1 : (nonIsolatedList F)[k.1]'k.2 = (List.finRange F.n)[k.1]'hk := by
      simp [hlist]
    rw [h1, List.getElem_finRange]
    rfl
  rw [hget a, hget b]

/-- Graph isomorphism form of `stripIsolated_eq_of_connected`. -/
def stripIsolated_iso_of_connected {F : FinGraph} (hconn : F.Connected) (hedge : F.HasEdge) :
    F.toSimpleGraph ≃g (stripIsolated F).toSimpleGraph :=
  (stripIsolated_eq_of_connected hconn hedge).symm ▸ SimpleGraph.Iso.refl

/-- On any infinite graph, avoiding `C` is equivalent to avoiding `C.map stripIsolated`. -/
lemma avoidsFin_stripIsolated_iff_of_infinite {C : List FinGraph} {V : Type*} [Infinite V]
    (G : SimpleGraph V) :
    AvoidsFin C G ↔ AvoidsFin (C.map stripIsolated) G := by
  classical
  constructor
  · intro hav F' hF' ⟨c⟩
    rcases List.mem_map.mp hF' with ⟨F, hF, rfl⟩
    let S : Finset V := Finset.univ.image c
    have hinf_compl : Infinite { v : V // v ∉ S } := by
      by_contra hnot
      have : Finite { v : V // v ∉ S } := not_infinite_iff_finite.mp hnot
      let split : V → { v : V // v ∈ S } ⊕ { v : V // v ∉ S } := fun v =>
        if hv : v ∈ S then Sum.inl ⟨v, hv⟩ else Sum.inr ⟨v, hv⟩
      have hinj : Function.Injective split := by
        intro x y hxy
        by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
        · simp only [split, dite_eq_left_of_eq_true (eq_true hx),
            dite_eq_left_of_eq_true (eq_true hy)] at hxy
          exact congrArg Subtype.val (Sum.inl.inj hxy)
        · simp only [split, dite_eq_left_of_eq_true (eq_true hx),
            dite_eq_right_of_eq_false (eq_false hy)] at hxy
          cases hxy
        · simp only [split, dite_eq_right_of_eq_false (eq_false hx),
            dite_eq_left_of_eq_true (eq_true hy)] at hxy
          cases hxy
        · simp only [split, dite_eq_right_of_eq_false (eq_false hx),
            dite_eq_right_of_eq_false (eq_false hy)] at hxy
          exact congrArg Subtype.val (Sum.inr.inj hxy)
      exact (not_finite_iff_infinite.mpr ‹Infinite V›) (Finite.of_injective split hinj)
    let fIso : Fin F.n ↪ { v : V // v ∉ S } :=
      (⟨Fin.val, Fin.val_injective⟩ : Fin F.n ↪ ℕ).trans (Infinite.natEmbedding { v : V // v ∉ S })
    have hidx_ex : ∀ i : Fin F.n, i ∈ nonIsolatedList F →
        ∃ a : Fin (stripIsolated F).n, (nonIsolatedList F)[a.1]'a.2 = i := fun i hi => by
      obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hi
      exact ⟨⟨k, hk⟩, hget⟩
    let g : Fin F.n → V := fun i =>
      if hi : i ∈ nonIsolatedList F then c (hidx_ex i hi).choose
      else (fIso i).1
    have hinj : Function.Injective g := by
      intro i j hij
      by_cases hi : i ∈ nonIsolatedList F <;> by_cases hj : j ∈ nonIsolatedList F
      · simp only [g, dite_eq_left_of_eq_true (eq_true hi),
          dite_eq_left_of_eq_true (eq_true hj)] at hij
        have ha : (hidx_ex i hi).choose = (hidx_ex j hj).choose := c.injective hij
        rw [← (hidx_ex i hi).choose_spec, ← (hidx_ex j hj).choose_spec, ha]
      · simp only [g, dite_eq_left_of_eq_true (eq_true hi),
          dite_eq_right_of_eq_false (eq_false hj)] at hij
        have hmem : (fIso j).1 ∈ S := by
          rw [← hij]
          exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
        exact False.elim ((fIso j).2 hmem)
      · simp only [g, dite_eq_right_of_eq_false (eq_false hi),
          dite_eq_left_of_eq_true (eq_true hj)] at hij
        have hmem : (fIso i).1 ∈ S := by
          rw [hij]
          exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
        exact False.elim ((fIso i).2 hmem)
      · simp only [g, dite_eq_right_of_eq_false (eq_false hi),
          dite_eq_right_of_eq_false (eq_false hj)] at hij
        exact fIso.injective (Subtype.ext hij)
    have hhom : ∀ {i j : Fin F.n}, F.toSimpleGraph.Adj i j → G.Adj (g i) (g j) := by
      intro i j hadj
      have hi : i ∈ nonIsolatedList F := mem_nonIsolatedList.mpr ⟨j, hadj⟩
      have hj : j ∈ nonIsolatedList F := mem_nonIsolatedList.mpr ⟨i, F.toSimpleGraph.adj_symm hadj⟩
      simp only [g, dite_eq_left_of_eq_true (eq_true hi), dite_eq_left_of_eq_true (eq_true hj)]
      have hadj' : (stripIsolated F).toSimpleGraph.Adj (hidx_ex i hi).choose (hidx_ex j hj).choose :=
        (congrArg₂ F.adj (hidx_ex i hi).choose_spec (hidx_ex j hj).choose_spec).trans hadj
      exact c.toHom.map_rel hadj'
    exact hav F hF ⟨⟨⟨g, @hhom⟩, hinj⟩⟩
  · intro hav F hF ⟨c⟩
    exact hav (stripIsolated F) (List.mem_map.mpr ⟨F, hF, rfl⟩)
      ⟨c.comp (stripIsolatedEmb F).toCopy⟩

/-- Pad a graph `G : SimpleGraph V` with countably infinitely many isolated vertices `ℕ`. -/
def padGraph {V : Type*} (G : SimpleGraph V) : SimpleGraph (V ⊕ ℕ) where
  Adj x y := match x, y with
    | Sum.inl u, Sum.inl v => G.Adj u v
    | _, _ => False
  symm := ⟨fun x y h => by
    cases x <;> cases y
    · exact G.adj_symm h
    · exact False.elim h
    · exact False.elim h
    · exact False.elim h⟩
  loopless := ⟨fun x h => by
    cases x
    · exact G.loopless.irrefl _ h
    · exact False.elim h⟩

/-- Canonical strong embedding `G ↪g padGraph G`. -/
def padEmb {V : Type*} (G : SimpleGraph V) : G ↪g padGraph G where
  toFun := Sum.inl
  inj' := Sum.inl_injective
  map_rel_iff' := Iff.rfl

/-- Adding isolated vertices preserves `AvoidsFin (C.map stripIsolated)`. -/
lemma avoidsFin_stripIsolated_padGraph {C : List FinGraph} {V : Type*} {G : SimpleGraph V}
    (hG : AvoidsFin (C.map stripIsolated) G) :
    AvoidsFin (C.map stripIsolated) (padGraph G) := by
  intro F' hF' ⟨c⟩
  rcases List.mem_map.mp hF' with ⟨F, hF, rfl⟩
  have h_inl : ∀ a : Fin (stripIsolated F).n, ∃ v : V, c.toHom a = Sum.inl v := by
    intro a
    obtain ⟨b, hab⟩ := stripIsolated_no_isolated F a
    have hadj := c.toHom.map_rel hab
    cases hca : c.toHom a with
    | inl v => exact ⟨v, rfl⟩
    | inr n =>
      rw [hca] at hadj
      exact False.elim hadj
  choose g hg using h_inl
  have hinj : Function.Injective g := fun a b hab =>
    c.injective (by rw [hg a, hg b, hab])
  have hhom : ∀ {a b : Fin (stripIsolated F).n},
      (stripIsolated F).toSimpleGraph.Adj a b → G.Adj (g a) (g b) := by
    intro a b hab
    have hadj := c.toHom.map_rel hab
    rw [hg a, hg b] at hadj
    exact hadj
  exact hG (stripIsolated F) (List.mem_map.mpr ⟨F, hF, rfl⟩) ⟨⟨⟨g, @hhom⟩, hinj⟩⟩

/-- When every `F ∈ C` has an edge, the countably infinite edgeless graph `⊥ : SimpleGraph ℕ`
avoids `C`. -/
lemma avoidsFin_bot_of_hasEdge {C : List FinGraph} (hedge : ∀ F ∈ C, F.HasEdge) :
    AvoidsFin C (⊥ : SimpleGraph ℕ) := by
  intro F hF ⟨c⟩
  rcases hedge F hF with ⟨i, j, hadj⟩
  exact c.toHom.map_rel hadj

/-- **Section 7 (Finite forbidden lists, every graph has an edge)**:
countably infinite strong (resp. weak) universality for `C` is equivalent to countable strong
(resp. weak) universality for `C.map stripIsolated`. -/
theorem section7_finite_stripIsolated {C : List FinGraph} (hedge : ∀ F ∈ C, F.HasEdge) :
    (HasInfStrongUniversal C ↔ HasStrongUniversal (C.map stripIsolated)) ∧
    (HasInfWeakUniversal C ↔ HasWeakUniversal (C.map stripIsolated)) := by
  have hstrip_edge : ∀ F' ∈ C.map stripIsolated, F'.HasEdge := by
    intro F' hF'
    rcases List.mem_map.mp hF' with ⟨F, hF, rfl⟩
    exact stripIsolated_hasEdge (hedge F hF)
  constructor
  · constructor
    · rintro ⟨U_V, U, hcnt, hinf, hav, huniv⟩
      refine ⟨U_V, U, hcnt, (avoidsFin_stripIsolated_iff_of_infinite U).mp hav, fun V _ G hG => ?_⟩
      have hpad_av : AvoidsFin C (padGraph G) :=
        (avoidsFin_stripIsolated_iff_of_infinite (padGraph G)).mpr
          (avoidsFin_stripIsolated_padGraph hG)
      obtain ⟨φ⟩ := huniv (V ⊕ ℕ) (padGraph G) hpad_av
      exact ⟨φ.comp (padEmb G)⟩
    · rintro ⟨U_V, U, hcnt, hav, huniv⟩
      obtain ⟨φbot⟩ := huniv ℕ (⊥ : SimpleGraph ℕ) (avoidsFin_bot_of_hasEdge hstrip_edge)
      have : Infinite U_V := Infinite.of_injective φbot φbot.injective
      refine ⟨U_V, U, hcnt, inferInstance,
        (avoidsFin_stripIsolated_iff_of_infinite U).mpr hav, fun V _ _ G hG => ?_⟩
      exact huniv V G ((avoidsFin_stripIsolated_iff_of_infinite G).mp hG)
  · constructor
    · rintro ⟨U_V, U, hcnt, hinf, hav, huniv⟩
      refine ⟨U_V, U, hcnt, (avoidsFin_stripIsolated_iff_of_infinite U).mp hav, fun V _ G hG => ?_⟩
      have hpad_av : AvoidsFin C (padGraph G) :=
        (avoidsFin_stripIsolated_iff_of_infinite (padGraph G)).mpr
          (avoidsFin_stripIsolated_padGraph hG)
      obtain ⟨φ⟩ := huniv (V ⊕ ℕ) (padGraph G) hpad_av
      exact ⟨φ.comp (padEmb G).toCopy⟩
    · rintro ⟨U_V, U, hcnt, hav, huniv⟩
      obtain ⟨φbot⟩ := huniv ℕ (⊥ : SimpleGraph ℕ) (avoidsFin_bot_of_hasEdge hstrip_edge)
      have : Infinite U_V := Infinite.of_injective φbot φbot.injective
      refine ⟨U_V, U, hcnt, inferInstance,
        (avoidsFin_stripIsolated_iff_of_infinite U).mpr hav, fun V _ _ G hG => ?_⟩
      exact huniv V G ((avoidsFin_stripIsolated_iff_of_infinite G).mp hG)

/-- **Section 7 (Connected finite forbidden graphs with edges)**: when every `F ∈ C` is connected
and has an edge, countably infinite universality coincides with countable universality. -/
theorem section7_connected_iff {C : List FinGraph} (h : ∀ F ∈ C, F.Connected ∧ F.HasEdge) :
    (HasInfStrongUniversal C ↔ HasStrongUniversal C) ∧
    (HasInfWeakUniversal C ↔ HasWeakUniversal C) := by
  have hmap : C.map stripIsolated = C :=
    (List.map_congr_left fun F hF => stripIsolated_eq_of_connected (h F hF).1 (h F hF).2).trans
      (List.map_id C)
  have hres := section7_finite_stripIsolated (fun F hF => (h F hF).2)
  rwa [hmap] at hres

end StripIsolated

/-! ### 3. Countably Infinite Convention with Infinite Forbidden Graphs -/

section InfiniteForbiddenInfConvention

/-- **Theorem 3 Criterion (countably infinite convention, Section 7)**: identical to
`Theorem3Criterion`, except Condition 1 drops finite-graph covering (`Cond1Inf`). -/
def Theorem3InfCriterion (C_f : List FinGraph) (C_inf : List (SimpleGraph ℕ)) : Prop :=
  ∃ (α : Ordinal.{0}), 0 < α ∧ IsCountableOrd α ∧
    ∃ (𝒜 : Set (LabeledFinGraph C_f C_inf α)),
      Cond1Inf C_f C_inf 𝒜 ∧ Cond2 C_f C_inf 𝒜 ∧ Cond3 C_f C_inf 𝒜

/-- **Section 7 (Infinite forbidden graphs under the countably infinite convention)**:
when `C_inf ≠ []` and every graph in `C_f` and `C_inf` has at least one edge, existence of a
countably infinite strong universal `(C_f, C_inf)`-free graph is equivalent to
`Theorem3InfCriterion C_f C_inf`. -/
theorem section7_infinite_forbidden
    (C_f : List FinGraph) (C_inf : List (SimpleGraph ℕ)) (h_inf : C_inf ≠ [])
    (hf_edge : ∀ F ∈ C_f, F.HasEdge)
    (hi_edge : ∀ F ∈ C_inf, ∃ u v, F.Adj u v) :
    HasInfStrongUniversalGen (finInfToGen C_f C_inf) ↔ Theorem3InfCriterion C_f C_inf := by
  constructor
  · -- (⇒) Necessity: pull back labels from a countably infinite strong universal graph `U`.
    rintro ⟨U_V, U, hU_cnt, _, hU_av, hU_univ⟩
    obtain ⟨α, hα_pos, hα_cnt, L_U, h1inf, h2⟩ :=
      exists_good_labeling_of_avoidsGen C_f C_inf h_inf U hU_av
    let 𝒜 : Set (LabeledFinGraph C_f C_inf α) :=
      { A | ∃ (n : ℕ) (e : Fin n ↪ U_V), L_U.restrict e = A }
    refine ⟨α, hα_pos, hα_cnt, 𝒜, h1inf, h2, ?_⟩
    rw [cond3_iff_all_liftable C_f C_inf hα_cnt 𝒜 h1inf.1]
    intro G hG
    obtain ⟨φ⟩ := hU_univ ℕ G hG
    refine ⟨L_U.comap φ, fun n e => ?_⟩
    rw [GlobalLabeling.comap_restrict]
    exact ⟨n, e.trans φ.toEmbedding, rfl⟩
  · -- (⇐) Sufficiency: build `(U_V, U, L_U)` by Fraïssé-like direct limit; liftability of the
    -- countably infinite edgeless graph `⊥ : SimpleGraph ℕ` ensures `Infinite U_V`.
    rintro ⟨α, _, hα_cnt, 𝒜, h1inf, h2, h3⟩
    have hall_lift : ∀ G : SimpleGraph ℕ, AvoidsGen (finInfToGen C_f C_inf) G →
        LiftableTo C_f C_inf 𝒜 G :=
      (cond3_iff_all_liftable C_f C_inf hα_cnt 𝒜 h1inf.1).mp h3
    obtain ⟨U_V, U, hU_cnt, L_U, hU_mem, hU_ext⟩ :=
      exists_universal_labeled_graph C_f C_inf hα_cnt 𝒜 h1inf h2
    have huniv : ∀ (V : Type) [Countable V] [Infinite V] (G : SimpleGraph V),
        AvoidsGen (finInfToGen C_f C_inf) G → Nonempty (G ↪g U) := by
      intro V _ _ G hG
      obtain ⟨eqv⟩ := nonempty_equiv_nat_of_countable_infinite V
      let G' : SimpleGraph ℕ := G.map eqv.toEmbedding
      have hiso : G ≃g G' := SimpleGraph.Iso.map eqv G
      have hG' : AvoidsGen (finInfToGen C_f C_inf) G' :=
        avoidsGen_of_embedding hiso.symm.toEmbedding hG
      obtain ⟨L', hL'⟩ := hall_lift G' hG'
      apply embed_of_liftable C_f C_inf h1inf L_U hU_mem hU_ext
      refine ⟨L'.comap hiso.toEmbedding, fun m e => ?_⟩
      rw [GlobalLabeling.comap_restrict]
      exact hL' m _
    have hbot_av : AvoidsGen (finInfToGen C_f C_inf) (⊥ : SimpleGraph ℕ) := by
      rw [avoidsGen_finInfToGen_iff]
      refine ⟨avoidsFin_bot_of_hasEdge hf_edge, fun F hF ⟨c⟩ => ?_⟩
      rcases hi_edge F hF with ⟨u, v, hadj⟩
      exact c.toHom.map_rel hadj
    obtain ⟨φbot⟩ := huniv ℕ (⊥ : SimpleGraph ℕ) hbot_av
    have : Infinite U_V := Infinite.of_injective φbot φbot.injective
    exact ⟨U_V, U, hU_cnt, inferInstance, L_U.avoidsGen, huniv⟩

end InfiniteForbiddenInfConvention

end CFree
