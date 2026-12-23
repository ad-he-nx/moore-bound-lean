module
-- Adapted from Qiyuan (Alex) Gu’s CFree for Lean 4.35.0. See NOTICE.md and licenses/Apache-2.0.txt.

public import CFree.Defs
public import CFree.TreeLemmas
public import CFree.Theorem1.Stability
public import Mathlib.Data.Nat.Pairing
public import Mathlib.SetTheory.Ordinal.Arithmetic
public import Mathlib.SetTheory.Ordinal.Rank
public import Mathlib.SetTheory.Cardinal.Ordinal

@[expose] public section

set_option backward.privateInPublic true


/-!
# Section 6: Theorem 3 (Finite Lists Allowing Infinite Forbidden Graphs)

This module formalizes Section 6 of `PROOF.md`:
1. Elimination of uncountable forbidden graphs (`avoidsGen_discard_uncountable`,
   `hasStrongUniversalGen_discard_uncountable`, `hasInfStrongUniversalGen_discard_uncountable`).
2. Decomposition of any finite list of countable forbidden graphs into `(C_f, C_inf)` via
   `finInfToGen`.
3. Prefix subgraphs `prefixGraph`, countable ordinals `IsCountableOrd`, and well-founded rank
   on countable leveled trees (`WellFounded.rank`).
4. Finite `α`-labeled graphs `LabeledFinGraph`, restrictions, renamings, labeled strong
   embeddings `LabeledEmb`, global `α`-labelings `GlobalLabeling`, and the failure tree
   `FailureTree`.
5. Section 6.2: equivalence between well-foundedness of all failure trees `FailureTree ... β`
   (for nonzero countable `β`) and liftability of all `(C_f, C_inf)`-free graphs on `ℕ` to `𝒜`.
6. Section 6.3: **Theorem 3** (`theorem3_infinite_forbidden` and `theorem3_general`).
-/

universe u v

namespace CFree

open SimpleGraph

/-! ### 1. Eliminating Uncountable Forbidden Graphs -/

section UncountableElimination

/-- Keep only the countable forbidden graphs in a finite list `C`. -/
noncomputable def keepCountable (C : List (Σ W : Type u, SimpleGraph W)) :
    List (Σ W : Type u, SimpleGraph W) := by
  classical
  exact C.filter (fun F => decide (Countable F.1))

lemma mem_keepCountable {C : List (Σ W : Type u, SimpleGraph W)}
    {F : Σ W : Type u, SimpleGraph W} :
    F ∈ keepCountable C ↔ F ∈ C ∧ Countable F.1 := by
  classical
  unfold keepCountable
  simp [List.mem_filter]

/-- Uncountable forbidden graphs cannot embed into any countable graph, so removing them does
not change `AvoidsGen` on countable graphs. -/
theorem avoidsGen_discard_uncountable {V : Type v} [Countable V]
    (C : List (Σ W : Type u, SimpleGraph W)) (G : SimpleGraph V) :
    AvoidsGen C G ↔ AvoidsGen (keepCountable C) G := by
  constructor
  · intro h F hF
    exact h F (mem_keepCountable.mp hF).1
  · intro h F hF ⟨copy⟩
    have hcnt : Countable F.1 := Function.Injective.countable copy.injective
    exact h F (mem_keepCountable.mpr ⟨hF, hcnt⟩) ⟨copy⟩

theorem hasStrongUniversalGen_discard_uncountable
    (C : List (Σ W : Type u, SimpleGraph W)) :
    HasStrongUniversalGen C ↔ HasStrongUniversalGen (keepCountable C) := by
  constructor <;>
  · rintro ⟨U_V, U, hcnt, hav, huniv⟩
    refine ⟨U_V, U, hcnt, ?_, ?_⟩
    · first
      | exact (avoidsGen_discard_uncountable C U).mp hav
      | exact (avoidsGen_discard_uncountable C U).mpr hav
    · intro V hV G hG
      refine huniv V G ?_
      first
      | exact (avoidsGen_discard_uncountable C G).mpr hG
      | exact (avoidsGen_discard_uncountable C G).mp hG

theorem hasInfStrongUniversalGen_discard_uncountable
    (C : List (Σ W : Type u, SimpleGraph W)) :
    HasInfStrongUniversalGen C ↔ HasInfStrongUniversalGen (keepCountable C) := by
  constructor <;>
  · rintro ⟨U_V, U, hcnt, hinf, hav, huniv⟩
    refine ⟨U_V, U, hcnt, hinf, ?_, ?_⟩
    · first
      | exact (avoidsGen_discard_uncountable C U).mp hav
      | exact (avoidsGen_discard_uncountable C U).mpr hav
    · intro V hV hVinf G hG
      refine huniv V G ?_
      first
      | exact (avoidsGen_discard_uncountable C G).mpr hG
      | exact (avoidsGen_discard_uncountable C G).mp hG

end UncountableElimination

/-! ### 2. Decomposition into Finite and Countably Infinite Forbidden Graphs -/

section Decomposition

/-- Combine finite concrete forbidden graphs `C_f` and countably infinite forbidden graphs `C_inf`
(on vertex set `ℕ`) into a single `List (Σ W : Type, SimpleGraph W)`. -/
def finInfToGen (C_f : List FinGraph) (C_inf : List (SimpleGraph ℕ)) :
    List (Σ W : Type, SimpleGraph W) :=
  C_f.map (fun F => ⟨Fin F.n, F.toSimpleGraph⟩) ++ C_inf.map (fun F => ⟨ℕ, F⟩)

lemma avoidsGen_finInfToGen_iff {V : Type*} (C_f : List FinGraph) (C_inf : List (SimpleGraph ℕ))
    (G : SimpleGraph V) :
    AvoidsGen (finInfToGen C_f C_inf) G ↔ AvoidsFin C_f G ∧ ∀ F ∈ C_inf, F.Free G := by
  constructor
  · intro h
    refine ⟨fun F hF => ?_, fun F hF => ?_⟩
    · exact h ⟨Fin F.n, F.toSimpleGraph⟩
        (List.mem_append_left _ (List.mem_map.mpr ⟨F, hF, rfl⟩))
    · exact h ⟨ℕ, F⟩
        (List.mem_append_right _ (List.mem_map.mpr ⟨F, hF, rfl⟩))
  · rintro ⟨hf, hi⟩ X hX
    rw [finInfToGen, List.mem_append] at hX
    rcases hX with hX | hX
    · rcases List.mem_map.mp hX with ⟨F, hF, rfl⟩
      exact hf F hF
    · rcases List.mem_map.mp hX with ⟨F, hF, rfl⟩
      exact hi F hF

lemma nonempty_equiv_nat_of_countable_infinite (W : Type u) [Countable W] [Infinite W] :
    Nonempty (W ≃ ℕ) := by
  obtain ⟨hd⟩ := Cardinal.denumerable_iff.mpr (Cardinal.mk_eq_aleph0 W)
  exact ⟨@Denumerable.eqv W hd⟩

lemma free_iff_of_iso {V₁ : Type u} {V₂ : Type v} {W : Type*}
    {F₁ : SimpleGraph V₁} {F₂ : SimpleGraph V₂} {G : SimpleGraph W}
    (iso : F₁ ≃g F₂) : F₁.Free G ↔ F₂.Free G := by
  constructor
  · intro h ⟨c⟩
    exact h ⟨c.comp iso.toEmbedding.toCopy⟩
  · intro h ⟨c⟩
    exact h ⟨c.comp iso.symm.toEmbedding.toCopy⟩

/-- Every finite list `C` of arbitrary forbidden graphs (after discarding uncountable entries)
has the exact same `AvoidsGen` class on all countable graphs as `finInfToGen C_f C_inf` for some
`C_f : List FinGraph` and `C_inf : List (SimpleGraph ℕ)`. Moreover `C_inf ≠ []` iff `C` contains at
least one countably infinite graph. -/
theorem exists_finInf_decomposition (C : List (Σ W : Type u, SimpleGraph W)) :
    ∃ (C_f : List FinGraph) (C_inf : List (SimpleGraph ℕ)),
      (∀ (V : Type v) [Countable V] (G : SimpleGraph V),
        AvoidsGen C G ↔ AvoidsGen (finInfToGen C_f C_inf) G) ∧
      (C_inf ≠ [] ↔ ∃ F ∈ C, Countable F.1 ∧ Infinite F.1) := by
  classical
  induction C with
  | nil =>
    refine ⟨[], [], fun V _ G => ?_, by simp⟩
    simp [AvoidsGen, finInfToGen]
  | cons hd tl ih =>
    rcases ih with ⟨C_f, C_inf, heq, hinf⟩
    by_cases hcnt : Countable hd.1
    · by_cases hfin : Finite hd.1
      · obtain ⟨n, ⟨eqv⟩⟩ := Finite.exists_equiv_fin hd.1
        let H : SimpleGraph (Fin n) := hd.2.map eqv.toEmbedding
        let F' : FinGraph := FinGraph.ofSimpleGraph H
        have hiso : hd.2 ≃g F'.toSimpleGraph := by
          rw [FinGraph.toSimpleGraph_ofSimpleGraph]
          exact SimpleGraph.Iso.map eqv hd.2
        refine ⟨F' :: C_f, C_inf, fun V _ G => ?_, ?_⟩
        · rw [avoidsGen_finInfToGen_iff]
          constructor
          · intro h
            have htl : AvoidsGen tl G := fun X hX => h X (List.mem_cons_of_mem hd hX)
            have ⟨hf, hi⟩ := (avoidsGen_finInfToGen_iff C_f C_inf G).mp ((heq V G).mp htl)
            refine ⟨?_, hi⟩
            intro X hX
            rcases List.mem_cons.mp hX with rfl | hX'
            · exact (free_iff_of_iso hiso).mp (h hd (List.mem_cons_self ..))
            · exact hf X hX'
          · rintro ⟨hf, hi⟩ X hX
            rcases List.mem_cons.mp hX with rfl | hX'
            · exact (free_iff_of_iso hiso).mpr (hf F' (List.mem_cons_self ..))
            · have htl : AvoidsGen (finInfToGen C_f C_inf) G :=
                (avoidsGen_finInfToGen_iff C_f C_inf G).mpr
                  ⟨fun Y hY => hf Y (List.mem_cons_of_mem F' hY), hi⟩
              exact ((heq V G).mpr htl) X hX'
        · rw [hinf]
          constructor
          · rintro ⟨F, hF, hc, hi⟩
            exact ⟨F, List.mem_cons_of_mem hd hF, hc, hi⟩
          · rintro ⟨F, hF, hc, hi⟩
            rcases List.mem_cons.mp hF with rfl | hF'
            · exact absurd hfin (not_finite_iff_infinite.mpr hi)
            · exact ⟨F, hF', hc, hi⟩
      · have : Infinite hd.1 := not_finite_iff_infinite.mp hfin
        obtain ⟨eqv⟩ := nonempty_equiv_nat_of_countable_infinite hd.1
        let F' : SimpleGraph ℕ := hd.2.map eqv.toEmbedding
        have hiso : hd.2 ≃g F' := SimpleGraph.Iso.map eqv hd.2
        refine ⟨C_f, F' :: C_inf, fun V _ G => ?_, ?_⟩
        · rw [avoidsGen_finInfToGen_iff]
          constructor
          · intro h
            have htl : AvoidsGen tl G := fun X hX => h X (List.mem_cons_of_mem hd hX)
            have ⟨hf, hi⟩ := (avoidsGen_finInfToGen_iff C_f C_inf G).mp ((heq V G).mp htl)
            refine ⟨hf, ?_⟩
            intro X hX
            rcases List.mem_cons.mp hX with rfl | hX'
            · exact (free_iff_of_iso hiso).mp (h hd (List.mem_cons_self ..))
            · exact hi X hX'
          · rintro ⟨hf, hi⟩ X hX
            rcases List.mem_cons.mp hX with rfl | hX'
            · exact (free_iff_of_iso hiso).mpr (hi F' (List.mem_cons_self ..))
            · have htl : AvoidsGen (finInfToGen C_f C_inf) G :=
                (avoidsGen_finInfToGen_iff C_f C_inf G).mpr
                  ⟨hf, fun Y hY => hi Y (List.mem_cons_of_mem F' hY)⟩
              exact ((heq V G).mpr htl) X hX'
        · constructor
          · intro _
            exact ⟨hd, List.mem_cons_self .., hcnt, ‹Infinite hd.1›⟩
          · intro _
            exact List.cons_ne_nil F' C_inf
    · refine ⟨C_f, C_inf, fun V _ G => ?_, ?_⟩
      · constructor
        · intro h
          exact (heq V G).mp (fun X hX => h X (List.mem_cons_of_mem hd hX))
        · intro h X hX
          rcases List.mem_cons.mp hX with rfl | hX'
          · rintro ⟨c⟩
            exact hcnt (Function.Injective.countable c.injective)
          · exact ((heq V G).mpr h) X hX'
      · rw [hinf]
        constructor
        · rintro ⟨F, hF, hc, hi⟩
          exact ⟨F, List.mem_cons_of_mem hd hF, hc, hi⟩
        · rintro ⟨F, hF, hc, hi⟩
          rcases List.mem_cons.mp hF with rfl | hF'
          · exact absurd hc hcnt
          · exact ⟨F, hF', hc, hi⟩

lemma hasStrongUniversalGen_congr {C₁ : List (Σ W : Type u, SimpleGraph W)}
    {C₂ : List (Σ W : Type v, SimpleGraph W)}
    (h : ∀ (V : Type) [Countable V] (G : SimpleGraph V), AvoidsGen C₁ G ↔ AvoidsGen C₂ G) :
    HasStrongUniversalGen C₁ ↔ HasStrongUniversalGen C₂ := by
  constructor <;>
  · rintro ⟨U_V, U, hcnt, hav, huniv⟩
    refine ⟨U_V, U, hcnt, ?_, fun V hV G hG => huniv V G ?_⟩
    · first | exact (h U_V U).mp hav | exact (h U_V U).mpr hav
    · first | exact (h V G).mpr hG | exact (h V G).mp hG

lemma hasInfStrongUniversalGen_congr {C₁ : List (Σ W : Type u, SimpleGraph W)}
    {C₂ : List (Σ W : Type v, SimpleGraph W)}
    (h : ∀ (V : Type) [Countable V] (G : SimpleGraph V), AvoidsGen C₁ G ↔ AvoidsGen C₂ G) :
    HasInfStrongUniversalGen C₁ ↔ HasInfStrongUniversalGen C₂ := by
  constructor <;>
  · rintro ⟨U_V, U, hcnt, hinf, hav, huniv⟩
    refine ⟨U_V, U, hcnt, hinf, ?_, fun V hV hVinf G hG => huniv V G ?_⟩
    · first | exact (h U_V U).mp hav | exact (h U_V U).mpr hav
    · first | exact (h V G).mpr hG | exact (h V G).mp hG

end Decomposition

/-! ### 3. Prefix Subgraphs and Countable Ordinals -/

section PrefixAndOrdinals

/-- The induced subgraph of `F : SimpleGraph ℕ` on the first `j` vertices `{0, ..., j - 1}`. -/
def prefixGraph (F : SimpleGraph ℕ) (j : ℕ) : SimpleGraph (Fin j) :=
  F.comap Fin.val

/-- Canonical strong embedding `prefixGraph F j₁ ↪g prefixGraph F j₂` for `j₁ ≤ j₂`. -/
def prefixEmb (F : SimpleGraph ℕ) {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) :
    prefixGraph F j₁ ↪g prefixGraph F j₂ where
  toFun := Fin.castLE h
  inj' _ _ heq := Fin.castLE_injective h heq
  map_rel_iff' := Iff.rfl

/-- One-step prefix embedding `prefixGraph F j ↪g prefixGraph F (j + 1)`. -/
def prefixStepEmb (F : SimpleGraph ℕ) (j : ℕ) :
    prefixGraph F j ↪g prefixGraph F (j + 1) :=
  prefixEmb F (Nat.le_succ j)

/-- Canonical strong embedding `prefixGraph F j ↪g F`. -/
def prefixToFull (F : SimpleGraph ℕ) (j : ℕ) : prefixGraph F j ↪g F where
  toFun := Fin.val
  inj' := Fin.val_injective
  map_rel_iff' := Iff.rfl

/-- Predicate that an ordinal `α : Ordinal.{0}` is countable (`card ≤ ℵ₀`). -/
def IsCountableOrd (α : Ordinal.{0}) : Prop :=
  α.card ≤ Cardinal.aleph0

lemma isCountableOrd_zero : IsCountableOrd 0 := by
  simp [IsCountableOrd]

lemma isCountableOrd_one : IsCountableOrd 1 := by
  simp [IsCountableOrd]

lemma isCountableOrd_nat (n : ℕ) : IsCountableOrd (n : Ordinal.{0}) := by
  simp only [IsCountableOrd, Ordinal.card_nat]
  exact le_of_lt (Cardinal.natCast_lt_aleph0 (n := n))

lemma isCountableOrd_omega0 : IsCountableOrd Ordinal.omega0 := by
  simp [IsCountableOrd]

lemma isCountableOrd_of_le {α β : Ordinal.{0}} (h : α ≤ β) (hβ : IsCountableOrd β) :
    IsCountableOrd α :=
  (Ordinal.card_le_card h).trans hβ

lemma isCountableOrd_add {α β : Ordinal.{0}} (hα : IsCountableOrd α) (hβ : IsCountableOrd β) :
    IsCountableOrd (α + β) := by
  simp only [IsCountableOrd, Ordinal.card_add]
  calc α.card + β.card ≤ Cardinal.aleph0 + Cardinal.aleph0 := add_le_add hα hβ
    _ = Cardinal.aleph0 := Cardinal.aleph0_add_aleph0

lemma isCountableOrd_succ {α : Ordinal.{0}} (hα : IsCountableOrd α) :
    IsCountableOrd (Order.succ α) := by
  rw [Order.succ_eq_add_one]
  exact isCountableOrd_add hα isCountableOrd_one

lemma isCountableOrd_mul {α β : Ordinal.{0}} (hα : IsCountableOrd α) (hβ : IsCountableOrd β) :
    IsCountableOrd (α * β) := by
  simp only [IsCountableOrd, Ordinal.card_mul]
  calc α.card * β.card ≤ Cardinal.aleph0 * Cardinal.aleph0 := mul_le_mul' hα hβ
    _ = Cardinal.aleph0 := Cardinal.aleph0_mul_aleph0

lemma isCountableOrd_iSup {ι : Type} [Countable ι] (f : ι → Ordinal.{0})
    (hf : ∀ i, IsCountableOrd (f i)) : IsCountableOrd (⨆ i, f i) :=
  Ordinal.card_iSup_le Cardinal.mk_le_aleph0 hf

lemma countable_toType {α : Ordinal.{0}} (hα : IsCountableOrd α) : Countable α.ToType := by
  rw [← Cardinal.mk_le_aleph0_iff, Cardinal.mk_toType]
  exact hα

lemma exists_strict_upper_bound_countable {ι : Type} [Countable ι]
    (f : ι → Ordinal.{0}) (hf : ∀ i, IsCountableOrd (f i)) :
    ∃ α : Ordinal.{0}, 0 < α ∧ IsCountableOrd α ∧ ∀ i, f i < α := by
  refine ⟨Order.succ (⨆ i, f i), ?_, isCountableOrd_succ (isCountableOrd_iSup f hf), fun i => ?_⟩
  · exact lt_of_le_of_lt zero_le (Order.lt_succ _)
  · exact lt_of_le_of_lt (Ordinal.le_iSup f i) (Order.lt_succ _)

/-- Key ordinal inequality from Section 6.3: if `ξ < η`, then `ω * ξ + n < ω * η` for any `n : ℕ`. -/
lemma omega0_mul_add_nat_lt {ξ η : Ordinal.{0}} (h : ξ < η) (n : ℕ) :
    Ordinal.omega0 * ξ + (n : Ordinal.{0}) < Ordinal.omega0 * η := by
  have h1 : ξ + 1 ≤ η := Order.add_one_le_iff.mpr h
  have h2 : Ordinal.omega0 * ξ + (n : Ordinal.{0}) < Ordinal.omega0 * ξ + Ordinal.omega0 :=
    (add_lt_add_iff_left (Ordinal.omega0 * ξ)).mpr (Ordinal.natCast_lt_omega0 n)
  have h3 : Ordinal.omega0 * ξ + Ordinal.omega0 = Ordinal.omega0 * (ξ + 1) :=
    (mul_add_one Ordinal.omega0 ξ).symm
  have h4 : Ordinal.omega0 * (ξ + 1) ≤ Ordinal.omega0 * η :=
    mul_le_mul_right h1 Ordinal.omega0
  exact lt_of_lt_of_le (h3 ▸ h2) h4

/-- Injectivity of the natural-number offset in `ω * ξ + n`. -/
lemma omega0_mul_add_nat_eq_right {ξ η : Ordinal.{0}} {m n : ℕ}
    (heq : Ordinal.omega0 * ξ + (m : Ordinal.{0}) = Ordinal.omega0 * η + (n : Ordinal.{0})) :
    m = n := by
  have hξη : ξ = η := by
    rcases lt_trichotomy ξ η with hlt | rfl | hgt
    · exfalso
      have h1 : Ordinal.omega0 * ξ + (m : Ordinal.{0}) < Ordinal.omega0 * η :=
        omega0_mul_add_nat_lt hlt m
      have h2 : Ordinal.omega0 * η ≤ Ordinal.omega0 * η + (n : Ordinal.{0}) := le_self_add
      exact (lt_of_lt_of_le h1 h2).ne heq
    · rfl
    · exfalso
      have h1 : Ordinal.omega0 * η + (n : Ordinal.{0}) < Ordinal.omega0 * ξ :=
        omega0_mul_add_nat_lt hgt n
      have h2 : Ordinal.omega0 * ξ ≤ Ordinal.omega0 * ξ + (m : Ordinal.{0}) := le_self_add
      exact (lt_of_lt_of_le h1 h2).ne heq.symm
  subst hξη
  exact Nat.cast_injective (add_left_cancel heq)

end PrefixAndOrdinals

/-! ### 4. Countable Well-Founded Tree Ranks (Section 6.2) -/

section TreeRank

/-- One-step child-to-parent relation on `T.AnyNode`: `StepRel T y x` holds iff `x` is the
immediate parent of `y`. -/
def StepRel (T : LeveledTree) (y x : T.AnyNode) : Prop :=
  ∃ (d : ℕ) (y' : T.Node (d + 1)), y = ⟨d + 1, y'⟩ ∧ x = ⟨d, T.parent y'⟩

/-- A leveled tree has no infinite branches iff its child-to-parent relation `StepRel` is
well-founded. -/
theorem wellFounded_stepRel_iff_isEmpty_branch (T : LeveledTree) :
    WellFounded (StepRel T) ↔ IsEmpty T.Branch := by
  rw [wellFounded_iff_isEmpty_descending_chain]
  constructor
  · intro h
    refine ⟨fun b => h.false ⟨fun d => ⟨d, b.1 d⟩, fun d => ⟨d, b.1 (d + 1), rfl, by simp [b.2 d]⟩⟩⟩
  · intro hEmpty
    refine ⟨fun ⟨seq, hseq⟩ => hEmpty.false ?_⟩
    have hdepth : ∀ k : ℕ, (seq k).1 = (seq 0).1 + k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rcases hseq k with ⟨d, y', hy, hx⟩
        have hd : d = (seq 0).1 + k := by
          have := congrArg Sigma.fst hx
          dsimp at this
          omega
        have := congrArg Sigma.fst hy
        dsimp at this
        omega
    let d₀ : ℕ := (seq 0).1
    let nodeAt (d : ℕ) : T.Node d :=
      if hle : d ≤ d₀ then
        T.restrict hle (seq 0).2
      else
        cast (by congr 1; rw [hdepth (d - d₀)]; omega) (seq (d - d₀)).2
    refine ⟨nodeAt, fun d => ?_⟩
    by_cases h1 : d + 1 ≤ d₀
    · have h0 : d ≤ d₀ := by omega
      simp only [nodeAt, dite_eq_left_of_eq_true (eq_true h1),
        dite_eq_left_of_eq_true (eq_true h0)]
      have hp : T.parent (T.restrict h1 (seq 0).2) =
          T.restrict (Nat.le_succ d) (T.restrict h1 (seq 0).2) := by
        rw [T.restrict_parent (le_refl d), T.restrict_refl]
      rw [hp, ← T.restrict_trans (Nat.le_succ d) h1]
    · by_cases h0 : d ≤ d₀
      · have hdeq : d = d₀ := by omega
        subst d
        have hnot : ¬ (d₀ + 1 ≤ d₀) := by omega
        simp only [nodeAt, dite_eq_right_of_eq_false (eq_false hnot),
          dite_eq_left_of_eq_true (eq_true (le_refl d₀)), T.restrict_refl]
        have hsub : d₀ + 1 - d₀ = 1 := by omega
        rcases hseq 0 with ⟨d', y', hy, hx⟩
        have hdd : d' = d₀ := (congrArg Sigma.fst hx).symm
        subst d'
        have hseq0 : (seq 0).2 = T.parent y' :=
          eq_of_heq (Sigma.mk.inj_iff.mp hx).2
        have hseq1_heq : HEq (seq (d₀ + 1 - d₀)).2 y' := by
          rw [hsub]
          exact (Sigma.mk.inj_iff.mp hy).2
        have hcast : cast (by congr 1; rw [hdepth (d₀ + 1 - d₀)]; omega : T.Node (seq (d₀ + 1 - d₀)).1 = T.Node (d₀ + 1))
            (seq (d₀ + 1 - d₀)).2 = y' := eq_of_heq ((cast_heq _ _).trans hseq1_heq)
        rw [hcast, hseq0]
      · have hnot1 : ¬ (d + 1 ≤ d₀) := by omega
        simp only [nodeAt, dite_eq_right_of_eq_false (eq_false hnot1),
          dite_eq_right_of_eq_false (eq_false h0)]
        have hsub : d + 1 - d₀ = (d - d₀) + 1 := by omega
        rcases hseq (d - d₀) with ⟨d', y', hy, hx⟩
        have hdd : d' = d := by
          have h1' := congrArg Sigma.fst hx
          dsimp at h1'
          rw [hdepth (d - d₀)] at h1'
          omega
        subst d'
        have hseq_d_heq : HEq (seq (d - d₀)).2 (T.parent y') := (Sigma.mk.inj_iff.mp hx).2
        have hseq_d1_heq : HEq (seq (d + 1 - d₀)).2 y' := by
          rw [hsub]
          exact (Sigma.mk.inj_iff.mp hy).2
        have hc1 : cast (by congr 1; rw [hdepth (d + 1 - d₀)]; omega : T.Node (seq (d + 1 - d₀)).1 = T.Node (d + 1))
            (seq (d + 1 - d₀)).2 = y' := eq_of_heq ((cast_heq _ _).trans hseq_d1_heq)
        have hc0 : cast (by congr 1; rw [hdepth (d - d₀)]; omega : T.Node (seq (d - d₀)).1 = T.Node d)
            (seq (d - d₀)).2 = T.parent y' := eq_of_heq ((cast_heq _ _).trans hseq_d_heq)
        rw [hc1, hc0]

/-- Well-founded rank of a node in a leveled tree with no infinite branches. -/
noncomputable def treeRank (T : LeveledTree) (hEmpty : IsEmpty T.Branch) (x : T.AnyNode) :
    Ordinal.{0} :=
  @WellFounded.rank T.AnyNode (StepRel T) ((wellFounded_stepRel_iff_isEmpty_branch T).mpr hEmpty) x

/-- On a leveled tree with countable levels and no infinite branches, `treeRank` takes countable
ordinal values (`card ≤ ℵ₀`). -/
theorem treeRank_countable (T : LeveledTree) [∀ d, Countable (T.Node d)]
    (hEmpty : IsEmpty T.Branch) (x : T.AnyNode) :
    IsCountableOrd (treeRank T hEmpty x) := by
  have hwf : WellFounded (StepRel T) := (wellFounded_stepRel_iff_isEmpty_branch T).mpr hEmpty
  have : Countable T.AnyNode := inferInstance
  refine hwf.induction (C := fun a => IsCountableOrd (treeRank T hEmpty a)) x fun a ih => ?_
  unfold treeRank
  rw [@WellFounded.rank_eq T.AnyNode (StepRel T) _ a]
  refine isCountableOrd_iSup (fun b : { b // StepRel T b a } =>
    Order.succ (treeRank T hEmpty b.1)) (fun b => ?_)
  exact isCountableOrd_succ (ih b.1 b.2)

/-- `treeRank` strictly decreases from parent to child. -/
theorem treeRank_lt_parent (T : LeveledTree) (hEmpty : IsEmpty T.Branch)
    {d : ℕ} (y : T.Node (d + 1)) :
    treeRank T hEmpty ⟨d + 1, y⟩ < treeRank T hEmpty ⟨d, T.parent y⟩ := by
  have hwf : WellFounded (StepRel T) := (wellFounded_stepRel_iff_isEmpty_branch T).mpr hEmpty
  exact @WellFounded.rank_lt_of_rel T.AnyNode _ _ (StepRel T) hwf ⟨d, y, rfl, rfl⟩

/-- `treeRank` strictly decreases along any strict descendant relation `T.StrictDesc`. -/
theorem treeRank_lt_of_strictDesc (T : LeveledTree) (hEmpty : IsEmpty T.Branch)
    {x y : T.AnyNode} (h : T.StrictDesc x y) :
    treeRank T hEmpty y < treeRank T hEmpty x := by
  rcases x with ⟨d₁, x⟩
  rcases y with ⟨d₂, y⟩
  rcases h with ⟨hlt, hle, hres⟩
  dsimp at hlt hle hres
  induction d₂ with
  | zero => omega
  | succ d₂ ih =>
    by_cases h1 : d₁ = d₂
    · subst h1
      rw [T.restrict_parent (le_refl d₁), T.restrict_refl] at hres
      rw [← hres]
      exact treeRank_lt_parent T hEmpty y
    · have hlt' : d₁ < d₂ := by omega
      have hle' : d₁ ≤ d₂ := le_of_lt hlt'
      rw [T.restrict_parent hle'] at hres
      exact lt_trans (treeRank_lt_parent T hEmpty y) (ih (T.parent y) hlt' hle' hres)

/-- Conversely, a strictly decreasing ordinal-valued function on nodes excludes infinite branches. -/
theorem isEmpty_branch_of_decreasing_ord (T : LeveledTree) (f : T.AnyNode → Ordinal.{0})
    (hdec : ∀ (d : ℕ) (y : T.Node (d + 1)), f ⟨d + 1, y⟩ < f ⟨d, T.parent y⟩) :
    IsEmpty T.Branch := by
  refine ⟨fun b => ?_⟩
  have hwf : WellFounded ((· < ·) : Ordinal.{0} → Ordinal.{0} → Prop) := wellFounded_lt
  rw [wellFounded_iff_isEmpty_descending_chain] at hwf
  refine hwf.false ⟨fun d => f ⟨d, b.1 d⟩, fun d => ?_⟩
  have h := hdec d (b.1 (d + 1))
  rwa [b.2 d] at h

end TreeRank

/-! ### 5. Finite `α`-Labeled Graphs and Global Labelings (Section 6.1) -/

section LabeledGraphs

/-- Casting a `Copy` along an equality of `FinGraph`s preserves `.val` of every image vertex. -/
lemma FinGraph.cast_copy_apply {W : Type*} {F : SimpleGraph W}
    {G₁ G₂ : FinGraph} (hG : G₁ = G₂) (u : F.Copy G₁.toSimpleGraph) (x : W) :
    ((hG ▸ u : F.Copy G₂.toSimpleGraph) x).1 = (u x).1 := by
  cases hG; rfl

/-- Restrict a `FinGraph` along any injection `f : Fin m ↪ Fin G.n`. -/
def FinGraph.restrict (G : FinGraph) {m : ℕ} (f : Fin m ↪ Fin G.n) : FinGraph where
  n := m
  adj i j := G.adj (f i) (f j)
  symm i j := G.symm (f i) (f j)
  loopless i := G.loopless (f i)

/-- Canonical strong embedding `(G.restrict f).toSimpleGraph ↪g G.toSimpleGraph`. -/
def FinGraph.restrictEmb (G : FinGraph) {m : ℕ} (f : Fin m ↪ Fin G.n) :
    (G.restrict f).toSimpleGraph ↪g G.toSimpleGraph where
  toFun := f
  inj' := f.injective
  map_rel_iff' := Iff.rfl

/-- Initial-segment restriction of a `FinGraph` to its first `j ≤ G.n` vertices. -/
def FinGraph.prefixRestrict (G : FinGraph) {j : ℕ} (h : j ≤ G.n) : FinGraph :=
  G.restrict (Fin.castLEEmb h)

lemma FinGraph.restrict_comp (G : FinGraph) {m k : ℕ} (f : Fin m ↪ Fin G.n) (g : Fin k ↪ Fin m) :
    (G.restrict f).restrict g = G.restrict (g.trans f) := by
  rw [FinGraph.ext_iff]
  exact ⟨rfl, fun _ _ => rfl⟩

lemma FinGraph.prefixRestrict_trans (G : FinGraph) {j₁ j₂ : ℕ}
    (h₁ : j₁ ≤ j₂) (h₂ : j₂ ≤ G.n) :
    (G.prefixRestrict h₂).prefixRestrict h₁ = G.prefixRestrict (le_trans h₁ h₂) := by
  rw [FinGraph.ext_iff]
  exact ⟨rfl, fun _ _ => rfl⟩

lemma FinGraph.prefixRestrict_self (G : FinGraph) :
    G.prefixRestrict (le_refl G.n) = G := by
  rw [FinGraph.ext_iff]
  exact ⟨rfl, fun _ _ => rfl⟩

lemma FinGraph.prefixRestrict_eq_of_eq (G : FinGraph) {j : ℕ} (h : j ≤ G.n) (heq : j = G.n) :
    G.prefixRestrict h = G := by
  subst heq
  exact G.prefixRestrict_self

/-- Induced `FinGraph` on `Fin n` pulled back from `G : SimpleGraph V` along `e : Fin n ↪ V`. -/
noncomputable def restrictGraph {V : Type*} (G : SimpleGraph V) {n : ℕ} (e : Fin n ↪ V) :
    FinGraph := by
  classical
  exact FinGraph.ofSimpleGraph (G.comap e)

@[simp]
lemma restrictGraph_n {V : Type*} (G : SimpleGraph V) {n : ℕ} (e : Fin n ↪ V) :
    (restrictGraph G e).n = n := rfl

lemma restrictGraph_toSimpleGraph {V : Type*} (G : SimpleGraph V) {n : ℕ} (e : Fin n ↪ V) :
    (restrictGraph G e).toSimpleGraph = G.comap e := by
  classical
  unfold restrictGraph
  exact FinGraph.toSimpleGraph_ofSimpleGraph (G.comap e)

/-- Canonical strong embedding `(restrictGraph G e).toSimpleGraph ↪g G`. -/
noncomputable def restrictGraphEmb {V : Type*} (G : SimpleGraph V) {n : ℕ} (e : Fin n ↪ V) :
    (restrictGraph G e).toSimpleGraph ↪g G where
  toFun := e
  inj' := e.injective
  map_rel_iff' {i j} := by
    rw [restrictGraph_toSimpleGraph]
    rfl

lemma restrictGraph_restrict {V : Type*} (G : SimpleGraph V) {n m : ℕ}
    (e : Fin n ↪ V) (f : Fin m ↪ Fin n) :
    (restrictGraph G e).restrict f = restrictGraph G (f.trans e) := by
  rw [FinGraph.ext_iff]
  refine ⟨rfl, fun i j => ?_⟩
  apply Bool.eq_iff_iff.mpr
  change (restrictGraph G e).toSimpleGraph.Adj (f i) (f j) ↔
    (restrictGraph G (f.trans e)).toSimpleGraph.Adj i j
  rw [restrictGraph_toSimpleGraph, restrictGraph_toSimpleGraph]
  rfl

lemma restrictGraph_prefixRestrict {V : Type*} (G : SimpleGraph V) {n m : ℕ}
    (e : Fin n ↪ V) (h : m ≤ (restrictGraph G e).n) :
    (restrictGraph G e).prefixRestrict h = restrictGraph G ((Fin.castLEEmb h).trans e) :=
  restrictGraph_restrict G e (Fin.castLEEmb h)

lemma restrictGraph_adj_iff_of_eq {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {n : ℕ} {e₁ : Fin n ↪ V₁} {e₂ : Fin n ↪ V₂}
    (h : restrictGraph G₁ e₁ = restrictGraph G₂ e₂) (i j : Fin n) :
    G₁.Adj (e₁ i) (e₁ j) ↔ G₂.Adj (e₂ i) (e₂ j) := by
  have h1 : (restrictGraph G₁ e₁).adj i j = (restrictGraph G₂ e₂).adj i j :=
    (FinGraph.ext_iff.mp h).2 i j
  have h2 : (restrictGraph G₁ e₁).toSimpleGraph.Adj i j ↔
      (restrictGraph G₂ e₂).toSimpleGraph.Adj i j := by
    change (restrictGraph G₁ e₁).adj i j = true ↔ (restrictGraph G₂ e₂).adj i j = true
    rw [h1]
  rwa [restrictGraph_toSimpleGraph, restrictGraph_toSimpleGraph] at h2

lemma FinGraph.prefixRestrict_congr {G₁ G₂ : FinGraph} (h : G₁ = G₂) {j : ℕ}
    (h₁ : j ≤ G₁.n) (h₂ : j ≤ G₂.n) :
    G₁.prefixRestrict h₁ = G₂.prefixRestrict h₂ := by
  subst h; rfl

lemma restrictGraph_of_finGraph (H : FinGraph) {n : ℕ} (e : Fin n ↪ Fin H.n) :
    restrictGraph H.toSimpleGraph e = H.restrict e := by
  rw [FinGraph.ext_iff]
  refine ⟨rfl, fun i j => ?_⟩
  apply Bool.eq_iff_iff.mpr
  change (restrictGraph H.toSimpleGraph e).toSimpleGraph.Adj i j ↔
    (H.restrict e).toSimpleGraph.Adj i j
  rw [restrictGraph_toSimpleGraph]
  rfl

lemma restrictGraph_of_embedding {V : Type*} {G : SimpleGraph V} {H : FinGraph}
    (φ : H.toSimpleGraph ↪g G) :
    restrictGraph G φ.toEmbedding = H := by
  rw [FinGraph.ext_iff]
  refine ⟨rfl, fun i j => ?_⟩
  apply Bool.eq_iff_iff.mpr
  change (restrictGraph G φ.toEmbedding).toSimpleGraph.Adj i j ↔ H.toSimpleGraph.Adj i j
  rw [restrictGraph_toSimpleGraph]
  exact φ.map_adj_iff

/-- A finite `α`-labeled graph (Section 6.1): a concrete `C_f`-free `FinGraph` together with
strictly decreasing `< α` ordinal labels (represented in `α.ToType : Type 0`) on all finite
prefix copies of every `F ∈ C_inf`. -/
structure LabeledFinGraph (C_f : List FinGraph) (C_inf : List (SimpleGraph ℕ))
    (α : Ordinal.{0}) where
  graph : FinGraph
  avoids : AvoidsFin C_f graph.toSimpleGraph
  label : ∀ (i : Fin C_inf.length) (j : ℕ),
    (prefixGraph C_inf[i] j).Copy graph.toSimpleGraph → α.ToType
  dec : ∀ (i : Fin C_inf.length) (j : ℕ)
    (v : (prefixGraph C_inf[i] (j + 1)).Copy graph.toSimpleGraph),
    label i (j + 1) v < label i j (v.comp (prefixStepEmb C_inf[i] j).toCopy)

namespace LabeledFinGraph

variable {C_f : List FinGraph} {C_inf : List (SimpleGraph ℕ)} {α : Ordinal.{0}}

lemma ext {A B : LabeledFinGraph C_f C_inf α}
    (hg : A.graph = B.graph)
    (hl : ∀ (i : Fin C_inf.length) (j : ℕ)
      (u : (prefixGraph C_inf[i] j).Copy A.graph.toSimpleGraph),
      A.label i j u = B.label i j (hg ▸ u)) :
    A = B := by
  rcases A with ⟨gA, avA, lA, dA⟩
  rcases B with ⟨gB, avB, lB, dB⟩
  dsimp only at hg hl
  subst hg
  have hfun : lA = lB := by
    funext i j u
    exact hl i j u
  subst hfun
  rfl

/-- Cast-free extensionality for `LabeledFinGraph`: compare labels on copies with matching `.val`. -/
lemma ext_val {A B : LabeledFinGraph C_f C_inf α}
    (hg : A.graph = B.graph)
    (hl : ∀ (i : Fin C_inf.length) (j : ℕ)
      (u : (prefixGraph C_inf[i] j).Copy A.graph.toSimpleGraph)
      (v : (prefixGraph C_inf[i] j).Copy B.graph.toSimpleGraph),
      (∀ k : Fin j, (u k).1 = (v k).1) → A.label i j u = B.label i j v) :
    A = B := by
  apply LabeledFinGraph.ext hg
  intro i j u
  exact hl i j u (hg ▸ u) (fun k => (FinGraph.cast_copy_apply hg u k).symm)

/-- Cast-free congruence for labels across equal `LabeledFinGraph`s. -/
lemma label_congr {A B : LabeledFinGraph C_f C_inf α} (hAB : A = B)
    (i : Fin C_inf.length) (j : ℕ)
    (u : (prefixGraph C_inf[i] j).Copy A.graph.toSimpleGraph)
    (v : (prefixGraph C_inf[i] j).Copy B.graph.toSimpleGraph)
    (huv : ∀ k : Fin j, (u k).1 = (v k).1) :
    A.label i j u = B.label i j v := by
  subst hAB
  congr 1
  exact SimpleGraph.Copy.ext fun k => Fin.ext (huv k)

/-- Restriction (and renaming) of a `LabeledFinGraph` along an injection `f : Fin m ↪ Fin A.graph.n`. -/
def restrict (A : LabeledFinGraph C_f C_inf α) {m : ℕ} (f : Fin m ↪ Fin A.graph.n) :
    LabeledFinGraph C_f C_inf α where
  graph := A.graph.restrict f
  avoids := avoidsFin_of_embedding (A.graph.restrictEmb f) A.avoids
  label i j u := A.label i j ((A.graph.restrictEmb f).toCopy.comp u)
  dec i j v := A.dec i j ((A.graph.restrictEmb f).toCopy.comp v)

/-- Initial-segment restriction of `A` to its first `j ≤ A.graph.n` vertices. -/
def prefixRestrict (A : LabeledFinGraph C_f C_inf α) {j : ℕ} (h : j ≤ A.graph.n) :
    LabeledFinGraph C_f C_inf α :=
  A.restrict (Fin.castLEEmb h)

/-- Renaming the vertices of `A` along a permutation `e : Fin A.graph.n ≃ Fin A.graph.n`. -/
def rename (A : LabeledFinGraph C_f C_inf α) (e : Fin A.graph.n ≃ Fin A.graph.n) :
    LabeledFinGraph C_f C_inf α :=
  A.restrict e.toEmbedding

lemma restrict_comp (A : LabeledFinGraph C_f C_inf α) {m k : ℕ}
    (f : Fin m ↪ Fin A.graph.n) (g : Fin k ↪ Fin m) :
    (A.restrict f).restrict g = A.restrict (g.trans f) := by
  apply LabeledFinGraph.ext_val (A.graph.restrict_comp f g)
  intro i j u v huv
  dsimp [restrict]
  congr 1
  exact SimpleGraph.Copy.ext fun x => congrArg f (congrArg g (Fin.ext (huv x)))

lemma prefixRestrict_trans (A : LabeledFinGraph C_f C_inf α) {j₁ j₂ : ℕ}
    (h₁ : j₁ ≤ j₂) (h₂ : j₂ ≤ A.graph.n) :
    (A.prefixRestrict h₂).prefixRestrict h₁ = A.prefixRestrict (le_trans h₁ h₂) := by
  apply LabeledFinGraph.ext_val (A.graph.prefixRestrict_trans h₁ h₂)
  intro i j u v huv
  dsimp [prefixRestrict, restrict]
  congr 1
  exact SimpleGraph.Copy.ext fun x => Fin.ext (huv x)

lemma prefixRestrict_self (A : LabeledFinGraph C_f C_inf α) :
    A.prefixRestrict (le_refl A.graph.n) = A := by
  apply LabeledFinGraph.ext_val A.graph.prefixRestrict_self
  intro i j u v huv
  change A.label i j ((A.graph.restrictEmb (Fin.castLEEmb (le_refl A.graph.n))).toCopy.comp u) =
    A.label i j v
  congr 1
  exact SimpleGraph.Copy.ext fun x => Fin.ext (huv x)

lemma prefixRestrict_eq_of_eq (A : LabeledFinGraph C_f C_inf α)
    {j : ℕ} (h : j ≤ A.graph.n) (heq : j = A.graph.n) :
    A.prefixRestrict h = A := by
  subst heq
  exact A.prefixRestrict_self

lemma prefixRestrict_congr {A B : LabeledFinGraph C_f C_inf α} (hAB : A = B)
    {j : ℕ} (hA : j ≤ A.graph.n) (hB : j ≤ B.graph.n) :
    A.prefixRestrict hA = B.prefixRestrict hB := by
  subst hAB; rfl

lemma restrict_congr {A B : LabeledFinGraph C_f C_inf α} (hAB : A = B)
    {m : ℕ} (f₁ : Fin m ↪ Fin A.graph.n) (f₂ : Fin m ↪ Fin B.graph.n)
    (hf : ∀ i : Fin m, (f₁ i).1 = (f₂ i).1) :
    A.restrict f₁ = B.restrict f₂ := by
  subst hAB
  congr 1
  exact Function.Embedding.ext fun i => Fin.ext (hf i)

end LabeledFinGraph

/-- A label-preserving strong embedding between finite `α`-labeled graphs. -/
structure LabeledEmb {C_f : List FinGraph} {C_inf : List (SimpleGraph ℕ)} {α : Ordinal.{0}}
    (A B : LabeledFinGraph C_f C_inf α) where
  emb : A.graph.toSimpleGraph ↪g B.graph.toSimpleGraph
  map_label : ∀ (i : Fin C_inf.length) (j : ℕ)
    (u : (prefixGraph C_inf[i] j).Copy A.graph.toSimpleGraph),
    B.label i j (emb.toCopy.comp u) = A.label i j u

namespace LabeledEmb

variable {C_f : List FinGraph} {C_inf : List (SimpleGraph ℕ)} {α : Ordinal.{0}}

def refl (A : LabeledFinGraph C_f C_inf α) : LabeledEmb A A where
  emb := SimpleGraph.Embedding.refl
  map_label _ _ _ := rfl

def comp {A B C : LabeledFinGraph C_f C_inf α} (g : LabeledEmb B C) (f : LabeledEmb A B) :
    LabeledEmb A C where
  emb := g.emb.comp f.emb
  map_label i j u := by
    have hcomp : (g.emb.comp f.emb).toCopy.comp u = g.emb.toCopy.comp (f.emb.toCopy.comp u) :=
      SimpleGraph.Copy.ext fun _ => rfl
    rw [hcomp, g.map_label, f.map_label]

/-- Canonical labeled strong embedding `A.restrict f → A`. -/
def ofRestrict (A : LabeledFinGraph C_f C_inf α) {m : ℕ} (f : Fin m ↪ Fin A.graph.n) :
    LabeledEmb (A.restrict f) A where
  emb := A.graph.restrictEmb f
  map_label _ _ _ := rfl

/-- Restricting `B` along a labeled strong embedding `f : LabeledEmb A B` recovers `A`. -/
lemma restrict_eq_of_labeledEmb {A B : LabeledFinGraph C_f C_inf α} (f : LabeledEmb A B) :
    B.restrict f.emb.toEmbedding = A := by
  have hg : (B.restrict f.emb.toEmbedding).graph = A.graph := by
    rw [FinGraph.ext_iff]
    refine ⟨rfl, fun x y => ?_⟩
    apply Bool.eq_iff_iff.mpr
    exact f.emb.map_adj_iff
  apply LabeledFinGraph.ext_val hg
  intro i j u v huv
  have hu : (B.graph.restrictEmb f.emb.toEmbedding).toCopy.comp u = f.emb.toCopy.comp v :=
    SimpleGraph.Copy.ext fun x => congrArg f.emb (Fin.ext (huv x))
  change B.label i j ((B.graph.restrictEmb f.emb.toEmbedding).toCopy.comp u) = A.label i j v
  rw [hu, f.map_label]

/-- Construct a `LabeledEmb A B` from an injection `f` whose restriction of `B` equals `A`. -/
def ofRestrictEq {A B : LabeledFinGraph C_f C_inf α} {f : Fin A.graph.n ↪ Fin B.graph.n}
    (h : B.restrict f = A) : LabeledEmb A B where
  emb :=
    { toFun := f
      inj' := f.injective
      map_rel_iff' := fun {x y} => by
        have hg := congrArg LabeledFinGraph.graph h
        have hstep : B.graph.adj (f x) (f y) = A.graph.adj x y := by
          have := (FinGraph.ext_iff.mp hg).2 x y
          exact this
        change B.graph.adj (f x) (f y) = true ↔ A.graph.adj x y = true
        rw [hstep] }
  map_label := fun i j u => by
    have h1 : (B.restrict f).label i j
        { toHom := ⟨fun k => u k, fun {a b} hab => by
            have hg := congrArg LabeledFinGraph.graph h
            have hstep := (FinGraph.ext_iff.mp hg).2 (u a) (u b)
            change (B.restrict f).graph.adj (u a) (u b) = true
            rw [hstep]
            exact u.toHom.map_rel hab⟩
          injective' := u.injective } = A.label i j u :=
      LabeledFinGraph.label_congr h i j _ u (fun _ => rfl)
    exact h1

@[simp]
lemma ofRestrictEq_emb_apply {A B : LabeledFinGraph C_f C_inf α}
    {f : Fin A.graph.n ↪ Fin B.graph.n} (h : B.restrict f = A) (x : Fin A.graph.n) :
    (ofRestrictEq h).emb x = f x := rfl

end LabeledEmb

/-- Closure of `𝒜` under both renaming and taking induced subgraphs (equivalently, under
pullback along all injections `Fin m ↪ Fin A.graph.n`). -/
def ClosedUnderRestrict {C_f : List FinGraph} {C_inf : List (SimpleGraph ℕ)} {α : Ordinal.{0}}
    (𝒜 : Set (LabeledFinGraph C_f C_inf α)) : Prop :=
  ∀ A ∈ 𝒜, ∀ {m : ℕ} (f : Fin m ↪ Fin A.graph.n), A.restrict f ∈ 𝒜

lemma ClosedUnderRestrict.rename {C_f : List FinGraph} {C_inf : List (SimpleGraph ℕ)}
    {α : Ordinal.{0}} {𝒜 : Set (LabeledFinGraph C_f C_inf α)}
    (h : ClosedUnderRestrict 𝒜) {A : LabeledFinGraph C_f C_inf α} (hA : A ∈ 𝒜)
    (e : Fin A.graph.n ≃ Fin A.graph.n) : A.rename e ∈ 𝒜 :=
  h A hA e.toEmbedding

lemma ClosedUnderRestrict.prefixRestrict {C_f : List FinGraph} {C_inf : List (SimpleGraph ℕ)}
    {α : Ordinal.{0}} {𝒜 : Set (LabeledFinGraph C_f C_inf α)}
    (h : ClosedUnderRestrict 𝒜) {A : LabeledFinGraph C_f C_inf α} (hA : A ∈ 𝒜)
    {j : ℕ} (hj : j ≤ A.graph.n) : A.prefixRestrict hj ∈ 𝒜 :=
  h A hA (Fin.castLEEmb hj)

lemma ClosedUnderRestrict.of_labeledEmb {C_f : List FinGraph} {C_inf : List (SimpleGraph ℕ)}
    {α : Ordinal.{0}} {𝒜 : Set (LabeledFinGraph C_f C_inf α)}
    (h : ClosedUnderRestrict 𝒜) {A B : LabeledFinGraph C_f C_inf α} (hB : B ∈ 𝒜)
    (f : LabeledEmb A B) : A ∈ 𝒜 := by
  rw [← LabeledEmb.restrict_eq_of_labeledEmb f]
  exact h B hB f.emb.toEmbedding

/-- For any fixed `H : FinGraph` and `C_inf`, there are only finitely many prefix copies of graphs
in `C_inf` into `H`. -/
lemma finite_prefixCopies (C_inf : List (SimpleGraph ℕ)) (H : FinGraph) :
    Finite (Σ (i : Fin C_inf.length) (j : ℕ), (prefixGraph C_inf[i] j).Copy H.toSimpleGraph) := by
  let enc : (Σ (i : Fin C_inf.length) (j : ℕ), (prefixGraph C_inf[i] j).Copy H.toSimpleGraph) →
      Fin C_inf.length × Fin (H.n + 1) × (Fin (H.n + 1) → Option (Fin H.n)) := fun ⟨i, j, u⟩ =>
    have hj : j ≤ H.n := by
      simpa using Fintype.card_le_of_injective u u.injective
    (i, ⟨j, Nat.lt_succ_of_le hj⟩, fun k => if hk : k.1 < j then some (u ⟨k.1, hk⟩) else none)
  have hinj : Function.Injective enc := by
    rintro ⟨i₁, j₁, u₁⟩ ⟨i₂, j₂, u₂⟩ heq
    have hi : i₁ = i₂ := congrArg Prod.fst heq
    subst hi
    have hj_fin : (⟨j₁, _⟩ : Fin (H.n + 1)) = ⟨j₂, _⟩ := congrArg (fun p => p.2.1) heq
    have hj : j₁ = j₂ := congrArg Fin.val hj_fin
    subst hj
    have hfun := congrArg (fun p => p.2.2) heq
    have hu : u₁ = u₂ := SimpleGraph.Copy.ext fun k => by
      have hk_lt : k.1 < H.n + 1 := by
        have := Fintype.card_le_of_injective u₁ u₁.injective
        simp only [Fintype.card_fin] at this
        omega
      have hk := congrFun hfun ⟨k.1, hk_lt⟩
      simp only [enc, dite_eq_left_of_eq_true (eq_true k.2)] at hk
      exact Option.some.inj hk
    subst hu
    rfl
  exact Finite.of_injective enc hinj

/-- When `α` is a countable ordinal, the type of all finite `α`-labeled graphs is countable. -/
lemma countable_labeledFinGraph (C_f : List FinGraph) (C_inf : List (SimpleGraph ℕ))
    {α : Ordinal.{0}} (hα : IsCountableOrd α) :
    Countable (LabeledFinGraph C_f C_inf α) := by
  have : Countable α.ToType := countable_toType hα
  have : ∀ H : FinGraph,
      Finite (Σ (i : Fin C_inf.length) (j : ℕ), (prefixGraph C_inf[i] j).Copy H.toSimpleGraph) :=
    finite_prefixCopies C_inf
  let emb : LabeledFinGraph C_f C_inf α →
      Σ H : FinGraph,
        (Σ (i : Fin C_inf.length) (j : ℕ), (prefixGraph C_inf[i] j).Copy H.toSimpleGraph) → α.ToType :=
    fun A => ⟨A.graph, fun ⟨i, j, u⟩ => A.label i j u⟩
  have hinj : Function.Injective emb := by
    intro A B heq
    have hg : A.graph = B.graph := congrArg Sigma.fst heq
    apply LabeledFinGraph.ext hg
    intro i j u
    rcases A with ⟨gA, avA, lA, dA⟩
    rcases B with ⟨gB, avB, lB, dB⟩
    dsimp only at hg heq ⊢
    subst hg
    have hf : (fun p : Σ (i : Fin C_inf.length) (j : ℕ), (prefixGraph C_inf[i] j).Copy gA.toSimpleGraph =>
        lA p.1 p.2.1 p.2.2) =
        (fun p => lB p.1 p.2.1 p.2.2) := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
    exact congrFun hf ⟨i, j, u⟩
  exact Function.Injective.countable hinj

/-- A global `α`-labeling on a graph `G : SimpleGraph V`. -/
structure GlobalLabeling (C_f : List FinGraph) (C_inf : List (SimpleGraph ℕ))
    (α : Ordinal.{0}) {V : Type*} (G : SimpleGraph V) where
  avoids : AvoidsFin C_f G
  label : ∀ (i : Fin C_inf.length) (j : ℕ), (prefixGraph C_inf[i] j).Copy G → α.ToType
  dec : ∀ (i : Fin C_inf.length) (j : ℕ) (v : (prefixGraph C_inf[i] (j + 1)).Copy G),
    label i (j + 1) v < label i j (v.comp (prefixStepEmb C_inf[i] j).toCopy)

namespace GlobalLabeling

variable {C_f : List FinGraph} {C_inf : List (SimpleGraph ℕ)} {α : Ordinal.{0}}

/-- Any graph admitting a `GlobalLabeling` avoids both `C_f` and `C_inf`. -/
theorem avoidsGen {V : Type*} {G : SimpleGraph V} (L : GlobalLabeling C_f C_inf α G) :
    AvoidsGen (finInfToGen C_f C_inf) G := by
  rw [avoidsGen_finInfToGen_iff]
  refine ⟨L.avoids, fun F hF ⟨copy⟩ => ?_⟩
  obtain ⟨idx, hidx⟩ := List.mem_iff_getElem.mp hF
  let i : Fin C_inf.length := ⟨idx, hidx.1⟩
  have hFi : C_inf[i] = F := hidx.2
  have copy' : C_inf[i].Copy G := hFi.symm ▸ copy
  have hwf : WellFounded ((· < ·) : α.ToType → α.ToType → Prop) := wellFounded_lt
  rw [wellFounded_iff_isEmpty_descending_chain] at hwf
  refine hwf.false ⟨fun j => L.label i j (copy'.comp (prefixToFull C_inf[i] j).toCopy), fun j => ?_⟩
  dsimp only
  have hstep : (copy'.comp (prefixToFull C_inf[i] (j + 1)).toCopy).comp (prefixStepEmb C_inf[i] j).toCopy =
      copy'.comp (prefixToFull C_inf[i] j).toCopy := SimpleGraph.Copy.ext fun _ => rfl
  rw [← hstep]
  exact L.dec i j (copy'.comp (prefixToFull C_inf[i] (j + 1)).toCopy)

/-- Restrict a `GlobalLabeling` on `G` along an injection `e : Fin n ↪ V` to a `LabeledFinGraph`. -/
noncomputable def restrict {V : Type*} {G : SimpleGraph V} (L : GlobalLabeling C_f C_inf α G)
    {n : ℕ} (e : Fin n ↪ V) : LabeledFinGraph C_f C_inf α where
  graph := restrictGraph G e
  avoids := avoidsFin_of_embedding (restrictGraphEmb G e) L.avoids
  label i j u := L.label i j ((restrictGraphEmb G e).toCopy.comp u)
  dec i j v := L.dec i j ((restrictGraphEmb G e).toCopy.comp v)

/-- Initial-segment restriction of a `GlobalLabeling` on `ℕ` to `Fin n`. -/
noncomputable def prefixRestrict {G : SimpleGraph ℕ} (L : GlobalLabeling C_f C_inf α G) (n : ℕ) :
    LabeledFinGraph C_f C_inf α :=
  L.restrict (⟨Fin.val, Fin.val_injective⟩ : Fin n ↪ ℕ)

/-- Pull back a `GlobalLabeling` along a strong graph embedding `φ : G ↪g H`. -/
def comap {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (L : GlobalLabeling C_f C_inf α H) (φ : G ↪g H) : GlobalLabeling C_f C_inf α G where
  avoids := avoidsFin_of_embedding φ L.avoids
  label i j u := L.label i j (φ.toCopy.comp u)
  dec i j v := L.dec i j (φ.toCopy.comp v)

lemma restrict_restrict {V : Type*} {G : SimpleGraph V} (L : GlobalLabeling C_f C_inf α G)
    {n m : ℕ} (e : Fin n ↪ V) (f : Fin m ↪ Fin n) :
    (L.restrict e).restrict f = L.restrict (f.trans e) := by
  apply LabeledFinGraph.ext_val (restrictGraph_restrict G e f)
  intro i j u v huv
  dsimp [LabeledFinGraph.restrict, restrict]
  congr 1
  exact SimpleGraph.Copy.ext fun k => congrArg e (congrArg f (Fin.ext (huv k)))

lemma prefixRestrict_prefixRestrict {G : SimpleGraph ℕ} (L : GlobalLabeling C_f C_inf α G)
    {j n : ℕ} (h : j ≤ n) :
    (L.prefixRestrict n).prefixRestrict h = L.prefixRestrict j := by
  have h1 := L.restrict_restrict (⟨Fin.val, Fin.val_injective⟩ : Fin n ↪ ℕ) (Fin.castLEEmb h)
  have h2 : (Fin.castLEEmb h).trans (⟨Fin.val, Fin.val_injective⟩ : Fin n ↪ ℕ) =
      (⟨Fin.val, Fin.val_injective⟩ : Fin j ↪ ℕ) := by
    ext k; rfl
  rw [h2] at h1
  exact h1

lemma comap_restrict {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (L : GlobalLabeling C_f C_inf α H) (φ : G ↪g H) {n : ℕ} (e : Fin n ↪ V) :
    (L.comap φ).restrict e = L.restrict (e.trans φ.toEmbedding) := by
  have hg : ((L.comap φ).restrict e).graph = (L.restrict (e.trans φ.toEmbedding)).graph := by
    rw [FinGraph.ext_iff]
    refine ⟨rfl, fun x y => ?_⟩
    apply Bool.eq_iff_iff.mpr
    change (restrictGraph G e).toSimpleGraph.Adj x y ↔
      (restrictGraph H (e.trans φ.toEmbedding)).toSimpleGraph.Adj x y
    rw [restrictGraph_toSimpleGraph, restrictGraph_toSimpleGraph]
    exact φ.map_adj_iff.symm
  apply LabeledFinGraph.ext_val hg
  intro i j u v huv
  dsimp [comap, restrict]
  congr 1
  exact SimpleGraph.Copy.ext fun k => congrArg φ (congrArg e (Fin.ext (huv k)))

/-- Lift a `LabeledFinGraph` `A` directly to a `GlobalLabeling` on `A.graph.toSimpleGraph`. -/
def ofLabeledFinGraph (A : LabeledFinGraph C_f C_inf α) :
    GlobalLabeling C_f C_inf α A.graph.toSimpleGraph where
  avoids := A.avoids
  label := A.label
  dec := A.dec

lemma ofLabeledFinGraph_restrict (A : LabeledFinGraph C_f C_inf α)
    {m : ℕ} (f : Fin m ↪ Fin A.graph.n) :
    (ofLabeledFinGraph A).restrict f = A.restrict f := by
  apply LabeledFinGraph.ext_val (restrictGraph_of_finGraph A.graph f)
  intro i j u v huv
  dsimp [ofLabeledFinGraph, restrict, LabeledFinGraph.restrict]
  congr 1
  exact SimpleGraph.Copy.ext fun k => congrArg f (Fin.ext (huv k))

end GlobalLabeling

/-- The prefix copy tree for `F : SimpleGraph ℕ` into `G : SimpleGraph V`:
level `j` consists of copies `(prefixGraph F j).Copy G`, and `parent` restricts from `j + 1` to `j`. -/
def PrefixCopyTree (F : SimpleGraph ℕ) {V : Type} (G : SimpleGraph V) : LeveledTree where
  Node j := (prefixGraph F j).Copy G
  parent v := v.comp (prefixStepEmb F _).toCopy

lemma countable_prefixCopyTree_node (F : SimpleGraph ℕ) {V : Type} [Countable V]
    (G : SimpleGraph V) (j : ℕ) : Countable ((PrefixCopyTree F G).Node j) := by
  let emb : (prefixGraph F j).Copy G → (Fin j → V) := fun u k => u k
  have hinj : Function.Injective emb := fun u₁ u₂ h =>
    SimpleGraph.Copy.ext fun k => congrFun h k
  exact Function.Injective.countable hinj

/-- `F.Free G` iff `PrefixCopyTree F G` has no infinite branch. -/
theorem free_iff_isEmpty_prefixCopyTree_branch (F : SimpleGraph ℕ) {V : Type} (G : SimpleGraph V) :
    F.Free G ↔ IsEmpty (PrefixCopyTree F G).Branch := by
  constructor
  · intro hfree
    refine ⟨fun b => hfree ⟨?_⟩⟩
    let bj : ∀ j : ℕ, (prefixGraph F j).Copy G := fun j => b.1 j
    let f : ℕ → V := fun k => bj (k + 1) ⟨k, Nat.lt_succ_self k⟩
    have hcompat : ∀ (j : ℕ) (k : Fin j), bj j k = f k.1 := by
      intro j
      induction j with
      | zero => intro k; exact Fin.elim0 k
      | succ j ih =>
        intro k
        by_cases hk : k.1 < j
        · have hp : (bj (j + 1)).comp (prefixStepEmb F j).toCopy = bj j := b.2 j
          have h1 : bj (j + 1) k = bj j ⟨k.1, hk⟩ :=
            congrArg (fun c : (prefixGraph F j).Copy G => c ⟨k.1, hk⟩) hp
          rw [h1, ih ⟨k.1, hk⟩]
        · have hkeq : k = ⟨j, Nat.lt_succ_self j⟩ :=
            Fin.ext (Nat.eq_of_lt_succ_of_not_lt k.2 hk)
          subst hkeq
          rfl
    have hinj : Function.Injective f := by
      intro a b' hab
      let j := max a b' + 1
      have ha : a < j := by omega
      have hb' : b' < j := by omega
      have h1 : bj j ⟨a, ha⟩ = bj j ⟨b', hb'⟩ := by
        rw [hcompat j ⟨a, ha⟩, hcompat j ⟨b', hb'⟩, hab]
      exact congrArg Fin.val ((bj j).injective h1)
    have hhom : ∀ {a b' : ℕ}, F.Adj a b' → G.Adj (f a) (f b') := by
      intro a b' hadj
      let j := max a b' + 1
      have ha : a < j := by omega
      have hb' : b' < j := by omega
      rw [← hcompat j ⟨a, ha⟩, ← hcompat j ⟨b', hb'⟩]
      exact (bj j).toHom.map_rel hadj
    exact ⟨⟨f, @hhom⟩, hinj⟩
  · intro hEmpty ⟨copy⟩
    refine hEmpty.false ⟨fun j => copy.comp (prefixToFull F j).toCopy, fun j => ?_⟩
    exact SimpleGraph.Copy.ext fun _ => rfl

/-- Every countable `(C_f, C_inf)`-free graph admits a global `α`-labeling for some nonzero
countable ordinal `α`. -/
theorem exists_globalLabeling_of_avoidsGen (C_f : List FinGraph) (C_inf : List (SimpleGraph ℕ))
    {V : Type} [Countable V] (G : SimpleGraph V) (hG : AvoidsGen (finInfToGen C_f C_inf) G) :
    ∃ (α : Ordinal.{0}), 0 < α ∧ IsCountableOrd α ∧ Nonempty (GlobalLabeling C_f C_inf α G) := by
  have ⟨hf, hi⟩ := (avoidsGen_finInfToGen_iff C_f C_inf G).mp hG
  have hEmpty : ∀ i : Fin C_inf.length, IsEmpty (PrefixCopyTree C_inf[i] G).Branch := fun i =>
    (free_iff_isEmpty_prefixCopyTree_branch C_inf[i] G).mp (hi C_inf[i] (List.getElem_mem i.2))
  have : ∀ (i : Fin C_inf.length) (j : ℕ), Countable ((PrefixCopyTree C_inf[i] G).Node j) :=
    fun i j => countable_prefixCopyTree_node C_inf[i] G j
  let rk : (Σ i : Fin C_inf.length, (PrefixCopyTree C_inf[i] G).AnyNode) → Ordinal.{0} :=
    fun ⟨i, x⟩ => treeRank (PrefixCopyTree C_inf[i] G) (hEmpty i) x
  have hrk_cnt : ∀ p, IsCountableOrd (rk p) := fun ⟨i, x⟩ =>
    treeRank_countable (PrefixCopyTree C_inf[i] G) (hEmpty i) x
  obtain ⟨α, hα_pos, hα_cnt, hα_lt⟩ := exists_strict_upper_bound_countable rk hrk_cnt
  refine ⟨α, hα_pos, hα_cnt, ⟨{
    avoids := hf
    label := fun i j u => Ordinal.ToType.mk ⟨rk ⟨i, ⟨j, u⟩⟩, hα_lt ⟨i, ⟨j, u⟩⟩⟩
    dec := fun i j v => by
      change Ordinal.ToType.mk ⟨rk ⟨i, ⟨j + 1, v⟩⟩, _⟩ <
        Ordinal.ToType.mk ⟨rk ⟨i, ⟨j, v.comp (prefixStepEmb C_inf[i] j).toCopy⟩⟩, _⟩
      rw [OrderIso.lt_iff_lt]
      exact treeRank_lt_parent (PrefixCopyTree C_inf[i] G) (hEmpty i) v
  }⟩⟩

end LabeledGraphs

/-! ### 6. Failure Tree and Section 6.2 Characterization -/

section FailureTreeSection

variable (C_f : List FinGraph) (C_inf : List (SimpleGraph ℕ)) {α : Ordinal.{0}}

/-- Level-`n` node of the failure tree `FailureTree C_f C_inf 𝒜 enum β` (Section 6.1). -/
structure FailureNode (𝒜 : Set (LabeledFinGraph C_f C_inf α)) (enum : 𝒜 ↪ ℕ)
    (β : Ordinal.{0}) (n : ℕ) where
  base : LabeledFinGraph C_f C_inf β
  base_size : base.graph.n = n
  mu : ∀ (A : 𝒜), enum A < n → (h : A.1.graph.n ≤ base.graph.n) →
    base.graph.prefixRestrict h = A.1.graph → β.ToType
  mu_dec : ∀ (A A' : 𝒜) (he : enum A < n) (he' : enum A' < n)
    (h : A.1.graph.n ≤ base.graph.n) (h' : A'.1.graph.n ≤ base.graph.n)
    (hg : base.graph.prefixRestrict h = A.1.graph)
    (hg' : base.graph.prefixRestrict h' = A'.1.graph)
    (hlt : A.1.graph.n < A'.1.graph.n),
    A'.1.prefixRestrict (le_of_lt hlt) = A.1 →
    mu A' he' h' hg' < mu A he h hg

/-- The failure tree `D(𝒜, β)` as a `LeveledTree` (Section 6.1). -/
def FailureTree (𝒜 : Set (LabeledFinGraph C_f C_inf α)) (enum : 𝒜 ↪ ℕ)
    (β : Ordinal.{0}) : LeveledTree where
  Node := FailureNode C_f C_inf 𝒜 enum β
  parent {n} x :=
    have hn : n ≤ x.base.graph.n := by have := x.base_size; omega
    { base := x.base.prefixRestrict hn
      base_size := rfl
      mu := fun A he h hg =>
        x.mu A (Nat.lt_succ_of_lt he) (le_trans h hn)
          (by rw [← x.base.graph.prefixRestrict_trans h hn]; exact hg)
      mu_dec := fun A A' he he' h h' hg hg' hlt hpref =>
        x.mu_dec A A' (Nat.lt_succ_of_lt he) (Nat.lt_succ_of_lt he')
          (le_trans h hn) (le_trans h' hn)
          (by rw [← x.base.graph.prefixRestrict_trans h hn]; exact hg)
          (by rw [← x.base.graph.prefixRestrict_trans h' hn]; exact hg')
          hlt hpref }

lemma FailureNode.ext {𝒜 : Set (LabeledFinGraph C_f C_inf α)} {enum : 𝒜 ↪ ℕ} {β : Ordinal.{0}}
    {n : ℕ} {x y : FailureNode C_f C_inf 𝒜 enum β n}
    (hbase : x.base = y.base)
    (hmu : ∀ (A : 𝒜) (he : enum A < n)
      (hx : A.1.graph.n ≤ x.base.graph.n) (hy : A.1.graph.n ≤ y.base.graph.n)
      (hgx : x.base.graph.prefixRestrict hx = A.1.graph)
      (hgy : y.base.graph.prefixRestrict hy = A.1.graph),
      x.mu A he hx hgx = y.mu A he hy hgy) :
    x = y := by
  rcases x with ⟨bx, sx, mx, dx⟩
  rcases y with ⟨by_, sy, my, dy⟩
  dsimp only at hbase hmu
  subst hbase
  have hm : mx = my := by
    funext A he h hg
    exact hmu A he h h hg hg
  subst hm
  rfl

lemma FailureNode.mu_congr {𝒜 : Set (LabeledFinGraph C_f C_inf α)} {enum : 𝒜 ↪ ℕ}
    {β : Ordinal.{0}} {n : ℕ} {x y : FailureNode C_f C_inf 𝒜 enum β n} (hxy : x = y)
    (A : 𝒜) (he : enum A < n)
    (hx : A.1.graph.n ≤ x.base.graph.n) (hy : A.1.graph.n ≤ y.base.graph.n)
    (hgx : x.base.graph.prefixRestrict hx = A.1.graph)
    (hgy : y.base.graph.prefixRestrict hy = A.1.graph) :
    x.mu A he hx hgx = y.mu A he hy hgy := by
  subst hxy; rfl

/-- Every level of `FailureTree` is countable whenever `β` is a countable ordinal. -/
lemma countable_failureNode (𝒜 : Set (LabeledFinGraph C_f C_inf α)) (enum : 𝒜 ↪ ℕ)
    {β : Ordinal.{0}} (hβ : IsCountableOrd β) (n : ℕ) :
    Countable (FailureNode C_f C_inf 𝒜 enum β n) := by
  classical
  have : Countable (LabeledFinGraph C_f C_inf β) := countable_labeledFinGraph C_f C_inf hβ
  have : Countable β.ToType := countable_toType hβ
  have : Finite { A : 𝒜 // enum A < n } :=
    Finite.of_injective (fun A : { A : 𝒜 // enum A < n } => (⟨enum A.1, A.2⟩ : Fin n))
      (fun A₁ A₂ h => Subtype.ext (enum.injective (congrArg Fin.val h)))
  let enc : FailureNode C_f C_inf 𝒜 enum β n →
      LabeledFinGraph C_f C_inf β × ({ A : 𝒜 // enum A < n } → Option β.ToType) := fun x =>
    (x.base, fun A =>
      if h : A.1.1.graph.n ≤ x.base.graph.n then
        if hg : x.base.graph.prefixRestrict h = A.1.1.graph then
          some (x.mu A.1 A.2 h hg)
        else none
      else none)
  have hinj : Function.Injective enc := by
    intro x y heq
    have hb : x.base = y.base := congrArg Prod.fst heq
    apply FailureNode.ext C_f C_inf hb
    intro A he hx hy hgx hgy
    have hf := congrFun (congrArg Prod.snd heq) ⟨A, he⟩
    simp only [enc, dite_eq_left_of_eq_true (eq_true hx),
      dite_eq_left_of_eq_true (eq_true hgx),
      dite_eq_left_of_eq_true (eq_true hy),
      dite_eq_left_of_eq_true (eq_true hgy)] at hf
    exact Option.some.inj hf
  exact Function.Injective.countable hinj

/-- A graph `G : SimpleGraph V` is liftable to `𝒜` if it admits a global `α`-labeling all of
whose finite restrictions belong to `𝒜`. -/
def LiftableTo (𝒜 : Set (LabeledFinGraph C_f C_inf α)) {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ L : GlobalLabeling C_f C_inf α G, ∀ (n : ℕ) (e : Fin n ↪ V), L.restrict e ∈ 𝒜

/-- Under restriction closure, liftability of a graph on `ℕ` is equivalent to having a global
labeling whose initial-segment restrictions all lie in `𝒜`. -/
lemma liftableTo_nat_iff_prefix {𝒜 : Set (LabeledFinGraph C_f C_inf α)}
    (hres : ClosedUnderRestrict 𝒜) (G : SimpleGraph ℕ) :
    LiftableTo C_f C_inf 𝒜 G ↔
      ∃ L : GlobalLabeling C_f C_inf α G, ∀ n : ℕ, L.prefixRestrict n ∈ 𝒜 := by
  constructor
  · rintro ⟨L, hL⟩
    exact ⟨L, fun n => hL n ⟨Fin.val, Fin.val_injective⟩⟩
  · rintro ⟨L, hL⟩
    refine ⟨L, fun n e => ?_⟩
    let N : ℕ := (Finset.univ.image e).sup id + 1
    have hlt : ∀ k : Fin n, e k < N := fun k => by
      have hle : e k ≤ (Finset.univ.image e).sup id :=
        Finset.le_sup (f := id) (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩)
      omega
    let e' : Fin n ↪ Fin N := ⟨fun k => ⟨e k, hlt k⟩, fun a b h => e.injective (congrArg Fin.val h)⟩
    have hcomp : e'.trans (⟨Fin.val, Fin.val_injective⟩ : Fin N ↪ ℕ) = e := by
      ext k; rfl
    have heq : (L.prefixRestrict N).restrict e' = L.restrict e := by
      change (L.restrict (⟨Fin.val, Fin.val_injective⟩ : Fin N ↪ ℕ)).restrict e' = L.restrict e
      rw [GlobalLabeling.restrict_restrict, hcomp]
    rw [← heq]
    exact hres (L.prefixRestrict N) (hL N) e'

/-- The lifting tree of `G : SimpleGraph ℕ` into `𝒜` (Section 6.2): level `n` consists of all
`A ∈ 𝒜` whose underlying graph equals `restrictGraph G (Fin.val : Fin n ↪ ℕ)`. -/
noncomputable def LiftTree (𝒜 : Set (LabeledFinGraph C_f C_inf α)) (hres : ClosedUnderRestrict 𝒜)
    (G : SimpleGraph ℕ) : LeveledTree where
  Node n := { A : LabeledFinGraph C_f C_inf α //
    A ∈ 𝒜 ∧ A.graph = restrictGraph G (⟨Fin.val, Fin.val_injective⟩ : Fin n ↪ ℕ) }
  parent {n} x :=
    have hn : n ≤ x.1.graph.n := by rw [x.2.2]; exact Nat.le_succ n
    ⟨x.1.prefixRestrict hn, hres.prefixRestrict x.2.1 hn, by
      change x.1.graph.prefixRestrict hn = _
      have h1 : x.1.graph.prefixRestrict hn =
          (restrictGraph G (⟨Fin.val, Fin.val_injective⟩ : Fin (n + 1) ↪ ℕ)).prefixRestrict
            (show n ≤ (restrictGraph G (⟨Fin.val, Fin.val_injective⟩ : Fin (n + 1) ↪ ℕ)).n from
              Nat.le_succ n) :=
        FinGraph.prefixRestrict_congr x.2.2 hn _
      rw [h1, restrictGraph_prefixRestrict]
      congr 1⟩

lemma countable_liftTree_node (hα : IsCountableOrd α)
    (𝒜 : Set (LabeledFinGraph C_f C_inf α)) (hres : ClosedUnderRestrict 𝒜)
    (G : SimpleGraph ℕ) (n : ℕ) :
    Countable ((LiftTree C_f C_inf 𝒜 hres G).Node n) := by
  have : Countable (LabeledFinGraph C_f C_inf α) := countable_labeledFinGraph C_f C_inf hα
  exact inferInstanceAs (Countable { A : LabeledFinGraph C_f C_inf α // _ })

/-- Compatibility of a one-step prefix-compatible family of `LabeledFinGraph`s over arbitrary
`m ≤ n`. -/
lemma prefixFamily_compat_le {γ : Ordinal.{0}}
    (fam : ℕ → LabeledFinGraph C_f C_inf γ)
    (hsize : ∀ n : ℕ, (fam n).graph.n = n)
    (hcompat : ∀ n : ℕ,
      (fam (n + 1)).prefixRestrict (show n ≤ (fam (n + 1)).graph.n by rw [hsize (n + 1)]; exact Nat.le_succ n) = fam n)
    {m n : ℕ} (h : m ≤ n) :
    (fam n).prefixRestrict (show m ≤ (fam n).graph.n by rw [hsize n]; exact h) = fam m := by
  induction n with
  | zero =>
    have hm : m = 0 := by omega
    subst hm
    exact (fam 0).prefixRestrict_eq_of_eq _ (hsize 0).symm
  | succ n ih =>
    by_cases hmn : m ≤ n
    · have h1 := hcompat n
      have h2 := ih hmn
      have hstep : ((fam (n + 1)).prefixRestrict (show n ≤ (fam (n + 1)).graph.n by rw [hsize (n + 1)]; exact Nat.le_succ n)).prefixRestrict
          (show m ≤ ((fam (n + 1)).prefixRestrict _).graph.n from hmn) =
          (fam n).prefixRestrict (show m ≤ (fam n).graph.n by rw [hsize n]; exact hmn) :=
        LabeledFinGraph.prefixRestrict_congr h1 _ _
      rw [LabeledFinGraph.prefixRestrict_trans] at hstep
      exact hstep.trans h2
    · have heq : m = n + 1 := by omega
      subst heq
      exact (fam (n + 1)).prefixRestrict_eq_of_eq _ (hsize (n + 1)).symm

/-- Helper: pull back a `Copy` into `G : SimpleGraph ℕ` whose range is bounded by `N` into a
`FinGraph` equal to `restrictGraph G (Fin.val : Fin N ↪ ℕ)`. -/
def pullCopyIntoPrefix {W : Type*} {F : SimpleGraph W} {G : SimpleGraph ℕ}
    {H : FinGraph} {N : ℕ}
    (hH : H = restrictGraph G (⟨Fin.val, Fin.val_injective⟩ : Fin N ↪ ℕ))
    (u : F.Copy G) (hlt : ∀ k : W, u k < N) :
    F.Copy H.toSimpleGraph where
  toHom :=
    { toFun := fun k => ⟨u k, by rw [hH]; exact hlt k⟩
      map_rel' := fun {a b} hadj => by
        have h1 : (restrictGraph G ⟨Fin.val, Fin.val_injective⟩).toSimpleGraph.Adj
            ⟨u a, hlt a⟩ ⟨u b, hlt b⟩ := by
          rw [restrictGraph_toSimpleGraph]
          exact u.toHom.map_rel hadj
        have heq_adj : H.adj ⟨u a, by rw [hH]; exact hlt a⟩ ⟨u b, by rw [hH]; exact hlt b⟩ =
            (restrictGraph G ⟨Fin.val, Fin.val_injective⟩).adj ⟨u a, hlt a⟩ ⟨u b, hlt b⟩ := by
          subst hH; rfl
        change H.adj _ _ = true
        rw [heq_adj]
        exact h1 }
  injective' := fun a b h => u.injective (congrArg Fin.val h)

/-- Helper: given a compatible family of labeled graphs on `Fin n` matching `G`'s initial
segments, patch them together into a `GlobalLabeling` on `G`. -/
noncomputable def globalLabelingOfPrefixFamily {γ : Ordinal.{0}} (G : SimpleGraph ℕ)
    (fam : ℕ → LabeledFinGraph C_f C_inf γ)
    (hgraph : ∀ n : ℕ, (fam n).graph = restrictGraph G (⟨Fin.val, Fin.val_injective⟩ : Fin n ↪ ℕ))
    (hcompat : ∀ n : ℕ,
      (fam (n + 1)).prefixRestrict (show n ≤ (fam (n + 1)).graph.n by rw [hgraph (n + 1)]; exact Nat.le_succ n) = fam n) :
    GlobalLabeling C_f C_inf γ G := by
  have hsize : ∀ n : ℕ, (fam n).graph.n = n := fun n => by rw [hgraph n]; rfl
  have hcompat_le : ∀ {m n : ℕ} (h : m ≤ n),
      (fam n).prefixRestrict (show m ≤ (fam n).graph.n by rw [hsize n]; exact h) = fam m :=
    prefixFamily_compat_le C_f C_inf fam hsize hcompat
  have hpull_indep : ∀ {i : Fin C_inf.length} {j : ℕ} (u : (prefixGraph C_inf[i] j).Copy G)
      (N₁ N₂ : ℕ) (h₁ : ∀ k, u k < N₁) (h₂ : ∀ k, u k < N₂),
      (fam N₁).label i j (pullCopyIntoPrefix (hgraph N₁) u h₁) =
      (fam N₂).label i j (pullCopyIntoPrefix (hgraph N₂) u h₂) := by
    intro i j u N₁ N₂ h₁ h₂
    suffices hle : ∀ (M₁ M₂ : ℕ) (hM : M₁ ≤ M₂) (hm₁ : ∀ k, u k < M₁) (hm₂ : ∀ k, u k < M₂),
        (fam M₁).label i j (pullCopyIntoPrefix (hgraph M₁) u hm₁) =
        (fam M₂).label i j (pullCopyIntoPrefix (hgraph M₂) u hm₂) by
      have hmax : ∀ k, u k < max N₁ N₂ := fun k => lt_of_lt_of_le (h₁ k) (le_max_left _ _)
      rw [hle N₁ (max N₁ N₂) (le_max_left _ _) h₁ hmax,
          hle N₂ (max N₁ N₂) (le_max_right _ _) h₂ hmax]
    intro M₁ M₂ hM hm₁ hm₂
    have hc := hcompat_le hM
    have hstep := LabeledFinGraph.label_congr hc i j
      (pullCopyIntoPrefix (by rw [hc]; exact hgraph M₁) u hm₁)
      (pullCopyIntoPrefix (hgraph M₁) u hm₁)
      (fun _ => rfl)
    rw [← hstep]
    dsimp [LabeledFinGraph.prefixRestrict, LabeledFinGraph.restrict]
    congr 1
  let bound : ∀ {j : ℕ} (f : Fin j → ℕ), ℕ := fun f => (Finset.univ.image f).sup id + 1
  have hbound : ∀ {j : ℕ} (f : Fin j → ℕ) (k : Fin j), f k < bound f := fun f k => by
    have hle : f k ≤ (Finset.univ.image f).sup id :=
      Finset.le_sup (f := id) (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩)
    dsimp [bound]
    omega
  refine {
    avoids := fun F hF ⟨c⟩ =>
      (fam (bound c)).avoids F hF ⟨pullCopyIntoPrefix (hgraph (bound c)) c (hbound c)⟩
    label := fun i j u => (fam (bound u)).label i j (pullCopyIntoPrefix (hgraph (bound u)) u (hbound u))
    dec := fun i j v => by
      let N := bound v
      have hlt_v : ∀ k, v k < N := hbound v
      have hlt_u : ∀ k, (v.comp (prefixStepEmb C_inf[i] j).toCopy) k < N := fun k =>
        hlt_v ((prefixStepEmb C_inf[i] j) k)
      rw [hpull_indep (v.comp (prefixStepEmb C_inf[i] j).toCopy) _ N _ hlt_u]
      have hcomp_eq : (pullCopyIntoPrefix (hgraph N) v hlt_v).comp (prefixStepEmb C_inf[i] j).toCopy =
          pullCopyIntoPrefix (hgraph N) (v.comp (prefixStepEmb C_inf[i] j).toCopy) hlt_u :=
        SimpleGraph.Copy.ext fun _ => Fin.ext rfl
      rw [← hcomp_eq]
      exact (fam N).dec i j (pullCopyIntoPrefix (hgraph N) v hlt_v)
  }

lemma globalLabelingOfPrefixFamily_prefixRestrict {γ : Ordinal.{0}} (G : SimpleGraph ℕ)
    (fam : ℕ → LabeledFinGraph C_f C_inf γ)
    (hgraph : ∀ n : ℕ, (fam n).graph = restrictGraph G (⟨Fin.val, Fin.val_injective⟩ : Fin n ↪ ℕ))
    (hcompat : ∀ n : ℕ,
      (fam (n + 1)).prefixRestrict (show n ≤ (fam (n + 1)).graph.n by rw [hgraph (n + 1)]; exact Nat.le_succ n) = fam n)
    (n : ℕ) :
    (globalLabelingOfPrefixFamily C_f C_inf G fam hgraph hcompat).prefixRestrict n = fam n := by
  have hsize : ∀ m : ℕ, (fam m).graph.n = m := fun m => by rw [hgraph m]; rfl
  have hcompat_le : ∀ {m₁ m₂ : ℕ} (h : m₁ ≤ m₂),
      (fam m₂).prefixRestrict (show m₁ ≤ (fam m₂).graph.n by rw [hsize m₂]; exact h) = fam m₁ :=
    prefixFamily_compat_le C_f C_inf fam hsize hcompat
  apply LabeledFinGraph.ext_val (hgraph n).symm
  intro i j u v huv
  dsimp [GlobalLabeling.prefixRestrict, GlobalLabeling.restrict, globalLabelingOfPrefixFamily]
  set uG : (prefixGraph C_inf[i] j).Copy G :=
    (restrictGraphEmb G ⟨Fin.val, Fin.val_injective⟩).toCopy.comp u
  set B : ℕ := (Finset.univ.image uG).sup id + 1
  have hB : ∀ k, uG k < B := fun k => by
    have hle : uG k ≤ (Finset.univ.image uG).sup id :=
      Finset.le_sup (f := id) (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩)
    omega
  have hn : ∀ k, uG k < n := fun k => (u k).2
  have hle_eq : ∀ (M₁ M₂ : ℕ) (hM : M₁ ≤ M₂) (hm₁ : ∀ k, uG k < M₁) (hm₂ : ∀ k, uG k < M₂),
      (fam M₁).label i j (pullCopyIntoPrefix (hgraph M₁) uG hm₁) =
      (fam M₂).label i j (pullCopyIntoPrefix (hgraph M₂) uG hm₂) := by
    intro M₁ M₂ hM hm₁ hm₂
    have hc := hcompat_le hM
    have hstep := LabeledFinGraph.label_congr hc i j
      (pullCopyIntoPrefix (by rw [hc]; exact hgraph M₁) uG hm₁)
      (pullCopyIntoPrefix (hgraph M₁) uG hm₁)
      (fun _ => rfl)
    rw [← hstep]
    dsimp [LabeledFinGraph.prefixRestrict, LabeledFinGraph.restrict]
    congr 1
  have hmax : ∀ k, uG k < max B n := fun k => lt_of_lt_of_le (hB k) (le_max_left _ _)
  have hBn : (fam B).label i j (pullCopyIntoPrefix (hgraph B) uG hB) =
      (fam n).label i j (pullCopyIntoPrefix (hgraph n) uG hn) := by
    rw [hle_eq B (max B n) (le_max_left _ _) hB hmax,
        hle_eq n (max B n) (le_max_right _ _) hn hmax]
  refine hBn.trans ?_
  congr 1
  exact SimpleGraph.Copy.ext fun k => Fin.ext (huv k)

/-- **Section 6.2 Theorem**: Under `IsCountableOrd α` and `ClosedUnderRestrict 𝒜`, the failure
trees `FailureTree C_f C_inf 𝒜 enum β` are well-founded for all nonzero countable ordinals `β`
if and only if every `(C_f, C_inf)`-free graph on `ℕ` is liftable to `𝒜`. -/
theorem failureTree_wellFounded_iff_all_liftable
    (hα : IsCountableOrd α)
    (𝒜 : Set (LabeledFinGraph C_f C_inf α))
    (hres : ClosedUnderRestrict 𝒜)
    (enum : 𝒜 ↪ ℕ) :
    (∀ (β : Ordinal.{0}), 0 < β → IsCountableOrd β →
        IsEmpty (FailureTree C_f C_inf 𝒜 enum β).Branch) ↔
      (∀ G : SimpleGraph ℕ, AvoidsGen (finInfToGen C_f C_inf) G → LiftableTo C_f C_inf 𝒜 G) := by
  constructor
  · intro hwf G hG
    by_contra hnot
    have hLiftEmpty : IsEmpty (LiftTree C_f C_inf 𝒜 hres G).Branch := by
      refine ⟨fun b => hnot ?_⟩
      rw [liftableTo_nat_iff_prefix C_f C_inf hres]
      let fam : ∀ n : ℕ, LabeledFinGraph C_f C_inf α := fun n => (b.1 n).1
      have hgraph : ∀ n : ℕ, (fam n).graph = restrictGraph G ⟨Fin.val, Fin.val_injective⟩ :=
        fun n => (b.1 n).2.2
      have hcompat : ∀ n : ℕ,
          (fam (n + 1)).prefixRestrict (show n ≤ (fam (n + 1)).graph.n by rw [hgraph (n + 1)]; exact Nat.le_succ n) = fam n :=
        fun n => by simpa [LiftTree] using congrArg Subtype.val (b.2 n)
      refine ⟨globalLabelingOfPrefixFamily C_f C_inf G fam hgraph hcompat, fun n => ?_⟩
      rw [globalLabelingOfPrefixFamily_prefixRestrict]
      exact (b.1 n).2.1
    have ⟨hf, hi⟩ := (avoidsGen_finInfToGen_iff C_f C_inf G).mp hG
    have hPrefEmpty : ∀ i : Fin C_inf.length, IsEmpty (PrefixCopyTree C_inf[i] G).Branch := fun i =>
      (free_iff_isEmpty_prefixCopyTree_branch C_inf[i] G).mp (hi C_inf[i] (List.getElem_mem i.2))
    have : ∀ (i : Fin C_inf.length) (j : ℕ), Countable ((PrefixCopyTree C_inf[i] G).Node j) :=
      fun i j => countable_prefixCopyTree_node C_inf[i] G j
    have : ∀ n : ℕ, Countable ((LiftTree C_f C_inf 𝒜 hres G).Node n) :=
      fun n => countable_liftTree_node C_f C_inf hα 𝒜 hres G n
    let allRanks :
        (Σ i : Fin C_inf.length, (PrefixCopyTree C_inf[i] G).AnyNode) ⊕
        (LiftTree C_f C_inf 𝒜 hres G).AnyNode → Ordinal.{0}
      | Sum.inl ⟨i, x⟩ => treeRank (PrefixCopyTree C_inf[i] G) (hPrefEmpty i) x
      | Sum.inr y => treeRank (LiftTree C_f C_inf 𝒜 hres G) hLiftEmpty y
    have hall_cnt : ∀ z, IsCountableOrd (allRanks z) := by
      rintro (⟨i, x⟩ | y)
      · exact treeRank_countable (PrefixCopyTree C_inf[i] G) (hPrefEmpty i) x
      · exact treeRank_countable (LiftTree C_f C_inf 𝒜 hres G) hLiftEmpty y
    obtain ⟨β, hβ_pos, hβ_cnt, hβ_lt⟩ := exists_strict_upper_bound_countable allRanks hall_cnt
    let L_G : GlobalLabeling C_f C_inf β G :=
      { avoids := hf
        label := fun i j u =>
          Ordinal.ToType.mk ⟨allRanks (Sum.inl ⟨i, ⟨j, u⟩⟩), hβ_lt (Sum.inl ⟨i, ⟨j, u⟩⟩)⟩
        dec := fun i j v => by
          change Ordinal.ToType.mk ⟨allRanks (Sum.inl ⟨i, ⟨j + 1, v⟩⟩), _⟩ <
            Ordinal.ToType.mk ⟨allRanks (Sum.inl ⟨i, ⟨j, v.comp (prefixStepEmb C_inf[i] j).toCopy⟩⟩), _⟩
          rw [OrderIso.lt_iff_lt]
          exact treeRank_lt_parent (PrefixCopyTree C_inf[i] G) (hPrefEmpty i) v }
    have hAg_of_hg : ∀ {n : ℕ} {A : 𝒜} (h : A.1.graph.n ≤ (L_G.prefixRestrict n).graph.n),
        (L_G.prefixRestrict n).graph.prefixRestrict h = A.1.graph →
        A.1.graph = restrictGraph G (⟨Fin.val, Fin.val_injective⟩ : Fin A.1.graph.n ↪ ℕ) := by
      intro n A h hg
      rw [← hg]
      have h1 := restrictGraph_prefixRestrict G (⟨Fin.val, Fin.val_injective⟩ : Fin n ↪ ℕ) h
      have h2 : (Fin.castLEEmb h).trans (⟨Fin.val, Fin.val_injective⟩ : Fin n ↪ ℕ) =
          (⟨Fin.val, Fin.val_injective⟩ : Fin A.1.graph.n ↪ ℕ) := by
        ext k; rfl
      exact h1.trans (congrArg (restrictGraph G) h2)
    let hnode : ∀ n : ℕ, FailureNode C_f C_inf 𝒜 enum β n := fun n =>
      { base := L_G.prefixRestrict n
        base_size := rfl
        mu := fun A _ h hg =>
          let nodeA : (LiftTree C_f C_inf 𝒜 hres G).AnyNode :=
            ⟨A.1.graph.n, ⟨A.1, A.2, hAg_of_hg h hg⟩⟩
          Ordinal.ToType.mk ⟨allRanks (Sum.inr nodeA), hβ_lt (Sum.inr nodeA)⟩
        mu_dec := fun A A' _ _ h h' hg hg' hlt hpref => by
          let nodeA : (LiftTree C_f C_inf 𝒜 hres G).AnyNode :=
            ⟨A.1.graph.n, ⟨A.1, A.2, hAg_of_hg h hg⟩⟩
          let nodeA' : (LiftTree C_f C_inf 𝒜 hres G).AnyNode :=
            ⟨A'.1.graph.n, ⟨A'.1, A'.2, hAg_of_hg h' hg'⟩⟩
          change Ordinal.ToType.mk ⟨allRanks (Sum.inr nodeA'), _⟩ <
            Ordinal.ToType.mk ⟨allRanks (Sum.inr nodeA), _⟩
          rw [OrderIso.lt_iff_lt]
          have hdesc : (LiftTree C_f C_inf 𝒜 hres G).StrictDesc nodeA nodeA' := by
            refine ⟨hlt, le_of_lt hlt, ?_⟩
            have hres_eq : ∀ {d₁ d₂ : ℕ} (hle : d₁ ≤ d₂)
                (x : (LiftTree C_f C_inf 𝒜 hres G).Node d₂),
                ((LiftTree C_f C_inf 𝒜 hres G).restrict hle x).1 =
                  x.1.prefixRestrict (show d₁ ≤ x.1.graph.n by rw [x.2.2]; exact hle) := by
              intro d₁ d₂ hle x
              induction d₂ with
              | zero =>
                have hd₁ : d₁ = 0 := by omega
                subst hd₁
                rw [LeveledTree.restrict_refl]
                exact (x.1.prefixRestrict_eq_of_eq _ (by rw [x.2.2]; rfl)).symm
              | succ d₂ ih =>
                by_cases h1 : d₁ ≤ d₂
                · rw [LeveledTree.restrict_parent _ h1, ih h1]
                  exact LabeledFinGraph.prefixRestrict_trans x.1 h1 _
                · have heq : d₁ = d₂ + 1 := by omega
                  subst heq
                  rw [LeveledTree.restrict_refl]
                  exact (x.1.prefixRestrict_eq_of_eq _ (by rw [x.2.2]; rfl)).symm
            apply Subtype.ext
            rw [hres_eq (le_of_lt hlt) nodeA'.2]
            exact hpref
          exact treeRank_lt_of_strictDesc (LiftTree C_f C_inf 𝒜 hres G) hLiftEmpty hdesc }
    refine (hwf β hβ_pos hβ_cnt).false ⟨hnode, fun n => ?_⟩
    apply FailureNode.ext C_f C_inf (L_G.prefixRestrict_prefixRestrict (Nat.le_succ n))
    intro A he hx hy hgx hgy
    rfl
  · intro hall β _ _
    refine ⟨fun b => ?_⟩
    have hbase_parent : ∀ n : ℕ,
        (b.1 (n + 1)).base.prefixRestrict (show n ≤ (b.1 (n + 1)).base.graph.n by rw [(b.1 (n + 1)).base_size]; exact Nat.le_succ n) =
        (b.1 n).base := fun n => by simpa [FailureTree] using congrArg FailureNode.base (b.2 n)
    have hbase_le : ∀ {m n : ℕ} (h : m ≤ n),
        (b.1 n).base.prefixRestrict (show m ≤ (b.1 n).base.graph.n by rw [(b.1 n).base_size]; exact h) = (b.1 m).base :=
      prefixFamily_compat_le C_f C_inf (fun n => (b.1 n).base) (fun n => (b.1 n).base_size) hbase_parent
    have hadj_compat : ∀ {u v m n : ℕ} (hm : max u v < m) (hn : max u v < n),
        (b.1 m).base.graph.adj ⟨u, by rw [(b.1 m).base_size]; omega⟩
          ⟨v, by rw [(b.1 m).base_size]; omega⟩ =
        (b.1 n).base.graph.adj ⟨u, by rw [(b.1 n).base_size]; omega⟩
          ⟨v, by rw [(b.1 n).base_size]; omega⟩ := by
      suffices hle : ∀ {u v M₁ M₂ : ℕ} (hM : M₁ ≤ M₂) (h1 : max u v < M₁),
          (b.1 M₁).base.graph.adj ⟨u, by rw [(b.1 M₁).base_size]; omega⟩
            ⟨v, by rw [(b.1 M₁).base_size]; omega⟩ =
          (b.1 M₂).base.graph.adj ⟨u, by rw [(b.1 M₂).base_size]; omega⟩
            ⟨v, by rw [(b.1 M₂).base_size]; omega⟩ by
        intro u v m n hm hn
        rw [hle (le_max_left m n) hm, hle (le_max_right m n) hn]
      intro u v M₁ M₂ hM h1
      have hc := congrArg LabeledFinGraph.graph (hbase_le hM)
      have hstep := (FinGraph.ext_iff.mp hc).2
        ⟨u, by simp [LabeledFinGraph.prefixRestrict, LabeledFinGraph.restrict, FinGraph.restrict]; omega⟩
        ⟨v, by simp [LabeledFinGraph.prefixRestrict, LabeledFinGraph.restrict, FinGraph.restrict]; omega⟩
      exact hstep.symm
    let G : SimpleGraph ℕ :=
      { Adj := fun u v =>
          (b.1 (max u v + 1)).base.graph.adj
            ⟨u, by rw [(b.1 (max u v + 1)).base_size]; omega⟩
            ⟨v, by rw [(b.1 (max u v + 1)).base_size]; omega⟩ = true
        symm := ⟨fun u v h => by
          have h1 := hadj_compat (u := u) (v := v) (m := max u v + 1) (n := max v u + 1)
            (by omega) (by omega)
          rw [h1, (b.1 (max v u + 1)).base.graph.symm] at h
          exact h⟩
        loopless := ⟨fun u h => by
          rw [(b.1 (max u u + 1)).base.graph.loopless] at h
          exact Bool.false_ne_true h⟩ }
    have hG_graph : ∀ n : ℕ,
        (b.1 n).base.graph = restrictGraph G (⟨Fin.val, Fin.val_injective⟩ : Fin n ↪ ℕ) := by
      intro n
      rw [FinGraph.ext_iff]
      refine ⟨(b.1 n).base_size, fun i j => ?_⟩
      apply Bool.eq_iff_iff.mpr
      have hi : i.1 < n := lt_of_lt_of_eq i.2 (b.1 n).base_size
      have hj : j.1 < n := lt_of_lt_of_eq j.2 (b.1 n).base_size
      change (b.1 n).base.graph.adj i j = true ↔
        (restrictGraph G (⟨Fin.val, Fin.val_injective⟩ : Fin n ↪ ℕ)).toSimpleGraph.Adj
          (i.cast (b.1 n).base_size) (j.cast (b.1 n).base_size)
      rw [restrictGraph_toSimpleGraph]
      have hc := hadj_compat (u := i.1) (v := j.1) (m := n) (n := max i.1 j.1 + 1)
        (by omega) (by omega)
      have hfin_eq : ∀ {m : ℕ} (a : Fin m) (h : a.1 < m), (⟨a.1, h⟩ : Fin m) = a :=
        fun _ _ => Fin.ext rfl
      rw [hfin_eq i _, hfin_eq j _] at hc
      change (b.1 n).base.graph.adj i j = true ↔
        (b.1 (max i.1 j.1 + 1)).base.graph.adj _ _ = true
      rw [hc]
      rfl
    let L_beta : GlobalLabeling C_f C_inf β G :=
      globalLabelingOfPrefixFamily C_f C_inf G (fun n => (b.1 n).base) hG_graph
        (fun n => hbase_parent n)
    have hG_avoids : AvoidsGen (finInfToGen C_f C_inf) G := L_beta.avoidsGen
    obtain ⟨L_alpha, hL_alpha⟩ := (liftableTo_nat_iff_prefix C_f C_inf hres G).mp (hall G hG_avoids)
    let A_seq : ℕ → 𝒜 := fun j => ⟨L_alpha.prefixRestrict j, hL_alpha j⟩
    have hA_size : ∀ j : ℕ, (A_seq j).1.graph.n = j := fun _ => rfl
    have hA_graph : ∀ {j N : ℕ} (h : (A_seq j).1.graph.n ≤ (b.1 N).base.graph.n),
        (b.1 N).base.graph.prefixRestrict h = (A_seq j).1.graph := by
      intro j N h
      have h1 : (b.1 N).base.graph.prefixRestrict h = (b.1 j).base.graph := by
        have hle : j ≤ N := by rw [hA_size j, (b.1 N).base_size] at h; exact h
        exact congrArg LabeledFinGraph.graph (hbase_le hle)
      rw [h1, hG_graph j]
      rfl
    have hmu_compat : ∀ {j M N : ℕ} (hMN : M ≤ N)
        (heM : enum (A_seq j) < M) (heN : enum (A_seq j) < N)
        (hM : (A_seq j).1.graph.n ≤ (b.1 M).base.graph.n)
        (hN : (A_seq j).1.graph.n ≤ (b.1 N).base.graph.n),
        (b.1 N).mu (A_seq j) heN hN (hA_graph hN) =
        (b.1 M).mu (A_seq j) heM hM (hA_graph hM) := by
      intro j M N hMN
      induction N with
      | zero => intro heM; omega
      | succ N ih =>
        intro heM heN hM hN
        by_cases hle : M ≤ N
        · have heN' : enum (A_seq j) < N := lt_of_lt_of_le heM hle
          have hN' : (A_seq j).1.graph.n ≤ (b.1 N).base.graph.n := by
            rw [hA_size, (b.1 N).base_size]
            rw [hA_size, (b.1 M).base_size] at hM
            omega
          rw [← ih hle heM heN' hM hN']
          have hpar := b.2 N
          have hN'_par : (A_seq j).1.graph.n ≤
              ((FailureTree C_f C_inf 𝒜 enum β).parent (b.1 (N + 1))).base.graph.n := by
            rw [hpar]; exact hN'
          have hstep := FailureNode.mu_congr C_f C_inf hpar (A_seq j) heN' hN'_par hN'
            ((FinGraph.prefixRestrict_congr (congrArg (fun x => x.base.graph) hpar) hN'_par hN').trans
              (hA_graph hN'))
            (hA_graph hN')
          rw [← hstep]
          rfl
        · have hEq : M = N + 1 := by omega
          subst hEq
          rfl
    let N_of (j : ℕ) : ℕ := max (enum (A_seq j) + 1) j
    have he_of (j : ℕ) : enum (A_seq j) < N_of j := by dsimp [N_of]; omega
    have hsz_of (j : ℕ) : (A_seq j).1.graph.n ≤ (b.1 (N_of j)).base.graph.n := by
      rw [hA_size, (b.1 (N_of j)).base_size]; dsimp [N_of]; omega
    let seq : ℕ → β.ToType := fun j =>
      (b.1 (N_of j)).mu (A_seq j) (he_of j) (hsz_of j) (hA_graph (hsz_of j))
    have hwf_beta : WellFounded ((· < ·) : β.ToType → β.ToType → Prop) := wellFounded_lt
    rw [wellFounded_iff_isEmpty_descending_chain] at hwf_beta
    refine hwf_beta.false ⟨seq, fun j => ?_⟩
    let M := max (N_of j) (N_of (j + 1))
    have he1 : enum (A_seq j) < M := lt_of_lt_of_le (he_of j) (le_max_left _ _)
    have he2 : enum (A_seq (j + 1)) < M := lt_of_lt_of_le (he_of (j + 1)) (le_max_right _ _)
    have hs1 : (A_seq j).1.graph.n ≤ (b.1 M).base.graph.n := by
      rw [hA_size, (b.1 M).base_size]
      have := hsz_of j; rw [hA_size, (b.1 (N_of j)).base_size] at this
      exact le_trans this (le_max_left _ _)
    have hs2 : (A_seq (j + 1)).1.graph.n ≤ (b.1 M).base.graph.n := by
      rw [hA_size, (b.1 M).base_size]
      have := hsz_of (j + 1); rw [hA_size, (b.1 (N_of (j + 1))).base_size] at this
      exact le_trans this (le_max_right _ _)
    have h1 : seq j = (b.1 M).mu (A_seq j) he1 hs1 (hA_graph hs1) :=
      (hmu_compat (le_max_left _ _) (he_of j) he1 (hsz_of j) hs1).symm
    have h2 : seq (j + 1) = (b.1 M).mu (A_seq (j + 1)) he2 hs2 (hA_graph hs2) :=
      (hmu_compat (le_max_right _ _) (he_of (j + 1)) he2 (hsz_of (j + 1)) hs2).symm
    rw [h1, h2]
    exact (b.1 M).mu_dec (A_seq j) (A_seq (j + 1)) he1 he2 hs1 hs2
      (hA_graph hs1) (hA_graph hs2) (Nat.lt_succ_self j)
      (L_alpha.prefixRestrict_prefixRestrict (Nat.le_succ j))

/-- Corollary: well-foundedness of the failure trees is independent of the injective numbering
`enum : 𝒜 ↪ ℕ`. -/
theorem failureTree_wellFounded_independent_of_enum
    (hα : IsCountableOrd α)
    (𝒜 : Set (LabeledFinGraph C_f C_inf α))
    (hres : ClosedUnderRestrict 𝒜)
    (enum₁ enum₂ : 𝒜 ↪ ℕ) :
    (∀ (β : Ordinal.{0}), 0 < β → IsCountableOrd β →
        IsEmpty (FailureTree C_f C_inf 𝒜 enum₁ β).Branch) ↔
    (∀ (β : Ordinal.{0}), 0 < β → IsCountableOrd β →
        IsEmpty (FailureTree C_f C_inf 𝒜 enum₂ β).Branch) := by
  rw [failureTree_wellFounded_iff_all_liftable C_f C_inf hα 𝒜 hres enum₁,
      failureTree_wellFounded_iff_all_liftable C_f C_inf hα 𝒜 hres enum₂]

end FailureTreeSection

/-! ### 7. Fraïssé-Like Labeled Direct Limit and Embedding Lemma (Section 6.3 & Section 7) -/

section LabeledDirectLimit

variable (C_f : List FinGraph) (C_inf : List (SimpleGraph ℕ)) {α : Ordinal.{0}}

/-- Condition 1 (full version for Theorem 3): closure under renaming & restriction, unique empty
labeled graph, and finite-graph covering. -/
def Cond1 (𝒜 : Set (LabeledFinGraph C_f C_inf α)) : Prop :=
  ClosedUnderRestrict 𝒜 ∧
  (∃! A : LabeledFinGraph C_f C_inf α, A ∈ 𝒜 ∧ A.graph.n = 0) ∧
  (∀ H : FinGraph, AvoidsFin C_f H.toSimpleGraph → ∃ A ∈ 𝒜, A.graph = H)

/-- Condition 1 (countably infinite convention, Section 7): drops finite-graph covering while
retaining closure under renaming & restriction and the unique empty labeled graph. -/
def Cond1Inf (𝒜 : Set (LabeledFinGraph C_f C_inf α)) : Prop :=
  ClosedUnderRestrict 𝒜 ∧
  (∃! A : LabeledFinGraph C_f C_inf α, A ∈ 𝒜 ∧ A.graph.n = 0)

/-- Condition 2 (amalgamation property in `𝒜`). -/
def Cond2 (𝒜 : Set (LabeledFinGraph C_f C_inf α)) : Prop :=
  ∀ A B₁ B₂ : LabeledFinGraph C_f C_inf α, A ∈ 𝒜 → B₁ ∈ 𝒜 → B₂ ∈ 𝒜 →
    ∀ (f₁ : LabeledEmb A B₁) (f₂ : LabeledEmb A B₂),
      ∃ (C : LabeledFinGraph C_f C_inf α) (_ : C ∈ 𝒜)
        (g₁ : LabeledEmb B₁ C) (g₂ : LabeledEmb B₂ C),
        ∀ x : Fin A.graph.n, g₁.emb (f₁.emb x) = g₂.emb (f₂.emb x)

/-- Condition 3 (well-foundedness of failure trees for every numbering and every nonzero
countable ordinal `β`). -/
def Cond3 (𝒜 : Set (LabeledFinGraph C_f C_inf α)) : Prop :=
  ∀ (enum : 𝒜 ↪ ℕ) (β : Ordinal.{0}), 0 < β → IsCountableOrd β →
    IsEmpty (FailureTree C_f C_inf 𝒜 enum β).Branch

/-- **Theorem 3 Criterion** (Section 6.1). -/
def Theorem3Criterion : Prop :=
  ∃ (α : Ordinal.{0}), 0 < α ∧ IsCountableOrd α ∧
    ∃ (𝒜 : Set (LabeledFinGraph C_f C_inf α)),
      Cond1 C_f C_inf 𝒜 ∧ Cond2 C_f C_inf 𝒜 ∧ Cond3 C_f C_inf 𝒜

/-- Under `IsCountableOrd α` and `ClosedUnderRestrict 𝒜`, `Cond3` is equivalent to every
`(C_f, C_inf)`-free graph on `ℕ` being liftable to `𝒜`. -/
lemma cond3_iff_all_liftable (hα : IsCountableOrd α)
    (𝒜 : Set (LabeledFinGraph C_f C_inf α)) (hres : ClosedUnderRestrict 𝒜) :
    Cond3 C_f C_inf 𝒜 ↔
      (∀ G : SimpleGraph ℕ, AvoidsGen (finInfToGen C_f C_inf) G → LiftableTo C_f C_inf 𝒜 G) := by
  have : Countable (LabeledFinGraph C_f C_inf α) := countable_labeledFinGraph C_f C_inf hα
  have : Countable 𝒜 := inferInstance
  obtain ⟨e, he⟩ := Countable.exists_injective_nat 𝒜
  let enum0 : 𝒜 ↪ ℕ := ⟨e, he⟩
  constructor
  · intro h3
    exact (failureTree_wellFounded_iff_all_liftable C_f C_inf hα 𝒜 hres enum0).mp (h3 enum0)
  · intro hall enum
    exact (failureTree_wellFounded_iff_all_liftable C_f C_inf hα 𝒜 hres enum).mpr hall

/-- A chain of finite `α`-labeled graphs connected by labeled strong embeddings. -/
structure LabeledGraphChain (C_f : List FinGraph) (C_inf : List (SimpleGraph ℕ))
    (α : Ordinal.{0}) where
  obj : ℕ → LabeledFinGraph C_f C_inf α
  emb : ∀ k : ℕ, LabeledEmb (obj k) (obj (k + 1))

namespace LabeledGraphChain

variable {C_f : List FinGraph} {C_inf : List (SimpleGraph ℕ)} {α : Ordinal.{0}}

abbrev toGraphChain (ch : LabeledGraphChain C_f C_inf α) : GraphChain where
  V k := Fin (ch.obj k).graph.n
  G k := (ch.obj k).graph.toSimpleGraph
  emb k := (ch.emb k).emb

/-- Transition `LabeledEmb` from stage `m` to stage `n ≥ m`. -/
def lift (ch : LabeledGraphChain C_f C_inf α) {m : ℕ} :
    ∀ {n : ℕ}, m ≤ n → LabeledEmb (ch.obj m) (ch.obj n)
  | 0, h =>
    have hm : m = 0 := Nat.eq_zero_of_le_zero h
    hm ▸ LabeledEmb.refl (ch.obj 0)
  | n + 1, h =>
    if heq : m = n + 1 then
      heq ▸ LabeledEmb.refl (ch.obj (n + 1))
    else
      (ch.emb n).comp (ch.lift (show m ≤ n by omega))

lemma lift_emb_apply (ch : LabeledGraphChain C_f C_inf α) {m n : ℕ} (h : m ≤ n)
    (x : Fin (ch.obj m).graph.n) :
    (ch.lift h).emb x = ch.toGraphChain.lift h x := by
  induction n with
  | zero =>
    have hm : m = 0 := Nat.eq_zero_of_le_zero h
    subst hm; rfl
  | succ n ih =>
    by_cases heq : m = n + 1
    · subst heq
      simp only [lift, GraphChain.lift]
      rfl
    · simp only [lift, GraphChain.lift, dite_eq_right_of_eq_false (eq_false heq)]
      change (ch.emb n).emb ((ch.lift (show m ≤ n by omega)).emb x) =
        (ch.toGraphChain.emb n) (ch.toGraphChain.lift (show m ≤ n by omega) x)
      rw [ih (by omega)]

/-- Pull back a finite `Copy` into the direct limit to some stage `N`. -/
lemma exists_stage_copy (ch : LabeledGraphChain C_f C_inf α)
    {W : Type*} [Fintype W] {F : SimpleGraph W}
    (u : F.Copy ch.toGraphChain.limitGraph) :
    ∃ (N : ℕ) (uN : F.Copy (ch.obj N).graph.toSimpleGraph),
      (ch.toGraphChain.toLimit N).toCopy.comp uN = u := by
  classical
  let S : Finset ch.toGraphChain.LimitV := Finset.univ.image u
  obtain ⟨N, hN⟩ := ch.toGraphChain.exists_stage_of_finset S
  have hpre : ∀ w : W, ∃ v : Fin (ch.obj N).graph.n, ch.toGraphChain.toLimit N v = u w :=
    fun w => hN (u w) (Finset.mem_image.mpr ⟨w, Finset.mem_univ w, rfl⟩)
  choose g hg using hpre
  refine ⟨N, {
    toHom :=
      { toFun := g
        map_rel' := fun {a b} hadj =>
          (ch.toGraphChain.toLimit N).map_adj_iff.mp (by rw [hg a, hg b]; exact u.toHom.map_rel hadj) }
    injective' := fun a b hab => u.injective (by change u a = u b; rw [← hg a, ← hg b]; exact congrArg _ hab)
  }, SimpleGraph.Copy.ext hg⟩

/-- The canonical `GlobalLabeling` on the direct limit of a `LabeledGraphChain`. -/
noncomputable def limitLabeling (ch : LabeledGraphChain C_f C_inf α) :
    GlobalLabeling C_f C_inf α ch.toGraphChain.limitGraph := by
  have hindep : ∀ {i : Fin C_inf.length} {j : ℕ}
      (u : (prefixGraph C_inf[i] j).Copy ch.toGraphChain.limitGraph)
      (N₁ N₂ : ℕ)
      (u₁ : (prefixGraph C_inf[i] j).Copy (ch.obj N₁).graph.toSimpleGraph)
      (u₂ : (prefixGraph C_inf[i] j).Copy (ch.obj N₂).graph.toSimpleGraph),
      (ch.toGraphChain.toLimit N₁).toCopy.comp u₁ = u →
      (ch.toGraphChain.toLimit N₂).toCopy.comp u₂ = u →
      (ch.obj N₁).label i j u₁ = (ch.obj N₂).label i j u₂ := by
    intro i j u N₁ N₂ u₁ u₂ h₁ h₂
    let M := max N₁ N₂
    let f₁ : LabeledEmb (ch.obj N₁) (ch.obj M) := ch.lift (le_max_left N₁ N₂)
    let f₂ : LabeledEmb (ch.obj N₂) (ch.obj M) := ch.lift (le_max_right N₁ N₂)
    have heq : f₁.emb.toCopy.comp u₁ = f₂.emb.toCopy.comp u₂ := by
      apply SimpleGraph.Copy.ext
      intro k
      apply (ch.toGraphChain.toLimit M).injective
      change ch.toGraphChain.toLimit M (f₁.emb (u₁ k)) =
        ch.toGraphChain.toLimit M (f₂.emb (u₂ k))
      rw [ch.lift_emb_apply (le_max_left N₁ N₂), ch.lift_emb_apply (le_max_right N₁ N₂),
          ch.toGraphChain.toLimit_comp_lift, ch.toGraphChain.toLimit_comp_lift]
      have ha := congrArg (fun c : (prefixGraph C_inf[i] j).Copy ch.toGraphChain.limitGraph => c k) h₁
      have hb := congrArg (fun c : (prefixGraph C_inf[i] j).Copy ch.toGraphChain.limitGraph => c k) h₂
      exact ha.trans hb.symm
    rw [← f₁.map_label, heq, f₂.map_label]
  refine {
    avoids := ch.toGraphChain.avoidsFin_limit (fun k => (ch.obj k).avoids)
    label := fun i j u =>
      let ex := ch.exists_stage_copy u
      (ch.obj ex.choose).label i j ex.choose_spec.choose
    dec := fun i j v => by
      let exv := ch.exists_stage_copy v
      let N := exv.choose
      let vN := exv.choose_spec.choose
      have hvN : (ch.toGraphChain.toLimit N).toCopy.comp vN = v := exv.choose_spec.choose_spec
      let u := v.comp (prefixStepEmb C_inf[i] j).toCopy
      let exu := ch.exists_stage_copy u
      have huN : (ch.toGraphChain.toLimit N).toCopy.comp
          (vN.comp (prefixStepEmb C_inf[i] j).toCopy) = u :=
        SimpleGraph.Copy.ext fun k =>
          congrArg (fun c : (prefixGraph C_inf[i] (j + 1)).Copy ch.toGraphChain.limitGraph =>
            c ((prefixStepEmb C_inf[i] j) k)) hvN
      have heq_u : (ch.obj exu.choose).label i j exu.choose_spec.choose =
          (ch.obj N).label i j (vN.comp (prefixStepEmb C_inf[i] j).toCopy) :=
        hindep u exu.choose N exu.choose_spec.choose _ exu.choose_spec.choose_spec huN
      change (ch.obj N).label i (j + 1) vN < (ch.obj exu.choose).label i j exu.choose_spec.choose
      rw [heq_u]
      exact (ch.obj N).dec i j vN
  }

/-- Pulling `limitLabeling` back along `toLimit k` recovers `ch.obj k`. -/
lemma limitLabeling_restrict_toLimit (ch : LabeledGraphChain C_f C_inf α) (k : ℕ) :
    ch.limitLabeling.restrict (ch.toGraphChain.toLimit k).toEmbedding = ch.obj k := by
  have hg : (ch.limitLabeling.restrict (ch.toGraphChain.toLimit k).toEmbedding).graph =
      (ch.obj k).graph := restrictGraph_of_embedding (ch.toGraphChain.toLimit k)
  apply LabeledFinGraph.ext_val hg
  intro i j u v huv
  dsimp [GlobalLabeling.restrict, limitLabeling]
  set uL : (prefixGraph C_inf[i] j).Copy ch.toGraphChain.limitGraph :=
    (restrictGraphEmb ch.toGraphChain.limitGraph (ch.toGraphChain.toLimit k).toEmbedding).toCopy.comp u
  let ex := ch.exists_stage_copy uL
  let N := ex.choose
  let uN := ex.choose_spec.choose
  have huN : (ch.toGraphChain.toLimit N).toCopy.comp uN = uL := ex.choose_spec.choose_spec
  let M := max N k
  let f₁ := ch.lift (le_max_left N k)
  let f₂ := ch.lift (le_max_right N k)
  have heq : f₁.emb.toCopy.comp uN = f₂.emb.toCopy.comp v := by
    apply SimpleGraph.Copy.ext
    intro x
    apply (ch.toGraphChain.toLimit M).injective
    change ch.toGraphChain.toLimit M (f₁.emb (uN x)) =
      ch.toGraphChain.toLimit M (f₂.emb (v x))
    rw [ch.lift_emb_apply (le_max_left N k), ch.lift_emb_apply (le_max_right N k),
        ch.toGraphChain.toLimit_comp_lift, ch.toGraphChain.toLimit_comp_lift]
    have h1 := congrArg (fun c : (prefixGraph C_inf[i] j).Copy ch.toGraphChain.limitGraph => c x) huN
    change ch.toGraphChain.toLimit N (uN x) = ch.toGraphChain.toLimit k (u x) at h1
    rw [h1]
    exact congrArg (ch.toGraphChain.toLimit k) (Fin.ext (huv x))
  change (ch.obj N).label i j uN = (ch.obj k).label i j v
  rw [← f₁.map_label, heq, f₂.map_label]

end LabeledGraphChain

/-- Inductive snoc-list of finite `α`-labeled graphs in `𝒜` of length `k`, indexed by its last
graph so the transition embedding requires zero casts. -/
private inductive ChainPrefix (C_f : List FinGraph) (C_inf : List (SimpleGraph ℕ))
    {α : Ordinal.{0}} (𝒜 : Set (LabeledFinGraph C_f C_inf α)) :
    ℕ → LabeledFinGraph C_f C_inf α → Type
  | zero (A₀ : LabeledFinGraph C_f C_inf α) (hA₀ : A₀ ∈ 𝒜) :
      ChainPrefix C_f C_inf 𝒜 0 A₀
  | succ {k : ℕ} {D : LabeledFinGraph C_f C_inf α}
      (prev : ChainPrefix C_f C_inf 𝒜 k D)
      (C : LabeledFinGraph C_f C_inf α) (hC : C ∈ 𝒜)
      (g : LabeledEmb D C) : ChainPrefix C_f C_inf 𝒜 (k + 1) C

private lemma ChainPrefix.lastMem {C_f : List FinGraph} {C_inf : List (SimpleGraph ℕ)}
    {α : Ordinal.{0}} {𝒜 : Set (LabeledFinGraph C_f C_inf α)} :
    ∀ {k : ℕ} {D : LabeledFinGraph C_f C_inf α}, ChainPrefix C_f C_inf 𝒜 k D → D ∈ 𝒜
  | 0, _, .zero _ hA₀ => hA₀
  | _ + 1, _, .succ _ _ hC _ => hC

private def ChainPrefix.obj {C_f : List FinGraph} {C_inf : List (SimpleGraph ℕ)}
    {α : Ordinal.{0}} {𝒜 : Set (LabeledFinGraph C_f C_inf α)} :
    ∀ {k : ℕ} {D : LabeledFinGraph C_f C_inf α},
      ChainPrefix C_f C_inf 𝒜 k D → ∀ {i : ℕ}, i ≤ k → LabeledFinGraph C_f C_inf α
  | 0, _, .zero A₀ _, _, _ => A₀
  | k + 1, _, .succ prev C _ _, i, _ =>
    if h : i ≤ k then prev.obj h else C

private lemma ChainPrefix.objMem {C_f : List FinGraph} {C_inf : List (SimpleGraph ℕ)}
    {α : Ordinal.{0}} {𝒜 : Set (LabeledFinGraph C_f C_inf α)} :
    ∀ {k : ℕ} {D : LabeledFinGraph C_f C_inf α} (p : ChainPrefix C_f C_inf 𝒜 k D)
      {i : ℕ} (hi : i ≤ k), p.obj hi ∈ 𝒜
  | 0, _, .zero _ hA₀, _, _ => hA₀
  | k + 1, _, .succ prev _ hC _, i, hi => by
    by_cases h : i ≤ k
    · simp only [obj, dite_eq_left_of_eq_true (eq_true h)]; exact prev.objMem h
    · simp only [obj, dite_eq_right_of_eq_false (eq_false h)]; exact hC

private def ChainPrefix.liftToLast {C_f : List FinGraph} {C_inf : List (SimpleGraph ℕ)}
    {α : Ordinal.{0}} {𝒜 : Set (LabeledFinGraph C_f C_inf α)} :
    ∀ {k : ℕ} {D : LabeledFinGraph C_f C_inf α} (p : ChainPrefix C_f C_inf 𝒜 k D)
      {i : ℕ} (hi : i ≤ k), LabeledEmb (p.obj hi) D
  | 0, _, .zero A₀ _, _, _ => LabeledEmb.refl A₀
  | k + 1, _, .succ prev C hC g, i, hi =>
    if h : i ≤ k then
      have heq : (ChainPrefix.succ prev C hC g).obj hi = prev.obj h := by
        simp only [obj, dite_eq_left_of_eq_true (eq_true h)]
      heq.symm ▸ g.comp (prev.liftToLast h)
    else
      have heq : (ChainPrefix.succ prev C hC g).obj hi = C := by
        simp only [obj, dite_eq_right_of_eq_false (eq_false h)]
      heq.symm ▸ LabeledEmb.refl C

private lemma ChainPrefix.liftToLast_succ_le {C_f : List FinGraph} {C_inf : List (SimpleGraph ℕ)}
    {α : Ordinal.{0}} {𝒜 : Set (LabeledFinGraph C_f C_inf α)}
    {k : ℕ} {D C : LabeledFinGraph C_f C_inf α}
    (prev : ChainPrefix C_f C_inf 𝒜 k D) (hC : C ∈ 𝒜) (g : LabeledEmb D C)
    {i : ℕ} (hi : i ≤ k + 1) (h : i ≤ k)
    (x : Fin ((ChainPrefix.succ prev C hC g).obj hi).graph.n)
    (x' : Fin (prev.obj h).graph.n) (hxx' : x.1 = x'.1) :
    ((ChainPrefix.succ prev C hC g).liftToLast hi).emb x = g.emb ((prev.liftToLast h).emb x') := by
  have hcast_emb : ∀ {A₁ A₂ B : LabeledFinGraph C_f C_inf α} (hA : A₁ = A₂)
      (f : LabeledEmb A₂ B) (a₁ : Fin A₁.graph.n) (a₂ : Fin A₂.graph.n),
      a₁.1 = a₂.1 → (hA.symm ▸ f : LabeledEmb A₁ B).emb a₁ = f.emb a₂ := by
    rintro A₁ _ B rfl f a₁ a₂ ha; exact congrArg f.emb (Fin.ext ha)
  have hdef : (ChainPrefix.succ prev C hC g).liftToLast hi =
      if h' : i ≤ k then
        (by simp only [ChainPrefix.obj, dite_eq_left_of_eq_true (eq_true h')] :
          (ChainPrefix.succ prev C hC g).obj hi = prev.obj h').symm ▸ g.comp (prev.liftToLast h')
      else
        (by simp only [ChainPrefix.obj, dite_eq_right_of_eq_false (eq_false h')] :
          (ChainPrefix.succ prev C hC g).obj hi = C).symm ▸ LabeledEmb.refl C := rfl
  rw [hdef, dite_eq_left_of_eq_true (eq_true h)]
  exact hcast_emb
    (by simp only [ChainPrefix.obj, dite_eq_left_of_eq_true (eq_true h)])
    (g.comp (prev.liftToLast h)) x x' hxx'

private lemma ChainPrefix.liftToLast_succ_gt {C_f : List FinGraph} {C_inf : List (SimpleGraph ℕ)}
    {α : Ordinal.{0}} {𝒜 : Set (LabeledFinGraph C_f C_inf α)}
    {k : ℕ} {D C : LabeledFinGraph C_f C_inf α}
    (prev : ChainPrefix C_f C_inf 𝒜 k D) (hC : C ∈ 𝒜) (g : LabeledEmb D C)
    (x : Fin ((ChainPrefix.succ prev C hC g).obj (le_refl (k + 1))).graph.n)
    (y : Fin C.graph.n) (hxy : x.1 = y.1) :
    ((ChainPrefix.succ prev C hC g).liftToLast (le_refl (k + 1))).emb x = y := by
  have hcast_emb : ∀ {A₁ A₂ B : LabeledFinGraph C_f C_inf α} (hA : A₁ = A₂)
      (f : LabeledEmb A₂ B) (a₁ : Fin A₁.graph.n) (a₂ : Fin A₂.graph.n),
      a₁.1 = a₂.1 → (hA.symm ▸ f : LabeledEmb A₁ B).emb a₁ = f.emb a₂ := by
    rintro A₁ _ B rfl f a₁ a₂ ha; exact congrArg f.emb (Fin.ext ha)
  have hnot : ¬ (k + 1 ≤ k) := by omega
  have hdef : (ChainPrefix.succ prev C hC g).liftToLast (le_refl (k + 1)) =
      if h' : k + 1 ≤ k then
        (by simp only [ChainPrefix.obj, dite_eq_left_of_eq_true (eq_true h')] :
          (ChainPrefix.succ prev C hC g).obj (le_refl (k + 1)) = prev.obj h').symm ▸
            g.comp (prev.liftToLast h')
      else
        (by simp only [ChainPrefix.obj, dite_eq_right_of_eq_false (eq_false h')] :
          (ChainPrefix.succ prev C hC g).obj (le_refl (k + 1)) = C).symm ▸ LabeledEmb.refl C := rfl
  rw [hdef, dite_eq_right_of_eq_false (eq_false hnot)]
  exact hcast_emb
    (by simp only [ChainPrefix.obj, dite_eq_right_of_eq_false (eq_false hnot)])
    (LabeledEmb.refl C) x y hxy

/-- Parameter-free raw task for scheduling all one-point extensions. -/
private abbrev RawTask (C_f : List FinGraph) (C_inf : List (SimpleGraph ℕ)) (α : Ordinal.{0}) :
    Type :=
  Σ (n m : ℕ), (Fin n ↪ Fin m) × LabeledFinGraph C_f C_inf α

private lemma countable_rawTask (C_f : List FinGraph) (C_inf : List (SimpleGraph ℕ))
    {α : Ordinal.{0}} (hα : IsCountableOrd α) :
    Countable (RawTask C_f C_inf α) := by
  have : Countable (LabeledFinGraph C_f C_inf α) := countable_labeledFinGraph C_f C_inf hα
  have : ∀ n m : ℕ, Countable (Fin n ↪ Fin m) := fun n m =>
    Function.Injective.countable (f := fun e : Fin n ↪ Fin m => (e : Fin n → Fin m))
      (fun _ _ h => Function.Embedding.ext (congrFun h))
  infer_instance

/-- **Fraïssé-like universal labeled graph construction** (used in both Theorem 3 and Section 7):
given a countable `α` and `𝒜` satisfying `Cond1Inf` (restriction closure + unique empty labeled
graph) and `Cond2` (amalgamation), there exists a countable graph `U` with a global `α`-labeling
`L_U` whose finite restrictions all lie in `𝒜` and which satisfies the one-point extension
property. -/
theorem exists_universal_labeled_graph
    (hα_cnt : IsCountableOrd α)
    (𝒜 : Set (LabeledFinGraph C_f C_inf α))
    (h1 : Cond1Inf C_f C_inf 𝒜)
    (h2 : Cond2 C_f C_inf 𝒜) :
    ∃ (U_V : Type) (U : SimpleGraph U_V) (_ : Countable U_V)
      (L_U : GlobalLabeling C_f C_inf α U),
      (∀ (n : ℕ) (e : Fin n ↪ U_V), L_U.restrict e ∈ 𝒜) ∧
      (∀ (n : ℕ) (e : Fin n ↪ U_V) (B : LabeledFinGraph C_f C_inf α),
        B ∈ 𝒜 → (hBn : B.graph.n = n + 1) →
        B.prefixRestrict (by omega : n ≤ B.graph.n) = L_U.restrict e →
        ∃ e' : Fin (n + 1) ↪ U_V,
          (∀ i : Fin n, e' i.castSucc = e i) ∧
          L_U.restrict e' = B) := by
  classical
  rcases h1 with ⟨hres, ⟨A₀, ⟨hA₀_mem, _⟩, _⟩⟩
  have : Countable (RawTask C_f C_inf α) := countable_rawTask C_f C_inf hα_cnt
  have : Nonempty (RawTask C_f C_inf α) := ⟨⟨0, 0, Function.Embedding.ofIsEmpty, A₀⟩⟩
  obtain ⟨enumRaw, henumRaw⟩ := exists_surjective_nat (RawTask C_f C_inf α)
  have hex_next : ∀ (k : ℕ) (D : LabeledFinGraph C_f C_inf α) (p : ChainPrefix C_f C_inf 𝒜 k D),
      ∃ (C : LabeledFinGraph C_f C_inf α) (_ : C ∈ 𝒜) (g₁ : LabeledEmb D C),
        ∀ (n m : ℕ) (e : Fin n ↪ Fin m) (B : LabeledFinGraph C_f C_inf α),
          enumRaw (Nat.unpair k).2 = ⟨n, m, e, B⟩ →
          B ∈ 𝒜 → (hBn : B.graph.n = n + 1) →
          (hm : m = (p.obj (Nat.unpair_left_le k)).graph.n) →
          let e' : Fin n ↪ Fin (p.obj (Nat.unpair_left_le k)).graph.n :=
            e.trans (Equiv.cast (congrArg Fin hm)).toEmbedding
          B.prefixRestrict (by omega : n ≤ B.graph.n) =
            (p.obj (Nat.unpair_left_le k)).restrict e' →
          ∃ g₂ : LabeledEmb B C,
            ∀ x : Fin n,
              g₁.emb ((p.liftToLast (Nat.unpair_left_le k)).emb (e' x)) =
                g₂.emb (Fin.castLE (by omega : n ≤ B.graph.n) x) := by
    intro k D p
    have hs : (Nat.unpair k).1 ≤ k := Nat.unpair_left_le k
    rcases hraw : enumRaw (Nat.unpair k).2 with ⟨n₀, m₀, e₀, B₀⟩
    by_cases hcond : ∃ (hB : B₀ ∈ 𝒜) (hBn : B₀.graph.n = n₀ + 1) (hm : m₀ = (p.obj hs).graph.n),
        B₀.prefixRestrict (by omega : n₀ ≤ B₀.graph.n) =
          (p.obj hs).restrict (e₀.trans (Equiv.cast (congrArg Fin hm)).toEmbedding)
    · rcases hcond with ⟨hB, hBn, hm, hBres⟩
      let e' : Fin n₀ ↪ Fin (p.obj hs).graph.n := e₀.trans (Equiv.cast (congrArg Fin hm)).toEmbedding
      let A := (p.obj hs).restrict e'
      have hA_mem : A ∈ 𝒜 := hres _ (p.objMem hs) e'
      let f₁ : LabeledEmb A D :=
        (p.liftToLast hs).comp (LabeledEmb.ofRestrict (p.obj hs) e')
      let f₂ : LabeledEmb A B₀ :=
        LabeledEmb.ofRestrictEq (f := Fin.castLEEmb (by omega : n₀ ≤ B₀.graph.n)) hBres
      obtain ⟨C, hC, g₁, g₂, hcomm⟩ := h2 A D B₀ hA_mem p.lastMem hB f₁ f₂
      refine ⟨C, hC, g₁, fun n m e B hraw' _ _ _ _ => ?_⟩
      cases hraw'
      exact ⟨g₂, fun x => hcomm x⟩
    · refine ⟨D, p.lastMem, LabeledEmb.refl D, fun n m e B hraw' hB hBn hm hBres => ?_⟩
      cases hraw'
      exact False.elim (hcond ⟨hB, hBn, hm, hBres⟩)
  let chainAt : ∀ k : ℕ, Σ D : LabeledFinGraph C_f C_inf α, ChainPrefix C_f C_inf 𝒜 k D :=
    Nat.rec ⟨A₀, ChainPrefix.zero A₀ hA₀_mem⟩ fun k prev =>
      let ex := hex_next k prev.1 prev.2
      ⟨ex.choose, ChainPrefix.succ prev.2 ex.choose ex.choose_spec.choose ex.choose_spec.choose_spec.choose⟩
  let ch : LabeledGraphChain C_f C_inf α :=
    { obj := fun k => (chainAt k).1
      emb := fun k => (hex_next k (chainAt k).1 (chainAt k).2).choose_spec.choose_spec.choose }
  have hobj_eq : ∀ {k i : ℕ} (hi : i ≤ k), (chainAt k).2.obj hi = ch.obj i := by
    intro k
    induction k with
    | zero =>
      intro i hi
      have h0 : i = 0 := Nat.eq_zero_of_le_zero hi
      subst h0; rfl
    | succ k ih =>
      intro i hi
      by_cases h : i ≤ k
      · change (if h' : i ≤ k then (chainAt k).2.obj h' else _) = ch.obj i
        simp only [dite_eq_left_of_eq_true (eq_true h)]
        exact ih h
      · have heq : i = k + 1 := by omega
        subst heq
        change (if h' : k + 1 ≤ k then _ else _) = _
        have hnot : ¬ (k + 1 ≤ k) := by omega
        simp only [dite_eq_right_of_eq_false (eq_false hnot)]
        rfl
  have hlift_val : ∀ {k i : ℕ} (hi : i ≤ k) (x : Fin ((chainAt k).2.obj hi).graph.n)
      (y : Fin (ch.obj i).graph.n), x.1 = y.1 →
      ((chainAt k).2.liftToLast hi).emb x = (ch.lift hi).emb y := by
    intro k
    induction k with
    | zero =>
      intro i hi x y hxy
      have h0 : i = 0 := Nat.eq_zero_of_le_zero hi
      subst h0
      exact Fin.ext hxy
    | succ k ih =>
      intro i hi x y hxy
      by_cases h : i ≤ k
      · have hne : i ≠ k + 1 := by omega
        have heq_obj : (chainAt (k + 1)).2.obj hi = (chainAt k).2.obj h := by
          change (if h' : i ≤ k then (chainAt k).2.obj h' else _) = (chainAt k).2.obj h
          simp only [dite_eq_left_of_eq_true (eq_true h)]
        let x' : Fin ((chainAt k).2.obj h).graph.n := ⟨x.1, by rw [← heq_obj]; exact x.2⟩
        have h_lhs : ((chainAt (k + 1)).2.liftToLast hi).emb x =
            (ch.emb k).emb (((chainAt k).2.liftToLast h).emb x') :=
          ChainPrefix.liftToLast_succ_le (chainAt k).2 _ (ch.emb k) hi h x x' rfl
        have h_rhs : (ch.lift hi).emb y = (ch.emb k).emb ((ch.lift h).emb y) := by
          dsimp [LabeledGraphChain.lift]
          simp only [dite_eq_right_of_eq_false (eq_false hne)]
          rfl
        rw [h_lhs, h_rhs]
        exact congrArg (ch.emb k).emb (ih h x' y hxy)
      · have heq : i = k + 1 := by omega
        subst heq
        have h_lhs : ((chainAt (k + 1)).2.liftToLast hi).emb x = y :=
          ChainPrefix.liftToLast_succ_gt (chainAt k).2 _ (ch.emb k) x y hxy
        have h_rhs : (ch.lift hi).emb y = y := by
          simp [LabeledGraphChain.lift]
          rfl
        rw [h_lhs, h_rhs]
  -- Direct limit `(U_V, U, L_U)`.
  have : ∀ k : ℕ, Countable (ch.toGraphChain.V k) := fun k =>
    inferInstanceAs (Countable (Fin (ch.obj k).graph.n))
  let U_V := ch.toGraphChain.LimitV
  let U := ch.toGraphChain.limitGraph
  have : Countable U_V := GraphChain.countable_limitV ch.toGraphChain
  let L_U := ch.limitLabeling
  refine ⟨U_V, U, inferInstance, L_U, ?_, ?_⟩
  · -- Every finite restriction of `L_U` lies in `𝒜`.
    intro n e
    let S : Finset U_V := Finset.univ.image e
    obtain ⟨N, hN⟩ := ch.toGraphChain.exists_stage_of_finset S
    have hpre : ∀ i : Fin n, ∃ v : Fin (ch.obj N).graph.n, ch.toGraphChain.toLimit N v = e i :=
      fun i => hN (e i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
    choose f hf using hpre
    let fEmb : Fin n ↪ Fin (ch.obj N).graph.n :=
      ⟨f, fun a b hab => e.injective (by rw [← hf a, ← hf b, hab])⟩
    have hcomp : fEmb.trans (ch.toGraphChain.toLimit N).toEmbedding = e := by
      ext i; exact hf i
    have hres_eq : L_U.restrict e = (ch.obj N).restrict fEmb := by
      rw [← hcomp, ← L_U.restrict_restrict (ch.toGraphChain.toLimit N).toEmbedding fEmb]
      exact LabeledFinGraph.restrict_congr (ch.limitLabeling_restrict_toLimit N) fEmb fEmb
        (fun _ => rfl)
    rw [hres_eq]
    exact hres (ch.obj N) (chainAt N).2.lastMem fEmb
  · -- One-point extension property.
    intro n e B hB hBn hBres
    let S : Finset U_V := Finset.univ.image e
    obtain ⟨s, hs⟩ := ch.toGraphChain.exists_stage_of_finset S
    have hpre : ∀ i : Fin n, ∃ v : Fin (ch.obj s).graph.n, ch.toGraphChain.toLimit s v = e i :=
      fun i => hs (e i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
    choose es hes using hpre
    let esEmb : Fin n ↪ Fin (ch.obj s).graph.n :=
      ⟨es, fun a b hab => e.injective (by rw [← hes a, ← hes b, hab])⟩
    have hcomp_s : esEmb.trans (ch.toGraphChain.toLimit s).toEmbedding = e := by
      ext i; exact hes i
    have hBres_s : B.prefixRestrict (by omega : n ≤ B.graph.n) = (ch.obj s).restrict esEmb := by
      rw [hBres, ← hcomp_s, ← L_U.restrict_restrict (ch.toGraphChain.toLimit s).toEmbedding esEmb]
      exact LabeledFinGraph.restrict_congr (ch.limitLabeling_restrict_toLimit s) esEmb esEmb
        (fun _ => rfl)
    obtain ⟨t, ht⟩ := henumRaw ⟨n, (ch.obj s).graph.n, esEmb, B⟩
    let k := Nat.pair s t
    have hunp : Nat.unpair k = (s, t) := Nat.unpair_pair s t
    have hs_unp : (Nat.unpair k).1 = s := congrArg Prod.fst hunp
    have ht_unp : (Nat.unpair k).2 = t := congrArg Prod.snd hunp
    have hsk : s ≤ k := by rw [← hs_unp]; exact Nat.unpair_left_le k
    have hobj_unp : (chainAt k).2.obj (Nat.unpair_left_le k) = ch.obj s := by
      rw [hobj_eq (Nat.unpair_left_le k), hs_unp]
    have hm : (ch.obj s).graph.n = ((chainAt k).2.obj (Nat.unpair_left_le k)).graph.n :=
      congrArg (fun X => X.graph.n) hobj_unp.symm
    let esEmb' : Fin n ↪ Fin ((chainAt k).2.obj (Nat.unpair_left_le k)).graph.n :=
      esEmb.trans (Equiv.cast (congrArg Fin hm)).toEmbedding
    have hBres' : B.prefixRestrict (by omega : n ≤ B.graph.n) =
        ((chainAt k).2.obj (Nat.unpair_left_le k)).restrict esEmb' := by
      rw [hBres_s]
      have h1 : ∀ {X Y : LabeledFinGraph C_f C_inf α} (hXY : X = Y)
          (f : Fin n ↪ Fin X.graph.n),
          X.restrict f = Y.restrict (f.trans (Equiv.cast (congrArg (fun Z => Fin Z.graph.n) hXY)).toEmbedding) := by
        rintro X _ rfl f
        congr 1
      exact h1 hobj_unp.symm esEmb
    have hspec := (hex_next k (chainAt k).1 (chainAt k).2).choose_spec.choose_spec.choose_spec
      n (ch.obj s).graph.n esEmb B (by rw [ht_unp, ht]) hB hBn hm hBres'
    obtain ⟨g₂, hg₂⟩ := hspec
    let castEquiv : Fin (n + 1) ≃ Fin B.graph.n := Equiv.cast (congrArg Fin hBn.symm)
    let e' : Fin (n + 1) ↪ U_V :=
      (castEquiv.toEmbedding.trans g₂.emb.toEmbedding).trans
        (ch.toGraphChain.toLimit (k + 1)).toEmbedding
    refine ⟨e', ?_, ?_⟩
    · intro i
      have hcast_eq : castEquiv i.castSucc = Fin.castLE (by omega : n ≤ B.graph.n) i := by
        apply Fin.ext
        have h1 : ∀ {a b : ℕ} (h : a = b) (x : Fin a), (Equiv.cast (congrArg Fin h) x).1 = x.1 := by
          rintro a _ rfl x; rfl
        exact h1 hBn.symm i.castSucc
      change ch.toGraphChain.toLimit (k + 1) (g₂.emb (castEquiv i.castSucc)) = e i
      rw [hcast_eq, ← hg₂ i]
      have hval_es : (esEmb' i).1 = (esEmb i).1 := by
        have h1 : ∀ {a b : ℕ} (h : a = b) (x : Fin a), (Equiv.cast (congrArg Fin h) x).1 = x.1 := by
          rintro a _ rfl x; rfl
        exact h1 hm (esEmb i)
      have hlift_eq : ((chainAt k).2.liftToLast (Nat.unpair_left_le k)).emb (esEmb' i) =
          (ch.lift hsk).emb (esEmb i) := by
        have h1 := hlift_val (Nat.unpair_left_le k) (esEmb' i)
          ((Equiv.cast (congrArg (fun j => Fin (ch.obj j).graph.n) hs_unp.symm)) (esEmb i))
          (by
            rw [hval_es]
            have h2 : ∀ {a b : ℕ} (h : a = b) (x : Fin (ch.obj a).graph.n),
                (Equiv.cast (congrArg (fun j => Fin (ch.obj j).graph.n) h) x).1 = x.1 := by
              rintro a _ rfl x; rfl
            exact (h2 hs_unp.symm (esEmb i)).symm)
        rw [h1]
        have h2 : ∀ {s₁ s₂ : ℕ} (hs₁₂ : s₁ = s₂) (h1 : s₁ ≤ k) (h2 : s₂ ≤ k)
            (x : Fin (ch.obj s₂).graph.n),
            (ch.lift h1).emb (Equiv.cast (congrArg (fun j => Fin (ch.obj j).graph.n) hs₁₂.symm) x) =
              (ch.lift h2).emb x := by
          rintro s₁ _ rfl h1 h2 x; rfl
        exact h2 hs_unp (Nat.unpair_left_le k) hsk (esEmb i)
      change ch.toGraphChain.toLimit (k + 1)
          ((ch.emb k).emb (((chainAt k).2.liftToLast (Nat.unpair_left_le k)).emb (esEmb' i))) = e i
      rw [hlift_eq]
      change ch.toGraphChain.toLimit (k + 1) (ch.toGraphChain.emb k ((ch.lift hsk).emb (esEmb i))) = e i
      rw [ch.toGraphChain.toLimit_comp_emb k, ch.lift_emb_apply hsk,
          ch.toGraphChain.toLimit_comp_lift hsk]
      exact hes i
    · have hres_e' : L_U.restrict e' =
          (ch.obj (k + 1)).restrict (castEquiv.toEmbedding.trans g₂.emb.toEmbedding) :=
        (L_U.restrict_restrict (ch.toGraphChain.toLimit (k + 1)).toEmbedding
          (castEquiv.toEmbedding.trans g₂.emb.toEmbedding)).symm.trans
          (LabeledFinGraph.restrict_congr (ch.limitLabeling_restrict_toLimit (k + 1)) _ _
            (fun _ => rfl))
      have hres_B : L_U.restrict e' = B.restrict castEquiv.toEmbedding := by
        rw [hres_e', ← LabeledFinGraph.restrict_comp]
        exact LabeledFinGraph.restrict_congr (LabeledEmb.restrict_eq_of_labeledEmb g₂)
          castEquiv.toEmbedding castEquiv.toEmbedding (fun _ => rfl)
      rw [hres_B]
      have hg : (B.restrict castEquiv.toEmbedding).graph = B.graph := by
        rw [FinGraph.ext_iff]
        refine ⟨hBn.symm, fun x y => ?_⟩
        dsimp [LabeledFinGraph.restrict, FinGraph.restrict, castEquiv]
        congr 1 <;> apply Fin.ext <;>
          · have h1 : ∀ {a b : ℕ} (h : a = b) (z : Fin a), (Equiv.cast (congrArg Fin h) z).1 = z.1 := by
              rintro a _ rfl z; rfl
            exact h1 hBn.symm _
      apply LabeledFinGraph.ext_val hg
      intro i j u v huv
      dsimp [LabeledFinGraph.restrict]
      congr 1
      exact SimpleGraph.Copy.ext fun x => Fin.ext (by
        have h1 : ∀ {a b : ℕ} (h : a = b) (z : Fin a), (Equiv.cast (congrArg Fin h) z).1 = z.1 := by
          rintro a _ rfl z; rfl
        change (castEquiv (u x)).1 = (v x).1
        rw [h1 hBn.symm (u x), huv x])

/-- **Embedding Lemma**: if `(U, L_U)` satisfies the one-point extension property for `𝒜`
and `𝒜` has a unique empty labeled graph, then every countable graph `G` liftable to `𝒜`
strongly embeds into `U`. -/
theorem embed_of_liftable
    {𝒜 : Set (LabeledFinGraph C_f C_inf α)}
    (h1 : Cond1Inf C_f C_inf 𝒜)
    {U_V : Type} {U : SimpleGraph U_V}
    (L_U : GlobalLabeling C_f C_inf α U)
    (hU_mem : ∀ (n : ℕ) (e : Fin n ↪ U_V), L_U.restrict e ∈ 𝒜)
    (hU_ext : ∀ (n : ℕ) (e : Fin n ↪ U_V) (B : LabeledFinGraph C_f C_inf α),
      B ∈ 𝒜 → (hBn : B.graph.n = n + 1) →
      B.prefixRestrict (by omega : n ≤ B.graph.n) = L_U.restrict e →
      ∃ e' : Fin (n + 1) ↪ U_V,
        (∀ i : Fin n, e' i.castSucc = e i) ∧
        L_U.restrict e' = B)
    {V : Type} [Countable V] {G : SimpleGraph V}
    (hLift : LiftableTo C_f C_inf 𝒜 G) :
    Nonempty (G ↪g U) := by
  classical
  rcases h1 with ⟨_, ⟨A₀, _, hA₀_uniq⟩⟩
  obtain ⟨L, hL⟩ := hLift
  have hempty_eq : ∀ {A B : LabeledFinGraph C_f C_inf α},
      A ∈ 𝒜 → A.graph.n = 0 → B ∈ 𝒜 → B.graph.n = 0 → A = B := by
    intro A B hA hA0 hB hB0
    exact (hA₀_uniq A ⟨hA, hA0⟩).trans (hA₀_uniq B ⟨hB, hB0⟩).symm
  by_cases hfin : Finite V
  · obtain ⟨m, ⟨eqv⟩⟩ := Finite.exists_equiv_fin V
    let eqv' : Fin m ≃ V := eqv.symm
    have hind : ∀ n : ℕ, (hn : n ≤ m) →
        ∃ e : Fin n ↪ U_V,
          L_U.restrict e = L.restrict ((Fin.castLEEmb hn).trans eqv'.toEmbedding) := by
      intro n
      induction n with
      | zero =>
        intro hn
        refine ⟨Function.Embedding.ofIsEmpty, ?_⟩
        exact hempty_eq (hU_mem 0 _) rfl (hL 0 _) rfl
      | succ n ih =>
        intro hn
        obtain ⟨e, he⟩ := ih (by omega)
        let B := L.restrict ((Fin.castLEEmb hn).trans eqv'.toEmbedding)
        have hB : B ∈ 𝒜 := hL (n + 1) _
        have hBn : B.graph.n = n + 1 := rfl
        have hBres : B.prefixRestrict (by omega : n ≤ B.graph.n) = L_U.restrict e := by
          rw [he]
          have hstep := L.restrict_restrict ((Fin.castLEEmb hn).trans eqv'.toEmbedding)
            (Fin.castLEEmb (Nat.le_succ n))
          have htr : (Fin.castLEEmb (Nat.le_succ n)).trans
              ((Fin.castLEEmb hn).trans eqv'.toEmbedding) =
              (Fin.castLEEmb (show n ≤ m by omega)).trans eqv'.toEmbedding := by
            ext k; rfl
          rw [htr] at hstep
          exact hstep
        obtain ⟨e', _, he'⟩ := hU_ext n e B hB hBn hBres
        exact ⟨e', he'⟩
    obtain ⟨e, he⟩ := hind m (le_refl m)
    have hgraph_eq : restrictGraph U e = restrictGraph G eqv'.toEmbedding := by
      have h1 := congrArg LabeledFinGraph.graph he
      have h2 : (Fin.castLEEmb (le_refl m)).trans eqv'.toEmbedding = eqv'.toEmbedding := by
        ext k; rfl
      rw [h2] at h1
      exact h1
    refine ⟨{
      toFun := fun v => e (eqv v)
      inj' := fun a b hab => eqv.injective (e.injective hab)
      map_rel_iff' := fun {a b} => by
        change U.Adj (e (eqv a)) (e (eqv b)) ↔ G.Adj a b
        simpa [eqv'] using restrictGraph_adj_iff_of_eq hgraph_eq (eqv a) (eqv b)
    }⟩
  · have : Infinite V := not_finite_iff_infinite.mp hfin
    obtain ⟨eqv⟩ := nonempty_equiv_nat_of_countable_infinite V
    let G' : SimpleGraph ℕ := G.map eqv.toEmbedding
    have hiso : G ≃g G' := SimpleGraph.Iso.map eqv G
    let L' : GlobalLabeling C_f C_inf α G' := L.comap hiso.symm.toEmbedding
    have hL' : ∀ n : ℕ, L'.prefixRestrict n ∈ 𝒜 := fun n => by
      rw [GlobalLabeling.prefixRestrict, GlobalLabeling.comap_restrict]
      exact hL n _
    let embSeq : ∀ n : ℕ, { e : Fin n ↪ U_V // L_U.restrict e = L'.prefixRestrict n } :=
      Nat.rec
        ⟨Function.Embedding.ofIsEmpty, hempty_eq (hU_mem 0 _) rfl (hL' 0) rfl⟩
        fun n prev =>
          have hex := hU_ext n prev.1 (L'.prefixRestrict (n + 1)) (hL' (n + 1)) rfl
            (by rw [L'.prefixRestrict_prefixRestrict (Nat.le_succ n), prev.2])
          ⟨hex.choose, hex.choose_spec.2⟩
    have hstep_compat : ∀ (n : ℕ) (i : Fin n),
        (embSeq (n + 1)).1 i.castSucc = (embSeq n).1 i := fun n i =>
      (hU_ext n (embSeq n).1 (L'.prefixRestrict (n + 1)) (hL' (n + 1)) rfl
        (by rw [L'.prefixRestrict_prefixRestrict (Nat.le_succ n), (embSeq n).2])).choose_spec.1 i
    let φ : ℕ → U_V := fun k => (embSeq (k + 1)).1 ⟨k, Nat.lt_succ_self k⟩
    have hφ_eq : ∀ (n : ℕ) (k : Fin n), (embSeq n).1 k = φ k.1 := by
      intro n
      induction n with
      | zero => intro k; exact Fin.elim0 k
      | succ n ih =>
        intro k
        by_cases hk : k.1 < n
        · have hk_eq : k = (⟨k.1, hk⟩ : Fin n).castSucc := Fin.ext rfl
          rw [hk_eq, hstep_compat n ⟨k.1, hk⟩, ih ⟨k.1, hk⟩]
          rfl
        · have hkeq : k = ⟨n, Nat.lt_succ_self n⟩ :=
            Fin.ext (Nat.eq_of_lt_succ_of_not_lt k.2 hk)
          subst hkeq; rfl
    let φEmb : G' ↪g U :=
      { toFun := φ
        inj' := fun a b hab => by
          let N := max a b + 1
          have ha : a < N := by omega
          have hb : b < N := by omega
          have h1 : (embSeq N).1 ⟨a, ha⟩ = (embSeq N).1 ⟨b, hb⟩ := by
            rw [hφ_eq N ⟨a, ha⟩, hφ_eq N ⟨b, hb⟩, hab]
          exact congrArg Fin.val ((embSeq N).1.injective h1)
        map_rel_iff' := fun {a b} => by
          let N := max a b + 1
          have ha : a < N := by omega
          have hb : b < N := by omega
          have hg : restrictGraph U (embSeq N).1 =
              restrictGraph G' (⟨Fin.val, Fin.val_injective⟩ : Fin N ↪ ℕ) :=
            congrArg LabeledFinGraph.graph (embSeq N).2
          change U.Adj (φ a) (φ b) ↔ G'.Adj a b
          simpa [hφ_eq N ⟨a, ha⟩, hφ_eq N ⟨b, hb⟩] using
            restrictGraph_adj_iff_of_eq hg ⟨a, ha⟩ ⟨b, hb⟩ }
    exact ⟨φEmb.comp hiso.toEmbedding⟩

end LabeledDirectLimit

/-! ### 8. Section 6.3: Necessity Construction and Theorem 3 -/

section Theorem3Proof

variable (C_f : List FinGraph) (C_inf : List (SimpleGraph ℕ))

/-- **Section 6.3 Necessity Core** (shared by Theorem 3 and Section 7):
given `h_inf : C_inf ≠ []` and any countable `(C_f, C_inf)`-free graph `U`, there exist a nonzero
countable ordinal `α` and a global `α`-labeling `L_U` on `U` whose finite restrictions `𝒜`
automatically satisfy `Cond1Inf` (restriction closure + unique empty labeled graph) and `Cond2`
(amalgamation, via single-vertex label injectivity). -/
theorem exists_good_labeling_of_avoidsGen (h_inf : C_inf ≠ [])
    {U_V : Type} [Countable U_V] (U : SimpleGraph U_V)
    (hU : AvoidsGen (finInfToGen C_f C_inf) U) :
    ∃ (α : Ordinal.{0}) (_ : 0 < α) (_ : IsCountableOrd α)
      (L_U : GlobalLabeling C_f C_inf α U),
      let 𝒜 : Set (LabeledFinGraph C_f C_inf α) :=
        { A | ∃ (n : ℕ) (e : Fin n ↪ U_V), L_U.restrict e = A }
      Cond1Inf C_f C_inf 𝒜 ∧ Cond2 C_f C_inf 𝒜 := by
  classical
  have ⟨hf, hi⟩ := (avoidsGen_finInfToGen_iff C_f C_inf U).mp hU
  let iStar : Fin C_inf.length := ⟨0, List.length_pos_of_ne_nil h_inf⟩
  obtain ⟨idx, hidx⟩ := Countable.exists_injective_nat U_V
  have hEmpty : ∀ i : Fin C_inf.length, IsEmpty (PrefixCopyTree C_inf[i] U).Branch := fun i =>
    (free_iff_isEmpty_prefixCopyTree_branch C_inf[i] U).mp (hi C_inf[i] (List.getElem_mem i.2))
  have : ∀ (i : Fin C_inf.length) (j : ℕ), Countable ((PrefixCopyTree C_inf[i] U).Node j) :=
    fun i j => countable_prefixCopyTree_node C_inf[i] U j
  have : ∀ (i : Fin C_inf.length) (j : ℕ), Countable ((prefixGraph C_inf[i] j).Copy U) :=
    fun i j => countable_prefixCopyTree_node C_inf[i] U j
  let ρ : (i : Fin C_inf.length) → (j : ℕ) → (prefixGraph C_inf[i] j).Copy U → Ordinal.{0} :=
    fun i j u => treeRank (PrefixCopyTree C_inf[i] U) (hEmpty i) ⟨j, u⟩
  let offset : (i : Fin C_inf.length) → (j : ℕ) → (prefixGraph C_inf[i] j).Copy U → ℕ :=
    fun i j u =>
      if _ : i = iStar then
        if hj : j = 1 then idx (u ⟨0, by omega⟩) else 0
      else 0
  let lamOrd : (Σ (i : Fin C_inf.length) (j : ℕ), (prefixGraph C_inf[i] j).Copy U) → Ordinal.{0} :=
    fun ⟨i, j, u⟩ => Ordinal.omega0 * ρ i j u + (offset i j u : Ordinal.{0})
  have hlam_cnt : ∀ p, IsCountableOrd (lamOrd p) := fun ⟨i, j, u⟩ =>
    isCountableOrd_add
      (isCountableOrd_mul isCountableOrd_omega0
        (treeRank_countable (PrefixCopyTree C_inf[i] U) (hEmpty i) ⟨j, u⟩))
      (isCountableOrd_nat (offset i j u))
  have : Countable (Σ (i : Fin C_inf.length) (j : ℕ), (prefixGraph C_inf[i] j).Copy U) := inferInstance
  obtain ⟨α, hα_pos, hα_cnt, hα_lt⟩ := exists_strict_upper_bound_countable lamOrd hlam_cnt
  let L_U : GlobalLabeling C_f C_inf α U :=
    { avoids := hf
      label := fun i j u => Ordinal.ToType.mk ⟨lamOrd ⟨i, j, u⟩, hα_lt ⟨i, j, u⟩⟩
      dec := fun i j v => by
        change Ordinal.ToType.mk ⟨lamOrd ⟨i, j + 1, v⟩, _⟩ <
          Ordinal.ToType.mk ⟨lamOrd ⟨i, j, v.comp (prefixStepEmb C_inf[i] j).toCopy⟩, _⟩
        rw [OrderIso.lt_iff_lt]
        change lamOrd ⟨i, j + 1, v⟩ < lamOrd ⟨i, j, v.comp (prefixStepEmb C_inf[i] j).toCopy⟩
        have hlt_rho : ρ i (j + 1) v < ρ i j (v.comp (prefixStepEmb C_inf[i] j).toCopy) :=
          treeRank_lt_parent (PrefixCopyTree C_inf[i] U) (hEmpty i) v
        have h1 : lamOrd ⟨i, j + 1, v⟩ < Ordinal.omega0 * ρ i j (v.comp (prefixStepEmb C_inf[i] j).toCopy) :=
          omega0_mul_add_nat_lt hlt_rho (offset i (j + 1) v)
        exact lt_of_lt_of_le h1 le_self_add }
  let singleCopy (x : U_V) : (prefixGraph C_inf[iStar] 1).Copy U :=
    { toHom :=
        { toFun := fun _ => x
          map_rel' := fun {a b} hadj => by
            have hab : a = b := Subsingleton.elim a b
            subst hab
            exact False.elim ((prefixGraph C_inf[iStar] 1).loopless.irrefl a hadj) }
      injective' := fun a b _ => Subsingleton.elim a b }
  have hsingle_inj : ∀ x y : U_V,
      L_U.label iStar 1 (singleCopy x) = L_U.label iStar 1 (singleCopy y) → x = y := by
    intro x y heq
    have hord : lamOrd ⟨iStar, 1, singleCopy x⟩ = lamOrd ⟨iStar, 1, singleCopy y⟩ := by
      have h1 := congrArg (fun z : α.ToType => z.toOrd.1) heq
      simpa [L_U] using h1
    have hidx_eq : offset iStar 1 (singleCopy x) = offset iStar 1 (singleCopy y) :=
      omega0_mul_add_nat_eq_right hord
    simp only [offset, dite_eq_left_of_eq_true (eq_true rfl), singleCopy] at hidx_eq
    exact hidx hidx_eq
  let 𝒜 : Set (LabeledFinGraph C_f C_inf α) :=
    { A | ∃ (n : ℕ) (e : Fin n ↪ U_V), L_U.restrict e = A }
  refine ⟨α, hα_pos, hα_cnt, L_U, ?_, ?_⟩
  · -- `Cond1Inf`: restriction closure and unique empty labeled graph.
    refine ⟨?_, ?_⟩
    · rintro A ⟨n, e, rfl⟩ m f
      exact ⟨m, f.trans e, (L_U.restrict_restrict e f).symm⟩
    · refine ⟨L_U.restrict (Function.Embedding.ofIsEmpty : Fin 0 ↪ U_V),
        ⟨⟨0, Function.Embedding.ofIsEmpty, rfl⟩, rfl⟩, ?_⟩
      rintro A ⟨⟨n, e, rfl⟩, hA0⟩
      change n = 0 at hA0
      subst hA0
      have he_eq : e = Function.Embedding.ofIsEmpty := by
        ext i; exact Fin.elim0 i
      rw [he_eq]
  · -- `Cond2`: amalgamation in `𝒜`.
    rintro A B₁ B₂ _ ⟨n₁, e₁, rfl⟩ ⟨n₂, e₂, rfl⟩ f₁ f₂
    have hagree : ∀ x : Fin A.graph.n, e₁ (f₁.emb x) = e₂ (f₂.emb x) := by
      intro x
      let ux : (prefixGraph C_inf[iStar] 1).Copy A.graph.toSimpleGraph :=
        { toHom :=
            { toFun := fun _ => x
              map_rel' := fun {a b} hadj => by
                have hab : a = b := Subsingleton.elim a b
                subst hab
                exact False.elim ((prefixGraph C_inf[iStar] 1).loopless.irrefl a hadj) }
          injective' := fun a b _ => Subsingleton.elim a b }
      have h1 : (L_U.restrict e₁).label iStar 1 (f₁.emb.toCopy.comp ux) = A.label iStar 1 ux :=
        f₁.map_label iStar 1 ux
      have h2 : (L_U.restrict e₂).label iStar 1 (f₂.emb.toCopy.comp ux) = A.label iStar 1 ux :=
        f₂.map_label iStar 1 ux
      have hsc1 : (restrictGraphEmb U e₁).toCopy.comp (f₁.emb.toCopy.comp ux) =
          singleCopy (e₁ (f₁.emb x)) := SimpleGraph.Copy.ext fun _ => rfl
      have hsc2 : (restrictGraphEmb U e₂).toCopy.comp (f₂.emb.toCopy.comp ux) =
          singleCopy (e₂ (f₂.emb x)) := SimpleGraph.Copy.ext fun _ => rfl
      apply hsingle_inj
      rw [← hsc1, ← hsc2]
      exact h1.trans h2.symm
    let S : Finset U_V := (Finset.univ.image e₁) ∪ (Finset.univ.image e₂)
    let eqv : Fin S.card ≃ { v : U_V // v ∈ S } := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
    let eC : Fin S.card ↪ U_V := eqv.toEmbedding.trans (Function.Embedding.subtype _)
    let C := L_U.restrict eC
    have hC_mem : C ∈ 𝒜 := ⟨S.card, eC, rfl⟩
    let j₁ : Fin n₁ ↪ Fin S.card :=
      ⟨fun y => eqv.symm ⟨e₁ y, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨y, Finset.mem_univ y, rfl⟩)⟩,
       fun a b hab => e₁.injective (congrArg Subtype.val (eqv.symm.injective hab))⟩
    let j₂ : Fin n₂ ↪ Fin S.card :=
      ⟨fun y => eqv.symm ⟨e₂ y, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y, Finset.mem_univ y, rfl⟩)⟩,
       fun a b hab => e₂.injective (congrArg Subtype.val (eqv.symm.injective hab))⟩
    have heC_j₁ : j₁.trans eC = e₁ := by
      ext y
      change (eqv (eqv.symm ⟨e₁ y, _⟩)).1 = e₁ y
      rw [Equiv.apply_symm_apply]
    have heC_j₂ : j₂.trans eC = e₂ := by
      ext y
      change (eqv (eqv.symm ⟨e₂ y, _⟩)).1 = e₂ y
      rw [Equiv.apply_symm_apply]
    have hC_res₁ : C.restrict j₁ = L_U.restrict e₁ :=
      (L_U.restrict_restrict eC j₁).trans (by rw [heC_j₁])
    have hC_res₂ : C.restrict j₂ = L_U.restrict e₂ :=
      (L_U.restrict_restrict eC j₂).trans (by rw [heC_j₂])
    let g₁ : LabeledEmb (L_U.restrict e₁) C := LabeledEmb.ofRestrictEq hC_res₁
    let g₂ : LabeledEmb (L_U.restrict e₂) C := LabeledEmb.ofRestrictEq hC_res₂
    refine ⟨C, hC_mem, g₁, g₂, fun x => ?_⟩
    apply eC.injective
    change (j₁.trans eC) (f₁.emb x) = (j₂.trans eC) (f₂.emb x)
    rw [heC_j₁, heC_j₂]
    exact hagree x

/-- **Theorem 3 (Section 6.3)** for `(C_f, C_inf)` with `C_inf ≠ []`. -/
theorem theorem3_infinite_forbidden
    (C_f : List FinGraph) (C_inf : List (SimpleGraph ℕ)) (h_inf : C_inf ≠ []) :
    HasStrongUniversalGen (finInfToGen C_f C_inf) ↔ Theorem3Criterion C_f C_inf := by
  constructor
  · rintro ⟨U_V, U, hU_cnt, hU_av, hU_univ⟩
    obtain ⟨α, hα_pos, hα_cnt, L_U, h1inf, h2⟩ :=
      exists_good_labeling_of_avoidsGen C_f C_inf h_inf U hU_av
    let 𝒜 : Set (LabeledFinGraph C_f C_inf α) :=
      { A | ∃ (n : ℕ) (e : Fin n ↪ U_V), L_U.restrict e = A }
    refine ⟨α, hα_pos, hα_cnt, 𝒜, ?_, h2, ?_⟩
    · refine ⟨h1inf.1, h1inf.2, fun H hH => ?_⟩
      have hH_gen : AvoidsGen (finInfToGen C_f C_inf) H.toSimpleGraph := by
        rw [avoidsGen_finInfToGen_iff]
        refine ⟨hH, fun F _ ⟨c⟩ => ?_⟩
        exact (not_finite_iff_infinite.mpr (inferInstance : Infinite ℕ))
          (Finite.of_injective c c.injective)
      obtain ⟨φ⟩ := hU_univ (Fin H.n) H.toSimpleGraph hH_gen
      refine ⟨L_U.restrict φ.toEmbedding, ⟨H.n, φ.toEmbedding, rfl⟩, ?_⟩
      exact restrictGraph_of_embedding φ
    · rw [cond3_iff_all_liftable C_f C_inf hα_cnt 𝒜 h1inf.1]
      intro G hG
      obtain ⟨φ⟩ := hU_univ ℕ G hG
      refine ⟨L_U.comap φ, fun n e => ?_⟩
      rw [GlobalLabeling.comap_restrict]
      exact ⟨n, e.trans φ.toEmbedding, rfl⟩
  · rintro ⟨α, _, hα_cnt, 𝒜, ⟨hres, huniq, hcov⟩, h2, h3⟩
    have hall_lift : ∀ G : SimpleGraph ℕ, AvoidsGen (finInfToGen C_f C_inf) G →
        LiftableTo C_f C_inf 𝒜 G :=
      (cond3_iff_all_liftable C_f C_inf hα_cnt 𝒜 hres).mp h3
    obtain ⟨U_V, U, hU_cnt, L_U, hU_mem, hU_ext⟩ :=
      exists_universal_labeled_graph C_f C_inf hα_cnt 𝒜 ⟨hres, huniq⟩ h2
    refine ⟨U_V, U, hU_cnt, L_U.avoidsGen, fun V hV G hG => ?_⟩
    apply embed_of_liftable C_f C_inf ⟨hres, huniq⟩ L_U hU_mem hU_ext
    by_cases hfin : Finite V
    · obtain ⟨n, ⟨eqv⟩⟩ := Finite.exists_equiv_fin V
      let G' : SimpleGraph (Fin n) := G.map eqv.toEmbedding
      have hiso : G ≃g G' := SimpleGraph.Iso.map eqv G
      classical
      let H : FinGraph := FinGraph.ofSimpleGraph G'
      have hH_iso : G ≃g H.toSimpleGraph := by
        rw [FinGraph.toSimpleGraph_ofSimpleGraph]; exact hiso
      have hH_av : AvoidsFin C_f H.toSimpleGraph :=
        ((avoidsGen_finInfToGen_iff C_f C_inf H.toSimpleGraph).mp
          (avoidsGen_of_embedding hH_iso.symm.toEmbedding hG)).1
      obtain ⟨A, hA_mem, hA_graph⟩ := hcov H hH_av
      have hA_iso : G ≃g A.graph.toSimpleGraph := by
        rw [hA_graph]; exact hH_iso
      refine ⟨(GlobalLabeling.ofLabeledFinGraph A).comap hA_iso.toEmbedding, fun m e => ?_⟩
      rw [GlobalLabeling.comap_restrict, GlobalLabeling.ofLabeledFinGraph_restrict]
      exact hres A hA_mem _
    · have : Infinite V := not_finite_iff_infinite.mp hfin
      obtain ⟨eqv⟩ := nonempty_equiv_nat_of_countable_infinite V
      let G' : SimpleGraph ℕ := G.map eqv.toEmbedding
      have hiso : G ≃g G' := SimpleGraph.Iso.map eqv G
      have hG' : AvoidsGen (finInfToGen C_f C_inf) G' :=
        avoidsGen_of_embedding hiso.symm.toEmbedding hG
      obtain ⟨L', hL'⟩ := hall_lift G' hG'
      refine ⟨L'.comap hiso.toEmbedding, fun m e => ?_⟩
      rw [GlobalLabeling.comap_restrict]
      exact hL' m _

/-- **General Theorem 3 Corollary**: for any finite list `C : List (Σ W : Type u, SimpleGraph W)`
whose countable part contains at least one infinite graph, `HasStrongUniversalGen C` is
equivalent to `Theorem3Criterion C_f C_inf` for a finite/countably-infinite decomposition
`(C_f, C_inf)` of `keepCountable C`. -/
theorem theorem3_general (C : List (Σ W : Type u, SimpleGraph W))
    (h_has_inf : ∃ F ∈ C, Countable F.1 ∧ Infinite F.1) :
    ∃ (C_f : List FinGraph) (C_inf : List (SimpleGraph ℕ)),
      C_inf ≠ [] ∧
      (∀ (V : Type) [Countable V] (G : SimpleGraph V),
        AvoidsGen C G ↔ AvoidsGen (finInfToGen C_f C_inf) G) ∧
      (HasStrongUniversalGen C ↔ Theorem3Criterion C_f C_inf) := by
  obtain ⟨C_f, C_inf, heq, hinf⟩ := exists_finInf_decomposition.{u, 0} C
  have hne : C_inf ≠ [] := hinf.mpr h_has_inf
  refine ⟨C_f, C_inf, hne, heq, ?_⟩
  rw [hasStrongUniversalGen_congr heq]
  exact theorem3_infinite_forbidden C_f C_inf hne

end Theorem3Proof

end CFree
