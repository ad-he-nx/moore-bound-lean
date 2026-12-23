module
-- Adapted from Qiyuan (Alex) Gu’s CFree for Lean 4.35.0. See NOTICE.md and licenses/Apache-2.0.txt.

public import CFree.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Powerset

@[expose] public section

set_option backward.privateInPublic true


/-!
# Section 2.1: Forbidden-Graph Splits and Transversal Tables (Lemma 2.1)

This module formalizes:
- Ordered splits `Split C` of graphs `F ∈ C` into `V(F) = L ⊔ S ⊔ R` with `L, R ≠ ∅`
  and no edges between `L` and `R`.
- The hyperedge family `hyperedges G σ a` and minimal transversal table `table G σ a`.
- Lemma 2.1: Every row has at most `h = ∑_{i=0}^k k^i` minimal transversals of size `≤ |R|`,
  and there is a representative subfamily `E₀` of at most `h` hyperedges with the exact same
  transversals of size `≤ |R|`.
-/

namespace CFree

open SimpleGraph

/-- Maximum vertex count of graphs in `C`, floored at `1`. -/
def maxVerts (C : List FinGraph) : ℕ :=
  max 1 (C.foldr (fun F acc => max F.n acc) 0)

lemma one_le_maxVerts (C : List FinGraph) : 1 ≤ maxVerts C :=
  le_max_left _ _

lemma le_maxVerts {C : List FinGraph} {F : FinGraph} (hF : F ∈ C) : F.n ≤ maxVerts C := by
  refine le_trans ?_ (le_max_right 1 _)
  induction C with
  | nil => simp at hF
  | cons G Cs ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hF with rfl | hmem
    · exact le_max_left _ _
    · exact le_trans (ih hmem) (le_max_right _ _)

/-- Table-size bound `h(C) = ∑_{i=0}^k k^i` from Lemma 2.1. -/
def hBound (C : List FinGraph) : ℕ :=
  let k := maxVerts C
  ∑ i ∈ Finset.range (k + 1), k ^ i

/-! ### Standalone Hypergraph Transversal Lemma (Lemma 2.1) -/

section Hypergraph

variable {V : Type*} [DecidableEq V]

/-- `A` is a transversal of `E` avoiding `rootSet`. -/
def IsTransversal (E : Set (Finset V)) (rootSet A : Finset V) : Prop :=
  Disjoint A rootSet ∧ ∀ e ∈ E, (A ∩ e).Nonempty

/-- `A` is an inclusion-minimal transversal of `E` of size `≤ r` avoiding `rootSet`. -/
def IsMinTransversal (E : Set (Finset V)) (rootSet : Finset V) (r : ℕ) (A : Finset V) : Prop :=
  A.card ≤ r ∧ IsTransversal E rootSet A ∧ ∀ B : Finset V, B ⊂ A → ¬ IsTransversal E rootSet B

private lemma geom_step (k fuel : ℕ) :
    1 + k * (∑ i ∈ Finset.range (fuel + 1), k ^ i) = ∑ i ∈ Finset.range (fuel + 2), k ^ i := by
  induction fuel with
  | zero => simp [Finset.sum_range_succ]
  | succ f ih =>
    rw [Finset.sum_range_succ, Nat.mul_add, ← Nat.add_assoc, ih]
    rw [Finset.sum_range_succ (n := f + 2)]
    congr 1
    ring

/-- Recursive hitting-set search tree of depth `fuel`, returning `(rep, mins)`. -/
private noncomputable def hitSearch (E : Set (Finset V)) (fuel : ℕ) (A : Finset V) :
    Finset (Finset V) × Finset (Finset V) :=
  @dite _ (∀ e ∈ E, (A ∩ e).Nonempty) (Classical.propDecidable _)
    (fun _ => (∅, {A}))
    (fun h =>
      have hex : ∃ e ∈ E, ¬ (A ∩ e).Nonempty := by
        by_contra hno
        apply h
        intro e he
        by_contra hne
        exact hno ⟨e, he, hne⟩
      let e := hex.choose
      match fuel with
      | 0 => ({e}, ∅)
      | fuel' + 1 =>
        let sub := fun v : V => hitSearch E fuel' (insert v A)
        (insert e (e.biUnion fun v => (sub v).1), e.biUnion fun v => (sub v).2))

private lemma hitSearch_props (E : Set (Finset V)) (rootSet : Finset V) (k : ℕ) (hk : 1 ≤ k)
    (hE : ∀ e ∈ E, Disjoint e rootSet ∧ e.card ≤ k) :
    ∀ (fuel : ℕ) (A : Finset V), Disjoint A rootSet →
      let res := hitSearch E fuel A
      (∀ e ∈ res.1, e ∈ E) ∧
      res.1.card ≤ ∑ i ∈ Finset.range (fuel + 1), k ^ i ∧
      res.2.card ≤ ∑ i ∈ Finset.range (fuel + 1), k ^ i ∧
      (∀ M ∈ res.2, IsTransversal E rootSet M) ∧
      (∀ B : Finset V, A ⊆ B → B.card ≤ A.card + fuel →
        (∀ e ∈ res.1, (B ∩ e).Nonempty) →
        (∃ M ∈ res.2, M ⊆ B) ∧ ∀ e ∈ E, (B ∩ e).Nonempty) := by
  intro fuel
  induction fuel with
  | zero =>
    intro A hAd
    unfold hitSearch
    by_cases h : ∀ e ∈ E, (A ∩ e).Nonempty
    · rw [dite_cond_eq_true (eq_true h)]
      refine ⟨by simp, by simp, by simp, ?_, ?_⟩
      · intro M hM
        rw [Finset.mem_singleton] at hM; subst hM
        exact ⟨hAd, h⟩
      · intro B hAB _ _
        refine ⟨⟨A, Finset.mem_singleton_self A, hAB⟩, fun e he => ?_⟩
        exact (h e he).mono (Finset.inter_subset_inter_right hAB)
    · rw [dite_cond_eq_false (eq_false h)]
      have hex : ∃ e ∈ E, ¬ (A ∩ e).Nonempty := by
        by_contra hno; apply h; intro e he; by_contra hne; exact hno ⟨e, he, hne⟩
      let e := hex.choose
      have heE : e ∈ E := hex.choose_spec.1
      have heDisj : ¬ (A ∩ e).Nonempty := hex.choose_spec.2
      refine ⟨by intro x hx; rw [Finset.mem_singleton] at hx; rwa [hx],
        by simp, by simp, by simp, ?_⟩
      intro B hAB hBcard hBrep
      have hBe : (B ∩ e).Nonempty := hBrep e (Finset.mem_singleton_self e)
      have hBA : B = A := (Finset.eq_of_subset_of_card_le hAB (by omega)).symm
      rw [hBA] at hBe
      exact False.elim (heDisj hBe)
  | succ fuel' ih =>
    intro A hAd
    unfold hitSearch
    by_cases h : ∀ e ∈ E, (A ∩ e).Nonempty
    · rw [dite_cond_eq_true (eq_true h)]
      have hge1 : 1 ≤ ∑ i ∈ Finset.range (fuel' + 2), k ^ i := by
        rw [← geom_step k fuel']; omega
      refine ⟨by simp, by simp, by simpa using hge1, ?_, ?_⟩
      · intro M hM
        rw [Finset.mem_singleton] at hM; subst hM
        exact ⟨hAd, h⟩
      · intro B hAB _ _
        refine ⟨⟨A, Finset.mem_singleton_self A, hAB⟩, fun e he => ?_⟩
        exact (h e he).mono (Finset.inter_subset_inter_right hAB)
    · rw [dite_cond_eq_false (eq_false h)]
      have hex : ∃ e ∈ E, ¬ (A ∩ e).Nonempty := by
        by_contra hno; apply h; intro e he; by_contra hne; exact hno ⟨e, he, hne⟩
      let e := hex.choose
      have heE : e ∈ E := hex.choose_spec.1
      have heDisj : ¬ (A ∩ e).Nonempty := hex.choose_spec.2
      have heR : Disjoint e rootSet := (hE e heE).1
      have heCard : e.card ≤ k := (hE e heE).2
      have hsub : ∀ v ∈ e, Disjoint (insert v A) rootSet := by
        intro v hv
        rw [Finset.disjoint_insert_left]
        exact ⟨Finset.disjoint_left.mp heR hv, hAd⟩
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact heE
        · rcases Finset.mem_biUnion.mp hx' with ⟨v, hv, hxv⟩
          exact (ih (insert v A) (hsub v hv)).1 x hxv
      · calc (insert e (e.biUnion fun v => (hitSearch E fuel' (insert v A)).1)).card
            ≤ 1 + (e.biUnion fun v => (hitSearch E fuel' (insert v A)).1).card := by
              have := Finset.card_insert_le e (e.biUnion fun v => (hitSearch E fuel' (insert v A)).1)
              omega
          _ ≤ 1 + ∑ v ∈ e, (hitSearch E fuel' (insert v A)).1.card :=
              Nat.add_le_add_left Finset.card_biUnion_le 1
          _ ≤ 1 + ∑ _v ∈ e, ∑ i ∈ Finset.range (fuel' + 1), k ^ i := by
              refine Nat.add_le_add_left (Finset.sum_le_sum fun v hv => ?_) 1
              exact (ih (insert v A) (hsub v hv)).2.1
          _ = 1 + e.card * (∑ i ∈ Finset.range (fuel' + 1), k ^ i) := by
              simp [Finset.sum_const, smul_eq_mul]
          _ ≤ 1 + k * (∑ i ∈ Finset.range (fuel' + 1), k ^ i) := by
              exact Nat.add_le_add_left (Nat.mul_le_mul_right _ heCard) 1
          _ = ∑ i ∈ Finset.range (fuel' + 2), k ^ i := geom_step k fuel'
      · calc (e.biUnion fun v => (hitSearch E fuel' (insert v A)).2).card
            ≤ ∑ v ∈ e, (hitSearch E fuel' (insert v A)).2.card := Finset.card_biUnion_le
          _ ≤ ∑ _v ∈ e, ∑ i ∈ Finset.range (fuel' + 1), k ^ i :=
              Finset.sum_le_sum fun v hv => (ih (insert v A) (hsub v hv)).2.2.1
          _ = e.card * (∑ i ∈ Finset.range (fuel' + 1), k ^ i) := by
              simp [Finset.sum_const, smul_eq_mul]
          _ ≤ k * (∑ i ∈ Finset.range (fuel' + 1), k ^ i) := Nat.mul_le_mul_right _ heCard
          _ ≤ 1 + k * (∑ i ∈ Finset.range (fuel' + 1), k ^ i) := Nat.le_add_left _ 1
          _ = ∑ i ∈ Finset.range (fuel' + 2), k ^ i := geom_step k fuel'
      · intro M hM
        rcases Finset.mem_biUnion.mp hM with ⟨v, hv, hMv⟩
        exact (ih (insert v A) (hsub v hv)).2.2.2.1 M hMv
      · intro B hAB hBcard hBrep
        have hBe : (B ∩ e).Nonempty := hBrep e (Finset.mem_insert_self _ _)
        rcases hBe with ⟨v, hv⟩
        rw [Finset.mem_inter] at hv
        have hvnotA : v ∉ A := fun hvA => heDisj ⟨v, Finset.mem_inter.mpr ⟨hvA, hv.2⟩⟩
        have hvAB : insert v A ⊆ B := Finset.insert_subset hv.1 hAB
        have hvcard : B.card ≤ (insert v A).card + fuel' := by
          rw [Finset.card_insert_of_notMem hvnotA]; omega
        have hvrep : ∀ e' ∈ (hitSearch E fuel' (insert v A)).1, (B ∩ e').Nonempty := by
          intro e' he'
          exact hBrep e' (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨v, hv.2, he'⟩))
        obtain ⟨⟨M, hM, hMB⟩, hBall⟩ :=
          (ih (insert v A) (hsub v hv.2)).2.2.2.2 B hvAB hvcard hvrep
        exact ⟨⟨M, Finset.mem_biUnion.mpr ⟨v, hv.2, hM⟩, hMB⟩, hBall⟩

/-- **Lemma 2.1 (Abstract hypergraph form)**:
Given a family `E` of finite sets of size `≤ k` disjoint from `rootSet`, and `r ≤ k`:
1. There exists a representative finite subfamily `E₀ ⊆ E` with `|E₀| ≤ ∑_{i=0}^k k^i`
   having the exact same transversals of size `≤ r` as `E`.
2. There is a `Finset` `T` of size `≤ ∑_{i=0}^k k^i` consisting of exactly the inclusion-minimal
   transversals of `E` of size `≤ r`.
3. Every `A ∈ T` is contained in `E₀.biUnion id`. -/
theorem lemma_2_1_abstract (E : Set (Finset V)) (rootSet : Finset V) (k r : ℕ)
    (hk : 1 ≤ k) (hr : r ≤ k)
    (hE : ∀ e ∈ E, Disjoint e rootSet ∧ e.card ≤ k) :
    ∃ (E₀ : Finset (Finset V)) (T : Finset (Finset V)),
      (∀ e ∈ E₀, e ∈ E) ∧
      E₀.card ≤ ∑ i ∈ Finset.range (k + 1), k ^ i ∧
      T.card ≤ ∑ i ∈ Finset.range (k + 1), k ^ i ∧
      (∀ B : Finset V, B.card ≤ r →
        (IsTransversal (E₀ : Set (Finset V)) rootSet B ↔ IsTransversal E rootSet B)) ∧
      (∀ A : Finset V, A ∈ T ↔ IsMinTransversal E rootSet r A) ∧
      (∀ A ∈ T, A ⊆ E₀.biUnion id) := by
  classical
  have hsum : ∑ i ∈ Finset.range (r + 1), k ^ i ≤ ∑ i ∈ Finset.range (k + 1), k ^ i :=
    Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ hr))
  have hprops := hitSearch_props E rootSet k hk hE r ∅ (Finset.disjoint_empty_left rootSet)
  let E₀ := (hitSearch E r ∅).1
  let mins := (hitSearch E r ∅).2
  let T := mins.filter (fun A => IsMinTransversal E rootSet r A)
  have hEquiv : ∀ B : Finset V, B.card ≤ r →
      (IsTransversal (E₀ : Set (Finset V)) rootSet B ↔ IsTransversal E rootSet B) := by
    intro B hBr
    constructor
    · intro ⟨hBd, hBh⟩
      refine ⟨hBd, ?_⟩
      exact (hprops.2.2.2.2 B (Finset.empty_subset B) (by simpa using hBr)
        (fun e he => hBh e he)).2
    · intro ⟨hBd, hBh⟩
      exact ⟨hBd, fun e he => hBh e (hprops.1 e he)⟩
  have hTmem : ∀ A : Finset V, A ∈ T ↔ IsMinTransversal E rootSet r A := by
    intro A
    simp only [T, Finset.mem_filter, and_iff_right_iff_imp]
    intro hmin
    have hBrep : ∀ e ∈ E₀, (A ∩ e).Nonempty := fun e he => hmin.2.1.2 e (hprops.1 e he)
    obtain ⟨M, hM, hMA⟩ := (hprops.2.2.2.2 A (Finset.empty_subset A) (by simpa using hmin.1) hBrep).1
    have hMtr : IsTransversal E rootSet M := hprops.2.2.2.1 M hM
    by_cases heq : M = A
    · rwa [← heq]
    · exact False.elim (hmin.2.2 M (Finset.ssubset_iff_subset_ne.mpr ⟨hMA, heq⟩) hMtr)
  refine ⟨E₀, T, hprops.1, le_trans hprops.2.1 hsum,
    le_trans (Finset.card_filter_le _ _) (le_trans hprops.2.2.1 hsum), hEquiv, hTmem, ?_⟩
  intro A hA
  have hmin := (hTmem A).mp hA
  let A' := A ∩ E₀.biUnion id
  have hA'sub : A' ⊆ A := Finset.inter_subset_left
  have hA'card : A'.card ≤ r := le_trans (Finset.card_le_card hA'sub) hmin.1
  have hA'tr0 : IsTransversal (E₀ : Set (Finset V)) rootSet A' := by
    refine ⟨Disjoint.mono_left hA'sub hmin.2.1.1, fun e he => ?_⟩
    obtain ⟨v, hv⟩ := hmin.2.1.2 e (hprops.1 e he)
    rw [Finset.mem_inter] at hv
    refine ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hv.1, ?_⟩, hv.2⟩⟩
    exact Finset.mem_biUnion.mpr ⟨e, he, hv.2⟩
  have hA'tr : IsTransversal E rootSet A' := (hEquiv A' hA'card).mp hA'tr0
  by_cases heq : A' = A
  · rw [← heq]; exact Finset.inter_subset_right
  · exact False.elim (hmin.2.2 A' (Finset.ssubset_iff_subset_ne.mpr ⟨hA'sub, heq⟩) hA'tr)

end Hypergraph

/-! ### Ordered Splits and Row Tables for Finite Forbidden Graphs -/

/-- An ordered split of a forbidden graph `F ∈ C` into `V(F) = L ⊔ S ⊔ R` with `L, R ≠ ∅`
and no edges between `L` and `R`. -/
structure Split (C : List FinGraph) where
  idx : Fin C.length
  L : Finset (Fin (C[idx]).n)
  S : Finset (Fin (C[idx]).n)
  R : Finset (Fin (C[idx]).n)
  disj_LS : Disjoint L S
  disj_LR : Disjoint L R
  disj_SR : Disjoint S R
  cover : L ∪ S ∪ R = Finset.univ
  L_ne : L.Nonempty
  R_ne : R.Nonempty
  no_edge_LR : ∀ u ∈ L, ∀ v ∈ R, ¬ (C[idx]).toSimpleGraph.Adj u v

namespace Split

variable {C : List FinGraph}

/-- The forbidden graph `F ∈ C` underlying a split. -/
abbrev graph (σ : Split C) : FinGraph := C[σ.idx]

/-- Swapping `L` and `R` gives the dual split. -/
def swap (σ : Split C) : Split C where
  idx := σ.idx
  L := σ.R
  S := σ.S
  R := σ.L
  disj_LS := σ.disj_SR.symm
  disj_LR := σ.disj_LR.symm
  disj_SR := σ.disj_LS.symm
  cover := by
    ext x
    have := Finset.ext_iff.mp σ.cover x
    simp only [Finset.mem_union, Finset.mem_univ, iff_true] at this ⊢
    tauto
  L_ne := σ.R_ne
  R_ne := σ.L_ne
  no_edge_LR u hu v hv h := σ.no_edge_LR v hv u hu (σ.graph.toSimpleGraph.adj_symm h)

@[simp]
lemma swap_swap (σ : Split C) : σ.swap.swap = σ := by
  cases σ; rfl

lemma ext_iff {σ₁ σ₂ : Split C} :
    σ₁ = σ₂ ↔
      ∃ h : σ₁.idx = σ₂.idx,
        σ₁.L.map (Fin.castOrderIso (by rw [h])).toEquiv.toEmbedding = σ₂.L ∧
        σ₁.S.map (Fin.castOrderIso (by rw [h])).toEquiv.toEmbedding = σ₂.S ∧
        σ₁.R.map (Fin.castOrderIso (by rw [h])).toEquiv.toEmbedding = σ₂.R := by
  constructor
  · rintro rfl
    refine ⟨rfl, ?_, ?_, ?_⟩ <;> ext x <;> simp
  · rcases σ₁ with ⟨i₁, L₁, S₁, R₁, _⟩
    rcases σ₂ with ⟨i₂, L₂, S₂, R₂, _⟩
    dsimp only
    rintro ⟨rfl, hL, hS, hR⟩
    have hL' : L₁ = L₂ := by ext x; simpa using Finset.ext_iff.mp hL x
    have hS' : S₁ = S₂ := by ext x; simpa using Finset.ext_iff.mp hS x
    have hR' : R₁ = R₂ := by ext x; simpa using Finset.ext_iff.mp hR x
    subst hL'; subst hS'; subst hR'
    rfl

instance : DecidableEq (Split C) := fun σ₁ σ₂ =>
  if h : σ₁.idx = σ₂.idx then
    if hL : σ₁.L.map (Fin.castOrderIso (by rw [h])).toEquiv.toEmbedding = σ₂.L then
      if hS : σ₁.S.map (Fin.castOrderIso (by rw [h])).toEquiv.toEmbedding = σ₂.S then
        if hR : σ₁.R.map (Fin.castOrderIso (by rw [h])).toEquiv.toEmbedding = σ₂.R then
          isTrue (ext_iff.mpr ⟨h, hL, hS, hR⟩)
        else isFalse fun he => hR (ext_iff.mp he).2.2.2
      else isFalse fun he => hS (ext_iff.mp he).2.2.1
    else isFalse fun he => hL (ext_iff.mp he).2.1
  else isFalse fun he => h (ext_iff.mp he).1

/-- Embedding `Split C` into a finite sigma type to obtain `Fintype (Split C)`. -/
def toSigma (σ : Split C) :
    Σ i : Fin C.length, Finset (Fin (C[i]).n) × Finset (Fin (C[i]).n) × Finset (Fin (C[i]).n) :=
  ⟨σ.idx, σ.L, σ.S, σ.R⟩

lemma toSigma_injective : Function.Injective (toSigma (C := C)) := by
  intro σ₁ σ₂ h
  rcases σ₁ with ⟨i₁, L₁, S₁, R₁, _⟩
  rcases σ₂ with ⟨i₂, L₂, S₂, R₂, _⟩
  simp only [toSigma, Sigma.mk.inj_iff] at h
  rcases h with ⟨rfl, h2⟩
  have h2' := eq_of_heq h2
  rcases Prod.mk.inj h2' with ⟨rfl, h3⟩
  rcases Prod.mk.inj h3 with ⟨rfl, rfl⟩
  rfl

/-- Computable finite enumeration of all splits of `C`. -/
def allSplits (C : List FinGraph) : Finset (Split C) :=
  (Finset.univ : Finset (Σ i : Fin C.length,
    Finset (Fin (C[i]).n) × Finset (Fin (C[i]).n) × Finset (Fin (C[i]).n))).biUnion fun x =>
    let i := x.1
    let L := x.2.1
    let S := x.2.2.1
    let R := x.2.2.2
    if h : Disjoint L S ∧ Disjoint L R ∧ Disjoint S R ∧ L ∪ S ∪ R = Finset.univ ∧
        L.Nonempty ∧ R.Nonempty ∧ ∀ u ∈ L, ∀ v ∈ R, ¬ (C[i]).toSimpleGraph.Adj u v then
      {⟨i, L, S, R, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩}
    else ∅

instance : Fintype (Split C) where
  elems := allSplits C
  complete σ := by
    simp only [allSplits, Finset.mem_biUnion, Finset.mem_univ, true_and]
    cases σ with
    | mk idx L S R dLS dLR dSR cov hL hR noE =>
      refine ⟨⟨idx, L, S, R⟩, ?_⟩
      have hcond : Disjoint L S ∧ Disjoint L R ∧ Disjoint S R ∧
          L ∪ S ∪ R = Finset.univ ∧ L.Nonempty ∧ R.Nonempty ∧
          ∀ u ∈ L, ∀ v ∈ R, ¬ (C[idx]).toSimpleGraph.Adj u v :=
        ⟨dLS, dLR, dSR, cov, hL, hR, noE⟩
      rw [dite_eq_left_of_eq_true (eq_true hcond)]
      exact Finset.mem_singleton_self _

/-- Number of splits `s(C)`. -/
def numSplits (C : List FinGraph) : ℕ := Fintype.card (Split C)

lemma L_card_le (σ : Split C) : σ.L.card ≤ maxVerts C :=
  le_trans (Finset.card_le_univ _) (by simpa using le_maxVerts (List.getElem_mem σ.idx.2))

lemma S_card_le (σ : Split C) : σ.S.card ≤ maxVerts C :=
  le_trans (Finset.card_le_univ _) (by simpa using le_maxVerts (List.getElem_mem σ.idx.2))

lemma R_card_le (σ : Split C) : σ.R.card ≤ maxVerts C :=
  le_trans (Finset.card_le_univ _) (by simpa using le_maxVerts (List.getElem_mem σ.idx.2))

end Split

section RowTables

variable {C : List FinGraph} {V : Type*} [DecidableEq V]

/-- A valid root map `a : σ.S → V` for a split `σ` in a graph `G`: an edge-preserving
injection from `F[S]` into `G`. -/
def IsRootMap (G : SimpleGraph V) (σ : Split C) (a : σ.S → V) : Prop :=
  Function.Injective a ∧
  ∀ u v : σ.S, σ.graph.toSimpleGraph.Adj u.1 v.1 → G.Adj (a u) (a v)

/-- The finite image `a(S)` of a root map. -/
def rootImg {σ : Split C} (a : σ.S → V) : Finset V :=
  Finset.univ.image a

/-- A `P`-extension of `a`: an edge-preserving injection from `F[L ∪ S]` into `G` extending `a`. -/
def IsPExt (G : SimpleGraph V) (σ : Split C) (a : σ.S → V) (f : ↑(σ.L ∪ σ.S) → V) : Prop :=
  Function.Injective f ∧
  (∀ u : σ.S, f ⟨u.1, Finset.mem_union_right σ.L u.2⟩ = a u) ∧
  (∀ u v : ↑(σ.L ∪ σ.S), σ.graph.toSimpleGraph.Adj u.1 v.1 → G.Adj (f u) (f v))

/-- The hyperedge `f(L)` produced by a `P`-extension `f`. -/
def pExtEdge {σ : Split C} (f : ↑(σ.L ∪ σ.S) → V) : Finset V :=
  Finset.univ.image fun u : σ.L => f ⟨u.1, Finset.mem_union_left σ.S u.2⟩

/-- The hyperedge family `ℰ_G(P, a)`. -/
def hyperedges (G : SimpleGraph V) (σ : Split C) (a : σ.S → V) : Set (Finset V) :=
  { e : Finset V | ∃ f : ↑(σ.L ∪ σ.S) → V, IsPExt G σ a f ∧ e = pExtEdge f }

lemma hyperedge_disjoint_and_card {G : SimpleGraph V} {σ : Split C} {a : σ.S → V}
    {e : Finset V} (he : e ∈ hyperedges G σ a) :
    Disjoint e (rootImg a) ∧ e.card ≤ maxVerts C := by
  rcases he with ⟨f, ⟨hinj, hrest, _⟩, rfl⟩
  constructor
  · rw [Finset.disjoint_left]
    intro x hxL hxS
    rcases Finset.mem_image.mp hxL with ⟨u, _, rfl⟩
    rcases Finset.mem_image.mp hxS with ⟨v, _, hv⟩
    rw [← hrest v] at hv
    have heq := hinj hv
    have hu : v.1 = u.1 := congrArg Subtype.val heq
    exact Finset.disjoint_left.mp σ.disj_LS u.2 (hu ▸ v.2)
  · refine le_trans Finset.card_image_le ?_
    simpa using σ.L_card_le

/-- The minimal transversal table `τ_G(P, a; |R|)` as a `Finset (Finset V)`. -/
noncomputable def rowTable (G : SimpleGraph V) (σ : Split C) (a : σ.S → V) : Finset (Finset V) :=
  (lemma_2_1_abstract (hyperedges G σ a) (rootImg a) (maxVerts C) σ.R.card
    (one_le_maxVerts C) σ.R_card_le (fun _ he => hyperedge_disjoint_and_card he)).choose_spec.choose

lemma mem_rowTable_iff (G : SimpleGraph V) (σ : Split C) (a : σ.S → V) (A : Finset V) :
    A ∈ rowTable G σ a ↔ IsMinTransversal (hyperedges G σ a) (rootImg a) σ.R.card A := by
  have h := (lemma_2_1_abstract (hyperedges G σ a) (rootImg a) (maxVerts C) σ.R.card
    (one_le_maxVerts C) σ.R_card_le (fun _ he => hyperedge_disjoint_and_card he)).choose_spec.choose_spec
  exact h.2.2.2.2.1 A

lemma rowTable_card_le (G : SimpleGraph V) (σ : Split C) (a : σ.S → V) :
    (rowTable G σ a).card ≤ hBound C := by
  have h := (lemma_2_1_abstract (hyperedges G σ a) (rootImg a) (maxVerts C) σ.R.card
    (one_le_maxVerts C) σ.R_card_le (fun _ he => hyperedge_disjoint_and_card he)).choose_spec.choose_spec
  exact h.2.2.1

/-- Representative hyperedge subfamily `E₀` of size `≤ h(C)` from Lemma 2.1. -/
noncomputable def rowRepHyperedges (G : SimpleGraph V) (σ : Split C) (a : σ.S → V) :
    Finset (Finset V) :=
  (lemma_2_1_abstract (hyperedges G σ a) (rootImg a) (maxVerts C) σ.R.card
    (one_le_maxVerts C) σ.R_card_le (fun _ he => hyperedge_disjoint_and_card he)).choose

lemma rowRepHyperedges_spec (G : SimpleGraph V) (σ : Split C) (a : σ.S → V) :
    (∀ e ∈ rowRepHyperedges G σ a, e ∈ hyperedges G σ a) ∧
    (rowRepHyperedges G σ a).card ≤ hBound C ∧
    (∀ B : Finset V, B.card ≤ σ.R.card →
      (IsTransversal (rowRepHyperedges G σ a : Set (Finset V)) (rootImg a) B ↔
       IsTransversal (hyperedges G σ a) (rootImg a) B)) ∧
    (∀ A ∈ rowTable G σ a, A ⊆ (rowRepHyperedges G σ a).biUnion id) := by
  have h := (lemma_2_1_abstract (hyperedges G σ a) (rootImg a) (maxVerts C) σ.R.card
    (one_le_maxVerts C) σ.R_card_le (fun _ he => hyperedge_disjoint_and_card he)).choose_spec.choose_spec
  exact ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.2⟩

/-- Key structural property: in a `C`-free graph `G`, any `Q`-extension (`σ.swap`) of `a`
gives a transversal of `hyperedges G σ a` of size `|R|`. -/
lemma qExt_isTransversal {G : SimpleGraph V} (hG : AvoidsFin C G)
    {σ : Split C} {a : σ.S → V} {g : ↑(σ.swap.L ∪ σ.swap.S) → V}
    (hg : IsPExt G σ.swap a g) :
    IsTransversal (hyperedges G σ a) (rootImg a) (pExtEdge g) ∧ (pExtEdge g).card ≤ σ.R.card := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact (hyperedge_disjoint_and_card ⟨g, hg, rfl⟩).1
  · intro e he
    rcases he with ⟨f, hf, rfl⟩
    by_contra hdisj
    -- Combine `f` on `L ∪ S` and `g` on `R ∪ S` to obtain a copy of `σ.graph` in `G`!
    have hdisj' : Disjoint (pExtEdge f) (pExtEdge g) := by
      rw [Finset.disjoint_iff_inter_eq_empty]
      by_contra hne
      obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      rw [Finset.mem_inter] at hx
      exact hdisj ⟨x, Finset.mem_inter.mpr ⟨hx.2, hx.1⟩⟩
    let comb : Fin σ.graph.n → V := fun x =>
      if hLS : x ∈ σ.L ∪ σ.S then f ⟨x, hLS⟩
      else
        have hR : x ∈ σ.R := by
          have hcov : x ∈ σ.L ∪ σ.S ∪ σ.R := by rw [σ.cover]; exact Finset.mem_univ x
          rcases Finset.mem_union.mp hcov with h1 | h2
          · exact False.elim (hLS h1)
          · exact h2
        g ⟨x, Finset.mem_union_left σ.S hR⟩
    have hcomb_S : ∀ x (hx : x ∈ σ.S), comb x = a ⟨x, hx⟩ := by
      intro x hx
      simp only [comb, dif_pos (Finset.mem_union_right σ.L hx)]
      exact hf.2.1 ⟨x, hx⟩
    have hcomb_L : ∀ x (hx : x ∈ σ.L), comb x = f ⟨x, Finset.mem_union_left σ.S hx⟩ := by
      intro x hx
      simp only [comb, dif_pos (Finset.mem_union_left σ.S hx)]
    have hcomb_R : ∀ x (hx : x ∈ σ.R), comb x = g ⟨x, Finset.mem_union_left σ.S hx⟩ := by
      intro x hx
      have hnot : x ∉ σ.L ∪ σ.S := by
        intro hmem
        rcases Finset.mem_union.mp hmem with hL | hS
        · exact Finset.disjoint_left.mp σ.disj_LR hL hx
        · exact Finset.disjoint_left.mp σ.disj_SR hS hx
      simp only [comb, dif_neg hnot]
    have hcomb_RS : ∀ x (hx : x ∈ σ.R ∪ σ.S), comb x = g ⟨x, hx⟩ := by
      intro x hx
      rcases Finset.mem_union.mp hx with hR | hS
      · exact hcomb_R x hR
      · rw [hcomb_S x hS]
        exact (hg.2.1 ⟨x, hS⟩).symm
    have hinj : Function.Injective comb := by
      intro x y hxy
      by_cases hxLS : x ∈ σ.L ∪ σ.S <;> by_cases hyLS : y ∈ σ.L ∪ σ.S
      · simp only [comb, dif_pos hxLS, dif_pos hyLS] at hxy
        exact congrArg Subtype.val (hf.1 hxy)
      · have hyR : y ∈ σ.R := by
          have hcov : y ∈ σ.L ∪ σ.S ∪ σ.R := by rw [σ.cover]; exact Finset.mem_univ y
          exact (Finset.mem_union.mp hcov).resolve_left hyLS
        rcases Finset.mem_union.mp hxLS with hxL | hxS
        · -- `f x = g y` contradicts `Disjoint (pExtEdge f) (pExtEdge g)`
          have hmemL : comb x ∈ pExtEdge f := by
            rw [hcomb_L x hxL]
            exact Finset.mem_image.mpr ⟨⟨x, hxL⟩, Finset.mem_univ _, rfl⟩
          have hmemR : comb x ∈ pExtEdge g := by
            rw [hxy, hcomb_R y hyR]
            exact Finset.mem_image.mpr ⟨⟨y, hyR⟩, Finset.mem_univ _, rfl⟩
          exact False.elim (Finset.disjoint_left.mp hdisj' hmemL hmemR)
        · -- `x ∈ S, y ∈ R`, both in `R ∪ S`, use `hg.1`
          rw [hcomb_RS x (Finset.mem_union_right σ.R hxS),
              hcomb_RS y (Finset.mem_union_left σ.S hyR)] at hxy
          exact congrArg Subtype.val (hg.1 hxy)
      · have hxR : x ∈ σ.R := by
          have hcov : x ∈ σ.L ∪ σ.S ∪ σ.R := by rw [σ.cover]; exact Finset.mem_univ x
          exact (Finset.mem_union.mp hcov).resolve_left hxLS
        rcases Finset.mem_union.mp hyLS with hyL | hyS
        · have hmemL : comb y ∈ pExtEdge f := by
            rw [hcomb_L y hyL]
            exact Finset.mem_image.mpr ⟨⟨y, hyL⟩, Finset.mem_univ _, rfl⟩
          have hmemR : comb y ∈ pExtEdge g := by
            rw [← hxy, hcomb_R x hxR]
            exact Finset.mem_image.mpr ⟨⟨x, hxR⟩, Finset.mem_univ _, rfl⟩
          exact False.elim (Finset.disjoint_left.mp hdisj' hmemL hmemR)
        · rw [hcomb_RS x (Finset.mem_union_left σ.S hxR),
              hcomb_RS y (Finset.mem_union_right σ.R hyS)] at hxy
          exact congrArg Subtype.val (hg.1 hxy)
      · have hxR : x ∈ σ.R := by
          have hcov : x ∈ σ.L ∪ σ.S ∪ σ.R := by rw [σ.cover]; exact Finset.mem_univ x
          exact (Finset.mem_union.mp hcov).resolve_left hxLS
        have hyR : y ∈ σ.R := by
          have hcov : y ∈ σ.L ∪ σ.S ∪ σ.R := by rw [σ.cover]; exact Finset.mem_univ y
          exact (Finset.mem_union.mp hcov).resolve_left hyLS
        rw [hcomb_R x hxR, hcomb_R y hyR] at hxy
        exact congrArg Subtype.val (hg.1 hxy)
    have hhom : ∀ x y : Fin σ.graph.n, σ.graph.toSimpleGraph.Adj x y → G.Adj (comb x) (comb y) := by
      intro x y hadj
      by_cases hxLS : x ∈ σ.L ∪ σ.S <;> by_cases hyLS : y ∈ σ.L ∪ σ.S
      · simp only [comb, dif_pos hxLS, dif_pos hyLS]
        exact hf.2.2 ⟨x, hxLS⟩ ⟨y, hyLS⟩ hadj
      · have hyR : y ∈ σ.R := by
          have hcov : y ∈ σ.L ∪ σ.S ∪ σ.R := by rw [σ.cover]; exact Finset.mem_univ y
          exact (Finset.mem_union.mp hcov).resolve_left hyLS
        rcases Finset.mem_union.mp hxLS with hxL | hxS
        · exact False.elim (σ.no_edge_LR x hxL y hyR hadj)
        · rw [hcomb_RS x (Finset.mem_union_right σ.R hxS),
              hcomb_RS y (Finset.mem_union_left σ.S hyR)]
          exact hg.2.2 ⟨x, Finset.mem_union_right σ.R hxS⟩
            ⟨y, Finset.mem_union_left σ.S hyR⟩ hadj
      · have hxR : x ∈ σ.R := by
          have hcov : x ∈ σ.L ∪ σ.S ∪ σ.R := by rw [σ.cover]; exact Finset.mem_univ x
          exact (Finset.mem_union.mp hcov).resolve_left hxLS
        rcases Finset.mem_union.mp hyLS with hyL | hyS
        · exact False.elim (σ.no_edge_LR y hyL x hxR (σ.graph.toSimpleGraph.adj_symm hadj))
        · rw [hcomb_RS x (Finset.mem_union_left σ.S hxR),
              hcomb_RS y (Finset.mem_union_right σ.R hyS)]
          exact hg.2.2 ⟨x, Finset.mem_union_left σ.S hxR⟩
            ⟨y, Finset.mem_union_right σ.R hyS⟩ hadj
      · have hxR : x ∈ σ.R := by
          have hcov : x ∈ σ.L ∪ σ.S ∪ σ.R := by rw [σ.cover]; exact Finset.mem_univ x
          exact (Finset.mem_union.mp hcov).resolve_left hxLS
        have hyR : y ∈ σ.R := by
          have hcov : y ∈ σ.L ∪ σ.S ∪ σ.R := by rw [σ.cover]; exact Finset.mem_univ y
          exact (Finset.mem_union.mp hcov).resolve_left hyLS
        rw [hcomb_R x hxR, hcomb_R y hyR]
        exact hg.2.2 ⟨x, Finset.mem_union_left σ.S hxR⟩
          ⟨y, Finset.mem_union_left σ.S hyR⟩ hadj
    exact hG σ.graph (List.getElem_mem σ.idx.2) ⟨⟨⟨comb, @hhom⟩, hinj⟩⟩
  · refine le_trans Finset.card_image_le ?_
    rw [Finset.card_univ, Fintype.card_coe]; rfl

/-- `∅ ∈ rowTable G σ a` if and only if `hyperedges G σ a` is empty. -/
lemma empty_mem_rowTable_iff (G : SimpleGraph V) (σ : Split C) (a : σ.S → V) :
    ∅ ∈ rowTable G σ a ↔ hyperedges G σ a = ∅ := by
  rw [mem_rowTable_iff]
  constructor
  · intro ⟨_, ⟨_, hhit⟩, _⟩
    ext e
    simp only [Set.mem_empty_iff_false, iff_false]
    intro he
    have := hhit e he
    simp at this
  · intro hemp
    refine ⟨Nat.zero_le _, ⟨Finset.disjoint_empty_left _, fun e he => ?_⟩, fun B hB => ?_⟩
    · rw [hemp] at he; exact False.elim he
    · exact False.elim (Finset.not_ssubset_empty B hB)

end RowTables

end CFree
