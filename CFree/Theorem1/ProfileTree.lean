module
-- Adapted from Qiyuan (Alex) Gu’s CFree for Lean 4.35.0. See NOTICE.md and licenses/Apache-2.0.txt.

public import CFree.TreeLemmas
public import CFree.Theorem1.Stability

@[expose] public section

set_option backward.privateInPublic true


/-!
# Section 2.3: Depth-`d` Profiles, Profile Trees `T_n(C)`, and Lemma 2.3

This module formalizes:
- `deltaStep C G X` (`Δ_G(X)`) and `iterDelta C G X₀ i` (`X_i`), plus `Xinf` (`X_∞ = ⋃_i X_i`).
- Explicit bounds `xBound C n i` and `MBound C n d` matching Section 2.3 of `PROOF.md`.
- Concrete finite profiles `RawProfile C n d` (with `DecidableEq`, `Fintype`, `Primcodable`),
  root-fixing profile isomorphism `ProfileIso`, validity `IsValidProfile` (arising from a `C`-free
  graph on `Fin M` with `M ≤ MBound C n d` whose recorded rows satisfy `RowStableBounded`),
  canonical representatives `ProfileNode C n d`, and the leveled tree `profileTree C n`.
- **Lemma 2.3**:
  - `profileNode_iff_countable_stable`: valid nodes at level `d` are precisely the depth-`d`
    profiles of countable stable `C`-free graphs with an injective `n`-tuple root.
  - `branch_realized`: every branch of `profileTree C n` is realized by a countable stable
    `C`-free rooted graph.
  - `same_branch_iff_iso_Xinf`: two stable `C`-free rooted graphs realize the same branch iff
    there is a root-fixing graph isomorphism on `X_∞` preserving all row tables along `X_∞`.
-/

namespace CFree

open SimpleGraph

/-! ### Section 1: `deltaStep`, `iterDelta`, and Explicit Bounds -/

section DeltaAndBounds

variable {C : List FinGraph}

/-- The vertex set of an injective `n`-tuple root `a : Fin n ↪ V`. -/
def rootFinset {V : Type*} [DecidableEq V] {n : ℕ} (a : Fin n ↪ V) : Finset V :=
  Finset.univ.image a

lemma rootFinset_card {V : Type*} [DecidableEq V] {n : ℕ} (a : Fin n ↪ V) :
    (rootFinset a).card = n := by
  rw [rootFinset, Finset.card_image_of_injective _ a.injective, Finset.card_univ, Fintype.card_fin]

lemma mem_rootFinset {V : Type*} [DecidableEq V] {n : ℕ} (a : Fin n ↪ V) (k : Fin n) :
    a k ∈ rootFinset a :=
  Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩

/-- `Δ_G(X)`: `X` together with all vertices appearing in any minimal transversal of any valid
row `(σ, r)` whose root image lies in `X`. -/
noncomputable def deltaStep (C : List FinGraph) {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X : Finset V) : Finset V :=
  X ∪ (Finset.univ : Finset (Split C)).biUnion fun σ =>
    (Finset.univ : Finset (σ.S → X)).biUnion fun r =>
      @ite _ (IsRootMap G σ (fun u => (r u).1)) (Classical.propDecidable _)
        ((rowTable G σ (fun u => (r u).1)).biUnion id) ∅

lemma mem_deltaStep_iff {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X : Finset V) (v : V) :
    v ∈ deltaStep C G X ↔
      v ∈ X ∨ ∃ (σ : Split C) (r : σ.S → V),
        IsRootMap G σ r ∧ (∀ u : σ.S, r u ∈ X) ∧ ∃ A ∈ rowTable G σ r, v ∈ A := by
  unfold deltaStep
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro (hvX | ⟨σ, r, hmem⟩)
    · exact Or.inl hvX
    · right
      by_cases hrm : IsRootMap G σ (fun u => (r u).1)
      · simp only [hrm, ↓reduceIte, Finset.mem_biUnion, id_eq] at hmem
        rcases hmem with ⟨A, hA, hvA⟩
        exact ⟨σ, fun u => (r u).1, hrm, fun u => (r u).2, A, hA, hvA⟩
      · simp only [hrm, ↓reduceIte] at hmem
        exact False.elim (Finset.notMem_empty _ hmem)
  · rintro (hvX | ⟨σ, r, hrm, hrX, A, hA, hvA⟩)
    · exact Or.inl hvX
    · right
      refine ⟨σ, fun u => ⟨r u, hrX u⟩, ?_⟩
      simp only [hrm, ↓reduceIte, Finset.mem_biUnion, id_eq]
      exact ⟨A, hA, hvA⟩

lemma subset_deltaStep {V : Type*} [DecidableEq V] (G : SimpleGraph V) (X : Finset V) :
    X ⊆ deltaStep C G X :=
  fun _ hv => (mem_deltaStep_iff G X _).mpr (Or.inl hv)

lemma subset_deltaStep_of_rowTable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {X : Finset V} {σ : Split C} {r : σ.S → V} (hrm : IsRootMap G σ r)
    (hrX : ∀ u : σ.S, r u ∈ X) {A : Finset V} (hA : A ∈ rowTable G σ r) :
    A ⊆ deltaStep C G X :=
  fun v hv => (mem_deltaStep_iff G X v).mpr (Or.inr ⟨σ, r, hrm, hrX, A, hA, hv⟩)

/-- Iterated `Δ_G` closure: `X_0 = X₀`, `X_{i+1} = Δ_G(X_i)`. -/
noncomputable def iterDelta (C : List FinGraph) {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X₀ : Finset V) : ℕ → Finset V
  | 0 => X₀
  | i + 1 => deltaStep C G (iterDelta C G X₀ i)

lemma iterDelta_mono {V : Type*} [DecidableEq V] (G : SimpleGraph V) (X₀ : Finset V)
    {i j : ℕ} (h : i ≤ j) :
    iterDelta C G X₀ i ⊆ iterDelta C G X₀ j := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | step _ ih => exact Finset.Subset.trans ih (subset_deltaStep G _)

lemma mem_iterDelta_root {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    {n : ℕ} (a : Fin n ↪ V) (i : ℕ) (k : Fin n) :
    a k ∈ iterDelta C G (rootFinset a) i :=
  iterDelta_mono G (rootFinset a) (Nat.zero_le i) (mem_rootFinset a k)

/-- `X_∞ = ⋃_i X_i` for a rooted graph `(G, a)`. -/
def Xinf (C : List FinGraph) {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) {n : ℕ} (a : Fin n ↪ V) : Set V :=
  ⋃ i : ℕ, (iterDelta C G (rootFinset a) i : Set V)

lemma mem_Xinf_iff {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    {n : ℕ} (a : Fin n ↪ V) (v : V) :
    v ∈ Xinf C G a ↔ ∃ i : ℕ, v ∈ iterDelta C G (rootFinset a) i := by
  simp [Xinf]

lemma mem_Xinf_root {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    {n : ℕ} (a : Fin n ↪ V) (k : Fin n) :
    a k ∈ Xinf C G a :=
  (mem_Xinf_iff G a (a k)).mpr ⟨0, mem_rootFinset a k⟩

lemma exists_stage_of_finset_Xinf {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {n : ℕ} {a : Fin n ↪ V} {S : Finset V} (hS : ∀ v ∈ S, v ∈ Xinf C G a) :
    ∃ d : ℕ, ∀ v ∈ S, v ∈ iterDelta C G (rootFinset a) d := by
  have hex : ∀ v : S, ∃ i : ℕ, v.1 ∈ iterDelta C G (rootFinset a) i := fun v =>
    (mem_Xinf_iff G a v.1).mp (hS v.1 v.2)
  let stage : S → ℕ := fun v => (hex v).choose
  let d : ℕ := (Finset.univ : Finset S).sup stage
  refine ⟨d, fun v hv => ?_⟩
  have hle : stage ⟨v, hv⟩ ≤ d := Finset.le_sup (f := stage) (Finset.mem_univ (⟨v, hv⟩ : S))
  exact iterDelta_mono G (rootFinset a) hle (hex ⟨v, hv⟩).choose_spec

lemma Xinf_closed_rowTable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {n : ℕ} {a : Fin n ↪ V} {σ : Split C} {r : σ.S → V}
    (hrm : IsRootMap G σ r) (hr : ∀ u : σ.S, r u ∈ Xinf C G a)
    {A : Finset V} (hA : A ∈ rowTable G σ r) :
    ∀ v ∈ A, v ∈ Xinf C G a := by
  have hS : ∀ x ∈ rootImg r, x ∈ Xinf C G a := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
    exact hr u
  obtain ⟨d, hd⟩ := exists_stage_of_finset_Xinf hS
  have hrd : ∀ u : σ.S, r u ∈ iterDelta C G (rootFinset a) d := fun u =>
    hd (r u) (Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩)
  intro v hv
  exact (mem_Xinf_iff G a v).mpr ⟨d + 1, subset_deltaStep_of_rowTable hrm hrd hA hv⟩

/-- Explicit size bound `x_i` for `|X_i|` from Section 2.3. -/
def xBound (C : List FinGraph) (n : ℕ) : ℕ → ℕ
  | 0 => n
  | i + 1 =>
    xBound C n i + Split.numSplits C * (xBound C n i + 1) ^ maxVerts C * hBound C * maxVerts C

/-- Explicit witness size bound `M(n, d)` from Section 2.3. -/
def MBound (C : List FinGraph) (n d : ℕ) : ℕ :=
  xBound C n d + Split.numSplits C * (xBound C n d + 1) ^ maxVerts C * bBound C

lemma xBound_mono (C : List FinGraph) (n : ℕ) {i j : ℕ} (h : i ≤ j) :
    xBound C n i ≤ xBound C n j := by
  induction h with
  | refl => exact le_refl _
  | step _ ih => exact le_trans ih (Nat.le_add_right _ _)

lemma xBound_le_MBound (C : List FinGraph) (n d : ℕ) :
    xBound C n d ≤ MBound C n d :=
  Nat.le_add_right _ _

lemma card_fun_S_le {V : Type*} (X : Finset V) (σ : Split C) :
    Fintype.card (σ.S → X) ≤ (X.card + 1) ^ maxVerts C := by
  rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_coe]
  calc X.card ^ σ.S.card
      ≤ (X.card + 1) ^ σ.S.card := Nat.pow_le_pow_left (Nat.le_succ _) _
    _ ≤ (X.card + 1) ^ maxVerts C := Nat.pow_le_pow_right (Nat.succ_pos _) σ.S_card_le

lemma deltaStep_card_le (C : List FinGraph) {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (X : Finset V) :
    (deltaStep C G X).card ≤
      X.card + Split.numSplits C * (X.card + 1) ^ maxVerts C * hBound C * maxVerts C := by
  unfold deltaStep
  refine le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left ?_ X.card)
  calc ((Finset.univ : Finset (Split C)).biUnion fun σ =>
          (Finset.univ : Finset (σ.S → X)).biUnion fun r =>
            @ite _ (IsRootMap G σ (fun u => (r u).1)) (Classical.propDecidable _)
              ((rowTable G σ (fun u => (r u).1)).biUnion id) ∅).card
      ≤ ∑ σ : Split C, ((Finset.univ : Finset (σ.S → X)).biUnion fun r =>
          @ite _ (IsRootMap G σ (fun u => (r u).1)) (Classical.propDecidable _)
            ((rowTable G σ (fun u => (r u).1)).biUnion id) ∅).card := Finset.card_biUnion_le
    _ ≤ ∑ σ : Split C, ∑ r : σ.S → X,
          (@ite _ (IsRootMap G σ (fun u => (r u).1)) (Classical.propDecidable _)
            ((rowTable G σ (fun u => (r u).1)).biUnion id) ∅).card :=
          Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
    _ ≤ ∑ σ : Split C, ∑ _r : σ.S → X, hBound C * maxVerts C := by
        refine Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun r _ => ?_
        by_cases hrm : IsRootMap G σ (fun u => (r u).1)
        · simp only [hrm, ↓reduceIte]
          calc ((rowTable G σ (fun u => (r u).1)).biUnion id).card
              ≤ ∑ A ∈ rowTable G σ (fun u => (r u).1), A.card := Finset.card_biUnion_le
            _ ≤ ∑ _A ∈ rowTable G σ (fun u => (r u).1), maxVerts C :=
                Finset.sum_le_sum fun A hA =>
                  le_trans ((mem_rowTable_iff G σ _ A).mp hA).1 σ.R_card_le
            _ = (rowTable G σ (fun u => (r u).1)).card * maxVerts C := by
                simp [Finset.sum_const, smul_eq_mul]
            _ ≤ hBound C * maxVerts C := Nat.mul_le_mul_right _ (rowTable_card_le G σ _)
        · simp only [hrm, ↓reduceIte, Finset.card_empty, Nat.zero_le]
    _ = ∑ σ : Split C, Fintype.card (σ.S → X) * (hBound C * maxVerts C) := by
        simp [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ _σ : Split C, (X.card + 1) ^ maxVerts C * (hBound C * maxVerts C) :=
        Finset.sum_le_sum fun σ _ => Nat.mul_le_mul_right _ (card_fun_S_le X σ)
    _ = Split.numSplits C * ((X.card + 1) ^ maxVerts C * (hBound C * maxVerts C)) := by
        simp [Finset.sum_const, smul_eq_mul, Split.numSplits]
    _ = Split.numSplits C * (X.card + 1) ^ maxVerts C * hBound C * maxVerts C := by ring

lemma iterDelta_card_le {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    {n : ℕ} (a : Fin n ↪ V) (i : ℕ) :
    (iterDelta C G (rootFinset a) i).card ≤ xBound C n i := by
  induction i with
  | zero =>
    simp [iterDelta, xBound, rootFinset_card]
  | succ i ih =>
    simp only [iterDelta, xBound]
    have hstep := deltaStep_card_le C G (iterDelta C G (rootFinset a) i)
    have hpow : ((iterDelta C G (rootFinset a) i).card + 1) ^ maxVerts C ≤
        (xBound C n i + 1) ^ maxVerts C :=
      Nat.pow_le_pow_left (Nat.add_le_add_right ih 1) _
    have hmul : Split.numSplits C * ((iterDelta C G (rootFinset a) i).card + 1) ^ maxVerts C *
          hBound C * maxVerts C ≤
        Split.numSplits C * (xBound C n i + 1) ^ maxVerts C * hBound C * maxVerts C := by
      gcongr
    exact le_trans hstep (Nat.add_le_add ih hmul)

/-! ### Graph Isomorphism & Stability Pushforward Lemmas -/

lemma isRootMap_iff_embedding {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (κ : G ↪g H) {σ : Split C} {r : σ.S → V} :
    IsRootMap H σ (κ ∘ r) ↔ IsRootMap G σ r := by
  constructor
  · intro ⟨hinj, hhom⟩
    refine ⟨fun u v h => hinj (congrArg κ h), fun u v hadj => ?_⟩
    exact κ.map_adj_iff.mp (hhom u v hadj)
  · intro ⟨hinj, hhom⟩
    refine ⟨κ.injective.comp hinj, fun u v hadj => ?_⟩
    exact κ.map_adj_iff.mpr (hhom u v hadj)

lemma hyperedges_map_iso {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    {σ : Split C} {r : σ.S → V} (e : Finset W) :
    e ∈ hyperedges H σ (φ ∘ r) ↔ ∃ e₀ ∈ hyperedges G σ r, e₀.image φ = e := by
  constructor
  · rintro ⟨f, hf, rfl⟩
    refine ⟨pExtEdge (φ.symm ∘ f), ⟨φ.symm ∘ f,
      ⟨φ.symm.injective.comp hf.1, fun u => by simp [hf.2.1 u],
       fun u v hadj => φ.symm.map_adj_iff.mpr (hf.2.2 u v hadj)⟩, rfl⟩, ?_⟩
    ext w
    simp only [pExtEdge, Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
    constructor
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩; exact ⟨u, by simp⟩
    · rintro ⟨u, rfl⟩; exact ⟨φ.symm (f ⟨u.1, Finset.mem_union_left σ.S u.2⟩), ⟨u, rfl⟩, by simp⟩
  · rintro ⟨e₀, he₀, rfl⟩
    exact hyperedge_map_embedding φ.toEmbedding he₀

lemma rowTable_map_iso {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    (σ : Split C) (r : σ.S → V) :
    rowTable H σ (φ ∘ r) = (rowTable G σ r).image (Finset.image φ) := by
  have htr : ∀ A : Finset V,
      IsTransversal (hyperedges H σ (φ ∘ r)) (rootImg (φ ∘ r)) (A.image φ) ↔
      IsTransversal (hyperedges G σ r) (rootImg r) A := by
    intro A
    constructor
    · intro ⟨hdisj, hhit⟩
      refine ⟨?_, ?_⟩
      · rw [Finset.disjoint_left]
        intro v hvA hvR
        rcases Finset.mem_image.mp hvR with ⟨u, _, rfl⟩
        exact Finset.disjoint_left.mp hdisj (Finset.mem_image_of_mem _ hvA)
          (Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩)
      · intro e he
        obtain ⟨w, hw⟩ := hhit (e.image φ) (hyperedge_map_embedding φ.toEmbedding he)
        rw [Finset.mem_inter] at hw
        rcases Finset.mem_image.mp hw.1 with ⟨v₁, hv₁, rfl⟩
        rcases Finset.mem_image.mp hw.2 with ⟨v₂, hv₂, hv⟩
        have heq := φ.injective hv
        exact ⟨v₁, Finset.mem_inter.mpr ⟨hv₁, heq ▸ hv₂⟩⟩
    · intro ⟨hdisj, hhit⟩
      refine ⟨?_, ?_⟩
      · rw [Finset.disjoint_left]
        intro w hwA hwR
        rcases Finset.mem_image.mp hwA with ⟨v, hvA, rfl⟩
        rcases Finset.mem_image.mp hwR with ⟨u, _, hu⟩
        have hvu := φ.injective hu
        exact Finset.disjoint_left.mp hdisj hvA
          (Finset.mem_image.mpr ⟨u, Finset.mem_univ _, hvu⟩)
      · intro e he
        rcases (hyperedges_map_iso φ e).mp he with ⟨e₀, he₀, rfl⟩
        obtain ⟨v, hv⟩ := hhit e₀ he₀
        rw [Finset.mem_inter] at hv
        exact ⟨φ v, Finset.mem_inter.mpr
          ⟨Finset.mem_image_of_mem _ hv.1, Finset.mem_image_of_mem _ hv.2⟩⟩
  have hback : ∀ B : Finset W, (B.image φ.symm).image φ = B := by
    intro B; ext w; simp [Finset.mem_image]
  ext B
  rw [mem_rowTable_iff, Finset.mem_image]
  constructor
  · intro ⟨hBc, hBtr, hBmin⟩
    let A : Finset V := B.image φ.symm
    have hAB : A.image φ = B := hback B
    refine ⟨A, (mem_rowTable_iff G σ r A).mpr ⟨?_, ?_, ?_⟩, hAB⟩
    · rw [Finset.card_image_of_injective _ φ.symm.injective]; exact hBc
    · exact (htr A).mp (hAB.symm ▸ hBtr)
    · intro A' hA' hA'tr
      have hss : A'.image φ ⊂ B := by
        rw [← hAB, Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.image_subset_image hA'.subset, fun heq => hA'.ne ?_⟩
        ext v
        have := Finset.ext_iff.mp heq (φ v)
        simp only [Finset.mem_image, φ.injective.eq_iff, exists_eq_right] at this
        exact this
      exact hBmin (A'.image φ) hss ((htr A').mpr hA'tr)
  · rintro ⟨A, hA, rfl⟩
    have hAmin := (mem_rowTable_iff G σ r A).mp hA
    refine ⟨by rw [Finset.card_image_of_injective _ φ.injective]; exact hAmin.1,
      (htr A).mpr hAmin.2.1, fun B' hB' hB'tr => ?_⟩
    let A' : Finset V := B'.image φ.symm
    have hA'eq : A'.image φ = B' := hback B'
    have hss : A' ⊂ A := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun v hv => ?_, fun heq => hB'.ne (by rw [← hA'eq, heq])⟩
      rcases Finset.mem_image.mp hv with ⟨w, hw, rfl⟩
      have hwA := hB'.subset hw
      rcases Finset.mem_image.mp hwA with ⟨v', hv', rfl⟩
      simpa using hv'
    exact hAmin.2.2 A' hss ((htr A').mp (hA'eq.symm ▸ hB'tr))

private lemma rowStableBounded_of_iso {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (ψ : G₁ ≃g G₂)
    (σ : Split C) (r₁ : σ.S → V₁) (hst : RowStableBounded C G₁ σ r₁) :
    RowStableBounded C G₂ σ (ψ ∘ r₁) := by
  intro m hm K hExt hAv B hB
  rw [rowTable_map_iso ψ σ r₁] at hB
  rcases Finset.mem_image.mp hB with ⟨A, hA, rfl⟩
  let κ : G₁ ↪g K := hExt.emb.comp ψ.toEmbedding
  have htr := rowStableBounded_push_transversal κ hAv hst hA
  have hAeq : A.image κ = (A.image ψ).image Sum.inl := by
    ext x
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨v, hv, rfl⟩; exact ⟨ψ v, ⟨v, hv, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨v, hv, rfl⟩
  have hreq : κ ∘ r₁ = Sum.inl ∘ (ψ ∘ r₁) := rfl
  rwa [hAeq, hreq] at htr

lemma rowStableBounded_iff_iso {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    (σ : Split C) (r : σ.S → V) :
    RowStableBounded C G σ r ↔ RowStableBounded C H σ (φ ∘ r) := by
  refine ⟨rowStableBounded_of_iso φ σ r, fun h => ?_⟩
  have h' := rowStableBounded_of_iso φ.symm σ (φ ∘ r) h
  have hcomp : φ.symm ∘ (φ ∘ r) = r := funext fun u => by simp
  rwa [hcomp] at h'

lemma isStable_iff_iso {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) :
    IsStable C G ↔ IsStable C H := by
  constructor
  · intro h σ r hrm
    have hr : r = φ ∘ (φ.symm ∘ r) := funext fun u => by simp
    have hrm₀ : IsRootMap G σ (φ.symm ∘ r) := by
      rw [hr] at hrm; exact (isRootMap_iff_embedding φ.toEmbedding).mp hrm
    rw [hr]
    exact (rowStableBounded_iff_iso φ σ (φ.symm ∘ r)).mp (h σ (φ.symm ∘ r) hrm₀)
  · intro h σ r hrm
    exact (rowStableBounded_iff_iso φ σ r).mpr
      (h σ (φ ∘ r) ((isRootMap_iff_embedding φ.toEmbedding).mpr hrm))

lemma deltaStep_map_iso {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H) (X : Finset V) :
    deltaStep C H (X.image φ) = (deltaStep C G X).image φ := by
  ext w
  constructor
  · intro hw
    rw [Finset.mem_image]
    rcases (mem_deltaStep_iff H (X.image φ) w).mp hw with hwX | ⟨σ, r, hrm, hrX, B, hB, hwB⟩
    · rcases Finset.mem_image.mp hwX with ⟨v, hvX, rfl⟩
      exact ⟨v, subset_deltaStep G X hvX, rfl⟩
    · let r₀ : σ.S → V := φ.symm ∘ r
      have hr_eq : r = φ ∘ r₀ := funext fun u => by simp [r₀]
      have hrm₀ : IsRootMap G σ r₀ := by
        rw [hr_eq] at hrm; exact (isRootMap_iff_embedding φ.toEmbedding).mp hrm
      have hr₀X : ∀ u : σ.S, r₀ u ∈ X := by
        intro u
        rcases Finset.mem_image.mp (hrX u) with ⟨v, hvX, hv⟩
        simpa [r₀, ← hv] using hvX
      rw [hr_eq, rowTable_map_iso φ σ r₀] at hB
      rcases Finset.mem_image.mp hB with ⟨A, hA, rfl⟩
      rcases Finset.mem_image.mp hwB with ⟨v, hvA, rfl⟩
      exact ⟨v, (mem_deltaStep_iff G X v).mpr (Or.inr ⟨σ, r₀, hrm₀, hr₀X, A, hA, hvA⟩), rfl⟩
  · intro hw
    rcases Finset.mem_image.mp hw with ⟨v, hv, rfl⟩
    rw [mem_deltaStep_iff]
    rcases (mem_deltaStep_iff G X v).mp hv with hvX | ⟨σ, r, hrm, hrX, A, hA, hvA⟩
    · exact Or.inl (Finset.mem_image_of_mem _ hvX)
    · right
      refine ⟨σ, φ ∘ r, (isRootMap_iff_embedding φ.toEmbedding).mpr hrm,
        fun u => Finset.mem_image_of_mem _ (hrX u), A.image φ, ?_, Finset.mem_image_of_mem _ hvA⟩
      rw [rowTable_map_iso φ σ r]
      exact Finset.mem_image_of_mem _ hA

lemma iterDelta_map_iso {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    {n : ℕ} (a : Fin n ↪ V) (i : ℕ) :
    iterDelta C H (rootFinset (a.trans φ.toEquiv.toEmbedding)) i =
      (iterDelta C G (rootFinset a) i).image φ := by
  induction i with
  | zero =>
    ext w
    simp [iterDelta, rootFinset, Finset.mem_image]
  | succ i ih =>
    simp only [iterDelta, ih, deltaStep_map_iso]

/-- Every valid row `(σ, r)` with root image in `X_i` (`i < d`) satisfies `RowStableBounded`. -/
def RecordedRowsStable (C : List FinGraph) {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) {n : ℕ} (a : Fin n ↪ V) (d : ℕ) : Prop :=
  ∀ (i : Fin d) (σ : Split C) (r : σ.S → V),
    IsRootMap G σ r →
    (∀ u : σ.S, r u ∈ iterDelta C G (rootFinset a) i.1) →
    RowStableBounded C G σ r

lemma recordedRowsStable_of_isStable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (hStab : IsStable C G) {n : ℕ} (a : Fin n ↪ V) (d : ℕ) :
    RecordedRowsStable C G a d :=
  fun _ σ r hrm _ => hStab σ r hrm

lemma recordedRowsStable_mono {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {n : ℕ} {a : Fin n ↪ V} {d₁ d₂ : ℕ} (h : d₁ ≤ d₂)
    (hStab : RecordedRowsStable C G a d₂) :
    RecordedRowsStable C G a d₁ :=
  fun i σ r hrm hr => hStab ⟨i.1, lt_of_lt_of_le i.2 h⟩ σ r hrm hr

lemma recordedRowsStable_iff_iso {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    {n : ℕ} (a : Fin n ↪ V) (d : ℕ) :
    RecordedRowsStable C G a d ↔
      RecordedRowsStable C H (a.trans φ.toEquiv.toEmbedding) d := by
  constructor
  · intro h i σ r hrm hr
    let r₀ : σ.S → V := φ.symm ∘ r
    have hr_eq : r = φ ∘ r₀ := funext fun u => by simp [r₀]
    have hrm₀ : IsRootMap G σ r₀ := by
      rw [hr_eq] at hrm; exact (isRootMap_iff_embedding φ.toEmbedding).mp hrm
    have hr₀ : ∀ u : σ.S, r₀ u ∈ iterDelta C G (rootFinset a) i.1 := by
      intro u
      have hu := hr u
      rw [iterDelta_map_iso φ a i.1] at hu
      rcases Finset.mem_image.mp hu with ⟨v, hv, hveq⟩
      simpa [r₀, ← hveq] using hv
    rw [hr_eq]
    exact (rowStableBounded_iff_iso φ σ r₀).mp (h i σ r₀ hrm₀ hr₀)
  · intro h i σ r hrm hr
    have hr' : ∀ u : σ.S,
        (φ ∘ r) u ∈ iterDelta C H (rootFinset (a.trans φ.toEquiv.toEmbedding)) i.1 := by
      intro u
      rw [iterDelta_map_iso φ a i.1]
      exact Finset.mem_image_of_mem _ (hr u)
    exact (rowStableBounded_iff_iso φ σ r).mpr
      (h i σ (φ ∘ r) ((isRootMap_iff_embedding φ.toEmbedding).mpr hrm) hr')

/-- Key pushforward lemma: if all recorded rows up to depth `d` of `(G, a)` are `RowStableBounded`,
then along ANY strong embedding `κ : G ↪g H` into a `C`-free graph `H`, all sets `X_0..X_d`
and all recorded row tables push forward via `κ` and remain `RowStableBounded`. -/
theorem iterDelta_map_of_recordedRowsStable {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (κ : G ↪g H) (hH : AvoidsFin C H)
    {n : ℕ} {a : Fin n ↪ V} {d : ℕ} (hStab : RecordedRowsStable C G a d) :
    (∀ j ≤ d, iterDelta C H (rootFinset (a.trans κ.toEmbedding)) j =
        (iterDelta C G (rootFinset a) j).image κ) ∧
    (∀ (i : Fin d) (σ : Split C) (r : σ.S → V),
      IsRootMap G σ r → (∀ u : σ.S, r u ∈ iterDelta C G (rootFinset a) i.1) →
      rowTable H σ (κ ∘ r) = (rowTable G σ r).image (Finset.image κ)) ∧
    RecordedRowsStable C H (a.trans κ.toEmbedding) d := by
  have hX : ∀ j ≤ d, iterDelta C H (rootFinset (a.trans κ.toEmbedding)) j =
      (iterDelta C G (rootFinset a) j).image κ := by
    intro j hj
    induction j with
    | zero =>
      ext w
      simp [iterDelta, rootFinset, Finset.mem_image]
    | succ j ih =>
      have hjlt : j < d := hj
      have ihj := ih (Nat.le_of_lt hjlt)
      ext w
      simp only [iterDelta]
      constructor
      · intro hw
        rw [Finset.mem_image]
        rcases (mem_deltaStep_iff H _ w).mp hw with hwX | ⟨σ, rH, hrmH, hrHX, B, hB, hwB⟩
        · rw [ihj] at hwX
          rcases Finset.mem_image.mp hwX with ⟨v, hv, rfl⟩
          exact ⟨v, subset_deltaStep G _ hv, rfl⟩
        · have hpre : ∀ u : σ.S, ∃ v ∈ iterDelta C G (rootFinset a) j, κ v = rH u := by
            intro u
            have hu := hrHX u
            rw [ihj] at hu
            exact Finset.mem_image.mp hu
          choose r hrX hrEq using hpre
          have hr_comp : rH = κ ∘ r := funext fun u => (hrEq u).symm
          have hrm : IsRootMap G σ r := by
            rw [hr_comp] at hrmH
            exact (isRootMap_iff_embedding κ).mp hrmH
          have hrowStab := hStab ⟨j, hjlt⟩ σ r hrm hrX
          have htab := (rowTable_eq_of_rowStableBounded κ hH hrowStab).1
          rw [hr_comp, htab] at hB
          rcases Finset.mem_image.mp hB with ⟨A, hA, rfl⟩
          rcases Finset.mem_image.mp hwB with ⟨v, hvA, rfl⟩
          exact ⟨v, (mem_deltaStep_iff G _ v).mpr (Or.inr ⟨σ, r, hrm, hrX, A, hA, hvA⟩), rfl⟩
      · intro hw
        rcases Finset.mem_image.mp hw with ⟨v, hv, rfl⟩
        rw [mem_deltaStep_iff]
        rcases (mem_deltaStep_iff G _ v).mp hv with hvX | ⟨σ, r, hrm, hrX, A, hA, hvA⟩
        · left; rw [ihj]; exact Finset.mem_image_of_mem _ hvX
        · right
          have hrowStab := hStab ⟨j, hjlt⟩ σ r hrm hrX
          have htab := (rowTable_eq_of_rowStableBounded κ hH hrowStab).1
          refine ⟨σ, κ ∘ r, (isRootMap_iff_embedding κ).mpr hrm,
            fun u => by rw [ihj]; exact Finset.mem_image_of_mem _ (hrX u),
            A.image κ, by rw [htab]; exact Finset.mem_image_of_mem _ hA,
            Finset.mem_image_of_mem _ hvA⟩
  refine ⟨hX, ?_, ?_⟩
  · intro i σ r hrm hr
    exact (rowTable_eq_of_rowStableBounded κ hH (hStab i σ r hrm hr)).1
  · intro i σ rH hrmH hrHX
    have hpre : ∀ u : σ.S, ∃ v ∈ iterDelta C G (rootFinset a) i.1, κ v = rH u := by
      intro u
      have hu := hrHX u
      rw [hX i.1 (Nat.le_of_lt i.2)] at hu
      exact Finset.mem_image.mp hu
    choose r hrX hrEq using hpre
    have hr_comp : rH = κ ∘ r := funext fun u => (hrEq u).symm
    have hrm : IsRootMap G σ r := by
      rw [hr_comp] at hrmH
      exact (isRootMap_iff_embedding κ).mp hrmH
    rw [hr_comp]
    exact (rowTable_eq_of_rowStableBounded κ hH (hStab i σ r hrm hrX)).2

/-- Using Lemma 2.2, in any stable `C`-free graph `H` with root `a : Fin n ↪ V`, there is a
finite set `U` of size `≤ MBound C n d` containing `X_d` such that EVERY induced subgraph `W`
containing `U` preserves `X_0..X_d`, all recorded row tables up to depth `d`, and satisfies
`RecordedRowsStable C W aW d`. -/
theorem exists_pinning_finset {V : Type*} [DecidableEq V]
    {H : SimpleGraph V} (hAv : AvoidsFin C H) (hStab : IsStable C H)
    {n : ℕ} (a : Fin n ↪ V) (d : ℕ) :
    ∃ (U : Finset V) (hXdU : iterDelta C H (rootFinset a) d ⊆ U),
      U.card ≤ MBound C n d ∧
      ∀ (S_sub : Set V) (hsub : (U : Set V) ⊆ S_sub),
        let W : SimpleGraph S_sub := H.induce S_sub
        let aW : Fin n ↪ S_sub :=
          ⟨fun k => ⟨a k, hsub (Finset.mem_coe.mpr (hXdU (mem_iterDelta_root H a d k)))⟩,
           fun _ _ h => a.injective (congrArg Subtype.val h)⟩
        AvoidsFin C W ∧
        (∀ j ≤ d, (iterDelta C W (rootFinset aW) j).image Subtype.val =
            iterDelta C H (rootFinset a) j) ∧
        (∀ (i : Fin d) (σ : Split C) (rW : σ.S → S_sub),
          IsRootMap W σ rW →
          (∀ u : σ.S, rW u ∈ iterDelta C W (rootFinset aW) i.1) →
          (rowTable W σ rW).image (Finset.image Subtype.val) = rowTable H σ (Subtype.val ∘ rW) ∧
          RowStableBounded C W σ rW) := by
  cases d with
  | zero =>
    refine ⟨rootFinset a, Finset.Subset.refl _, ?_, ?_⟩
    · rw [rootFinset_card]
      exact le_trans (le_refl n) (xBound_le_MBound C n 0)
    · intro S_sub hsub
      let W : SimpleGraph S_sub := H.induce S_sub
      let aW : Fin n ↪ S_sub :=
        ⟨fun k => ⟨a k, hsub (Finset.mem_coe.mpr (mem_rootFinset a k))⟩,
         fun _ _ h => a.injective (congrArg Subtype.val h)⟩
      refine ⟨avoidsFin_of_embedding (SimpleGraph.Embedding.induce S_sub) hAv, ?_, ?_⟩
      · intro j hj
        have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
        subst hj0
        ext v
        simp only [iterDelta, rootFinset, aW, Finset.mem_image, Finset.mem_univ, true_and,
          Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨_, ⟨k, rfl⟩, rfl⟩; exact ⟨k, rfl⟩
        · rintro ⟨k, rfl⟩; exact ⟨⟨a k, hsub (Finset.mem_coe.mpr (mem_rootFinset a k))⟩, ⟨k, rfl⟩, rfl⟩
      · intro i; exact Fin.elim0 i
  | succ d' =>
    let Xprev := iterDelta C H (rootFinset a) d'
    let Xcur := iterDelta C H (rootFinset a) (d' + 1)
    let pinOf (σ : Split C) (r : σ.S → Xprev) : Finset V :=
      @dite _ (IsRootMap H σ (fun u => (r u).1)) (Classical.propDecidable _)
        (fun hrm => (lemma_2_2_pin_row hAv hStab hrm).choose)
        (fun _ => ∅)
    let U : Finset V := Xcur ∪ (Finset.univ : Finset (Split C)).biUnion fun σ =>
      (Finset.univ : Finset (σ.S → Xprev)).biUnion fun r => pinOf σ r
    have hXcur_sub : Xcur ⊆ U := Finset.subset_union_left
    have hU_card : U.card ≤ MBound C n (d' + 1) := by
      unfold MBound
      have hXc : Xcur.card ≤ xBound C n (d' + 1) := iterDelta_card_le H a (d' + 1)
      have hXp : Xprev.card ≤ xBound C n (d' + 1) :=
        le_trans (iterDelta_card_le H a d') (xBound_mono C n (Nat.le_succ d'))
      refine le_trans (Finset.card_union_le _ _) (Nat.add_le_add hXc ?_)
      calc ((Finset.univ : Finset (Split C)).biUnion fun σ =>
              (Finset.univ : Finset (σ.S → Xprev)).biUnion fun r => pinOf σ r).card
          ≤ ∑ σ : Split C, ((Finset.univ : Finset (σ.S → Xprev)).biUnion fun r => pinOf σ r).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ σ : Split C, ∑ r : σ.S → Xprev, (pinOf σ r).card :=
            Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
        _ ≤ ∑ σ : Split C, ∑ _r : σ.S → Xprev, bBound C := by
            refine Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun r _ => ?_
            dsimp only [pinOf]
            by_cases hrm : IsRootMap H σ (fun u => (r u).1)
            · rw [dite_eq_left_of_eq_true (eq_true hrm)]
              exact (lemma_2_2_pin_row hAv hStab hrm).choose_spec.1
            · rw [dite_eq_right_of_eq_false (eq_false hrm)]
              exact Nat.zero_le _
        _ = ∑ σ : Split C, Fintype.card (σ.S → Xprev) * bBound C := by
            simp [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ _σ : Split C, (Xprev.card + 1) ^ maxVerts C * bBound C :=
            Finset.sum_le_sum fun σ _ => Nat.mul_le_mul_right _ (card_fun_S_le Xprev σ)
        _ = Split.numSplits C * ((Xprev.card + 1) ^ maxVerts C * bBound C) := by
            simp [Finset.sum_const, smul_eq_mul, Split.numSplits]
        _ = Split.numSplits C * (Xprev.card + 1) ^ maxVerts C * bBound C := by ring
        _ ≤ Split.numSplits C * (xBound C n (d' + 1) + 1) ^ maxVerts C * bBound C := by
            have hpow : (Xprev.card + 1) ^ maxVerts C ≤ (xBound C n (d' + 1) + 1) ^ maxVerts C :=
              Nat.pow_le_pow_left (Nat.add_le_add_right hXp 1) _
            gcongr
    refine ⟨U, hXcur_sub, hU_card, ?_⟩
    intro S_sub hsub
    let W : SimpleGraph S_sub := H.induce S_sub
    let aW : Fin n ↪ S_sub :=
      ⟨fun k => ⟨a k, hsub (Finset.mem_coe.mpr (hXcur_sub (mem_iterDelta_root H a (d' + 1) k)))⟩,
       fun _ _ h => a.injective (congrArg Subtype.val h)⟩
    have hpin : ∀ (σ : Split C) (r : σ.S → V) (hrm : IsRootMap H σ r)
        (hrX : ∀ u : σ.S, r u ∈ Xprev),
        let rW : σ.S → S_sub := fun u =>
          ⟨r u, hsub (Finset.mem_coe.mpr (hXcur_sub (iterDelta_mono H (rootFinset a) (Nat.le_succ d') (hrX u))))⟩
        (rowTable W σ rW).image (Finset.image Subtype.val) = rowTable H σ r ∧
        RowStableBounded C W σ rW := by
      intro σ r hrm hrX
      let r' : σ.S → Xprev := fun u => ⟨r u, hrX u⟩
      have hEx := lemma_2_2_pin_row (a := r) hAv hStab hrm
      have hpin_eq : pinOf σ r' = hEx.choose := by
        dsimp only [pinOf]
        exact dite_eq_left_of_eq_true (eq_true hrm)
      have hsubB : (↑(rootImg r ∪ hEx.choose) : Set V) ⊆ S_sub := by
        intro v hv
        apply hsub
        rcases Finset.mem_union.mp (Finset.mem_coe.mp hv) with hvR | hvB
        · rcases Finset.mem_image.mp hvR with ⟨u, _, rfl⟩
          exact Finset.mem_coe.mpr (hXcur_sub (iterDelta_mono H (rootFinset a) (Nat.le_succ d') (hrX u)))
        · refine Finset.mem_coe.mpr (Finset.mem_union_right _ ?_)
          exact Finset.mem_biUnion.mpr ⟨σ, Finset.mem_univ _,
            Finset.mem_biUnion.mpr ⟨r', Finset.mem_univ _, by rw [hpin_eq]; exact hvB⟩⟩
      exact hEx.choose_spec.2 S_sub hsubB
    have hX : ∀ j ≤ d' + 1, (iterDelta C W (rootFinset aW) j).image Subtype.val =
        iterDelta C H (rootFinset a) j := by
      intro j hj
      induction j with
      | zero =>
        ext v
        simp only [iterDelta, rootFinset, aW, Finset.mem_image, Finset.mem_univ, true_and,
          Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨_, ⟨k, rfl⟩, rfl⟩; exact ⟨k, rfl⟩
        · rintro ⟨k, rfl⟩; exact ⟨⟨a k, _⟩, ⟨k, rfl⟩, rfl⟩
      | succ j ih =>
        have hjle : j ≤ d' := Nat.le_of_succ_le_succ hj
        have ihj := ih (Nat.le_of_lt hj)
        ext v
        rw [Finset.mem_image]
        simp only [iterDelta]
        rw [mem_deltaStep_iff]
        constructor
        · rintro ⟨x, hx, rfl⟩
          rcases (mem_deltaStep_iff W _ x).mp hx with hxX | ⟨σ, rW, hrmW, hrWX, AW, hAW, hxAW⟩
          · left; rw [← ihj]; exact Finset.mem_image_of_mem _ hxX
          · right
            have hrmH : IsRootMap H σ (Subtype.val ∘ rW) :=
              (isRootMap_iff_embedding (SimpleGraph.Embedding.induce S_sub)).mpr hrmW
            have hrHX : ∀ u : σ.S, (Subtype.val ∘ rW) u ∈ iterDelta C H (rootFinset a) j := by
              intro u; rw [← ihj]; exact Finset.mem_image_of_mem _ (hrWX u)
            have hrPrev : ∀ u : σ.S, (Subtype.val ∘ rW) u ∈ Xprev := fun u =>
              iterDelta_mono H (rootFinset a) hjle (hrHX u)
            have hp := (hpin σ (Subtype.val ∘ rW) hrmH hrPrev).1
            have hrWeq : rW = (fun u => ⟨(Subtype.val ∘ rW) u,
                hsub (Finset.mem_coe.mpr (hXcur_sub (iterDelta_mono H (rootFinset a) (Nat.le_succ d') (hrPrev u))))⟩) :=
              funext fun _ => Subtype.ext rfl
            rw [← hrWeq] at hp
            refine ⟨σ, Subtype.val ∘ rW, hrmH, hrHX, AW.image Subtype.val, ?_,
              Finset.mem_image_of_mem _ hxAW⟩
            rw [← hp]; exact Finset.mem_image_of_mem _ hAW
        · rintro (hvX | ⟨σ, r, hrmH, hrHX, A, hA, hvA⟩)
          · rw [← ihj] at hvX
            rcases Finset.mem_image.mp hvX with ⟨x, hx, rfl⟩
            exact ⟨x, subset_deltaStep W _ hx, rfl⟩
          · have hrPrev : ∀ u : σ.S, r u ∈ Xprev := fun u =>
              iterDelta_mono H (rootFinset a) hjle (hrHX u)
            let rW : σ.S → S_sub := fun u =>
              ⟨r u, hsub (Finset.mem_coe.mpr (hXcur_sub (iterDelta_mono H (rootFinset a) (Nat.le_succ d') (hrPrev u))))⟩
            have hrmW : IsRootMap W σ rW :=
              (isRootMap_iff_embedding (SimpleGraph.Embedding.induce S_sub)).mp hrmH
            have hrWX : ∀ u : σ.S, rW u ∈ iterDelta C W (rootFinset aW) j := by
              intro u
              have hu := hrHX u
              rw [← ihj] at hu
              rcases Finset.mem_image.mp hu with ⟨y, hy, hyr⟩
              have : rW u = y := Subtype.ext hyr.symm
              rwa [this]
            have hp := (hpin σ r hrmH hrPrev).1
            rw [← hp] at hA
            rcases Finset.mem_image.mp hA with ⟨AW, hAW, rfl⟩
            rcases Finset.mem_image.mp hvA with ⟨x, hxAW, rfl⟩
            exact ⟨x, (mem_deltaStep_iff W _ x).mpr (Or.inr ⟨σ, rW, hrmW, hrWX, AW, hAW, hxAW⟩), rfl⟩
    refine ⟨avoidsFin_of_embedding (SimpleGraph.Embedding.induce S_sub) hAv, hX, ?_⟩
    intro i σ rW hrmW hrWX
    have hrmH : IsRootMap H σ (Subtype.val ∘ rW) :=
      (isRootMap_iff_embedding (SimpleGraph.Embedding.induce S_sub)).mpr hrmW
    have hrPrev : ∀ u : σ.S, (Subtype.val ∘ rW) u ∈ Xprev := by
      intro u
      have hu : (rW u).1 ∈ iterDelta C H (rootFinset a) i.1 := by
        rw [← hX i.1 (Nat.le_of_lt i.2)]
        exact Finset.mem_image_of_mem _ (hrWX u)
      exact iterDelta_mono H (rootFinset a) (Nat.le_of_lt_succ i.2) hu
    have hp := hpin σ (Subtype.val ∘ rW) hrmH hrPrev
    have hrWeq : rW = (fun u => ⟨(Subtype.val ∘ rW) u,
        hsub (Finset.mem_coe.mpr (hXcur_sub (iterDelta_mono H (rootFinset a) (Nat.le_succ d') (hrPrev u))))⟩) :=
      funext fun _ => Subtype.ext rfl
    rw [← hrWeq] at hp
    exact hp

end DeltaAndBounds

/-! ### Section 2: Concrete Finite Profiles `RawProfile`, `ProfileIso`, `ProfileNode`, `profileTree` -/

section ProfileDefs

/-- Helper: every predicate on a finite `Primcodable` type is `PrimrecPred`. -/
lemma primrecPred_of_finite {α : Type*} [Fintype α] [DecidableEq α] [Primcodable α]
    (P : α → Prop) : PrimrecPred P := by
  letI : DecidablePred P := Classical.decPred P
  let L : List α := (Finset.univ.filter P).toList
  have h : ∀ x : α, (∃ a ∈ L, a = id x) ↔ P x := fun x => by
    simp [L]
  exact PrimrecPred.of_eq
    ((PrimrecRel.exists_mem_list (R := fun a x : α => a = x) Primrec.eq).comp
      (Primrec.const L) Primrec.id)
    h

/-- Concrete finite representation of a depth-`d` profile of an `n`-rooted graph for `C`. -/
structure RawProfile (C : List FinGraph) (n d : ℕ) where
  root : Fin n → Fin (xBound C n d)
  sets : Fin (d + 1) → Finset (Fin (xBound C n d))
  adj : Fin (xBound C n d) → Fin (xBound C n d) → Bool
  tables : ∀ σ : Split C, (σ.S → Fin (xBound C n d)) → Finset (Finset (Fin (xBound C n d)))

namespace RawProfile

variable {C : List FinGraph} {n d : ℕ}

/-- Product-type equivalence for `RawProfile C n d`. -/
def toProdEquiv (C : List FinGraph) (n d : ℕ) :
    RawProfile C n d ≃
      (Fin n → Fin (xBound C n d)) ×
      (Fin (d + 1) → Finset (Fin (xBound C n d))) ×
      (Fin (xBound C n d) → Fin (xBound C n d) → Bool) ×
      (∀ σ : Split C, (σ.S → Fin (xBound C n d)) → Finset (Finset (Fin (xBound C n d)))) where
  toFun p := (p.root, p.sets, p.adj, p.tables)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
  left_inv p := by cases p; rfl
  right_inv t := by rcases t with ⟨_, _, _, _⟩; rfl

instance : DecidableEq (RawProfile C n d) := fun p q =>
  decidable_of_iff
    ((∀ k, p.root k = q.root k) ∧
     (∀ j, p.sets j = q.sets j) ∧
     (∀ u v, p.adj u v = q.adj u v) ∧
     (∀ σ r, p.tables σ r = q.tables σ r))
    (by
      constructor
      · rintro ⟨hr, hs, ha, ht⟩
        cases p; cases q
        simp only at hr hs ha ht
        congr 1
        · funext k; exact hr k
        · funext j; exact hs j
        · funext u v; exact ha u v
        · funext σ r; exact ht σ r
      · rintro rfl; exact ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩)

instance : Fintype (RawProfile C n d) :=
  Fintype.ofEquiv _ (toProdEquiv C n d).symm

noncomputable instance : Primcodable (RawProfile C n d) :=
  Primcodable.ofEquiv (Fin (Fintype.card (RawProfile C n d))) (Fintype.equivFin (RawProfile C n d))

/-- Root-map predicate evaluated inside a `RawProfile`. -/
def IsRawRootMap (p : RawProfile C n d) (σ : Split C) (r : σ.S → p.sets (Fin.last d)) : Prop :=
  Function.Injective r ∧
  ∀ u v : σ.S, σ.graph.toSimpleGraph.Adj u.1 v.1 → p.adj (r u).1 (r v).1 = true

end RawProfile

/-- Root-fixing profile isomorphism between two depth-`d` raw profiles, preserving nested sets
`X_0..X_d`, the induced graph `G[X_d]`, and all recorded row tables (for `i < d`). -/
def ProfileIso {C : List FinGraph} {n d : ℕ} (p₁ p₂ : RawProfile C n d) : Prop :=
  ∃ e : (p₁.sets (Fin.last d)) ≃ (p₂.sets (Fin.last d)),
    (∀ k : Fin n,
      (p₁.root k ∈ p₁.sets (Fin.last d) ↔ p₂.root k ∈ p₂.sets (Fin.last d)) ∧
      ∀ h₁ : p₁.root k ∈ p₁.sets (Fin.last d), (e ⟨p₁.root k, h₁⟩).1 = p₂.root k) ∧
    (∀ (j : Fin (d + 1)) (v : p₁.sets (Fin.last d)),
      v.1 ∈ p₁.sets j ↔ (e v).1 ∈ p₂.sets j) ∧
    (∀ u v : p₁.sets (Fin.last d),
      p₁.adj u.1 v.1 = p₂.adj (e u).1 (e v).1) ∧
    (∀ (i : Fin d) (σ : Split C) (r : σ.S → p₁.sets (Fin.last d)),
      p₁.IsRawRootMap σ r →
      (∀ u : σ.S, (r u).1 ∈ p₁.sets i.castSucc) →
      ∀ A : Finset (p₁.sets (Fin.last d)),
        A.image Subtype.val ∈ p₁.tables σ (fun u => (r u).1) ↔
        (A.image e).image Subtype.val ∈ p₂.tables σ (fun u => (e (r u)).1))

lemma ProfileIso.refl {C : List FinGraph} {n d : ℕ} (p : RawProfile C n d) :
    ProfileIso p p :=
  ⟨Equiv.refl _,
   fun _ => ⟨Iff.rfl, fun _ => rfl⟩,
   fun _ _ => Iff.rfl,
   fun _ _ => rfl,
   fun _ _ _ _ _ A => by simp⟩

lemma ProfileIso.symm {C : List FinGraph} {n d : ℕ} {p₁ p₂ : RawProfile C n d}
    (h : ProfileIso p₁ p₂) : ProfileIso p₂ p₁ := by
  rcases h with ⟨e, hroot, hsets, hadj, htabs⟩
  refine ⟨e.symm, ?_, ?_, ?_, ?_⟩
  · intro k
    refine ⟨(hroot k).1.symm, fun h₂ => ?_⟩
    have h₁ : p₁.root k ∈ p₁.sets (Fin.last d) := (hroot k).1.mpr h₂
    have heq : e ⟨p₁.root k, h₁⟩ = ⟨p₂.root k, h₂⟩ := Subtype.ext ((hroot k).2 h₁)
    rw [← heq, e.symm_apply_apply]
  · intro j v
    have hs := hsets j (e.symm v)
    simpa using hs.symm
  · intro u v
    have ha := hadj (e.symm u) (e.symm v)
    simpa using ha.symm
  · intro i σ r₂ hrm₂ hr₂ A₂
    let r₁ : σ.S → p₁.sets (Fin.last d) := e.symm ∘ r₂
    have hrm₁ : p₁.IsRawRootMap σ r₁ := by
      refine ⟨e.symm.injective.comp hrm₂.1, fun u v had => ?_⟩
      have ha := hadj (e.symm (r₂ u)) (e.symm (r₂ v))
      simp only [Equiv.apply_symm_apply] at ha
      dsimp only [r₁, Function.comp_apply]
      rw [ha]
      exact hrm₂.2 u v had
    have hr₁ : ∀ u : σ.S, (r₁ u).1 ∈ p₁.sets i.castSucc := fun u => by
      have hs := hsets i.castSucc (e.symm (r₂ u))
      simp only [Equiv.apply_symm_apply] at hs
      exact hs.mpr (hr₂ u)
    let A₁ : Finset (p₁.sets (Fin.last d)) := A₂.image e.symm
    have hA₁e : A₁.image e = A₂ := by
      dsimp only [A₁]
      rw [Finset.image_image]
      ext x
      simp only [Finset.mem_image, Function.comp_apply, Equiv.apply_symm_apply, exists_eq_right]
    have htab := htabs i σ r₁ hrm₁ hr₁ A₁
    have her : (fun u => (e (r₁ u)).1) = (fun u => (r₂ u).1) := funext fun u => by simp [r₁]
    rw [hA₁e, her] at htab
    exact htab.symm

lemma ProfileIso.trans {C : List FinGraph} {n d : ℕ} {p₁ p₂ p₃ : RawProfile C n d}
    (h₁₂ : ProfileIso p₁ p₂) (h₂₃ : ProfileIso p₂ p₃) : ProfileIso p₁ p₃ := by
  rcases h₁₂ with ⟨e₁, hr₁, hs₁, ha₁, ht₁⟩
  rcases h₂₃ with ⟨e₂, hr₂, hs₂, ha₂, ht₂⟩
  refine ⟨e₁.trans e₂, ?_, ?_, ?_, ?_⟩
  · intro k
    refine ⟨(hr₁ k).1.trans (hr₂ k).1, fun h₁ => ?_⟩
    have h₂ : p₂.root k ∈ p₂.sets (Fin.last d) := (hr₁ k).1.mp h₁
    have he₁ : e₁ ⟨p₁.root k, h₁⟩ = ⟨p₂.root k, h₂⟩ := Subtype.ext ((hr₁ k).2 h₁)
    simp only [Equiv.trans_apply, he₁]
    exact (hr₂ k).2 h₂
  · intro j v
    exact (hs₁ j v).trans (hs₂ j (e₁ v))
  · intro u v
    exact (ha₁ u v).trans (ha₂ (e₁ u) (e₁ v))
  · intro i σ r₁ hrm₁ hr₁S A₁
    let r₂ : σ.S → p₂.sets (Fin.last d) := e₁ ∘ r₁
    have hrm₂ : p₂.IsRawRootMap σ r₂ :=
      ⟨e₁.injective.comp hrm₁.1, fun u v had => by
        dsimp only [r₂, Function.comp_apply]
        rw [← ha₁ (r₁ u) (r₁ v)]; exact hrm₁.2 u v had⟩
    have hr₂S : ∀ u : σ.S, (r₂ u).1 ∈ p₂.sets i.castSucc := fun u =>
      (hs₁ i.castSucc (r₁ u)).mp (hr₁S u)
    have h1 := ht₁ i σ r₁ hrm₁ hr₁S A₁
    have h2 := ht₂ i σ r₂ hrm₂ hr₂S (A₁.image e₁)
    have hcomp : (A₁.image e₁).image e₂ = A₁.image (e₁.trans e₂) := by
      rw [Finset.image_image]
      rfl
    rw [hcomp] at h2
    exact h1.trans h2

/-- Extract the depth-`d` `RawProfile` of a rooted graph `(V, G, a)` using an injection
`ι : X_d ↪ Fin (xBound C n d)`. -/
noncomputable def rawProfileOfGraph (C : List FinGraph) {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) {n : ℕ} (a : Fin n ↪ V) (d : ℕ)
    (ι : iterDelta C G (rootFinset a) d ↪ Fin (xBound C n d)) : RawProfile C n d :=
  let Xd := iterDelta C G (rootFinset a) d
  { root := fun k => ι ⟨a k, mem_iterDelta_root G a d k⟩
    sets := fun j =>
      (iterDelta C G (rootFinset a) j.1).attach.image fun x =>
        ι ⟨x.1, iterDelta_mono G (rootFinset a) (Nat.le_of_lt_succ j.2) x.2⟩
    adj := fun u v =>
      @dite _ (∃ x : Xd, ι x = u) (Classical.propDecidable _)
        (fun hu =>
          @dite _ (∃ y : Xd, ι y = v) (Classical.propDecidable _)
            (fun hv => @decide (G.Adj hu.choose.1 hv.choose.1) (Classical.propDecidable _))
            (fun _ => false))
        (fun _ => false)
    tables := fun σ r =>
      @dite _ (∀ u : σ.S, ∃ x : Xd, ι x = r u) (Classical.propDecidable _)
        (fun hr =>
          (rowTable G σ (fun u => (hr u).choose.1)).image fun A =>
            (A.filter (· ∈ Xd)).attach.image fun x => ι ⟨x.1, (Finset.mem_filter.mp x.2).2⟩)
        (fun _ => ∅) }

/-- Existence of a default injection `X_d ↪ Fin (xBound C n d)` for any rooted graph `(G, a)`. -/
noncomputable def defaultXdInj (C : List FinGraph) {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) {n : ℕ} (a : Fin n ↪ V) (d : ℕ) :
    iterDelta C G (rootFinset a) d ↪ Fin (xBound C n d) :=
  let e : iterDelta C G (rootFinset a) d ≃ Fin (iterDelta C G (rootFinset a) d).card :=
    Fintype.equivFinOfCardEq (Fintype.card_coe _)
  e.toEmbedding.trans (Fin.castLEEmb (iterDelta_card_le G a d))

section RawProfileOfGraphLemmas

variable {C : List FinGraph}

lemma rawProfileOfGraph_sets_mem {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) {n : ℕ} (a : Fin n ↪ V) (d : ℕ)
    (ι : iterDelta C G (rootFinset a) d ↪ Fin (xBound C n d))
    (j : Fin (d + 1)) (u : Fin (xBound C n d)) :
    u ∈ (rawProfileOfGraph C G a d ι).sets j ↔
      ∃ x : iterDelta C G (rootFinset a) d, x.1 ∈ iterDelta C G (rootFinset a) j.1 ∧ ι x = u := by
  simp only [rawProfileOfGraph, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨v, hvj, rfl⟩
    exact ⟨v, iterDelta_mono G (rootFinset a) (Nat.le_of_lt_succ j.2) hvj, hvj, rfl⟩
  · rintro ⟨v, _, hvj, rfl⟩
    exact ⟨v, hvj, rfl⟩

lemma rawProfileOfGraph_sets_last_mem {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) {n : ℕ} (a : Fin n ↪ V) (d : ℕ)
    (ι : iterDelta C G (rootFinset a) d ↪ Fin (xBound C n d))
    (u : Fin (xBound C n d)) :
    u ∈ (rawProfileOfGraph C G a d ι).sets (Fin.last d) ↔
      ∃ x : iterDelta C G (rootFinset a) d, ι x = u := by
  rw [rawProfileOfGraph_sets_mem]
  constructor
  · rintro ⟨x, _, h⟩; exact ⟨x, h⟩
  · rintro ⟨x, h⟩; exact ⟨x, x.2, h⟩

/-- The canonical bijection between `X_d` and the top set of `rawProfileOfGraph`. -/
noncomputable def rawProfileOfGraphEquiv {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) {n : ℕ} (a : Fin n ↪ V) (d : ℕ)
    (ι : iterDelta C G (rootFinset a) d ↪ Fin (xBound C n d)) :
    iterDelta C G (rootFinset a) d ≃ (rawProfileOfGraph C G a d ι).sets (Fin.last d) :=
  Equiv.ofBijective
    (fun x => ⟨ι x, (rawProfileOfGraph_sets_last_mem G a d ι (ι x)).mpr ⟨x, rfl⟩⟩)
    ⟨fun _ _ h => ι.injective (congrArg Subtype.val h),
     fun u => by
       obtain ⟨x, hx⟩ := (rawProfileOfGraph_sets_last_mem G a d ι u.1).mp u.2
       exact ⟨x, Subtype.ext hx⟩⟩

lemma rawProfileOfGraph_adj {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) {n : ℕ} (a : Fin n ↪ V) (d : ℕ)
    (ι : iterDelta C G (rootFinset a) d ↪ Fin (xBound C n d))
    (x y : iterDelta C G (rootFinset a) d) :
    (rawProfileOfGraph C G a d ι).adj (ι x) (ι y) =
      @decide (G.Adj x.1 y.1) (Classical.propDecidable _) := by
  unfold rawProfileOfGraph
  have hx : ∃ z : iterDelta C G (rootFinset a) d, ι z = ι x := ⟨x, rfl⟩
  have hy : ∃ z : iterDelta C G (rootFinset a) d, ι z = ι y := ⟨y, rfl⟩
  dsimp only
  rw [dite_eq_left_of_eq_true (eq_true hx), dite_eq_left_of_eq_true (eq_true hy)]
  have h1 : hx.choose = x := ι.injective hx.choose_spec
  have h2 : hy.choose = y := ι.injective hy.choose_spec
  rw [h1, h2]

lemma rawProfileOfGraph_isRawRootMap_iff {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) {n : ℕ} (a : Fin n ↪ V) (d : ℕ)
    (ι : iterDelta C G (rootFinset a) d ↪ Fin (xBound C n d))
    (σ : Split C) (r : σ.S → iterDelta C G (rootFinset a) d) :
    (rawProfileOfGraph C G a d ι).IsRawRootMap σ (rawProfileOfGraphEquiv G a d ι ∘ r) ↔
      IsRootMap G σ (Subtype.val ∘ r) := by
  constructor
  · intro ⟨hinj, hhom⟩
    refine ⟨fun u v h => hinj (congrArg (rawProfileOfGraphEquiv G a d ι) (Subtype.ext h)),
      fun u v hadj => ?_⟩
    have h1 := hhom u v hadj
    change (rawProfileOfGraph C G a d ι).adj (ι (r u)) (ι (r v)) = true at h1
    rw [rawProfileOfGraph_adj] at h1
    simpa only [Function.comp_apply, decide_eq_true_eq] using h1
  · intro ⟨hinj, hhom⟩
    refine ⟨fun u v h => hinj (congrArg Subtype.val ((rawProfileOfGraphEquiv G a d ι).injective h)),
      fun u v hadj => ?_⟩
    change (rawProfileOfGraph C G a d ι).adj (ι (r u)) (ι (r v)) = true
    rw [rawProfileOfGraph_adj]
    simpa only [Function.comp_apply, decide_eq_true_eq] using hhom u v hadj

lemma rawProfileOfGraph_tables_mem {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) {n : ℕ} (a : Fin n ↪ V) (d : ℕ)
    (ι : iterDelta C G (rootFinset a) d ↪ Fin (xBound C n d))
    (i : Fin d) (σ : Split C) (r : σ.S → iterDelta C G (rootFinset a) d)
    (hrm : IsRootMap G σ (Subtype.val ∘ r))
    (hr : ∀ u : σ.S, (r u).1 ∈ iterDelta C G (rootFinset a) i.1)
    (A : Finset (iterDelta C G (rootFinset a) d)) :
    A.image ι ∈ (rawProfileOfGraph C G a d ι).tables σ (fun u => ι (r u)) ↔
      A.image Subtype.val ∈ rowTable G σ (Subtype.val ∘ r) := by
  unfold rawProfileOfGraph
  dsimp only
  have hex : ∀ u : σ.S, ∃ x : iterDelta C G (rootFinset a) d, ι x = ι (r u) := fun u => ⟨r u, rfl⟩
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  have hchoose : (fun u : σ.S => (hex u).choose.1) = Subtype.val ∘ r := by
    funext u
    exact congrArg Subtype.val (ι.injective (hex u).choose_spec)
  rw [hchoose, Finset.mem_image]
  constructor
  · rintro ⟨B, hB, hBeq⟩
    have hBsub : B ⊆ iterDelta C G (rootFinset a) d :=
      Finset.Subset.trans (subset_deltaStep_of_rowTable hrm hr hB)
        (iterDelta_mono G (rootFinset a) i.2)
    have hBA : A.image Subtype.val = B := by
      ext v
      constructor
      · intro hv
        rcases Finset.mem_image.mp hv with ⟨x, hxA, rfl⟩
        have hxImg : ι x ∈ A.image ι := Finset.mem_image_of_mem _ hxA
        rw [← hBeq] at hxImg
        rcases Finset.mem_image.mp hxImg with ⟨y, _, hy⟩
        have hxy : y.1 = x.1 := congrArg Subtype.val (ι.injective hy)
        exact hxy ▸ (Finset.mem_filter.mp y.2).1
      · intro hvB
        have hvXd : v ∈ iterDelta C G (rootFinset a) d := hBsub hvB
        have hmem : ι ⟨v, hvXd⟩ ∈ A.image ι := by
          rw [← hBeq]
          exact Finset.mem_image.mpr
            ⟨⟨v, Finset.mem_filter.mpr ⟨hvB, hvXd⟩⟩, Finset.mem_attach _ _, rfl⟩
        rcases Finset.mem_image.mp hmem with ⟨x, hxA, hxEq⟩
        have hxv : x = ⟨v, hvXd⟩ := ι.injective hxEq
        exact Finset.mem_image.mpr ⟨x, hxA, congrArg Subtype.val hxv⟩
    rwa [hBA]
  · intro hA
    refine ⟨A.image Subtype.val, hA, ?_⟩
    ext u
    simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_filter]
    constructor
    · rintro ⟨v, ⟨⟨x, hxXd, hxA, rfl⟩, _⟩, rfl⟩
      exact ⟨x, hxXd, hxA, rfl⟩
    · rintro ⟨v, hv, hxA, rfl⟩
      exact ⟨v, ⟨⟨v, hv, hxA, rfl⟩, hv⟩, rfl⟩

/-- Any two graphs whose `X_0..X_d`, `G[X_d]`, and recorded row tables correspond via a bijection
`X_d(G₁) ≃ X_d(G₂)` have `ProfileIso` depth-`d` raw profiles. -/
lemma rawProfileOfGraph_iso_of_bijection {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {n : ℕ} {a₁ : Fin n ↪ V₁} {a₂ : Fin n ↪ V₂} {d : ℕ}
    (ι₁ : iterDelta C G₁ (rootFinset a₁) d ↪ Fin (xBound C n d))
    (ι₂ : iterDelta C G₂ (rootFinset a₂) d ↪ Fin (xBound C n d))
    (φ : iterDelta C G₁ (rootFinset a₁) d ≃ iterDelta C G₂ (rootFinset a₂) d)
    (hroot : ∀ k : Fin n, (φ ⟨a₁ k, mem_iterDelta_root G₁ a₁ d k⟩).1 = a₂ k)
    (hsets : ∀ (j : Fin (d + 1)) (x : iterDelta C G₁ (rootFinset a₁) d),
      x.1 ∈ iterDelta C G₁ (rootFinset a₁) j.1 ↔ (φ x).1 ∈ iterDelta C G₂ (rootFinset a₂) j.1)
    (hadj : ∀ x y : iterDelta C G₁ (rootFinset a₁) d, G₁.Adj x.1 y.1 ↔ G₂.Adj (φ x).1 (φ y).1)
    (htabs : ∀ (i : Fin d) (σ : Split C) (r : σ.S → iterDelta C G₁ (rootFinset a₁) d),
      IsRootMap G₁ σ (Subtype.val ∘ r) →
      (∀ u : σ.S, (r u).1 ∈ iterDelta C G₁ (rootFinset a₁) i.1) →
      ∀ A : Finset (iterDelta C G₁ (rootFinset a₁) d),
        A.image Subtype.val ∈ rowTable G₁ σ (Subtype.val ∘ r) ↔
        (A.image φ).image Subtype.val ∈ rowTable G₂ σ (Subtype.val ∘ φ ∘ r)) :
    ProfileIso (rawProfileOfGraph C G₁ a₁ d ι₁) (rawProfileOfGraph C G₂ a₂ d ι₂) := by
  let e₁ := rawProfileOfGraphEquiv G₁ a₁ d ι₁
  let e₂ := rawProfileOfGraphEquiv G₂ a₂ d ι₂
  let e := (e₁.symm.trans φ).trans e₂
  refine ⟨e, ?_, ?_, ?_, ?_⟩
  · intro k
    have hm₁ : (rawProfileOfGraph C G₁ a₁ d ι₁).root k ∈
        (rawProfileOfGraph C G₁ a₁ d ι₁).sets (Fin.last d) :=
      (rawProfileOfGraph_sets_last_mem G₁ a₁ d ι₁ _).mpr ⟨⟨a₁ k, mem_iterDelta_root G₁ a₁ d k⟩, rfl⟩
    have hm₂ : (rawProfileOfGraph C G₂ a₂ d ι₂).root k ∈
        (rawProfileOfGraph C G₂ a₂ d ι₂).sets (Fin.last d) :=
      (rawProfileOfGraph_sets_last_mem G₂ a₂ d ι₂ _).mpr ⟨⟨a₂ k, mem_iterDelta_root G₂ a₂ d k⟩, rfl⟩
    refine ⟨⟨fun _ => hm₂, fun _ => hm₁⟩, fun h₁ => ?_⟩
    have he₁ : e₁.symm ⟨(rawProfileOfGraph C G₁ a₁ d ι₁).root k, h₁⟩ =
        ⟨a₁ k, mem_iterDelta_root G₁ a₁ d k⟩ := by
      apply e₁.injective
      rw [e₁.apply_symm_apply]
      exact Subtype.ext rfl
    change ι₂ (φ (e₁.symm ⟨(rawProfileOfGraph C G₁ a₁ d ι₁).root k, h₁⟩)) =
      ι₂ ⟨a₂ k, mem_iterDelta_root G₂ a₂ d k⟩
    rw [he₁]
    exact congrArg ι₂ (Subtype.ext (hroot k))
  · intro j u
    obtain ⟨x, rfl⟩ := e₁.surjective u
    have he : e (e₁ x) = e₂ (φ x) := by simp [e]
    rw [he]
    change ι₁ x ∈ (rawProfileOfGraph C G₁ a₁ d ι₁).sets j ↔
      ι₂ (φ x) ∈ (rawProfileOfGraph C G₂ a₂ d ι₂).sets j
    rw [rawProfileOfGraph_sets_mem, rawProfileOfGraph_sets_mem]
    constructor
    · rintro ⟨x', hx'j, hxx'⟩
      have := ι₁.injective hxx'
      subst this
      exact ⟨φ x', (hsets j x').mp hx'j, rfl⟩
    · rintro ⟨y', hy'j, hxy'⟩
      have hy := ι₂.injective hxy'
      subst hy
      exact ⟨x, (hsets j x).mpr hy'j, rfl⟩
  · intro u v
    obtain ⟨x, rfl⟩ := e₁.surjective u
    obtain ⟨y, rfl⟩ := e₁.surjective v
    have heu : e (e₁ x) = e₂ (φ x) := by simp [e]
    have hev : e (e₁ y) = e₂ (φ y) := by simp [e]
    rw [heu, hev]
    change (rawProfileOfGraph C G₁ a₁ d ι₁).adj (ι₁ x) (ι₁ y) =
      (rawProfileOfGraph C G₂ a₂ d ι₂).adj (ι₂ (φ x)) (ι₂ (φ y))
    rw [rawProfileOfGraph_adj, rawProfileOfGraph_adj]
    simp only [decide_eq_decide]
    exact hadj x y
  · intro i σ r hrm hr A
    let r₀ : σ.S → iterDelta C G₁ (rootFinset a₁) d := e₁.symm ∘ r
    have hr_eq : r = e₁ ∘ r₀ := funext fun u => by simp [r₀]
    rw [hr_eq] at hrm hr
    have hrm₀ : IsRootMap G₁ σ (Subtype.val ∘ r₀) :=
      (rawProfileOfGraph_isRawRootMap_iff G₁ a₁ d ι₁ σ r₀).mp hrm
    have hr₀ : ∀ u : σ.S, (r₀ u).1 ∈ iterDelta C G₁ (rootFinset a₁) i.1 := by
      intro u
      have hu := hr u
      change ι₁ (r₀ u) ∈ (rawProfileOfGraph C G₁ a₁ d ι₁).sets i.castSucc at hu
      rcases (rawProfileOfGraph_sets_mem G₁ a₁ d ι₁ i.castSucc _).mp hu with ⟨x, hxi, hxeq⟩
      have := ι₁.injective hxeq
      subst this
      exact hxi
    let A₀ : Finset (iterDelta C G₁ (rootFinset a₁) d) := A.image e₁.symm
    have hA_eq : A = A₀.image e₁ := by
      dsimp only [A₀]; rw [Finset.image_image]
      ext z; simp only [Finset.mem_image, Function.comp_apply, Equiv.apply_symm_apply, exists_eq_right]
    have hA_val : A.image Subtype.val = A₀.image ι₁ := by
      rw [hA_eq, Finset.image_image]
      rfl
    have hAe_val : (A.image e).image Subtype.val = (A₀.image φ).image ι₂ := by
      ext z
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨u, huA, rfl⟩, rfl⟩
        refine ⟨φ (e₁.symm u), ⟨e₁.symm u, Finset.mem_image_of_mem _ huA, rfl⟩, ?_⟩
        rfl
      · rintro ⟨_, ⟨x, hxA₀, rfl⟩, rfl⟩
        rcases Finset.mem_image.mp hxA₀ with ⟨u, huA, rfl⟩
        exact ⟨e u, ⟨u, huA, rfl⟩, rfl⟩
    have hrm₂ : IsRootMap G₂ σ (Subtype.val ∘ φ ∘ r₀) :=
      ⟨fun u v h => hrm₀.1 (congrArg Subtype.val (φ.injective (Subtype.ext h))),
       fun u v had => (hadj (r₀ u) (r₀ v)).mp (hrm₀.2 u v had)⟩
    have hr₂ : ∀ u : σ.S, ((φ ∘ r₀) u).1 ∈ iterDelta C G₂ (rootFinset a₂) i.1 := fun u =>
      (hsets i.castSucc (r₀ u)).mp (hr₀ u)
    have hfn₁ : (fun u => (r u).1) = (fun u => ι₁ (r₀ u)) := by
      funext u; rw [hr_eq]; rfl
    have hfn₂ : (fun u => (e (r u)).1) = (fun u => ι₂ ((φ ∘ r₀) u)) := by
      funext u; rw [hr_eq]
      change (e₂ (φ (e₁.symm (e₁ (r₀ u))))).1 = ι₂ (φ (r₀ u))
      rw [e₁.symm_apply_apply]; rfl
    rw [hA_val, hAe_val, hfn₁, hfn₂]
    rw [rawProfileOfGraph_tables_mem G₁ a₁ d ι₁ i σ r₀ hrm₀ hr₀ A₀,
        rawProfileOfGraph_tables_mem G₂ a₂ d ι₂ i σ (φ ∘ r₀) hrm₂ hr₂ (A₀.image φ)]
    exact htabs i σ r₀ hrm₀ hr₀ A₀

/-- Independence of `rawProfileOfGraph` from the choice of injection `ι`. -/
lemma rawProfileOfGraph_iso_of_inj {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) {n : ℕ} (a : Fin n ↪ V) (d : ℕ)
    (ι₁ ι₂ : iterDelta C G (rootFinset a) d ↪ Fin (xBound C n d)) :
    ProfileIso (rawProfileOfGraph C G a d ι₁) (rawProfileOfGraph C G a d ι₂) :=
  rawProfileOfGraph_iso_of_bijection ι₁ ι₂ (Equiv.refl _)
    (fun _ => rfl) (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
    (fun _ _ _ _ _ A => by simp)

/-- Equal roots give `ProfileIso` raw profiles without dependent-rewrite issues. -/
lemma rawProfileOfGraph_iso_of_eq_root {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) {n : ℕ} {a₁ a₂ : Fin n ↪ V} (ha : a₁ = a₂) (d : ℕ)
    (ι₁ : iterDelta C G (rootFinset a₁) d ↪ Fin (xBound C n d))
    (ι₂ : iterDelta C G (rootFinset a₂) d ↪ Fin (xBound C n d)) :
    ProfileIso (rawProfileOfGraph C G a₁ d ι₁) (rawProfileOfGraph C G a₂ d ι₂) := by
  subst ha
  exact rawProfileOfGraph_iso_of_inj G a₁ d ι₁ ι₂

/-- Graph isomorphisms induce `ProfileIso` on depth-`d` raw profiles. -/
lemma rawProfileOfGraph_iso_of_graphIso {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (φ : G₁ ≃g G₂)
    {n : ℕ} (a : Fin n ↪ V₁) (d : ℕ)
    (ι₁ : iterDelta C G₁ (rootFinset a) d ↪ Fin (xBound C n d))
    (ι₂ : iterDelta C G₂ (rootFinset (a.trans φ.toEquiv.toEmbedding)) d ↪ Fin (xBound C n d)) :
    ProfileIso (rawProfileOfGraph C G₁ a d ι₁)
      (rawProfileOfGraph C G₂ (a.trans φ.toEquiv.toEmbedding) d ι₂) := by
  let ψ : iterDelta C G₁ (rootFinset a) d ≃
      iterDelta C G₂ (rootFinset (a.trans φ.toEquiv.toEmbedding)) d :=
    Equiv.ofBijective
      (fun x => ⟨φ x.1, by rw [iterDelta_map_iso φ a d]; exact Finset.mem_image_of_mem _ x.2⟩)
      ⟨fun _ _ h => Subtype.ext (φ.injective (congrArg Subtype.val h)),
       fun y => by
         have hy : y.1 ∈ (iterDelta C G₁ (rootFinset a) d).image φ :=
           iterDelta_map_iso φ a d ▸ y.2
         rcases Finset.mem_image.mp hy with ⟨v, hv, hveq⟩
         exact ⟨⟨v, hv⟩, Subtype.ext hveq⟩⟩
  refine rawProfileOfGraph_iso_of_bijection ι₁ ι₂ ψ (fun _ => rfl) ?_ ?_ ?_
  · intro j x
    rw [iterDelta_map_iso φ a j.1]
    change x.1 ∈ iterDelta C G₁ (rootFinset a) j.1 ↔ φ x.1 ∈ (iterDelta C G₁ (rootFinset a) j.1).image φ
    simp [Finset.mem_image, φ.injective.eq_iff]
  · intro x y; exact φ.map_adj_iff.symm
  · intro i σ r _ _ A
    have hcomp : Subtype.val ∘ ψ ∘ r = φ ∘ (Subtype.val ∘ r) := rfl
    rw [hcomp, rowTable_map_iso φ σ (Subtype.val ∘ r), Finset.mem_image]
    have hImgEq : (A.image ψ).image Subtype.val = (A.image Subtype.val).image φ := by
      rw [Finset.image_image, Finset.image_image]; rfl
    rw [hImgEq]
    constructor
    · intro hA; exact ⟨A.image Subtype.val, hA, rfl⟩
    · rintro ⟨B, hB, hBeq⟩
      have hAB : A.image Subtype.val = B := by
        ext v
        have := Finset.ext_iff.mp hBeq (φ v)
        simp only [Finset.mem_image, φ.injective.eq_iff, exists_eq_right] at this
        rw [Finset.mem_image]
        exact this.symm
      rwa [hAB]

/-- Strong embedding of a `RecordedRowsStable` graph into a `C`-free graph induces `ProfileIso`. -/
lemma rawProfileOfGraph_iso_of_recordedRowsStable {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (κ : G₁ ↪g G₂) (hG₂ : AvoidsFin C G₂)
    {n : ℕ} {a : Fin n ↪ V₁} {d : ℕ} (hStab : RecordedRowsStable C G₁ a d)
    (ι₁ : iterDelta C G₁ (rootFinset a) d ↪ Fin (xBound C n d))
    (ι₂ : iterDelta C G₂ (rootFinset (a.trans κ.toEmbedding)) d ↪ Fin (xBound C n d)) :
    ProfileIso (rawProfileOfGraph C G₁ a d ι₁)
      (rawProfileOfGraph C G₂ (a.trans κ.toEmbedding) d ι₂) := by
  have hpush := iterDelta_map_of_recordedRowsStable κ hG₂ hStab
  let ψ : iterDelta C G₁ (rootFinset a) d ≃
      iterDelta C G₂ (rootFinset (a.trans κ.toEmbedding)) d :=
    Equiv.ofBijective
      (fun x => ⟨κ x.1, by rw [hpush.1 d (le_refl d)]; exact Finset.mem_image_of_mem _ x.2⟩)
      ⟨fun _ _ h => Subtype.ext (κ.injective (congrArg Subtype.val h)),
       fun y => by
         have hy : y.1 ∈ (iterDelta C G₁ (rootFinset a) d).image κ :=
           hpush.1 d (le_refl d) ▸ y.2
         rcases Finset.mem_image.mp hy with ⟨v, hv, hveq⟩
         exact ⟨⟨v, hv⟩, Subtype.ext hveq⟩⟩
  refine rawProfileOfGraph_iso_of_bijection ι₁ ι₂ ψ (fun _ => rfl) ?_ ?_ ?_
  · intro j x
    rw [hpush.1 j.1 (Nat.le_of_lt_succ j.2)]
    change x.1 ∈ iterDelta C G₁ (rootFinset a) j.1 ↔ κ x.1 ∈ (iterDelta C G₁ (rootFinset a) j.1).image κ
    simp [Finset.mem_image, κ.injective.eq_iff]
  · intro x y; exact κ.map_adj_iff.symm
  · intro i σ r hrm hr A
    have hcomp : Subtype.val ∘ ψ ∘ r = κ ∘ (Subtype.val ∘ r) := rfl
    rw [hcomp, hpush.2.1 i σ (Subtype.val ∘ r) hrm hr, Finset.mem_image]
    have hImgEq : (A.image ψ).image Subtype.val = (A.image Subtype.val).image κ := by
      rw [Finset.image_image, Finset.image_image]; rfl
    rw [hImgEq]
    constructor
    · intro hA; exact ⟨A.image Subtype.val, hA, rfl⟩
    · rintro ⟨B, hB, hBeq⟩
      have hAB : A.image Subtype.val = B := by
        ext v
        have := Finset.ext_iff.mp hBeq (κ v)
        simp only [Finset.mem_image, κ.injective.eq_iff, exists_eq_right] at this
        rw [Finset.mem_image]
        exact this.symm
      rwa [hAB]

/-- Conversely, a `ProfileIso` between `rawProfileOfGraph` of two rooted graphs pulls back to
a root-fixing bijection between `X_d(G₁)` and `X_d(G₂)` preserving `X_0..X_d`, `G[X_d]`, and
all recorded row tables. -/
lemma bijection_of_rawProfileOfGraph_iso {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {n : ℕ} {a₁ : Fin n ↪ V₁} {a₂ : Fin n ↪ V₂} {d : ℕ}
    {ι₁ : iterDelta C G₁ (rootFinset a₁) d ↪ Fin (xBound C n d)}
    {ι₂ : iterDelta C G₂ (rootFinset a₂) d ↪ Fin (xBound C n d)}
    (h : ProfileIso (rawProfileOfGraph C G₁ a₁ d ι₁) (rawProfileOfGraph C G₂ a₂ d ι₂)) :
    ∃ φ : iterDelta C G₁ (rootFinset a₁) d ≃ iterDelta C G₂ (rootFinset a₂) d,
      (∀ k : Fin n, (φ ⟨a₁ k, mem_iterDelta_root G₁ a₁ d k⟩).1 = a₂ k) ∧
      (∀ (j : Fin (d + 1)) (x : iterDelta C G₁ (rootFinset a₁) d),
        x.1 ∈ iterDelta C G₁ (rootFinset a₁) j.1 ↔
          (φ x).1 ∈ iterDelta C G₂ (rootFinset a₂) j.1) ∧
      (∀ x y : iterDelta C G₁ (rootFinset a₁) d, G₁.Adj x.1 y.1 ↔ G₂.Adj (φ x).1 (φ y).1) ∧
      (∀ (i : Fin d) (σ : Split C) (r : σ.S → iterDelta C G₁ (rootFinset a₁) d),
        IsRootMap G₁ σ (Subtype.val ∘ r) →
        (∀ u : σ.S, (r u).1 ∈ iterDelta C G₁ (rootFinset a₁) i.1) →
        ∀ A : Finset (iterDelta C G₁ (rootFinset a₁) d),
          A.image Subtype.val ∈ rowTable G₁ σ (Subtype.val ∘ r) ↔
          (A.image φ).image Subtype.val ∈ rowTable G₂ σ (Subtype.val ∘ φ ∘ r)) := by
  rcases h with ⟨e, hroot, hsets, hadj, htabs⟩
  let e₁ := rawProfileOfGraphEquiv G₁ a₁ d ι₁
  let e₂ := rawProfileOfGraphEquiv G₂ a₂ d ι₂
  let φ := (e₁.trans e).trans e₂.symm
  have hφ_eq : ∀ x, e (e₁ x) = e₂ (φ x) := fun x => by simp [φ]
  refine ⟨φ, ?_, ?_, ?_, ?_⟩
  · intro k
    have hm₁ : (rawProfileOfGraph C G₁ a₁ d ι₁).root k ∈
        (rawProfileOfGraph C G₁ a₁ d ι₁).sets (Fin.last d) :=
      (rawProfileOfGraph_sets_last_mem G₁ a₁ d ι₁ _).mpr ⟨⟨a₁ k, mem_iterDelta_root G₁ a₁ d k⟩, rfl⟩
    have hr := (hroot k).2 hm₁
    have h1 : (e (e₁ ⟨a₁ k, mem_iterDelta_root G₁ a₁ d k⟩)).1 =
        ι₂ ⟨a₂ k, mem_iterDelta_root G₂ a₂ d k⟩ := hr
    rw [hφ_eq] at h1
    exact congrArg Subtype.val (ι₂.injective h1)
  · intro j x
    have hs := hsets j (e₁ x)
    rw [hφ_eq] at hs
    change ι₁ x ∈ (rawProfileOfGraph C G₁ a₁ d ι₁).sets j ↔
      ι₂ (φ x) ∈ (rawProfileOfGraph C G₂ a₂ d ι₂).sets j at hs
    rw [rawProfileOfGraph_sets_mem, rawProfileOfGraph_sets_mem] at hs
    constructor
    · intro hxj
      obtain ⟨y, hyj, hyEq⟩ := hs.mp ⟨x, hxj, rfl⟩
      have := ι₂.injective hyEq
      rwa [← this]
    · intro hyj
      obtain ⟨x', hx'j, hx'Eq⟩ := hs.mpr ⟨φ x, hyj, rfl⟩
      have := ι₁.injective hx'Eq
      rwa [← this]
  · intro x y
    have ha := hadj (e₁ x) (e₁ y)
    rw [hφ_eq, hφ_eq] at ha
    change (rawProfileOfGraph C G₁ a₁ d ι₁).adj (ι₁ x) (ι₁ y) =
      (rawProfileOfGraph C G₂ a₂ d ι₂).adj (ι₂ (φ x)) (ι₂ (φ y)) at ha
    rw [rawProfileOfGraph_adj, rawProfileOfGraph_adj] at ha
    simpa [decide_eq_decide] using ha
  · intro i σ r hrm hr A
    have hrmRaw : (rawProfileOfGraph C G₁ a₁ d ι₁).IsRawRootMap σ (e₁ ∘ r) :=
      (rawProfileOfGraph_isRawRootMap_iff G₁ a₁ d ι₁ σ r).mpr hrm
    have hrRaw : ∀ u : σ.S, ((e₁ ∘ r) u).1 ∈ (rawProfileOfGraph C G₁ a₁ d ι₁).sets i.castSucc :=
      fun u => (rawProfileOfGraph_sets_mem G₁ a₁ d ι₁ i.castSucc _).mpr ⟨r u, hr u, rfl⟩
    have ht := htabs i σ (e₁ ∘ r) hrmRaw hrRaw (A.image e₁)
    have hA₁ : (A.image e₁).image Subtype.val = A.image ι₁ := by
      rw [Finset.image_image]; rfl
    have hA₂ : ((A.image e₁).image e).image Subtype.val = (A.image φ).image ι₂ := by
      rw [Finset.image_image, Finset.image_image, Finset.image_image]
      congr 1; funext x; change (e (e₁ x)).1 = ι₂ (φ x); rw [hφ_eq]; rfl
    have hfn₁ : (fun u => ((e₁ ∘ r) u).1) = (fun u => ι₁ (r u)) := rfl
    have hfn₂ : (fun u => (e ((e₁ ∘ r) u)).1) = (fun u => ι₂ ((φ ∘ r) u)) :=
      funext fun u => by simp only [Function.comp_apply, hφ_eq]; rfl
    rw [hA₁, hA₂, hfn₁, hfn₂] at ht
    have hrm₂ : IsRootMap G₂ σ (Subtype.val ∘ φ ∘ r) := by
      refine ⟨fun u v h => hrm.1 (congrArg Subtype.val (φ.injective (Subtype.ext h))),
        fun u v had => ?_⟩
      have ha := hadj (e₁ (r u)) (e₁ (r v))
      rw [hφ_eq, hφ_eq] at ha
      change (rawProfileOfGraph C G₁ a₁ d ι₁).adj (ι₁ (r u)) (ι₁ (r v)) =
        (rawProfileOfGraph C G₂ a₂ d ι₂).adj (ι₂ (φ (r u))) (ι₂ (φ (r v))) at ha
      rw [rawProfileOfGraph_adj, rawProfileOfGraph_adj] at ha
      have htrue : @decide (G₁.Adj (r u).1 (r v).1) (Classical.propDecidable _) = true := by
        simpa only [Function.comp_apply, decide_eq_true_eq] using hrm.2 u v had
      rw [htrue] at ha
      simpa only [Function.comp_apply, decide_eq_true_eq] using ha.symm
    have hr₂ : ∀ u : σ.S, ((φ ∘ r) u).1 ∈ iterDelta C G₂ (rootFinset a₂) i.1 := by
      intro u
      have hs := (hsets i.castSucc (e₁ (r u))).mp (hrRaw u)
      rw [hφ_eq] at hs
      rcases (rawProfileOfGraph_sets_mem G₂ a₂ d ι₂ i.castSucc _).mp hs with ⟨y, hyi, hyEq⟩
      have heq := ι₂.injective hyEq
      dsimp only [Function.comp_apply]
      rwa [← heq]
    rw [rawProfileOfGraph_tables_mem G₁ a₁ d ι₁ i σ r hrm hr A,
        rawProfileOfGraph_tables_mem G₂ a₂ d ι₂ i σ (φ ∘ r) hrm₂ hr₂ (A.image φ)] at ht
    exact ht

end RawProfileOfGraphLemmas

/-! ### Validity, Canonical Profile Representatives, and `profileTree` -/

/-- A raw depth-`d` profile is valid if it arises (up to `ProfileIso`) in some `C`-free finite graph
`W` on `Fin M` (`M ≤ MBound C n d`) with an injective `n`-tuple root whose recorded rows up to
depth `d` satisfy `RowStableBounded`. -/
def IsValidProfile (C : List FinGraph) (n d : ℕ) (p : RawProfile C n d) : Prop :=
  ∃ (M : ℕ) (_ : M ≤ MBound C n d) (W : SimpleGraph (Fin M)) (a : Fin n ↪ Fin M),
    AvoidsFin C W ∧
    RecordedRowsStable C W a d ∧
    ∃ ι : iterDelta C W (rootFinset a) d ↪ Fin (xBound C n d),
      ProfileIso p (rawProfileOfGraph C W a d ι)

lemma isValidProfile_of_profileIso {C : List FinGraph} {n d : ℕ}
    {p₁ p₂ : RawProfile C n d} (hiso : ProfileIso p₁ p₂)
    (h₂ : IsValidProfile C n d p₂) : IsValidProfile C n d p₁ := by
  rcases h₂ with ⟨M, hM, W, a, hAv, hStab, ι, hW⟩
  exact ⟨M, hM, W, a, hAv, hStab, ι, hiso.trans hW⟩

/-- If `C` contains a zero-vertex forbidden graph, no graph is `C`-free, so no profile is valid. -/
lemma not_avoidsFin_of_zero_vert {C : List FinGraph} {V : Type*} (G : SimpleGraph V)
    (h0 : ∃ F ∈ C, F.n = 0) : ¬ AvoidsFin C G := by
  intro hAv
  rcases h0 with ⟨F, hFC, hFn⟩
  apply hAv F hFC
  refine ⟨⟨⟨fun i => Fin.elim0 (hFn ▸ i), fun {i} => Fin.elim0 (hFn ▸ i)⟩,
    fun i => Fin.elim0 (hFn ▸ i)⟩⟩

lemma not_isValidProfile_of_zero_vert {C : List FinGraph} {n d : ℕ}
    (h0 : ∃ F ∈ C, F.n = 0) (p : RawProfile C n d) : ¬ IsValidProfile C n d p := by
  rintro ⟨_, _, W, _, hAv, _⟩
  exact not_avoidsFin_of_zero_vert W h0 hAv

/-- Every valid profile can be witnessed by a `FinGraph` whose root is canonically `0, 1, ..., n-1`. -/
lemma isValidProfile_iff_canonicalRoot {C : List FinGraph} {n d : ℕ} (p : RawProfile C n d) :
    IsValidProfile C n d p ↔
      ∃ (W : FinGraph) (hn : n ≤ W.n),
        W.n ≤ MBound C n d ∧
        AvoidsFin C W.toSimpleGraph ∧
        RecordedRowsStable C W.toSimpleGraph (Fin.castLEEmb hn) d ∧
        ∃ ι : iterDelta C W.toSimpleGraph (rootFinset (Fin.castLEEmb hn)) d ↪ Fin (xBound C n d),
          ProfileIso p (rawProfileOfGraph C W.toSimpleGraph (Fin.castLEEmb hn) d ι) := by
  constructor
  · rintro ⟨M, hM, W, a, hAv, hStab, ι, hIso⟩
    have hn : n ≤ M := by
      simpa using Fintype.card_le_of_injective a a.injective
    let S₁ : Finset (Fin M) := Finset.univ.image (Fin.castLEEmb hn)
    let S₂ : Finset (Fin M) := Finset.univ.image a
    have hcard₁ : S₁.card = n := by
      rw [Finset.card_image_of_injective _ (Fin.castLEEmb hn).injective]; simp
    have hcard₂ : S₂.card = n := by
      rw [Finset.card_image_of_injective _ a.injective]; simp
    have hcomp_card : (Finset.univ \ S₁).card = (Finset.univ \ S₂).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
          Finset.card_sdiff_of_subset (Finset.subset_univ _),
          hcard₁, hcard₂]
    let eComp : ↑(Finset.univ \ S₁) ≃ ↑(Finset.univ \ S₂) :=
      Fintype.equivOfCardEq (by simp only [Fintype.card_coe]; exact hcomp_card)
    let πFun : Fin M → Fin M := fun x =>
      if hx : x.1 < n then a ⟨x.1, hx⟩
      else (eComp ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem => by
        rcases Finset.mem_image.mp hmem with ⟨k, _, hk⟩
        have : x.1 = k.1 := congrArg Fin.val hk.symm
        omega⟩⟩).1
    have hπ_inj : Function.Injective πFun := by
      intro x y hxy
      dsimp only [πFun] at hxy
      by_cases hx : x.1 < n <;> by_cases hy : y.1 < n
      · rw [dite_eq_left_of_eq_true (eq_true hx), dite_eq_left_of_eq_true (eq_true hy)] at hxy
        have h1 : (⟨x.1, hx⟩ : Fin n) = ⟨y.1, hy⟩ := a.injective hxy
        exact Fin.ext (Fin.mk.inj h1)
      · rw [dite_eq_left_of_eq_true (eq_true hx), dite_eq_right_of_eq_false (eq_false hy)] at hxy
        exfalso
        have hyNot : y ∈ Finset.univ \ S₁ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem => by
          rcases Finset.mem_image.mp hmem with ⟨k, _, hk⟩
          have : y.1 = k.1 := congrArg Fin.val hk.symm
          omega⟩
        have hmem : (eComp ⟨y, hyNot⟩).1 ∉ S₂ := (Finset.mem_sdiff.mp (eComp ⟨y, hyNot⟩).2).2
        exact hmem (Finset.mem_image.mpr ⟨⟨x.1, hx⟩, Finset.mem_univ _, hxy⟩)
      · rw [dite_eq_right_of_eq_false (eq_false hx), dite_eq_left_of_eq_true (eq_true hy)] at hxy
        exfalso
        have hxNot : x ∈ Finset.univ \ S₁ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem => by
          rcases Finset.mem_image.mp hmem with ⟨k, _, hk⟩
          have : x.1 = k.1 := congrArg Fin.val hk.symm
          omega⟩
        have hmem : (eComp ⟨x, hxNot⟩).1 ∉ S₂ := (Finset.mem_sdiff.mp (eComp ⟨x, hxNot⟩).2).2
        exact hmem (Finset.mem_image.mpr ⟨⟨y.1, hy⟩, Finset.mem_univ _, hxy.symm⟩)
      · rw [dite_eq_right_of_eq_false (eq_false hx), dite_eq_right_of_eq_false (eq_false hy)] at hxy
        exact congrArg Subtype.val (eComp.injective (Subtype.ext hxy))
    let π : Fin M ≃ Fin M := Equiv.ofBijective πFun (Finite.injective_iff_bijective.mp hπ_inj)
    have hπ_root : ∀ k : Fin n, π (Fin.castLE hn k) = a k := fun k => by
      simp [π, πFun, k.2]
    letI : DecidableRel (W.comap π).Adj := fun x y => Classical.propDecidable _
    let W' : FinGraph := FinGraph.ofSimpleGraph (W.comap π)
    have hW'_eq : W'.toSimpleGraph = W.comap π := FinGraph.toSimpleGraph_ofSimpleGraph _
    let φ : W'.toSimpleGraph ≃g W :=
      { toEquiv := π
        map_rel_iff' := by intro x y; rw [hW'_eq]; rfl }
    have hn' : n ≤ W'.n := hn
    have hcomp_a : (Fin.castLEEmb hn').trans φ.toEquiv.toEmbedding = a :=
      Function.Embedding.ext fun k => hπ_root k
    have hAv' : AvoidsFin C W'.toSimpleGraph := avoidsFin_of_embedding φ.toEmbedding hAv
    have hStab' : RecordedRowsStable C W'.toSimpleGraph (Fin.castLEEmb hn') d := by
      rw [recordedRowsStable_iff_iso φ (Fin.castLEEmb hn') d, hcomp_a]
      exact hStab
    let ι' := defaultXdInj C W'.toSimpleGraph (Fin.castLEEmb hn') d
    have hIso' : ProfileIso (rawProfileOfGraph C W'.toSimpleGraph (Fin.castLEEmb hn') d ι')
        (rawProfileOfGraph C W a d ι) :=
      (rawProfileOfGraph_iso_of_graphIso φ (Fin.castLEEmb hn') d ι'
        (defaultXdInj C W ((Fin.castLEEmb hn').trans φ.toEquiv.toEmbedding) d)).trans
        (rawProfileOfGraph_iso_of_eq_root W hcomp_a d _ ι)
    exact ⟨W', hn', hM, hAv', hStab', ι', hIso.trans hIso'.symm⟩
  · rintro ⟨W, hn, hM, hAv, hStab, ι, hIso⟩
    exact ⟨W.n, hM, W.toSimpleGraph, Fin.castLEEmb hn, hAv, hStab, ι, hIso⟩

/-- Canonical representative predicate: valid and minimizing `Encodable.encode` in its
`ProfileIso` equivalence class. -/
def IsCanonicalProfile (C : List FinGraph) (n d : ℕ) (p : RawProfile C n d) : Prop :=
  IsValidProfile C n d p ∧
  ∀ q : RawProfile C n d, ProfileIso p q → Encodable.encode p ≤ Encodable.encode q

/-- Nodes at depth `d` of `T_n(C)`: canonical valid depth-`d` profiles. -/
def ProfileNode (C : List FinGraph) (n d : ℕ) : Type :=
  { p : RawProfile C n d // IsCanonicalProfile C n d p }

namespace ProfileNode

variable {C : List FinGraph} {n d : ℕ}

instance : DecidableEq (ProfileNode C n d) := Subtype.instDecidableEq

noncomputable instance : Fintype (ProfileNode C n d) := by
  classical
  exact Subtype.fintype (IsCanonicalProfile C n d)

noncomputable instance : Primcodable (ProfileNode C n d) := by
  letI : DecidablePred (IsCanonicalProfile C n d) := Classical.decPred _
  exact Primcodable.subtype (primrecPred_of_finite (IsCanonicalProfile C n d))

lemma eq_of_profileIso {x y : ProfileNode C n d} (h : ProfileIso x.1 y.1) : x = y := by
  apply Subtype.ext
  apply Encodable.encode_injective
  exact le_antisymm (x.2.2 y.1 h) (y.2.2 x.1 h.symm)

lemma isEmpty_of_zero_vert (h0 : ∃ F ∈ C, F.n = 0) : IsEmpty (ProfileNode C n d) :=
  ⟨fun x => not_isValidProfile_of_zero_vert h0 x.1 x.2.1⟩

end ProfileNode

/-- Canonicalize any valid raw profile to its unique `ProfileNode` representative. -/
noncomputable def canonProfile (C : List FinGraph) (n d : ℕ) (p : RawProfile C n d)
    (hp : IsValidProfile C n d p) : ProfileNode C n d := by
  classical
  let S : Finset (RawProfile C n d) := Finset.univ.filter (ProfileIso p)
  have hne : S.Nonempty := ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ProfileIso.refl p⟩⟩
  have hmin := Finset.exists_min_image S Encodable.encode hne
  let q := hmin.choose
  have hqS : q ∈ S := hmin.choose_spec.1
  have hqp : ProfileIso p q := (Finset.mem_filter.mp hqS).2
  refine ⟨q, isValidProfile_of_profileIso hqp.symm hp, fun r hqr => ?_⟩
  exact hmin.choose_spec.2 r (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqp.trans hqr⟩)

lemma canonProfile_iso {C : List FinGraph} {n d : ℕ} (p : RawProfile C n d)
    (hp : IsValidProfile C n d p) :
    ProfileIso p (canonProfile C n d p hp).1 := by
  classical
  unfold canonProfile
  dsimp only
  let S : Finset (RawProfile C n d) := Finset.univ.filter (ProfileIso p)
  have hne : S.Nonempty := ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ProfileIso.refl p⟩⟩
  have hqS := (Finset.exists_min_image S Encodable.encode hne).choose_spec.1
  exact (Finset.mem_filter.mp hqS).2

lemma canonProfile_eq_iff {C : List FinGraph} {n d : ℕ}
    {p₁ p₂ : RawProfile C n d} (hp₁ : IsValidProfile C n d p₁) (hp₂ : IsValidProfile C n d p₂) :
    canonProfile C n d p₁ hp₁ = canonProfile C n d p₂ hp₂ ↔ ProfileIso p₁ p₂ := by
  constructor
  · intro heq
    have h1 := canonProfile_iso p₁ hp₁
    have h2 := canonProfile_iso p₂ hp₂
    rw [heq] at h1
    exact h1.trans h2.symm
  · intro hiso
    exact ProfileNode.eq_of_profileIso
      ((canonProfile_iso p₁ hp₁).symm.trans (hiso.trans (canonProfile_iso p₂ hp₂)))

/-! ### Validity of Profiles of Stable Graphs & Parent Map -/

/-- Every stable `C`-free graph (in any universe) produces a valid depth-`d` raw profile. -/
theorem isValidProfile_of_stable {C : List FinGraph} {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} (hAv : AvoidsFin C G) (hStab : IsStable C G)
    {n : ℕ} (a : Fin n ↪ V) (d : ℕ)
    (ι : iterDelta C G (rootFinset a) d ↪ Fin (xBound C n d)) :
    IsValidProfile C n d (rawProfileOfGraph C G a d ι) := by
  obtain ⟨U, hXdU, hUcard, hUspec⟩ := exists_pinning_finset hAv hStab a d
  obtain ⟨hAvW, _, htabW⟩ := hUspec (U : Set V) Set.Subset.rfl
  let W : SimpleGraph U := G.induce (U : Set V)
  let aW : Fin n ↪ U :=
    ⟨fun k => ⟨a k, hXdU (mem_iterDelta_root G a d k)⟩,
     fun _ _ h => a.injective (congrArg Subtype.val h)⟩
  have hRecW : RecordedRowsStable C W aW d := fun i σ rW hrmW hrWX =>
    (htabW i σ rW hrmW hrWX).2
  let eU : Fin U.card ≃ U := (Fintype.equivFinOfCardEq (Fintype.card_coe U)).symm
  let Wfin : SimpleGraph (Fin U.card) := W.comap eU
  let φ : Wfin ≃g W := { toEquiv := eU, map_rel_iff' := Iff.rfl }
  let afin : Fin n ↪ Fin U.card := aW.trans φ.symm.toEquiv.toEmbedding
  have hcomp_a : afin.trans φ.toEquiv.toEmbedding = aW :=
    Function.Embedding.ext fun k => φ.apply_symm_apply (aW k)
  have hAvFin : AvoidsFin C Wfin := avoidsFin_of_embedding φ.toEmbedding hAvW
  have hRecFin : RecordedRowsStable C Wfin afin d := by
    rw [recordedRowsStable_iff_iso φ afin d, hcomp_a]; exact hRecW
  let ιW := defaultXdInj C W aW d
  let ιFin := defaultXdInj C Wfin afin d
  have hIso1 : ProfileIso (rawProfileOfGraph C W aW d ιW) (rawProfileOfGraph C G a d ι) :=
    rawProfileOfGraph_iso_of_recordedRowsStable (SimpleGraph.Embedding.induce (U : Set V))
      hAv hRecW ιW ι
  have hIso2 : ProfileIso (rawProfileOfGraph C Wfin afin d ιFin) (rawProfileOfGraph C W aW d ιW) :=
    (rawProfileOfGraph_iso_of_graphIso φ afin d ιFin
      (defaultXdInj C W (afin.trans φ.toEquiv.toEmbedding) d)).trans
      (rawProfileOfGraph_iso_of_eq_root W hcomp_a d _ ιW)
  exact ⟨U.card, hUcard, Wfin, afin, hAvFin, hRecFin, ιFin, hIso1.symm.trans hIso2.symm⟩

/-- Every countable `C`-free graph with `RecordedRowsStable C G a d` produces a valid depth-`d`
raw profile (even if its size exceeds `MBound C n d`). -/
theorem isValidProfile_of_countable_recordedRowsStable {C : List FinGraph}
    {V : Type*} [DecidableEq V] [Countable V]
    {G : SimpleGraph V} (hAv : AvoidsFin C G)
    {n : ℕ} {a : Fin n ↪ V} {d : ℕ} (hStab : RecordedRowsStable C G a d)
    (ι : iterDelta C G (rootFinset a) d ↪ Fin (xBound C n d)) :
    IsValidProfile C n d (rawProfileOfGraph C G a d ι) := by
  obtain ⟨eNat, heNat⟩ := Countable.exists_injective_nat V
  let S : Type := Set.range eNat
  have : Countable S := inferInstance
  letI : DecidableEq S := Classical.decEq S
  let eS : V ≃ S := Equiv.ofInjective eNat heNat
  let GS : SimpleGraph S := G.map eS.toEmbedding
  let φS : G ≃g GS := SimpleGraph.Iso.map eS G
  have hAvS : AvoidsFin C GS := avoidsFin_of_embedding φS.symm.toEmbedding hAv
  let aS : Fin n ↪ S := a.trans φS.toEquiv.toEmbedding
  have hRecS : RecordedRowsStable C GS aS d := (recordedRowsStable_iff_iso φS a d).mp hStab
  obtain ⟨W, _, H, hAvH, hStabH, ⟨κ⟩⟩ := exists_countable_stable_extension GS hAvS
  letI := Classical.decEq W
  let aH : Fin n ↪ W := aS.trans κ.toEmbedding
  let ιS := defaultXdInj C GS aS d
  let ιH := defaultXdInj C H aH d
  have hIso1 : ProfileIso (rawProfileOfGraph C G a d ι) (rawProfileOfGraph C GS aS d ιS) :=
    rawProfileOfGraph_iso_of_graphIso φS a d ι ιS
  have hIso2 : ProfileIso (rawProfileOfGraph C GS aS d ιS) (rawProfileOfGraph C H aH d ιH) :=
    rawProfileOfGraph_iso_of_recordedRowsStable κ hAvH hRecS ιS ιH
  exact isValidProfile_of_profileIso (hIso1.trans hIso2)
    (isValidProfile_of_stable hAvH hStabH aH d ιH)

/-- Any valid depth-`d` raw profile is realized by a countable stable `C`-free graph. -/
theorem exists_countable_stable_of_isValidProfile {C : List FinGraph} {n d : ℕ}
    {p : RawProfile C n d} (hp : IsValidProfile C n d p) :
    ∃ (V : Type) (_ : Countable V) (G : SimpleGraph V) (a : Fin n ↪ V),
      AvoidsFin C G ∧ @IsStable C V (Classical.decEq _) G ∧
      letI := Classical.decEq V
      ∃ ι : iterDelta C G (rootFinset a) d ↪ Fin (xBound C n d),
        ProfileIso p (rawProfileOfGraph C G a d ι) := by
  rcases hp with ⟨M, _, W, aW, hAvW, hRecW, ιW, hIsoW⟩
  obtain ⟨V, hcnt, G, hAvG, hStabG, ⟨κ⟩⟩ := exists_countable_stable_extension W hAvW
  letI := Classical.decEq V
  let aG : Fin n ↪ V := aW.trans κ.toEmbedding
  let ιG := defaultXdInj C G aG d
  have hIsoWG : ProfileIso (rawProfileOfGraph C W aW d ιW) (rawProfileOfGraph C G aG d ιG) :=
    rawProfileOfGraph_iso_of_recordedRowsStable κ hAvG hRecW ιW ιG
  exact ⟨V, hcnt, G, aG, hAvG, hStabG, ιG, hIsoW.trans hIsoWG⟩

/-- The canonical depth-`d` `ProfileNode` of a stable `C`-free rooted graph (in any universe). -/
noncomputable def profileNodeOfStable (C : List FinGraph) {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) {n : ℕ} (a : Fin n ↪ V)
    (hAv : AvoidsFin C G) (hStab : IsStable C G) (d : ℕ) : ProfileNode C n d :=
  canonProfile C n d
    (rawProfileOfGraph C G a d (defaultXdInj C G a d))
    (isValidProfile_of_stable hAv hStab a d (defaultXdInj C G a d))

/-- The canonical depth-`d` `ProfileNode` of a countable `RecordedRowsStable` `C`-free graph. -/
noncomputable def profileNodeOfRecordedStable (C : List FinGraph) {V : Type*}
    [DecidableEq V] [Countable V]
    (G : SimpleGraph V) {n : ℕ} (a : Fin n ↪ V)
    (hAv : AvoidsFin C G) {d : ℕ} (hStab : RecordedRowsStable C G a d) : ProfileNode C n d :=
  canonProfile C n d
    (rawProfileOfGraph C G a d (defaultXdInj C G a d))
    (isValidProfile_of_countable_recordedRowsStable hAv hStab (defaultXdInj C G a d))

lemma profileNodeOfStable_iso (C : List FinGraph) {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) {n : ℕ} (a : Fin n ↪ V)
    (hAv : AvoidsFin C G) (hStab : IsStable C G) (d : ℕ)
    (ι : iterDelta C G (rootFinset a) d ↪ Fin (xBound C n d)) :
    ProfileIso (rawProfileOfGraph C G a d ι) (profileNodeOfStable C G a hAv hStab d).1 :=
  (rawProfileOfGraph_iso_of_inj G a d ι (defaultXdInj C G a d)).trans
    (canonProfile_iso _ _)

lemma profileNodeOfRecordedStable_iso (C : List FinGraph) {V : Type*} [DecidableEq V] [Countable V]
    (G : SimpleGraph V) {n : ℕ} (a : Fin n ↪ V)
    (hAv : AvoidsFin C G) {d : ℕ} (hStab : RecordedRowsStable C G a d)
    (ι : iterDelta C G (rootFinset a) d ↪ Fin (xBound C n d)) :
    ProfileIso (rawProfileOfGraph C G a d ι) (profileNodeOfRecordedStable C G a hAv hStab).1 :=
  (rawProfileOfGraph_iso_of_inj G a d ι (defaultXdInj C G a d)).trans
    (canonProfile_iso _ _)

lemma profileNodeOfStable_eq_recordedStable (C : List FinGraph) {V : Type*}
    [DecidableEq V] [Countable V]
    (G : SimpleGraph V) {n : ℕ} (a : Fin n ↪ V)
    (hAv : AvoidsFin C G) (hStab : IsStable C G) (d : ℕ) :
    profileNodeOfStable C G a hAv hStab d =
      profileNodeOfRecordedStable C G a hAv (recordedRowsStable_of_isStable hStab a d) :=
  ProfileNode.eq_of_profileIso
    ((profileNodeOfStable_iso C G a hAv hStab d (defaultXdInj C G a d)).symm.trans
      (profileNodeOfRecordedStable_iso C G a hAv _ (defaultXdInj C G a d)))

/-- Truncating a valid `RawProfile C n (d + 1)` to depth `d` produces a valid `RawProfile C n d`
matching the depth-`d` profile of any realization. -/
noncomputable def truncateValidProfile {C : List FinGraph} {n d : ℕ}
    (p : RawProfile C n (d + 1)) (hp : IsValidProfile C n (d + 1) p) :
    ProfileNode C n d := by
  classical
  have hex := exists_countable_stable_of_isValidProfile hp
  let V := hex.choose
  haveI := hex.choose_spec.choose
  let G := hex.choose_spec.choose_spec.choose
  let a := hex.choose_spec.choose_spec.choose_spec.choose
  have hspec := hex.choose_spec.choose_spec.choose_spec.choose_spec
  letI := Classical.decEq V
  exact profileNodeOfStable C G a hspec.1 hspec.2.1 d

/-- Truncating a depth-`(d+1)` `ProfileIso` gives a depth-`d` `ProfileIso` on graphs. -/
lemma rawProfileOfGraph_iso_pred {C : List FinGraph} {V₁ V₂ : Type*}
    [DecidableEq V₁] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {n : ℕ} {a₁ : Fin n ↪ V₁} {a₂ : Fin n ↪ V₂} {d : ℕ}
    {ι₁ : iterDelta C G₁ (rootFinset a₁) (d + 1) ↪ Fin (xBound C n (d + 1))}
    {ι₂ : iterDelta C G₂ (rootFinset a₂) (d + 1) ↪ Fin (xBound C n (d + 1))}
    (h : ProfileIso (rawProfileOfGraph C G₁ a₁ (d + 1) ι₁)
                    (rawProfileOfGraph C G₂ a₂ (d + 1) ι₂))
    (ι₁' : iterDelta C G₁ (rootFinset a₁) d ↪ Fin (xBound C n d))
    (ι₂' : iterDelta C G₂ (rootFinset a₂) d ↪ Fin (xBound C n d)) :
    ProfileIso (rawProfileOfGraph C G₁ a₁ d ι₁') (rawProfileOfGraph C G₂ a₂ d ι₂') := by
  obtain ⟨φ, hroot, hsets, hadj, htabs⟩ := bijection_of_rawProfileOfGraph_iso h
  let lift₁ : iterDelta C G₁ (rootFinset a₁) d → iterDelta C G₁ (rootFinset a₁) (d + 1) :=
    fun x => ⟨x.1, iterDelta_mono G₁ (rootFinset a₁) (Nat.le_succ d) x.2⟩
  let lift₂ : iterDelta C G₂ (rootFinset a₂) d → iterDelta C G₂ (rootFinset a₂) (d + 1) :=
    fun y => ⟨y.1, iterDelta_mono G₂ (rootFinset a₂) (Nat.le_succ d) y.2⟩
  have hmem_d : ∀ x : iterDelta C G₁ (rootFinset a₁) d,
      (φ (lift₁ x)).1 ∈ iterDelta C G₂ (rootFinset a₂) d := fun x =>
    (hsets (Fin.last d).castSucc (lift₁ x)).mp x.2
  have hmem_d_inv : ∀ y : iterDelta C G₂ (rootFinset a₂) d,
      (φ.symm (lift₂ y)).1 ∈ iterDelta C G₁ (rootFinset a₁) d := by
    intro y
    have hs := hsets (Fin.last d).castSucc (φ.symm (lift₂ y))
    have hy' : (φ (φ.symm (lift₂ y))).1 ∈ iterDelta C G₂ (rootFinset a₂) (Fin.last d).castSucc.1 := by
      rw [φ.apply_symm_apply]; exact y.2
    exact hs.mpr hy'
  let φ' : iterDelta C G₁ (rootFinset a₁) d ≃ iterDelta C G₂ (rootFinset a₂) d :=
    { toFun := fun x => ⟨(φ (lift₁ x)).1, hmem_d x⟩
      invFun := fun y => ⟨(φ.symm (lift₂ y)).1, hmem_d_inv y⟩
      left_inv := fun x => Subtype.ext (by
        dsimp only
        have h1 : lift₂ ⟨(φ (lift₁ x)).1, hmem_d x⟩ = φ (lift₁ x) := Subtype.ext rfl
        rw [h1, φ.symm_apply_apply])
      right_inv := fun y => Subtype.ext (by
        dsimp only
        have h1 : lift₁ ⟨(φ.symm (lift₂ y)).1, hmem_d_inv y⟩ = φ.symm (lift₂ y) := Subtype.ext rfl
        rw [h1, φ.apply_symm_apply]) }
  refine rawProfileOfGraph_iso_of_bijection ι₁' ι₂' φ' ?_ ?_ ?_ ?_
  · intro k
    exact hroot k
  · intro j x
    exact hsets j.castSucc (lift₁ x)
  · intro x y
    exact hadj (lift₁ x) (lift₁ y)
  · intro i σ r hrm hr A
    let rBig : σ.S → iterDelta C G₁ (rootFinset a₁) (d + 1) := lift₁ ∘ r
    have hABig : (A.image lift₁).image Subtype.val = A.image Subtype.val := by
      rw [Finset.image_image]; rfl
    have hAφBig : ((A.image lift₁).image φ).image Subtype.val = (A.image φ').image Subtype.val := by
      ext v
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨_, ⟨x, hxA, rfl⟩, rfl⟩, rfl⟩
        exact ⟨φ' x, ⟨x, hxA, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨x, hxA, rfl⟩, rfl⟩
        exact ⟨φ (lift₁ x), ⟨lift₁ x, ⟨x, hxA, rfl⟩, rfl⟩, rfl⟩
    have hrφ : Subtype.val ∘ φ ∘ rBig = Subtype.val ∘ φ' ∘ r := rfl
    have ht := htabs i.castSucc σ rBig hrm hr (A.image lift₁)
    rwa [hABig, hAφBig, hrφ] at ht

/-- The leveled tree `T_n(C)` of valid depth-`d` profiles (`ProfileNode C n d`). -/
noncomputable def profileTree (C : List FinGraph) (n : ℕ) : LeveledTree where
  Node d := ProfileNode C n d
  parent {d} x := truncateValidProfile x.1 x.2.1

instance (C : List FinGraph) (n d : ℕ) : DecidableEq ((profileTree C n).Node d) :=
  inferInstanceAs (DecidableEq (ProfileNode C n d))

noncomputable instance (C : List FinGraph) (n d : ℕ) : Fintype ((profileTree C n).Node d) :=
  inferInstanceAs (Fintype (ProfileNode C n d))

noncomputable instance (C : List FinGraph) (n d : ℕ) : Primcodable ((profileTree C n).Node d) :=
  inferInstanceAs (Primcodable (ProfileNode C n d))

lemma profileTree_parent_eq_of_iso {C : List FinGraph} {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} (hAv : AvoidsFin C G) (hStab : IsStable C G)
    {n d : ℕ} (a : Fin n ↪ V) (x : ProfileNode C n (d + 1))
    (hiso : ProfileIso x.1 (rawProfileOfGraph C G a (d + 1) (defaultXdInj C G a (d + 1)))) :
    (profileTree C n).parent x = profileNodeOfStable C G a hAv hStab d := by
  change truncateValidProfile x.1 x.2.1 = profileNodeOfStable C G a hAv hStab d
  unfold truncateValidProfile
  dsimp only
  have hex := exists_countable_stable_of_isValidProfile x.2.1
  let V₀ := hex.choose
  have := hex.choose_spec.choose
  let G₀ := hex.choose_spec.choose_spec.choose
  let a₀ := hex.choose_spec.choose_spec.choose_spec.choose
  have hspec := hex.choose_spec.choose_spec.choose_spec.choose_spec
  letI := Classical.decEq V₀
  obtain ⟨ι₀, hIso₀⟩ := hspec.2.2
  have hIsoBoth : ProfileIso (rawProfileOfGraph C G₀ a₀ (d + 1) ι₀)
      (rawProfileOfGraph C G a (d + 1) (defaultXdInj C G a (d + 1))) :=
    hIso₀.symm.trans hiso
  have hIsoPred := rawProfileOfGraph_iso_pred hIsoBoth
    (defaultXdInj C G₀ a₀ d) (defaultXdInj C G a d)
  exact ProfileNode.eq_of_profileIso
    ((profileNodeOfStable_iso C G₀ a₀ hspec.1 hspec.2.1 d (defaultXdInj C G₀ a₀ d)).symm.trans
      (hIsoPred.trans (profileNodeOfStable_iso C G a hAv hStab d (defaultXdInj C G a d))))

lemma profileTree_parent_ofStable {C : List FinGraph} {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} (hAv : AvoidsFin C G) (hStab : IsStable C G)
    {n : ℕ} (a : Fin n ↪ V) (d : ℕ) :
    (profileTree C n).parent (profileNodeOfStable C G a hAv hStab (d + 1)) =
      profileNodeOfStable C G a hAv hStab d :=
  profileTree_parent_eq_of_iso hAv hStab a _
    (profileNodeOfStable_iso C G a hAv hStab (d + 1) (defaultXdInj C G a (d + 1))).symm

lemma profileTree_parent_ofRecordedStable {C : List FinGraph} {V : Type*}
    [DecidableEq V] [Countable V]
    {G : SimpleGraph V} (hAv : AvoidsFin C G)
    {n d : ℕ} (a : Fin n ↪ V) (hStab : RecordedRowsStable C G a (d + 1)) :
    (profileTree C n).parent (profileNodeOfRecordedStable C G a hAv hStab) =
      profileNodeOfRecordedStable C G a hAv (recordedRowsStable_mono (Nat.le_succ d) hStab) := by
  obtain ⟨eNat, heNat⟩ := Countable.exists_injective_nat V
  let S : Type := Set.range eNat
  have : Countable S := inferInstance
  letI : DecidableEq S := Classical.decEq S
  let eS : V ≃ S := Equiv.ofInjective eNat heNat
  let GS : SimpleGraph S := G.map eS.toEmbedding
  let φS : G ≃g GS := SimpleGraph.Iso.map eS G
  have hAvS : AvoidsFin C GS := avoidsFin_of_embedding φS.symm.toEmbedding hAv
  let aS : Fin n ↪ S := a.trans φS.toEquiv.toEmbedding
  have hRecS : RecordedRowsStable C GS aS (d + 1) := (recordedRowsStable_iff_iso φS a (d + 1)).mp hStab
  obtain ⟨W, _, H, hAvH, hStabH, ⟨κ⟩⟩ := exists_countable_stable_extension GS hAvS
  letI := Classical.decEq W
  let aH : Fin n ↪ W := aS.trans κ.toEmbedding
  have hIso1 : ProfileIso (profileNodeOfRecordedStable C G a hAv hStab).1
      (rawProfileOfGraph C H aH (d + 1) (defaultXdInj C H aH (d + 1))) :=
    (profileNodeOfRecordedStable_iso C G a hAv hStab (defaultXdInj C G a (d + 1))).symm.trans
      ((rawProfileOfGraph_iso_of_graphIso φS a (d + 1) _ (defaultXdInj C GS aS (d + 1))).trans
        (rawProfileOfGraph_iso_of_recordedRowsStable κ hAvH hRecS _ _))
  rw [profileTree_parent_eq_of_iso hAvH hStabH aH _ hIso1]
  have hIso0 : ProfileIso (rawProfileOfGraph C G a d (defaultXdInj C G a d))
      (rawProfileOfGraph C H aH d (defaultXdInj C H aH d)) :=
    (rawProfileOfGraph_iso_of_graphIso φS a d _ (defaultXdInj C GS aS d)).trans
      (rawProfileOfGraph_iso_of_recordedRowsStable κ hAvH
        (recordedRowsStable_mono (Nat.le_succ d) hRecS) _ _)
  exact ProfileNode.eq_of_profileIso
    ((profileNodeOfStable_iso C H aH hAvH hStabH d _).symm.trans
      (hIso0.symm.trans (profileNodeOfRecordedStable_iso C G a hAv _ _)))

lemma profileTree_restrict_ofRecordedStable {C : List FinGraph} {V : Type*}
    [DecidableEq V] [Countable V]
    {G : SimpleGraph V} (hAv : AvoidsFin C G)
    {n d₁ d₂ : ℕ} (h : d₁ ≤ d₂) (a : Fin n ↪ V) (hStab : RecordedRowsStable C G a d₂) :
    (profileTree C n).restrict h (profileNodeOfRecordedStable C G a hAv hStab) =
      profileNodeOfRecordedStable C G a hAv (recordedRowsStable_mono h hStab) := by
  induction d₂ with
  | zero =>
    have h1 : d₁ = 0 := Nat.eq_zero_of_le_zero h
    subst h1
    exact (profileTree C n).restrict_refl _
  | succ d₂ ih =>
    by_cases hle : d₁ ≤ d₂
    · exact ((profileTree C n).restrict_parent hle _).trans
        (by rw [profileTree_parent_ofRecordedStable hAv a hStab]; exact ih hle _)
    · have heq : d₁ = d₂ + 1 := by omega
      subst heq
      exact (profileTree C n).restrict_refl _

/-- The infinite branch in `profileTree C n` realized by a stable `C`-free rooted graph. -/
noncomputable def branchOfGraph (C : List FinGraph) {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) {n : ℕ} (a : Fin n ↪ V)
    (hAv : AvoidsFin C G) (hStab : IsStable C G) : (profileTree C n).Branch :=
  ⟨fun d => profileNodeOfStable C G a hAv hStab d,
   fun d => profileTree_parent_ofStable hAv hStab a d⟩

end ProfileDefs

/-! ### Section 3: Lemma 2.3 (`profileNode_iff_countable_stable`, `branch_realized`, `same_branch_iff_iso_Xinf`) -/

section Lemma2_3

/-- **Lemma 2.3 (Part 1)**: Valid nodes at level `d` of `profileTree C n` are precisely the
depth-`d` profiles of countable stable `C`-free graphs with an injective `n`-tuple root. -/
theorem profileNode_iff_countable_stable (C : List FinGraph) (n d : ℕ) (p : RawProfile C n d) :
    IsValidProfile C n d p ↔
      ∃ (V : Type) (_ : Countable V) (G : SimpleGraph V) (a : Fin n ↪ V),
        AvoidsFin C G ∧ @IsStable C V (Classical.decEq _) G ∧
        letI := Classical.decEq V
        ∃ ι : iterDelta C G (rootFinset a) d ↪ Fin (xBound C n d),
          ProfileIso p (rawProfileOfGraph C G a d ι) := by
  constructor
  · exact exists_countable_stable_of_isValidProfile
  · rintro ⟨V, _, G, a, hAv, hStab, ι, hIso⟩
    letI := Classical.decEq V
    exact isValidProfile_of_profileIso hIso (isValidProfile_of_stable hAv hStab a d ι)

/-- Every node `x : (profileTree C n).Node d` is realized by a countable stable `C`-free graph. -/
theorem profileNode_realized (C : List FinGraph) (n d : ℕ) (x : (profileTree C n).Node d) :
    ∃ (V : Type) (_ : Countable V) (G : SimpleGraph V) (a : Fin n ↪ V)
      (hAv : AvoidsFin C G) (hStab : @IsStable C V (Classical.decEq _) G),
      letI := Classical.decEq V
      profileNodeOfStable C G a hAv hStab d = x := by
  obtain ⟨V, hcnt, G, a, hAv, hStab, ι, hIso⟩ := exists_countable_stable_of_isValidProfile x.2.1
  letI := Classical.decEq V
  refine ⟨V, hcnt, G, a, hAv, hStab, ?_⟩
  exact ProfileNode.eq_of_profileIso
    ((profileNodeOfStable_iso C G a hAv hStab d ι).symm.trans hIso.symm)

/-! #### Part 2 of Lemma 2.3: Realizing Any Infinite Branch (`branch_realized`) -/

/-- Cumulative witness size bound `∑_{ℓ ≤ i} M(n, ℓ)` from Section 2.3. -/
def cumBound (C : List FinGraph) (n i : ℕ) : ℕ :=
  ∑ ℓ ∈ Finset.range (i + 1), MBound C n ℓ

lemma cumBound_mono (C : List FinGraph) (n : ℕ) {i j : ℕ} (h : i ≤ j) :
    cumBound C n i ≤ cumBound C n j :=
  Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ h))

/-- A cumulative witness sequence of depth `j` for a branch `β` of `profileTree C n`:
nested graphs `W_0 ⊆ W_1 ⊆ ... ⊆ W_j` on initial segments `Fin (sizes 0) ⊆ ... ⊆ Fin (sizes j)`
with canonical root `0, ..., n-1`, such that `W_i` is `C`-free, has `RecordedRowsStable` up to `i`,
and realizes `β.1 i` at depth `i`. -/
private structure CumWitness (C : List FinGraph) (n : ℕ) (β : (profileTree C n).Branch) (j : ℕ) where
  sizes : Fin (j + 1) → ℕ
  root_le : n ≤ sizes 0
  sizes_mono : ∀ i : Fin j, sizes i.castSucc ≤ sizes i.succ
  sizes_le : ∀ i : Fin (j + 1), sizes i ≤ cumBound C n i.1
  adj : Fin (sizes (Fin.last j)) → Fin (sizes (Fin.last j)) → Bool
  symm : ∀ u v, adj u v = adj v u
  loopless : ∀ u, adj u u = false
  av : AvoidsFin C (SimpleGraph.fromRel fun u v => adj u v = true)
  stage_ok : ∀ i : Fin (j + 1),
    let hle : sizes i ≤ sizes (Fin.last j) := by
      have hmono : ∀ a b : Fin (j + 1), a ≤ b → sizes a ≤ sizes b := by
        intro a b hab
        have hstep : ∀ d : ℕ, ∀ (a : Fin (j + 1)) (h : a.1 + d ≤ j),
            sizes a ≤ sizes ⟨a.1 + d, Nat.lt_succ_of_le h⟩ := by
          intro d
          induction d with
          | zero => intro a _; exact le_refl _
          | succ d ih =>
            intro a h
            have h1 := ih a (by omega)
            have h2 := sizes_mono ⟨a.1 + d, by omega⟩
            exact le_trans h1 h2
        have hd : a.1 + (b.1 - a.1) ≤ j := by omega
        have h := hstep (b.1 - a.1) a hd
        have heq : (⟨a.1 + (b.1 - a.1), Nat.lt_succ_of_le hd⟩ : Fin (j + 1)) = b := by
          ext; dsimp; omega
        rwa [heq] at h
      exact hmono i (Fin.last j) (Fin.le_last i)
    let hni : n ≤ sizes i := by
      have hmono : ∀ k : ℕ, ∀ hk : k < j + 1, sizes 0 ≤ sizes ⟨k, hk⟩ := by
        intro k
        induction k with
        | zero => intro _; exact le_refl _
        | succ k ih =>
          intro hk
          exact le_trans (ih (by omega)) (sizes_mono ⟨k, by omega⟩)
      exact le_trans root_le (hmono i.1 i.2)
    let Wi : SimpleGraph (Fin (sizes i)) :=
      (SimpleGraph.fromRel fun u v => adj u v = true).comap (Fin.castLE hle)
    let ai : Fin n ↪ Fin (sizes i) := Fin.castLEEmb hni
    ∃ (hAvI : AvoidsFin C Wi) (hRecI : RecordedRowsStable C Wi ai i.1),
      profileNodeOfRecordedStable C Wi ai hAvI hRecI = β.1 i.1

private lemma CumWitness.sizes_monotone {C : List FinGraph} {n : ℕ}
    {β : (profileTree C n).Branch} {j : ℕ} (w : CumWitness C n β j)
    {a b : Fin (j + 1)} (hab : a ≤ b) : w.sizes a ≤ w.sizes b := by
  have hstep : ∀ d : ℕ, ∀ (a : Fin (j + 1)) (h : a.1 + d ≤ j),
      w.sizes a ≤ w.sizes ⟨a.1 + d, Nat.lt_succ_of_le h⟩ := by
    intro d
    induction d with
    | zero => intro a _; exact le_refl _
    | succ d ih =>
      intro a h
      exact le_trans (ih a (by omega)) (w.sizes_mono ⟨a.1 + d, by omega⟩)
  have hd : a.1 + (b.1 - a.1) ≤ j := by omega
  have h := hstep (b.1 - a.1) a hd
  have heq : (⟨a.1 + (b.1 - a.1), Nat.lt_succ_of_le hd⟩ : Fin (j + 1)) = b := by
    ext; dsimp; omega
  rwa [heq] at h

private def CumWitness.toSimpleGraph {C : List FinGraph} {n : ℕ}
    {β : (profileTree C n).Branch} {j : ℕ} (w : CumWitness C n β j) :
    SimpleGraph (Fin (w.sizes (Fin.last j))) :=
  SimpleGraph.fromRel fun u v => w.adj u v = true

private lemma CumWitness.toSimpleGraph_adj {C : List FinGraph} {n : ℕ}
    {β : (profileTree C n).Branch} {j : ℕ} (w : CumWitness C n β j)
    (u v : Fin (w.sizes (Fin.last j))) :
    w.toSimpleGraph.Adj u v ↔ w.adj u v = true := by
  simp only [toSimpleGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · rwa [w.symm]
  · intro h
    refine ⟨fun heq => ?_, Or.inl h⟩
    subst heq
    rw [w.loopless] at h
    exact Bool.false_ne_true h

private def CumWitness.parent {C : List FinGraph} {n : ℕ}
    {β : (profileTree C n).Branch} {j : ℕ} (w : CumWitness C n β (j + 1)) :
    CumWitness C n β j where
  sizes i := w.sizes i.castSucc
  root_le := w.root_le
  sizes_mono i := w.sizes_mono i.castSucc
  sizes_le i := w.sizes_le i.castSucc
  adj u v :=
    let hle : w.sizes (Fin.last j).castSucc ≤ w.sizes (Fin.last (j + 1)) :=
      w.sizes_monotone (Fin.le_last _)
    w.adj (Fin.castLE hle u) (Fin.castLE hle v)
  symm u v := w.symm _ _
  loopless u := w.loopless _
  av := by
    let hle : w.sizes (Fin.last j).castSucc ≤ w.sizes (Fin.last (j + 1)) :=
      w.sizes_monotone (Fin.le_last _)
    have hEmb : (SimpleGraph.fromRel fun u v : Fin (w.sizes (Fin.last j).castSucc) =>
        w.adj (Fin.castLE hle u) (Fin.castLE hle v) = true) ↪g
        (SimpleGraph.fromRel fun u v => w.adj u v = true) :=
      { toFun := Fin.castLE hle
        inj' := Fin.castLE_injective hle
        map_rel_iff' := by
          intro u v
          change (SimpleGraph.fromRel fun x y => w.adj x y = true).Adj
              (Fin.castLE hle u) (Fin.castLE hle v) ↔ _
          simp only [SimpleGraph.fromRel_adj, ne_eq, Fin.castLE_inj] }
    exact avoidsFin_of_embedding hEmb w.av
  stage_ok i := by
    have hst := w.stage_ok i.castSucc
    have hEqG :
        (SimpleGraph.fromRel fun u v : Fin (w.sizes (Fin.last j).castSucc) =>
          w.adj (Fin.castLE (w.sizes_monotone (Fin.le_last _)) u)
                (Fin.castLE (w.sizes_monotone (Fin.le_last _)) v) = true).comap
          (Fin.castLE (w.sizes_monotone (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last i)))) =
        (SimpleGraph.fromRel fun u v => w.adj u v = true).comap
          (Fin.castLE (w.sizes_monotone (Fin.le_last i.castSucc))) := by
      ext u v
      simp only [SimpleGraph.comap_adj, SimpleGraph.fromRel_adj, Fin.castLE_castLE, ne_eq, Fin.castLE_inj]
    simpa only [Fin.val_castSucc, hEqG] using hst

private lemma CumWitness.finite (C : List FinGraph) (n : ℕ)
    (β : (profileTree C n).Branch) (j : ℕ) :
    Finite (CumWitness C n β j) := by
  let B := cumBound C n j
  let φ : CumWitness C n β j →
      Σ (sz : Fin (j + 1) → Fin (B + 1)), Fin (sz (Fin.last j)).1 → Fin (sz (Fin.last j)).1 → Bool :=
    fun w =>
      ⟨fun i => ⟨w.sizes i, Nat.lt_succ_of_le (le_trans (w.sizes_le i) (cumBound_mono C n (Nat.le_of_lt_succ i.2)))⟩,
       w.adj⟩
  have hinj : Function.Injective φ := by
    intro w₁ w₂ h
    rcases w₁ with ⟨sz₁, r₁, m₁, l₁, a₁, s₁, lo₁, av₁, ok₁⟩
    rcases w₂ with ⟨sz₂, r₂, m₂, l₂, a₂, s₂, lo₂, av₂, ok₂⟩
    simp only [φ, Sigma.mk.inj_iff] at h
    rcases h with ⟨hsz, hadj⟩
    have hsz' : sz₁ = sz₂ := by
      funext i
      exact congrArg Fin.val (congrFun hsz i)
    subst hsz'
    have hadj' : a₁ = a₂ := eq_of_heq hadj
    subst hadj'
    rfl
  exact Finite.of_injective φ hinj

/-- Helper: linearly order a nested chain of finite sets `S 0 ⊆ S 1 ⊆ ... ⊆ S j` (with
`rootFinset a ⊆ S 0`) into `Fin (S j).card` so that `a` occupies `0..n-1` and each `S i`
occupies the initial segment `0..(S i).card - 1`. -/
private lemma exists_nested_enum {V : Type*} [DecidableEq V] {n j : ℕ}
    (a : Fin n ↪ V) (S : Fin (j + 1) → Finset V)
    (hroot : rootFinset a ⊆ S 0)
    (hmono : ∀ i : Fin j, S i.castSucc ⊆ S i.succ) :
    ∃ e : Fin (S (Fin.last j)).card ≃ S (Fin.last j),
      (∀ (k : Fin n),
        ∃ hk : k.1 < (S (Fin.last j)).card, (e ⟨k.1, hk⟩).1 = a k) ∧
      (∀ (i : Fin (j + 1)) (u : Fin (S (Fin.last j)).card),
        u.1 < (S i).card ↔ (e u).1 ∈ S i) := by
  induction j with
  | zero =>
    let R := rootFinset a
    have hRcard : R.card = n := rootFinset_card a
    have hle : n ≤ (S 0).card := hRcard ▸ Finset.card_le_card hroot
    let D : Finset V := S 0 \ R
    have hDcard : D.card = (S 0).card - n := by
      rw [Finset.card_sdiff_of_subset hroot, hRcard]
    let eD : Fin ((S 0).card - n) ≃ D := (Fintype.equivFinOfCardEq (by simp [hDcard])).symm
    let f : Fin (S 0).card → S 0 := fun u =>
      if hu : u.1 < n then ⟨a ⟨u.1, hu⟩, hroot (mem_rootFinset a ⟨u.1, hu⟩)⟩
      else ⟨(eD ⟨u.1 - n, by omega⟩).1, (Finset.mem_sdiff.mp (eD ⟨u.1 - n, by omega⟩).2).1⟩
    have hf_inj : Function.Injective f := by
      intro u v huv
      dsimp only [f] at huv
      by_cases hu : u.1 < n <;> by_cases hv : v.1 < n
      · rw [dite_eq_left_of_eq_true (eq_true hu), dite_eq_left_of_eq_true (eq_true hv)] at huv
        have h1 : (⟨u.1, hu⟩ : Fin n) = ⟨v.1, hv⟩ := a.injective (Subtype.mk.inj huv)
        exact Fin.ext (Fin.mk.inj h1)
      · rw [dite_eq_left_of_eq_true (eq_true hu), dite_eq_right_of_eq_false (eq_false hv)] at huv
        exfalso
        have hnotR := (Finset.mem_sdiff.mp (eD ⟨v.1 - n, by omega⟩).2).2
        exact hnotR (Subtype.mk.inj huv ▸ mem_rootFinset a ⟨u.1, hu⟩)
      · rw [dite_eq_right_of_eq_false (eq_false hu), dite_eq_left_of_eq_true (eq_true hv)] at huv
        exfalso
        have hnotR := (Finset.mem_sdiff.mp (eD ⟨u.1 - n, by omega⟩).2).2
        exact hnotR ((Subtype.mk.inj huv).symm ▸ mem_rootFinset a ⟨v.1, hv⟩)
      · rw [dite_eq_right_of_eq_false (eq_false hu), dite_eq_right_of_eq_false (eq_false hv)] at huv
        have hsubV : (eD ⟨u.1 - n, by omega⟩).1 = (eD ⟨v.1 - n, by omega⟩).1 :=
          Subtype.mk.inj huv
        have heq := eD.injective (Subtype.ext hsubV)
        have hval : u.1 - n = v.1 - n := Fin.mk.inj heq
        exact Fin.ext (by omega)
    let e : Fin (S 0).card ≃ S 0 :=
      Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by simp⟩)
    refine ⟨e, fun k => ⟨lt_of_lt_of_le k.2 hle, ?_⟩, fun i u => ?_⟩
    · simp [e, f, k.2]
    · have hi0 : i = 0 := Fin.eq_zero i
      subst hi0
      simp [u.2, (e u).2]
  | succ j ih =>
    let S' : Fin (j + 1) → Finset V := fun i => S i.castSucc
    obtain ⟨ePrev, hrootPrev, hsetsPrev⟩ :=
      ih S' hroot (fun i => hmono i.castSucc)
    have hsub : S (Fin.last j).castSucc ⊆ S (Fin.last (j + 1)) := hmono (Fin.last j)
    have hle : (S (Fin.last j).castSucc).card ≤ (S (Fin.last (j + 1))).card :=
      Finset.card_le_card hsub
    let D : Finset V := S (Fin.last (j + 1)) \ S (Fin.last j).castSucc
    have hDcard : D.card = (S (Fin.last (j + 1))).card - (S (Fin.last j).castSucc).card :=
      Finset.card_sdiff_of_subset hsub
    let eD : Fin ((S (Fin.last (j + 1))).card - (S (Fin.last j).castSucc).card) ≃ D :=
      (Fintype.equivFinOfCardEq (by simp [hDcard])).symm
    let mPrev := (S (Fin.last j).castSucc).card
    let f : Fin (S (Fin.last (j + 1))).card → S (Fin.last (j + 1)) := fun u =>
      if hu : u.1 < mPrev then ⟨(ePrev ⟨u.1, hu⟩).1, hsub (ePrev ⟨u.1, hu⟩).2⟩
      else ⟨(eD ⟨u.1 - mPrev, by omega⟩).1, (Finset.mem_sdiff.mp (eD ⟨u.1 - mPrev, by omega⟩).2).1⟩
    have hf_inj : Function.Injective f := by
      intro u v huv
      dsimp only [f] at huv
      by_cases hu : u.1 < mPrev <;> by_cases hv : v.1 < mPrev
      · rw [dite_eq_left_of_eq_true (eq_true hu), dite_eq_left_of_eq_true (eq_true hv)] at huv
        have hsubV : (ePrev ⟨u.1, hu⟩).1 = (ePrev ⟨v.1, hv⟩).1 := Subtype.mk.inj huv
        have h1 : (⟨u.1, hu⟩ : Fin mPrev) = ⟨v.1, hv⟩ := ePrev.injective (Subtype.ext hsubV)
        exact Fin.ext (Fin.mk.inj h1)
      · rw [dite_eq_left_of_eq_true (eq_true hu), dite_eq_right_of_eq_false (eq_false hv)] at huv
        exfalso
        have hnot := (Finset.mem_sdiff.mp (eD ⟨v.1 - mPrev, by omega⟩).2).2
        exact hnot (Subtype.mk.inj huv ▸ (ePrev ⟨u.1, hu⟩).2)
      · rw [dite_eq_right_of_eq_false (eq_false hu), dite_eq_left_of_eq_true (eq_true hv)] at huv
        exfalso
        have hnot := (Finset.mem_sdiff.mp (eD ⟨u.1 - mPrev, by omega⟩).2).2
        exact hnot ((Subtype.mk.inj huv).symm ▸ (ePrev ⟨v.1, hv⟩).2)
      · rw [dite_eq_right_of_eq_false (eq_false hu), dite_eq_right_of_eq_false (eq_false hv)] at huv
        have hsubV : (eD ⟨u.1 - mPrev, by omega⟩).1 = (eD ⟨v.1 - mPrev, by omega⟩).1 :=
          Subtype.mk.inj huv
        have heq := eD.injective (Subtype.ext hsubV)
        have hval : u.1 - mPrev = v.1 - mPrev := Fin.mk.inj heq
        exact Fin.ext (by omega)
    let e : Fin (S (Fin.last (j + 1))).card ≃ S (Fin.last (j + 1)) :=
      Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by simp⟩)
    refine ⟨e, ?_, ?_⟩
    · intro k
      obtain ⟨hk, hkEq⟩ := hrootPrev k
      refine ⟨lt_of_lt_of_le hk hle, ?_⟩
      change (f ⟨k.1, lt_of_lt_of_le hk hle⟩).1 = a k
      dsimp only [f]
      rw [dite_eq_left_of_eq_true (eq_true hk)]
      exact hkEq
    · intro i u
      refine Fin.lastCases ?_ ?_ i
      · simp [u.2, (e u).2]
      · intro i'
        have hSi'_sub : S i'.castSucc ⊆ S (Fin.last j).castSucc := by
          have hstep : ∀ d : ℕ, ∀ (a : Fin (j + 1)) (h : a.1 + d ≤ j),
              S a.castSucc ⊆ S (⟨a.1 + d, Nat.lt_succ_of_le h⟩ : Fin (j + 1)).castSucc := by
            intro d
            induction d with
            | zero => intro a _; exact Finset.Subset.refl _
            | succ d ihd =>
              intro a h
              exact Finset.Subset.trans (ihd a (by omega)) (hmono (⟨a.1 + d, by omega⟩ : Fin j).castSucc)
          have hd : i'.1 + (j - i'.1) ≤ j := by omega
          have h := hstep (j - i'.1) i' hd
          have heq : (⟨i'.1 + (j - i'.1), Nat.lt_succ_of_le hd⟩ : Fin (j + 1)) = Fin.last j := by
            ext; dsimp [Fin.last]; omega
          rwa [heq] at h
        have hSi'_le : (S i'.castSucc).card ≤ mPrev := Finset.card_le_card hSi'_sub
        change u.1 < (S i'.castSucc).card ↔ (f u).1 ∈ S i'.castSucc
        dsimp only [f]
        by_cases hu : u.1 < mPrev
        · rw [dite_eq_left_of_eq_true (eq_true hu)]
          exact hsetsPrev i' ⟨u.1, hu⟩
        · rw [dite_eq_right_of_eq_false (eq_false hu)]
          constructor
          · intro hlt; omega
          · intro hmem
            have hnot := (Finset.mem_sdiff.mp (eD ⟨u.1 - mPrev, by omega⟩).2).2
            exact False.elim (hnot (hSi'_sub hmem))

private lemma CumWitness.nonempty (C : List FinGraph) (n : ℕ)
    (β : (profileTree C n).Branch) (j : ℕ) :
    Nonempty (CumWitness C n β j) := by
  obtain ⟨V, _, H, a, hAv, hStab, hnode⟩ := profileNode_realized C n j (β.1 j)
  letI := Classical.decEq V
  have hbranch_le : ∀ i : Fin (j + 1), profileNodeOfStable C H a hAv hStab i.1 = β.1 i.1 := by
    intro i
    have h1 := (branchOfGraph C H a hAv hStab).restrict_eq (Nat.le_of_lt_succ i.2)
    have h2 := β.restrict_eq (Nat.le_of_lt_succ i.2)
    change (profileTree C n).restrict (Nat.le_of_lt_succ i.2)
        (profileNodeOfStable C H a hAv hStab j) = profileNodeOfStable C H a hAv hStab i.1 at h1
    rw [hnode, h2] at h1
    exact h1.symm
  have hpin : ∀ ℓ : ℕ, ∃ (U : Finset V) (hXdU : iterDelta C H (rootFinset a) ℓ ⊆ U),
      U.card ≤ MBound C n ℓ ∧
      ∀ (S_sub : Set V) (hsub : (U : Set V) ⊆ S_sub),
        let W : SimpleGraph S_sub := H.induce S_sub
        let aW : Fin n ↪ S_sub :=
          ⟨fun k => ⟨a k, hsub (Finset.mem_coe.mpr (hXdU (mem_iterDelta_root H a ℓ k)))⟩,
           fun _ _ h => a.injective (congrArg Subtype.val h)⟩
        AvoidsFin C W ∧
        (∀ m ≤ ℓ, (iterDelta C W (rootFinset aW) m).image Subtype.val =
            iterDelta C H (rootFinset a) m) ∧
        (∀ (m : Fin ℓ) (σ : Split C) (rW : σ.S → S_sub),
          IsRootMap W σ rW →
          (∀ u : σ.S, rW u ∈ iterDelta C W (rootFinset aW) m.1) →
          (rowTable W σ rW).image (Finset.image Subtype.val) = rowTable H σ (Subtype.val ∘ rW) ∧
          RowStableBounded C W σ rW) :=
    fun ℓ => exists_pinning_finset hAv hStab a ℓ
  let U : ℕ → Finset V := fun ℓ => (hpin ℓ).choose
  have hXdU : ∀ ℓ, iterDelta C H (rootFinset a) ℓ ⊆ U ℓ := fun ℓ => (hpin ℓ).choose_spec.choose
  have hUcard : ∀ ℓ, (U ℓ).card ≤ MBound C n ℓ := fun ℓ => (hpin ℓ).choose_spec.choose_spec.1
  have hUspec := fun ℓ => (hpin ℓ).choose_spec.choose_spec.2
  let S : Fin (j + 1) → Finset V := fun i => (Finset.range (i.1 + 1)).biUnion U
  have hrootS0 : rootFinset a ⊆ S 0 := by
    intro v hv
    exact Finset.mem_biUnion.mpr ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ 0), hXdU 0 hv⟩
  have hSmono : ∀ i : Fin j, S i.castSucc ⊆ S i.succ := fun i =>
    Finset.biUnion_subset_biUnion_of_subset_left U (Finset.range_mono (Nat.succ_le_succ (Nat.le_succ i.1)))
  have hScard : ∀ i : Fin (j + 1), (S i).card ≤ cumBound C n i.1 := by
    intro i
    calc (S i).card ≤ ∑ ℓ ∈ Finset.range (i.1 + 1), (U ℓ).card := Finset.card_biUnion_le
      _ ≤ ∑ ℓ ∈ Finset.range (i.1 + 1), MBound C n ℓ := Finset.sum_le_sum fun ℓ _ => hUcard ℓ
  obtain ⟨e, heRoot, heSets⟩ := exists_nested_enum a S hrootS0 hSmono
  let adj : Fin (S (Fin.last j)).card → Fin (S (Fin.last j)).card → Bool :=
    fun u v => @decide (H.Adj (e u).1 (e v).1) (Classical.propDecidable _)
  have hG_eq : (SimpleGraph.fromRel fun u v => adj u v = true) =
      H.comap (fun u => (e u).1) := by
    ext u v
    simp only [SimpleGraph.fromRel_adj, SimpleGraph.comap_adj, adj, decide_eq_true_eq]
    constructor
    · rintro ⟨_, h | h⟩
      · exact h
      · exact H.adj_symm h
    · intro h
      exact ⟨fun heq => H.loopless.irrefl _ (heq ▸ h), Or.inl h⟩
  have hEmbJ : (SimpleGraph.fromRel fun u v => adj u v = true) ↪g H := by
    rw [hG_eq]
    exact ⟨⟨fun u => (e u).1, fun _ _ h => e.injective (Subtype.ext h)⟩, Iff.rfl⟩
  refine ⟨{
    sizes := fun i => (S i).card
    root_le := rootFinset_card a ▸ Finset.card_le_card hrootS0
    sizes_mono := fun i => Finset.card_le_card (hSmono i)
    sizes_le := hScard
    adj := adj
    symm := fun u v => by simp only [adj, decide_eq_decide]; exact H.adj_comm _ _
    loopless := fun u => by simp [adj]
    av := avoidsFin_of_embedding hEmbJ hAv
    stage_ok := fun i => by
      have hUiSi : (U i.1 : Set V) ⊆ (S i : Set V) := by
        intro v hv
        exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨i.1, Finset.mem_range.mpr (Nat.lt_succ_self _), hv⟩)
      obtain ⟨hAvSi, _, htabSi⟩ := hUspec i.1 (S i : Set V) hUiSi
      let WSi : SimpleGraph (S i : Set V) := H.induce (S i : Set V)
      let aSi : Fin n ↪ (S i : Set V) :=
        ⟨fun k => ⟨a k, hUiSi (Finset.mem_coe.mpr (hXdU i.1 (mem_iterDelta_root H a i.1 k)))⟩,
         fun _ _ h => a.injective (congrArg Subtype.val h)⟩
      have hRecSi : RecordedRowsStable C WSi aSi i.1 := fun m σ rW hrmW hrWX =>
        (htabSi m σ rW hrmW hrWX).2
      have hle : (S i).card ≤ (S (Fin.last j)).card := by
        have hsub : S i ⊆ S (Fin.last j) :=
          Finset.biUnion_subset_biUnion_of_subset_left U
            (Finset.range_mono (Nat.succ_le_succ (Nat.le_of_lt_succ i.2)))
        exact Finset.card_le_card hsub
      have hni : n ≤ (S i).card := by
        have hsub : rootFinset a ⊆ S i := Finset.Subset.trans hrootS0
          (Finset.biUnion_subset_biUnion_of_subset_left U (Finset.range_mono (Nat.succ_le_succ (Nat.zero_le _))))
        exact rootFinset_card a ▸ Finset.card_le_card hsub
      let eI : Fin (S i).card ≃ (S i : Set V) :=
        Equiv.ofBijective
          (fun u => ⟨(e (Fin.castLE hle u)).1, (heSets i (Fin.castLE hle u)).mp u.2⟩)
          ⟨fun u v h => by
             dsimp only at h
             exact Fin.castLE_injective hle (e.injective (Subtype.ext (Subtype.mk.inj h))),
           fun y => by
             have hyJ : y.1 ∈ S (Fin.last j) :=
               Finset.biUnion_subset_biUnion_of_subset_left U
                 (Finset.range_mono (Nat.succ_le_succ (Nat.le_of_lt_succ i.2))) y.2
             let u := e.symm ⟨y.1, hyJ⟩
             have hu_lt : u.1 < (S i).card := (heSets i u).mpr (by simpa [u] using y.2)
             refine ⟨⟨u.1, hu_lt⟩, Subtype.ext ?_⟩
             dsimp only
             have hcast : Fin.castLE hle ⟨u.1, hu_lt⟩ = u := Fin.ext rfl
             rw [hcast]
             simp [u]⟩
      let Wi : SimpleGraph (Fin (S i).card) :=
        (SimpleGraph.fromRel fun u v => adj u v = true).comap (Fin.castLE hle)
      let φI : Wi ≃g WSi :=
        { toEquiv := eI
          map_rel_iff' := by
            intro u v
            change H.Adj (e (Fin.castLE hle u)).1 (e (Fin.castLE hle v)).1 ↔
              (SimpleGraph.fromRel fun x y => adj x y = true).Adj (Fin.castLE hle u) (Fin.castLE hle v)
            rw [hG_eq]; rfl }
      have hcomp_ai : (Fin.castLEEmb hni).trans φI.toEquiv.toEmbedding = aSi := by
        refine Function.Embedding.ext fun k => Subtype.ext ?_
        obtain ⟨hk, hkEq⟩ := heRoot k
        have hcast : Fin.castLE hle (Fin.castLE hni k) = ⟨k.1, hk⟩ := Fin.ext rfl
        change (e (Fin.castLE hle (Fin.castLE hni k))).1 = a k
        rw [hcast]
        exact hkEq
      have hAvI : AvoidsFin C Wi := avoidsFin_of_embedding φI.toEmbedding hAvSi
      have hRecI : RecordedRowsStable C Wi (Fin.castLEEmb hni) i.1 := by
        rw [recordedRowsStable_iff_iso φI (Fin.castLEEmb hni) i.1, hcomp_ai]; exact hRecSi
      refine ⟨hAvI, hRecI, ?_⟩
      rw [← hbranch_le i]
      apply ProfileNode.eq_of_profileIso
      have hIso1 : ProfileIso (rawProfileOfGraph C Wi (Fin.castLEEmb hni) i.1 (defaultXdInj C Wi _ i.1))
          (rawProfileOfGraph C WSi aSi i.1 (defaultXdInj C WSi aSi i.1)) :=
        (rawProfileOfGraph_iso_of_graphIso φI (Fin.castLEEmb hni) i.1
          (defaultXdInj C Wi _ i.1)
          (defaultXdInj C WSi ((Fin.castLEEmb hni).trans φI.toEquiv.toEmbedding) i.1)).trans
          (rawProfileOfGraph_iso_of_eq_root WSi hcomp_ai i.1 _ _)
      have hIso2 : ProfileIso (rawProfileOfGraph C WSi aSi i.1 (defaultXdInj C WSi aSi i.1))
          (rawProfileOfGraph C H a i.1 (defaultXdInj C H a i.1)) :=
        rawProfileOfGraph_iso_of_recordedRowsStable (SimpleGraph.Embedding.induce (S i : Set V))
          hAv hRecSi _ _
      exact (profileNodeOfRecordedStable_iso C Wi _ hAvI hRecI _).symm.trans
        (hIso1.trans (hIso2.trans (profileNodeOfStable_iso C H a hAv hStab i.1 _))) }⟩

/-- **Lemma 2.3 (Part 2)**: Every infinite branch of `profileTree C n` is realized by some
countable stable `C`-free rooted graph `(V, G, a)`. -/
theorem branch_realized (C : List FinGraph) (n : ℕ) (β : (profileTree C n).Branch) :
    ∃ (V : Type) (_ : Countable V) (G : SimpleGraph V) (a : Fin n ↪ V)
      (hAv : AvoidsFin C G) (hStab : @IsStable C V (Classical.decEq _) G),
      letI := Classical.decEq V
      branchOfGraph C G a hAv hStab = β := by
  let T : LeveledTree :=
    { Node := fun j => CumWitness C n β j
      parent := fun w => w.parent }
  have : ∀ j, Finite (T.Node j) := fun j => CumWitness.finite C n β j
  have hne : ∀ j, Nonempty (T.Node j) := fun j => CumWitness.nonempty C n β j
  obtain ⟨γ⟩ := LeveledTree.konig_inverse_limit T hne
  -- Build the `GraphChain` of cumulative witnesses `γ.1 j`.
  have hsz_eq : ∀ j, (γ.1 (j + 1)).sizes (Fin.last j).castSucc = (γ.1 j).sizes (Fin.last j) := by
    intro j
    have hp := γ.2 j
    exact congrArg (fun w : CumWitness C n β j => w.sizes (Fin.last j)) hp
  have hsz_le : ∀ j, (γ.1 j).sizes (Fin.last j) ≤ (γ.1 (j + 1)).sizes (Fin.last (j + 1)) := by
    intro j
    rw [← hsz_eq j]
    exact (γ.1 (j + 1)).sizes_monotone (Fin.le_last _)
  let hEmb : ∀ j, (γ.1 j).toSimpleGraph ↪g (γ.1 (j + 1)).toSimpleGraph := fun j =>
    { toFun := Fin.castLE (hsz_le j)
      inj' := Fin.castLE_injective _
      map_rel_iff' := by
        intro u v
        have hp : (γ.1 (j + 1)).parent = γ.1 j := γ.2 j
        rw [(γ.1 (j + 1)).toSimpleGraph_adj, (γ.1 j).toSimpleGraph_adj]
        have hadj_parent : ∀ (w₁ w₂ : CumWitness C n β j) (heq : w₁ = w₂)
            (x y : Fin (w₂.sizes (Fin.last j))),
            w₁.adj (Fin.cast (congrArg (fun w => w.sizes (Fin.last j)) heq.symm) x)
                   (Fin.cast (congrArg (fun w => w.sizes (Fin.last j)) heq.symm) y) = w₂.adj x y := by
          rintro w₁ _ rfl x y; rfl
        have h1 := hadj_parent (γ.1 (j + 1)).parent (γ.1 j) hp u v
        dsimp only [CumWitness.parent] at h1
        have hcast_u : Fin.castLE ((γ.1 (j + 1)).sizes_monotone (Fin.le_last _))
            (Fin.cast (congrArg (fun w => w.sizes (Fin.last j)) hp.symm) u) =
            Fin.castLE (hsz_le j) u := Fin.ext rfl
        have hcast_v : Fin.castLE ((γ.1 (j + 1)).sizes_monotone (Fin.le_last _))
            (Fin.cast (congrArg (fun w => w.sizes (Fin.last j)) hp.symm) v) =
            Fin.castLE (hsz_le j) v := Fin.ext rfl
        rw [hcast_u, hcast_v] at h1
        change (γ.1 (j + 1)).adj (Fin.castLE (hsz_le j) u) (Fin.castLE (hsz_le j) v) = true ↔ _
        rw [h1] }
  let ch : GraphChain :=
    { V := fun j => Fin ((γ.1 j).sizes (Fin.last j))
      G := fun j => (γ.1 j).toSimpleGraph
      emb := hEmb }
  have : ∀ j, Countable (ch.V j) := fun j => inferInstance
  have hAvLim : AvoidsFin C ch.limitGraph := ch.avoidsFin_limit fun j => (γ.1 j).av
  obtain ⟨V, hcnt, G, hAvG, hStabG, ⟨κ⟩⟩ := exists_countable_stable_extension ch.limitGraph hAvLim
  letI := Classical.decEq V
  have hn_j : ∀ j, n ≤ (γ.1 j).sizes (Fin.last j) := fun j =>
    le_trans (γ.1 j).root_le ((γ.1 j).sizes_monotone (Fin.zero_le _))
  let a_j : ∀ j, Fin n ↪ ch.V j := fun j => Fin.castLEEmb (hn_j j)
  let aG : Fin n ↪ V := ((a_j 0).trans (ch.toLimit 0).toEmbedding).trans κ.toEmbedding
  have ha_comm : ∀ j, ((a_j j).trans (ch.toLimit j).toEmbedding).trans κ.toEmbedding = aG := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      refine Function.Embedding.ext fun k => ?_
      rw [← ih]
      change κ (ch.toLimit (j + 1) (Fin.castLE (hn_j (j + 1)) k)) =
        κ (ch.toLimit j (Fin.castLE (hn_j j) k))
      have hcast : Fin.castLE (hn_j (j + 1)) k = ch.emb j (Fin.castLE (hn_j j) k) := by
        dsimp only [ch, hEmb]
        exact Fin.ext rfl
      rw [hcast, ch.toLimit_comp_emb]
  refine ⟨V, hcnt, G, aG, hAvG, hStabG, ?_⟩
  apply Subtype.ext
  funext d
  change profileNodeOfStable C G aG hAvG hStabG d = β.1 d
  obtain ⟨hAvD, hRecD, hnodeD⟩ := (γ.1 d).stage_ok (Fin.last d)
  have hWi_eq : ((SimpleGraph.fromRel fun u v => (γ.1 d).adj u v = true).comap
      (Fin.castLE (le_refl _))) = ch.G d := by
    ext u v; simp [ch, CumWitness.toSimpleGraph]
  have hRecD' : RecordedRowsStable C (ch.G d) (a_j d) d := by
    rw [← hWi_eq]; exact hRecD
  have hnodeD' : profileNodeOfRecordedStable C (ch.G d) (a_j d) (γ.1 d).av hRecD' = β.1 d := by
    have h1 : profileNodeOfRecordedStable C
        ((SimpleGraph.fromRel fun u v => (γ.1 d).adj u v = true).comap (Fin.castLE (le_refl _)))
        (a_j d) hAvD hRecD = β.1 d := hnodeD
    have hIsoSelf : ProfileIso
        (rawProfileOfGraph C
          ((SimpleGraph.fromRel fun u v => (γ.1 d).adj u v = true).comap (Fin.castLE (le_refl _)))
          (a_j d) d (defaultXdInj C _ (a_j d) d))
        (rawProfileOfGraph C (ch.G d) (a_j d) d (defaultXdInj C (ch.G d) (a_j d) d)) := by
      let φ : ((SimpleGraph.fromRel fun u v => (γ.1 d).adj u v = true).comap
          (Fin.castLE (le_refl _))) ≃g ch.G d :=
        { toEquiv := Equiv.refl _
          map_rel_iff' := by intro u v; simp [ch, CumWitness.toSimpleGraph] }
      exact rawProfileOfGraph_iso_of_graphIso φ (a_j d) d _ _
    rw [← h1]
    exact ProfileNode.eq_of_profileIso
      ((profileNodeOfRecordedStable_iso C (ch.G d) (a_j d) (γ.1 d).av hRecD' _).symm.trans
        (hIsoSelf.symm.trans (profileNodeOfRecordedStable_iso C _ (a_j d) hAvD hRecD _)))
  rw [← hnodeD']
  let ψ : ch.G d ↪g G := κ.comp (ch.toLimit d)
  have hψa : (a_j d).trans ψ.toEmbedding = aG := ha_comm d
  have hIsoPush : ProfileIso (rawProfileOfGraph C (ch.G d) (a_j d) d (defaultXdInj C (ch.G d) (a_j d) d))
      (rawProfileOfGraph C G aG d (defaultXdInj C G aG d)) :=
    (rawProfileOfGraph_iso_of_recordedRowsStable ψ hAvG hRecD'
      (defaultXdInj C (ch.G d) (a_j d) d)
      (defaultXdInj C G ((a_j d).trans ψ.toEmbedding) d)).trans
      (rawProfileOfGraph_iso_of_eq_root G hψa d _ _)
  exact ProfileNode.eq_of_profileIso
    ((profileNodeOfStable_iso C G aG hAvG hStabG d _).symm.trans
      (hIsoPush.symm.trans (profileNodeOfRecordedStable_iso C (ch.G d) (a_j d) (γ.1 d).av hRecD' _)))

/-! #### Part 3 of Lemma 2.3: Same Branch iff `X_∞`-Isomorphism (`same_branch_iff_iso_Xinf`) -/

/-- A root-fixing graph isomorphism between `G₁[X_∞]` and `G₂[X_∞]` preserving all row tables
along `X_∞`. -/
structure XinfIso (C : List FinGraph) {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) {n : ℕ} (a₁ : Fin n ↪ V₁)
    (G₂ : SimpleGraph V₂) (a₂ : Fin n ↪ V₂) where
  iso : G₁.induce (Xinf C G₁ a₁) ≃g G₂.induce (Xinf C G₂ a₂)
  map_root : ∀ k : Fin n, (iso ⟨a₁ k, mem_Xinf_root G₁ a₁ k⟩).1 = a₂ k
  map_table : ∀ (σ : Split C) (r : σ.S → Xinf C G₁ a₁),
    IsRootMap G₁ σ (Subtype.val ∘ r) →
    ∀ A : Finset (Xinf C G₁ a₁),
      A.image Subtype.val ∈ rowTable G₁ σ (Subtype.val ∘ r) ↔
      (A.image iso).image Subtype.val ∈ rowTable G₂ σ (Subtype.val ∘ iso ∘ r)

lemma XinfIso.preserves_iterDelta {C : List FinGraph} {V₁ V₂ : Type*}
    [DecidableEq V₁] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} {n : ℕ} {a₁ : Fin n ↪ V₁}
    {G₂ : SimpleGraph V₂} {a₂ : Fin n ↪ V₂}
    (e : XinfIso C G₁ a₁ G₂ a₂) :
    ∀ (i : ℕ) (x : Xinf C G₁ a₁),
      x.1 ∈ iterDelta C G₁ (rootFinset a₁) i ↔
        (e.iso x).1 ∈ iterDelta C G₂ (rootFinset a₂) i := by
  intro i
  induction i with
  | zero =>
    intro x
    simp only [iterDelta, rootFinset, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, hk⟩
      have hx : x = ⟨a₁ k, mem_Xinf_root G₁ a₁ k⟩ := Subtype.ext hk.symm
      exact ⟨k, by rw [hx, e.map_root k]⟩
    · rintro ⟨k, hk⟩
      have h1 : e.iso x = e.iso ⟨a₁ k, mem_Xinf_root G₁ a₁ k⟩ := Subtype.ext (by rw [← hk, e.map_root k])
      have h2 := e.iso.injective h1
      exact ⟨k, (congrArg Subtype.val h2).symm⟩
  | succ i ih =>
    intro x
    simp only [iterDelta]
    rw [mem_deltaStep_iff, mem_deltaStep_iff]
    constructor
    · rintro (hx | ⟨σ, r, hrm, hrX, A, hA, hxA⟩)
      · exact Or.inl ((ih x).mp hx)
      · right
        let rInf : σ.S → Xinf C G₁ a₁ := fun u => ⟨r u, (mem_Xinf_iff G₁ a₁ (r u)).mpr ⟨i, hrX u⟩⟩
        have hrm₂ : IsRootMap G₂ σ (Subtype.val ∘ e.iso ∘ rInf) :=
          ⟨fun u v h => hrm.1 (congrArg Subtype.val (e.iso.injective (Subtype.ext h))),
           fun u v had => e.iso.map_adj_iff.mpr (hrm.2 u v had)⟩
        have hrX₂ : ∀ u : σ.S, (Subtype.val ∘ e.iso ∘ rInf) u ∈ iterDelta C G₂ (rootFinset a₂) i :=
          fun u => (ih (rInf u)).mp (hrX u)
        have hAsub : ∀ v ∈ A, v ∈ Xinf C G₁ a₁ :=
          Xinf_closed_rowTable hrm (fun u => (rInf u).2) hA
        let AInf : Finset (Xinf C G₁ a₁) := A.attach.image fun z => ⟨z.1, hAsub z.1 z.2⟩
        have hAeq : AInf.image Subtype.val = A := by
          ext v; simp only [AInf, Finset.mem_image, Finset.mem_attach, true_and]
          constructor
          · rintro ⟨_, ⟨⟨w, hw⟩, rfl⟩, rfl⟩; exact hw
          · intro hv; exact ⟨⟨v, hAsub v hv⟩, ⟨⟨v, hv⟩, rfl⟩, rfl⟩
        have hA₂ := (e.map_table σ rInf hrm AInf).mp (hAeq.symm ▸ hA)
        refine ⟨σ, Subtype.val ∘ e.iso ∘ rInf, hrm₂, hrX₂, (AInf.image e.iso).image Subtype.val, hA₂, ?_⟩
        refine Finset.mem_image.mpr ⟨e.iso x, Finset.mem_image.mpr ⟨x, ?_, rfl⟩, rfl⟩
        exact Finset.mem_image.mpr ⟨⟨x.1, hxA⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩
    · rintro (hx | ⟨σ, r₂, hrm₂, hrX₂, A₂, hA₂, hxA₂⟩)
      · exact Or.inl ((ih x).mpr hx)
      · right
        let rInf₂ : σ.S → Xinf C G₂ a₂ := fun u => ⟨r₂ u, (mem_Xinf_iff G₂ a₂ (r₂ u)).mpr ⟨i, hrX₂ u⟩⟩
        let rInf₁ : σ.S → Xinf C G₁ a₁ := e.iso.symm ∘ rInf₂
        have hr_eq : Subtype.val ∘ e.iso ∘ rInf₁ = r₂ := funext fun u => by simp [rInf₁, rInf₂]
        have hrm₁ : IsRootMap G₁ σ (Subtype.val ∘ rInf₁) :=
          ⟨fun u v h => hrm₂.1 (congrArg Subtype.val (e.iso.symm.injective (Subtype.ext h))),
           fun u v had => e.iso.symm.map_adj_iff.mpr (hrm₂.2 u v had)⟩
        have hrX₁ : ∀ u : σ.S, (Subtype.val ∘ rInf₁) u ∈ iterDelta C G₁ (rootFinset a₁) i := by
          intro u
          have := (ih (rInf₁ u)).mpr (by simpa [rInf₁, rInf₂] using hrX₂ u)
          exact this
        have hA₂sub : ∀ w ∈ A₂, w ∈ Xinf C G₂ a₂ :=
          Xinf_closed_rowTable hrm₂ (fun u => (rInf₂ u).2) hA₂
        let AInf₂ : Finset (Xinf C G₂ a₂) := A₂.attach.image fun z => ⟨z.1, hA₂sub z.1 z.2⟩
        let AInf₁ : Finset (Xinf C G₁ a₁) := AInf₂.image e.iso.symm
        have hA₂eq : (AInf₁.image e.iso).image Subtype.val = A₂ := by
          ext w
          simp only [AInf₁, AInf₂, Finset.mem_image, Finset.mem_attach, true_and]
          constructor
          · rintro ⟨_, ⟨_, ⟨_, ⟨⟨z, hz⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
            simpa using hz
          · intro hw
            exact ⟨⟨w, hA₂sub w hw⟩, ⟨e.iso.symm ⟨w, hA₂sub w hw⟩,
              ⟨⟨w, hA₂sub w hw⟩, ⟨⟨w, hw⟩, rfl⟩, rfl⟩, by simp⟩, rfl⟩
        have hA₁ := (e.map_table σ rInf₁ hrm₁ AInf₁).mpr (by rwa [hr_eq, hA₂eq])
        refine ⟨σ, Subtype.val ∘ rInf₁, hrm₁, hrX₁, AInf₁.image Subtype.val, hA₁, ?_⟩
        refine Finset.mem_image.mpr ⟨x, ?_, rfl⟩
        refine Finset.mem_image.mpr ⟨e.iso x, ?_, by simp⟩
        exact Finset.mem_image.mpr ⟨⟨(e.iso x).1, hxA₂⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩

/-- Depth-`d` root-fixing profile isomorphism between `X_d(G₁)` and `X_d(G₂)` (used in König's
lemma for `same_branch_iff_iso_Xinf`). -/
private structure DepthIso (C : List FinGraph) {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) {n : ℕ} (a₁ : Fin n ↪ V₁)
    (G₂ : SimpleGraph V₂) (a₂ : Fin n ↪ V₂) (d : ℕ) where
  φ : iterDelta C G₁ (rootFinset a₁) d ≃ iterDelta C G₂ (rootFinset a₂) d
  hroot : ∀ k : Fin n, (φ ⟨a₁ k, mem_iterDelta_root G₁ a₁ d k⟩).1 = a₂ k
  hsets : ∀ (j : Fin (d + 1)) (x : iterDelta C G₁ (rootFinset a₁) d),
    x.1 ∈ iterDelta C G₁ (rootFinset a₁) j.1 ↔ (φ x).1 ∈ iterDelta C G₂ (rootFinset a₂) j.1
  hadj : ∀ x y : iterDelta C G₁ (rootFinset a₁) d, G₁.Adj x.1 y.1 ↔ G₂.Adj (φ x).1 (φ y).1
  htabs : ∀ (i : Fin d) (σ : Split C) (r : σ.S → iterDelta C G₁ (rootFinset a₁) d),
    IsRootMap G₁ σ (Subtype.val ∘ r) →
    (∀ u : σ.S, (r u).1 ∈ iterDelta C G₁ (rootFinset a₁) i.1) →
    ∀ A : Finset (iterDelta C G₁ (rootFinset a₁) d),
      A.image Subtype.val ∈ rowTable G₁ σ (Subtype.val ∘ r) ↔
      (A.image φ).image Subtype.val ∈ rowTable G₂ σ (Subtype.val ∘ φ ∘ r)

private def DepthIso.parent {C : List FinGraph} {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} {n : ℕ} {a₁ : Fin n ↪ V₁}
    {G₂ : SimpleGraph V₂} {a₂ : Fin n ↪ V₂} {d : ℕ}
    (ψ : DepthIso C G₁ a₁ G₂ a₂ (d + 1)) : DepthIso C G₁ a₁ G₂ a₂ d :=
  let lift₁ : iterDelta C G₁ (rootFinset a₁) d → iterDelta C G₁ (rootFinset a₁) (d + 1) :=
    fun x => ⟨x.1, iterDelta_mono G₁ (rootFinset a₁) (Nat.le_succ d) x.2⟩
  let lift₂ : iterDelta C G₂ (rootFinset a₂) d → iterDelta C G₂ (rootFinset a₂) (d + 1) :=
    fun y => ⟨y.1, iterDelta_mono G₂ (rootFinset a₂) (Nat.le_succ d) y.2⟩
  let hmem : ∀ x : iterDelta C G₁ (rootFinset a₁) d,
      (ψ.φ (lift₁ x)).1 ∈ iterDelta C G₂ (rootFinset a₂) d :=
    fun x => (ψ.hsets (Fin.last d).castSucc (lift₁ x)).mp x.2
  let hmemInv : ∀ y : iterDelta C G₂ (rootFinset a₂) d,
      (ψ.φ.symm (lift₂ y)).1 ∈ iterDelta C G₁ (rootFinset a₁) d := fun y => by
    have hs := ψ.hsets (Fin.last d).castSucc (ψ.φ.symm (lift₂ y))
    have hy' : (ψ.φ (ψ.φ.symm (lift₂ y))).1 ∈ iterDelta C G₂ (rootFinset a₂) (Fin.last d).castSucc.1 := by
      rw [ψ.φ.apply_symm_apply]; exact y.2
    exact hs.mpr hy'
  let φ' : iterDelta C G₁ (rootFinset a₁) d ≃ iterDelta C G₂ (rootFinset a₂) d :=
    { toFun := fun x => ⟨(ψ.φ (lift₁ x)).1, hmem x⟩
      invFun := fun y => ⟨(ψ.φ.symm (lift₂ y)).1, hmemInv y⟩
      left_inv := fun x => Subtype.ext (by
        dsimp only
        have h1 : lift₂ ⟨(ψ.φ (lift₁ x)).1, hmem x⟩ = ψ.φ (lift₁ x) := Subtype.ext rfl
        rw [h1, ψ.φ.symm_apply_apply])
      right_inv := fun y => Subtype.ext (by
        dsimp only
        have h1 : lift₁ ⟨(ψ.φ.symm (lift₂ y)).1, hmemInv y⟩ = ψ.φ.symm (lift₂ y) := Subtype.ext rfl
        rw [h1, ψ.φ.apply_symm_apply]) }
  { φ := φ'
    hroot := fun k => ψ.hroot k
    hsets := fun j x => ψ.hsets j.castSucc (lift₁ x)
    hadj := fun x y => ψ.hadj (lift₁ x) (lift₁ y)
    htabs := fun i σ r hrm hr A => by
      let rBig := lift₁ ∘ r
      have hABig : (A.image lift₁).image Subtype.val = A.image Subtype.val := by
        rw [Finset.image_image]; rfl
      have hAφBig : ((A.image lift₁).image ψ.φ).image Subtype.val = (A.image φ').image Subtype.val := by
        rw [Finset.image_image, Finset.image_image, Finset.image_image]; rfl
      have hrφ : Subtype.val ∘ ψ.φ ∘ rBig = Subtype.val ∘ φ' ∘ r := rfl
      have ht := ψ.htabs i.castSucc σ rBig hrm hr (A.image lift₁)
      rwa [hABig, hAφBig, hrφ] at ht }

private lemma DepthIso.finite (C : List FinGraph) {V₁ V₂ : Type*} [DecidableEq V₁] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) {n : ℕ} (a₁ : Fin n ↪ V₁)
    (G₂ : SimpleGraph V₂) (a₂ : Fin n ↪ V₂) (d : ℕ) :
    Finite (DepthIso C G₁ a₁ G₂ a₂ d) := by
  refine Finite.of_injective (fun ψ : DepthIso C G₁ a₁ G₂ a₂ d => ψ.φ) ?_
  intro ψ₁ ψ₂ h
  cases ψ₁; cases ψ₂; simp only at h; subst h; rfl

/-- **Lemma 2.3 (Part 3)**: Two stable `C`-free rooted graphs realize the same branch in
`profileTree C n` if and only if there is a root-fixing graph isomorphism between their induced
subgraphs on `X_∞ = ⋃_i X_i` preserving all row tables along `X_∞`. -/
theorem same_branch_iff_iso_Xinf {C : List FinGraph} {V₁ V₂ : Type*}
    [DecidableEq V₁] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} {n : ℕ} {a₁ : Fin n ↪ V₁}
    (hAv₁ : AvoidsFin C G₁) (hStab₁ : IsStable C G₁)
    {G₂ : SimpleGraph V₂} {a₂ : Fin n ↪ V₂}
    (hAv₂ : AvoidsFin C G₂) (hStab₂ : IsStable C G₂) :
    branchOfGraph C G₁ a₁ hAv₁ hStab₁ = branchOfGraph C G₂ a₂ hAv₂ hStab₂ ↔
      Nonempty (XinfIso C G₁ a₁ G₂ a₂) := by
  constructor
  · intro hbr
    have hfin : ∀ d, Finite (DepthIso C G₁ a₁ G₂ a₂ d) := fun d => DepthIso.finite C G₁ a₁ G₂ a₂ d
    have hsmall : ∀ d, Small.{0} (DepthIso C G₁ a₁ G₂ a₂ d) := fun d =>
      letI := hfin d; inferInstance
    let eSh : ∀ d, DepthIso C G₁ a₁ G₂ a₂ d ≃ Shrink.{0} (DepthIso C G₁ a₁ G₂ a₂ d) :=
      fun d => letI := hsmall d; equivShrink _
    let T : LeveledTree :=
      { Node := fun d => letI := hsmall d; Shrink.{0} (DepthIso C G₁ a₁ G₂ a₂ d)
        parent := fun {d} x => eSh d ((eSh (d + 1)).symm x).parent }
    have : ∀ d, Finite (T.Node d) := fun d =>
      letI := hfin d; Finite.of_equiv _ (eSh d)
    have hne : ∀ d, Nonempty (T.Node d) := by
      intro d
      have hnd : profileNodeOfStable C G₁ a₁ hAv₁ hStab₁ d =
          profileNodeOfStable C G₂ a₂ hAv₂ hStab₂ d :=
        congrFun (congrArg Subtype.val hbr) d
      have hIso : ProfileIso
          (rawProfileOfGraph C G₁ a₁ d (defaultXdInj C G₁ a₁ d))
          (rawProfileOfGraph C G₂ a₂ d (defaultXdInj C G₂ a₂ d)) := by
        have h1 := profileNodeOfStable_iso C G₁ a₁ hAv₁ hStab₁ d (defaultXdInj C G₁ a₁ d)
        have h2 := profileNodeOfStable_iso C G₂ a₂ hAv₂ hStab₂ d (defaultXdInj C G₂ a₂ d)
        rw [hnd] at h1
        exact h1.trans h2.symm
      obtain ⟨φ, hroot, hsets, hadj, htabs⟩ := bijection_of_rawProfileOfGraph_iso hIso
      exact ⟨eSh d ⟨φ, hroot, hsets, hadj, htabs⟩⟩
    obtain ⟨γSh⟩ := LeveledTree.konig_inverse_limit T hne
    let γ : ∀ d, DepthIso C G₁ a₁ G₂ a₂ d := fun d => (eSh d).symm (γSh.1 d)
    have hγ_par : ∀ d, (γ (d + 1)).parent = γ d := fun d => by
      have hp := γSh.2 d
      change eSh d ((eSh (d + 1)).symm (γSh.1 (d + 1))).parent = γSh.1 d at hp
      exact (eSh d).injective (by simpa [γ] using hp)
    have hcompat : ∀ {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) (x : iterDelta C G₁ (rootFinset a₁) d₁),
        ((γ d₂).φ ⟨x.1, iterDelta_mono G₁ (rootFinset a₁) h x.2⟩).1 = ((γ d₁).φ x).1 := by
      intro d₁ d₂ h
      induction h with
      | refl => intro x; rfl
      | @step m hm ih =>
        intro x
        have hp : (γ (m + 1)).parent = γ m := hγ_par m
        have h1 : ((γ (m + 1)).φ ⟨x.1, iterDelta_mono G₁ (rootFinset a₁) (Nat.le_succ_of_le hm) x.2⟩).1 =
            ((γ (m + 1)).parent.φ ⟨x.1, iterDelta_mono G₁ (rootFinset a₁) hm x.2⟩).1 := rfl
        rw [h1, hp]
        exact ih x
    have hcompatInv : ∀ {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) (y : iterDelta C G₂ (rootFinset a₂) d₁),
        ((γ d₂).φ.symm ⟨y.1, iterDelta_mono G₂ (rootFinset a₂) h y.2⟩).1 = ((γ d₁).φ.symm y).1 := by
      intro d₁ d₂ h
      induction h with
      | refl => intro y; rfl
      | @step m hm ih =>
        intro y
        have hp : (γ (m + 1)).parent = γ m := hγ_par m
        have h1 : ((γ (m + 1)).φ.symm ⟨y.1, iterDelta_mono G₂ (rootFinset a₂) (Nat.le_succ_of_le hm) y.2⟩).1 =
            ((γ (m + 1)).parent.φ.symm ⟨y.1, iterDelta_mono G₂ (rootFinset a₂) hm y.2⟩).1 := rfl
        rw [h1, hp]
        exact ih y
    let stage₁ (x : Xinf C G₁ a₁) : ℕ := ((mem_Xinf_iff G₁ a₁ x.1).mp x.2).choose
    have hstage₁ : ∀ x : Xinf C G₁ a₁, x.1 ∈ iterDelta C G₁ (rootFinset a₁) (stage₁ x) :=
      fun x => ((mem_Xinf_iff G₁ a₁ x.1).mp x.2).choose_spec
    let stage₂ (y : Xinf C G₂ a₂) : ℕ := ((mem_Xinf_iff G₂ a₂ y.1).mp y.2).choose
    have hstage₂ : ∀ y : Xinf C G₂ a₂, y.1 ∈ iterDelta C G₂ (rootFinset a₂) (stage₂ y) :=
      fun y => ((mem_Xinf_iff G₂ a₂ y.1).mp y.2).choose_spec
    let toF (x : Xinf C G₁ a₁) : Xinf C G₂ a₂ :=
      ⟨((γ (stage₁ x)).φ ⟨x.1, hstage₁ x⟩).1,
       (mem_Xinf_iff G₂ a₂ _).mpr ⟨stage₁ x, ((γ (stage₁ x)).φ ⟨x.1, hstage₁ x⟩).2⟩⟩
    let invF (y : Xinf C G₂ a₂) : Xinf C G₁ a₁ :=
      ⟨((γ (stage₂ y)).φ.symm ⟨y.1, hstage₂ y⟩).1,
       (mem_Xinf_iff G₁ a₁ _).mpr ⟨stage₂ y, ((γ (stage₂ y)).φ.symm ⟨y.1, hstage₂ y⟩).2⟩⟩
    have htoF_at : ∀ (d : ℕ) (x : Xinf C G₁ a₁) (hx : x.1 ∈ iterDelta C G₁ (rootFinset a₁) d),
        (toF x).1 = ((γ d).φ ⟨x.1, hx⟩).1 := by
      intro d x hx
      have h1 := hcompat (le_max_left (stage₁ x) d) ⟨x.1, hstage₁ x⟩
      have h2 := hcompat (le_max_right (stage₁ x) d) ⟨x.1, hx⟩
      exact h1.symm.trans h2
    have hinvF_at : ∀ (d : ℕ) (y : Xinf C G₂ a₂) (hy : y.1 ∈ iterDelta C G₂ (rootFinset a₂) d),
        (invF y).1 = ((γ d).φ.symm ⟨y.1, hy⟩).1 := by
      intro d y hy
      have h1 := hcompatInv (le_max_left (stage₂ y) d) ⟨y.1, hstage₂ y⟩
      have h2 := hcompatInv (le_max_right (stage₂ y) d) ⟨y.1, hy⟩
      exact h1.symm.trans h2
    let e : Xinf C G₁ a₁ ≃ Xinf C G₂ a₂ :=
      { toFun := toF
        invFun := invF
        left_inv := fun x => Subtype.ext (by
          let d := stage₁ x
          have hmem : (toF x).1 ∈ iterDelta C G₂ (rootFinset a₂) d :=
            ((γ d).φ ⟨x.1, hstage₁ x⟩).2
          rw [hinvF_at d (toF x) hmem]
          have h1 : (⟨(toF x).1, hmem⟩ : iterDelta C G₂ (rootFinset a₂) d) =
              (γ d).φ ⟨x.1, hstage₁ x⟩ := Subtype.ext rfl
          rw [h1, (γ d).φ.symm_apply_apply])
        right_inv := fun y => Subtype.ext (by
          let d := stage₂ y
          have hmem : (invF y).1 ∈ iterDelta C G₁ (rootFinset a₁) d :=
            ((γ d).φ.symm ⟨y.1, hstage₂ y⟩).2
          rw [htoF_at d (invF y) hmem]
          have h1 : (⟨(invF y).1, hmem⟩ : iterDelta C G₁ (rootFinset a₁) d) =
              (γ d).φ.symm ⟨y.1, hstage₂ y⟩ := Subtype.ext rfl
          rw [h1, (γ d).φ.apply_symm_apply]) }
    let gIso : G₁.induce (Xinf C G₁ a₁) ≃g G₂.induce (Xinf C G₂ a₂) :=
      { toEquiv := e
        map_rel_iff' := by
          intro x y
          let d := max (stage₁ x) (stage₁ y)
          have hx : x.1 ∈ iterDelta C G₁ (rootFinset a₁) d :=
            iterDelta_mono G₁ (rootFinset a₁) (le_max_left _ _) (hstage₁ x)
          have hy : y.1 ∈ iterDelta C G₁ (rootFinset a₁) d :=
            iterDelta_mono G₁ (rootFinset a₁) (le_max_right _ _) (hstage₁ y)
          change G₂.Adj (toF x).1 (toF y).1 ↔ G₁.Adj x.1 y.1
          rw [htoF_at d x hx, htoF_at d y hy]
          exact ((γ d).hadj ⟨x.1, hx⟩ ⟨y.1, hy⟩).symm }
    refine ⟨⟨gIso, ?_, ?_⟩⟩
    · intro k
      change (toF ⟨a₁ k, mem_Xinf_root G₁ a₁ k⟩).1 = a₂ k
      rw [htoF_at 0 ⟨a₁ k, mem_Xinf_root G₁ a₁ k⟩ (mem_rootFinset a₁ k)]
      exact (γ 0).hroot k
    · intro σ r hrm A
      let Sfin : Finset V₁ := rootImg (Subtype.val ∘ r) ∪ A.image Subtype.val
      have hSfin : ∀ v ∈ Sfin, v ∈ Xinf C G₁ a₁ := by
        intro v hv
        rcases Finset.mem_union.mp hv with hvR | hvA
        · rcases Finset.mem_image.mp hvR with ⟨u, _, rfl⟩; exact (r u).2
        · rcases Finset.mem_image.mp hvA with ⟨x, _, rfl⟩; exact x.2
      obtain ⟨d, hd⟩ := exists_stage_of_finset_Xinf hSfin
      have hr_d : ∀ u : σ.S, (r u).1 ∈ iterDelta C G₁ (rootFinset a₁) d := fun u =>
        hd (r u).1 (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩))
      have hA_d : ∀ x ∈ A, x.1 ∈ iterDelta C G₁ (rootFinset a₁) (d + 1) := fun x hx =>
        iterDelta_mono G₁ (rootFinset a₁) (Nat.le_succ d)
          (hd x.1 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)))
      let rD : σ.S → iterDelta C G₁ (rootFinset a₁) (d + 1) := fun u =>
        ⟨(r u).1, iterDelta_mono G₁ (rootFinset a₁) (Nat.le_succ d) (hr_d u)⟩
      let AD : Finset (iterDelta C G₁ (rootFinset a₁) (d + 1)) :=
        A.attach.image fun x => ⟨x.1.1, hA_d x.1 x.2⟩
      have hAD_val : AD.image Subtype.val = A.image Subtype.val := by
        ext v
        simp only [AD, Finset.mem_image, Finset.mem_attach, true_and]
        constructor
        · rintro ⟨_, ⟨⟨x, hxA⟩, rfl⟩, rfl⟩; exact ⟨x, hxA, rfl⟩
        · rintro ⟨x, hxA, rfl⟩; exact ⟨⟨x.1, hA_d x hxA⟩, ⟨⟨x, hxA⟩, rfl⟩, rfl⟩
      have hAD_φ : (AD.image (γ (d + 1)).φ).image Subtype.val =
          (A.image gIso).image Subtype.val := by
        ext w
        simp only [AD, Finset.mem_image, Finset.mem_attach, true_and]
        constructor
        · rintro ⟨_, ⟨_, ⟨⟨x, hxA⟩, rfl⟩, rfl⟩, rfl⟩
          refine ⟨gIso x, ⟨x, hxA, rfl⟩, ?_⟩
          exact htoF_at (d + 1) x (hA_d x hxA)
        · rintro ⟨_, ⟨x, hxA, rfl⟩, rfl⟩
          refine ⟨(γ (d + 1)).φ ⟨x.1, hA_d x hxA⟩,
            ⟨⟨x.1, hA_d x hxA⟩, ⟨⟨x, hxA⟩, rfl⟩, rfl⟩, ?_⟩
          exact (htoF_at (d + 1) x (hA_d x hxA)).symm
      have hrD_val : Subtype.val ∘ rD = Subtype.val ∘ r := rfl
      have hrD_φ : Subtype.val ∘ (γ (d + 1)).φ ∘ rD = Subtype.val ∘ gIso ∘ r := by
        funext u
        exact (htoF_at (d + 1) (r u) (iterDelta_mono G₁ (rootFinset a₁) (Nat.le_succ d) (hr_d u))).symm
      have ht := (γ (d + 1)).htabs (Fin.last d) σ rD hrm hr_d AD
      rwa [hAD_val, hAD_φ, hrD_val, hrD_φ] at ht
  · rintro ⟨e⟩
    apply Subtype.ext
    funext d
    change profileNodeOfStable C G₁ a₁ hAv₁ hStab₁ d = profileNodeOfStable C G₂ a₂ hAv₂ hStab₂ d
    apply ProfileNode.eq_of_profileIso
    have hPres := e.preserves_iterDelta
    let lift₁ : iterDelta C G₁ (rootFinset a₁) d → Xinf C G₁ a₁ :=
      fun x => ⟨x.1, (mem_Xinf_iff G₁ a₁ x.1).mpr ⟨d, x.2⟩⟩
    let lift₂ : iterDelta C G₂ (rootFinset a₂) d → Xinf C G₂ a₂ :=
      fun y => ⟨y.1, (mem_Xinf_iff G₂ a₂ y.1).mpr ⟨d, y.2⟩⟩
    have hmemInv : ∀ y : iterDelta C G₂ (rootFinset a₂) d,
        (e.iso.symm (lift₂ y)).1 ∈ iterDelta C G₁ (rootFinset a₁) d := fun y => by
      have hs := hPres d (e.iso.symm (lift₂ y))
      have hy' : (e.iso (e.iso.symm (lift₂ y))).1 ∈ iterDelta C G₂ (rootFinset a₂) d := by
        rw [e.iso.apply_symm_apply]; exact y.2
      exact hs.mpr hy'
    let φ : iterDelta C G₁ (rootFinset a₁) d ≃ iterDelta C G₂ (rootFinset a₂) d :=
      { toFun := fun x => ⟨(e.iso (lift₁ x)).1, (hPres d (lift₁ x)).mp x.2⟩
        invFun := fun y => ⟨(e.iso.symm (lift₂ y)).1, hmemInv y⟩
        left_inv := fun x => Subtype.ext (by
          dsimp only
          have h1 : lift₂ ⟨(e.iso (lift₁ x)).1, (hPres d (lift₁ x)).mp x.2⟩ = e.iso (lift₁ x) :=
            Subtype.ext rfl
          rw [h1, e.iso.symm_apply_apply])
        right_inv := fun y => Subtype.ext (by
          dsimp only
          have h1 : lift₁ ⟨(e.iso.symm (lift₂ y)).1, hmemInv y⟩ = e.iso.symm (lift₂ y) :=
            Subtype.ext rfl
          rw [h1, e.iso.apply_symm_apply]) }
    have hIso : ProfileIso
        (rawProfileOfGraph C G₁ a₁ d (defaultXdInj C G₁ a₁ d))
        (rawProfileOfGraph C G₂ a₂ d (defaultXdInj C G₂ a₂ d)) := by
      refine rawProfileOfGraph_iso_of_bijection (defaultXdInj C G₁ a₁ d) (defaultXdInj C G₂ a₂ d)
        φ ?_ ?_ ?_ ?_
      · intro k; exact e.map_root k
      · intro j x; exact hPres j.1 (lift₁ x)
      · intro x y
        exact (e.iso.map_adj_iff (v := lift₁ x) (w := lift₁ y)).symm
      · intro i σ r hrm _ A
        have hABig : (A.image lift₁).image Subtype.val = A.image Subtype.val := by
          rw [Finset.image_image]; rfl
        have hAφBig : ((A.image lift₁).image e.iso).image Subtype.val = (A.image φ).image Subtype.val := by
          rw [Finset.image_image, Finset.image_image, Finset.image_image]; rfl
        have hrφ : Subtype.val ∘ e.iso ∘ (lift₁ ∘ r) = Subtype.val ∘ φ ∘ r := rfl
        have ht := e.map_table σ (lift₁ ∘ r) hrm (A.image lift₁)
        rwa [hABig, hAφBig, hrφ] at ht
    exact (profileNodeOfStable_iso C G₁ a₁ hAv₁ hStab₁ d _).symm.trans
      (hIso.trans (profileNodeOfStable_iso C G₂ a₂ hAv₂ hStab₂ d _))

end Lemma2_3

end CFree
