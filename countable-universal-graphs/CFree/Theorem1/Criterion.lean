module
-- Adapted from Qiyuan (Alex) Gu’s CFree for Lean 4.35.0. See NOTICE.md and licenses/Apache-2.0.txt.

public import CFree.Theorem1.ProfileTree

@[expose] public section

set_option backward.privateInPublic true


/-!
# Section 2.4 & Theorem 1: Amalgamation, Tree Criterion, and Computable Well-Founded Tree `B_C`

This module formalizes:
- **Lemma 2.4**:
  - `lemma_2_4_amalgamate`: free amalgamation along `X_∞` of two stable `C`-free rooted graphs
    giving the same branch is `C`-free and strongly embeds both sides preserving the root.
  - `lemma_2_4_converse`: two stable `C`-free rooted graphs strongly embedding into a common
    `C`-free graph preserving the root give the same branch.
- **Theorem 1 (`theorem1_criterion`)**:
  `HasStrongUniversal C ↔ (∀ d, Fintype.card ((profileTree C 0).Node d) = 1) ∧ (∀ n, ¬ (profileTree C n).HasBinarySubdivision)`.
- Computable natural-number tree `criterionTree C s : Bool` (`B_C`), together with:
  - `computable_criterionTree`
  - `isNatTree_criterionTree`
  - `theorem1_wellFoundedTree`
-/

namespace CFree

open SimpleGraph

/-! ### Section 1: Lemma 2.4 (Free Amalgamation along `X_∞` and Converse) -/

section Lemma2_4

/-- Helper: every finite transversal of a hyperedge family contains an inclusion-minimal
transversal of size `≤ r`. -/
private lemma exists_minTransversal_subset {V : Type*} [DecidableEq V]
    {E : Set (Finset V)} {rootSet : Finset V} {r : ℕ}
    {B : Finset V} (hBr : B.card ≤ r) (hBtr : IsTransversal E rootSet B) :
    ∃ A : Finset V, A ⊆ B ∧ IsMinTransversal E rootSet r A := by
  suffices h : ∀ (m : ℕ) (X : Finset V), X.card ≤ m → X.card ≤ r →
      IsTransversal E rootSet X →
      ∃ A : Finset V, A ⊆ X ∧ IsMinTransversal E rootSet r A from
    h B.card B (le_refl _) hBr hBtr
  intro m
  induction m with
  | zero =>
    intro X hXm hXr hXtr
    have hXe : X = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hXm)
    subst hXe
    exact ⟨∅, Finset.Subset.refl _, hXr, hXtr, fun _ hss =>
      False.elim (Finset.not_ssubset_empty _ hss)⟩
  | succ m ih =>
    intro X hXm hXr hXtr
    by_cases hmin : ∀ Y : Finset V, Y ⊂ X → ¬ IsTransversal E rootSet Y
    · exact ⟨X, Finset.Subset.refl _, hXr, hXtr, hmin⟩
    · push Not at hmin
      rcases hmin with ⟨Y, hYX, hYtr⟩
      have hYm : Y.card ≤ m := Nat.lt_succ_iff.mp (lt_of_lt_of_le (Finset.card_lt_card hYX) hXm)
      have hYr : Y.card ≤ r := le_trans (Finset.card_le_card hYX.subset) hXr
      obtain ⟨A, hAY, hAmin⟩ := ih Y hYm hYr hYtr
      exact ⟨A, Finset.Subset.trans hAY hYX.subset, hAmin⟩

/-- **Lemma 2.4 (Forward / Free Amalgamation)**:
Two stable `C`-free rooted graphs realizing the same branch of `profileTree C n` freely
amalgamate along their `X_∞`-isomorphism into a `C`-free graph strongly embedding both sides
while preserving the ordered root. -/
theorem lemma_2_4_amalgamate {C : List FinGraph} {V₁ V₂ : Type*}
    [DecidableEq V₁] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {n : ℕ} {a₁ : Fin n ↪ V₁} {a₂ : Fin n ↪ V₂}
    (hAv₁ : AvoidsFin C G₁) (hStab₁ : IsStable C G₁)
    (hAv₂ : AvoidsFin C G₂) (hStab₂ : IsStable C G₂)
    (hbr : branchOfGraph C G₁ a₁ hAv₁ hStab₁ = branchOfGraph C G₂ a₂ hAv₂ hStab₂) :
    ∃ (H : SimpleGraph (V₁ ⊕ { y : V₂ // y ∉ Xinf C G₂ a₂ }))
      (ι₁ : G₁ ↪g H) (ι₂ : G₂ ↪g H),
      AvoidsFin C H ∧ ∀ k : Fin n, ι₁ (a₁ k) = ι₂ (a₂ k) := by
  obtain ⟨e⟩ := (same_branch_iff_iso_Xinf hAv₁ hStab₁ hAv₂ hStab₂).mp hbr
  let X₁ : Set V₁ := Xinf C G₁ a₁
  let X₂ : Set V₂ := Xinf C G₂ a₂
  let W := V₁ ⊕ { y : V₂ // y ∉ X₂ }
  let H : SimpleGraph W :=
    { Adj := fun w₁ w₂ =>
        match w₁, w₂ with
        | Sum.inl x₁, Sum.inl x₂ => G₁.Adj x₁ x₂
        | Sum.inr y₁, Sum.inr y₂ => G₂.Adj y₁.1 y₂.1
        | Sum.inl x, Sum.inr y => ∃ hx : x ∈ X₁, G₂.Adj (e.iso ⟨x, hx⟩).1 y.1
        | Sum.inr y, Sum.inl x => ∃ hx : x ∈ X₁, G₂.Adj y.1 (e.iso ⟨x, hx⟩).1
      symm := ⟨fun w₁ w₂ h => by
        rcases w₁ with x₁ | y₁ <;> rcases w₂ with x₂ | y₂
        · exact G₁.adj_symm h
        · rcases h with ⟨hx, had⟩; exact ⟨hx, G₂.adj_symm had⟩
        · rcases h with ⟨hx, had⟩; exact ⟨hx, G₂.adj_symm had⟩
        · exact G₂.adj_symm h⟩
      loopless := ⟨fun w h => by
        rcases w with x | y
        · exact G₁.loopless.irrefl x h
        · exact G₂.loopless.irrefl y.1 h⟩ }
  let ι₁ : G₁ ↪g H :=
    { toFun := Sum.inl
      inj' := Sum.inl_injective
      map_rel_iff' := Iff.rfl }
  let ι₂Fun : V₂ → W := fun y =>
    @dite _ (y ∈ X₂) (Classical.propDecidable _)
      (fun hy => Sum.inl (e.iso.symm ⟨y, hy⟩).1)
      (fun hy => Sum.inr ⟨y, hy⟩)
  have hι₂_inj : Function.Injective ι₂Fun := by
    intro y₁ y₂ h
    dsimp only [ι₂Fun] at h
    by_cases h1 : y₁ ∈ X₂ <;> by_cases h2 : y₂ ∈ X₂
    · rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2)] at h
      have hs : e.iso.symm ⟨y₁, h1⟩ = e.iso.symm ⟨y₂, h2⟩ := Subtype.ext (Sum.inl.inj h)
      exact congrArg Subtype.val (e.iso.symm.injective hs)
    · rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_right_of_eq_false (eq_false h2)] at h
      exact False.elim (Sum.inl_ne_inr h)
    · rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_left_of_eq_true (eq_true h2)] at h
      exact False.elim (Sum.inr_ne_inl h)
    · rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2)] at h
      exact congrArg Subtype.val (Sum.inr.inj h)
  let ι₂ : G₂ ↪g H :=
    { toFun := ι₂Fun
      inj' := hι₂_inj
      map_rel_iff' := by
        intro y₁ y₂
        change H.Adj (ι₂Fun y₁) (ι₂Fun y₂) ↔ G₂.Adj y₁ y₂
        dsimp only [ι₂Fun]
        by_cases h1 : y₁ ∈ X₂ <;> by_cases h2 : y₂ ∈ X₂
        · rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2)]
          change G₁.Adj (e.iso.symm ⟨y₁, h1⟩).1 (e.iso.symm ⟨y₂, h2⟩).1 ↔ G₂.Adj y₁ y₂
          exact e.iso.symm.map_adj_iff (v := ⟨y₁, h1⟩) (w := ⟨y₂, h2⟩)
        · rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_right_of_eq_false (eq_false h2)]
          change (∃ hx : (e.iso.symm ⟨y₁, h1⟩).1 ∈ X₁,
            G₂.Adj (e.iso ⟨(e.iso.symm ⟨y₁, h1⟩).1, hx⟩).1 y₂) ↔ G₂.Adj y₁ y₂
          constructor
          · rintro ⟨hx, had⟩
            have hsub : (⟨(e.iso.symm ⟨y₁, h1⟩).1, hx⟩ : X₁) = e.iso.symm ⟨y₁, h1⟩ := Subtype.ext rfl
            rw [hsub, e.iso.apply_symm_apply] at had
            exact had
          · intro had
            refine ⟨(e.iso.symm ⟨y₁, h1⟩).2, ?_⟩
            have hsub : (⟨(e.iso.symm ⟨y₁, h1⟩).1, (e.iso.symm ⟨y₁, h1⟩).2⟩ : X₁) =
                e.iso.symm ⟨y₁, h1⟩ := Subtype.ext rfl
            rw [hsub, e.iso.apply_symm_apply]
            exact had
        · rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_left_of_eq_true (eq_true h2)]
          change (∃ hx : (e.iso.symm ⟨y₂, h2⟩).1 ∈ X₁,
            G₂.Adj y₁ (e.iso ⟨(e.iso.symm ⟨y₂, h2⟩).1, hx⟩).1) ↔ G₂.Adj y₁ y₂
          constructor
          · rintro ⟨hx, had⟩
            have hsub : (⟨(e.iso.symm ⟨y₂, h2⟩).1, hx⟩ : X₁) = e.iso.symm ⟨y₂, h2⟩ := Subtype.ext rfl
            rw [hsub, e.iso.apply_symm_apply] at had
            exact had
          · intro had
            refine ⟨(e.iso.symm ⟨y₂, h2⟩).2, ?_⟩
            have hsub : (⟨(e.iso.symm ⟨y₂, h2⟩).1, (e.iso.symm ⟨y₂, h2⟩).2⟩ : X₁) =
                e.iso.symm ⟨y₂, h2⟩ := Subtype.ext rfl
            rw [hsub, e.iso.apply_symm_apply]
            exact had
        · rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2)] }
  have hroot : ∀ k : Fin n, ι₁ (a₁ k) = ι₂ (a₂ k) := by
    intro k
    change Sum.inl (a₁ k) = ι₂Fun (a₂ k)
    dsimp only [ι₂Fun]
    have hm : a₂ k ∈ X₂ := mem_Xinf_root G₂ a₂ k
    rw [dite_eq_left_of_eq_true (eq_true hm)]
    have heq : e.iso ⟨a₁ k, mem_Xinf_root G₁ a₁ k⟩ = ⟨a₂ k, hm⟩ := Subtype.ext (e.map_root k)
    rw [← heq, e.iso.symm_apply_apply]
  refine ⟨H, ι₁, ι₂, ?_, hroot⟩
  -- Prove `AvoidsFin C H`.
  intro F hFC ⟨f⟩
  obtain ⟨idx, hidx⟩ : ∃ idx : Fin C.length, C[idx] = F := by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hFC
    exact ⟨⟨i, hi⟩, rfl⟩
  subst hidx
  let L : Finset (Fin (C[idx]).n) :=
    @Finset.filter _ (fun u => ∃ x : V₁, f u = Sum.inl x ∧ x ∉ X₁)
      (fun _ => Classical.propDecidable _) Finset.univ
  let S : Finset (Fin (C[idx]).n) :=
    @Finset.filter _ (fun u => ∃ x : V₁, f u = Sum.inl x ∧ x ∈ X₁)
      (fun _ => Classical.propDecidable _) Finset.univ
  let R : Finset (Fin (C[idx]).n) :=
    @Finset.filter _ (fun u => ∃ y : { y : V₂ // y ∉ X₂ }, f u = Sum.inr y)
      (fun _ => Classical.propDecidable _) Finset.univ
  have hmemL : ∀ u, u ∈ L ↔ ∃ x : V₁, f u = Sum.inl x ∧ x ∉ X₁ := fun u => by simp [L]
  have hmemS : ∀ u, u ∈ S ↔ ∃ x : V₁, f u = Sum.inl x ∧ x ∈ X₁ := fun u => by simp [S]
  have hmemR : ∀ u, u ∈ R ↔ ∃ y : { y : V₂ // y ∉ X₂ }, f u = Sum.inr y := fun u => by simp [R]
  by_cases hR : R = ∅
  · -- Entire copy lies in `Sum.inl` (`V₁`), contradicting `hAv₁`.
    have hinl : ∀ u : Fin (C[idx]).n, ∃ x : V₁, f u = Sum.inl x := by
      intro u
      cases hf : f u with
      | inl x => exact ⟨x, rfl⟩
      | inr y =>
        have huR : u ∈ R := (hmemR u).mpr ⟨y, hf⟩
        rw [hR] at huR
        exact False.elim (Finset.notMem_empty _ huR)
    choose g hg using hinl
    have hg_inj : Function.Injective g := fun u v h =>
      f.injective (show f u = f v by rw [hg u, hg v, h])
    have hg_hom : ∀ u v, (C[idx]).toSimpleGraph.Adj u v → G₁.Adj (g u) (g v) := by
      intro u v had
      have hH : H.Adj (f u) (f v) := f.toHom.map_rel had
      rw [hg u, hg v] at hH
      exact hH
    exact hAv₁ C[idx] (List.getElem_mem idx.2) ⟨⟨⟨g, @hg_hom⟩, hg_inj⟩⟩
  · by_cases hL : L = ∅
    · -- Entire copy lies in `range ι₂`, contradicting `hAv₂`.
      have hin2 : ∀ u : Fin (C[idx]).n, ∃ y : V₂, ι₂ y = f u := by
        intro u
        cases hf : f u with
        | inl x =>
          have hxX₁ : x ∈ X₁ := by
            by_contra hxNot
            have huL : u ∈ L := (hmemL u).mpr ⟨x, hf, hxNot⟩
            rw [hL] at huL
            exact Finset.notMem_empty _ huL
          refine ⟨(e.iso ⟨x, hxX₁⟩).1, ?_⟩
          change ι₂Fun (e.iso ⟨x, hxX₁⟩).1 = Sum.inl x
          dsimp only [ι₂Fun]
          rw [dite_eq_left_of_eq_true (eq_true (e.iso ⟨x, hxX₁⟩).2), e.iso.symm_apply_apply]
        | inr y =>
          refine ⟨y.1, ?_⟩
          change ι₂Fun y.1 = Sum.inr y
          dsimp only [ι₂Fun]
          rw [dite_eq_right_of_eq_false (eq_false y.2)]
      choose g hg using hin2
      have hg_inj : Function.Injective g := fun u v h =>
        f.injective (show f u = f v by rw [← hg u, ← hg v, h])
      have hg_hom : ∀ u v, (C[idx]).toSimpleGraph.Adj u v → G₂.Adj (g u) (g v) := by
        intro u v had
        have hH : H.Adj (f u) (f v) := f.toHom.map_rel had
        rw [← hg u, ← hg v, ι₂.map_adj_iff] at hH
        exact hH
      exact hAv₂ C[idx] (List.getElem_mem idx.2) ⟨⟨⟨g, @hg_hom⟩, hg_inj⟩⟩
    · -- Both `L` and `R` are nonempty: form a valid `Split C`!
      have hLne : L.Nonempty := Finset.nonempty_iff_ne_empty.mpr hL
      have hRne : R.Nonempty := Finset.nonempty_iff_ne_empty.mpr hR
      have hdisjLS : Disjoint L S := by
        rw [Finset.disjoint_left]
        intro u huL huS
        rcases (hmemL u).mp huL with ⟨x₁, h1, hx1⟩
        rcases (hmemS u).mp huS with ⟨x₂, h2, hx2⟩
        have := Sum.inl.inj (h1.symm.trans h2)
        exact hx1 (this ▸ hx2)
      have hdisjLR : Disjoint L R := by
        rw [Finset.disjoint_left]
        intro u huL huR
        rcases (hmemL u).mp huL with ⟨_, h1, _⟩
        rcases (hmemR u).mp huR with ⟨_, h2⟩
        exact Sum.inl_ne_inr (h1.symm.trans h2)
      have hdisjSR : Disjoint S R := by
        rw [Finset.disjoint_left]
        intro u huS huR
        rcases (hmemS u).mp huS with ⟨_, h1, _⟩
        rcases (hmemR u).mp huR with ⟨_, h2⟩
        exact Sum.inl_ne_inr (h1.symm.trans h2)
      have hcov : L ∪ S ∪ R = Finset.univ := by
        ext u
        simp only [Finset.mem_union, Finset.mem_univ, iff_true]
        cases hf : f u with
        | inl x =>
          by_cases hx : x ∈ X₁
          · left; right; exact (hmemS u).mpr ⟨x, hf, hx⟩
          · left; left; exact (hmemL u).mpr ⟨x, hf, hx⟩
        | inr y => right; exact (hmemR u).mpr ⟨y, hf⟩
      have hnoLR : ∀ u ∈ L, ∀ v ∈ R, ¬ (C[idx]).toSimpleGraph.Adj u v := by
        intro u huL v huR had
        have hH : H.Adj (f u) (f v) := f.toHom.map_rel had
        rcases (hmemL u).mp huL with ⟨x, hfu, hxNot⟩
        rcases (hmemR v).mp huR with ⟨y, hfv⟩
        rw [hfu, hfv] at hH
        exact hxNot hH.1
      let σ : Split C := ⟨idx, L, S, R, hdisjLS, hdisjLR, hdisjSR, hcov, hLne, hRne, hnoLR⟩
      -- Extract root maps `r₁ : σ.S → X₁` and `r₂ : σ.S → X₂`.
      have hS_pre : ∀ u : σ.S, ∃ x : X₁, f u.1 = Sum.inl x.1 := fun u => by
        rcases (hmemS u.1).mp u.2 with ⟨x, hfu, hx⟩
        exact ⟨⟨x, hx⟩, hfu⟩
      choose r₁Inf hr₁Inf using hS_pre
      let r₁ : σ.S → V₁ := Subtype.val ∘ r₁Inf
      let r₂ : σ.S → V₂ := Subtype.val ∘ e.iso ∘ r₁Inf
      have hrm₁ : IsRootMap G₁ σ r₁ := by
        refine ⟨fun u v h => Subtype.ext (f.injective (show f u.1 = f v.1 by
          rw [hr₁Inf u, hr₁Inf v]; exact congrArg Sum.inl h)),
          fun u v had => ?_⟩
        have hH : H.Adj (f u.1) (f v.1) := f.toHom.map_rel had
        rw [hr₁Inf u, hr₁Inf v] at hH
        exact hH
      -- Build a `Q`-extension `g₂` of `r₂` in `G₂` from `f` on `R ∪ S`.
      have hRS_pre : ∀ u : ↑(σ.swap.L ∪ σ.swap.S), ∃ y : V₂, ι₂ y = f u.1 := by
        intro u
        rcases Finset.mem_union.mp u.2 with huR | huS
        · rcases (hmemR u.1).mp huR with ⟨y, hfu⟩
          refine ⟨y.1, ?_⟩
          change ι₂Fun y.1 = f u.1
          dsimp only [ι₂Fun]
          rw [dite_eq_right_of_eq_false (eq_false y.2)]
          exact hfu.symm
        · refine ⟨(e.iso (r₁Inf ⟨u.1, huS⟩)).1, ?_⟩
          change ι₂Fun (e.iso (r₁Inf ⟨u.1, huS⟩)).1 = f u.1
          dsimp only [ι₂Fun]
          rw [dite_eq_left_of_eq_true (eq_true (e.iso (r₁Inf ⟨u.1, huS⟩)).2), e.iso.symm_apply_apply]
          exact (hr₁Inf ⟨u.1, huS⟩).symm
      choose g₂ hg₂ using hRS_pre
      have hg₂_ext : IsPExt G₂ σ.swap r₂ g₂ := by
        refine ⟨fun u v h => Subtype.ext (f.injective (show f u.1 = f v.1 by
          rw [← hg₂ u, ← hg₂ v, h])),
          fun u => ?_, fun u v had => ?_⟩
        · apply ι₂.injective
          rw [hg₂, hr₁Inf u]
          change Sum.inl (r₁Inf u).1 = ι₂Fun (e.iso (r₁Inf u)).1
          dsimp only [ι₂Fun]
          rw [dite_eq_left_of_eq_true (eq_true (e.iso (r₁Inf u)).2), e.iso.symm_apply_apply]
        · have hH : H.Adj (f u.1) (f v.1) := f.toHom.map_rel had
          rw [← hg₂ u, ← hg₂ v, ι₂.map_adj_iff] at hH
          exact hH
      -- Since `hyperedges G₂ σ.swap r₂` is nonempty, `∅ ∉ rowTable G₂ σ.swap r₂`.
      have hne₂ : hyperedges G₂ σ.swap r₂ ≠ ∅ := by
        intro hemp
        have hmem : pExtEdge g₂ ∈ hyperedges G₂ σ.swap r₂ := ⟨g₂, hg₂_ext, rfl⟩
        rw [hemp] at hmem
        exact hmem
      have hnotEmp₂ : ∅ ∉ rowTable G₂ σ.swap r₂ := fun h =>
        hne₂ ((empty_mem_rowTable_iff G₂ σ.swap r₂).mp h)
      -- Pull back via `e.map_table` to get `∅ ∉ rowTable G₁ σ.swap r₁`, hence a `Q`-ext `g₁` in `G₁`.
      have hrm₁_swap : IsRootMap G₁ σ.swap r₁ := hrm₁
      have hnotEmp₁ : ∅ ∉ rowTable G₁ σ.swap r₁ := by
        intro hemp₁
        have h1 : (∅ : Finset (Xinf C G₁ a₁)).image Subtype.val ∈
            rowTable G₁ σ.swap (Subtype.val ∘ r₁Inf) := by
          rw [Finset.image_empty]; exact hemp₁
        have htab := (e.map_table σ.swap r₁Inf hrm₁_swap ∅).mp h1
        rw [Finset.image_empty, Finset.image_empty] at htab
        exact hnotEmp₂ htab
      have hne₁ : hyperedges G₁ σ.swap r₁ ≠ ∅ := by
        intro hemp
        exact hnotEmp₁ ((empty_mem_rowTable_iff G₁ σ.swap r₁).mpr hemp)
      have hex₁ : ∃ eQ, eQ ∈ hyperedges G₁ σ.swap r₁ :=
        Set.nonempty_iff_ne_empty.mpr hne₁
      rcases hex₁ with ⟨_, g₁, hg₁, rfl⟩
      -- By `qExt_isTransversal`, `pExtEdge g₁` is a transversal of `hyperedges G₁ σ r₁` of size `≤ |R|`.
      obtain ⟨hBtr, hBr⟩ := qExt_isTransversal hAv₁ hg₁
      obtain ⟨A, _, hAmin⟩ := exists_minTransversal_subset hBr hBtr
      have hA_tab : A ∈ rowTable G₁ σ r₁ := (mem_rowTable_iff G₁ σ r₁ A).mpr hAmin
      -- Because `X₁ = X_∞` is closed under row tables, `A ⊆ X₁`.
      have hA_sub : ∀ v ∈ A, v ∈ X₁ :=
        Xinf_closed_rowTable hrm₁ (fun u => (r₁Inf u).2) hA_tab
      -- On the other hand, `f` on `L ∪ S` gives a `P`-extension `f₁` of `r₁` in `G₁` avoiding `X₁`.
      have hLS_pre : ∀ u : ↑(σ.L ∪ σ.S), ∃ x : V₁, f u.1 = Sum.inl x := by
        intro u
        rcases Finset.mem_union.mp u.2 with huL | huS
        · rcases (hmemL u.1).mp huL with ⟨x, hfu, _⟩; exact ⟨x, hfu⟩
        · rcases (hmemS u.1).mp huS with ⟨x, hfu, _⟩; exact ⟨x, hfu⟩
      choose f₁ hf₁ using hLS_pre
      have hf₁_ext : IsPExt G₁ σ r₁ f₁ := by
        refine ⟨fun u v h => Subtype.ext (f.injective (show f u.1 = f v.1 by rw [hf₁ u, hf₁ v, h])),
          fun u => Sum.inl.inj ((hf₁ _).symm.trans (hr₁Inf u)),
          fun u v had => ?_⟩
        have hH : H.Adj (f u.1) (f v.1) := f.toHom.map_rel had
        rw [hf₁ u, hf₁ v] at hH
        exact hH
      -- `A` must hit `pExtEdge f₁`, contradicting `A ⊆ X₁` and `pExtEdge f₁ ∩ X₁ = ∅`!
      obtain ⟨v, hv⟩ := hAmin.2.1.2 (pExtEdge f₁) ⟨f₁, hf₁_ext, rfl⟩
      rw [Finset.mem_inter] at hv
      have hvX₁ : v ∈ X₁ := hA_sub v hv.1
      rcases Finset.mem_image.mp hv.2 with ⟨u, _, rfl⟩
      rcases (hmemL u.1).mp u.2 with ⟨x, hfu, hxNot⟩
      have hxeq : f₁ ⟨u.1, Finset.mem_union_left σ.S u.2⟩ = x :=
        Sum.inl.inj ((hf₁ _).symm.trans hfu)
      exact hxNot (hxeq ▸ hvX₁)

/-- **Lemma 2.4 (Converse)**:
If two stable `C`-free rooted graphs strongly embed into a common `C`-free graph preserving
their ordered roots, they realize the same branch in `profileTree C n`. -/
theorem lemma_2_4_converse {C : List FinGraph} {V₁ V₂ W : Type*}
    [DecidableEq V₁] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {H : SimpleGraph W}
    {n : ℕ} {a₁ : Fin n ↪ V₁} {a₂ : Fin n ↪ V₂}
    (hAv₁ : AvoidsFin C G₁) (hStab₁ : IsStable C G₁)
    (hAv₂ : AvoidsFin C G₂) (hStab₂ : IsStable C G₂)
    (hAvH : AvoidsFin C H)
    (κ₁ : G₁ ↪g H) (κ₂ : G₂ ↪g H)
    (hroot : ∀ k : Fin n, κ₁ (a₁ k) = κ₂ (a₂ k)) :
    branchOfGraph C G₁ a₁ hAv₁ hStab₁ = branchOfGraph C G₂ a₂ hAv₂ hStab₂ := by
  letI : DecidableEq W := Classical.decEq W
  apply Subtype.ext
  funext d
  change profileNodeOfStable C G₁ a₁ hAv₁ hStab₁ d = profileNodeOfStable C G₂ a₂ hAv₂ hStab₂ d
  apply ProfileNode.eq_of_profileIso
  have haEq : a₁.trans κ₁.toEmbedding = a₂.trans κ₂.toEmbedding :=
    Function.Embedding.ext hroot
  have h1 := rawProfileOfGraph_iso_of_recordedRowsStable κ₁ hAvH
    (recordedRowsStable_of_isStable hStab₁ a₁ d)
    (defaultXdInj C G₁ a₁ d) (defaultXdInj C H (a₁.trans κ₁.toEmbedding) d)
  have h2 := rawProfileOfGraph_iso_of_recordedRowsStable κ₂ hAvH
    (recordedRowsStable_of_isStable hStab₂ a₂ d)
    (defaultXdInj C G₂ a₂ d) (defaultXdInj C H (a₂.trans κ₂.toEmbedding) d)
  have h12 := rawProfileOfGraph_iso_of_eq_root H haEq d
    (defaultXdInj C H (a₁.trans κ₁.toEmbedding) d)
    (defaultXdInj C H (a₂.trans κ₂.toEmbedding) d)
  exact (profileNodeOfStable_iso C G₁ a₁ hAv₁ hStab₁ d _).symm.trans
    (h1.trans (h12.trans (h2.symm.trans (profileNodeOfStable_iso C G₂ a₂ hAv₂ hStab₂ d _))))

end Lemma2_4

/-! ### Section 2: Proof of Theorem 1 (`theorem1_criterion`) -/

section Theorem1Proof

/-- Append one fresh vertex `v ∉ Set.range a` to an `n`-tuple embedding `a : Fin n ↪ V`. -/
private def snocEmb {V : Type*} {n : ℕ} (a : Fin n ↪ V) (v : V) (hv : v ∉ Set.range a) :
    Fin (n + 1) ↪ V where
  toFun := Fin.lastCases v a
  inj' := by
    intro i j
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · refine Fin.lastCases (fun _ => rfl) (fun j' h => ?_) j
      dsimp only at h
      rw [Fin.lastCases_last, Fin.lastCases_castSucc] at h
      exact False.elim (hv ⟨j', h.symm⟩)
    · refine Fin.lastCases (fun h => ?_) (fun j' h => ?_) j
      · dsimp only at h
        rw [Fin.lastCases_last, Fin.lastCases_castSucc] at h
        exact False.elim (hv ⟨i', h⟩)
      · dsimp only at h
        rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc] at h
        exact congrArg Fin.castSucc (a.injective h)

private lemma snocEmb_castSucc_apply {V : Type*} {n : ℕ} (a : Fin n ↪ V) (v : V)
    (hv : v ∉ Set.range a) (k : Fin n) :
    snocEmb a v hv k.castSucc = a k :=
  Fin.lastCases_castSucc (motive := fun _ => V) k

private lemma snocEmb_castSucc {V : Type*} {n : ℕ} (a : Fin n ↪ V) (v : V)
    (hv : v ∉ Set.range a) :
    Fin.castSuccEmb.trans (snocEmb a v hv) = a :=
  Function.Embedding.ext fun k => snocEmb_castSucc_apply a v hv k

private lemma snocEmb_last {V : Type*} {n : ℕ} (a : Fin n ↪ V) (v : V)
    (hv : v ∉ Set.range a) :
    snocEmb a v hv (Fin.last n) = v :=
  Fin.lastCases_last (motive := fun _ => V)

/-- Projection of an `(n + 1)`-branch to an `n`-branch by dropping the last root coordinate. -/
private noncomputable def dropLastBranch (C : List FinGraph) {n : ℕ}
    (β' : (profileTree C (n + 1)).Branch) : (profileTree C n).Branch :=
  have hex := branch_realized C (n + 1) β'
  let V := hex.choose
  let G := hex.choose_spec.choose_spec.choose
  let a' := hex.choose_spec.choose_spec.choose_spec.choose
  let hAv := hex.choose_spec.choose_spec.choose_spec.choose_spec.choose
  let hStab := hex.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
  letI := Classical.decEq V
  branchOfGraph C G (Fin.castSuccEmb.trans a') hAv hStab

private lemma dropLastBranch_eq {C : List FinGraph} {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} (hAv : AvoidsFin C G) (hStab : IsStable C G)
    {n : ℕ} (a' : Fin (n + 1) ↪ V) :
    dropLastBranch C (branchOfGraph C G a' hAv hStab) =
      branchOfGraph C G (Fin.castSuccEmb.trans a') hAv hStab := by
  unfold dropLastBranch
  dsimp only
  have hex := branch_realized C (n + 1) (branchOfGraph C G a' hAv hStab)
  let V₀ := hex.choose
  let G₀ := hex.choose_spec.choose_spec.choose
  let a₀' := hex.choose_spec.choose_spec.choose_spec.choose
  let hAv₀ := hex.choose_spec.choose_spec.choose_spec.choose_spec.choose
  let hStab₀ := hex.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
  have hbr₀ : @branchOfGraph C V₀ (Classical.decEq V₀) G₀ (n + 1) a₀' hAv₀ hStab₀ =
      branchOfGraph C G a' hAv hStab :=
    hex.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  letI := Classical.decEq V₀
  obtain ⟨H, ι₁, ι₂, hAvH, hroot⟩ := lemma_2_4_amalgamate hAv₀ hStab₀ hAv hStab hbr₀
  exact lemma_2_4_converse hAv₀ hStab₀ hAv hStab hAvH ι₁ ι₂ fun k => hroot k.castSucc

/-- Bundled countable stable `C`-free graph in `Type`. -/
private structure CountableStableCFree (C : List FinGraph) where
  V : Type
  cnt : Countable V
  G : SimpleGraph V
  av : AvoidsFin C G
  stab : @IsStable C V (Classical.decEq _) G

attribute [instance] CountableStableCFree.cnt

/-- One-point branch extension task on a vertex type `V`. -/
private structure ExtTask (C : List FinGraph) (V : Type) where
  n : ℕ
  a : Fin n ↪ V
  β' : (profileTree C (n + 1)).Branch

private lemma extTask_countable (C : List FinGraph) (V : Type) [Countable V]
    (hbrCnt : ∀ n, Countable ((profileTree C n).Branch)) :
    Countable (ExtTask C V) := by
  let φ : ExtTask C V → Σ n : ℕ, (Fin n → V) × (profileTree C (n + 1)).Branch :=
    fun t => ⟨t.n, t.a, t.β'⟩
  have hinj : Function.Injective φ := by
    intro t₁ t₂ h
    rcases t₁ with ⟨n₁, a₁, β₁⟩
    rcases t₂ with ⟨n₂, a₂, β₂⟩
    simp only [φ, Sigma.mk.inj_iff] at h
    rcases h with ⟨rfl, h2⟩
    rcases Prod.mk.inj (eq_of_heq h2) with ⟨ha, rfl⟩
    have : a₁ = a₂ := Function.Embedding.ext fun k => congrFun ha k
    subst this; rfl
  have : ∀ n, Countable ((Fin n → V) × (profileTree C (n + 1)).Branch) := fun n =>
    letI := hbrCnt (n + 1); inferInstance
  exact Function.Injective.countable hinj

/-- Helper for `processExtTask` in the matching-branch case. -/
private noncomputable def processExtTaskMatch {C : List FinGraph}
    (X : CountableStableCFree C) (t : ExtTask C X.V)
    (hmatch : letI := Classical.decEq X.V;
      dropLastBranch C t.β' = branchOfGraph C X.G t.a X.av X.stab) :
    Σ Y : CountableStableCFree C, X.G ↪g Y.G :=
  letI := Classical.decEq X.V
  have hreal := branch_realized C (t.n + 1) t.β'
  let Vβ := hreal.choose
  letI hcntβ : Countable Vβ := hreal.choose_spec.choose
  let Gβ := hreal.choose_spec.choose_spec.choose
  let aβ' := hreal.choose_spec.choose_spec.choose_spec.choose
  let hAvβ := hreal.choose_spec.choose_spec.choose_spec.choose_spec.choose
  let hStabβ := hreal.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
  letI := Classical.decEq Vβ
  have hbrβ : branchOfGraph C Gβ aβ' hAvβ hStabβ = t.β' :=
    hreal.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  have hbr_eq : branchOfGraph C X.G t.a X.av X.stab =
      branchOfGraph C Gβ (Fin.castSuccEmb.trans aβ') hAvβ hStabβ := by
    rw [← hmatch]
    exact (congrArg (dropLastBranch C) hbrβ.symm).trans (dropLastBranch_eq hAvβ hStabβ aβ')
  have hamalg := lemma_2_4_amalgamate X.av X.stab hAvβ hStabβ hbr_eq
  let H := hamalg.choose
  let ι₁ := hamalg.choose_spec.choose
  have hAvH := hamalg.choose_spec.choose_spec.choose_spec.1
  have hstabExt := exists_countable_stable_extension H hAvH
  let W := hstabExt.choose
  let hcntW := hstabExt.choose_spec.choose
  let GW := hstabExt.choose_spec.choose_spec.choose
  have hspW := hstabExt.choose_spec.choose_spec.choose_spec
  let κ := Classical.choice hspW.2.2
  ⟨⟨W, hcntW, GW, hspW.1, hspW.2.1⟩, κ.comp ι₁⟩

private lemma processExtTaskMatch_spec {C : List FinGraph}
    (X : CountableStableCFree C) (t : ExtTask C X.V)
    (hmatch : letI := Classical.decEq X.V;
      dropLastBranch C t.β' = branchOfGraph C X.G t.a X.av X.stab) :
    let res := processExtTaskMatch X t hmatch
    letI := Classical.decEq res.1.V
    ∃ (v : res.1.V) (hv : v ∉ Set.range (t.a.trans res.2.toEmbedding)),
      branchOfGraph C res.1.G (snocEmb (t.a.trans res.2.toEmbedding) v hv) res.1.av res.1.stab = t.β' := by
  letI := Classical.decEq X.V
  have hreal := branch_realized C (t.n + 1) t.β'
  let Vβ := hreal.choose
  letI hcntβ : Countable Vβ := hreal.choose_spec.choose
  let Gβ := hreal.choose_spec.choose_spec.choose
  let aβ' := hreal.choose_spec.choose_spec.choose_spec.choose
  let hAvβ := hreal.choose_spec.choose_spec.choose_spec.choose_spec.choose
  let hStabβ := hreal.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
  letI := Classical.decEq Vβ
  have hbrβ : branchOfGraph C Gβ aβ' hAvβ hStabβ = t.β' :=
    hreal.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  have hbr_eq : branchOfGraph C X.G t.a X.av X.stab =
      branchOfGraph C Gβ (Fin.castSuccEmb.trans aβ') hAvβ hStabβ := by
    rw [← hmatch]
    exact (congrArg (dropLastBranch C) hbrβ.symm).trans (dropLastBranch_eq hAvβ hStabβ aβ')
  have hamalg := lemma_2_4_amalgamate X.av X.stab hAvβ hStabβ hbr_eq
  let H := hamalg.choose
  let ι₁ := hamalg.choose_spec.choose
  let ι₂ := hamalg.choose_spec.choose_spec.choose
  have hAvH := hamalg.choose_spec.choose_spec.choose_spec.1
  have hrootH := hamalg.choose_spec.choose_spec.choose_spec.2
  have hstabExt := exists_countable_stable_extension H hAvH
  let W := hstabExt.choose
  let GW := hstabExt.choose_spec.choose_spec.choose
  have hspW := hstabExt.choose_spec.choose_spec.choose_spec
  let κ := Classical.choice hspW.2.2
  letI := Classical.decEq W
  let v : W := κ (ι₂ (aβ' (Fin.last t.n)))
  have hv : v ∉ Set.range (t.a.trans (κ.comp ι₁).toEmbedding) := by
    rintro ⟨k, hk⟩
    have h1 : κ (ι₁ (t.a k)) = κ (ι₂ (aβ' (Fin.last t.n))) := hk
    have h2 : ι₁ (t.a k) = ι₂ (aβ' (Fin.last t.n)) := κ.injective h1
    rw [hrootH k] at h2
    have h3 : aβ' k.castSucc = aβ' (Fin.last t.n) := ι₂.injective h2
    have h4 : k.castSucc = Fin.last t.n := aβ'.injective h3
    exact Fin.castSucc_ne_last k h4
  refine ⟨v, hv, ?_⟩
  refine (lemma_2_4_converse hspW.1 hspW.2.1 hAvβ hStabβ hspW.1
    SimpleGraph.Embedding.refl (κ.comp ι₂) ?_).trans hbrβ
  intro k
  refine Fin.lastCases ?_ ?_ k
  · change snocEmb (t.a.trans (κ.comp ι₁).toEmbedding) v hv (Fin.last t.n) = v
    exact snocEmb_last _ _ _
  · intro k'
    change snocEmb (t.a.trans (κ.comp ι₁).toEmbedding) v hv k'.castSucc = κ (ι₂ (aβ' k'.castSucc))
    rw [snocEmb_castSucc_apply]
    exact congrArg κ (hrootH k')

/-- Process a single one-point extension task on a countable stable `C`-free graph `X`:
if `t.β'` projects to the branch of `(X.G, t.a)`, amalgamate with a realization of `t.β'` and
stabilize; otherwise stay put. -/
private noncomputable def processExtTask {C : List FinGraph}
    (X : CountableStableCFree C) (t : ExtTask C X.V) :
    Σ Y : CountableStableCFree C, X.G ↪g Y.G :=
  letI := Classical.decEq X.V
  @dite _ (dropLastBranch C t.β' = branchOfGraph C X.G t.a X.av X.stab) (Classical.propDecidable _)
    (fun hmatch => processExtTaskMatch X t hmatch)
    (fun _ => ⟨X, SimpleGraph.Embedding.refl⟩)

private lemma processExtTask_spec {C : List FinGraph}
    (X : CountableStableCFree C) (t : ExtTask C X.V)
    (hmatch : letI := Classical.decEq X.V;
      dropLastBranch C t.β' = branchOfGraph C X.G t.a X.av X.stab) :
    let res := processExtTask X t
    letI := Classical.decEq res.1.V
    ∃ (v : res.1.V) (hv : v ∉ Set.range (t.a.trans res.2.toEmbedding)),
      branchOfGraph C res.1.G (snocEmb (t.a.trans res.2.toEmbedding) v hv) res.1.av res.1.stab = t.β' := by
  have heq : processExtTask X t = processExtTaskMatch X t hmatch :=
    dite_eq_left_of_eq_true (eq_true hmatch)
  suffices h : ∀ res : (Σ Y : CountableStableCFree C, X.G ↪g Y.G),
      res = processExtTaskMatch X t hmatch →
      letI := Classical.decEq res.1.V
      ∃ (v : res.1.V) (hv : v ∉ Set.range (t.a.trans res.2.toEmbedding)),
        branchOfGraph C res.1.G (snocEmb (t.a.trans res.2.toEmbedding) v hv) res.1.av res.1.stab = t.β' from
    h (processExtTask X t) heq
  rintro _ rfl
  exact processExtTaskMatch_spec X t hmatch

private noncomputable def extRoundApply {C : List FinGraph}
    (X : CountableStableCFree C)
    (prev : Σ Y : CountableStableCFree C, X.G ↪g Y.G) (opt : Option (ExtTask C X.V)) :
    Σ (nxt : Σ Y : CountableStableCFree C, X.G ↪g Y.G),
      { e : prev.1.G ↪g nxt.1.G // ∀ x : X.V, e (prev.2 x) = nxt.2 x } :=
  match opt with
  | none => ⟨prev, ⟨SimpleGraph.Embedding.refl, fun _ => rfl⟩⟩
  | some t =>
    let t' : ExtTask C prev.1.V := ⟨t.n, t.a.trans prev.2.toEmbedding, t.β'⟩
    let res := processExtTask prev.1 t'
    ⟨⟨res.1, res.2.comp prev.2⟩, ⟨res.2, fun _ => rfl⟩⟩

private noncomputable def extRoundStage {C : List FinGraph}
    (hbrCnt : ∀ n, Countable ((profileTree C n).Branch))
    (X : CountableStableCFree C) :
    ℕ → Σ Y : CountableStableCFree C, X.G ↪g Y.G
  | 0 => ⟨X, SimpleGraph.Embedding.refl⟩
  | k + 1 =>
    letI := extTask_countable C X.V hbrCnt
    let enc := Encodable.ofCountable (ExtTask C X.V)
    (extRoundApply X (extRoundStage hbrCnt X k) (enc.decode k)).1

private noncomputable def extRoundChain {C : List FinGraph}
    (hbrCnt : ∀ n, Countable ((profileTree C n).Branch))
    (X : CountableStableCFree C) : GraphChain where
  V k := (extRoundStage hbrCnt X k).1.V
  G k := (extRoundStage hbrCnt X k).1.G
  emb k :=
    letI := extTask_countable C X.V hbrCnt
    let enc := Encodable.ofCountable (ExtTask C X.V)
    (extRoundApply X (extRoundStage hbrCnt X k) (enc.decode k)).2.1

private lemma extRoundChain_lift0 {C : List FinGraph}
    (hbrCnt : ∀ n, Countable ((profileTree C n).Branch))
    (X : CountableStableCFree C) (k : ℕ) (x : X.V) :
    (extRoundChain hbrCnt X).lift (Nat.zero_le k) x = (extRoundStage hbrCnt X k).2 x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hstep := GraphChain.lift_succ (extRoundChain hbrCnt X) (Nat.zero_le k) x
    rw [hstep, ih]
    letI := extTask_countable C X.V hbrCnt
    let enc := Encodable.ofCountable (ExtTask C X.V)
    exact (extRoundApply X (extRoundStage hbrCnt X k) (enc.decode k)).2.2 x

/-- One full extension round processing all countably many one-point tasks on `X`. -/
private noncomputable def extRound {C : List FinGraph}
    (hbrCnt : ∀ n, Countable ((profileTree C n).Branch))
    (X : CountableStableCFree C) :
    Σ Y : CountableStableCFree C, X.G ↪g Y.G :=
  let ch := extRoundChain hbrCnt X
  haveI : ∀ k, Countable (ch.V k) := fun k => (extRoundStage hbrCnt X k).1.cnt
  ⟨⟨ch.LimitV, inferInstance, ch.limitGraph,
    ch.avoidsFin_limit fun k => (extRoundStage hbrCnt X k).1.av,
    ch.isStable_limit (fun k => (extRoundStage hbrCnt X k).1.av)
      (fun k => (extRoundStage hbrCnt X k).1.stab)⟩,
   ch.toLimit 0⟩

private lemma extRound_realizes {C : List FinGraph}
    (hbrCnt : ∀ n, Countable ((profileTree C n).Branch))
    (X : CountableStableCFree C) (t : ExtTask C X.V)
    (hmatch : letI := Classical.decEq X.V;
      dropLastBranch C t.β' = branchOfGraph C X.G t.a X.av X.stab) :
    let res := extRound hbrCnt X
    letI := Classical.decEq res.1.V
    ∃ (v : res.1.V) (hv : v ∉ Set.range (t.a.trans res.2.toEmbedding)),
      branchOfGraph C res.1.G (snocEmb (t.a.trans res.2.toEmbedding) v hv) res.1.av res.1.stab = t.β' := by
  letI := extTask_countable C X.V hbrCnt
  let enc := Encodable.ofCountable (ExtTask C X.V)
  let ch := extRoundChain hbrCnt X
  let k := enc.encode t
  have hdec : enc.decode k = some t := enc.encodek t
  let prev := extRoundStage hbrCnt X k
  let t' : ExtTask C prev.1.V := ⟨t.n, t.a.trans prev.2.toEmbedding, t.β'⟩
  let resk := processExtTask prev.1 t'
  have hmatch' : letI := Classical.decEq prev.1.V;
      dropLastBranch C t'.β' = branchOfGraph C prev.1.G t'.a prev.1.av prev.1.stab := by
    letI := Classical.decEq X.V
    letI := Classical.decEq prev.1.V
    rw [show t'.β' = t.β' from rfl, hmatch]
    exact lemma_2_4_converse X.av X.stab prev.1.av prev.1.stab prev.1.av
      prev.2 SimpleGraph.Embedding.refl (fun _ => rfl)
  obtain ⟨v₀, hv₀, hbr₀⟩ := processExtTask_spec prev.1 t' hmatch'
  have hstep_eq : extRoundStage hbrCnt X (k + 1) = ⟨resk.1, resk.2.comp prev.2⟩ := by
    change (extRoundApply X prev (enc.decode k)).1 = ⟨resk.1, resk.2.comp prev.2⟩
    rw [hdec]; rfl
  have hexEmb : ∃ embLim : resk.1.G ↪g ch.limitGraph,
      ∀ x : X.V, embLim (resk.2 (prev.2 x)) = ch.toLimit 0 x := by
    have hgen : ∀ (p : Σ Y : CountableStableCFree C, X.G ↪g Y.G)
        (toLim : p.1.G ↪g ch.limitGraph),
        (∀ x : X.V, toLim (p.2 x) = ch.toLimit 0 x) →
        p = ⟨resk.1, resk.2.comp prev.2⟩ →
        ∃ embLim : resk.1.G ↪g ch.limitGraph,
          ∀ x : X.V, embLim (resk.2 (prev.2 x)) = ch.toLimit 0 x := by
      rintro p toLim hcomm rfl
      exact ⟨toLim, hcomm⟩
    refine hgen (extRoundStage hbrCnt X (k + 1)) (ch.toLimit (k + 1)) (fun x => ?_) hstep_eq
    have hl := extRoundChain_lift0 hbrCnt X (k + 1) x
    have htl := ch.toLimit_comp_lift (Nat.zero_le (k + 1)) x
    exact (congrArg (ch.toLimit (k + 1)) hl.symm).trans htl
  rcases hexEmb with ⟨embLim, hemb_eq⟩
  letI := Classical.decEq ch.LimitV
  letI := Classical.decEq resk.1.V
  let v : ch.LimitV := embLim v₀
  have hv : v ∉ Set.range (t.a.trans (ch.toLimit 0).toEmbedding) := by
    rintro ⟨j, hj⟩
    have h1 : embLim (resk.2 (prev.2 (t.a j))) = embLim v₀ := by
      rw [hemb_eq (t.a j)]; exact hj
    exact hv₀ ⟨j, embLim.injective h1⟩
  refine ⟨v, hv, ?_⟩
  rw [← hbr₀]
  have hAvLim : AvoidsFin C ch.limitGraph := ch.avoidsFin_limit fun j => (extRoundStage hbrCnt X j).1.av
  have hStabLim : @IsStable C ch.LimitV (Classical.decEq _) ch.limitGraph :=
    ch.isStable_limit (fun j => (extRoundStage hbrCnt X j).1.av)
      (fun j => (extRoundStage hbrCnt X j).1.stab)
  refine lemma_2_4_converse hAvLim hStabLim resk.1.av resk.1.stab hAvLim
    SimpleGraph.Embedding.refl embLim ?_
  intro j
  refine Fin.lastCases ?_ ?_ j
  · change snocEmb (t.a.trans (ch.toLimit 0).toEmbedding) v hv (Fin.last t.n) =
      embLim (snocEmb (t'.a.trans resk.2.toEmbedding) v₀ hv₀ (Fin.last t.n))
    rw [snocEmb_last, snocEmb_last]
  · intro j'
    change snocEmb (t.a.trans (ch.toLimit 0).toEmbedding) v hv j'.castSucc =
      embLim (snocEmb (t'.a.trans resk.2.toEmbedding) v₀ hv₀ j'.castSucc)
    rw [snocEmb_castSucc_apply, snocEmb_castSucc_apply]
    exact (hemb_eq (t.a j')).symm

private noncomputable def extRounds {C : List FinGraph}
    (hbrCnt : ∀ n, Countable ((profileTree C n).Branch))
    (X₀ : CountableStableCFree C) : ℕ → CountableStableCFree C
  | 0 => X₀
  | r + 1 => (extRound hbrCnt (extRounds hbrCnt X₀ r)).1

/-- **Theorem 1 (Tree Criterion)**:
The class of countable `C`-free graphs has a strong universal member if and only if
`profileTree C 0` has exactly 1 node at every level and no `profileTree C n` contains
a binary subdivision of `2^{<ω}`. -/
theorem theorem1_criterion (C : List FinGraph) :
    HasStrongUniversal C ↔
      (∀ d : ℕ, Fintype.card ((profileTree C 0).Node d) = 1) ∧
      (∀ n : ℕ, ¬ (profileTree C n).HasBinarySubdivision) := by
  constructor
  · -- Forward direction: strong universal graph implies both conditions.
    rintro ⟨U_V, U, hcntU, hAvU, hunivU⟩
    obtain ⟨W, hcntW, H, hAvH, hStabH, ⟨ιU⟩⟩ := exists_countable_stable_extension U hAvU
    letI := Classical.decEq W
    have hunivH : ∀ (V : Type) [Countable V] (G : SimpleGraph V),
        AvoidsFin C G → Nonempty (G ↪g H) := fun V _ G hAvG =>
      let ⟨e⟩ := hunivU V G hAvG
      ⟨ιU.comp e⟩
    have hInjMap : ∀ n : ℕ, ∃ φ : (profileTree C n).Branch → (Fin n → W), Function.Injective φ := by
      intro n
      let realV (β : (profileTree C n).Branch) := (branch_realized C n β).choose
      letI realCnt (β : (profileTree C n).Branch) : Countable (realV β) :=
        (branch_realized C n β).choose_spec.choose
      let realG (β : (profileTree C n).Branch) := (branch_realized C n β).choose_spec.choose_spec.choose
      let realA (β : (profileTree C n).Branch) :=
        (branch_realized C n β).choose_spec.choose_spec.choose_spec.choose
      let realAv (β : (profileTree C n).Branch) :=
        (branch_realized C n β).choose_spec.choose_spec.choose_spec.choose_spec.choose
      let realStab (β : (profileTree C n).Branch) :=
        (branch_realized C n β).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
      have hrealBr : ∀ β, @branchOfGraph C (realV β) (Classical.decEq _) (realG β) n
          (realA β) (realAv β) (realStab β) = β :=
        fun β => (branch_realized C n β).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
      let emb (β : (profileTree C n).Branch) : realG β ↪g H :=
        Classical.choice (hunivH (realV β) (realG β) (realAv β))
      refine ⟨fun β => fun k => emb β (realA β k), ?_⟩
      intro β₁ β₂ heq
      rw [← hrealBr β₁, ← hrealBr β₂]
      letI := Classical.decEq (realV β₁)
      letI := Classical.decEq (realV β₂)
      exact lemma_2_4_converse (realAv β₁) (realStab β₁) (realAv β₂) (realStab β₂) hAvH
        (emb β₁) (emb β₂) (fun k => congrFun heq k)
    constructor
    · -- Condition 1: `T_0` has card 1 at every level `d`.
      intro d
      obtain ⟨φ₀, hφ₀⟩ := hInjMap 0
      have hsub : Subsingleton ((profileTree C 0).Branch) :=
        ⟨fun β₁ β₂ => hφ₀ (funext fun k => Fin.elim0 k)⟩
      have hsubNode : Subsingleton ((profileTree C 0).Node d) := by
        refine ⟨fun x₁ x₂ => ?_⟩
        obtain ⟨V₁, _, G₁, a₁, hAv₁, hStab₁, hx₁⟩ := profileNode_realized C 0 d x₁
        obtain ⟨V₂, _, G₂, a₂, hAv₂, hStab₂, hx₂⟩ := profileNode_realized C 0 d x₂
        letI := Classical.decEq V₁
        letI := Classical.decEq V₂
        have hbrEq : branchOfGraph C G₁ a₁ hAv₁ hStab₁ = branchOfGraph C G₂ a₂ hAv₂ hStab₂ :=
          hsub.elim _ _
        rw [← hx₁, ← hx₂]
        exact congrFun (congrArg Subtype.val hbrEq) d
      have hneNode : Nonempty ((profileTree C 0).Node d) :=
        ⟨profileNodeOfStable C H Function.Embedding.ofIsEmpty hAvH hStabH d⟩
      exact Fintype.card_eq_one_iff.mpr ⟨Classical.choice hneNode, fun y => hsubNode.elim y _⟩
    · -- Condition 2: no `T_n` has a binary subdivision.
      intro n
      haveI : ∀ d, Countable ((profileTree C n).Node d) := fun _ => inferInstance
      rw [← LeveledTree.not_countable_branches_iff_hasBinarySubdivision (profileTree C n)]
      push Not
      obtain ⟨φ, hφ⟩ := hInjMap n
      exact Function.Injective.countable hφ
  · -- Reverse direction: build countable stable saturated universal graph `U`.
    rintro ⟨h0, hno⟩
    have hbrCnt : ∀ n, Countable ((profileTree C n).Branch) := fun n => by
      haveI : ∀ d, Countable ((profileTree C n).Node d) := fun _ => inferInstance
      by_contra hunc
      exact hno n ((LeveledTree.not_countable_branches_iff_hasBinarySubdivision (profileTree C n)).mp hunc)
    -- Start from any countable stable `C`-free graph (obtained from the unique node at level 0 of `T_0`).
    have hne0 : Nonempty ((profileTree C 0).Node 0) :=
      Fintype.card_pos_iff.mp (by rw [h0 0]; exact Nat.zero_lt_one)
    obtain ⟨V₀, hcnt₀, G₀, _, hAv₀, hStab₀, _⟩ := profileNode_realized C 0 0 (Classical.choice hne0)
    let X₀ : CountableStableCFree C := ⟨V₀, hcnt₀, G₀, hAv₀, hStab₀⟩
    let ch : GraphChain :=
      { V := fun r => (extRounds hbrCnt X₀ r).V
        G := fun r => (extRounds hbrCnt X₀ r).G
        emb := fun r => (extRound hbrCnt (extRounds hbrCnt X₀ r)).2 }
    have : ∀ r, Countable (ch.V r) := fun r => (extRounds hbrCnt X₀ r).cnt
    have hAvU : AvoidsFin C ch.limitGraph := ch.avoidsFin_limit fun r => (extRounds hbrCnt X₀ r).av
    have hStabU : @IsStable C ch.LimitV (Classical.decEq _) ch.limitGraph :=
      ch.isStable_limit (fun r => (extRounds hbrCnt X₀ r).av) (fun r => (extRounds hbrCnt X₀ r).stab)
    -- Prove one-point branch extension property for `ch.limitGraph`.
    letI := Classical.decEq ch.LimitV
    have hOnePt : ∀ (n : ℕ) (b : Fin n ↪ ch.LimitV) (β' : (profileTree C (n + 1)).Branch),
        dropLastBranch C β' = branchOfGraph C ch.limitGraph b hAvU hStabU →
        ∃ (u : ch.LimitV) (hu : u ∉ Set.range b),
          branchOfGraph C ch.limitGraph (snocEmb b u hu) hAvU hStabU = β' := by
      intro n b β' hproj
      obtain ⟨r, hr⟩ := ch.exists_stage_of_finset (rootFinset b)
      have hpre : ∀ k : Fin n, ∃ x : ch.V r, ch.toLimit r x = b k := fun k =>
        hr (b k) (mem_rootFinset b k)
      choose b₀Fun hb₀ using hpre
      let b₀ : Fin n ↪ ch.V r :=
        ⟨b₀Fun, fun i j h => b.injective (by rw [← hb₀ i, ← hb₀ j, h])⟩
      have hb_eq : b₀.trans (ch.toLimit r).toEmbedding = b := Function.Embedding.ext hb₀
      let Xr := extRounds hbrCnt X₀ r
      letI := Classical.decEq Xr.V
      have hmatch : dropLastBranch C β' = branchOfGraph C Xr.G b₀ Xr.av Xr.stab := by
        rw [hproj]
        exact lemma_2_4_converse hAvU hStabU Xr.av Xr.stab hAvU
          SimpleGraph.Embedding.refl (ch.toLimit r) (fun k => (hb₀ k).symm)
      obtain ⟨v₁, hv₁, hbr₁⟩ := extRound_realizes hbrCnt Xr ⟨n, b₀, β'⟩ hmatch
      let u : ch.LimitV := ch.toLimit (r + 1) v₁
      have hu : u ∉ Set.range b := by
        rintro ⟨k, hk⟩
        have h1 : ch.toLimit (r + 1) (ch.emb r (b₀ k)) = ch.toLimit (r + 1) v₁ := by
          rw [ch.toLimit_comp_emb r (b₀ k)]
          exact (hb₀ k).trans hk
        exact hv₁ ⟨k, (ch.toLimit (r + 1)).injective h1⟩
      refine ⟨u, hu, ?_⟩
      dsimp only at hbr₁
      rw [← hbr₁]
      letI := Classical.decEq (extRound hbrCnt Xr).1.V
      refine lemma_2_4_converse hAvU hStabU (extRound hbrCnt Xr).1.av (extRound hbrCnt Xr).1.stab
        hAvU SimpleGraph.Embedding.refl (ch.toLimit (r + 1)) ?_
      intro k
      refine Fin.lastCases ?_ ?_ k
      · change snocEmb b u hu (Fin.last n) = ch.toLimit (r + 1) (snocEmb _ v₁ hv₁ (Fin.last n))
        rw [snocEmb_last, snocEmb_last]
      · intro k'
        change snocEmb b u hu k'.castSucc = ch.toLimit (r + 1) (snocEmb _ v₁ hv₁ k'.castSucc)
        rw [snocEmb_castSucc_apply, snocEmb_castSucc_apply]
        change b k' = ch.toLimit (r + 1) (ch.emb r (b₀ k'))
        rw [ch.toLimit_comp_emb r (b₀ k')]
        exact (hb₀ k').symm
    -- Now prove `ch.limitGraph` is strong universal!
    refine ⟨ch.LimitV, ch.limitGraph, inferInstance, hAvU, ?_⟩
    intro V _ G hAvG
    obtain ⟨V', hcntV', G', hAvG', hStabG', ⟨ι₀⟩⟩ := exists_countable_stable_extension G hAvG
    letI := Classical.decEq V'
    -- Enumerate `V'` via `Encodable.ofCountable` and build compatible partial maps by recursion.
    let encV := Encodable.ofCountable V'
    let State := Σ m : ℕ, { p : (Fin m ↪ V') × (Fin m ↪ ch.LimitV) //
      branchOfGraph C G' p.1 hAvG' hStabG' = branchOfGraph C ch.limitGraph p.2 hAvU hStabU }
    have h0Eq : branchOfGraph C G' (Function.Embedding.ofIsEmpty : Fin 0 ↪ V') hAvG' hStabG' =
        branchOfGraph C ch.limitGraph (Function.Embedding.ofIsEmpty : Fin 0 ↪ ch.LimitV) hAvU hStabU := by
      apply Subtype.ext
      funext d
      have hsub : Subsingleton ((profileTree C 0).Node d) :=
        Fintype.card_le_one_iff_subsingleton.mp (by rw [h0 d])
      exact hsub.elim _ _
    let stepAdd : State → V' → State := fun st v =>
      @dite _ (v ∈ Set.range st.2.1.1) (Classical.propDecidable _)
        (fun _ => st)
        (fun hv =>
          let a' := snocEmb st.2.1.1 v hv
          let β' := branchOfGraph C G' a' hAvG' hStabG'
          have hproj : dropLastBranch C β' = branchOfGraph C ch.limitGraph st.2.1.2 hAvU hStabU := by
            rw [dropLastBranch_eq, snocEmb_castSucc, st.2.2]
          have hex := hOnePt st.1 st.2.1.2 β' hproj
          let u := hex.choose
          let hu := hex.choose_spec.choose
          have hbrU := hex.choose_spec.choose_spec
          ⟨st.1 + 1, ⟨(a', snocEmb st.2.1.2 u hu), hbrU.symm⟩⟩)
    have hstepAdd_ext : ∀ (st : State) (v : V') (i : Fin st.1),
        ∃ j : Fin (stepAdd st v).1,
          (stepAdd st v).2.1.1 j = st.2.1.1 i ∧ (stepAdd st v).2.1.2 j = st.2.1.2 i := by
      intro st v i
      by_cases hv : v ∈ Set.range st.2.1.1
      · have hEq : stepAdd st v = st := dite_eq_left_of_eq_true (eq_true hv)
        suffices ∀ s : State, s = st → ∃ j : Fin s.1, s.2.1.1 j = st.2.1.1 i ∧ s.2.1.2 j = st.2.1.2 i from
          this _ hEq
        rintro _ rfl; exact ⟨i, rfl, rfl⟩
      · let a' := snocEmb st.2.1.1 v hv
        let β' := branchOfGraph C G' a' hAvG' hStabG'
        have hproj : dropLastBranch C β' = branchOfGraph C ch.limitGraph st.2.1.2 hAvU hStabU := by
          rw [dropLastBranch_eq, snocEmb_castSucc, st.2.2]
        have hex := hOnePt st.1 st.2.1.2 β' hproj
        let target : State := ⟨st.1 + 1, ⟨(a', snocEmb st.2.1.2 hex.choose hex.choose_spec.choose),
          hex.choose_spec.choose_spec.symm⟩⟩
        have hEq : stepAdd st v = target := dite_eq_right_of_eq_false (eq_false hv)
        suffices ∀ s : State, s = target → ∃ j : Fin s.1, s.2.1.1 j = st.2.1.1 i ∧ s.2.1.2 j = st.2.1.2 i from
          this _ hEq
        rintro _ rfl
        exact ⟨i.castSucc, snocEmb_castSucc_apply st.2.1.1 v hv i,
          snocEmb_castSucc_apply st.2.1.2 hex.choose hex.choose_spec.choose i⟩
    have hstepAdd_cov : ∀ (st : State) (v : V'), v ∈ Set.range (stepAdd st v).2.1.1 := by
      intro st v
      by_cases hv : v ∈ Set.range st.2.1.1
      · have hEq : stepAdd st v = st := dite_eq_left_of_eq_true (eq_true hv)
        suffices ∀ s : State, s = st → v ∈ Set.range s.2.1.1 from this _ hEq
        rintro _ rfl; exact hv
      · let a' := snocEmb st.2.1.1 v hv
        let β' := branchOfGraph C G' a' hAvG' hStabG'
        have hproj : dropLastBranch C β' = branchOfGraph C ch.limitGraph st.2.1.2 hAvU hStabU := by
          rw [dropLastBranch_eq, snocEmb_castSucc, st.2.2]
        have hex := hOnePt st.1 st.2.1.2 β' hproj
        let target : State := ⟨st.1 + 1, ⟨(a', snocEmb st.2.1.2 hex.choose hex.choose_spec.choose),
          hex.choose_spec.choose_spec.symm⟩⟩
        have hEq : stepAdd st v = target := dite_eq_right_of_eq_false (eq_false hv)
        suffices ∀ s : State, s = target → v ∈ Set.range s.2.1.1 from this _ hEq
        rintro _ rfl
        exact ⟨Fin.last _, snocEmb_last st.2.1.1 v hv⟩
    let stepOpt : State → Option V' → State := fun st opt =>
      match opt with
      | none => st
      | some v => stepAdd st v
    let seq : ℕ → State :=
      Nat.rec ⟨0, ⟨(Function.Embedding.ofIsEmpty, Function.Embedding.ofIsEmpty), h0Eq⟩⟩
        (fun k st => stepOpt st (encV.decode k))
    have hseq_ext : ∀ k (i : Fin (seq k).1),
        ∃ j : Fin (seq (k + 1)).1,
          (seq (k + 1)).2.1.1 j = (seq k).2.1.1 i ∧
          (seq (k + 1)).2.1.2 j = (seq k).2.1.2 i := by
      intro k i
      have hgen : ∀ (opt : Option V'),
          ∃ j : Fin (stepOpt (seq k) opt).1,
            (stepOpt (seq k) opt).2.1.1 j = (seq k).2.1.1 i ∧
            (stepOpt (seq k) opt).2.1.2 j = (seq k).2.1.2 i := by
        intro opt
        cases opt with
        | none => exact ⟨i, rfl, rfl⟩
        | some v => exact hstepAdd_ext (seq k) v i
      exact hgen (encV.decode k)
    have hseq_mono : ∀ {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) (i : Fin (seq k₁).1),
        ∃ j : Fin (seq k₂).1,
          (seq k₂).2.1.1 j = (seq k₁).2.1.1 i ∧
          (seq k₂).2.1.2 j = (seq k₁).2.1.2 i := by
      intro k₁ k₂ h
      induction h with
      | refl => intro i; exact ⟨i, rfl, rfl⟩
      | @step m _ ih =>
        intro i
        obtain ⟨j, hj1, hj2⟩ := ih i
        obtain ⟨j', hj'1, hj'2⟩ := hseq_ext m j
        exact ⟨j', hj'1.trans hj1, hj'2.trans hj2⟩
    have hseq_cov : ∀ v : V', v ∈ Set.range (seq (encV.encode v + 1)).2.1.1 := by
      intro v
      have hEq : seq (encV.encode v + 1) = stepAdd (seq (encV.encode v)) v := by
        change stepOpt (seq (encV.encode v)) (encV.decode (encV.encode v)) = _
        rw [encV.encodek v]
      suffices ∀ s : State, s = stepAdd (seq (encV.encode v)) v → v ∈ Set.range s.2.1.1 from
        this _ hEq
      rintro _ rfl
      exact hstepAdd_cov (seq (encV.encode v)) v
    let fFun : V' → ch.LimitV := fun v => (seq (encV.encode v + 1)).2.1.2 (hseq_cov v).choose
    have hfFun_eq : ∀ (k : ℕ) (i : Fin (seq k).1),
        fFun ((seq k).2.1.1 i) = (seq k).2.1.2 i := by
      intro k i
      let v := (seq k).2.1.1 i
      let k₀ := encV.encode v + 1
      let i₀ := (hseq_cov v).choose
      have hi₀ : (seq k₀).2.1.1 i₀ = v := (hseq_cov v).choose_spec
      let K := max k k₀
      obtain ⟨j₁, hj₁1, hj₁2⟩ := hseq_mono (le_max_left k k₀) i
      obtain ⟨j₂, hj₂1, hj₂2⟩ := hseq_mono (le_max_right k k₀) i₀
      have hjEq : j₁ = j₂ := (seq K).2.1.1.injective (hj₁1.trans (hi₀.symm.trans hj₂1.symm))
      change (seq k₀).2.1.2 i₀ = (seq k).2.1.2 i
      rw [← hj₂2, ← hjEq, hj₁2]
    have hfFun_inj : Function.Injective fFun := by
      intro v₁ v₂ heq
      let K := max (encV.encode v₁ + 1) (encV.encode v₂ + 1)
      obtain ⟨j₁, hj₁1, _⟩ := hseq_mono (le_max_left (encV.encode v₁ + 1) (encV.encode v₂ + 1)) (hseq_cov v₁).choose
      obtain ⟨j₂, hj₂1, _⟩ := hseq_mono (le_max_right (encV.encode v₁ + 1) (encV.encode v₂ + 1)) (hseq_cov v₂).choose
      have hv₁ : (seq K).2.1.1 j₁ = v₁ := hj₁1.trans (hseq_cov v₁).choose_spec
      have hv₂ : (seq K).2.1.1 j₂ = v₂ := hj₂1.trans (hseq_cov v₂).choose_spec
      have hf₁ : fFun v₁ = (seq K).2.1.2 j₁ := hv₁ ▸ hfFun_eq K j₁
      have hf₂ : fFun v₂ = (seq K).2.1.2 j₂ := hv₂ ▸ hfFun_eq K j₂
      have hjEq : j₁ = j₂ := (seq K).2.1.2.injective (by rw [← hf₁, ← hf₂, heq])
      rw [← hv₁, ← hv₂, hjEq]
    have hfFun_adj : ∀ v₁ v₂ : V', ch.limitGraph.Adj (fFun v₁) (fFun v₂) ↔ G'.Adj v₁ v₂ := by
      intro v₁ v₂
      let K := max (encV.encode v₁ + 1) (encV.encode v₂ + 1)
      obtain ⟨j₁, hj₁1, _⟩ := hseq_mono (le_max_left (encV.encode v₁ + 1) (encV.encode v₂ + 1)) (hseq_cov v₁).choose
      obtain ⟨j₂, hj₂1, _⟩ := hseq_mono (le_max_right (encV.encode v₁ + 1) (encV.encode v₂ + 1)) (hseq_cov v₂).choose
      have hv₁ : (seq K).2.1.1 j₁ = v₁ := hj₁1.trans (hseq_cov v₁).choose_spec
      have hv₂ : (seq K).2.1.1 j₂ = v₂ := hj₂1.trans (hseq_cov v₂).choose_spec
      have hf₁ : fFun v₁ = (seq K).2.1.2 j₁ := hv₁ ▸ hfFun_eq K j₁
      have hf₂ : fFun v₂ = (seq K).2.1.2 j₂ := hv₂ ▸ hfFun_eq K j₂
      rw [hf₁, hf₂, ← hv₁, ← hv₂]
      -- Depth 0 profiles of `(G', (seq K).2.1.1)` and `(ch.limitGraph, (seq K).2.1.2)` are `ProfileIso`!
      have h0node : profileNodeOfStable C G' (seq K).2.1.1 hAvG' hStabG' 0 =
          profileNodeOfStable C ch.limitGraph (seq K).2.1.2 hAvU hStabU 0 :=
        congrFun (congrArg Subtype.val (seq K).2.2) 0
      have h0iso : ProfileIso
          (rawProfileOfGraph C G' (seq K).2.1.1 0 (defaultXdInj C G' (seq K).2.1.1 0))
          (rawProfileOfGraph C ch.limitGraph (seq K).2.1.2 0 (defaultXdInj C ch.limitGraph (seq K).2.1.2 0)) := by
        have h1 := profileNodeOfStable_iso C G' (seq K).2.1.1 hAvG' hStabG' 0
          (defaultXdInj C G' (seq K).2.1.1 0)
        have h2 := profileNodeOfStable_iso C ch.limitGraph (seq K).2.1.2 hAvU hStabU 0
          (defaultXdInj C ch.limitGraph (seq K).2.1.2 0)
        rw [h0node] at h1
        exact h1.trans h2.symm
      obtain ⟨φ, hφroot, _, hφadj, _⟩ := bijection_of_rawProfileOfGraph_iso h0iso
      have h1 := hφadj ⟨(seq K).2.1.1 j₁, mem_iterDelta_root G' _ 0 j₁⟩
                       ⟨(seq K).2.1.1 j₂, mem_iterDelta_root G' _ 0 j₂⟩
      rw [hφroot j₁, hφroot j₂] at h1
      exact h1.symm
    let embG' : G' ↪g ch.limitGraph := ⟨⟨fFun, hfFun_inj⟩, @hfFun_adj⟩
    exact ⟨embG'.comp ι₀⟩

end Theorem1Proof

end CFree
