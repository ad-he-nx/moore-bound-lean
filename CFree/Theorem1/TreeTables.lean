module
-- Adapted from Qiyuan (Alex) Gu’s CFree for Lean 4.35.0. See NOTICE.md and licenses/Apache-2.0.txt.

public import CFree.Theorem1.TreeComb

@[expose] public section


/-!
# Section 2.4 (effective form): concrete row tables, iterated Δ, stability, profile isomorphism
-/

namespace CFree

open SimpleGraph

section ComputableTree

/-! #### 3.4 Concrete row tables, iterated `Δ`, stability, validity, and profile isomorphism -/

def splitL (F : FinGraph) (col : List ℕ) : List ℕ :=
  (List.range F.n).filter fun u => col.getD u 3 == 0

def splitS (F : FinGraph) (col : List ℕ) : List ℕ :=
  (List.range F.n).filter fun u => col.getD u 3 == 1

def splitR (F : FinGraph) (col : List ℕ) : List ℕ :=
  (List.range F.n).filter fun u => col.getD u 3 == 2

def splitLS (F : FinGraph) (col : List ℕ) : List ℕ :=
  (List.range F.n).filter fun u => col.getD u 3 == 0 || col.getD u 3 == 1

lemma splitToRaw_graph {C : List FinGraph} (σ : Split C) :
    C.getD (splitToRaw σ).1 emptyFinGraph = σ.graph := by
  simp [splitToRaw, Split.graph, List.getD_eq_getElem?_getD, σ.idx.2]

lemma mem_splitL {C : List FinGraph} (σ : Split C) (u : ℕ) :
    u ∈ splitL σ.graph (splitToRaw σ).2 ↔ ∃ hu : u < σ.graph.n, (⟨u, hu⟩ : Fin σ.graph.n) ∈ σ.L := by
  simp only [splitL, splitToRaw, List.mem_filter, List.mem_range, beq_iff_eq,
    List.getD_eq_getElem?_getD]
  constructor
  · rintro ⟨hu, h0⟩
    have hu' : u < C[σ.idx].n := hu
    simp only [Split.graph, List.getElem?_ofFn, hu', ↓reduceDIte, Option.getD_some] at h0
    refine ⟨hu, ?_⟩
    by_contra hnot
    simp only [hnot, ↓reduceIte] at h0
    split_ifs at h0 <;> omega
  · rintro ⟨hu, hL⟩
    have hu' : u < C[σ.idx].n := hu
    refine ⟨hu, ?_⟩
    simp only [Split.graph, List.getElem?_ofFn, hu', ↓reduceDIte, Option.getD_some, hL, ↓reduceIte]

lemma mem_splitS {C : List FinGraph} (σ : Split C) (u : ℕ) :
    u ∈ splitS σ.graph (splitToRaw σ).2 ↔ ∃ hu : u < σ.graph.n, (⟨u, hu⟩ : Fin σ.graph.n) ∈ σ.S := by
  simp only [splitS, splitToRaw, List.mem_filter, List.mem_range, beq_iff_eq,
    List.getD_eq_getElem?_getD]
  constructor
  · rintro ⟨hu, h1⟩
    have hu' : u < C[σ.idx].n := hu
    simp only [Split.graph, List.getElem?_ofFn, hu', ↓reduceDIte, Option.getD_some] at h1
    refine ⟨hu, ?_⟩
    by_contra hnot
    split_ifs at h1 <;> omega
  · rintro ⟨hu, hS⟩
    have hu' : u < C[σ.idx].n := hu
    have hnotL : (⟨u, hu⟩ : Fin σ.graph.n) ∉ σ.L := Finset.disjoint_right.mp σ.disj_LS hS
    refine ⟨hu, ?_⟩
    simp only [Split.graph, List.getElem?_ofFn, hu', ↓reduceDIte, Option.getD_some,
      hnotL, hS, ↓reduceIte]

lemma mem_splitR {C : List FinGraph} (σ : Split C) (u : ℕ) :
    u ∈ splitR σ.graph (splitToRaw σ).2 ↔ ∃ hu : u < σ.graph.n, (⟨u, hu⟩ : Fin σ.graph.n) ∈ σ.R := by
  simp only [splitR, splitToRaw, List.mem_filter, List.mem_range, beq_iff_eq,
    List.getD_eq_getElem?_getD]
  constructor
  · rintro ⟨hu, h2⟩
    have hu' : u < C[σ.idx].n := hu
    simp only [Split.graph, List.getElem?_ofFn, hu', ↓reduceDIte, Option.getD_some] at h2
    refine ⟨hu, ?_⟩
    have hnotL : (⟨u, hu⟩ : Fin σ.graph.n) ∉ σ.L := by intro h; simp only [h, ↓reduceIte] at h2; omega
    have hnotS : (⟨u, hu⟩ : Fin σ.graph.n) ∉ σ.S := by intro h; simp only [hnotL, h, ↓reduceIte] at h2; omega
    have hcov := Finset.ext_iff.mp σ.cover ⟨u, hu⟩
    simp only [Finset.mem_union, Finset.mem_univ, iff_true] at hcov
    rcases hcov with (hL | hS) | hR
    · exact False.elim (hnotL hL)
    · exact False.elim (hnotS hS)
    · exact hR
  · rintro ⟨hu, hR⟩
    have hu' : u < C[σ.idx].n := hu
    have hnotL : (⟨u, hu⟩ : Fin σ.graph.n) ∉ σ.L := Finset.disjoint_right.mp σ.disj_LR hR
    have hnotS : (⟨u, hu⟩ : Fin σ.graph.n) ∉ σ.S := Finset.disjoint_right.mp σ.disj_SR hR
    refine ⟨hu, ?_⟩
    simp only [Split.graph, List.getElem?_ofFn, hu', ↓reduceDIte, Option.getD_some,
      hnotL, hnotS, ↓reduceIte]

lemma mem_splitLS {C : List FinGraph} (σ : Split C) (u : ℕ) :
    u ∈ splitLS σ.graph (splitToRaw σ).2 ↔
      ∃ hu : u < σ.graph.n, (⟨u, hu⟩ : Fin σ.graph.n) ∈ σ.L ∪ σ.S := by
  have h : splitLS σ.graph (splitToRaw σ).2 =
      (List.range σ.graph.n).filter fun u =>
        ((splitToRaw σ).2.getD u 3 == 0) || ((splitToRaw σ).2.getD u 3 == 1) := rfl
  rw [h, List.mem_filter, List.mem_range, Bool.or_eq_true]
  constructor
  · rintro ⟨hu, h0 | h1⟩
    · obtain ⟨_, hL⟩ := (mem_splitL σ u).mp (List.mem_filter.mpr ⟨List.mem_range.mpr hu, h0⟩)
      exact ⟨hu, Finset.mem_union_left _ hL⟩
    · obtain ⟨_, hS⟩ := (mem_splitS σ u).mp (List.mem_filter.mpr ⟨List.mem_range.mpr hu, h1⟩)
      exact ⟨hu, Finset.mem_union_right _ hS⟩
  · rintro ⟨hu, hLS⟩
    refine ⟨hu, ?_⟩
    rcases Finset.mem_union.mp hLS with hL | hS
    · left; exact (List.mem_filter.mp ((mem_splitL σ u).mpr ⟨hu, hL⟩)).2
    · right; exact (List.mem_filter.mp ((mem_splitS σ u).mpr ⟨hu, hS⟩)).2

lemma length_splitR {C : List FinGraph} (σ : Split C) :
    (splitR σ.graph (splitToRaw σ).2).length = σ.R.card := by
  have hnd : (splitR σ.graph (splitToRaw σ).2).Nodup :=
    (List.nodup_range).sublist List.filter_sublist
  rw [← List.toFinset_card_of_nodup hnd]
  refine Finset.card_bij
    (fun x hx => ⟨x, ((mem_splitR σ x).mp (List.mem_toFinset.mp hx)).1⟩)
    (fun x hx => ((mem_splitR σ x).mp (List.mem_toFinset.mp hx)).2)
    (fun _ _ _ _ h => congrArg Fin.val h)
    (fun u hu => ⟨u.1, List.mem_toFinset.mpr ((mem_splitR σ u.1).mpr ⟨u.2, hu⟩), Fin.ext rfl⟩)

def isRootMapB (F : FinGraph) (col : List ℕ) (G : FinGraph) (r : List ℕ) : Bool :=
  let S := splitS F col
  (r.length == S.length) &&
  isNodupNatB r &&
  r.all (fun v => decide (v < G.n)) &&
  S.all fun u => S.all fun v =>
    !adjB F u v || adjB G (evalTuple S r u) (evalTuple S r v)

def isPExtB (F : FinGraph) (col : List ℕ) (G : FinGraph) (r f : List ℕ) : Bool :=
  let S := splitS F col
  let LS := splitLS F col
  (f.length == LS.length) &&
  isNodupNatB f &&
  f.all (fun v => decide (v < G.n)) &&
  S.all (fun u => evalTuple LS f u == evalTuple S r u) &&
  LS.all fun u => LS.all fun v =>
    !adjB F u v || adjB G (evalTuple LS f u) (evalTuple LS f v)

def pExtEdgeB (F : FinGraph) (col f : List ℕ) : List ℕ :=
  (splitL F col).map (evalTuple (splitLS F col) f)

def hyperedgesB (F : FinGraph) (col : List ℕ) (G : FinGraph) (r : List ℕ) : List (List ℕ) :=
  ((allTuples (List.range G.n) (splitLS F col).length).filter (isPExtB F col G r)).map (pExtEdgeB F col)

def isTransversalB (E : List (List ℕ)) (r A : List ℕ) : Bool :=
  disjListB A r && E.all (fun e => hitsListB A e)

def isMinTransversalB (E : List (List ℕ)) (r : List ℕ) (rCard : ℕ) (A : List ℕ) : Bool :=
  decide (A.length ≤ rCard) &&
  isTransversalB E r A &&
  A.all fun v => !isTransversalB E r (A.filter fun x => !(x == v))

def rowTableB (F : FinGraph) (col : List ℕ) (G : FinGraph) (r : List ℕ) : List (List ℕ) :=
  let E := hyperedgesB F col G r
  let rCard := (splitR F col).length
  (allSublists (List.range G.n)).filter (isMinTransversalB E r rCard)

/-- Convert a root map `r : σ.S → Fin G.n` to a concrete tuple over `splitS`. -/
noncomputable def rootFnToList {C : List FinGraph} (σ : Split C) {G : FinGraph}
    (r : σ.S → Fin G.n) : List ℕ :=
  (splitS σ.graph (splitToRaw σ).2).map fun u =>
    @dite _ (∃ hu : u < σ.graph.n, (⟨u, hu⟩ : Fin σ.graph.n) ∈ σ.S) (Classical.propDecidable _)
      (fun h => (r ⟨⟨u, h.1⟩, h.2⟩).1) (fun _ => 0)

lemma rootFnToList_length {C : List FinGraph} (σ : Split C) {G : FinGraph}
    (r : σ.S → Fin G.n) :
    (rootFnToList σ r).length = (splitS σ.graph (splitToRaw σ).2).length := by
  simp [rootFnToList]

lemma evalTuple_rootFnToList {C : List FinGraph} (σ : Split C) {G : FinGraph}
    (r : σ.S → Fin G.n) (u : σ.S) :
    evalTuple (splitS σ.graph (splitToRaw σ).2) (rootFnToList σ r) u.1.1 = (r u).1 := by
  have hnd : (splitS σ.graph (splitToRaw σ).2).Nodup :=
    (List.nodup_range).sublist List.filter_sublist
  have hu : u.1.1 ∈ splitS σ.graph (splitToRaw σ).2 := (mem_splitS σ u.1.1).mpr ⟨u.1.2, u.2⟩
  rw [rootFnToList, evalTuple_map hnd _ hu]
  have hex : ∃ hu' : u.1.1 < σ.graph.n, (⟨u.1.1, hu'⟩ : Fin σ.graph.n) ∈ σ.S := ⟨u.1.2, u.2⟩
  rw [dite_eq_left_of_eq_true (eq_true hex)]

lemma mem_rootFnToList {C : List FinGraph} (σ : Split C) {G : FinGraph}
    (r : σ.S → Fin G.n) (x : ℕ) :
    x ∈ rootFnToList σ r ↔ ∃ u : σ.S, (r u).1 = x := by
  have hnd : (splitS σ.graph (splitToRaw σ).2).Nodup :=
    (List.nodup_range).sublist List.filter_sublist
  rw [mem_vals_iff_evalTuple hnd (rootFnToList_length σ r)]
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨huLt, huS⟩ := (mem_splitS σ u).mp hu
    exact ⟨⟨⟨u, huLt⟩, huS⟩, (evalTuple_rootFnToList σ r ⟨⟨u, huLt⟩, huS⟩).symm⟩
  · rintro ⟨u, rfl⟩
    exact ⟨u.1.1, (mem_splitS σ u.1.1).mpr ⟨u.1.2, u.2⟩, evalTuple_rootFnToList σ r u⟩

lemma exists_rootFn_of_tuple {C : List FinGraph} (σ : Split C) {G : FinGraph}
    {rL : List ℕ} (hlen : rL.length = (splitS σ.graph (splitToRaw σ).2).length)
    (hlt : ∀ v ∈ rL, v < G.n) :
    ∃ r : σ.S → Fin G.n, rootFnToList σ r = rL := by
  let S := splitS σ.graph (splitToRaw σ).2
  have hnd : S.Nodup := (List.nodup_range).sublist List.filter_sublist
  let r : σ.S → Fin G.n := fun u =>
    ⟨evalTuple S rL u.1.1, hlt _ (evalTuple_mem_vals hlen ((mem_splitS σ u.1.1).mpr ⟨u.1.2, u.2⟩))⟩
  refine ⟨r, ?_⟩
  apply List.ext_getElem (by rw [rootFnToList_length, hlen])
  intro i hi1 hi2
  have hiS : i < S.length := hlen ▸ hi2
  have huMem : S[i]'hiS ∈ S := List.getElem_mem hiS
  obtain ⟨huLt, huS⟩ := (mem_splitS σ (S[i]'hiS)).mp huMem
  have h1 : (rootFnToList σ r)[i]'hi1 = evalTuple S (rootFnToList σ r) (S[i]'hiS) := by
    simp only [evalTuple, idxOf_getElem_of_nodup hnd i hiS, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi1, Option.getD_some]
  have h2 : rL[i]'hi2 = evalTuple S rL (S[i]'hiS) := by
    simp only [evalTuple, idxOf_getElem_of_nodup hnd i hiS, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi2, Option.getD_some]
  rw [h1, h2]
  exact evalTuple_rootFnToList σ r ⟨⟨S[i]'hiS, huLt⟩, huS⟩

lemma isRootMapB_eq_true {C : List FinGraph} (σ : Split C) {G : FinGraph}
    (r : σ.S → Fin G.n) :
    isRootMapB σ.graph (splitToRaw σ).2 G (rootFnToList σ r) = true ↔
      IsRootMap G.toSimpleGraph σ r := by
  let S := splitS σ.graph (splitToRaw σ).2
  have hndS : S.Nodup := (List.nodup_range).sublist List.filter_sublist
  simp only [isRootMapB, Bool.and_eq_true, beq_iff_eq, isNodupNatB_eq_true, List.all_eq_true,
    decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨⟨⟨_, hnd⟩, _⟩, hadj⟩
    refine ⟨?_, ?_⟩
    · intro u v heq
      have hinj := (nodup_vals_iff_evalTuple_inj hndS (rootFnToList_length σ r)).mp hnd
      have hu := (mem_splitS σ u.1.1).mpr ⟨u.1.2, u.2⟩
      have hv := (mem_splitS σ v.1.1).mpr ⟨v.1.2, v.2⟩
      have heval : evalTuple S (rootFnToList σ r) u.1.1 = evalTuple S (rootFnToList σ r) v.1.1 := by
        rw [evalTuple_rootFnToList σ r u, evalTuple_rootFnToList σ r v, heq]
      exact Subtype.ext (Fin.ext (hinj _ hu _ hv heval))
    · intro u v hF
      have hu := (mem_splitS σ u.1.1).mpr ⟨u.1.2, u.2⟩
      have hv := (mem_splitS σ v.1.1).mpr ⟨v.1.2, v.2⟩
      rcases hadj u.1.1 hu v.1.1 hv with hfalse | hG
      · rw [(adjB_eq_true_of_fin σ.graph u.1 v.1).mpr hF] at hfalse
        exact nomatch hfalse
      · rw [evalTuple_rootFnToList σ r u, evalTuple_rootFnToList σ r v] at hG
        exact (adjB_eq_true_of_fin G (r u) (r v)).mp hG
  · intro ⟨hinj, hhom⟩
    refine ⟨⟨⟨rootFnToList_length σ r, ?_⟩, fun v hv => ?_⟩, fun u hu v hv => ?_⟩
    · rw [nodup_vals_iff_evalTuple_inj hndS (rootFnToList_length σ r)]
      intro u hu v hv heq
      obtain ⟨huLt, huS⟩ := (mem_splitS σ u).mp hu
      obtain ⟨hvLt, hvS⟩ := (mem_splitS σ v).mp hv
      rw [evalTuple_rootFnToList σ r ⟨⟨u, huLt⟩, huS⟩,
          evalTuple_rootFnToList σ r ⟨⟨v, hvLt⟩, hvS⟩] at heq
      exact congrArg (fun x : σ.S => x.1.1) (hinj (Fin.ext heq))
    · rcases (mem_rootFnToList σ r v).mp hv with ⟨u, rfl⟩; exact (r u).2
    · obtain ⟨huLt, huS⟩ := (mem_splitS σ u).mp hu
      obtain ⟨hvLt, hvS⟩ := (mem_splitS σ v).mp hv
      by_cases hF : σ.graph.toSimpleGraph.Adj ⟨u, huLt⟩ ⟨v, hvLt⟩
      · right
        rw [evalTuple_rootFnToList σ r ⟨⟨u, huLt⟩, huS⟩,
            evalTuple_rootFnToList σ r ⟨⟨v, hvLt⟩, hvS⟩]
        exact (adjB_eq_true_of_fin G _ _).mpr (hhom ⟨⟨u, huLt⟩, huS⟩ ⟨⟨v, hvLt⟩, hvS⟩ hF)
      · left
        cases hb : adjB σ.graph u v with
        | false => rfl
        | true => exact False.elim (hF ((adjB_eq_true_of_fin σ.graph ⟨u, huLt⟩ ⟨v, hvLt⟩).mp hb))

lemma hyperedgesB_spec {C : List FinGraph} (σ : Split C) {G : FinGraph}
    (r : σ.S → Fin G.n) :
    (∀ eL ∈ hyperedgesB σ.graph (splitToRaw σ).2 G (rootFnToList σ r),
      (∀ x ∈ eL, x < G.n) ∧ listToFinset G.n eL ∈ hyperedges G.toSimpleGraph σ r) ∧
    (∀ e ∈ hyperedges G.toSimpleGraph σ r,
      ∃ eL ∈ hyperedgesB σ.graph (splitToRaw σ).2 G (rootFnToList σ r),
        ∀ u : Fin G.n, u ∈ e ↔ u.1 ∈ eL) := by
  let S := splitS σ.graph (splitToRaw σ).2
  let LS := splitLS σ.graph (splitToRaw σ).2
  let L := splitL σ.graph (splitToRaw σ).2
  have hndLS : LS.Nodup := (List.nodup_range).sublist List.filter_sublist
  constructor
  · intro eL heL
    simp only [hyperedgesB, List.mem_map, List.mem_filter, mem_allTuples, List.mem_range] at heL
    rcases heL with ⟨fL, ⟨⟨hlen, hlt⟩, hpext⟩, rfl⟩
    simp only [isPExtB, Bool.and_eq_true, beq_iff_eq, isNodupNatB_eq_true, List.all_eq_true,
      decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at hpext
    rcases hpext with ⟨⟨⟨⟨_, hnd⟩, _⟩, hrest⟩, hhom⟩
    refine ⟨fun x hx => ?_, ?_⟩
    · rcases List.mem_map.mp hx with ⟨u, huL, rfl⟩
      obtain ⟨huLt, huLin⟩ := (mem_splitL σ u).mp huL
      exact hlt _ (evalTuple_mem_vals hlen ((mem_splitLS σ u).mpr ⟨huLt, Finset.mem_union_left _ huLin⟩))
    · let f : ↑(σ.L ∪ σ.S) → Fin G.n := fun u =>
        ⟨evalTuple LS fL u.1.1, hlt _ (evalTuple_mem_vals hlen ((mem_splitLS σ u.1.1).mpr ⟨u.1.2, u.2⟩))⟩
      have hf : IsPExt G.toSimpleGraph σ r f := by
        refine ⟨?_, ?_, ?_⟩
        · intro u v heq
          have hinj := (nodup_vals_iff_evalTuple_inj hndLS hlen).mp hnd
          have hu := (mem_splitLS σ u.1.1).mpr ⟨u.1.2, u.2⟩
          have hv := (mem_splitLS σ v.1.1).mpr ⟨v.1.2, v.2⟩
          exact Subtype.ext (Fin.ext (hinj _ hu _ hv (congrArg Fin.val heq)))
        · intro u
          have huS := (mem_splitS σ u.1.1).mpr ⟨u.1.2, u.2⟩
          apply Fin.ext
          have h1 := hrest u.1.1 huS
          rwa [evalTuple_rootFnToList σ r u] at h1
        · intro u v hF
          have hu := (mem_splitLS σ u.1.1).mpr ⟨u.1.2, u.2⟩
          have hv := (mem_splitLS σ v.1.1).mpr ⟨v.1.2, v.2⟩
          rcases hhom u.1.1 hu v.1.1 hv with hfalse | hG
          · rw [(adjB_eq_true_of_fin σ.graph u.1 v.1).mpr hF] at hfalse
            exact nomatch hfalse
          · exact (adjB_eq_true_of_fin G (f u) (f v)).mp hG
      refine ⟨f, hf, ?_⟩
      ext w
      simp only [mem_listToFinset, pExtEdge, pExtEdgeB, Finset.mem_image, Finset.mem_univ,
        true_and, List.mem_map]
      constructor
      · rintro ⟨u, huL, heq⟩
        obtain ⟨huLt, huLin⟩ := (mem_splitL σ u).mp huL
        exact ⟨⟨⟨u, huLt⟩, huLin⟩, Fin.ext heq⟩
      · rintro ⟨u, rfl⟩
        exact ⟨u.1.1, (mem_splitL σ u.1.1).mpr ⟨u.1.2, u.2⟩, rfl⟩
  · rintro e ⟨f, ⟨hinj, hrest, hhom⟩, rfl⟩
    let fL : List ℕ := LS.map fun u =>
      @dite _ (∃ hu : u < σ.graph.n, (⟨u, hu⟩ : Fin σ.graph.n) ∈ σ.L ∪ σ.S) (Classical.propDecidable _)
        (fun h => (f ⟨⟨u, h.1⟩, h.2⟩).1) (fun _ => 0)
    have hfL_eval : ∀ u : ↑(σ.L ∪ σ.S), evalTuple LS fL u.1.1 = (f u).1 := fun u => by
      rw [evalTuple_map hndLS _ ((mem_splitLS σ u.1.1).mpr ⟨u.1.2, u.2⟩)]
      have hex : ∃ hu : u.1.1 < σ.graph.n, (⟨u.1.1, hu⟩ : Fin σ.graph.n) ∈ σ.L ∪ σ.S := ⟨u.1.2, u.2⟩
      rw [dite_eq_left_of_eq_true (eq_true hex)]
    have hfL_len : fL.length = LS.length := by simp [fL]
    have hfL_mem : ∀ x ∈ fL, x < G.n := fun x hx => by
      rcases List.mem_map.mp hx with ⟨u, huLS, rfl⟩
      obtain ⟨huLt, huIn⟩ := (mem_splitLS σ u).mp huLS
      have hex : ∃ hu : u < σ.graph.n, (⟨u, hu⟩ : Fin σ.graph.n) ∈ σ.L ∪ σ.S := ⟨huLt, huIn⟩
      rw [dite_eq_left_of_eq_true (eq_true hex)]
      exact (f ⟨⟨u, huLt⟩, huIn⟩).2
    refine ⟨pExtEdgeB σ.graph (splitToRaw σ).2 fL, ?_, ?_⟩
    · simp only [hyperedgesB, List.mem_map, List.mem_filter, mem_allTuples, List.mem_range]
      refine ⟨fL, ⟨⟨hfL_len, hfL_mem⟩, ?_⟩, rfl⟩
      simp only [isPExtB, Bool.and_eq_true, beq_iff_eq, isNodupNatB_eq_true, List.all_eq_true,
        decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true']
      refine ⟨⟨⟨⟨hfL_len, ?_⟩, hfL_mem⟩, fun u huS => ?_⟩, fun u hu v hv => ?_⟩
      · rw [nodup_vals_iff_evalTuple_inj hndLS hfL_len]
        intro u hu v hv heq
        obtain ⟨huLt, huIn⟩ := (mem_splitLS σ u).mp hu
        obtain ⟨hvLt, hvIn⟩ := (mem_splitLS σ v).mp hv
        rw [hfL_eval ⟨⟨u, huLt⟩, huIn⟩, hfL_eval ⟨⟨v, hvLt⟩, hvIn⟩] at heq
        exact congrArg (fun x : ↑(σ.L ∪ σ.S) => x.1.1) (hinj (Fin.ext heq))
      · obtain ⟨huLt, huIn⟩ := (mem_splitS σ u).mp huS
        rw [hfL_eval ⟨⟨u, huLt⟩, Finset.mem_union_right _ huIn⟩,
            evalTuple_rootFnToList σ r ⟨⟨u, huLt⟩, huIn⟩, hrest ⟨⟨u, huLt⟩, huIn⟩]
      · obtain ⟨huLt, huIn⟩ := (mem_splitLS σ u).mp hu
        obtain ⟨hvLt, hvIn⟩ := (mem_splitLS σ v).mp hv
        by_cases hF : σ.graph.toSimpleGraph.Adj ⟨u, huLt⟩ ⟨v, hvLt⟩
        · right
          rw [hfL_eval ⟨⟨u, huLt⟩, huIn⟩, hfL_eval ⟨⟨v, hvLt⟩, hvIn⟩]
          exact (adjB_eq_true_of_fin G _ _).mpr (hhom ⟨⟨u, huLt⟩, huIn⟩ ⟨⟨v, hvLt⟩, hvIn⟩ hF)
        · left
          cases hb : adjB σ.graph u v with
          | false => rfl
          | true => exact False.elim (hF ((adjB_eq_true_of_fin σ.graph ⟨u, huLt⟩ ⟨v, hvLt⟩).mp hb))
    · intro w
      simp only [pExtEdge, pExtEdgeB, Finset.mem_image, Finset.mem_univ, true_and, List.mem_map]
      constructor
      · rintro ⟨u, rfl⟩
        exact ⟨u.1.1, (mem_splitL σ u.1.1).mpr ⟨u.1.2, u.2⟩,
          hfL_eval ⟨u.1, Finset.mem_union_left σ.S u.2⟩⟩
      · rintro ⟨u, huL, heq⟩
        obtain ⟨huLt, huIn⟩ := (mem_splitL σ u).mp huL
        refine ⟨⟨⟨u, huLt⟩, huIn⟩, Fin.ext ?_⟩
        rw [← hfL_eval ⟨⟨u, huLt⟩, Finset.mem_union_left σ.S huIn⟩]
        exact heq

lemma isTransversalB_eq_true {C : List FinGraph} (σ : Split C) {G : FinGraph}
    (r : σ.S → Fin G.n) {A : List ℕ} (hA : ∀ x ∈ A, x < G.n) :
    isTransversalB (hyperedgesB σ.graph (splitToRaw σ).2 G (rootFnToList σ r))
      (rootFnToList σ r) A = true ↔
      IsTransversal (hyperedges G.toSimpleGraph σ r) (rootImg r) (listToFinset G.n A) := by
  have hspec := hyperedgesB_spec σ r
  simp only [isTransversalB, IsTransversal, Bool.and_eq_true, disjListB_eq_true,
    List.all_eq_true, hitsListB_eq_true]
  constructor
  · rintro ⟨hdisj, hhit⟩
    refine ⟨?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro v hvA hvR
      rcases Finset.mem_image.mp hvR with ⟨u, _, rfl⟩
      exact hdisj (r u).1 ((mem_listToFinset G.n A _).mp hvA)
        ((mem_rootFnToList σ r _).mpr ⟨u, rfl⟩)
    · intro e he
      obtain ⟨eL, heL, hmem⟩ := hspec.2 e he
      obtain ⟨x, hxA, hxeL⟩ := hhit eL heL
      refine ⟨⟨x, hA x hxA⟩, Finset.mem_inter.mpr ⟨(mem_listToFinset G.n A _).mpr hxA,
        (hmem _).mpr hxeL⟩⟩
  · rintro ⟨hdisj, hhit⟩
    refine ⟨?_, ?_⟩
    · intro x hxA hxR
      rcases (mem_rootFnToList σ r x).mp hxR with ⟨u, rfl⟩
      exact Finset.disjoint_left.mp hdisj ((mem_listToFinset G.n A _).mpr hxA)
        (Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩)
    · intro eL heL
      obtain ⟨_, heMem⟩ := hspec.1 eL heL
      obtain ⟨v, hv⟩ := hhit _ heMem
      rw [Finset.mem_inter] at hv
      exact ⟨v.1, (mem_listToFinset G.n A v).mp hv.1, (mem_listToFinset G.n eL v).mp hv.2⟩

lemma rowTableB_mem_iff {C : List FinGraph} (σ : Split C) {G : FinGraph}
    (r : σ.S → Fin G.n) (A : List ℕ) :
    A ∈ rowTableB σ.graph (splitToRaw σ).2 G (rootFnToList σ r) ↔
      List.Sublist A (List.range G.n) ∧ listToFinset G.n A ∈ rowTable G.toSimpleGraph σ r := by
  simp only [rowTableB, List.mem_filter, mem_allSublists, isMinTransversalB, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true', mem_rowTable_iff, IsMinTransversal,
    length_splitR]
  constructor
  · rintro ⟨hsub, ⟨⟨hlen, htr⟩, hmin⟩⟩
    have hAlt : ∀ x ∈ A, x < G.n := fun x hx => List.mem_range.mp (hsub.subset hx)
    refine ⟨hsub, (by rw [listToFinset_card_of_sublist hsub]; exact hlen),
      (isTransversalB_eq_true σ r hAlt).mp htr, ?_⟩
    intro B hBA hBtr
    obtain ⟨v, hvA, hvB⟩ := Finset.exists_of_ssubset hBA
    have hvIn : v.1 ∈ A := (mem_listToFinset G.n A v).mp hvA
    have hfiltLt : ∀ x ∈ A.filter (fun x => !(x == v.1)), x < G.n := fun x hx =>
      hAlt x (List.mem_filter.mp hx).1
    have hBsub : B ⊆ listToFinset G.n (A.filter fun x => !(x == v.1)) := by
      intro w hwB
      rw [mem_listToFinset, List.mem_filter]
      refine ⟨(mem_listToFinset G.n A w).mp (hBA.subset hwB), ?_⟩
      simp only [Bool.not_eq_true', beq_eq_false_iff_ne]
      intro heq; exact hvB (Fin.ext heq ▸ hwB)
    have hErTr : IsTransversal (hyperedges G.toSimpleGraph σ r) (rootImg r)
        (listToFinset G.n (A.filter fun x => !(x == v.1))) := by
      refine ⟨Disjoint.mono_left (fun w hw => (mem_listToFinset G.n A w).mpr
        (List.mem_filter.mp ((mem_listToFinset G.n _ w).mp hw)).1)
        ((isTransversalB_eq_true σ r hAlt).mp htr).1, fun e he => ?_⟩
      exact (hBtr.2 e he).mono (Finset.inter_subset_inter_right hBsub)
    have hf := hmin v.1 hvIn
    rw [(isTransversalB_eq_true σ r hfiltLt).mpr hErTr] at hf
    exact nomatch hf
  · rintro ⟨hsub, hcard, htr, hmin⟩
    have hAlt : ∀ x ∈ A, x < G.n := fun x hx => List.mem_range.mp (hsub.subset hx)
    refine ⟨hsub, ⟨⟨(by rw [← listToFinset_card_of_sublist hsub]; exact hcard),
      (isTransversalB_eq_true σ r hAlt).mpr htr⟩, ?_⟩⟩
    intro v hvA
    have hfiltLt : ∀ x ∈ A.filter (fun x => !(x == v)), x < G.n := fun x hx =>
      hAlt x (List.mem_filter.mp hx).1
    cases hb : isTransversalB (hyperedgesB σ.graph (splitToRaw σ).2 G (rootFnToList σ r))
        (rootFnToList σ r) (A.filter fun x => !(x == v)) with
    | false => rfl
    | true =>
      exfalso
      have hss : listToFinset G.n (A.filter fun x => !(x == v)) ⊂ listToFinset G.n A := by
        rw [Finset.ssubset_iff_of_subset (fun w hw =>
          (mem_listToFinset G.n A w).mpr (List.mem_filter.mp ((mem_listToFinset G.n _ w).mp hw)).1)]
        refine ⟨⟨v, hAlt v hvA⟩, (mem_listToFinset G.n A _).mpr hvA, ?_⟩
        simp [mem_listToFinset]
      exact hmin _ hss ((isTransversalB_eq_true σ r hfiltLt).mp hb)

lemma finsetToList_mem_rowTableB {C : List FinGraph} (σ : Split C) {G : FinGraph}
    (r : σ.S → Fin G.n) (T : Finset (Fin G.n)) :
    finsetToList G.n T ∈ rowTableB σ.graph (splitToRaw σ).2 G (rootFnToList σ r) ↔
      T ∈ rowTable G.toSimpleGraph σ r := by
  rw [rowTableB_mem_iff, listToFinset_finsetToList]
  exact ⟨fun h => h.2, fun h => ⟨finsetToList_sublist G.n T, h⟩⟩

def deltaStepB (C : List FinGraph) (G : FinGraph) (X : List ℕ) : List ℕ :=
  (List.range G.n).filter fun v =>
    memNatB v X ||
    (allSplitsB C).any fun s =>
      let F := C.getD s.1 emptyFinGraph
      (allTuples X (splitS F s.2).length).any fun r =>
        isRootMapB F s.2 G r && (rowTableB F s.2 G r).any (memNatB v)

def iterDeltaB (C : List FinGraph) (G : FinGraph) (n : ℕ) : ℕ → List ℕ
  | 0 => List.range n
  | i + 1 => deltaStepB C G (iterDeltaB C G n i)

lemma range_sublist_range {n m : ℕ} (h : n ≤ m) :
    List.Sublist (List.range n) (List.range m) := by
  have heq : m = n + (m - n) := (Nat.add_sub_of_le h).symm
  rw [heq, List.range_add]
  exact List.sublist_append_left _ _

lemma iterDeltaB_spec (C : List FinGraph) (G : FinGraph) {n : ℕ} (hn : n ≤ G.n) (i : ℕ) :
    List.Sublist (iterDeltaB C G n i) (List.range G.n) ∧
    ∀ v : ℕ, v ∈ iterDeltaB C G n i ↔
      ∃ hv : v < G.n, (⟨v, hv⟩ : Fin G.n) ∈ iterDelta C G.toSimpleGraph (rootFinset (Fin.castLEEmb hn)) i := by
  induction i with
  | zero =>
    refine ⟨range_sublist_range hn, fun v => ?_⟩
    simp only [iterDeltaB, iterDelta, rootFinset, List.mem_range, Finset.mem_image, Finset.mem_univ,
      true_and]
    constructor
    · intro hv
      exact ⟨lt_of_lt_of_le hv hn, ⟨v, hv⟩, Fin.ext rfl⟩
    · rintro ⟨_, k, hk⟩
      have : k.1 = v := congrArg Fin.val hk
      omega
  | succ i ih =>
    rcases ih with ⟨hsubI, hmemI⟩
    refine ⟨List.filter_sublist, fun v => ?_⟩
    simp only [iterDeltaB, deltaStepB, iterDelta, List.mem_filter, List.mem_range, Bool.or_eq_true,
      memNatB_eq_true, List.any_eq_true, Bool.and_eq_true]
    constructor
    · rintro ⟨hvLt, hvX | ⟨s, hs, rL, hrL, hrm, A, hA, hvA⟩⟩
      · obtain ⟨_, hX⟩ := (hmemI v).mp hvX
        exact ⟨hvLt, (mem_deltaStep_iff G.toSimpleGraph _ _).mpr (Or.inl hX)⟩
      · let σ : Split C := rawToSplit C s hs
        have hsEq : splitToRaw σ = s := congrArg Subtype.val ((rawSplitEquiv C).right_inv ⟨s, hs⟩)
        rw [← hsEq, splitToRaw_graph] at hrL hrm hA
        rw [mem_allTuples] at hrL
        have hrLt : ∀ x ∈ rL, x < G.n := fun x hx => List.mem_range.mp (hsubI.subset (hrL.2 x hx))
        obtain ⟨r, rfl⟩ := exists_rootFn_of_tuple σ hrL.1 hrLt
        have hrm' := (isRootMapB_eq_true σ r).mp hrm
        have hA' := (rowTableB_mem_iff σ r A).mp hA
        refine ⟨hvLt, (mem_deltaStep_iff G.toSimpleGraph _ _).mpr (Or.inr ⟨σ, r, hrm', ?_,
          listToFinset G.n A, hA'.2, (mem_listToFinset G.n A _).mpr hvA⟩)⟩
        intro u
        have hru : (r u).1 ∈ iterDeltaB C G n i := hrL.2 _ ((mem_rootFnToList σ r _).mpr ⟨u, rfl⟩)
        exact ((hmemI (r u).1).mp hru).2
    · rintro ⟨hvLt, hstep⟩
      refine ⟨hvLt, ?_⟩
      rcases (mem_deltaStep_iff G.toSimpleGraph _ _).mp hstep with hvX | ⟨σ, r, hrm, hrX, T, hT, hvT⟩
      · left; exact (hmemI v).mpr ⟨hvLt, hvX⟩
      · right
        refine ⟨splitToRaw σ, splitToRaw_mem C σ, rootFnToList σ r, ?_, ?_,
          finsetToList G.n T, ?_, (mem_finsetToList G.n T v).mpr ⟨hvLt, hvT⟩⟩
        · rw [splitToRaw_graph, mem_allTuples]
          refine ⟨rootFnToList_length σ r, fun x hx => ?_⟩
          rcases (mem_rootFnToList σ r x).mp hx with ⟨u, rfl⟩
          exact (hmemI (r u).1).mpr ⟨(r u).2, hrX u⟩
        · rw [splitToRaw_graph]
          exact (isRootMapB_eq_true σ r).mpr hrm
        · rw [splitToRaw_graph]
          exact (finsetToList_mem_rowTableB σ r T).mpr hT

def isExtOfB (G H : FinGraph) : Bool :=
  decide (G.n ≤ H.n) &&
  (List.range G.n).all fun u =>
    (List.range G.n).all fun v =>
      adjB H u v == adjB G u v

def rowStableCheckOneB (F : FinGraph) (col r : List ℕ) (tab : List (List ℕ))
    (H : FinGraph) : Bool :=
  tab.all (isTransversalB (hyperedgesB F col H r) r)

def rowStableCheckMB (C : List FinGraph) (G : FinGraph) (s : ℕ × List ℕ)
    (r : List ℕ) (m : ℕ) : Bool :=
  let F := C.getD s.1 emptyFinGraph
  let tab := rowTableB F s.2 G r
  (allFinGraphsEq (G.n + m)).all fun H =>
    !(isExtOfB G H && avoidsFinB C H) || rowStableCheckOneB F s.2 r tab H

def rowStableBoundedB (C : List FinGraph) (G : FinGraph) (s : ℕ × List ℕ) (r : List ℕ) : Bool :=
  (List.range (maxVerts C + 1)).all (rowStableCheckMB C G s r)

lemma rowStableBoundedB_eq_true {C : List FinGraph} (σ : Split C) {G : FinGraph}
    (r : σ.S → Fin G.n) :
    rowStableBoundedB C G (splitToRaw σ) (rootFnToList σ r) = true ↔
      RowStableBounded C G.toSimpleGraph σ r := by
  simp only [rowStableBoundedB, rowStableCheckMB, rowStableCheckOneB, splitToRaw_graph,
    List.all_eq_true, List.mem_range, mem_allFinGraphsEq, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, RowStableBounded]
  constructor
  · intro hall m hm H hExt hAvH T hT
    letI : DecidableRel H.Adj := Classical.decRel H.Adj
    let H' : FinGraph := FinGraph.ofSimpleGraph (H.comap finSumFinEquiv.symm)
    have hH'n : H'.n = G.n + m := rfl
    let hIso : H ≃g H'.toSimpleGraph :=
      { toEquiv := finSumFinEquiv
        map_rel_iff' := by
          intro x y
          change (FinGraph.ofSimpleGraph (H.comap finSumFinEquiv.symm)).toSimpleGraph.Adj
            (finSumFinEquiv x) (finSumFinEquiv y) ↔ H.Adj x y
          rw [FinGraph.toSimpleGraph_ofSimpleGraph]
          simp [SimpleGraph.comap] }
    have hIso_inl_val : ∀ u : Fin G.n, (hIso (Sum.inl u)).1 = u.1 := fun u => rfl
    have hExtB : isExtOfB G H' = true := by
      simp only [isExtOfB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
        beq_iff_eq]
      refine ⟨by omega, fun u hu v hv => ?_⟩
      have hu' : u < H'.n := by omega
      have hv' : v < H'.n := by omega
      have hiff : H'.toSimpleGraph.Adj ⟨u, hu'⟩ ⟨v, hv'⟩ ↔ G.toSimpleGraph.Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
        have h1 : (⟨u, hu'⟩ : Fin H'.n) = hIso (Sum.inl ⟨u, hu⟩) := Fin.ext rfl
        have h2 : (⟨v, hv'⟩ : Fin H'.n) = hIso (Sum.inl ⟨v, hv⟩) := Fin.ext rfl
        rw [h1, h2, hIso.map_adj_iff]
        exact hExt ⟨u, hu⟩ ⟨v, hv⟩
      rw [← adjB_eq_true_of_fin H' ⟨u, hu'⟩ ⟨v, hv'⟩, ← adjB_eq_true_of_fin G ⟨u, hu⟩ ⟨v, hv⟩] at hiff
      cases h1 : adjB H' u v <;> cases h2 : adjB G u v <;> simp_all
    have hAvB : avoidsFinB C H' = true :=
      (avoidsFinB_eq_true C H').mpr (avoidsFin_of_embedding hIso.symm.toEmbedding hAvH)
    rcases hall m (by omega) H' hH'n with hbad | htrAll
    · rcases hbad with h1 | h2
      · rw [hExtB] at h1; exact nomatch h1
      · rw [hAvB] at h2; exact nomatch h2
    · let r' : σ.S → Fin H'.n := fun u => hIso (Sum.inl (r u))
      have hrEq : rootFnToList σ r' = rootFnToList σ r := by
        simp only [rootFnToList]
        apply List.map_congr_left
        intro u hu
        obtain ⟨huLt, huS⟩ := (mem_splitS σ u).mp hu
        have hex : ∃ hu' : u < σ.graph.n, (⟨u, hu'⟩ : Fin σ.graph.n) ∈ σ.S := ⟨huLt, huS⟩
        rw [dite_eq_left_of_eq_true (eq_true hex), dite_eq_left_of_eq_true (eq_true hex)]
        exact hIso_inl_val _
      have hA_mem := (finsetToList_mem_rowTableB σ r T).mpr hT
      have htrB := htrAll (finsetToList G.n T) hA_mem
      have hAlt : ∀ x ∈ finsetToList G.n T, x < H'.n := fun x hx =>
        lt_of_lt_of_le (List.mem_range.mp ((finsetToList_sublist G.n T).subset hx))
          (Nat.le_trans (Nat.le_add_right G.n m) (le_of_eq hH'n.symm))
      rw [← hrEq] at htrB
      have htrH' := (isTransversalB_eq_true σ r' hAlt).mp htrB
      have hTimg : listToFinset H'.n (finsetToList G.n T) =
          (T.image Sum.inl).image hIso.toEmbedding := by
        ext x
        simp only [mem_listToFinset, mem_finsetToList, Finset.mem_image]
        constructor
        · rintro ⟨hxLt, hxT⟩
          exact ⟨Sum.inl ⟨x.1, hxLt⟩, ⟨⟨x.1, hxLt⟩, hxT, rfl⟩, Fin.ext (hIso_inl_val ⟨x.1, hxLt⟩)⟩
        · rintro ⟨_, ⟨y, hyT, rfl⟩, rfl⟩
          exact ⟨y.2, hyT⟩
      have hrComp : hIso.toEmbedding ∘ (Sum.inl ∘ r) = r' := rfl
      refine ⟨?_, ?_⟩
      · rw [Finset.disjoint_left]
        intro w hwA hwR
        have h1 : hIso w ∈ listToFinset H'.n (finsetToList G.n T) := by
          rw [hTimg]; exact Finset.mem_image_of_mem _ hwA
        have h2 : hIso w ∈ rootImg r' := by
          rcases Finset.mem_image.mp hwR with ⟨u, _, rfl⟩
          exact Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩
        exact Finset.disjoint_left.mp htrH'.1 h1 h2
      · intro e he
        have he' : e.image hIso.toEmbedding ∈ hyperedges H'.toSimpleGraph σ r' := by
          rw [← hrComp]; exact hyperedge_map_embedding hIso.toEmbedding he
        obtain ⟨z, hz⟩ := htrH'.2 _ he'
        rw [Finset.mem_inter, hTimg] at hz
        rcases Finset.mem_image.mp hz.1 with ⟨w₁, hw₁, hw₁eq⟩
        rcases Finset.mem_image.mp hz.2 with ⟨w₂, hw₂, hw₂eq⟩
        have hwEq : w₁ = w₂ := hIso.injective (hw₁eq.trans hw₂eq.symm)
        exact ⟨w₁, Finset.mem_inter.mpr ⟨hw₁, hwEq ▸ hw₂⟩⟩
  · intro hStab m hm H' hH'n
    by_cases hcond : isExtOfB G H' = true ∧ avoidsFinB C H' = true
    · right
      rcases hcond with ⟨hExtB, hAvB⟩
      have heqN : H'.n = G.n + m := hH'n
      let eH : Fin G.n ⊕ Fin m ≃ Fin H'.n :=
        finSumFinEquiv.trans (Fin.castOrderIso heqN.symm).toEquiv
      let H : SimpleGraph (Fin G.n ⊕ Fin m) := H'.toSimpleGraph.comap eH
      let hIso : H ≃g H'.toSimpleGraph := { toEquiv := eH, map_rel_iff' := Iff.rfl }
      have hExt : IsBoundedExt G.toSimpleGraph m H := by
        intro u v
        change H'.toSimpleGraph.Adj (eH (Sum.inl u)) (eH (Sum.inl v)) ↔ G.toSimpleGraph.Adj u v
        rw [← adjB_eq_true_of_fin H', ← adjB_eq_true_of_fin G]
        simp only [isExtOfB, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at hExtB
        have hval1 : (eH (Sum.inl u)).1 = u.1 := rfl
        have hval2 : (eH (Sum.inl v)).1 = v.1 := rfl
        rw [hval1, hval2, hExtB.2 u.1 u.2 v.1 v.2]
      have hAvH : AvoidsFin C H :=
        avoidsFin_of_embedding hIso.toEmbedding ((avoidsFinB_eq_true C H').mp hAvB)
      intro A hA
      obtain ⟨hsubA, hTmem⟩ := (rowTableB_mem_iff σ r A).mp hA
      have htrH := hStab m (Nat.lt_succ_iff.mp hm) H hExt hAvH (listToFinset G.n A) hTmem
      let r' : σ.S → Fin H'.n := fun u => eH (Sum.inl (r u))
      have hrEq : rootFnToList σ r' = rootFnToList σ r := by
        simp only [rootFnToList]
        apply List.map_congr_left
        intro u hu
        obtain ⟨huLt, huS⟩ := (mem_splitS σ u).mp hu
        have hex : ∃ hu' : u < σ.graph.n, (⟨u, hu'⟩ : Fin σ.graph.n) ∈ σ.S := ⟨huLt, huS⟩
        rw [dite_eq_left_of_eq_true (eq_true hex), dite_eq_left_of_eq_true (eq_true hex)]
        rfl
      have hAlt : ∀ x ∈ A, x < H'.n := fun x hx =>
        lt_of_lt_of_le (List.mem_range.mp (hsubA.subset hx)) (by omega)
      rw [← hrEq]
      refine (isTransversalB_eq_true σ r' hAlt).mpr ?_
      have hAimg : listToFinset H'.n A = ((listToFinset G.n A).image Sum.inl).image hIso.toEmbedding := by
        ext x
        simp only [mem_listToFinset, Finset.mem_image]
        constructor
        · intro hx
          have hxLt : x.1 < G.n := List.mem_range.mp (hsubA.subset hx)
          exact ⟨Sum.inl ⟨x.1, hxLt⟩, ⟨⟨x.1, hxLt⟩, hx, rfl⟩, Fin.ext rfl⟩
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
          exact hy
      have hrComp : hIso.symm.toEmbedding ∘ r' = Sum.inl ∘ r := funext fun u => hIso.symm_apply_apply _
      refine ⟨?_, ?_⟩
      · rw [hAimg, Finset.disjoint_left]
        intro z hzA hzR
        rcases Finset.mem_image.mp hzA with ⟨w, hw, rfl⟩
        rcases Finset.mem_image.mp hzR with ⟨u, _, hu⟩
        have hwEq : w = Sum.inl (r u) := hIso.injective hu.symm
        exact Finset.disjoint_left.mp htrH.1 hw (hwEq ▸ Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩)
      · intro e' he'
        have he : e'.image hIso.symm.toEmbedding ∈ hyperedges H σ (Sum.inl ∘ r) := by
          rw [← hrComp]; exact hyperedge_map_embedding hIso.symm.toEmbedding he'
        obtain ⟨w, hw⟩ := htrH.2 _ he
        rw [Finset.mem_inter] at hw
        rcases Finset.mem_image.mp hw.2 with ⟨z, hz, hzw⟩
        refine ⟨z, Finset.mem_inter.mpr ⟨?_, hz⟩⟩
        rw [hAimg]
        exact Finset.mem_image.mpr ⟨w, hw.1, by rw [← hzw]; exact hIso.apply_symm_apply z⟩
    · left
      by_cases h1 : isExtOfB G H' = true
      · right; exact Bool.eq_false_iff.mpr fun h2 => hcond ⟨h1, h2⟩
      · left; exact Bool.eq_false_iff.mpr h1

def recordedRowsStableB (C : List FinGraph) (n d : ℕ) (G : FinGraph) : Bool :=
  (List.range d).all fun i =>
    let Xi := iterDeltaB C G n i
    (allSplitsB C).all fun s =>
      let F := C.getD s.1 emptyFinGraph
      (allTuples Xi (splitS F s.2).length).all fun r =>
        !isRootMapB F s.2 G r || rowStableBoundedB C G s r

lemma recordedRowsStableB_eq_true (C : List FinGraph) {n d : ℕ} (G : FinGraph)
    (hn : n ≤ G.n) :
    recordedRowsStableB C n d G = true ↔
      RecordedRowsStable C G.toSimpleGraph (Fin.castLEEmb hn) d := by
  simp only [recordedRowsStableB, RecordedRowsStable, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · intro hall i σ r hrm hrX
    have hsp := iterDeltaB_spec C G hn i.1
    have hrMem : rootFnToList σ r ∈ allTuples (iterDeltaB C G n i.1) (splitS σ.graph (splitToRaw σ).2).length := by
      rw [mem_allTuples]
      refine ⟨rootFnToList_length σ r, fun x hx => ?_⟩
      rcases (mem_rootFnToList σ r x).mp hx with ⟨u, rfl⟩
      exact (hsp.2 (r u).1).mpr ⟨(r u).2, hrX u⟩
    have hstep := hall i.1 i.2 (splitToRaw σ) (splitToRaw_mem C σ) (rootFnToList σ r)
      (by rwa [splitToRaw_graph])
    rw [splitToRaw_graph] at hstep
    rcases hstep with hfalse | hstab
    · rw [(isRootMapB_eq_true σ r).mpr hrm] at hfalse
      exact nomatch hfalse
    · exact (rowStableBoundedB_eq_true σ r).mp hstab
  · intro hStab i hi s hs rL hrL
    let σ : Split C := rawToSplit C s hs
    have hsEq : splitToRaw σ = s := congrArg Subtype.val ((rawSplitEquiv C).right_inv ⟨s, hs⟩)
    rw [← hsEq, splitToRaw_graph] at hrL ⊢
    have hsp := iterDeltaB_spec C G hn i
    rw [mem_allTuples] at hrL
    have hrLt : ∀ x ∈ rL, x < G.n := fun x hx => List.mem_range.mp (hsp.1.subset (hrL.2 x hx))
    obtain ⟨r, rfl⟩ := exists_rootFn_of_tuple σ hrL.1 hrLt
    by_cases hrm : IsRootMap G.toSimpleGraph σ r
    · right
      have hrX : ∀ u : σ.S, r u ∈ iterDelta C G.toSimpleGraph (rootFinset (Fin.castLEEmb hn)) i :=
        fun u => ((hsp.2 (r u).1).mp (hrL.2 _ ((mem_rootFnToList σ r _).mpr ⟨u, rfl⟩))).2
      exact (rowStableBoundedB_eq_true σ r).mpr (hStab ⟨i, hi⟩ σ r hrm hrX)
    · left
      cases hb : isRootMapB σ.graph (splitToRaw σ).2 G (rootFnToList σ r) with
      | false => rfl
      | true => exact False.elim (hrm ((isRootMapB_eq_true σ r).mp hb))

def isValidWitnessB (C : List FinGraph) (n d : ℕ) (W : FinGraph) : Bool :=
  decide (n ≤ W.n) && decide (W.n ≤ MBound C n d) &&
  avoidsFinB C W && recordedRowsStableB C n d W

lemma isValidWitnessB_eq_true (C : List FinGraph) (n d : ℕ) (W : FinGraph) :
    isValidWitnessB C n d W = true ↔
      ∃ hn : n ≤ W.n, W.n ≤ MBound C n d ∧ AvoidsFin C W.toSimpleGraph ∧
        RecordedRowsStable C W.toSimpleGraph (Fin.castLEEmb hn) d := by
  simp only [isValidWitnessB, Bool.and_eq_true, decide_eq_true_eq, avoidsFinB_eq_true]
  constructor
  · rintro ⟨⟨⟨hn, hM⟩, hAv⟩, hRec⟩
    exact ⟨hn, hM, hAv, (recordedRowsStableB_eq_true C W hn).mp hRec⟩
  · rintro ⟨hn, hM, hAv, hRec⟩
    exact ⟨⟨⟨hn, hM⟩, hAv⟩, (recordedRowsStableB_eq_true C W hn).mpr hRec⟩

def mapEvalB (X₁ φ A : List ℕ) : List ℕ :=
  A.map (evalTuple X₁ φ)

def tableHitB (X₁ φ A : List ℕ) (t₂ : List (List ℕ)) : Bool :=
  t₂.any fun B => sameSetB (mapEvalB X₁ φ A) B

def tableMatchDirB (X₁ φ : List ℕ) (t₁ t₂ : List (List ℕ)) : Bool :=
  t₁.all fun A => tableHitB X₁ φ A t₂

def tableHitRevB (X₁ φ B : List ℕ) (t₁ : List (List ℕ)) : Bool :=
  t₁.any fun A => sameSetB (mapEvalB X₁ φ A) B

def tableMatchRevB (X₁ φ : List ℕ) (t₁ t₂ : List (List ℕ)) : Bool :=
  t₂.all fun B => tableHitRevB X₁ φ B t₁

def isoRowOkB (F : FinGraph) (col : List ℕ) (W₁ W₂ : FinGraph) (X₁ φ r : List ℕ) : Bool :=
  !isRootMapB F col W₁ r ||
  (let t₁ := rowTableB F col W₁ r
   let t₂ := rowTableB F col W₂ (mapEvalB X₁ φ r)
   tableMatchDirB X₁ φ t₁ t₂ && tableMatchRevB X₁ φ t₁ t₂)

def isoSplitOkB (C : List FinGraph) (W₁ W₂ : FinGraph) (X₁ φ X₁i : List ℕ)
    (s : ℕ × List ℕ) : Bool :=
  let F := C.getD s.1 emptyFinGraph
  (allTuples X₁i (splitS F s.2).length).all (isoRowOkB F s.2 W₁ W₂ X₁ φ)

def isoLevelOkB (C : List FinGraph) (n : ℕ) (W₁ W₂ : FinGraph) (X₁ φ : List ℕ) (i : ℕ) : Bool :=
  let X₁i := iterDeltaB C W₁ n i
  (allSplitsB C).all (isoSplitOkB C W₁ W₂ X₁ φ X₁i)

def isoSetLevelOkB (C : List FinGraph) (n : ℕ) (W₁ W₂ : FinGraph) (X₁ φ : List ℕ) (j : ℕ) : Bool :=
  let X₁j := iterDeltaB C W₁ n j
  let X₂j := iterDeltaB C W₂ n j
  X₁.all fun x => memNatB x X₁j == memNatB (evalTuple X₁ φ x) X₂j

def isoAdjRowOkB (W₁ W₂ : FinGraph) (X₁ φ : List ℕ) (x : ℕ) : Bool :=
  X₁.all fun y => adjB W₁ x y == adjB W₂ (evalTuple X₁ φ x) (evalTuple X₁ φ y)

def isProfileIsoMapB (C : List FinGraph) (n d : ℕ) (W₁ W₂ : FinGraph) (φ : List ℕ) : Bool :=
  let X₁ := iterDeltaB C W₁ n d
  let X₂ := iterDeltaB C W₂ n d
  (X₁.length == X₂.length) &&
  (φ.length == X₁.length) &&
  isNodupNatB φ &&
  subListB φ X₂ &&
  (List.range n).all (fun k => evalTuple X₁ φ k == k) &&
  (List.range (d + 1)).all (isoSetLevelOkB C n W₁ W₂ X₁ φ) &&
  X₁.all (isoAdjRowOkB W₁ W₂ X₁ φ) &&
  (List.range d).all (isoLevelOkB C n W₁ W₂ X₁ φ)

def sameProfileB (C : List FinGraph) (n d : ℕ) (W₁ W₂ : FinGraph) : Bool :=
  let X₁ := iterDeltaB C W₁ n d
  let X₂ := iterDeltaB C W₂ n d
  (allTuples X₂ X₁.length).any (isProfileIsoMapB C n d W₁ W₂)

lemma iterDeltaB_length_eq_card (C : List FinGraph) (W : FinGraph) {n : ℕ}
    (hn : n ≤ W.n) (d : ℕ) :
    (iterDeltaB C W n d).length =
      (iterDelta C W.toSimpleGraph (rootFinset (Fin.castLEEmb hn)) d).card := by
  have hsp := iterDeltaB_spec C W hn d
  have hnd : (iterDeltaB C W n d).Nodup := (List.nodup_range).sublist hsp.1
  rw [← List.toFinset_card_of_nodup hnd]
  refine Finset.card_bij
    (fun x hx => ⟨x, ((hsp.2 x).mp (List.mem_toFinset.mp hx)).1⟩)
    (fun x hx => ((hsp.2 x).mp (List.mem_toFinset.mp hx)).2)
    (fun _ _ _ _ h => congrArg Fin.val h)
    (fun u hu => ⟨u.1, List.mem_toFinset.mpr ((hsp.2 u.1).mpr ⟨u.2, hu⟩), Fin.ext rfl⟩)

lemma sameProfileB_eq_true (C : List FinGraph) {n d : ℕ} {W₁ W₂ : FinGraph}
    (hn₁ : n ≤ W₁.n) (hn₂ : n ≤ W₂.n) :
    sameProfileB C n d W₁ W₂ = true ↔
      ProfileIso
        (rawProfileOfGraph C W₁.toSimpleGraph (Fin.castLEEmb hn₁) d
          (defaultXdInj C W₁.toSimpleGraph (Fin.castLEEmb hn₁) d))
        (rawProfileOfGraph C W₂.toSimpleGraph (Fin.castLEEmb hn₂) d
          (defaultXdInj C W₂.toSimpleGraph (Fin.castLEEmb hn₂) d)) := by
  let a₁ : Fin n ↪ Fin W₁.n := Fin.castLEEmb hn₁
  let a₂ : Fin n ↪ Fin W₂.n := Fin.castLEEmb hn₂
  let X₁ := iterDeltaB C W₁ n d
  let X₂ := iterDeltaB C W₂ n d
  have hsp₁ := iterDeltaB_spec C W₁ hn₁ d
  have hsp₂ := iterDeltaB_spec C W₂ hn₂ d
  have hnd₁ : X₁.Nodup := (List.nodup_range).sublist hsp₁.1
  constructor
  · intro hsame
    simp only [sameProfileB, List.any_eq_true, mem_allTuples] at hsame
    rcases hsame with ⟨φ, ⟨hφlen, hφsub⟩, hiso⟩
    simp only [isProfileIsoMapB, isoSetLevelOkB, isoAdjRowOkB, isoLevelOkB, isoSplitOkB,
      isoRowOkB, tableMatchDirB, tableHitB, tableMatchRevB, tableHitRevB, mapEvalB,
      Bool.and_eq_true, beq_iff_eq, isNodupNatB_eq_true,
      subListB_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
      Bool.not_eq_true', List.any_eq_true, sameSetB_eq_true] at hiso
    rcases hiso with ⟨⟨⟨⟨⟨⟨⟨hXlen, _⟩, hφnd⟩, _⟩, hroot⟩, hsets⟩, hadj⟩, htabs⟩
    let toF : iterDelta C W₁.toSimpleGraph (rootFinset a₁) d →
              iterDelta C W₂.toSimpleGraph (rootFinset a₂) d := fun x =>
      have hxMem : x.1.1 ∈ X₁ := (hsp₁.2 x.1.1).mpr ⟨x.1.2, x.2⟩
      have hyMem : evalTuple X₁ φ x.1.1 ∈ X₂ := hφsub _ (evalTuple_mem_vals hφlen hxMem)
      ⟨⟨evalTuple X₁ φ x.1.1, ((hsp₂.2 _).mp hyMem).1⟩, ((hsp₂.2 _).mp hyMem).2⟩
    have htoF_inj : Function.Injective toF := by
      intro x y heq
      have hinj := (nodup_vals_iff_evalTuple_inj hnd₁ hφlen).mp hφnd
      have hval : evalTuple X₁ φ x.1.1 = evalTuple X₁ φ y.1.1 := congrArg (fun z => z.1.1) heq
      exact Subtype.ext (Fin.ext (hinj _ ((hsp₁.2 x.1.1).mpr ⟨x.1.2, x.2⟩)
        _ ((hsp₁.2 y.1.1).mpr ⟨y.1.2, y.2⟩) hval))
    have hcardEq : Fintype.card (iterDelta C W₁.toSimpleGraph (rootFinset a₁) d) =
        Fintype.card (iterDelta C W₂.toSimpleGraph (rootFinset a₂) d) := by
      rw [Fintype.card_coe, Fintype.card_coe, ← iterDeltaB_length_eq_card C W₁ hn₁ d,
          ← iterDeltaB_length_eq_card C W₂ hn₂ d]
      exact hXlen
    let ψ : iterDelta C W₁.toSimpleGraph (rootFinset a₁) d ≃
            iterDelta C W₂.toSimpleGraph (rootFinset a₂) d :=
      Equiv.ofBijective toF ((Fintype.bijective_iff_injective_and_card toF).mpr ⟨htoF_inj, hcardEq⟩)
    refine rawProfileOfGraph_iso_of_bijection _ _ ψ ?_ ?_ ?_ ?_
    · intro k
      apply Fin.ext
      exact hroot k.1 k.2
    · intro j x
      have hsp₁j := iterDeltaB_spec C W₁ hn₁ j.1
      have hsp₂j := iterDeltaB_spec C W₂ hn₂ j.1
      have hx₁ : x.1.1 ∈ X₁ := (hsp₁.2 x.1.1).mpr ⟨x.1.2, x.2⟩
      have hbool := hsets j.1 j.2 x.1.1 hx₁
      have hiff : x.1.1 ∈ iterDeltaB C W₁ n j.1 ↔ evalTuple X₁ φ x.1.1 ∈ iterDeltaB C W₂ n j.1 := by
        rw [← memNatB_eq_true, ← memNatB_eq_true, hbool]
      constructor
      · intro hx; exact ((hsp₂j.2 _).mp (hiff.mp ((hsp₁j.2 _).mpr ⟨x.1.2, hx⟩))).2
      · intro hy; exact ((hsp₁j.2 _).mp (hiff.mpr ((hsp₂j.2 _).mpr ⟨(ψ x).1.2, hy⟩))).2
    · intro x y
      have hx₁ : x.1.1 ∈ X₁ := (hsp₁.2 x.1.1).mpr ⟨x.1.2, x.2⟩
      have hy₁ : y.1.1 ∈ X₁ := (hsp₁.2 y.1.1).mpr ⟨y.1.2, y.2⟩
      have hbool := hadj x.1.1 hx₁ y.1.1 hy₁
      rw [← adjB_eq_true_of_fin W₁ x.1 y.1, ← adjB_eq_true_of_fin W₂ (ψ x).1 (ψ y).1]
      exact ⟨fun h => hbool ▸ h, fun h => hbool.symm ▸ h⟩
    · intro i σ r hrm hrX A
      have hsp₁i := iterDeltaB_spec C W₁ hn₁ i.1
      have hrL_mem : rootFnToList σ (Subtype.val ∘ r) ∈
          allTuples (iterDeltaB C W₁ n i.1) (splitS σ.graph (splitToRaw σ).2).length := by
        rw [mem_allTuples]
        refine ⟨rootFnToList_length σ _, fun x hx => ?_⟩
        rcases (mem_rootFnToList σ _ x).mp hx with ⟨u, rfl⟩
        exact (hsp₁i.2 (r u).1.1).mpr ⟨(r u).1.2, hrX u⟩
      have htab_step := htabs i.1 i.2 (splitToRaw σ) (splitToRaw_mem C σ)
        (rootFnToList σ (Subtype.val ∘ r)) (by rwa [splitToRaw_graph])
      rw [splitToRaw_graph] at htab_step
      rcases htab_step with hfalse | ⟨hdir1, hdir2⟩
      · rw [(isRootMapB_eq_true σ (Subtype.val ∘ r)).mpr hrm] at hfalse
        exact nomatch hfalse
      · have hrMapEq : (rootFnToList σ (Subtype.val ∘ r)).map (evalTuple X₁ φ) =
            rootFnToList σ (Subtype.val ∘ ψ ∘ r) := by
          simp only [rootFnToList, List.map_map]
          apply List.map_congr_left
          intro u hu
          obtain ⟨huLt, huS⟩ := (mem_splitS σ u).mp hu
          have hex : ∃ hu' : u < σ.graph.n, (⟨u, hu'⟩ : Fin σ.graph.n) ∈ σ.S := ⟨huLt, huS⟩
          simp only [Function.comp_apply, dite_eq_left_of_eq_true (eq_true hex)]
          rfl
        rw [hrMapEq] at hdir1 hdir2
        constructor
        · intro hA
          have hAL := (finsetToList_mem_rowTableB σ (Subtype.val ∘ r) (A.image Subtype.val)).mpr hA
          obtain ⟨BL, hBL, hsameAB⟩ := hdir1 _ hAL
          have hBmem := (rowTableB_mem_iff σ (Subtype.val ∘ ψ ∘ r) BL).mp hBL
          have hBeq : (A.image ψ).image Subtype.val = listToFinset W₂.n BL := by
            ext w
            rw [mem_listToFinset, ← hsameAB w.1, List.mem_map]
            simp only [Finset.mem_image]
            constructor
            · rintro ⟨_, ⟨x, hxA, rfl⟩, rfl⟩
              exact ⟨x.1.1, (mem_finsetToList W₁.n _ _).mpr ⟨x.1.2, Finset.mem_image_of_mem _ hxA⟩, rfl⟩
            · rintro ⟨v, hv, hvw⟩
              obtain ⟨hvLt, hvImg⟩ := (mem_finsetToList W₁.n _ v).mp hv
              rcases Finset.mem_image.mp hvImg with ⟨x, hxA, hxv⟩
              have hxEq : x.1.1 = v := congrArg Fin.val hxv
              exact ⟨ψ x, ⟨x, hxA, rfl⟩, Fin.ext (by simpa [ψ, toF, hxEq] using hvw)⟩
          rw [hBeq]; exact hBmem.2
        · intro hAψ
          have hBL := (finsetToList_mem_rowTableB σ (Subtype.val ∘ ψ ∘ r)
            ((A.image ψ).image Subtype.val)).mpr hAψ
          obtain ⟨AL, hAL, hsameAB⟩ := hdir2 _ hBL
          have hAmem := (rowTableB_mem_iff σ (Subtype.val ∘ r) AL).mp hAL
          have hAsubX₁ : ∀ v ∈ AL, v ∈ X₁ := fun v hv => by
            have hvLt : v < W₁.n := List.mem_range.mp (hAmem.1.subset hv)
            have hvDelta : (⟨v, hvLt⟩ : Fin W₁.n) ∈ iterDelta C W₁.toSimpleGraph (rootFinset a₁) d :=
              iterDelta_mono W₁.toSimpleGraph (rootFinset a₁) (Nat.succ_le_of_lt i.2)
                (subset_deltaStep_of_rowTable hrm hrX hAmem.2 ((mem_listToFinset W₁.n AL _).mpr hv))
            exact (hsp₁.2 v).mpr ⟨hvLt, hvDelta⟩
          have hAeq : A.image Subtype.val = listToFinset W₁.n AL := by
            ext v
            rw [mem_listToFinset, Finset.mem_image]
            constructor
            · rintro ⟨x, hxA, rfl⟩
              have hmemB : (ψ x).1.1 ∈ finsetToList W₂.n ((A.image ψ).image Subtype.val) :=
                (mem_finsetToList W₂.n _ _).mpr ⟨(ψ x).1.2,
                  Finset.mem_image.mpr ⟨ψ x, Finset.mem_image_of_mem _ hxA, rfl⟩⟩
              obtain ⟨u, huAL, huEq⟩ := List.mem_map.mp ((hsameAB _).mpr hmemB)
              have hinj := (nodup_vals_iff_evalTuple_inj hnd₁ hφlen).mp hφnd
              have hux : u = x.1.1 :=
                hinj u (hAsubX₁ u huAL) x.1.1 ((hsp₁.2 x.1.1).mpr ⟨x.1.2, x.2⟩) huEq
              exact hux ▸ huAL
            · intro hvAL
              have hvX₁ := hAsubX₁ v.1 hvAL
              have hvIn : evalTuple X₁ φ v.1 ∈ finsetToList W₂.n ((A.image ψ).image Subtype.val) :=
                (hsameAB _).mp (List.mem_map.mpr ⟨v.1, hvAL, rfl⟩)
              obtain ⟨_, hvImg⟩ := (mem_finsetToList W₂.n _ _).mp hvIn
              rcases Finset.mem_image.mp hvImg with ⟨y, hyImg, hxEq⟩
              rcases Finset.mem_image.mp hyImg with ⟨x, hxA, rfl⟩
              have hinj := (nodup_vals_iff_evalTuple_inj hnd₁ hφlen).mp hφnd
              have hvx : v.1 = x.1.1 :=
                hinj v.1 hvX₁ x.1.1 ((hsp₁.2 x.1.1).mpr ⟨x.1.2, x.2⟩) (congrArg Fin.val hxEq.symm)
              exact ⟨x, hxA, Fin.ext hvx.symm⟩
          rw [hAeq]; exact hAmem.2
  · intro hIso
    obtain ⟨ψ, hroot, hsets, hadj, htabs⟩ := bijection_of_rawProfileOfGraph_iso hIso
    let φ : List ℕ := X₁.map fun x =>
      @dite _ (∃ hx : x < W₁.n, (⟨x, hx⟩ : Fin W₁.n) ∈ iterDelta C W₁.toSimpleGraph (rootFinset a₁) d)
        (Classical.propDecidable _)
        (fun h => (ψ ⟨⟨x, h.1⟩, h.2⟩).1.1) (fun _ => 0)
    have hφ_eval : ∀ x : iterDelta C W₁.toSimpleGraph (rootFinset a₁) d,
        evalTuple X₁ φ x.1.1 = (ψ x).1.1 := fun x => by
      rw [evalTuple_map hnd₁ _ ((hsp₁.2 x.1.1).mpr ⟨x.1.2, x.2⟩)]
      have hex : ∃ hx : x.1.1 < W₁.n, (⟨x.1.1, hx⟩ : Fin W₁.n) ∈ iterDelta C W₁.toSimpleGraph (rootFinset a₁) d :=
        ⟨x.1.2, x.2⟩
      rw [dite_eq_left_of_eq_true (eq_true hex)]
    have hφ_len : φ.length = X₁.length := by simp [φ]
    have hφ_sub : ∀ y ∈ φ, y ∈ X₂ := fun y hy => by
      rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
      obtain ⟨hxLt, hxIn⟩ := (hsp₁.2 x).mp hx
      have hex : ∃ h : x < W₁.n, (⟨x, h⟩ : Fin W₁.n) ∈ iterDelta C W₁.toSimpleGraph (rootFinset a₁) d :=
        ⟨hxLt, hxIn⟩
      rw [dite_eq_left_of_eq_true (eq_true hex)]
      exact (hsp₂.2 _).mpr ⟨(ψ ⟨⟨x, hxLt⟩, hxIn⟩).1.2, (ψ ⟨⟨x, hxLt⟩, hxIn⟩).2⟩
    simp only [sameProfileB, List.any_eq_true, mem_allTuples]
    refine ⟨φ, ⟨hφ_len, hφ_sub⟩, ?_⟩
    simp only [isProfileIsoMapB, isoSetLevelOkB, isoAdjRowOkB, isoLevelOkB, isoSplitOkB,
      isoRowOkB, tableMatchDirB, tableHitB, tableMatchRevB, tableHitRevB, mapEvalB,
      Bool.and_eq_true, beq_iff_eq, isNodupNatB_eq_true,
      subListB_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
      Bool.not_eq_true', List.any_eq_true, sameSetB_eq_true]
    refine ⟨⟨⟨⟨⟨⟨⟨?_, hφ_len⟩, ?_⟩, hφ_sub⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · rw [iterDeltaB_length_eq_card C W₁ hn₁ d, iterDeltaB_length_eq_card C W₂ hn₂ d,
          ← Fintype.card_coe, ← Fintype.card_coe]
      exact Fintype.card_congr ψ
    · rw [nodup_vals_iff_evalTuple_inj hnd₁ hφ_len]
      intro u hu v hv heq
      obtain ⟨huLt, huIn⟩ := (hsp₁.2 u).mp hu
      obtain ⟨hvLt, hvIn⟩ := (hsp₁.2 v).mp hv
      rw [hφ_eval ⟨⟨u, huLt⟩, huIn⟩, hφ_eval ⟨⟨v, hvLt⟩, hvIn⟩] at heq
      exact congrArg (fun z => z.1.1) (ψ.injective (Subtype.ext (Fin.ext heq)))
    · intro k hk
      have h1 := hφ_eval ⟨a₁ ⟨k, hk⟩, mem_iterDelta_root W₁.toSimpleGraph a₁ d ⟨k, hk⟩⟩
      have h2 := congrArg Fin.val (hroot ⟨k, hk⟩)
      exact h1.trans h2
    · intro j hj x hx
      obtain ⟨hxLt, hxIn⟩ := (hsp₁.2 x).mp hx
      have hsp₁j := iterDeltaB_spec C W₁ hn₁ j
      have hsp₂j := iterDeltaB_spec C W₂ hn₂ j
      have hs := hsets ⟨j, hj⟩ ⟨⟨x, hxLt⟩, hxIn⟩
      rw [hφ_eval ⟨⟨x, hxLt⟩, hxIn⟩]
      have hiff : x ∈ iterDeltaB C W₁ n j ↔ (ψ ⟨⟨x, hxLt⟩, hxIn⟩).1.1 ∈ iterDeltaB C W₂ n j := by
        constructor
        · intro h1; exact (hsp₂j.2 _).mpr ⟨(ψ _).1.2, hs.mp ((hsp₁j.2 _).mp h1).2⟩
        · intro h2; exact (hsp₁j.2 _).mpr ⟨hxLt, hs.mpr ((hsp₂j.2 _).mp h2).2⟩
      cases hb1 : memNatB x (iterDeltaB C W₁ n j) <;>
      cases hb2 : memNatB (ψ ⟨⟨x, hxLt⟩, hxIn⟩).1.1 (iterDeltaB C W₂ n j)
      · rfl
      · exact False.elim (Bool.false_ne_true (hb1 ▸ (memNatB_eq_true _ _).mpr (hiff.mpr ((memNatB_eq_true _ _).mp hb2))))
      · exact False.elim (Bool.false_ne_true (hb2 ▸ (memNatB_eq_true _ _).mpr (hiff.mp ((memNatB_eq_true _ _).mp hb1))))
      · rfl
    · intro x hx y hy
      obtain ⟨hxLt, hxIn⟩ := (hsp₁.2 x).mp hx
      obtain ⟨hyLt, hyIn⟩ := (hsp₁.2 y).mp hy
      rw [hφ_eval ⟨⟨x, hxLt⟩, hxIn⟩, hφ_eval ⟨⟨y, hyLt⟩, hyIn⟩]
      have ha := hadj ⟨⟨x, hxLt⟩, hxIn⟩ ⟨⟨y, hyLt⟩, hyIn⟩
      rw [← adjB_eq_true_of_fin W₁, ← adjB_eq_true_of_fin W₂] at ha
      cases h1 : adjB W₁ x y <;> cases h2 : adjB W₂ (ψ ⟨⟨x, hxLt⟩, hxIn⟩).1.1 (ψ ⟨⟨y, hyLt⟩, hyIn⟩).1.1 <;> simp_all
    · intro i hi s hs rL hrL
      let σ : Split C := rawToSplit C s hs
      have hsEq : splitToRaw σ = s := congrArg Subtype.val ((rawSplitEquiv C).right_inv ⟨s, hs⟩)
      rw [← hsEq, splitToRaw_graph] at hrL ⊢
      have hsp₁i := iterDeltaB_spec C W₁ hn₁ i
      rw [mem_allTuples] at hrL
      have hrLt : ∀ x ∈ rL, x < W₁.n := fun x hx => List.mem_range.mp (hsp₁i.1.subset (hrL.2 x hx))
      obtain ⟨r, rfl⟩ := exists_rootFn_of_tuple σ hrL.1 hrLt
      by_cases hrm : IsRootMap W₁.toSimpleGraph σ r
      · right
        have hrXi : ∀ u : σ.S, r u ∈ iterDelta C W₁.toSimpleGraph (rootFinset a₁) i := fun u =>
          ((hsp₁i.2 (r u).1).mp (hrL.2 _ ((mem_rootFnToList σ r _).mpr ⟨u, rfl⟩))).2
        let rXd : σ.S → iterDelta C W₁.toSimpleGraph (rootFinset a₁) d := fun u =>
          ⟨r u, iterDelta_mono W₁.toSimpleGraph (rootFinset a₁) (le_of_lt hi) (hrXi u)⟩
        have hrMapEq : (rootFnToList σ r).map (evalTuple X₁ φ) =
            rootFnToList σ (Subtype.val ∘ ψ ∘ rXd) := by
          simp only [rootFnToList, List.map_map]
          apply List.map_congr_left
          intro u hu
          obtain ⟨huLt, huS⟩ := (mem_splitS σ u).mp hu
          have hex : ∃ hu' : u < σ.graph.n, (⟨u, hu'⟩ : Fin σ.graph.n) ∈ σ.S := ⟨huLt, huS⟩
          simp only [Function.comp_apply, dite_eq_left_of_eq_true (eq_true hex)]
          exact hφ_eval (rXd ⟨⟨u, huLt⟩, huS⟩)
        rw [hrMapEq]
        constructor
        · intro AL hAL
          obtain ⟨hsubA, hTmem⟩ := (rowTableB_mem_iff σ r AL).mp hAL
          have hTsub : ∀ v ∈ listToFinset W₁.n AL,
              v ∈ iterDelta C W₁.toSimpleGraph (rootFinset a₁) d := fun v hv =>
            iterDelta_mono W₁.toSimpleGraph (rootFinset a₁) (Nat.succ_le_of_lt hi)
              (subset_deltaStep_of_rowTable hrm hrXi hTmem hv)
          let AXd : Finset (iterDelta C W₁.toSimpleGraph (rootFinset a₁) d) :=
            (listToFinset W₁.n AL).attach.image fun v => ⟨v.1, hTsub v.1 v.2⟩
          have hAXd_val : AXd.image Subtype.val = listToFinset W₁.n AL := by
            ext v; simp only [AXd, Finset.mem_image, Finset.mem_attach, true_and]
            exact ⟨fun ⟨_, ⟨⟨_, hw⟩, rfl⟩, rfl⟩ => hw, fun hv => ⟨⟨v, hTsub v hv⟩, ⟨⟨v, hv⟩, rfl⟩, rfl⟩⟩
          have hBmem : (AXd.image ψ).image Subtype.val ∈
              rowTable W₂.toSimpleGraph σ (Subtype.val ∘ ψ ∘ rXd) :=
            (htabs ⟨i, hi⟩ σ rXd hrm hrXi AXd).mp (hAXd_val.symm ▸ hTmem)
          refine ⟨finsetToList W₂.n ((AXd.image ψ).image Subtype.val),
            (finsetToList_mem_rowTableB σ _ _).mpr hBmem, fun y => ?_⟩
          rw [List.mem_map, mem_finsetToList]
          simp only [Finset.mem_image]
          constructor
          · rintro ⟨x, hxAL, rfl⟩
            have hxLt : x < W₁.n := List.mem_range.mp (hsubA.subset hxAL)
            have hxIn : (⟨x, hxLt⟩ : Fin W₁.n) ∈ listToFinset W₁.n AL := (mem_listToFinset W₁.n AL _).mpr hxAL
            have hxXd : (⟨x, hxLt⟩ : Fin W₁.n) ∈ iterDelta C W₁.toSimpleGraph (rootFinset a₁) d := hTsub _ hxIn
            rw [hφ_eval ⟨⟨x, hxLt⟩, hxXd⟩]
            refine ⟨(ψ ⟨⟨x, hxLt⟩, hxXd⟩).1.2, ψ ⟨⟨x, hxLt⟩, hxXd⟩,
              ⟨⟨⟨x, hxLt⟩, hxXd⟩, Finset.mem_image.mpr ⟨⟨⟨x, hxLt⟩, hxIn⟩, Finset.mem_attach _ _, rfl⟩, rfl⟩, rfl⟩
          · rintro ⟨hyLt, _, ⟨x, hxAXd, rfl⟩, hyEq⟩
            rcases Finset.mem_image.mp hxAXd with ⟨⟨v, hvIn⟩, _, rfl⟩
            refine ⟨v.1, (mem_listToFinset W₁.n AL v).mp hvIn, ?_⟩
            rw [hφ_eval ⟨v, hTsub v hvIn⟩]
            exact congrArg Fin.val hyEq
        · intro BL hBL
          obtain ⟨hsubB, hBmem⟩ := (rowTableB_mem_iff σ _ BL).mp hBL
          have hr₂ : IsRootMap W₂.toSimpleGraph σ (Subtype.val ∘ ψ ∘ rXd) :=
            ⟨fun u v h => hrm.1 (congrArg Subtype.val (ψ.injective (Subtype.ext h))),
             fun u v had => (hadj (rXd u) (rXd v)).mp (hrm.2 u v had)⟩
          have hr₂i : ∀ u : σ.S, (ψ (rXd u)).1 ∈ iterDelta C W₂.toSimpleGraph (rootFinset a₂) i := fun u =>
            (hsets ⟨i, hi.trans (Nat.lt_succ_self d)⟩ (rXd u)).mp (hrXi u)
          have hBsub : ∀ w ∈ listToFinset W₂.n BL,
              w ∈ iterDelta C W₂.toSimpleGraph (rootFinset a₂) d := fun w hw =>
            iterDelta_mono W₂.toSimpleGraph (rootFinset a₂) (Nat.succ_le_of_lt hi)
              (subset_deltaStep_of_rowTable hr₂ hr₂i hBmem hw)
          let BXd : Finset (iterDelta C W₂.toSimpleGraph (rootFinset a₂) d) :=
            (listToFinset W₂.n BL).attach.image fun w => ⟨w.1, hBsub w.1 w.2⟩
          let AXd : Finset (iterDelta C W₁.toSimpleGraph (rootFinset a₁) d) := BXd.image ψ.symm
          have hAXd_ψ : (AXd.image ψ).image Subtype.val = listToFinset W₂.n BL := by
            ext w; simp only [AXd, BXd, Finset.image_image, Finset.mem_image, Finset.mem_attach,
              true_and, Function.comp_apply, Equiv.apply_symm_apply]
            exact ⟨fun ⟨⟨_, hw⟩, rfl⟩ => hw, fun hw => ⟨⟨w, hw⟩, rfl⟩⟩
          have hAmem : AXd.image Subtype.val ∈ rowTable W₁.toSimpleGraph σ r :=
            (htabs ⟨i, hi⟩ σ rXd hrm hrXi AXd).mpr (hAXd_ψ.symm ▸ hBmem)
          refine ⟨finsetToList W₁.n (AXd.image Subtype.val),
            (finsetToList_mem_rowTableB σ r _).mpr hAmem, fun y => ?_⟩
          rw [List.mem_map]
          constructor
          · rintro ⟨x, hx, rfl⟩
            obtain ⟨hxLt, hxImg⟩ := (mem_finsetToList W₁.n _ x).mp hx
            rcases Finset.mem_image.mp hxImg with ⟨z, hzAXd, hzx⟩
            have hzx' : z.1.1 = x := congrArg Fin.val hzx
            rw [← hzx', hφ_eval z]
            rcases Finset.mem_image.mp hzAXd with ⟨w, hwBXd, rfl⟩
            rw [Equiv.apply_symm_apply]
            rcases Finset.mem_image.mp hwBXd with ⟨⟨w₀, hw₀⟩, _, rfl⟩
            exact (mem_listToFinset W₂.n BL w₀).mp hw₀
          · intro hyBL
            have hyLt : y < W₂.n := List.mem_range.mp (hsubB.subset hyBL)
            have hyIn : (⟨y, hyLt⟩ : Fin W₂.n) ∈ listToFinset W₂.n BL := (mem_listToFinset W₂.n BL _).mpr hyBL
            let w : iterDelta C W₂.toSimpleGraph (rootFinset a₂) d := ⟨⟨y, hyLt⟩, hBsub _ hyIn⟩
            refine ⟨(ψ.symm w).1.1, (mem_finsetToList W₁.n _ _).mpr ⟨(ψ.symm w).1.2,
              Finset.mem_image.mpr ⟨ψ.symm w, Finset.mem_image.mpr ⟨w,
                Finset.mem_image.mpr ⟨⟨⟨y, hyLt⟩, hyIn⟩, Finset.mem_attach _ _, rfl⟩, rfl⟩, rfl⟩⟩, ?_⟩
            rw [hφ_eval (ψ.symm w), Equiv.apply_symm_apply]
      · left
        cases hb : isRootMapB σ.graph (splitToRaw σ).2 W₁ (rootFnToList σ r) with
        | false => rfl
        | true => exact False.elim (hrm ((isRootMapB_eq_true σ r).mp hb))

end ComputableTree

end CFree
