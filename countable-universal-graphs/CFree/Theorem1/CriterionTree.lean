module
-- Adapted from Qiyuan (Alex) Gu’s CFree for Lean 4.35.0. See NOTICE.md and licenses/Apache-2.0.txt.

public import CFree.Theorem1.TreeTables
public import CFree.Theorem1.Criterion

@[expose] public section


/-!
# Theorem 1 (effective form): the tree `B_C` (`criterionTree`) and its well-foundedness criterion
-/

namespace CFree

open SimpleGraph

section ComputableTree

/-! #### 3.5 Witness-to-node bridge, heap indexing, and `criterionTree` (`B_C`) -/

noncomputable def witnessToNode (C : List FinGraph) (n d : ℕ) (W : FinGraph)
    (hW : isValidWitnessB C n d W = true) : (profileTree C n).Node d :=
  have h := (isValidWitnessB_eq_true C n d W).mp hW
  profileNodeOfRecordedStable C W.toSimpleGraph (Fin.castLEEmb h.choose)
    h.choose_spec.2.1 h.choose_spec.2.2

lemma witnessToNode_eq_iff {C : List FinGraph} {n d : ℕ} {W₁ W₂ : FinGraph}
    (hW₁ : isValidWitnessB C n d W₁ = true) (hW₂ : isValidWitnessB C n d W₂ = true) :
    witnessToNode C n d W₁ hW₁ = witnessToNode C n d W₂ hW₂ ↔ sameProfileB C n d W₁ W₂ = true := by
  have h₁ := (isValidWitnessB_eq_true C n d W₁).mp hW₁
  have h₂ := (isValidWitnessB_eq_true C n d W₂).mp hW₂
  rw [sameProfileB_eq_true C h₁.choose h₂.choose]
  constructor
  · intro heq
    have i₁ := profileNodeOfRecordedStable_iso C W₁.toSimpleGraph (Fin.castLEEmb h₁.choose)
      h₁.choose_spec.2.1 h₁.choose_spec.2.2 (defaultXdInj _ _ _ _)
    have i₂ := profileNodeOfRecordedStable_iso C W₂.toSimpleGraph (Fin.castLEEmb h₂.choose)
      h₂.choose_spec.2.1 h₂.choose_spec.2.2 (defaultXdInj _ _ _ _)
    change profileNodeOfRecordedStable C W₁.toSimpleGraph (Fin.castLEEmb h₁.choose)
        h₁.choose_spec.2.1 h₁.choose_spec.2.2 =
      profileNodeOfRecordedStable C W₂.toSimpleGraph (Fin.castLEEmb h₂.choose)
        h₂.choose_spec.2.1 h₂.choose_spec.2.2 at heq
    rw [heq] at i₁
    exact i₁.trans i₂.symm
  · intro hiso
    apply ProfileNode.eq_of_profileIso
    exact (profileNodeOfRecordedStable_iso C W₁.toSimpleGraph (Fin.castLEEmb h₁.choose)
        h₁.choose_spec.2.1 h₁.choose_spec.2.2 (defaultXdInj _ _ _ _)).symm.trans
      (hiso.trans (profileNodeOfRecordedStable_iso C W₂.toSimpleGraph (Fin.castLEEmb h₂.choose)
        h₂.choose_spec.2.1 h₂.choose_spec.2.2 (defaultXdInj _ _ _ _)))

lemma exists_witness_of_profileNode (C : List FinGraph) (n d : ℕ)
    (x : (profileTree C n).Node d) :
    ∃ (W : FinGraph) (hW : isValidWitnessB C n d W = true),
      witnessToNode C n d W hW = x := by
  obtain ⟨W, hn, hM, hAv, hRec, ι, hIso⟩ := (isValidProfile_iff_canonicalRoot x.1).mp x.2.1
  have hW : isValidWitnessB C n d W = true :=
    (isValidWitnessB_eq_true C n d W).mpr ⟨hn, hM, hAv, hRec⟩
  refine ⟨W, hW, ProfileNode.eq_of_profileIso ?_⟩
  have h := (isValidWitnessB_eq_true C n d W).mp hW
  exact (profileNodeOfRecordedStable_iso C W.toSimpleGraph (Fin.castLEEmb h.choose)
      h.choose_spec.2.1 h.choose_spec.2.2 ι).symm.trans hIso.symm

def cond1FailsAtB (C : List FinGraph) (d : ℕ) : Bool :=
  let Ws := (allFinGraphsLe (MBound C 0 d)).filter (isValidWitnessB C 0 d)
  Ws.isEmpty || Ws.any fun W₁ => Ws.any fun W₂ => !sameProfileB C 0 d W₁ W₂

lemma cond1FailsAtB_eq_true (C : List FinGraph) (d : ℕ) :
    cond1FailsAtB C d = true ↔ Fintype.card ((profileTree C 0).Node d) ≠ 1 := by
  let Ws := (allFinGraphsLe (MBound C 0 d)).filter (isValidWitnessB C 0 d)
  have hmemWs : ∀ W, W ∈ Ws ↔ isValidWitnessB C 0 d W = true := fun W => by
    simp only [Ws, List.mem_filter, mem_allFinGraphsLe]
    exact ⟨fun h => h.2, fun hW => ⟨((isValidWitnessB_eq_true C 0 d W).mp hW).choose_spec.1, hW⟩⟩
  simp only [cond1FailsAtB, Bool.or_eq_true, List.isEmpty_iff, List.any_eq_true, Bool.not_eq_true']
  constructor
  · rintro (hemp | ⟨W₁, hW₁, W₂, hW₂, hdiff⟩)
    · have hEmpty : IsEmpty ((profileTree C 0).Node d) := ⟨fun x => by
        obtain ⟨W, hW, _⟩ := exists_witness_of_profileNode C 0 d x
        have hmem : W ∈ Ws := (hmemWs W).mpr hW
        rw [show Ws = [] from hemp] at hmem
        exact List.not_mem_nil hmem⟩
      rw [Fintype.card_eq_zero]
      omega
    · have h1 := (hmemWs W₁).mp hW₁
      have h2 := (hmemWs W₂).mp hW₂
      intro hcard1
      have hsub : Subsingleton ((profileTree C 0).Node d) :=
        Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hcard1)
      have heq := (witnessToNode_eq_iff h1 h2).mp (hsub.elim _ _)
      rw [heq] at hdiff
      exact nomatch hdiff
  · intro hne1
    by_cases hemp : Ws = []
    · exact Or.inl hemp
    · right
      obtain ⟨W₀, hW₀⟩ := List.exists_mem_of_ne_nil Ws hemp
      have hneNode : Nonempty ((profileTree C 0).Node d) :=
        ⟨witnessToNode C 0 d W₀ ((hmemWs W₀).mp hW₀)⟩
      have hnotSub : ¬ Subsingleton ((profileTree C 0).Node d) := by
        intro hsub
        apply hne1
        exact Fintype.card_eq_one_iff.mpr ⟨Classical.choice hneNode, fun y => hsub.elim y _⟩
      have htwo : ∃ x₁ x₂ : (profileTree C 0).Node d, x₁ ≠ x₂ := by
        by_contra hno
        apply hnotSub
        refine ⟨fun x₁ x₂ => ?_⟩
        by_contra hne
        exact hno ⟨x₁, x₂, hne⟩
      rcases htwo with ⟨x₁, x₂, hne⟩
      obtain ⟨W₁, hW₁, rfl⟩ := exists_witness_of_profileNode C 0 d x₁
      obtain ⟨W₂, hW₂, rfl⟩ := exists_witness_of_profileNode C 0 d x₂
      refine ⟨W₁, (hmemWs W₁).mpr hW₁, W₂, (hmemWs W₂).mpr hW₂, ?_⟩
      cases hb : sameProfileB C 0 d W₁ W₂ with
      | false => rfl
      | true => exact False.elim (hne ((witnessToNode_eq_iff hW₁ hW₂).mpr hb))

def ancestorB (C : List FinGraph) (n : ℕ) (p₁ p₂ : ℕ × FinGraph) : Bool :=
  decide (p₁.1 ≤ p₂.1) && sameProfileB C n p₁.1 p₁.2 p₂.2

def strictDescB (C : List FinGraph) (n : ℕ) (p₁ p₂ : ℕ × FinGraph) : Bool :=
  decide (p₁.1 < p₂.1) && sameProfileB C n p₁.1 p₁.2 p₂.2

def incomparableB (C : List FinGraph) (n : ℕ) (p₁ p₂ : ℕ × FinGraph) : Bool :=
  !ancestorB C n p₁ p₂ && !ancestorB C n p₂ p₁

lemma ancestorB_eq_true {C : List FinGraph} {n : ℕ} {p₁ p₂ : ℕ × FinGraph}
    (h₁ : isValidWitnessB C n p₁.1 p₁.2 = true) (h₂ : isValidWitnessB C n p₂.1 p₂.2 = true) :
    ancestorB C n p₁ p₂ = true ↔
      (profileTree C n).Ancestor
        ⟨p₁.1, witnessToNode C n p₁.1 p₁.2 h₁⟩
        ⟨p₂.1, witnessToNode C n p₂.1 p₂.2 h₂⟩ := by
  have hv₁ := (isValidWitnessB_eq_true C n p₁.1 p₁.2).mp h₁
  have hv₂ := (isValidWitnessB_eq_true C n p₂.1 p₂.2).mp h₂
  simp only [ancestorB, LeveledTree.Ancestor, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hle, hsame⟩
    refine ⟨hle, ?_⟩
    change (profileTree C n).restrict hle
        (profileNodeOfRecordedStable C p₂.2.toSimpleGraph (Fin.castLEEmb hv₂.choose)
          hv₂.choose_spec.2.1 hv₂.choose_spec.2.2) =
      profileNodeOfRecordedStable C p₁.2.toSimpleGraph (Fin.castLEEmb hv₁.choose)
        hv₁.choose_spec.2.1 hv₁.choose_spec.2.2
    rw [profileTree_restrict_ofRecordedStable]
    have hIso := (sameProfileB_eq_true C hv₁.choose hv₂.choose).mp hsame
    apply ProfileNode.eq_of_profileIso
    exact (profileNodeOfRecordedStable_iso C p₂.2.toSimpleGraph (Fin.castLEEmb hv₂.choose)
        hv₂.choose_spec.2.1 _ (defaultXdInj _ _ _ _)).symm.trans
      (hIso.symm.trans (profileNodeOfRecordedStable_iso C p₁.2.toSimpleGraph (Fin.castLEEmb hv₁.choose)
        hv₁.choose_spec.2.1 _ (defaultXdInj _ _ _ _)))
  · rintro ⟨hle, hres⟩
    refine ⟨hle, (sameProfileB_eq_true C hv₁.choose hv₂.choose).mpr ?_⟩
    change (profileTree C n).restrict hle
        (profileNodeOfRecordedStable C p₂.2.toSimpleGraph (Fin.castLEEmb hv₂.choose)
          hv₂.choose_spec.2.1 hv₂.choose_spec.2.2) =
      profileNodeOfRecordedStable C p₁.2.toSimpleGraph (Fin.castLEEmb hv₁.choose)
        hv₁.choose_spec.2.1 hv₁.choose_spec.2.2 at hres
    rw [profileTree_restrict_ofRecordedStable] at hres
    have i₁ := profileNodeOfRecordedStable_iso C p₁.2.toSimpleGraph (Fin.castLEEmb hv₁.choose)
      hv₁.choose_spec.2.1 hv₁.choose_spec.2.2 (defaultXdInj _ _ _ _)
    have i₂ := profileNodeOfRecordedStable_iso C p₂.2.toSimpleGraph (Fin.castLEEmb hv₂.choose)
      hv₂.choose_spec.2.1 (recordedRowsStable_mono hle hv₂.choose_spec.2.2) (defaultXdInj _ _ _ _)
    rw [← hres] at i₁
    exact i₁.trans i₂.symm

lemma strictDescB_eq_true {C : List FinGraph} {n : ℕ} {p₁ p₂ : ℕ × FinGraph}
    (h₁ : isValidWitnessB C n p₁.1 p₁.2 = true) (h₂ : isValidWitnessB C n p₂.1 p₂.2 = true) :
    strictDescB C n p₁ p₂ = true ↔
      (profileTree C n).StrictDesc
        ⟨p₁.1, witnessToNode C n p₁.1 p₁.2 h₁⟩
        ⟨p₂.1, witnessToNode C n p₂.1 p₂.2 h₂⟩ := by
  simp only [strictDescB, LeveledTree.StrictDesc, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hlt, hsame⟩
    have hanc : ancestorB C n p₁ p₂ = true := by
      simp [ancestorB, le_of_lt hlt, hsame]
    exact ⟨hlt, (ancestorB_eq_true h₁ h₂).mp hanc⟩
  · rintro ⟨hlt, hanc⟩
    have hancB := (ancestorB_eq_true h₁ h₂).mpr hanc
    simp only [ancestorB, Bool.and_eq_true, decide_eq_true_eq] at hancB
    exact ⟨hlt, hancB.2⟩

lemma incomparableB_eq_true {C : List FinGraph} {n : ℕ} {p₁ p₂ : ℕ × FinGraph}
    (h₁ : isValidWitnessB C n p₁.1 p₁.2 = true) (h₂ : isValidWitnessB C n p₂.1 p₂.2 = true) :
    incomparableB C n p₁ p₂ = true ↔
      (profileTree C n).Incomparable
        ⟨p₁.1, witnessToNode C n p₁.1 p₁.2 h₁⟩
        ⟨p₂.1, witnessToNode C n p₂.1 p₂.2 h₂⟩ := by
  simp only [incomparableB, LeveledTree.Incomparable, Bool.and_eq_true, Bool.not_eq_true']
  rw [← ancestorB_eq_true h₁ h₂, ← ancestorB_eq_true h₂ h₁]
  cases ancestorB C n p₁ p₂ <;> cases ancestorB C n p₂ p₁ <;> simp

/-- BFS heap index for binary strings `List Bool`:
`[] ↦ 0`, `s ++ [false] ↦ 2 * heapIdx s + 1`, `s ++ [true] ↦ 2 * heapIdx s + 2`. -/
def heapIdx (s : List Bool) : ℕ :=
  s.foldl (fun acc b => 2 * acc + if b then 2 else 1) 0

lemma heapIdx_append_false (s : List Bool) :
    heapIdx (s ++ [false]) = 2 * heapIdx s + 1 := by
  simp [heapIdx]

lemma heapIdx_append_true (s : List Bool) :
    heapIdx (s ++ [true]) = 2 * heapIdx s + 2 := by
  simp [heapIdx]

/-- Inverse of `heapIdx`: maps `ℕ` back to `List Bool`. -/
def heapUnidx : ℕ → List Bool
  | 0 => []
  | k + 1 => heapUnidx (k / 2) ++ [decide (k % 2 = 1)]
termination_by k => k

lemma heapUnidx_left (m : ℕ) : heapUnidx (2 * m + 1) = heapUnidx m ++ [false] := by
  rw [heapUnidx]
  have h1 : 2 * m / 2 = m := by omega
  have h2 : 2 * m % 2 = 0 := by omega
  simp [h1, h2]

lemma heapUnidx_right (m : ℕ) : heapUnidx (2 * m + 2) = heapUnidx m ++ [true] := by
  rw [heapUnidx]
  have h1 : (2 * m + 1) / 2 = m := by omega
  have h2 : (2 * m + 1) % 2 = 1 := by omega
  simp [h1, h2]

def decodeNodePair (code : ℕ) : Option (ℕ × FinGraph) :=
  Encodable.decode (α := ℕ × FinGraph) code

def binSubPrefixB (C : List FinGraph) (n : ℕ) (rest : List ℕ) : Bool :=
  rest.all (fun code =>
    Option.casesOn (decodeNodePair code) false fun p => isValidWitnessB C n p.1 p.2) &&
  (List.range rest.length).all fun m =>
    Option.casesOn (rest[m]?.bind decodeNodePair) false fun pm =>
      (Option.casesOn (rest[2 * m + 1]?.bind decodeNodePair) true fun pl =>
        strictDescB C n pm pl) &&
      (Option.casesOn (rest[2 * m + 2]?.bind decodeNodePair) true fun pr =>
        strictDescB C n pm pr &&
        Option.casesOn (rest[2 * m + 1]?.bind decodeNodePair) false fun pl =>
          incomparableB C n pl pr)

/-- The computable natural-number tree `B_C ⊆ ℕ^{<ω}` from Section 2.4 of `PROOF.md`:
- Empty sequence `[]` is always in `B_C`.
- First entry `2 * d`: tests `Fintype.card ((profileTree C 0).Node d) ≠ 1` and allows all-zero tail.
- First entry `2 * n + 1`: tests that the tail encodes a finite BFS-indexed prefix of a binary
  subdivision of `profileTree C n`. -/
def criterionTree (C : List FinGraph) (s : List ℕ) : Bool :=
  match s with
  | [] => true
  | h :: rest =>
    bif h % 2 == 0 then
      cond1FailsAtB C (h / 2) && rest.all (fun x => x == 0)
    else
      binSubPrefixB C (h / 2) rest

lemma binSubPrefixB_prefix {C : List FinGraph} {n : ℕ} {t s : List ℕ}
    (hpre : t <+: s) (hs : binSubPrefixB C n s = true) :
    binSubPrefixB C n t = true := by
  rcases hpre with ⟨u, rfl⟩
  simp only [binSubPrefixB, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hs ⊢
  rcases hs with ⟨hall, hrel⟩
  refine ⟨fun code hcode => hall code (List.mem_append_left u hcode), fun m hm => ?_⟩
  have hms : m < (t ++ u).length := lt_of_lt_of_le hm (by simp)
  have hrm := hrel m hms
  have hgetM : t[m]? = (t ++ u)[m]? := by
    rw [List.getElem?_append_left hm]
  rw [hgetM]
  cases hpm : (t ++ u)[m]?.bind decodeNodePair with
  | none =>
    rw [hpm] at hrm
    exact False.elim (Bool.false_ne_true hrm)
  | some pm =>
    rw [hpm] at hrm
    simp only [Bool.and_eq_true] at hrm ⊢
    rcases hrm with ⟨hl, hr⟩
    constructor
    · by_cases hlt : 2 * m + 1 < t.length
      · rw [List.getElem?_append_left hlt] at hl
        exact hl
      · rw [List.getElem?_eq_none (not_lt.mp hlt)]
        rfl
    · by_cases hlt2 : 2 * m + 2 < t.length
      · have hlt1 : 2 * m + 1 < t.length := by omega
        rw [List.getElem?_append_left hlt2, List.getElem?_append_left hlt1] at hr
        exact hr
      · rw [List.getElem?_eq_none (not_lt.mp hlt2)]
        rfl

/-- For every `C`, `{ s | criterionTree C s = true }` is a tree in `ℕ^{<ω}`. -/
theorem isNatTree_criterionTree (C : List FinGraph) :
    IsNatTree (fun s => criterionTree C s = true) := by
  intro s t hpre hs
  cases t with
  | nil => rfl
  | cons h t' =>
    rcases hpre with ⟨u, rfl⟩
    simp only [List.cons_append, criterionTree] at hs ⊢
    cases hm : (h % 2 == 0)
    · simp only [hm, Bool.cond_false] at hs ⊢
      exact binSubPrefixB_prefix ⟨u, rfl⟩ hs
    · simp only [hm, Bool.cond_true, Bool.and_eq_true, List.all_eq_true] at hs ⊢
      exact ⟨hs.1, fun x hx => hs.2 x (List.mem_append_left u hx)⟩

/-- **Theorem 1 (Well-Founded Computable Tree Form)**:
The class of countable `C`-free graphs has a strong universal member if and only if the
computable natural-number tree `criterionTree C` is well-founded (has no infinite branch). -/
theorem theorem1_wellFoundedTree (C : List FinGraph) :
    HasStrongUniversal C ↔ IsWellFoundedTree (fun s => criterionTree C s = true) := by
  rw [theorem1_criterion C, IsWellFoundedTree]
  have hEquiv : HasBranch (fun s => criterionTree C s = true) ↔
      (∃ d : ℕ, Fintype.card ((profileTree C 0).Node d) ≠ 1) ∨
      (∃ n : ℕ, (profileTree C n).HasBinarySubdivision) := by
    constructor
    · rintro ⟨f, hf⟩
      let h := f 0
      by_cases heven : h % 2 = 0
      · left
        refine ⟨h / 2, ?_⟩
        have h1 := hf 1
        have hlist : (List.ofFn fun i : Fin 1 => f i) = [h] := by
          simp [h]
        rw [hlist, criterionTree] at h1
        have hbeq : (h % 2 == 0) = true := beq_iff_eq.mpr heven
        simp only [hbeq, Bool.cond_true, List.all_nil, Bool.and_true] at h1
        exact (cond1FailsAtB_eq_true C (h / 2)).mp h1
      · right
        let n := h / 2
        refine ⟨n, ?_⟩
        have hbeq : (h % 2 == 0) = false := beq_eq_false_iff_ne.mpr heven
        have hrest_ok : ∀ L : ℕ,
            binSubPrefixB C n (List.ofFn fun i : Fin L => f (i.1 + 1)) = true := by
          intro L
          have hL := hf (L + 1)
          have hcons : (List.ofFn fun i : Fin (L + 1) => f i) =
              h :: List.ofFn fun i : Fin L => f (i.1 + 1) := by
            rw [List.ofFn_succ]; rfl
          rw [hcons, criterionTree] at hL
          simpa only [hbeq, Bool.cond_false] using hL
        have hdec : ∀ k : ℕ, ∃ p : ℕ × FinGraph,
            decodeNodePair (f (k + 1)) = some p ∧ isValidWitnessB C n p.1 p.2 = true := by
          intro k
          have hk := hrest_ok (k + 1)
          simp only [binSubPrefixB, Bool.and_eq_true, List.all_eq_true] at hk
          have hmem : f (k + 1) ∈ List.ofFn (fun i : Fin (k + 1) => f (i.1 + 1)) :=
            List.mem_ofFn.mpr ⟨⟨k, Nat.lt_succ_self k⟩, rfl⟩
          have hok := hk.1 _ hmem
          cases hd : decodeNodePair (f (k + 1)) with
          | none => rw [hd] at hok; exact False.elim (Bool.false_ne_true hok)
          | some p => rw [hd] at hok; exact ⟨p, rfl, hok⟩
        let pairOf (k : ℕ) : ℕ × FinGraph := (hdec k).choose
        have hpair_dec : ∀ k, decodeNodePair (f (k + 1)) = some (pairOf k) :=
          fun k => (hdec k).choose_spec.1
        have hpair_val : ∀ k, isValidWitnessB C n (pairOf k).1 (pairOf k).2 = true :=
          fun k => (hdec k).choose_spec.2
        let p : List Bool → (profileTree C n).AnyNode := fun s =>
          let k := heapIdx s
          ⟨(pairOf k).1, witnessToNode C n (pairOf k).1 (pairOf k).2 (hpair_val k)⟩
        refine ⟨p, fun s => ?_⟩
        let m := heapIdx s
        have hL := hrest_ok (2 * m + 3)
        simp only [binSubPrefixB, Bool.and_eq_true, List.all_eq_true, List.mem_range,
          List.length_ofFn] at hL
        have hstep := hL.2 m (by omega)
        have hget : ∀ j (hj : j < 2 * m + 3),
            (List.ofFn fun i : Fin (2 * m + 3) => f (i.1 + 1))[j]?.bind decodeNodePair =
              some (pairOf j) := fun j hj => by
          rw [List.getElem?_ofFn, dite_eq_left_of_eq_true (eq_true hj), Option.bind_some]
          exact hpair_dec j
        rw [hget m (by omega), hget (2 * m + 1) (by omega), hget (2 * m + 2) (by omega)] at hstep
        simp only [Bool.and_eq_true] at hstep
        rcases hstep with ⟨hsd1, hsd2, hinc⟩
        have hp_eq : ∀ s' k, heapIdx s' = k →
            p s' = ⟨(pairOf k).1, witnessToNode C n (pairOf k).1 (pairOf k).2 (hpair_val k)⟩ := by
          rintro s' _ rfl; rfl
        rw [hp_eq s m rfl, hp_eq (s ++ [false]) (2 * m + 1) (heapIdx_append_false s),
            hp_eq (s ++ [true]) (2 * m + 2) (heapIdx_append_true s)]
        exact ⟨(strictDescB_eq_true (hpair_val m) (hpair_val (2 * m + 1))).mp hsd1,
               (strictDescB_eq_true (hpair_val m) (hpair_val (2 * m + 2))).mp hsd2,
               (incomparableB_eq_true (hpair_val (2 * m + 1)) (hpair_val (2 * m + 2))).mp hinc⟩
    · rintro (⟨d, hne1⟩ | ⟨n, p, hp⟩)
      · refine ⟨fun i => match i with | 0 => 2 * d | _ + 1 => 0, fun L => ?_⟩
        cases L with
        | zero => rfl
        | succ L' =>
          have hcons : (List.ofFn fun i : Fin (L' + 1) => match i.1 with | 0 => 2 * d | _ + 1 => 0) =
              (2 * d) :: List.ofFn fun _ : Fin L' => 0 := by
            rw [List.ofFn_succ]; rfl
          rw [hcons, criterionTree]
          have hmod : (2 * d % 2 == 0) = true := beq_iff_eq.mpr (by omega)
          have hdiv : 2 * d / 2 = d := by omega
          simp only [hmod, hdiv, Bool.cond_true, Bool.and_eq_true, List.all_eq_true, List.mem_ofFn]
          refine ⟨(cond1FailsAtB_eq_true C d).mpr hne1, ?_⟩
          rintro _ ⟨i, rfl⟩
          rfl
      · have hexW : ∀ k : ℕ, ∃ (W : FinGraph) (hW : isValidWitnessB C n (p (heapUnidx k)).1 W = true),
            witnessToNode C n (p (heapUnidx k)).1 W hW = (p (heapUnidx k)).2 := fun k =>
          exists_witness_of_profileNode C n (p (heapUnidx k)).1 (p (heapUnidx k)).2
        let Wof (k : ℕ) : FinGraph := (hexW k).choose
        have hWval : ∀ k : ℕ, isValidWitnessB C n (p (heapUnidx k)).1 (Wof k) = true :=
          fun k => (hexW k).choose_spec.choose
        have hWnode : ∀ k : ℕ,
            witnessToNode C n (p (heapUnidx k)).1 (Wof k) (hWval k) = (p (heapUnidx k)).2 :=
          fun k => (hexW k).choose_spec.choose_spec
        let pairOf (k : ℕ) : ℕ × FinGraph := ((p (heapUnidx k)).1, Wof k)
        let f : ℕ → ℕ
          | 0 => 2 * n + 1
          | k + 1 => Encodable.encode (pairOf k)
        refine ⟨f, fun L => ?_⟩
        cases L with
        | zero => rfl
        | succ L' =>
          have hcons : (List.ofFn fun i : Fin (L' + 1) => f i) =
              (2 * n + 1) :: List.ofFn fun i : Fin L' => Encodable.encode (pairOf i.1) := by
            rw [List.ofFn_succ]; rfl
          rw [hcons, criterionTree]
          have hmod : ((2 * n + 1) % 2 == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
          have hdiv : (2 * n + 1) / 2 = n := by omega
          simp only [hmod, hdiv, Bool.cond_false]
          simp only [binSubPrefixB, Bool.and_eq_true, List.all_eq_true, List.mem_ofFn,
            List.mem_range, List.length_ofFn]
          have hdecK : ∀ k : ℕ, decodeNodePair (Encodable.encode (pairOf k)) = some (pairOf k) :=
            fun k => Encodable.encodek (pairOf k)
          refine ⟨?_, ?_⟩
          · rintro _ ⟨i, rfl⟩
            change Option.casesOn (decodeNodePair (Encodable.encode (pairOf i.1))) false
              (fun q => isValidWitnessB C n q.1 q.2) = true
            rw [hdecK i.1]
            exact hWval i.1
          · intro m hm
            have hget : ∀ j (hj : j < L'),
                (List.ofFn fun i : Fin L' => Encodable.encode (pairOf i.1))[j]?.bind decodeNodePair =
                  some (pairOf j) := fun j hj => by
              rw [List.getElem?_ofFn, dite_eq_left_of_eq_true (eq_true hj), Option.bind_some]
              exact hdecK j
            rw [hget m hm]
            simp only [Bool.and_eq_true]
            have hpm_eq : (⟨(pairOf m).1, witnessToNode C n (pairOf m).1 (pairOf m).2 (hWval m)⟩ :
                (profileTree C n).AnyNode) = p (heapUnidx m) :=
              Sigma.ext rfl (heq_of_eq (hWnode m))
            constructor
            · by_cases hlt1 : 2 * m + 1 < L'
              · rw [hget (2 * m + 1) hlt1]
                refine (strictDescB_eq_true (hWval m) (hWval (2 * m + 1))).mpr ?_
                have hpl_eq : (⟨(pairOf (2 * m + 1)).1,
                    witnessToNode C n _ _ (hWval (2 * m + 1))⟩ : (profileTree C n).AnyNode) =
                    p (heapUnidx m ++ [false]) := by
                  have h1 : (⟨(pairOf (2 * m + 1)).1,
                      witnessToNode C n _ _ (hWval (2 * m + 1))⟩ : (profileTree C n).AnyNode) =
                      p (heapUnidx (2 * m + 1)) := Sigma.ext rfl (heq_of_eq (hWnode (2 * m + 1)))
                  rw [h1, heapUnidx_left]
                rw [hpm_eq, hpl_eq]
                exact (hp (heapUnidx m)).1
              · rw [List.getElem?_eq_none (by simp; omega)]
                rfl
            · by_cases hlt2 : 2 * m + 2 < L'
              · have hlt1 : 2 * m + 1 < L' := by omega
                rw [hget (2 * m + 2) hlt2, hget (2 * m + 1) hlt1]
                have hpl_eq : (⟨(pairOf (2 * m + 1)).1,
                    witnessToNode C n _ _ (hWval (2 * m + 1))⟩ : (profileTree C n).AnyNode) =
                    p (heapUnidx m ++ [false]) := by
                  have h1 : (⟨(pairOf (2 * m + 1)).1,
                      witnessToNode C n _ _ (hWval (2 * m + 1))⟩ : (profileTree C n).AnyNode) =
                      p (heapUnidx (2 * m + 1)) := Sigma.ext rfl (heq_of_eq (hWnode (2 * m + 1)))
                  rw [h1, heapUnidx_left]
                have hpr_eq : (⟨(pairOf (2 * m + 2)).1,
                    witnessToNode C n _ _ (hWval (2 * m + 2))⟩ : (profileTree C n).AnyNode) =
                    p (heapUnidx m ++ [true]) := by
                  have h1 : (⟨(pairOf (2 * m + 2)).1,
                      witnessToNode C n _ _ (hWval (2 * m + 2))⟩ : (profileTree C n).AnyNode) =
                      p (heapUnidx (2 * m + 2)) := Sigma.ext rfl (heq_of_eq (hWnode (2 * m + 2)))
                  rw [h1, heapUnidx_right]
                simp only [Bool.and_eq_true]
                refine ⟨(strictDescB_eq_true (hWval m) (hWval (2 * m + 2))).mpr ?_,
                        (incomparableB_eq_true (hWval (2 * m + 1)) (hWval (2 * m + 2))).mpr ?_⟩
                · rw [hpm_eq, hpr_eq]; exact (hp (heapUnidx m)).2.1
                · rw [hpl_eq, hpr_eq]; exact (hp (heapUnidx m)).2.2
              · rw [List.getElem?_eq_none (show (List.ofFn fun i : Fin L' =>
                    Encodable.encode (pairOf i.1)).length ≤ 2 * m + 2 by simp; omega)]
                rfl
  rw [hEquiv, not_or, not_exists, not_exists]
  simp only [not_not]

end ComputableTree

end CFree
