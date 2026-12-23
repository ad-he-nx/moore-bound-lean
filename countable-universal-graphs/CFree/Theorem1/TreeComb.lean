module
-- Adapted from Qiyuan (Alex) Gu’s CFree for Lean 4.35.0. See NOTICE.md and licenses/Apache-2.0.txt.

public import CFree.Theorem1.ProfileTree

@[expose] public section


/-!
# Section 2.4 (effective form): list and FinGraph helpers, splits and explicit bounds
-/

namespace CFree

open SimpleGraph

section ComputableTree

/-! #### 3.1 Primitive recursive combinators and concrete list helpers -/

def geomSum (k m : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (m + 1), k ^ i

def memNatB (x : ℕ) (l : List ℕ) : Bool :=
  l.any (fun y => x == y)

lemma memNatB_eq_true (x : ℕ) (l : List ℕ) : memNatB x l = true ↔ x ∈ l := by
  simp [memNatB]

lemma memNatB_eq_false (x : ℕ) (l : List ℕ) : memNatB x l = false ↔ x ∉ l := by
  rw [← Bool.not_eq_true, memNatB_eq_true]

def subListB (l₁ l₂ : List ℕ) : Bool :=
  l₁.all (fun x => memNatB x l₂)

lemma subListB_eq_true (l₁ l₂ : List ℕ) :
    subListB l₁ l₂ = true ↔ ∀ x ∈ l₁, x ∈ l₂ := by
  simp [subListB, memNatB_eq_true]

def sameSetB (l₁ l₂ : List ℕ) : Bool :=
  subListB l₁ l₂ && subListB l₂ l₁

lemma sameSetB_eq_true (l₁ l₂ : List ℕ) :
    sameSetB l₁ l₂ = true ↔ ∀ x, x ∈ l₁ ↔ x ∈ l₂ := by
  simp only [sameSetB, Bool.and_eq_true, subListB_eq_true]
  exact ⟨fun ⟨h1, h2⟩ x => ⟨h1 x, h2 x⟩, fun h => ⟨fun x hx => (h x).mp hx, fun x hx => (h x).mpr hx⟩⟩

def disjListB (l₁ l₂ : List ℕ) : Bool :=
  l₁.all (fun x => !memNatB x l₂)

lemma disjListB_eq_true (l₁ l₂ : List ℕ) :
    disjListB l₁ l₂ = true ↔ ∀ x ∈ l₁, x ∉ l₂ := by
  simp [disjListB, memNatB_eq_false]

def hitsListB (l₁ l₂ : List ℕ) : Bool :=
  l₁.any (fun x => memNatB x l₂)

lemma hitsListB_eq_true (l₁ l₂ : List ℕ) :
    hitsListB l₁ l₂ = true ↔ ∃ x ∈ l₁, x ∈ l₂ := by
  simp [hitsListB, memNatB_eq_true]

def isNodupNatB : List ℕ → Bool
  | [] => true
  | x :: xs => !memNatB x xs && isNodupNatB xs

lemma isNodupNatB_eq_true (l : List ℕ) : isNodupNatB l = true ↔ l.Nodup := by
  induction l with
  | nil => simp [isNodupNatB]
  | cons x xs ih =>
    simp [isNodupNatB, memNatB_eq_false, ih]

def allBoolLists : ℕ → List (List Bool)
  | 0 => [[]]
  | k + 1 =>
    let prev := allBoolLists k
    prev.map (false :: ·) ++ prev.map (true :: ·)

lemma mem_allBoolLists (k : ℕ) (bs : List Bool) :
    bs ∈ allBoolLists k ↔ bs.length = k := by
  induction k generalizing bs with
  | zero =>
    simp only [allBoolLists, List.mem_singleton, List.length_eq_zero_iff]
  | succ k ih =>
    simp only [allBoolLists, List.mem_append, List.mem_map, ih]
    cases bs with
    | nil => simp
    | cons b tl =>
      cases b <;> simp

def allTuples (cod : List ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | k + 1 => (allTuples cod k).flatMap fun xs => cod.map fun x => x :: xs

lemma mem_allTuples (cod : List ℕ) (k : ℕ) (xs : List ℕ) :
    xs ∈ allTuples cod k ↔ xs.length = k ∧ ∀ x ∈ xs, x ∈ cod := by
  induction k generalizing xs with
  | zero =>
    simp only [allTuples, List.mem_singleton, List.length_eq_zero_iff]
    constructor
    · rintro rfl; simp
    · rintro ⟨rfl, _⟩; rfl
  | succ k ih =>
    simp only [allTuples, List.mem_flatMap, List.mem_map, ih]
    cases xs with
    | nil => simp
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq, List.mem_cons, forall_eq_or_imp]
      constructor
      · rintro ⟨xs', ⟨hlen, hmem⟩, x', hx', heq⟩
        rcases List.cons.inj heq with ⟨rfl, rfl⟩
        exact ⟨hlen, hx', hmem⟩
      · rintro ⟨hlen, hy, hys⟩
        exact ⟨ys, ⟨hlen, hys⟩, y, hy, rfl⟩

lemma nodup_allTuples {cod : List ℕ} (hcod : cod.Nodup) (k : ℕ) :
    (allTuples cod k).Nodup := by
  induction k with
  | zero => simp [allTuples]
  | succ k ih =>
    simp only [allTuples, List.nodup_flatMap]
    refine ⟨fun xs _ => hcod.map (fun _ _ h => (List.cons.inj h).1), ?_⟩
    refine ih.imp ?_
    intro xs ys hne x hx1 hx2
    rcases List.mem_map.mp hx1 with ⟨a, _, rfl⟩
    rcases List.mem_map.mp hx2 with ⟨b, _, heq⟩
    exact hne (List.cons.inj heq).2.symm

def allSublists : List ℕ → List (List ℕ)
  | [] => [[]]
  | x :: xs =>
    let rest := allSublists xs
    rest ++ rest.map (x :: ·)

lemma mem_allSublists (l A : List ℕ) : A ∈ allSublists l ↔ List.Sublist A l := by
  induction l generalizing A with
  | nil => simp [allSublists]
  | cons x xs ih =>
    simp only [allSublists, List.mem_append, List.mem_map, ih]
    constructor
    · rintro (h | ⟨A', hA', rfl⟩)
      · exact List.Sublist.cons x h
      · exact List.Sublist.cons_cons x hA'
    · intro h
      cases h with
      | cons _ h' => exact Or.inl h'
      | cons_cons _ h' => exact Or.inr ⟨_, h', rfl⟩

lemma idxOf_getElem_of_nodup {l : List ℕ} (hnd : l.Nodup) (i : ℕ) (hi : i < l.length) :
    l.idxOf (l[i]'hi) = i := by
  induction l generalizing i with
  | nil => exact absurd hi (Nat.not_lt_zero _)
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    cases i with
    | zero => simp
    | succ i' =>
      have hi' : i' < xs.length := by simpa using hi
      have hne : x ≠ xs[i']'hi' := fun heq => hnd.1 (heq ▸ List.getElem_mem hi')
      simp only [List.getElem_cons_succ, List.idxOf_cons_ne _ hne, ih hnd.2 i' hi']

def evalTuple (dom vals : List ℕ) (u : ℕ) : ℕ :=
  vals.getD (dom.idxOf u) 0

lemma evalTuple_mem_vals {dom vals : List ℕ} (hlen : vals.length = dom.length)
    {u : ℕ} (hu : u ∈ dom) :
    evalTuple dom vals u ∈ vals := by
  have hlt : dom.idxOf u < vals.length := by rw [hlen]; exact List.idxOf_lt_length_of_mem hu
  simp only [evalTuple, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  exact List.getElem_mem hlt

lemma evalTuple_map {dom : List ℕ} (_hnd : dom.Nodup) (g : ℕ → ℕ) {u : ℕ} (hu : u ∈ dom) :
    evalTuple dom (dom.map g) u = g u := by
  have hlt : dom.idxOf u < dom.length := List.idxOf_lt_length_of_mem hu
  have hlt' : dom.idxOf u < (dom.map g).length := by simpa using hlt
  simp only [evalTuple, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt', Option.getD_some,
    List.getElem_map]
  rw [List.getElem_idxOf hlt]

lemma mem_vals_iff_evalTuple {dom vals : List ℕ} (hnd : dom.Nodup)
    (hlen : vals.length = dom.length) (x : ℕ) :
    x ∈ vals ↔ ∃ u ∈ dom, evalTuple dom vals u = x := by
  constructor
  · intro hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    have hiD : i < dom.length := hlen ▸ hi
    refine ⟨dom[i]'hiD, List.getElem_mem hiD, ?_⟩
    simp only [evalTuple, idxOf_getElem_of_nodup hnd i hiD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi, Option.getD_some]
  · rintro ⟨u, hu, rfl⟩
    exact evalTuple_mem_vals hlen hu

lemma nodup_vals_iff_evalTuple_inj {dom vals : List ℕ} (hnd : dom.Nodup)
    (hlen : vals.length = dom.length) :
    vals.Nodup ↔ ∀ u ∈ dom, ∀ v ∈ dom, evalTuple dom vals u = evalTuple dom vals v → u = v := by
  rw [List.nodup_iff_injective_getElem]
  constructor
  · intro hinj u hu v hv heq
    have hiu : dom.idxOf u < vals.length := hlen ▸ List.idxOf_lt_length_of_mem hu
    have hiv : dom.idxOf v < vals.length := hlen ▸ List.idxOf_lt_length_of_mem hv
    simp only [evalTuple, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiu,
      List.getElem?_eq_getElem hiv, Option.getD_some] at heq
    have hidx : (⟨dom.idxOf u, hiu⟩ : Fin vals.length) = ⟨dom.idxOf v, hiv⟩ := hinj heq
    have hidxEq : dom.idxOf u = dom.idxOf v := congrArg Fin.val hidx
    have h1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hu)
    have h2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hv)
    rw [← h1, ← h2]
    congr 1
  · intro hinj i j hij
    have hiD : i.1 < dom.length := hlen ▸ i.2
    have hjD : j.1 < dom.length := hlen ▸ j.2
    have hevalI : evalTuple dom vals (dom[i.1]'hiD) = vals[i.1]'i.2 := by
      simp only [evalTuple, idxOf_getElem_of_nodup hnd i.1 hiD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem i.2, Option.getD_some]
    have hevalJ : evalTuple dom vals (dom[j.1]'hjD) = vals[j.1]'j.2 := by
      simp only [evalTuple, idxOf_getElem_of_nodup hnd j.1 hjD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem j.2, Option.getD_some]
    have hdomEq : dom[i.1]'hiD = dom[j.1]'hjD :=
      hinj _ (List.getElem_mem hiD) _ (List.getElem_mem hjD) (by rw [hevalI, hevalJ]; exact hij)
    have hndInj := List.nodup_iff_injective_getElem.mp hnd
    have hidxEq : (⟨i.1, hiD⟩ : Fin dom.length) = ⟨j.1, hjD⟩ :=
      hndInj hdomEq
    exact Fin.ext (congrArg (Fin.val : Fin dom.length → ℕ) hidxEq)

/-- Canonical sorted list representation of a `Finset (Fin m)`. -/
noncomputable def finsetToList (m : ℕ) (S : Finset (Fin m)) : List ℕ :=
  (List.range m).filter (fun i => @decide (∃ h : i < m, (⟨i, h⟩ : Fin m) ∈ S) (Classical.propDecidable _))

lemma finsetToList_sublist (m : ℕ) (S : Finset (Fin m)) :
    List.Sublist (finsetToList m S) (List.range m) :=
  List.filter_sublist

lemma mem_finsetToList (m : ℕ) (S : Finset (Fin m)) (i : ℕ) :
    i ∈ finsetToList m S ↔ ∃ h : i < m, (⟨i, h⟩ : Fin m) ∈ S := by
  simp only [finsetToList, List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun ⟨hi, hS⟩ => ⟨hi, hi, hS⟩⟩

lemma finsetToList_length (m : ℕ) (S : Finset (Fin m)) :
    (finsetToList m S).length = S.card := by
  have hnd : (finsetToList m S).Nodup := (List.nodup_range (n := m)).sublist (finsetToList_sublist m S)
  rw [← List.toFinset_card_of_nodup hnd]
  refine Finset.card_bij (fun x hx => ⟨x, ((mem_finsetToList m S x).mp (List.mem_toFinset.mp hx)).1⟩)
    (fun x hx => ((mem_finsetToList m S x).mp (List.mem_toFinset.mp hx)).2)
    (fun x₁ _ x₂ _ h => congrArg Fin.val h)
    (fun u hu => ⟨u.1, List.mem_toFinset.mpr ((mem_finsetToList m S u.1).mpr ⟨u.2, hu⟩), Fin.ext rfl⟩)

/-- Convert a list of naturals to a `Finset (Fin m)`. -/
def listToFinset (m : ℕ) (A : List ℕ) : Finset (Fin m) :=
  Finset.univ.filter (fun u : Fin m => memNatB u.1 A = true)

lemma mem_listToFinset (m : ℕ) (A : List ℕ) (u : Fin m) :
    u ∈ listToFinset m A ↔ u.1 ∈ A := by
  simp [listToFinset, memNatB_eq_true]

lemma listToFinset_finsetToList (m : ℕ) (S : Finset (Fin m)) :
    listToFinset m (finsetToList m S) = S := by
  ext u
  simp [mem_listToFinset, mem_finsetToList, u.2]

lemma listToFinset_card_of_sublist {m : ℕ} {A : List ℕ}
    (hsub : List.Sublist A (List.range m)) :
    (listToFinset m A).card = A.length := by
  have hnd : A.Nodup := (List.nodup_range (n := m)).sublist hsub
  rw [← List.toFinset_card_of_nodup hnd]
  symm
  refine Finset.card_bij (fun x hx => ⟨x, List.mem_range.mp (hsub.subset (List.mem_toFinset.mp hx))⟩)
    (fun x hx => (mem_listToFinset m A _).mpr (List.mem_toFinset.mp hx))
    (fun _ _ _ _ h => congrArg Fin.val h)
    (fun u hu => ⟨u.1, List.mem_toFinset.mpr ((mem_listToFinset m A u).mp hu), Fin.ext rfl⟩)

/-! #### 3.2 Concrete `FinGraph` enumeration, adjacency, and `avoidsFinB` -/

def emptyFinGraph : FinGraph where
  n := 0
  adj i := Fin.elim0 i
  symm i := Fin.elim0 i
  loopless i := Fin.elim0 i

def tryOfRaw (p : ℕ × List Bool) : Option FinGraph :=
  Encodable.decode₂ FinGraph (Encodable.encode p)

lemma tryOfRaw_toRaw (G : FinGraph) : tryOfRaw G.toRaw = some G := by
  unfold tryOfRaw
  exact Encodable.decode₂_eq_some.mpr rfl

lemma tryOfRaw_eq_some {p : ℕ × List Bool} {G : FinGraph} (h : tryOfRaw p = some G) :
    G.toRaw = p := by
  have henc : Encodable.encode G = Encodable.encode p := Encodable.decode₂_eq_some.mp h
  exact Encodable.encode_injective henc

def allFinGraphsEq (m : ℕ) : List FinGraph :=
  (allBoolLists (m * m)).filterMap fun bs => tryOfRaw (m, bs)

lemma mem_allFinGraphsEq (m : ℕ) (G : FinGraph) :
    G ∈ allFinGraphsEq m ↔ G.n = m := by
  simp only [allFinGraphsEq, List.mem_filterMap, mem_allBoolLists]
  constructor
  · rintro ⟨bs, _, hsome⟩
    have hraw := tryOfRaw_eq_some hsome
    exact congrArg Prod.fst hraw
  · rintro rfl
    refine ⟨G.toRaw.2, FinGraph.flatten_ofFn_length G.adj, ?_⟩
    exact tryOfRaw_toRaw G

def allFinGraphsLe (M : ℕ) : List FinGraph :=
  (List.range (M + 1)).flatMap allFinGraphsEq

lemma mem_allFinGraphsLe (M : ℕ) (G : FinGraph) :
    G ∈ allFinGraphsLe M ↔ G.n ≤ M := by
  simp only [allFinGraphsLe, List.mem_flatMap, List.mem_range, mem_allFinGraphsEq]
  constructor
  · rintro ⟨m, hm, rfl⟩; omega
  · intro hle; exact ⟨G.n, by omega, rfl⟩

def adjB (G : FinGraph) (i j : ℕ) : Bool :=
  decide (i < G.n) && decide (j < G.n) && G.toRaw.2.getD (i * G.n + j) false

lemma adjB_eq_true_of_fin (G : FinGraph) (i j : Fin G.n) :
    adjB G i.1 j.1 = true ↔ G.toSimpleGraph.Adj i j := by
  simp only [adjB, i.2, j.2, decide_true, Bool.true_and, FinGraph.getD_toRaw]
  rfl

def isCopyB (F G : FinGraph) (xs : List ℕ) : Bool :=
  (xs.length == F.n) &&
  isNodupNatB xs &&
  xs.all (fun v => decide (v < G.n)) &&
  (List.range F.n).all fun i =>
    (List.range F.n).all fun j =>
      !adjB F i j || adjB G (xs.getD i 0) (xs.getD j 0)

def hasCopyB (F G : FinGraph) : Bool :=
  (allTuples (List.range G.n) F.n).any (isCopyB F G)

lemma hasCopyB_eq_true (F G : FinGraph) :
    hasCopyB F G = true ↔ Nonempty (F.toSimpleGraph.Copy G.toSimpleGraph) := by
  simp only [hasCopyB, List.any_eq_true, mem_allTuples]
  constructor
  · rintro ⟨xs, ⟨hlen, hmem⟩, hcopy⟩
    simp only [isCopyB, Bool.and_eq_true, beq_iff_eq, isNodupNatB_eq_true, List.all_eq_true,
      decide_eq_true_eq, List.mem_range, Bool.or_eq_true, Bool.not_eq_true'] at hcopy
    rcases hcopy with ⟨⟨⟨_, hnd⟩, hlt⟩, hhom⟩
    let fFun : Fin F.n → Fin G.n := fun i =>
      ⟨xs.getD i.1 0, hlt _ (by
        have hi : i.1 < xs.length := by omega
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
        exact List.getElem_mem hi)⟩
    have hf_inj : Function.Injective fFun := by
      intro i j hij
      have hi : i.1 < xs.length := by omega
      have hj : j.1 < xs.length := by omega
      have h1 : xs[i.1]'hi = xs[j.1]'hj := by
        have hv := congrArg Fin.val hij
        simpa only [fFun, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
          List.getElem?_eq_getElem hj, Option.getD_some] using hv
      have hndInj := List.nodup_iff_injective_getElem.mp hnd
      have hidx : (⟨i.1, hi⟩ : Fin xs.length) = ⟨j.1, hj⟩ := hndInj h1
      exact Fin.ext (congrArg (Fin.val : Fin xs.length → ℕ) hidx)
    have hf_hom : ∀ i j : Fin F.n, F.toSimpleGraph.Adj i j → G.toSimpleGraph.Adj (fFun i) (fFun j) := by
      intro i j had
      have hF : adjB F i.1 j.1 = true := (adjB_eq_true_of_fin F i j).mpr had
      rcases hhom i.1 i.2 j.1 j.2 with hfalse | hG
      · rw [hF] at hfalse; exact nomatch hfalse
      · exact (adjB_eq_true_of_fin G (fFun i) (fFun j)).mp hG
    exact ⟨⟨⟨fFun, @hf_hom⟩, hf_inj⟩⟩
  · rintro ⟨f⟩
    let xs : List ℕ := List.ofFn fun i : Fin F.n => (f i).1
    refine ⟨xs, ⟨by simp [xs], fun x hx => ?_⟩, ?_⟩
    · rcases List.mem_ofFn.mp hx with ⟨i, rfl⟩
      exact List.mem_range.mpr (f i).2
    · simp only [isCopyB, Bool.and_eq_true, beq_iff_eq, isNodupNatB_eq_true, List.all_eq_true,
        decide_eq_true_eq, List.mem_range, Bool.or_eq_true, Bool.not_eq_true']
      refine ⟨⟨⟨by simp [xs], ?_⟩, fun v hv => ?_⟩, fun i hi j hj => ?_⟩
      · rw [List.nodup_ofFn]
        intro a b h
        exact f.injective (Fin.ext h)
      · rcases List.mem_ofFn.mp hv with ⟨k, rfl⟩; exact (f k).2
      · by_cases had : F.toSimpleGraph.Adj ⟨i, hi⟩ ⟨j, hj⟩
        · right
          have hG : G.toSimpleGraph.Adj (f ⟨i, hi⟩) (f ⟨j, hj⟩) := f.toHom.map_rel had
          have h1 : xs.getD i 0 = (f ⟨i, hi⟩).1 := by
            simp [xs, List.getD_eq_getElem?_getD, hi]
          have h2 : xs.getD j 0 = (f ⟨j, hj⟩).1 := by
            simp [xs, List.getD_eq_getElem?_getD, hj]
          rw [h1, h2]
          exact (adjB_eq_true_of_fin G _ _).mpr hG
        · left
          cases hb : adjB F i j with
          | false => rfl
          | true => exact False.elim (had ((adjB_eq_true_of_fin F ⟨i, hi⟩ ⟨j, hj⟩).mp hb))

def avoidsFinB (C : List FinGraph) (G : FinGraph) : Bool :=
  C.all (fun F => !hasCopyB F G)

lemma avoidsFinB_eq_true (C : List FinGraph) (G : FinGraph) :
    avoidsFinB C G = true ↔ AvoidsFin C G.toSimpleGraph := by
  simp only [avoidsFinB, AvoidsFin, SimpleGraph.Free, List.all_eq_true, Bool.not_eq_true']
  constructor
  · intro h F hF hne
    have hf := h F hF
    rw [(hasCopyB_eq_true F G).mpr hne] at hf
    exact nomatch hf
  · intro h F hF
    cases hb : hasCopyB F G with
    | false => rfl
    | true => exact False.elim (h F hF ((hasCopyB_eq_true F G).mp hb))

/-! #### 3.3 Concrete splits `allSplitsB` and `Primrec` of explicit bounds -/

def isValidSplitColorB (F : FinGraph) (col : List ℕ) : Bool :=
  (col.length == F.n) &&
  col.all (fun c => decide (c < 3)) &&
  col.any (fun c => c == 0) &&
  col.any (fun c => c == 2) &&
  (List.range F.n).all fun u =>
    (List.range F.n).all fun v =>
      !(col.getD u 3 == 0 && col.getD v 3 == 2) || !adjB F u v

def allSplitsB (C : List FinGraph) : List (ℕ × List ℕ) :=
  (List.range C.length).flatMap fun idx =>
    let F := C.getD idx emptyFinGraph
    ((allTuples [0, 1, 2] F.n).filter (isValidSplitColorB F)).map fun col => (idx, col)

lemma nodup_allSplitsB (C : List FinGraph) : (allSplitsB C).Nodup := by
  simp only [allSplitsB, List.nodup_flatMap]
  refine ⟨fun idx _ => ?_, ?_⟩
  · have hnd : (allTuples [0, 1, 2] (C.getD idx emptyFinGraph).n).Nodup :=
      nodup_allTuples (by decide) _
    exact (hnd.filter _).map (fun _ _ h => (Prod.mk.inj h).2)
  · refine (List.nodup_range).imp ?_
    intro i j hne p hp1 hp2
    rcases List.mem_map.mp hp1 with ⟨_, _, rfl⟩
    rcases List.mem_map.mp hp2 with ⟨_, _, heq⟩
    exact hne (Prod.mk.inj heq).1.symm

def splitToRaw {C : List FinGraph} (σ : Split C) : ℕ × List ℕ :=
  (σ.idx.1, List.ofFn fun u : Fin σ.graph.n =>
    if u ∈ σ.L then 0 else if u ∈ σ.S then 1 else 2)

lemma splitToRaw_mem (C : List FinGraph) (σ : Split C) :
    splitToRaw σ ∈ allSplitsB C := by
  simp only [allSplitsB, splitToRaw, List.mem_flatMap, List.mem_range, List.mem_map,
    List.mem_filter, mem_allTuples]
  refine ⟨σ.idx.1, σ.idx.2, _, ?_, rfl⟩
  have hget : C.getD σ.idx.1 emptyFinGraph = σ.graph := by
    simp [Split.graph, List.getD_eq_getElem?_getD, σ.idx.2]
  rw [hget]
  refine ⟨⟨by simp, fun c hc => ?_⟩, ?_⟩
  · rcases List.mem_ofFn.mp hc with ⟨u, rfl⟩
    split_ifs <;> simp
  · simp only [isValidSplitColorB, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
      List.any_eq_true, decide_eq_true_eq, List.mem_range, Bool.or_eq_true, Bool.not_eq_true']
    refine ⟨⟨⟨⟨by simp, fun c hc => ?_⟩, ?_⟩, ?_⟩, fun u hu v hv => ?_⟩
    · rcases List.mem_ofFn.mp hc with ⟨u, rfl⟩
      split_ifs <;> omega
    · obtain ⟨u, huL⟩ := σ.L_ne
      exact ⟨0, List.mem_ofFn.mpr ⟨u, by simp [huL]⟩, rfl⟩
    · obtain ⟨u, huR⟩ := σ.R_ne
      have hnotL : u ∉ σ.L := Finset.disjoint_right.mp σ.disj_LR huR
      have hnotS : u ∉ σ.S := Finset.disjoint_right.mp σ.disj_SR huR
      exact ⟨2, List.mem_ofFn.mpr ⟨u, by simp [hnotL, hnotS]⟩, rfl⟩
    · by_cases hcond : ((List.ofFn fun w : Fin σ.graph.n =>
          if w ∈ σ.L then 0 else if w ∈ σ.S then 1 else 2).getD u 3 == 0 &&
          (List.ofFn fun w : Fin σ.graph.n =>
          if w ∈ σ.L then 0 else if w ∈ σ.S then 1 else 2).getD v 3 == 2) = true
      · right
        simp only [Bool.and_eq_true, beq_iff_eq, List.getD_eq_getElem?_getD,
          List.getElem?_ofFn, hu, hv, ↓reduceDIte, Option.getD_some] at hcond
        have huL : (⟨u, hu⟩ : Fin σ.graph.n) ∈ σ.L := by
          by_contra h
          have hc1 := hcond.1
          simp only [h, ↓reduceIte] at hc1
          split_ifs at hc1 <;> omega
        have hvR : (⟨v, hv⟩ : Fin σ.graph.n) ∈ σ.R := by
          have hvNotL : (⟨v, hv⟩ : Fin σ.graph.n) ∉ σ.L := by
            intro h; have hc2 := hcond.2; simp only [h, ↓reduceIte] at hc2; omega
          have hvNotS : (⟨v, hv⟩ : Fin σ.graph.n) ∉ σ.S := by
            intro h; have hc2 := hcond.2; simp only [hvNotL, h, ↓reduceIte] at hc2; omega
          have hcov := Finset.ext_iff.mp σ.cover ⟨v, hv⟩
          simp only [Finset.mem_union, Finset.mem_univ, iff_true] at hcov
          rcases hcov with (hL | hS) | hR
          · exact False.elim (hvNotL hL)
          · exact False.elim (hvNotS hS)
          · exact hR
        cases hb : adjB σ.graph u v with
        | false => rfl
        | true => exact False.elim (σ.no_edge_LR _ huL _ hvR ((adjB_eq_true_of_fin σ.graph ⟨u, hu⟩ ⟨v, hv⟩).mp hb))
      · left; exact Bool.eq_false_iff.mpr hcond

def rawToSplit (C : List FinGraph) (s : ℕ × List ℕ) (hs : s ∈ allSplitsB C) : Split C := by
  have hs' : s.1 < C.length ∧
      s.2.length = (C[s.1]'(by
        simp only [allSplitsB, List.mem_flatMap, List.mem_range, List.mem_map] at hs
        rcases hs with ⟨idx, hidx, _, _, heq⟩
        exact (Prod.mk.inj heq).1 ▸ hidx)).n ∧
      isValidSplitColorB (C.getD s.1 emptyFinGraph) s.2 = true := by
    simp only [allSplitsB, List.mem_flatMap, List.mem_range, List.mem_map,
      List.mem_filter, mem_allTuples] at hs
    rcases hs with ⟨idx, hidx, col, ⟨⟨hlen, _⟩, hval⟩, heq⟩
    rcases Prod.mk.inj heq with ⟨hidxEq, hcolEq⟩
    subst hidxEq; subst hcolEq
    have hget : C.getD s.1 emptyFinGraph = C[s.1]'hidx := by
      simp [List.getD_eq_getElem?_getD, hidx]
    exact ⟨hidx, hget ▸ hlen, hval⟩
  have hidx : s.1 < C.length := hs'.1
  have hget : C.getD s.1 emptyFinGraph = C[s.1]'hidx := by
    simp [List.getD_eq_getElem?_getD, hidx]
  have hval := hs'.2.2
  rw [hget] at hval
  simp only [isValidSplitColorB, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.any_eq_true, decide_eq_true_eq, List.mem_range, Bool.or_eq_true, Bool.not_eq_true'] at hval
  rcases hval with ⟨⟨⟨⟨hlen, hlt3⟩, hhas0⟩, hhas2⟩, hnoE⟩
  let idx : Fin C.length := ⟨s.1, hidx⟩
  let L : Finset (Fin (C[idx]).n) := Finset.univ.filter fun u => s.2.getD u.1 3 = 0
  let S : Finset (Fin (C[idx]).n) := Finset.univ.filter fun u => s.2.getD u.1 3 = 1
  let R : Finset (Fin (C[idx]).n) := Finset.univ.filter fun u => s.2.getD u.1 3 = 2
  refine ⟨idx, L, S, R, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]; intro u h1 h2
    simp only [L, S, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  · rw [Finset.disjoint_left]; intro u h1 h2
    simp only [L, R, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  · rw [Finset.disjoint_left]; intro u h1 h2
    simp only [S, R, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  · ext u
    simp only [L, S, R, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have hu : u.1 < s.2.length := hlen.symm ▸ u.2
    have hlt : s.2.getD u.1 3 < 3 := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu, Option.getD_some]
      exact hlt3 _ (List.getElem_mem hu)
    omega
  · rcases hhas0 with ⟨c, hc, rfl⟩
    obtain ⟨i, hi, hci⟩ := List.mem_iff_getElem.mp hc
    refine ⟨⟨i, hlen ▸ hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, hci]
  · rcases hhas2 with ⟨c, hc, rfl⟩
    obtain ⟨i, hi, hci⟩ := List.mem_iff_getElem.mp hc
    refine ⟨⟨i, hlen ▸ hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, hci]
  · intro u huL v hvR had
    simp only [L, R, Finset.mem_filter, Finset.mem_univ, true_and] at huL hvR
    rcases hnoE u.1 u.2 v.1 v.2 with hfalse | hnotAdj
    · rw [Bool.and_eq_false_iff, beq_eq_false_iff_ne, beq_eq_false_iff_ne] at hfalse
      rcases hfalse with h1 | h2
      · exact h1 huL
      · exact h2 hvR
    · have ht : adjB C[s.1] u.1 v.1 = true := (adjB_eq_true_of_fin C[idx] u v).mpr had
      rw [ht] at hnotAdj
      exact nomatch hnotAdj

def rawSplitEquiv (C : List FinGraph) : Split C ≃ { s : ℕ × List ℕ // s ∈ allSplitsB C } where
  toFun σ := ⟨splitToRaw σ, splitToRaw_mem C σ⟩
  invFun s := rawToSplit C s.1 s.2
  left_inv σ := by
    rw [Split.ext_iff]
    have hgetD : ∀ u : Fin (C[σ.idx]).n,
        (splitToRaw σ).2.getD u.1 3 = if u ∈ σ.L then 0 else if u ∈ σ.S then 1 else 2 := by
      intro u
      have hu : u.1 < σ.graph.n := u.2
      simp only [splitToRaw, Split.graph, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
        hu, ↓reduceDIte, Option.getD_some]
    refine ⟨Fin.ext rfl, ?_, ?_, ?_⟩
    · ext u
      simp only [Finset.mem_map, rawToSplit, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨a, ha, hau⟩
        have haEq : a = u := Fin.ext (congrArg Fin.val hau)
        subst haEq
        rw [hgetD a] at ha
        split_ifs at ha with h1 h2
        all_goals first | assumption | omega
      · intro huL
        refine ⟨u, ?_, Fin.ext rfl⟩
        rw [hgetD u]
        simp [huL]
    · ext u
      simp only [Finset.mem_map, rawToSplit, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨a, ha, hau⟩
        have haEq : a = u := Fin.ext (congrArg Fin.val hau)
        subst haEq
        rw [hgetD a] at ha
        split_ifs at ha with h1 h2
        all_goals first | assumption | omega
      · intro huS
        have hnotL : u ∉ σ.L := Finset.disjoint_right.mp σ.disj_LS huS
        refine ⟨u, ?_, Fin.ext rfl⟩
        rw [hgetD u]
        simp [hnotL, huS]
    · ext u
      simp only [Finset.mem_map, rawToSplit, Finset.mem_filter, Finset.mem_univ, true_and]
      have hcov := Finset.ext_iff.mp σ.cover u
      simp only [Finset.mem_union, Finset.mem_univ, iff_true] at hcov
      constructor
      · rintro ⟨a, ha, hau⟩
        have haEq : a = u := Fin.ext (congrArg Fin.val hau)
        subst haEq
        rw [hgetD a] at ha
        split_ifs at ha with h1 h2
        all_goals (first
          | omega
          | (rcases hcov with (h | h) | h
             · exact absurd h h1
             · exact absurd h h2
             · exact h))
      · intro huR
        have hnotL : u ∉ σ.L := Finset.disjoint_right.mp σ.disj_LR huR
        have hnotS : u ∉ σ.S := Finset.disjoint_right.mp σ.disj_SR huR
        refine ⟨u, ?_, Fin.ext rfl⟩
        rw [hgetD u]
        simp [hnotL, hnotS]
  right_inv s := by
    rcases s with ⟨⟨idx, col⟩, hs⟩
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · have hs' := hs
      simp only [allSplitsB, List.mem_flatMap, List.mem_range, List.mem_map,
        List.mem_filter, mem_allTuples] at hs'
      rcases hs' with ⟨idx', hidx, col', ⟨⟨hlen, _⟩, hval⟩, heq⟩
      rcases Prod.mk.inj heq with ⟨h1, h2⟩
      subst h1; subst h2
      have hget : C.getD idx' emptyFinGraph = C[idx']'hidx := by
        simp [List.getD_eq_getElem?_getD, hidx]
      rw [hget] at hlen hval
      simp only [isValidSplitColorB, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
        decide_eq_true_eq] at hval
      apply List.ext_getElem
      · simp [splitToRaw, rawToSplit, hlen]
      · intro i hi1 hi2
        have hlt3 : col'[i]'hi2 < 3 := hval.1.1.1.2 _ (List.getElem_mem hi2)
        have hgetI : col'.getD i 3 = col'[i]'hi2 := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2, Option.getD_some]
        dsimp only [splitToRaw, rawToSplit, Split.graph] at hi1 ⊢
        rw [List.getElem_ofFn]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hgetI]
        split_ifs <;> omega

lemma numSplits_eq_length (C : List FinGraph) :
    Split.numSplits C = (allSplitsB C).length := by
  unfold Split.numSplits
  rw [Fintype.card_congr (rawSplitEquiv C)]
  have hnd : (allSplitsB C).Nodup := nodup_allSplitsB C
  rw [← List.toFinset_card_of_nodup hnd, ← Fintype.card_coe]
  exact Fintype.card_congr
    { toFun := fun x => ⟨x.1, List.mem_toFinset.mpr x.2⟩
      invFun := fun x => ⟨x.1, List.mem_toFinset.mp x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

end ComputableTree

end CFree
