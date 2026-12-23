module
-- Adapted from Qiyuan (Alex) Gu’s CFree for Lean 4.35.0. See NOTICE.md and licenses/Apache-2.0.txt.

public import UP0533.Shapes
public import CFree.Theorem2.TM2ToCounter
public import Mathlib.Combinatorics.SimpleGraph.Diam

@[expose] public section


/-!
# Radius and clique bounds after forming quotients

The list-to-matrix calculation below is taken from Q. Gu's
CFree/Theorem2/CliqueEncoding.lean (Apache-2.0). We use it to exhibit
a surjective map preserving each positive edge of a raw diagram.
-/

namespace UP0533
open SimpleGraph CFree

/-- A specified copy of the complete graph, without any ambient choice of labels. -/
def HasClique (F : CFree.FinGraph) (s : ℕ) :=
  ∃ f : Fin s ↪ Fin F.n, ∀ i j, i ≠ j → F.toSimpleGraph.Adj (f i) (f j)

def Restricted (s : ℕ) (F : CFree.FinGraph) :=
  F.Connected ∧ F.HasEdge ∧ HasClique F s ∧
    F.toSimpleGraph.radius ≤ 3 ∧ F.toSimpleGraph.ediam ≤ 6

namespace Geometry

private lemma list_flatMap_eq_flatten_map {α β : Type*} (l : List α) (f : α → List β) :
    l.flatMap f = (l.map f).flatten := by
  induction l with
  | nil => rfl
  | cons a xs ih => simp [ih]

private lemma buildRawGraph_getD (edges : List (ℕ × ℕ)) (k : ℕ) (f : List ℕ)
    (i j : ℕ) (hi : i < k) (hj : j < k) (d : Bool) :
    (buildRawGraph edges k f).2.getD (i * k + j) d =
      listAny (fun e =>
        (listGetDNat f e.1 == i && listGetDNat f e.2 == j) ||
        (listGetDNat f e.1 == j && listGetDNat f e.2 == i)) edges := by
  let g : ℕ → ℕ → Bool := fun a b =>
    listAny (fun e =>
      (listGetDNat f e.1 == a && listGetDNat f e.2 == b) ||
      (listGetDNat f e.1 == b && listGetDNat f e.2 == a)) edges
  have hflat : (buildRawGraph edges k f).2 =
      ((List.range k).map fun a => (List.range k).map fun b => g a b).flatten := by
    exact list_flatMap_eq_flatten_map (List.range k) (fun a => (List.range k).map fun b => g a b)
  have hlen_row : ∀ x ∈ ((List.range k).map fun a => (List.range k).map fun b => g a b),
      x.length = k := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨a, _, rfl⟩
    simp
  have htot_len : ((List.range k).map fun a => (List.range k).map fun b => g a b).flatten.length =
      k * k := by
    rw [List.length_flatten]
    have hmap : (((List.range k).map fun a => (List.range k).map fun b => g a b).map List.length) =
        List.replicate k k := by
      apply List.ext_getElem
      · simp
      · intro idx h1 h2; simp
    rw [hmap, List.sum_replicate, smul_eq_mul]
  have hlt : i * k + j < ((List.range k).map fun a => (List.range k).map fun b => g a b).flatten.length := by
    rw [htot_len]
    calc i * k + j < i * k + k := Nat.add_lt_add_left hj _
      _ = (i + 1) * k := by ring
      _ ≤ k * k := Nat.mul_le_mul_right k hi
  rw [hflat, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
  have hstep := FinGraph.getElem_flatten_uniform
    ((List.range k).map fun a => (List.range k).map fun b => g a b) k (by omega)
    hlen_row i j (by simp [hi]) hj hlt
  simpa using hstep

theorem projection {D : RawDiagram} {F : CFree.FinGraph}
    (hF : F ∈ rawDiagramToFinGraphs D) (hne : F.HasEdge) :
    ∃ p : ℕ → Fin F.n, (∀ v, ∃ i < D.1, p i = v) ∧
      ∀ x y, (x,y) ∈ D.2.1 → F.toSimpleGraph.Adj (p x) (p y) := by
  obtain ⟨q, hq, hF⟩ := List.mem_flatMap.mp hF
  unfold rawGraphToFinGraphList at hF
  split at hF
  case isFalse => contradiction
  case isTrue hvalid =>
    obtain rfl := List.mem_singleton.mp hF
    obtain ⟨k, _, hk⟩ := List.mem_flatMap.mp hq
    obtain ⟨f, hf, hq⟩ := List.mem_flatMap.mp hk
    obtain ⟨hlen, hlt⟩ := mem_allLists.mp hf
    cases hv : validQuotient D.2.1 D.2.2 k f with
    | false => simp [hv] at hq
    | true =>
      simp only [hv, Bool.cond_true, List.mem_singleton] at hq
      subst q
      obtain ⟨u, _, _⟩ := hne
      have hk0 : 0 < k := Nat.zero_lt_of_lt (show u.val < k from u.isLt)
      have good (i : ℕ) : listGetDNat f i < k := by
        by_cases hi : i < f.length
        · simpa [listGetDNat,hi] using hlt _ (List.getElem_mem hi)
        · simpa [listGetDNat,Nat.le_of_not_gt hi] using hk0
      let p : ℕ → Fin k := fun i => ⟨listGetDNat f i, good i⟩
      refine ⟨p, ?_, ?_⟩
      · intro v
        unfold validQuotient at hv
        simp only [Bool.and_eq_true] at hv
        have hsurj := hv.1.1
        rw [listAll_eq_true] at hsurj
        obtain ⟨a, ha, e⟩ := (listAny_eq_true _ _).mp
          (hsurj v.val (List.mem_range.mpr v.isLt))
        obtain ⟨i, hi, hval⟩ := List.getElem_of_mem ha
        refine ⟨i, by omega, Fin.ext ?_⟩
        change listGetDNat f i = v.val
        simpa [listGetDNat, hi, hval] using (beq_iff_eq.mp e)
      · intro x y he
        change (buildRawGraph D.2.1 k f).2.getD ((p x).val * k + (p y).val) false = true
        rw [buildRawGraph_getD _ k f _ _ (p x).isLt (p y).isLt false, listAny_eq_true]
        exact ⟨(x,y),he,by simp [p]⟩

theorem bounds {D : RawDiagram} {m s : ℕ} (h : Shape D m) (hs : s ≤ m)
    {F : CFree.FinGraph} (hf : F ∈ rawDiagramToFinGraphs D)
    (hc : F.Connected ∧ F.HasEdge) : Restricted s F := by
  obtain ⟨p,sur,edge⟩ := projection hf hc.2
  obtain ⟨b,c,hub⟩ := h
  have step {x y : ℕ} (hn : Near D.2.1 x y) :
      F.toSimpleGraph.edist (p x) (p y) ≤ 1 := by
    apply edist_le_one_iff_adj_or_eq.mpr
    rcases hn with rfl | e | e
    · exact .inr rfl
    · exact .inl (edge _ _ e)
    · exact .inl (edge _ _ e).symm
  have radius : F.toSimpleGraph.radius ≤ 3 := by
    apply le_trans (radius_le_eccent (u := p c))
    apply (eccent_le_iff _ _).mpr
    intro v
    obtain ⟨x, hx, rfl⟩ := sur v
    obtain ⟨i,j,hi,hij,hj⟩ := hub x hx
    refine le_trans (SimpleGraph.edist_triangle (v := p i)) ?_
    have ij := (SimpleGraph.edist_triangle (u := p i) (v := p j) (w := p x)
      (G := F.toSimpleGraph)).trans (add_le_add (step hij) (step hj))
    exact (add_le_add (step hi) ij).trans (by norm_num)
  refine ⟨hc.1, hc.2, ?_, radius,
    ediam_le_two_mul_radius.trans ((mul_le_mul_right radius 2).trans (by norm_num))⟩
  have e (i j : Fin s) (hij : i < j) : F.toSimpleGraph.Adj (p i.val) (p j.val) := by
    apply edge
    apply b
    exact mem_rawCliqueEdges.mpr ⟨i.val,j.val,lt_of_lt_of_le i.isLt hs,
      lt_of_lt_of_le j.isLt hs,hij,by simp⟩
  have adj (i j : Fin s) (hij : i ≠ j) : F.toSimpleGraph.Adj (p i.val) (p j.val) := by
    rcases lt_or_gt_of_ne hij with h' | h'
    · exact e i j h'
    · exact (e j i h').symm
  exact ⟨⟨fun i => p i.val, fun i j he => by
    by_contra hn
    exact (adj i j hn).ne he⟩, adj⟩

theorem machine_bounds (M : CounterMachine) {s : ℕ} (hs : s ≤ cliqueSize M) :
    ∀ F ∈ encodeMachine M, Restricted s F := by
  intro F hF
  obtain ⟨D, hD, hf⟩ := List.mem_flatMap.mp hF
  exact bounds (machine_shape M D hD) hs hf (encodeMachine_connected M F hF)

/-- The initial chain of increments has one edge for each unit in the program code. -/
theorem code_le_clique (e : ℕ) : e ≤ cliqueSize (univTreeMachine e) := by
  have h : e ≤ (univTreeMachine e).arrows.length := by
    simp only [univTreeMachine, List.length_append, List.length_map, univSubArrows_length]
    omega
  unfold cliqueSize outEdgeBound
  generalize weightBound (univTreeMachine e) = w
  generalize (univTreeMachine e).arrows.length = a at *
  have sq : w+a+1 ≤ (w+a+1)^2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_right _ (by omega)
  omega

end Geometry
end UP0533
