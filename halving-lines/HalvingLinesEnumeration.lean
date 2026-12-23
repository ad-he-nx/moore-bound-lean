module

public import HalvingLinesRound0
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.List.FinRange
public import Mathlib.Tactic.FinCases

@[expose] public section

set_option backward.privateInPublic true


namespace HalvingLines

open scoped BigOperators

/-- For each element of the list, sum the value computed from that element and
its remaining suffix. -/
def sumOverSuffixes (f : α → List α → ℕ) : List α → ℕ
  | [] => 0
  | a :: rest => f a rest + sumOverSuffixes f rest

def sumPairs (f : α → α → ℕ) (xs : List α) : ℕ :=
  sumOverSuffixes (fun a afterA => sumOverSuffixes (fun b _ => f a b) afterA) xs

def sumQuadruples (f : α → α → α → α → ℕ) (xs : List α) : ℕ :=
  sumOverSuffixes (fun a afterA =>
    sumOverSuffixes (fun b afterB =>
      sumOverSuffixes (fun c afterC =>
        sumOverSuffixes (fun d _ => f a b c d) afterC) afterB) afterA) xs

private theorem sumOverSuffixes_map (g : α → β) (f : β → List β → ℕ) (xs : List α) :
    sumOverSuffixes f (xs.map g) = sumOverSuffixes (fun x rest => f (g x) (rest.map g)) xs := by
  induction xs <;> simp [sumOverSuffixes, *]

theorem sumQuadruples_map (g : α → β) (f : β → β → β → β → ℕ) (xs : List α) :
    sumQuadruples f (xs.map g) = sumQuadruples (fun a b c d => f (g a) (g b) (g c) (g d)) xs := by
  simp only [sumQuadruples, sumOverSuffixes_map]

private theorem sumOverSuffixes_eq [LinearOrder α] (xs : List α)
    (sorted : xs.Pairwise (· < ·)) (f : α → List α → ℕ) :
    sumOverSuffixes f xs = ∑ x ∈ xs.toFinset, f x (xs.filter fun y => decide (x < y)) := by
  induction xs with
  | nil => simp [sumOverSuffixes]
  | cons a xs ih =>
    obtain ⟨after, sorted⟩ := List.pairwise_cons.mp sorted
    have ha : a ∉ xs.toFinset := by
      intro hm
      exact (lt_irrefl a) (after a (List.mem_toFinset.mp hm))
    have hfilter : xs.filter (fun y => decide (a < y)) = xs := by
      apply List.filter_eq_self.mpr
      intro x hx
      exact decide_eq_true (after x hx)
    simp only [sumOverSuffixes, ih sorted, List.toFinset_cons, Finset.sum_insert ha,
      List.filter_cons, lt_irrefl, decide_false, Bool.false_eq_true, ite_false, hfilter]
    congr 1
    apply Finset.sum_congr rfl
    intro x hx
    simp [not_lt_of_gt (after x (List.mem_toFinset.mp hx))]

private theorem sumLeaves_eq [LinearOrder α] (xs : List α)
    (sorted : xs.Pairwise (· < ·)) (f : α → ℕ) :
    sumOverSuffixes (fun x _ => f x) xs = ∑ x ∈ xs.toFinset, f x :=
  sumOverSuffixes_eq xs sorted _

theorem sumPairs_eq [LinearOrder α] (xs : List α) (sorted : xs.Pairwise (· < ·))
    (f : α → α → ℕ) :
    sumPairs f xs = ∑ a ∈ xs.toFinset, ∑ b ∈ xs.toFinset.filter (fun b => a < b), f a b := by
  rw [sumPairs, sumOverSuffixes_eq xs sorted]
  apply Finset.sum_congr rfl
  intro a _
  rw [sumLeaves_eq _ (sorted.filter _), List.toFinset_filter]
  simp only [decide_eq_true_eq]

abbrev Quad (α : Type) := Σ _ : α, Σ _ : α, Σ _ : α, α

def sortedQuads [LinearOrder α] (s : Finset α) : Finset (Quad α) :=
  s.sigma fun a =>
    let afterA := s.filter fun x => a < x
    afterA.sigma fun b =>
      let afterB := afterA.filter fun x => b < x
      afterB.sigma fun c => afterB.filter fun x => c < x

theorem sumQuadruples_eq [LinearOrder α] (xs : List α)
    (sorted : xs.Pairwise (· < ·)) (f : α → α → α → α → ℕ) :
    sumQuadruples f xs = ∑ q ∈ sortedQuads xs.toFinset, f q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  simp only [sumQuadruples, sortedQuads, Finset.sum_sigma]
  rw [sumOverSuffixes_eq xs sorted]
  apply Finset.sum_congr rfl
  intro a _
  let afterA := xs.filter fun x => decide (a < x)
  have ha : afterA.toFinset = xs.toFinset.filter (fun x => a < x) := by
    simp [afterA, List.toFinset_filter]
  rw [← ha, sumOverSuffixes_eq afterA (sorted.filter _)]
  apply Finset.sum_congr rfl
  intro b _
  let afterB := afterA.filter fun x => decide (b < x)
  have hb : afterB.toFinset = afterA.toFinset.filter (fun x => b < x) := by
    simp [afterB, List.toFinset_filter]
  rw [← hb, sumOverSuffixes_eq afterB ((sorted.filter _).filter _)]
  apply Finset.sum_congr rfl
  intro c _
  rw [sumLeaves_eq _ (((sorted.filter _).filter _).filter _), List.toFinset_filter]
  simp only [decide_eq_true_eq]
  rfl

/-- Canonical pairs of edges with four distinct endpoint labels. -/
def disjointEdgePairs (n : ℕ) : Finset (Edge n × Edge n) :=
  ((edges n).product (edges n)).filter fun (ab, cd) =>
    ab.1 < cd.1 ∧ ab.2 ≠ cd.1 ∧ ab.2 ≠ cd.2

theorem mem_sortedQuads {n : ℕ} (a b c d : Fin n) :
    (⟨a, b, c, d⟩ : Quad (Fin n)) ∈ sortedQuads Finset.univ ↔
      a < b ∧ b < c ∧ c < d := by
  simp only [sortedQuads, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and]
  omega

theorem mem_disjointEdgePairs {n : ℕ} (a b c d : Fin n) :
    ((a, b), (c, d)) ∈ disjointEdgePairs n ↔
      a < b ∧ c < d ∧ a < c ∧ b ≠ c ∧ b ≠ d := by
  simp [disjointEdgePairs, edges, and_assoc]

private def pairFromQuad {n : ℕ} : Quad (Fin n) × Fin 3 → Edge n × Edge n
  | (⟨a, b, c, d⟩, p) =>
    if p = 0 then ((a, b), (c, d))
    else if p = 1 then ((a, c), (b, d))
    else ((a, d), (b, c))

private def quadFromPair {n : ℕ} : Edge n × Edge n → Quad (Fin n) × Fin 3
  | ((a, b), (c, d)) =>
    if b < c then (⟨a, b, c, d⟩, 0)
    else if b < d then (⟨a, c, b, d⟩, 1)
    else (⟨a, c, d, b⟩, 2)

/-- Testing the three pairings of each increasing quadruple is the same sum
as testing each canonical pair of disjoint edges once. -/
theorem sumCrossingPairings {n : ℕ} (weight : Edge n × Edge n → ℕ) :
    sumQuadruples (fun a b c d =>
      weight ((a, b), (c, d)) + weight ((a, c), (b, d)) + weight ((a, d), (b, c)))
      (List.finRange n) = ∑ e ∈ disjointEdgePairs n, weight e := by
  rw [sumQuadruples_eq _ (List.pairwise_lt_finRange _), List.toFinset_finRange]
  let source := (sortedQuads (Finset.univ : Finset (Fin n))) ×ˢ (Finset.univ : Finset (Fin 3))
  calc
    _ = ∑ q ∈ source, weight (pairFromQuad q) := by
      simp only [source, Finset.sum_product]
      apply Finset.sum_congr rfl
      rintro ⟨a, b, c, d⟩ _
      simp [Fin.sum_univ_three, pairFromQuad]
    _ = _ := by
      apply Finset.sum_nbij' pairFromQuad quadFromPair
      · rintro ⟨⟨a, b, c, d⟩, p⟩ h
        simp only [source, Finset.mem_product, Finset.mem_univ, and_true, mem_sortedQuads] at h
        rcases h with ⟨hab, hbc, hcd⟩
        fin_cases p <;> simp [pairFromQuad, mem_disjointEdgePairs] <;> omega
      · rintro ⟨⟨a, b⟩, c, d⟩ h
        rcases (mem_disjointEdgePairs a b c d).mp h with ⟨hab, hcd, hac, hbc, hbd⟩
        by_cases h₁ : b < c
        · simp [quadFromPair, h₁, source, mem_sortedQuads, hab, hcd]
        · by_cases h₂ : b < d
          · simp [quadFromPair, h₁, h₂, source, mem_sortedQuads, hac, show c < b by omega]
          · simp [quadFromPair, h₁, h₂, source, mem_sortedQuads, hac, hcd, show d < b by omega]
      · rintro ⟨⟨a, b, c, d⟩, p⟩ h
        simp only [source, Finset.mem_product, Finset.mem_univ, and_true, mem_sortedQuads] at h
        rcases h with ⟨hab, hbc, hcd⟩
        fin_cases p <;> simp [pairFromQuad, quadFromPair, hbc, hcd,
          not_lt_of_gt hbc, not_lt_of_gt hcd, not_lt_of_gt (lt_trans hbc hcd)]
      · rintro ⟨⟨a, b⟩, c, d⟩ _
        by_cases h₁ : b < c
        · simp [quadFromPair, h₁, pairFromQuad]
        · by_cases h₂ : b < d <;> simp [quadFromPair, h₁, h₂, pairFromQuad]
      · intros
        rfl

end HalvingLines
