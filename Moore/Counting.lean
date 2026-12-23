module

public import Moore.Statements
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

set_option backward.isDefEq.respectTransparency false


open scoped BigOperators
open Matrix

namespace Moore

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A short path has no immediate reversal. The last two alternatives record exactly the
inequalities needed at lengths two and three. -/
private theorem shortWalkCases (h : DiameterAtMostThree G) (u v : V) :
    u = v ∨ G.Adj u v ∨
      (∃ a, G.Adj u a ∧ G.Adj a v ∧ u ≠ v) ∨
      (∃ a b, G.Adj u a ∧ G.Adj a b ∧ G.Adj b v ∧ b ≠ u ∧ a ≠ v) := by
  obtain ⟨p, hp⟩ := h u v
  have hlen := p.length_bypass_le.trans hp
  have hn := p.bypass_isPath.support_nodup
  generalize p.bypass = q at hlen hn
  cases q with
  | nil => exact Or.inl rfl
  | cons huv q =>
    cases q with
    | nil => exact Or.inr (Or.inl huv)
    | cons hvw q =>
      cases q with
      | nil =>
        simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
          List.nodup_cons, List.mem_cons, List.mem_singleton, List.not_mem_nil, not_or, not_false_eq_true, and_true] at hn
        exact Or.inr (Or.inr (Or.inl ⟨_, huv, hvw, hn.1.2⟩))
      | cons hwx q =>
        cases q with
        | nil =>
          simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
            List.nodup_cons, List.mem_cons, List.mem_singleton, List.not_mem_nil, not_or, not_false_eq_true, and_true] at hn
          exact Or.inr (Or.inr (Or.inr ⟨_, _, huv, hvw, hwx, Ne.symm hn.1.2.1, hn.2.1.2⟩))
        | cons _ _ =>
          simp only [SimpleGraph.Walk.length_cons] at hlen
          omega

private theorem card_erase_neighbor_le {d : ℕ} (h : ∀ v, G.degree v ≤ d)
    {u v : V} (huv : G.Adj u v) : ((G.neighborFinset v).erase u).card ≤ d - 1 := by
  rw [Finset.card_erase_of_mem (G.mem_neighborFinset v u |>.2 huv.symm)]
  exact Nat.sub_le_sub_right (h v) 1

/-- Every vertex is the endpoint of a rooted nonbacktracking walk of length at most three.
The first step has at most `degree u` choices; every further step has at most `d - 1`. -/
theorem card_le_rooted_bound {d : ℕ} (hdegree : ∀ v, G.degree v ≤ d)
    (hdiam : DiameterAtMostThree G) (u : V) :
    Fintype.card V ≤ 1 + G.degree u * (1 + (d - 1) + (d - 1)^2) := by
  let r := d - 1
  let S₁ := G.neighborFinset u
  let S₂ := S₁.biUnion fun a => (G.neighborFinset a).erase u
  let S₃ := S₁.biUnion fun a =>
    ((G.neighborFinset a).erase u).biUnion fun b => (G.neighborFinset b).erase a
  have hcover : (Finset.univ : Finset V) ⊆ {u} ∪ S₁ ∪ S₂ ∪ S₃ := by
    intro v _
    rcases shortWalkCases hdiam u v with huv | huv | ⟨a, hua, hav, huv⟩ |
      ⟨a, b, hua, hab, hbv, hbu, hav⟩
    · simp [huv]
    · simp [S₁, huv]
    · simp only [Finset.mem_union, S₂, Finset.mem_biUnion, S₁, Finset.mem_erase,
        SimpleGraph.mem_neighborFinset]
      exact Or.inl (Or.inr ⟨a, hua, huv.symm, hav⟩)
    · simp only [Finset.mem_union, S₃, Finset.mem_biUnion, S₁, Finset.mem_erase,
        SimpleGraph.mem_neighborFinset]
      exact Or.inr ⟨a, hua, b, ⟨hbu, hab⟩, hav.symm, hbv⟩
  have h₂ : S₂.card ≤ S₁.card * r := by
    apply Finset.card_biUnion_le_card_mul
    intro a ha
    exact card_erase_neighbor_le hdegree (G.mem_neighborFinset u a |>.1 ha)
  have h₃ : S₃.card ≤ S₁.card * r^2 := by
    apply Finset.card_biUnion_le_card_mul
    intro a ha
    have ha' := card_erase_neighbor_le hdegree (G.mem_neighborFinset u a |>.1 ha)
    have hb' : (((G.neighborFinset a).erase u).biUnion
        fun b => (G.neighborFinset b).erase a).card ≤ ((G.neighborFinset a).erase u).card * r := by
      apply Finset.card_biUnion_le_card_mul
      intro b hb
      exact card_erase_neighbor_le hdegree
        (G.mem_neighborFinset a b |>.1 (Finset.mem_of_mem_erase hb))
    exact hb'.trans (by rw [pow_two]; exact Nat.mul_le_mul_right r ha')
  calc
    Fintype.card V ≤ ({u} ∪ S₁ ∪ S₂ ∪ S₃).card := Finset.card_le_card hcover
    _ ≤ 1 + S₁.card + S₂.card + S₃.card := by
      have h₁₂ := Finset.card_union_le ({u} ∪ S₁) S₂
      have h₀₁ := Finset.card_union_le ({u} : Finset V) S₁
      have h₁₂₃ := Finset.card_union_le ({u} ∪ S₁ ∪ S₂) S₃
      rw [Finset.card_singleton] at h₀₁
      omega
    _ ≤ 1 + G.degree u * (1 + r + r^2) := by
      change 1 + S₁.card + S₂.card + S₃.card ≤ 1 + S₁.card * (1 + r + r^2)
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
      omega

theorem card_le_mooreBound [Nonempty V] {d : ℕ} (hdegree : ∀ v, G.degree v ≤ d)
    (hdiam : DiameterAtMostThree G) : Fintype.card V ≤ mooreBound d := by
  obtain ⟨u⟩ := ‹Nonempty V›
  exact (card_le_rooted_bound hdegree hdiam u).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (hdegree u)) 1)

/-- A vertex of degree below the cap costs an entire branch of the rooted Moore bound. -/
theorem regular_of_small_deficit {d : ℕ} (hdegree : ∀ v, G.degree v ≤ d)
    (hdiam : DiameterAtMostThree G)
    (hs : deficit d (Fintype.card V) < (1 + (d - 1) + (d - 1)^2 : ℕ)) :
    G.IsRegularOfDegree d := by
  intro u
  apply le_antisymm (hdegree u)
  by_contra! hlt
  let m := 1 + (d - 1) + (d - 1)^2
  have hmul : (G.degree u + 1) * m ≤ d * m := Nat.mul_le_mul_right m (by omega)
  rw [Nat.add_mul, Nat.one_mul] at hmul
  have hc : Fintype.card V ≤ 1 + G.degree u * m := card_le_rooted_bound hdegree hdiam u
  have hn : Fintype.card V + m ≤ mooreBound d := by
    change Fintype.card V + m ≤ 1 + d * m
    omega
  have hr : (Fintype.card V : ℝ) + (m : ℝ) ≤ (mooreBound d : ℝ) := by exact_mod_cast hn
  change (mooreBound d : ℝ) - (Fintype.card V : ℝ) < (m : ℝ) at hs
  linarith

/-- The diameter-three Moore polynomial, evaluated at a real scalar. -/
def cubic (r x : ℝ) : ℝ := x^3 + x^2 - (2*r)*x - r

/-- The same polynomial evaluated at a square matrix. -/
def cubicMatrix (r : ℝ) (A : Matrix V V ℝ) : Matrix V V ℝ :=
  A^3 + A^2 - (2*r) • A - r • 1

theorem cubic_at_degree {d : ℕ} (hd : 1 ≤ d) :
    cubic ((d : ℝ) - 1) d = mooreBound d := by
  have hc : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    simpa only [Nat.cast_one] using (Nat.cast_sub (R := ℝ) hd)
  simp only [cubic, mooreBound, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_pow, hc]
  ring

/-- The number of length-two walks with no immediate reversal, viewed in `ℝ`. -/
def nonbacktrackingTwo (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) : ℝ :=
  if u = v then 0 else (G.adjMatrix ℝ * G.adjMatrix ℝ) u v

/-- The number of length-three walks with no immediate reversal, viewed in `ℝ`. -/
def nonbacktrackingThree (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) : ℝ :=
  ∑ a ∈ (G.neighborFinset u).erase v, ∑ b ∈ (G.neighborFinset v).erase u,
    G.adjMatrix ℝ a b

/-- At length two a nonbacktracking walk is specified by its common neighbor and
the condition that its endpoints differ. -/
theorem nonbacktrackingTwo_eq_card (u v : V) :
    nonbacktrackingTwo G u v = if u = v then 0 else
      (((G.neighborFinset u).filter fun a => G.Adj a v).card : ℝ) := by
  by_cases h : u = v
  · simp [nonbacktrackingTwo, h]
  · rw [nonbacktrackingTwo, if_neg h, if_neg h, SimpleGraph.adjMatrix_mul_apply]
    simp only [SimpleGraph.adjMatrix_apply, ← Finset.sum_filter, Finset.sum_const,
      nsmul_eq_mul, mul_one]

/-- At length three a nonbacktracking walk is specified by the pair of intermediate
vertices. Erasing the two reversal choices still permits a triangle to close. -/
theorem nonbacktrackingThree_eq_card (u v : V) :
    nonbacktrackingThree G u v =
      (((((G.neighborFinset u).erase v) ×ˢ ((G.neighborFinset v).erase u)).filter
        fun p => G.Adj p.1 p.2).card : ℝ) := by
  rw [nonbacktrackingThree, ← Finset.sum_product']
  simp only [SimpleGraph.adjMatrix_apply, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul, mul_one]

omit [Fintype V] [DecidableEq V] in
private theorem adj_nonneg (u v : V) : 0 ≤ G.adjMatrix ℝ u v := by
  by_cases h : G.Adj u v <;> simp [SimpleGraph.adjMatrix_apply, h]

private theorem nonbacktrackingTwo_eq {d : ℕ} (hreg : G.IsRegularOfDegree d) (u v : V) :
    nonbacktrackingTwo G u v = (G.adjMatrix ℝ ^ 2 - (d : ℝ) • (1 : Matrix V V ℝ)) u v := by
  by_cases h : u = v
  · subst v
    rw [nonbacktrackingTwo, if_pos rfl, Matrix.sub_apply, pow_two,
      SimpleGraph.adjMatrix_mul_self_apply_self, hreg u]
    simp [Matrix.smul_apply]
  · simp [nonbacktrackingTwo, h, pow_two, Matrix.smul_apply, Matrix.one_apply_ne h]

private theorem nonbacktrackingThree_eq {d : ℕ} (hreg : G.IsRegularOfDegree d) (u v : V) :
    nonbacktrackingThree G u v = (G.adjMatrix ℝ ^ 3 - (2*(d : ℝ)-1) • G.adjMatrix ℝ) u v := by
  let A := G.adjMatrix ℝ
  let U := G.neighborFinset u
  let W := G.neighborFinset v
  have hcube : (A^3) u v = ∑ a ∈ U, ∑ b ∈ W, A a b := by
    rw [pow_succ', pow_two]
    simp [A, U, W]
  by_cases h : G.Adj u v
  · have hvU : v ∈ U := G.mem_neighborFinset u v |>.2 h
    have huW : u ∈ W := G.mem_neighborFinset v u |>.2 h.symm
    have hW : W.card = d := hreg v
    have hU : U.card = d := hreg u
    have hrow : (∑ b ∈ W, A v b) = (d : ℝ) := by
      rw [← hW]
      calc
        (∑ b ∈ W, A v b) = ∑ _b ∈ W, (1 : ℝ) := by
          apply Finset.sum_congr rfl
          intro b hb
          simp [A, SimpleGraph.adjMatrix_apply, G.mem_neighborFinset v b |>.1 hb]
        _ = _ := by simp
    have hadd (a : V) :
        (∑ b ∈ W.erase u, A a b) + A a u = ∑ b ∈ W, A a b :=
      Finset.sum_erase_add _ _ huW
    have hcol : (∑ a ∈ U.erase v, A a u) = ((d : ℝ) - 1) := by
      have hc : (∑ a ∈ U, A a u) = (d : ℝ) := by
        rw [← hU]
        calc
          (∑ a ∈ U, A a u) = ∑ _a ∈ U, (1 : ℝ) := by
            apply Finset.sum_congr rfl
            intro a ha
            simp [A, SimpleGraph.adjMatrix_apply, (G.mem_neighborFinset u a |>.1 ha).symm]
          _ = _ := by simp
      have hs := Finset.sum_erase_add U (fun a => A a u) hvU
      have hone : A v u = 1 := by simp [A, SimpleGraph.adjMatrix_apply, h.symm]
      linarith
    have hsplit := Finset.sum_erase_add U (fun a => ∑ b ∈ W, A a b) hvU
    have hsum : (∑ a ∈ U.erase v, ∑ b ∈ W, A a b) =
        nonbacktrackingThree G u v + (∑ a ∈ U.erase v, A a u) := by
      change (∑ a ∈ U.erase v, ∑ b ∈ W, A a b) =
        (∑ a ∈ U.erase v, ∑ b ∈ W.erase u, A a b) + ∑ a ∈ U.erase v, A a u
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun a _ => (hadd a).symm)
    change nonbacktrackingThree G u v = (A^3) u v - (2*(d : ℝ)-1) * A u v
    have hone : A u v = 1 := by simp [A, SimpleGraph.adjMatrix_apply, h]
    rw [hcube, hone]
    linarith
  · have hvU : v ∉ U := fun hv => h (G.mem_neighborFinset u v |>.1 hv)
    have huW : u ∉ W := fun hu => h (G.mem_neighborFinset v u |>.1 hu).symm
    change nonbacktrackingThree G u v = (A^3) u v - (2*(d : ℝ)-1) * A u v
    rw [hcube]
    simp [nonbacktrackingThree, A, U, W, Finset.erase_eq_of_notMem hvU,
      Finset.erase_eq_of_notMem huW, SimpleGraph.adjMatrix_apply, h]

/-- The two-step and three-step counts correct the ordinary walk counts for reversals.
At length three the two deleted contributions total `2*d - 1` on adjacent pairs. -/
theorem cubicMatrix_walk_count {d : ℕ}
    (hreg : G.IsRegularOfDegree d) (u v : V) :
    cubicMatrix ((d : ℝ)-1) (G.adjMatrix ℝ) u v =
      (1 : Matrix V V ℝ) u v + G.adjMatrix ℝ u v + nonbacktrackingTwo G u v + nonbacktrackingThree G u v := by
  rw [nonbacktrackingTwo_eq hreg, nonbacktrackingThree_eq hreg]
  simp only [cubicMatrix, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- The defect matrix is the short nonbacktracking walk count minus one at each entry. -/
def defectMatrix (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) : Matrix V V ℝ :=
  cubicMatrix ((d : ℝ) - 1) (G.adjMatrix ℝ) - of (fun _ _ => 1)

theorem cubicMatrix_eq_ones_add_defect (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) :
    cubicMatrix ((d : ℝ) - 1) (G.adjMatrix ℝ) =
      of (fun _ _ => 1) + defectMatrix G d := by
  unfold defectMatrix
  abel

theorem defectMatrix_nonneg {d : ℕ} (hreg : G.IsRegularOfDegree d)
    (hdiam : DiameterAtMostThree G) (u v : V) : 0 ≤ defectMatrix G d u v := by
  have hA : 0 ≤ G.adjMatrix ℝ u v := adj_nonneg u v
  have hI : 0 ≤ (1 : Matrix V V ℝ) u v := by
    by_cases h : u = v <;> simp [Matrix.one_apply, h]
  have htwo : 0 ≤ nonbacktrackingTwo G u v := by
    unfold nonbacktrackingTwo
    split_ifs
    · rfl
    · rw [Matrix.mul_apply]
      exact Finset.sum_nonneg fun a _ => mul_nonneg (adj_nonneg u a) (adj_nonneg a v)
  have hthree : 0 ≤ nonbacktrackingThree G u v :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => adj_nonneg a b
  change 0 ≤ cubicMatrix ((d : ℝ)-1) (G.adjMatrix ℝ) u v - 1
  rw [cubicMatrix_walk_count hreg]
  rcases shortWalkCases hdiam u v with huv | huv | ⟨a, hua, hav, huv⟩ |
    ⟨a, b, hua, hab, hbv, hbu, hav⟩
  · have h : (1 : Matrix V V ℝ) u v = 1 := by simp [Matrix.one_apply, huv]
    linarith
  · have h : G.adjMatrix ℝ u v = 1 := by simp [SimpleGraph.adjMatrix_apply, huv]
    linarith
  · have h : 1 ≤ nonbacktrackingTwo G u v := by
      rw [nonbacktrackingTwo, if_neg huv, Matrix.mul_apply]
      calc
        1 = G.adjMatrix ℝ u a * G.adjMatrix ℝ a v := by
          simp [SimpleGraph.adjMatrix_apply, hua, hav]
        _ ≤ _ := Finset.single_le_sum (fun i _ =>
          mul_nonneg (adj_nonneg u i) (adj_nonneg i v)) (Finset.mem_univ a)
    linarith
  · have ha : a ∈ (G.neighborFinset u).erase v :=
      Finset.mem_erase.mpr ⟨hav, G.mem_neighborFinset u a |>.2 hua⟩
    have hb : b ∈ (G.neighborFinset v).erase u :=
      Finset.mem_erase.mpr ⟨hbu, G.mem_neighborFinset v b |>.2 hbv.symm⟩
    have h : 1 ≤ nonbacktrackingThree G u v := calc
      1 = G.adjMatrix ℝ a b := by simp [SimpleGraph.adjMatrix_apply, hab]
      _ ≤ ∑ j ∈ (G.neighborFinset v).erase u, G.adjMatrix ℝ a j :=
        Finset.single_le_sum (fun j _ => adj_nonneg a j) hb
      _ ≤ _ := Finset.single_le_sum
        (fun i _ => Finset.sum_nonneg fun j _ => adj_nonneg i j) ha
    linarith

theorem cubicMatrix_mulVec {r x : ℝ} {A : Matrix V V ℝ} {f : V → ℝ}
    (hf : A *ᵥ f = x • f) :
    cubicMatrix r A *ᵥ f = cubic r x • f := by
  have h₂ : (A*A) *ᵥ f = x^2 • f := by
    rw [← Matrix.mulVec_mulVec, hf, Matrix.mulVec_smul, hf, smul_smul, pow_two]
  have h₃ : (A*(A*A)) *ᵥ f = x^3 • f := by
    rw [← Matrix.mulVec_mulVec, h₂, Matrix.mulVec_smul, hf, smul_smul]
    congr 1
  simp only [cubicMatrix, cubic, pow_succ' A 2, pow_two A, add_mulVec, sub_mulVec,
    smul_mulVec, one_mulVec, hf, h₂, h₃]
  ext v
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

omit [DecidableEq V] in
/-- The constant vector is an adjacency eigenvector in a regular graph. -/
theorem adjacency_mulVec_ones {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    G.adjMatrix ℝ *ᵥ (fun _ => (1 : ℝ)) = (d : ℝ) • (fun _ => (1 : ℝ)) := by
  ext v
  simp [hreg v]

theorem defectMatrix_row_sum {d : ℕ} (hd : 1 ≤ d) (hreg : G.IsRegularOfDegree d) (u : V) :
    ∑ v, defectMatrix G d u v = deficit d (Fintype.card V) := by
  have hones := adjacency_mulVec_ones hreg
  have hp := congrFun (cubicMatrix_mulVec (r := (d : ℝ) - 1) hones) u
  simp only [Matrix.mulVec, dotProduct, mul_one, Pi.smul_apply, smul_eq_mul,
    cubic_at_degree hd] at hp
  simp [defectMatrix, Matrix.sub_apply, Finset.sum_sub_distrib, hp, deficit]

end Moore
