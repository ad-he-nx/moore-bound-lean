module

public import Moore.Asymptotic
public import Moore.Cutoff

@[expose] public section

set_option backward.privateInPublic true
set_option backward.isDefEq.respectTransparency false


open Filter
open scoped BigOperators

namespace Moore

private theorem eventually_lt_normalized_deficit {c : ℝ}
    (hc : 0 < c) (hcsharp : c < 1 / (2 * Real.sqrt 2)) :
    ∀ᶠ d : ℕ in atTop,
      c < deficit d (extremalOrder d) / Real.sqrt ((d : ℝ) - 1) := by
  obtain ⟨D, hD, h⟩ := eventual_bound c hc hcsharp
  filter_upwards [eventually_ge_atTop D] with d hd
  have hd₃ : (3 : ℝ) ≤ d := by exact_mod_cast hD.trans hd
  have ht : 0 < Real.sqrt ((d : ℝ) - 1) := Real.sqrt_pos.2 (by linarith)
  obtain ⟨hn, G, hdegree, hdiam⟩ := extremalOrder_feasible d
  letI : Nonempty (Fin (extremalOrder d)) := ⟨⟨0, hn⟩⟩
  apply (lt_div_iff₀ ht).2
  simpa only [Fintype.card_fin] using
    h d hd (Fin (extremalOrder d)) G hdegree hdiam

/-- The liminf bound in Theorem 1. The normalized deficit is evaluated over the
reals, then embedded into the extended reals for the liminf. -/
theorem normalized_defect_liminf_bound : NormalizedDefectLiminfBound := by
  unfold NormalizedDefectLiminfBound
  apply (Filter.le_liminf_iff).2
  intro y hy
  let C : ℝ := 1 / (2 * Real.sqrt 2)
  have hC : 0 < C := by dsimp [C]; positivity
  change y < (C : EReal) at hy
  have htop : y ≠ ⊤ := (hy.trans (EReal.coe_lt_top C)).ne
  have hyreal : y.toReal < C := by
    by_cases hbot : y = ⊥
    · simpa [hbot] using hC
    · exact EReal.coe_lt_coe_iff.1 ((EReal.coe_toReal htop hbot).trans_lt hy)
  obtain ⟨c, hc₁, hc₂⟩ := exists_between (max_lt hC hyreal)
  have hc : 0 < c := (le_max_left _ _).trans_lt hc₁
  have hyc : y < (c : EReal) :=
    (EReal.le_coe_toReal htop).trans_lt (EReal.coe_lt_coe_iff.2 ((le_max_right _ _).trans_lt hc₁))
  filter_upwards [eventually_lt_normalized_deficit hc hc₂] with d hd
  exact hyc.trans (EReal.coe_lt_coe_iff.2 hd)

/-- The Moore bound at a general diameter cap. -/
def mooreBoundAt (d k : ℕ) : ℕ :=
  1 + d * ∑ j ∈ Finset.range k, (d - 1)^j

theorem mooreBoundAt_three (d : ℕ) : mooreBoundAt d 3 = mooreBound d := by
  unfold mooreBoundAt mooreBound
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, pow_zero, pow_one, zero_add]

/-- Feasible positive orders for the general degree and diameter caps. -/
def FeasibleOrderAt (d k n : ℕ) : Prop :=
  0 < n ∧ ∃ G : SimpleGraph (Fin n), DegreeAtMost G d ∧
    ∀ u v, ∃ p : G.Walk u v, p.length ≤ k

/-- The largest feasible order at degree cap `d` and diameter cap `k`. -/
noncomputable def extremalOrderAt (d k : ℕ) : ℕ :=
  sSup {n | FeasibleOrderAt d k n}

theorem extremalOrderAt_three (d : ℕ) : extremalOrderAt d 3 = extremalOrder d := rfl

section GeneralOrder

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Iterating closed neighborhoods gives the vertices reachable in at most `k` steps. -/
private def walkBall : ℕ → V → Finset V
  | 0, u => {u}
  | k+1, u => (insert u (G.neighborFinset u)).biUnion (walkBall k)

private theorem mem_walkBall_of_walk_le {k : ℕ} {u v : V} (p : G.Walk u v)
    (hp : p.length ≤ k) : v ∈ walkBall G k u := by
  induction k generalizing u v with
  | zero =>
    cases p with
    | nil => simp [walkBall]
    | cons h q => simp [SimpleGraph.Walk.length_cons] at hp
  | succ k ih =>
    cases p with
    | nil =>
      apply Finset.mem_biUnion.2
      exact ⟨_, Finset.mem_insert_self _ _, ih SimpleGraph.Walk.nil (Nat.zero_le k)⟩
    | cons h q =>
      apply Finset.mem_biUnion.2
      exact ⟨_, Finset.mem_insert_of_mem ((G.mem_neighborFinset _ _).2 h),
        ih q (Nat.le_of_succ_le_succ hp)⟩

private theorem card_walkBall_le {d : ℕ} (hdegree : ∀ v, G.degree v ≤ d)
    (k : ℕ) (u : V) : (walkBall G k u).card ≤ (d+1)^k := by
  induction k generalizing u with
  | zero => simp [walkBall]
  | succ k ih =>
    rw [walkBall, pow_succ']
    apply (Finset.card_biUnion_le_card_mul _ _ _ (fun a _ => ih a)).trans
    apply Nat.mul_le_mul_right
    rw [Finset.card_insert_of_notMem (G.notMem_neighborFinset_self u),
      SimpleGraph.card_neighborFinset_eq_degree]
    exact Nat.add_le_add_right (hdegree u) 1

/-- A crude order bound suffices to show existence of the general extremal order. -/
private theorem feasibleOrderAt_le {d k n : ℕ} (h : FeasibleOrderAt d k n) :
    n ≤ (d+1)^k := by
  classical
  obtain ⟨hn, H, hdegree, hdiam⟩ := h
  let u : Fin n := ⟨0, hn⟩
  have hcover : (Finset.univ : Finset (Fin n)) ⊆ walkBall H k u := by
    intro v _
    obtain ⟨p, hp⟩ := hdiam u v
    exact mem_walkBall_of_walk_le H p hp
  have hcard := (Finset.card_le_card hcover).trans
    (card_walkBall_le H ((degreeAtMost_iff H d).1 hdegree) k u)
  simpa using hcard

end GeneralOrder

theorem extremalOrderAt_feasible (d k : ℕ) : FeasibleOrderAt d k (extremalOrderAt d k) := by
  obtain ⟨hn, G, hdegree, _⟩ := feasibleOrder_one d
  have hOne : FeasibleOrderAt d k 1 := by
    refine ⟨hn, G, hdegree, ?_⟩
    intro u v
    have h : u = v := Subsingleton.elim _ _
    subst v
    exact ⟨SimpleGraph.Walk.nil, Nat.zero_le k⟩
  exact Nat.sSup_mem ⟨1, hOne⟩ ⟨(d+1)^k, fun _ hn => feasibleOrderAt_le hn⟩

theorem le_extremalOrderAt_of_feasible {d k n : ℕ} (h : FeasibleOrderAt d k n) :
    n ≤ extremalOrderAt d k :=
  le_csSup ⟨(d+1)^k, fun _ hn => feasibleOrderAt_le hn⟩ h

/-- Relabeling a finite graph by `Fin n` preserves feasibility for every diameter cap. -/
theorem feasibleOrderAt_card {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) {d k : ℕ} (hdegree : DegreeAtMost G d)
    (hdiam : ∀ u v, ∃ p : G.Walk u v, p.length ≤ k) :
    FeasibleOrderAt d k (Fintype.card V) := by
  classical
  let e := (Fintype.equivFin V).symm
  let H := G.comap e.toEmbedding
  let i : H ≃g G := SimpleGraph.Iso.comap e G
  refine ⟨Fintype.card_pos, H, ?_, ?_⟩
  · intro v
    exact (Nat.card_congr (i.mapNeighborSet v)).le.trans (hdegree (i v))
  · intro u v
    obtain ⟨p, hp⟩ := hdiam (i u) (i v)
    let q := p.map i.symm.toHom
    refine ⟨q.copy (by simp) (by simp), ?_⟩
    simpa [q] using hp

theorem card_le_extremalOrderAt {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) {d k : ℕ} (hdegree : DegreeAtMost G d)
    (hdiam : ∀ u v, ∃ p : G.Walk u v, p.length ≤ k) :
    Fintype.card V ≤ extremalOrderAt d k :=
  le_extremalOrderAt_of_feasible (feasibleOrderAt_card G hdegree hdiam)

/-- The supremum of the additive deficits over the paper's degree and diameter range.
Taking the diameter cap equal to three already gives arbitrarily large deficits. -/
theorem moore_deficit_iSup_eq_top :
    (⨆ (d : {d : ℕ // 3 ≤ d}) (k : {k : ℕ // 2 ≤ k}),
      (((mooreBoundAt d k : ℝ) - (extremalOrderAt d k : ℝ) : ℝ) : EReal)) = ⊤ := by
  apply iSup_eq_top.2
  intro bound hbound
  obtain ⟨d, hd, hdeficit⟩ := diameter_three_deficit_unbounded bound.toReal
  refine ⟨⟨d, by omega⟩, ?_⟩
  let k : {k : ℕ // 2 ≤ k} := ⟨3, by decide⟩
  have hs :
      bound < (((mooreBoundAt d k : ℝ) - (extremalOrderAt d k : ℝ) : ℝ) : EReal) := by
    change bound < (((mooreBoundAt d 3 : ℝ) - (extremalOrderAt d 3 : ℝ) : ℝ) : EReal)
    rw [mooreBoundAt_three, extremalOrderAt_three]
    exact (EReal.le_coe_toReal hbound.ne).trans_lt (EReal.coe_lt_coe_iff.2 hdeficit)
  exact hs.trans_le (le_iSup (fun j : {j : ℕ // 2 ≤ j} =>
    (((mooreBoundAt d j : ℝ) - (extremalOrderAt d j : ℝ) : ℝ) : EReal)) k)

/-- Theorem 1 of the preprint, including its consequence for all degree–diameter pairs. -/
theorem theorem_one : NormalizedDefectLiminfBound ∧
    (⨆ (d : {d : ℕ // 3 ≤ d}) (k : {k : ℕ // 2 ≤ k}),
      (((mooreBoundAt d k : ℝ) - (extremalOrderAt d k : ℝ) : ℝ) : EReal)) = ⊤ :=
  ⟨normalized_defect_liminf_bound, moore_deficit_iSup_eq_top⟩

end Moore
