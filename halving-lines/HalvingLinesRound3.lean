module

public import HalvingLinesRound2
public import HalvingLinesEdgeIdentity
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

set_option backward.privateInPublic true


namespace HalvingLines

open scoped BigOperators

noncomputable def smallerSide {n : ℕ} (S : Configuration n) (e : Edge n) : ℕ :=
  min (leftSide S e).card (rightSide S e).card

/-- Number of edges leaving at most `k` labels on their smaller open side. -/
noncomputable def cumulativeEdgeCount {n : ℕ} (S : Configuration n) (k : ℕ) : ℕ := by
  classical
  exact ((edges n).filter fun e => smallerSide S e ≤ k).card

def profileWeight (k : Fin 14) : ℕ := 27 - 2 * k.val

set_option maxRecDepth 10000 in
theorem edges_card30 : (edges 30).card = 435 := by
  decide +kernel

private theorem sideWeightTable (s : Fin 15) :
    s.val * (28 - s.val) + (∑ k : Fin 14, if s.val ≤ k.val then profileWeight k else 0) = 196 := by
  revert s
  decide +kernel

/-- The crossing number is a weighted sum of cumulative edge counts, with
an additive offset of 3,045 for 30 vertices. -/
theorem crossing_add_offset_eq_profile30 (S : Configuration 30) (general : GeneralPosition S) :
    crossingCount S + 3045 = ∑ k : Fin 14, profileWeight k * cumulativeEdgeCount S k.val := by
  classical
  have weighted : (∑ k : Fin 14, profileWeight k * cumulativeEdgeCount S k.val) =
      ∑ e ∈ edges 30, ∑ k : Fin 14, if smallerSide S e ≤ k.val then profileWeight k else 0 := by
    simp only [cumulativeEdgeCount, Finset.card_filter, Finset.mul_sum, mul_ite, mul_one, mul_zero]
    exact Finset.sum_comm
  have total : (∑ e ∈ edges 30, (leftSide S e).card * (rightSide S e).card) +
      (∑ k : Fin 14, profileWeight k * cumulativeEdgeCount S k.val) = 85260 := by
    rw [weighted, ← Finset.sum_add_distrib]
    calc
      _ = ∑ _e ∈ edges 30, (196 : ℕ) := by
        apply Finset.sum_congr rfl
        intro e he
        have hsum := sideCard_add30 S general he
        have bound : smallerSide S e < 15 := by
          simp only [smallerSide]
          omega
        have hprod : (leftSide S e).card * (rightSide S e).card =
            smallerSide S e * (28 - smallerSide S e) := by
          rcases le_total (leftSide S e).card (rightSide S e).card with h | h
          · rw [smallerSide, min_eq_left h, show 28 - (leftSide S e).card = (rightSide S e).card by omega]
          · rw [smallerSide, min_eq_right h, show 28 - (rightSide S e).card = (leftSide S e).card by omega,
              Nat.mul_comm]
        rw [hprod]
        exact sideWeightTable ⟨smallerSide S e, bound⟩
      _ = 85260 := by simp [edges_card30]
  have hc := crossing_add_separations30 S general
  omega

/-- An edge is a halving edge exactly when its smaller side has 14 labels. -/
theorem halving_add_cumulative13 (S : Configuration 30) (general : GeneralPosition S) :
    halvingCount S + cumulativeEdgeCount S 13 = 435 := by
  classical
  have hfilter : ((edges 30).filter fun e =>
      (leftSide S e).card ≤ (rightSide S e).card + 1 ∧
        (rightSide S e).card ≤ (leftSide S e).card + 1) =
      ((edges 30).filter fun e => ¬ smallerSide S e ≤ 13) := by
    ext e
    simp only [Finset.mem_filter]
    constructor <;> rintro ⟨he, h⟩ <;> refine ⟨he, ?_⟩ <;>
      have hs := sideCard_add30 S general he <;> simp only [smallerSide] at * <;> omega
  change ((edges 30).filter fun e =>
      (leftSide S e).card ≤ (rightSide S e).card + 1 ∧
        (rightSide S e).card ≤ (leftSide S e).card + 1).card +
      ((edges 30).filter fun e => smallerSide S e ≤ 13).card = 435
  rw [hfilter, Nat.add_comm, Finset.card_filter_add_card_filter_not, edges_card30]

/-- The 30-point specialization of the published lower bounds for `k ≤ 12`. -/
def lowEdgeMinimum (k : ℕ) : ℕ :=
  3 * (k + 2).choose 2 + 3 * (k + 2 - 10).choose 2

/-- The low-index edge inequalities, kept as an explicit premise. -/
def LowEdgeBounds30 (S : Configuration 30) : Prop :=
  ∀ k : Fin 13, lowEdgeMinimum k.val ≤ cumulativeEdgeCount S k.val

/-- The published middle-gate inequality, in edge-profile form. It says the
number of halving edges is at most the number with smaller side exactly 13. -/
def CenterEdgeBalance30 (S : Configuration 30) : Prop :=
  435 + cumulativeEdgeCount S 12 ≤ 2 * cumulativeEdgeCount S 13

private def baseline (k : Fin 14) : ℕ :=
  if k.val < 13 then lowEdgeMinimum k.val else 363

private theorem baseline_sum : (∑ k : Fin 14, profileWeight k * baseline k) = 12768 := by
  decide +kernel

private theorem baseline_le (S : Configuration 30) (low : LowEdgeBounds30 S)
    (center : CenterEdgeBalance30 S) (k : Fin 14) : baseline k ≤ cumulativeEdgeCount S k.val := by
  by_cases hk : k.val < 13
  · simpa [baseline, hk] using low ⟨k.val, hk⟩
  · have hk' : k.val = 13 := by omega
    have h12 : 291 ≤ cumulativeEdgeCount S 12 := low (12 : Fin 13)
    have h13 : 363 ≤ cumulativeEdgeCount S 13 := by
      unfold CenterEdgeBalance30 at center
      omega
    simpa [baseline, hk'] using h13

/-- The 9,723 lower bound follows from the two stated edge-profile premises. -/
theorem crossing_lower_bound_9723_of_edge_bounds (S : Configuration 30)
    (general : GeneralPosition S) (low : LowEdgeBounds30 S) (center : CenterEdgeBalance30 S) :
    9723 ≤ crossingCount S := by
  have hs : (∑ k : Fin 14, profileWeight k * baseline k) ≤
      ∑ k : Fin 14, profileWeight k * cumulativeEdgeCount S k.val := by
    apply Finset.sum_le_sum
    intro k _
    exact Nat.mul_le_mul_left _ (baseline_le S low center k)
  rw [baseline_sum, ← crossing_add_offset_eq_profile30 S general] at hs
  omega

private noncomputable def excess (S : Configuration 30) (k : Fin 14) : ℕ :=
  profileWeight k * (cumulativeEdgeCount S k.val - baseline k)

private theorem crossing_eq_baseline_add_excess (S : Configuration 30)
    (general : GeneralPosition S) (low : LowEdgeBounds30 S) (center : CenterEdgeBalance30 S) :
    crossingCount S = 9723 + ∑ k : Fin 14, excess S k := by
  have hsum : (∑ k : Fin 14, profileWeight k * cumulativeEdgeCount S k.val) =
      (∑ k : Fin 14, profileWeight k * baseline k) + ∑ k : Fin 14, excess S k := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [excess, ← Nat.mul_add]
    have h := baseline_le S low center k
    congr 1
    omega
  rw [← crossing_add_offset_eq_profile30 S general, baseline_sum] at hsum
  omega

/-- Up to 9,726 crossings, every low-index edge inequality must be tight.
This isolates the structural case used in the published proof. -/
theorem low_edges_tight_of_crossings_le_9726 (S : Configuration 30)
    (general : GeneralPosition S) (low : LowEdgeBounds30 S) (center : CenterEdgeBalance30 S)
    (upper : crossingCount S ≤ 9726) (k : Fin 13) :
    cumulativeEdgeCount S k.val = lowEdgeMinimum k.val := by
  have hex : (∑ j : Fin 14, excess S j) ≤ 3 := by
    rw [crossing_eq_baseline_add_excess S general low center] at upper
    omega
  have hlow := low k
  by_contra hne
  have hstrict : lowEdgeMinimum k.val < cumulativeEdgeCount S k.val := by omega
  by_cases h12 : k.val = 12
  · have he12 : 292 ≤ cumulativeEdgeCount S 12 := by
      rw [h12] at hstrict
      exact hstrict
    have he13 : 364 ≤ cumulativeEdgeCount S 13 := by
      unfold CenterEdgeBalance30 at center
      omega
    have hgap12 : 3 ≤ excess S (12 : Fin 14) := by
      change 3 ≤ 3 * (cumulativeEdgeCount S 12 - 291)
      omega
    have hgap13 : 1 ≤ excess S (13 : Fin 14) := by
      change 1 ≤ 1 * (cumulativeEdgeCount S 13 - 363)
      omega
    have htwo : excess S (12 : Fin 14) + excess S (13 : Fin 14) ≤
        ∑ j : Fin 14, excess S j := by
      calc
        _ = ∑ j ∈ ({12, 13} : Finset (Fin 14)), excess S j := by simp
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intros; omega)
    omega
  · let j : Fin 14 := ⟨k.val, by omega⟩
    have hj : j.val < 13 := k.isLt
    have hgap : 1 ≤ cumulativeEdgeCount S j.val - baseline j := by
      simp only [baseline, ite_eq_left hj, j]
      omega
    have hw : 5 ≤ profileWeight j := by
      unfold profileWeight
      change 5 ≤ 27 - 2 * k.val
      omega
    have hcost : 5 ≤ excess S j := Nat.mul_le_mul hw hgap
    have hsingle : excess S j ≤ ∑ i : Fin 14, excess S i :=
      Finset.single_le_sum (f := excess S) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    omega

/-- In the tight-profile case the crossing count and the number of halving
lines add to 9,795. -/
theorem crossing_add_halving_eq_9795_of_crossings_le_9726 (S : Configuration 30)
    (general : GeneralPosition S) (low : LowEdgeBounds30 S) (center : CenterEdgeBalance30 S)
    (upper : crossingCount S ≤ 9726) : crossingCount S + halvingCount S = 9795 := by
  have onlyLast : (∑ j : Fin 14, excess S j) = excess S (13 : Fin 14) := by
    apply Finset.sum_eq_single
    · intro j _ hj
      have hlt : j.val < 13 := by
        by_contra! h
        exact hj (Fin.ext (by omega))
      have ht := low_edges_tight_of_crossings_le_9726 S general low center upper ⟨j.val, hlt⟩
      change cumulativeEdgeCount S j.val = lowEdgeMinimum j.val at ht
      simp [excess, baseline, hlt, ht]
    · simp
  have hex := crossing_eq_baseline_add_excess S general low center
  rw [onlyLast] at hex
  change crossingCount S = 9723 + 1 * (cumulativeEdgeCount S 13 - 363) at hex
  have h13 : 363 ≤ cumulativeEdgeCount S 13 := baseline_le S low center (13 : Fin 14)
  have hh := halving_add_cumulative13 S general
  omega

/-- Once the edge bounds are available, the remaining exact lower bound is
precisely the exclusion of more than 69 halving lines in the near-minimum case. -/
theorem crossingLowerBound30_iff_near_minimum_halving
    (low : ∀ S : Configuration 30, GeneralPosition S → LowEdgeBounds30 S)
    (center : ∀ S : Configuration 30, GeneralPosition S → CenterEdgeBalance30 S) :
    CrossingLowerBound30 ↔
      ∀ S : Configuration 30, GeneralPosition S → crossingCount S ≤ 9726 → halvingCount S ≤ 69 := by
  constructor
  · intro lower S general upper
    have h := crossing_add_halving_eq_9795_of_crossings_le_9726 S general
      (low S general) (center S general) upper
    have lb := lower S general
    omega
  · intro bound S general
    by_cases upper : crossingCount S ≤ 9726
    · have h := crossing_add_halving_eq_9795_of_crossings_le_9726 S general
        (low S general) (center S general) upper
      have hhalving := bound S general upper
      omega
    · omega

end HalvingLines
