module

public import FifoFeedback.UniformMessages

public import FifoFeedback.AdditiveBlock
public import FifoFeedback.CausalInformation

@[expose] public section


/-! # Turning additive-channel codewords into causal FIFO codes -/

namespace FifoFeedback

open MeasureTheory Set
open scoped BigOperators ENNReal

def cumulativeEncode {n M : ℕ} (word : Fin (M + 1) → Block n) : Encoder M :=
  fun i u d => lastDeparture d + extendBlock (word u) i

def idleCode {n M : ℕ} (word : Fin (M + 1) → Block n) (decode : Block n → Fin (M + 1)) :
    Code n M :=
  ⟨cumulativeEncode word, fun d => decode (serviceVector (fun _ => 0) d)⟩

theorem run_cumulative {n M : ℕ} (word : Fin (M + 1) → Block n)
    (u : Fin (M + 1)) (s : ℕ → ℕ) (i : ℕ) :
    lastDeparture (run (cumulativeEncode word) u s i) =
      departure (fun _ => 0) (fun j => extendBlock (word u) j + s j) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [run, lastDeparture_snoc, departure_succ, ← ih]
    simp only [cumulativeEncode, zero_le, max_eq_right]
    rw [max_eq_left (Nat.le_add_right _ _), Nat.add_assoc]

theorem idleCode_output {n M : ℕ} (word : Fin (M + 1) → Block n)
    (decode : Block n → Fin (M + 1)) (u : Fin (M + 1)) (s : Block n) :
    ((idleCode word decode).outputs u s).2 = departureBlock (fun _ => 0) (blockAdd (word u) s) := by
  funext i
  change run (cumulativeEncode word) u (extendBlock s) n i = _
  rw [run_coord, run_cumulative]
  unfold departureBlock
  apply departure_congr_prefix
  · intro j hj
    have hjn : j < n := by have := i.isLt; omega
    exact (extendBlock_apply (fun _ => 0 : Block n) ⟨j, hjn⟩).symm
  · intro j hj
    have hjn : j < n := by have := i.isLt; omega
    rw [show extendBlock (word u) j = word u ⟨j, hjn⟩ from extendBlock_apply _ ⟨j, hjn⟩,
      show extendBlock s j = s ⟨j, hjn⟩ from extendBlock_apply _ ⟨j, hjn⟩,
      show extendBlock (blockAdd (word u) s) j = blockAdd (word u) s ⟨j, hjn⟩ from extendBlock_apply _ ⟨j, hjn⟩]
    rfl

theorem lastDeparture_cumulative {n : ℕ} (a : Block n) :
    lastDeparture (departureBlock (fun _ => 0) a) = ∑ i : Fin n, a i := by
  have h (k : ℕ) :
      departure (fun _ => 0) (extendBlock a) k = ∑ j ∈ Finset.range k, extendBlock a j := by
    induction k with
    | zero => simp
    | succ k ih => simp [departure_succ, ih, Finset.sum_range_succ]
  cases n with
  | zero => simp [lastDeparture]
  | succ n =>
    rw [lastDeparture, dif_pos (Nat.succ_pos n), departureBlock]
    have ha : extendBlock (fun _ => 0 : Block (n + 1)) = (fun _ => 0) := by
      funext i
      simp [extendBlock]
    rw [ha]
    change departure (fun _ => 0) (extendBlock a) (n + 1) = _
    rw [h]
    have hs := Fin.sum_univ_eq_sum_range (n := n + 1) (extendBlock a)
    simp only [extendBlock_apply] at hs
    exact hs.symm

private theorem idleCode_strict {n M : ℕ} (word : Fin (M + 1) → Block n)
    (decode : Block n → Fin (M + 1)) (p : PMF ℕ) (hp0 : p 0 = 0) :
    (idleCode word decode).strictArrivals p := by
  intro x hx
  obtain ⟨u, -, hu⟩ := (PMF.mem_support_bind_iff _ _ _).mp hx
  obtain ⟨s, hs, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hu
  have hservice (i : Fin n) : 0 < s i := by
    by_contra! hi
    have hz : s i = 0 := by omega
    apply hs
    rw [iidBlock_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (hz ▸ hp0)
  intro i j hij
  let enc := cumulativeEncode word
  let a (k : ℕ) := enc k u (run enc u (extendBlock s) k)
  have hi : a i.val < departure a (extendBlock s) (i.val + 1) := by
    rw [departure_succ]
    have hpos := hservice i
    have hmax := le_max_left (a i.val) (departure a (extendBlock s) i.val)
    rw [extendBlock_apply]
    omega
  have hj : departure a (extendBlock s) j.val ≤ a j.val := by
    rw [← run_eq_departure enc]
    exact Nat.le_add_right _ _
  exact hi.trans_le ((departure_mono _ _ (show i.val + 1 ≤ j.val from hij)).trans hj)

theorem error_as_measure {n M : ℕ} (c : Code n M) (p : PMF ℕ) :
    c.error p = (c.outcomeLaw p).toMeasure {x | c.decode x.2.2 ≠ x.1} := by
  classical
  rw [Code.error, (c.outcomeLaw p).toMeasure_apply (({x | c.decode x.2.2 ≠ x.1} : Set
    (Fin (M + 1) × Block n × Block n)).to_countable.measurableSet)]
  apply tsum_congr
  intro x
  by_cases h : c.decode x.2.2 = x.1 <;> simp [Set.indicator, h]

/-- Per-codeword bounds on idle cost and additive decoding error yield a
full-feedback FIFO code meeting the expected completion-time budget. -/
theorem idleCode_meets {n M : ℕ} (word : Fin (M + 1) → Block n)
    (decode : Block n → Fin (M + 1)) (p : PMF ℕ) (hp0 : p 0 = 0)
    {T : ℝ} {ε : ℝ≥0∞}
    (ht : ∀ u, (∑ i : Fin n, (word u i : ℝ≥0∞)) + n * mean p ≤ ENNReal.ofReal T)
    (he : ∀ u, (additiveBlock p (word u)).toMeasure {y | decode y ≠ u} ≤ ε) :
    (idleCode word decode).Meets p .full T ε := by
  refine ⟨trivial, idleCode_strict word decode p hp0, ?_, ?_⟩
  · unfold Code.expectedTime Code.outcomeLaw
    rw [expect_bind]
    have h (u : Fin (M + 1)) :
        (∑' y, ((iidBlock p n).map (fun s => (u, (idleCode word decode).outputs u s))) y *
          (lastDeparture y.2.2 : ℝ≥0∞)) =
          (∑ i : Fin n, (word u i : ℝ≥0∞)) + n * mean p := by
      rw [expect_map, ← additiveBlock_expected_sum p (word u), additiveBlock, expect_map]
      apply tsum_congr
      intro s
      rw [idleCode_output, lastDeparture_cumulative, Nat.cast_sum]
    simp_rw [h]
    calc
      _ ≤ ∑' u, (FifoFeedback.uniformMessages (Fin (M + 1))) u * ENNReal.ofReal T :=
        ENNReal.tsum_le_tsum (fun u => mul_le_mul' le_rfl (ht u))
      _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  · rw [error_as_measure, Code.outcomeLaw,
      PMF.toMeasure_bind_apply _ _ _ (({x | (idleCode word decode).decode x.2.2 ≠ x.1} : Set
        (Fin (M + 1) × Block n × Block n)).to_countable.measurableSet)]
    have h (u : Fin (M + 1)) :
        ((iidBlock p n).map (fun s => (u, (idleCode word decode).outputs u s))).toMeasure
          {x | (idleCode word decode).decode x.2.2 ≠ x.1} =
          (additiveBlock p (word u)).toMeasure {y | decode y ≠ u} := by
      rw [additiveBlock, pmf_toMeasure_map _ (measurable_of_countable _),
        pmf_toMeasure_map _ (measurable_of_countable _), Measure.map_apply (measurable_of_countable _)
          (Set.to_countable _).measurableSet,
        Measure.map_apply (measurable_of_countable _) (Set.to_countable _).measurableSet]
      congr 1
      ext s
      simp only [mem_preimage, mem_ofPred_eq, idleCode_output]
      change decode (departureGaps (departureBlock (fun _ => 0) (blockAdd (word u) s))) ≠ u ↔ _
      rw [departures_of_gaps_inverse]
    simp_rw [h]
    calc
      _ ≤ ∑' u, (FifoFeedback.uniformMessages (Fin (M + 1))) u * ε :=
        ENNReal.tsum_le_tsum (fun u => mul_le_mul' le_rfl (he u))
      _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

end FifoFeedback
