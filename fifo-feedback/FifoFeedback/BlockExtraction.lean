module

public import FifoFeedback.GapDeficit

@[expose] public section

set_option backward.privateInPublic true


/-! # Fixed-size output blocks from a long no-feedback run -/

namespace FifoFeedback

open Filter
open scoped ENNReal Topology BigOperators

def dropPrefix (k n : ℕ) (v : Block (k + n)) : Block n :=
  fun i => v ⟨k + i.val, Nat.add_lt_add_left i.isLt k⟩

theorem gapOutput_dropFirst_realizable {n : ℕ} (p : PMF ℕ) {α : PMF (Block (n + 1))}
    (hα : Ordered α) :
    ∃ β : PMF (Block n), Ordered β ∧ (gapOutput p α).map dropFirst = gapOutput p β := by
  refine ⟨(residualLaw p α).map Prod.snd, ?_, gapOutput_dropFirst p α⟩
  intro a ha
  obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ha
  obtain ⟨b, hb, hs⟩ := (PMF.mem_support_bind_iff _ _ _).mp hx
  obtain ⟨s, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hs
  exact clipAfterFirst_mono (hα b hb) _

theorem gapOutput_dropPrefix_realizable (p : PMF ℕ) (k n : ℕ) {α : PMF (Block (k + n))}
    (hα : Ordered α) :
    ∃ β : PMF (Block n), Ordered β ∧ (gapOutput p α).map (dropPrefix k n) = gapOutput p β := by
  induction k with
  | zero =>
    refine ⟨α.map (dropPrefix 0 n), ?_, ?_⟩
    · intro a ha
      obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ha
      exact (hα b hb).comp (fun _ _ hij => by simpa using hij)
    · have h : dropPrefix 0 n = prefixBlock (show n ≤ 0 + n by omega) := by
        funext a i
        unfold dropPrefix prefixBlock
        exact congrArg a (Fin.ext (Nat.zero_add _))
      rw [h, gapOutput_prefix]
  | succ k ih =>
    let f (a : Block (k + 1 + n)) : Block (k + n + 1) :=
      fun i => a ⟨i, by have := i.isLt; omega⟩
    have hcast : ∃ A : PMF (Block (k + n + 1)), Ordered A ∧ (gapOutput p α).map f = gapOutput p A := by
      have h : k + n + 1 ≤ k + 1 + n := by omega
      exact ⟨α.map (prefixBlock h), ordered_prefix h hα, gapOutput_prefix h p α⟩
    obtain ⟨A, hA, he⟩ := hcast
    obtain ⟨B, hB, hB'⟩ := gapOutput_dropFirst_realizable p hA
    obtain ⟨C, hC, hC'⟩ := ih hB
    refine ⟨C, hC, ?_⟩
    rw [← hC', ← hB', ← he, PMF.map_comp, PMF.map_comp]
    congr 1
    funext a i
    simp only [dropPrefix, dropFirst, f, Function.comp_def]
    exact congrArg a (Fin.ext (show (k + 1) + i.val = (k + i.val) + 1 by omega))

theorem iidBlock_dropPrefix (p : PMF ℕ) (k n : ℕ) :
    (iidBlock p (k + n)).map (dropPrefix k n) = iidBlock p n := by
  induction k with
  | zero =>
    have h : dropPrefix 0 n = prefixBlock (show n ≤ 0 + n by omega) := by
      funext a i
      unfold dropPrefix prefixBlock
      exact congrArg a (Fin.ext (Nat.zero_add _))
    rw [h, iidBlock_prefix]
  | succ k ih =>
    have h : k + n + 1 ≤ k + 1 + n := by omega
    have he : dropPrefix (k + 1) n =
        dropPrefix k n ∘ dropFirst ∘ prefixBlock h := by
      funext a i
      simp only [dropPrefix, dropFirst, prefixBlock, Function.comp_def]
      exact congrArg a (Fin.ext (show (k + 1) + i.val = (k + i.val) + 1 by omega))
    rw [he, ← PMF.map_comp, ← PMF.map_comp, iidBlock_prefix, iidBlock_dropFirst, ih]

private def concatBlock {k n : ℕ} (x : Block k × Block n) : Block (k + n) :=
  fun i => if hi : i.val < k then x.1 ⟨i, hi⟩ else x.2 ⟨i.val - k, by have := i.isLt; omega⟩

private def splitBlock (k n : ℕ) (v : Block (k + n)) : Block k × Block n :=
  (prefixBlock (Nat.le_add_right k n) v, dropPrefix k n v)

private theorem concat_split (k n : ℕ) (v : Block (k + n)) :
    concatBlock (splitBlock k n v) = v := by
  funext i
  unfold concatBlock
  split
  · rfl
  · unfold splitBlock dropPrefix
    exact congrArg v (Fin.ext (show k + (i.val - k) = i.val by omega))

private theorem split_concat {k n : ℕ} (x : Block k × Block n) :
    splitBlock k n (concatBlock x) = x := by
  apply Prod.ext
  · funext i
    simp [splitBlock, prefixBlock, concatBlock, i.isLt]
  · funext i
    have h : ¬ k + i.val < k := by omega
    simp [splitBlock, dropPrefix, concatBlock, h]

private theorem iidBlock_split (q : PMF ℕ) (k n : ℕ) :
    (iidBlock q (k + n)).map (splitBlock k n) = productLaw (iidBlock q k) (iidBlock q n) := by
  classical
  ext ⟨a, b⟩
  rw [PMF.map_apply, tsum_eq_single (concatBlock (a, b)), if_pos (split_concat (a, b)).symm,
    productLaw_apply, iidBlock_apply, iidBlock_apply, iidBlock_apply, Fin.prod_univ_add]
  · congr 1
    · apply Finset.prod_congr rfl
      intro i _
      simp [concatBlock, i.isLt]
    · apply Finset.prod_congr rfl
      intro i _
      simp [concatBlock, Nat.add_comm k]
  · intro x hx
    rw [if_neg]
    intro h
    apply hx
    have he := congrArg concatBlock h
    rw [concat_split] at he
    exact he.symm

theorem divergence_prefix_add_suffix (q : PMF ℕ) (k n : ℕ) (p : PMF (Block (k + n))) :
    blockDivergence (p.map (prefixBlock (Nat.le_add_right k n))) (iidBlock q k) +
      blockDivergence (p.map (dropPrefix k n)) (iidBlock q n) ≤
        blockDivergence p (iidBlock q (k + n)) := by
  have h := blockDivergence_marginals_le (p.map (splitBlock k n)) (iidBlock q k) (iidBlock q n)
  rw [← iidBlock_split] at h
  have hdata := blockDivergence_map_le p (iidBlock q (k + n)) (splitBlock k n)
  simpa only [PMF.map_comp, splitBlock, Function.comp_def] using h.trans hdata

/-- If a long no-feedback block has small divergence per packet, a
fixed-size realized block has small divergence. This selects a disjoint
block using the sum bound and does not require averaging the laws. -/
theorem exists_small_divergence_block {k : ℕ} (p q : PMF ℕ)
    (r : ℕ) {α : PMF (Block (r * k))} (hα : Ordered α) {ε : ℝ≥0∞}
    (h : blockDivergence (gapOutput p α) (iidBlock q (r * k)) < (r : ℝ≥0∞) * ε) :
    ∃ β : PMF (Block k), Ordered β ∧ blockDivergence (gapOutput p β) (iidBlock q k) < ε := by
  induction r with
  | zero => simp at h
  | succ r ih =>
    let m := r * k
    have hn : m + k ≤ (r + 1) * k := by simp [m, Nat.succ_mul]
    let α' := α.map (prefixBlock hn)
    have hα' : Ordered α' := ordered_prefix hn hα
    have hc : blockDivergence (gapOutput p α') (iidBlock q (m + k)) ≤
        blockDivergence (gapOutput p α) (iidBlock q ((r + 1) * k)) := by
      have hh := blockDivergence_map_le (gapOutput p α) (iidBlock q ((r + 1) * k)) (prefixBlock hn)
      rw [gapOutput_prefix, iidBlock_prefix] at hh
      exact hh
    obtain ⟨β, hβ, hβeq⟩ := gapOutput_dropPrefix_realizable p m k hα'
    by_cases hsmall : blockDivergence (gapOutput p β) (iidBlock q k) < ε
    · exact ⟨β, hβ, hsmall⟩
    · let γ := α'.map (prefixBlock (Nat.le_add_right m k))
      have hγ : Ordered γ := ordered_prefix (Nat.le_add_right m k) hα'
      have hb := divergence_prefix_add_suffix q m k (gapOutput p α')
      rw [gapOutput_prefix, hβeq] at hb
      have hsum := hb.trans_lt (hc.trans_lt h)
      have hεle := le_of_not_gt hsmall
      have hlt : blockDivergence (gapOutput p γ) (iidBlock q (r * k)) < (r : ℝ≥0∞) * ε := by
        by_contra! hn'
        have hc' := add_le_add hn' hεle
        have ht := hc'.trans_lt hsum
        rw [Nat.cast_succ, add_mul, one_mul] at ht
        exact (lt_irrefl _ ht)
      exact ih hγ hlt

end FifoFeedback
