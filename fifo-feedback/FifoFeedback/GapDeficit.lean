module

public import FifoFeedback.CapacityUpper
public import FifoFeedback.Prefix

@[expose] public section


/-! # Exact slotted blocks from vanishing operational output deficit -/

namespace FifoFeedback

open Filter
open scoped ENNReal Topology

theorem ordered_gap_inverse {n : ℕ} (d : Block n) (hd : Monotone d) :
    departureBlock (fun _ => 0) (departureGaps d) = d :=
  departures_of_gaps hd

theorem gaps_of_cumulative {n : ℕ} (s : Block n) :
    departureGaps (departureBlock (fun _ => 0) s) = s := by
  exact departures_of_gaps_inverse s

theorem exists_gapOutput_of_vanishing_divergence {n : ℕ} {p q : PMF ℕ}
    (h₀ : p 0 ≠ 0) {α : ℕ → PMF (Block n)} (hα : ∀ j, Ordered (α j))
    (h : Tendsto (fun j => blockDivergence (gapOutput p (α j)) (iidBlock q n)) atTop (𝓝 0)) :
    ∃ β : PMF (Block n), Ordered β ∧ gapOutput p β = iidBlock q n := by
  let recover := departureBlock (n := n) (fun _ => 0)
  have hrec (a : PMF (Block n)) : (gapOutput p a).map recover = blockOutput p a := by
    rw [gapOutput, PMF.map_comp]
    calc
      _ = (blockOutput p a).map id := pmf_map_congr_support _ (fun d hd =>
        departures_of_gaps (blockOutput_ordered p a d hd))
      _ = _ := PMF.map_id _
  have hbound (j : ℕ) :
      blockDivergence (blockOutput p (α j)) (Code.referenceDepartures q n) ≤
        blockDivergence (gapOutput p (α j)) (iidBlock q n) := by
    have he := blockDivergence_map_le (gapOutput p (α j)) (iidBlock q n) recover
    rw [hrec] at he
    exact he
  have hlim : Tendsto (fun j => blockDivergence (blockOutput p (α j)) (Code.referenceDepartures q n))
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le) hbound
  obtain ⟨β, hβ, heq⟩ := exists_blockOutput_of_vanishing_divergence h₀ hα hlim
  refine ⟨β, hβ, ?_⟩
  rw [gapOutput, heq, Code.referenceDepartures, PMF.map_comp]
  have hh : departureGaps ∘ recover = id := funext gaps_of_cumulative
  rw [hh, PMF.map_id]

end FifoFeedback
