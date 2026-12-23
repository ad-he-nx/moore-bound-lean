module

public import FifoFeedback.Converse
public import FifoFeedback.GapDeficit
public import FifoFeedback.BlockExtraction
public import FifoFeedback.ServiceFloor

@[expose] public section


/-! # Extracting exact output laws from reliable, near-optimal codes -/

namespace FifoFeedback

open Filter
open scoped ENNReal Topology

/-- Fano's bound and data processing remove the message term from a bound
on joint divergence, while retaining the divergence of the gap block. -/
theorem Code.gapDivergence_le_of_information_bound {n M : ℕ} (c : Code n M)
    (p q : PMF ℕ) {B L e : ℝ} (hB : 0 ≤ B) (hL : 0 ≤ L)
    (he : e ≤ 1) (herr : (c.error p).toReal ≤ e)
    (hlog : L ≤ Real.log (M + 1))
    (hD : c.messageInformation p +
      blockDivergence (c.outputLaw p) (Code.referenceDepartures q n) ≤ ENNReal.ofReal B) :
    blockDivergence ((c.outputLaw p).map departureGaps) (iidBlock q n) ≤
      ENNReal.ofReal (B - (1 - e) * L + 2) := by
  let D := blockDivergence (c.outputLaw p) (Code.referenceDepartures q n)
  have hfin : D ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_add_self.trans hD)
  have hifin : c.messageInformation p ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_self_add.trans hD)
  have hDr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hD
  rw [ENNReal.toReal_add hifin hfin, ENNReal.toReal_ofReal hB] at hDr
  have hscale := mul_le_mul_of_nonneg_left hlog (sub_nonneg.mpr he)
  have hscale' := mul_le_mul_of_nonneg_right
    (show 1 - e ≤ 1 - (c.error p).toReal by linarith) (hL.trans hlog)
  have hweak := ENNReal.toReal_mono hifin (c.weak_fano p)
  have hweak' :
      (1 - (c.error p).toReal) * Real.log (M + 1 : ℝ) - 2 ≤ (c.messageInformation p).toReal := by
    rw [ENNReal.toReal_ofReal'] at hweak
    push_cast at hweak
    exact (le_max_left _ _).trans hweak
  have hreal : D.toReal ≤ B - (1 - e) * L + 2 := by
    change (c.messageInformation p).toReal + D.toReal ≤ B at hDr
    linarith
  have hdata := blockDivergence_map_le (c.outputLaw p) (Code.referenceDepartures q n) departureGaps
  have hrec : (Code.referenceDepartures q n).map departureGaps = iidBlock q n := by
    rw [Code.referenceDepartures, PMF.map_comp,
      show departureGaps ∘ departureBlock (fun _ => 0) = id from funext gaps_of_cumulative, PMF.map_id]
  rw [hrec] at hdata
  apply hdata.trans
  change D ≤ _
  rw [← ENNReal.ofReal_toReal hfin]
  exact ENNReal.ofReal_le_ofReal hreal

theorem Code.gapDivergence_bound {n M : ℕ} (c : Code n M) (p w : PMF ℕ)
    (hp : mean p ≠ ⊤) {m β rate r e : ℝ}
    (hm : 0 ≤ m) (hβ : 0 ≤ β) (hrate : 0 < rate) (hr : 0 ≤ r)
    (_he : 0 ≤ e) (he1 : e ≤ 1) (herr : (c.error p).toReal ≤ e)
    (hbudget : m + (mean p).toReal = 1 / rate)
    (hw : mean w ≤ ENNReal.ofReal m)
    (hopt : entropy (additiveOutput w p) = optimalOutputEntropy p m)
    (hline : ∀ x, 0 ≤ x → optimalOutputEntropy p x ≤ optimalOutputEntropy p m + β * (x - m))
    (hT : c.expectedTime p ≤ ENNReal.ofReal ((n : ℝ) / rate))
    (hlog : (n : ℝ) * r ≤ Real.log (M + 1)) :
    blockDivergence ((c.outputLaw p).map departureGaps) (iidBlock (additiveOutput w p) n) ≤
      ENNReal.ofReal ((n : ℝ) * (optimalOutputEntropy p m - entropy p - (1 - e) * r) + 2) := by
  let q := additiveOutput w p
  let U := optimalOutputEntropy p m - entropy p
  have hU : 0 ≤ U := by
    have hb := (shift_divergence_le_of_support p w hp hm hw hopt hline 0).1
    simp only [Nat.cast_zero, zero_sub] at hb
    have := mul_nonneg hβ hm
    dsimp [U]
    nlinarith
  have hD := c.information_deficit_bound p w hp hm hβ (by positivity) hw hopt hline hT
  rw [hbudget, show (n : ℝ) / rate - (n : ℝ) * (1 / rate) = 0 by ring, mul_zero, add_zero] at hD
  convert c.gapDivergence_le_of_information_bound p q
    (mul_nonneg (Nat.cast_nonneg n) hU) (mul_nonneg (Nat.cast_nonneg n) hr)
    he1 herr hlog hD using 1
  congr 1
  ring

/-- A code with a small divergence per packet gives an exact candidate
for a short normalized block with proportionally small divergence. -/
theorem exists_normalized_short_block {n M k : ℕ} (c : Code n M) (p q : PMF ℕ)
    (hc : c.permitted .none) (ha : c.strictArrivals p) {ε : ℝ≥0∞}
    (h : blockDivergence ((c.outputLaw p).map departureGaps) (iidBlock q n) <
      ((n / k : ℕ) : ℝ≥0∞) * ε) :
    ∃ β : PMF (Block k), Ordered β ∧
      blockDivergence (gapOutput (normalizeService p) β)
        (iidBlock (q.map (fun s => s - serviceFloor p)) k) < ε := by
  let d := serviceFloor p
  let t := n / k
  have hlen : t * k ≤ n := Nat.div_mul_le_self n k
  have hg : (c.outputLaw p).map departureGaps = gapOutput p c.arrivalLaw := by
    have hbase : c.outputLaw p = c.departureLaw p := by
      simp only [Code.outputLaw, Code.jointDepartureLaw, Code.departureLaw,
        Code.outcomeLaw, PMF.map_bind, PMF.map_comp, Function.comp_def, Code.outputs]
    rw [hbase, Code.departureLaw_none hc, gapOutput]
  rw [hg] at h
  let α := c.arrivalLaw.map (prefixBlock hlen)
  have hα : Ordered α := ordered_prefix hlen (c.arrivalLaw_ordered hc ha)
  have hdata := blockDivergence_map_le (gapOutput p c.arrivalLaw) (iidBlock q n) (prefixBlock hlen)
  rw [gapOutput_prefix, iidBlock_prefix] at hdata
  obtain ⟨γ, hγ, hs⟩ := exists_small_divergence_block p q t hα (hdata.trans_lt h)
  let β := γ.map (normalizeBlock d)
  have hβ : Ordered β := by
    intro a haz
    obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp haz
    exact normalizeBlock_ordered d b
  refine ⟨β, hβ, ?_⟩
  have hmap := blockDivergence_map_le (gapOutput p γ) (iidBlock q k) (normalizeTime d)
  rw [normalized_gapOutput] at hmap
  have hnorm : (iidBlock q k).map (normalizeTime d) = iidBlock (q.map (fun s => s - d)) k := by
    exact iidBlock_map_nat q (fun s => s - d) k
  rw [hnorm] at hmap
  exact hmap.trans_lt hs

end FifoFeedback
