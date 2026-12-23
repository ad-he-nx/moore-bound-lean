module

public import Mathlib.Topology.Algebra.Order.ArchimedeanDiscrete
public import FifoFeedback.ContinuousHarmonic
public import Mathlib.Topology.Algebra.Order.Archimedean

@[expose] public section

set_option backward.privateInPublic true


/-! # The dense and lattice cases of the continuous harmonic argument -/

namespace FifoFeedback

open MeasureTheory Set Filter
open scoped NNReal Topology

private def IsTimePeriod (h : ℝ≥0 → ℝ) (a : ℝ≥0) : Prop :=
  ∀ w, h (w + a) = h w

private theorem timePeriod_zero (h : ℝ≥0 → ℝ) : IsTimePeriod h 0 := by
  intro w
  simp

private theorem timePeriod_add {h : ℝ≥0 → ℝ} {a b : ℝ≥0}
    (ha : IsTimePeriod h a) (hb : IsTimePeriod h b) : IsTimePeriod h (a + b) := by
  intro w
  rw [← add_assoc, hb, ha]

private theorem timePeriod_tsub {h : ℝ≥0 → ℝ} {a b : ℝ≥0}
    (hba : b ≤ a) (ha : IsTimePeriod h a) (hb : IsTimePeriod h b) : IsTimePeriod h (a - b) := by
  intro w
  calc
    h (w + (a - b)) = h ((w + (a - b)) + b) := (hb _).symm
    _ = h (w + a) := by rw [add_assoc, tsub_add_cancel_of_le hba]
    _ = h w := ha w

private def timePeriodGroup (h : ℝ≥0 → ℝ) : AddSubgroup ℝ where
  carrier := {r | ∃ a b : ℝ≥0, IsTimePeriod h a ∧ IsTimePeriod h b ∧ r = (a : ℝ) - b}
  zero_mem' := ⟨0, 0, timePeriod_zero h, timePeriod_zero h, by simp⟩
  add_mem' := by
    rintro x y ⟨a, b, ha, hb, rfl⟩ ⟨c, d, hc, hd, rfl⟩
    refine ⟨a + c, b + d, timePeriod_add ha hc, timePeriod_add hb hd, ?_⟩
    push_cast
    ring
  neg_mem' := by
    rintro x ⟨a, b, ha, hb, rfl⟩
    exact ⟨b, a, hb, ha, neg_sub _ _⟩

private theorem timePeriod_mem_group {h : ℝ≥0 → ℝ} {a : ℝ≥0} (ha : IsTimePeriod h a) :
    (a : ℝ) ∈ timePeriodGroup h :=
  ⟨a, 0, ha, timePeriod_zero h, by simp⟩

private theorem timePeriod_of_group {h : ℝ≥0 → ℝ} {r : ℝ≥0} (hr : (r : ℝ) ∈ timePeriodGroup h) :
    IsTimePeriod h r := by
  obtain ⟨a, b, ha, hb, hr⟩ := hr
  have hab' : (b : ℝ) ≤ a := sub_nonneg.mp (hr ▸ NNReal.coe_nonneg r)
  have hab : b ≤ a := hab'
  have he : r = a - b := by
    apply NNReal.coe_injective
    rwa [NNReal.coe_sub hab]
  exact he ▸ timePeriod_tsub hab ha hb

/-- A positive-increment law for a bounded right-continuous harmonic
function gives either constancy or increments on a positive lattice. -/
theorem continuousHarmonic_const_or_lattice (ν : Measure ℝ≥0) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ j ∂ν, 0 < j)
    {h : ℝ≥0 → ℝ} (hm : Measurable h) {C : ℝ} (hC : ∀ w, |h w| ≤ C)
    (hh : ∀ w, (∫ j, h (w + j) ∂ν) = h w)
    (hright : ∀ w, ContinuousWithinAt h (Ici w) w) :
    (∀ w, h w = h 0) ∨ ∃ d : ℝ≥0, 0 < d ∧ (∀ w, h (w + d) = h w) ∧
      ∀ᵐ j ∂ν, ∃ n : ℕ, j = (n : ℝ≥0) * d := by
  let G := timePeriodGroup h
  have hae := continuous_harmonic_periods_ae ν hm hC hh hright
  rcases G.dense_or_isCyclic with hd | hc
  · refine Or.inl (continuous_harmonic_const_of_small_periods hright fun ε hε => ?_)
    obtain ⟨x, hx, hG⟩ := hd.inter_open_nonempty (Ioo 0 (ε : ℝ)) isOpen_Ioo
      (nonempty_Ioo.mpr (show (0 : ℝ) < ε from hε))
    let r : ℝ≥0 := ⟨x, (show 0 < x from hx.1).le⟩
    exact ⟨r, hx.1, hx.2, timePeriod_of_group hG⟩
  · obtain ⟨c, hc⟩ := G.isAddCyclic_iff_exists_zmultiples_eq_top.mp hc
    have hcyclic : G = AddSubgroup.zmultiples c := hc.symm
    have hc0 : c ≠ 0 := by
      intro hc0
      obtain ⟨j, hj, hp⟩ := (hν.and hae).exists
      have hmem := timePeriod_mem_group (h := h) hp
      change (j : ℝ) ∈ G at hmem
      rw [hcyclic, hc0, AddSubgroup.zmultiples_zero_eq_bot, AddSubgroup.mem_bot] at hmem
      exact (show (0 : ℝ) < j from hj).ne' hmem
    let d : ℝ≥0 := ⟨|c|, abs_nonneg c⟩
    have hdpos : 0 < d := abs_pos.mpr hc0
    have hGd : G = AddSubgroup.zmultiples (d : ℝ) := by
      change G = AddSubgroup.zmultiples |c|
      rcases le_total 0 c with hs | hs
      · rw [abs_of_nonneg hs, hcyclic]
      · rw [abs_of_nonpos hs, AddSubgroup.zmultiples_neg, hcyclic]
    have hdmem : (d : ℝ) ∈ G := hGd.symm ▸ AddSubgroup.mem_zmultiples (d : ℝ)
    refine Or.inr ⟨d, hdpos, timePeriod_of_group hdmem, ?_⟩
    filter_upwards [hae] with j hj
    have hjG : (j : ℝ) ∈ G := timePeriod_mem_group hj
    rw [hGd] at hjG
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp hjG
    rw [zsmul_eq_mul] at hn
    have hdpos' : (0 : ℝ) < d := hdpos
    have hn0 : 0 ≤ n := by
      have hnn : (0 : ℝ) ≤ (n : ℝ) :=
        nonneg_of_mul_nonneg_left (hn ▸ NNReal.coe_nonneg j) hdpos'
      exact_mod_cast hnn
    refine ⟨n.toNat, NNReal.coe_injective ?_⟩
    have hcast : (n.toNat : ℝ) = (n : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hn0
    rw [NNReal.coe_mul, NNReal.coe_natCast, hcast]
    exact hn.symm

end FifoFeedback
