module

public import Mathlib.InformationTheory.KullbackLeibler.ChainRule
public import FifoFeedback.MapProbability

public import FifoFeedback.ContinuousClosure
public import FifoFeedback.ContinuousSplit
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel

@[expose] public section

set_option backward.privateInPublic true


/-! # Continuous exact blocks from small relative entropy per packet -/

namespace FifoFeedback

open MeasureTheory InformationTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology ProbabilityTheory

private theorem klDiv_marginals_le {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [Nonempty B] [StandardBorelSpace B] (P : Measure (A × B)) [IsProbabilityMeasure P]
    (Q : Measure A) [IsProbabilityMeasure Q] (R : Measure B) [IsProbabilityMeasure R] :
    klDiv P.fst Q + klDiv P.snd R ≤ klDiv P (Q.prod R) := by
  have hchain := klDiv_compProd_eq_add P.fst Q P.condKernel (Kernel.const A R)
  rw [P.disintegrate P.condKernel, Measure.compProd_const, Measure.compProd_const] at hchain
  have hs := klDiv_map_le P (P.fst.prod R) (measurable_snd : Measurable (Prod.snd : A × B → B))
  change klDiv P.snd (P.fst.prod R).snd ≤ _ at hs
  rw [Measure.snd_prod] at hs
  rw [hchain]
  exact add_le_add_right hs _

/-- Accumulate the vector of interdeparture gaps into departure times. -/
def continuousSums : {n : ℕ} → ContinuousBlock n → ContinuousBlock n
  | 0, _ => ()
  | _ + 1, y =>
    let d := continuousSums y.1
    (d, continuousLast d + y.2)

@[fun_prop]
theorem measurable_continuousSums (n : ℕ) : Measurable (@continuousSums n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have hp := ih.comp (measurable_fst : Measurable
      (Prod.fst : ContinuousBlock n × ℝ≥0 → ContinuousBlock n))
    exact hp.prodMk (((measurable_continuousLast n).comp hp).add measurable_snd)

/-- The law of departure times with independent and identically distributed gaps. -/
noncomputable def continuousIidDepartures (Q : Measure ℝ≥0) (n : ℕ) :
    Measure (ContinuousBlock n) :=
  (continuousServices Q n).map continuousSums

instance continuousIidDepartures_isProbabilityMeasure (Q : Measure ℝ≥0)
    [IsProbabilityMeasure Q] (n : ℕ) : IsProbabilityMeasure (continuousIidDepartures Q n) :=
  FifoFeedback.probability_map (measurable_continuousSums n).aemeasurable

private def continuousAddTime : {n : ℕ} → ContinuousBlock n → ℝ≥0 → ContinuousBlock n
  | 0, _, _ => ()
  | _ + 1, a, t => (continuousAddTime a.1 t, t + a.2)

private theorem continuousShift_addTime {n : ℕ} (a : ContinuousBlock n) (t : ℝ≥0) :
    continuousShift (continuousAddTime a t) t = a := by
  induction n with
  | zero => cases a; rfl
  | succ n ih =>
    change (continuousShift (continuousAddTime a.1 t) t, t + a.2 - t) = a
    rw [ih, add_tsub_cancel_left]

private theorem continuousSums_split {k n : ℕ} (a : ContinuousBlock (k + n)) :
    let z := continuousSplit k n a
    let p := continuousSums z.1
    continuousSplit k n (continuousSums a) =
      (p, continuousAddTime (continuousSums z.2) (continuousLast p)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let p := continuousSums (continuousSplit k n a.1).1
    have h : continuousSplit k n (continuousSums a.1) =
        (p, continuousAddTime (continuousSums (continuousSplit k n a.1).2) (continuousLast p)) :=
      ih a.1
    simp only [continuousSums, continuousSplit, continuousAddTime]
    rw [h]
    cases n with
    | zero => simp [p, continuousSums, continuousLast, continuousSplit]
    | succ n =>
      have he : continuousLast (continuousSums a.1) =
          continuousLast (continuousSplit k (n + 1) (continuousSums a.1)).2 := rfl
      rw [he, h]
      exact Prod.ext rfl (Prod.ext rfl (add_assoc _ _ _))

theorem continuousCut_sums (k n : ℕ) (a : ContinuousBlock (k + n)) :
    continuousCut k n (continuousSums a) =
      Prod.map continuousSums continuousSums (continuousSplit k n a) := by
  unfold continuousCut
  rw [continuousSums_split]
  exact Prod.ext rfl (continuousShift_addTime _ _)

theorem continuousIidDepartures_cut (Q : Measure ℝ≥0) [IsProbabilityMeasure Q] (k n : ℕ) :
    (continuousIidDepartures Q (k + n)).map (continuousCut k n) =
      (continuousIidDepartures Q k).prod (continuousIidDepartures Q n) := by
  have hp := continuousServices_isProbabilityMeasure Q k
  have hs := continuousServices_isProbabilityMeasure Q n
  unfold continuousIidDepartures
  rw [Measure.map_map (measurable_continuousCut k n) (measurable_continuousSums (k + n)),
    Measure.map_prod_map _ _ (measurable_continuousSums k) (measurable_continuousSums n),
    ← continuousServices_split Q k n,
    Measure.map_map ((measurable_continuousSums k).prodMap (measurable_continuousSums n))
      (measurable_continuousSplit k n)]
  exact congrArg (fun f => (continuousServices Q (k + n)).map f)
    (funext (continuousCut_sums k n))

theorem continuousIidDepartures_prefix (Q : Measure ℝ≥0) [IsProbabilityMeasure Q] (n : ℕ) :
    (continuousIidDepartures Q (n + 1)).map Prod.fst = continuousIidDepartures Q n := by
  have hp := continuousIidDepartures_isProbabilityMeasure Q 1
  have hcut := congrArg (fun P : Measure (ContinuousBlock n × ContinuousBlock 1) => P.fst)
    (continuousIidDepartures_cut Q n 1)
  rw [Measure.fst_prod, Measure.fst,
    Measure.map_map measurable_fst (measurable_continuousCut n 1)] at hcut
  exact hcut

private instance continuousBlock_nonempty (n : ℕ) : Nonempty (ContinuousBlock n) :=
  ⟨simultaneousArrivals 0 n⟩

theorem continuousDivergence_prefix_add_suffix (Q : Measure ℝ≥0) [IsProbabilityMeasure Q]
    (k n : ℕ) (P : Measure (ContinuousBlock (k + n))) [IsProbabilityMeasure P] :
    klDiv (P.map (Prod.fst ∘ continuousSplit k n)) (continuousIidDepartures Q k) +
      klDiv (P.map (Prod.snd ∘ continuousCut k n)) (continuousIidDepartures Q n) ≤
      klDiv P (continuousIidDepartures Q (k + n)) := by
  let P' := P.map (continuousCut k n)
  have hP' : IsProbabilityMeasure P' :=
    FifoFeedback.probability_map (measurable_continuousCut k n).aemeasurable
  have hp := continuousIidDepartures_isProbabilityMeasure Q k
  have hs := continuousIidDepartures_isProbabilityMeasure Q n
  have h := klDiv_marginals_le P' (continuousIidDepartures Q k) (continuousIidDepartures Q n)
  refine le_trans ?_ (klDiv_map_le P (continuousIidDepartures Q (k + n))
    (measurable_continuousCut k n))
  rw [continuousIidDepartures_cut]
  unfold P' Measure.fst Measure.snd at h
  rwa [Measure.map_map measurable_fst (measurable_continuousCut k n),
    Measure.map_map measurable_snd (measurable_continuousCut k n)] at h

/-- A long no-feedback block with small relative entropy per disjoint block
contains a block of the requested size with small relative entropy. -/
theorem continuous_exists_small_divergence_block (F Q : Measure ℝ≥0)
    [IsProbabilityMeasure F] [IsProbabilityMeasure Q] {k : ℕ} (r : ℕ)
    (μ : Measure (ContinuousBlock (r * k))) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ a ∂μ, continuousOrdered a) {ε : ℝ≥0∞}
    (h : klDiv (continuousOutput F μ) (continuousIidDepartures Q (r * k)) < (r : ℝ≥0∞) * ε) :
    ∃ β : Measure (ContinuousBlock k), IsProbabilityMeasure β ∧
      (∀ᵐ a ∂β, continuousOrdered a) ∧
      klDiv (continuousOutput F β) (continuousIidDepartures Q k) < ε := by
  induction r with
  | zero => simp at h
  | succ r ih =>
    let m := r * k
    have he : (r + 1) * k = m + k := Nat.succ_mul r k
    revert μ hμ h
    rw [he]
    intro μ hprob hμ h
    let γ := μ.map (Prod.fst ∘ continuousSplit m k)
    have hpγ : IsProbabilityMeasure γ := FifoFeedback.probability_map
      (measurable_fst.comp (measurable_continuousSplit m k)).aemeasurable
    have hoγ := continuousOrdered_split_prefix m k hμ
    obtain ⟨β, hprobβ, hoβ, heβ⟩ := continuousOutput_cut_realizable F m k μ hμ
    by_cases hs : klDiv (continuousOutput F β) (continuousIidDepartures Q k) < ε
    · exact ⟨β, hprobβ, hoβ, hs⟩
    · have hP := continuousOutput_isProbabilityMeasure F μ
      have hb := continuousDivergence_prefix_add_suffix Q m k (continuousOutput F μ)
      rw [continuousOutput_split_prefix F, heβ] at hb
      change klDiv (continuousOutput F γ) (continuousIidDepartures Q (r * k)) + _ ≤ _ at hb
      have hlt : klDiv (continuousOutput F γ) (continuousIidDepartures Q (r * k)) <
          (r : ℝ≥0∞) * ε := by
        by_contra! hn
        have hh := (add_le_add hn (le_of_not_gt hs)).trans_lt (hb.trans_lt h)
        rw [Nat.cast_succ, add_mul, one_mul] at hh
        exact (lt_irrefl _ hh)
      exact ih γ hoγ hlt

/-- For packet counts tending to infinity, vanishing relative
entropy per packet gives the exact arrival laws at all finite lengths. -/
theorem continuous_exact_blocks_of_per_packet_divergence (F Q : Measure ℝ≥0)
    [IsProbabilityMeasure F] [IsProbabilityMeasure Q]
    (hF : ∀ δ : ℝ≥0, 0 < δ → F (Iic δ) ≠ 0)
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (μ : (j : ℕ) → ProbabilityMeasure (ContinuousBlock (N j)))
    (hμ : ∀ j, ∀ᵐ a ∂(μ j : Measure (ContinuousBlock (N j))), continuousOrdered a)
    (h : Tendsto
      (fun j => klDiv (continuousOutput F (μ j : Measure (ContinuousBlock (N j))))
        (continuousIidDepartures Q (N j)) / ((N j : ℕ) : ℝ≥0∞)) atTop (𝓝 0)) :
    ∃ α : (n : ℕ) → ProbabilityMeasure (ContinuousBlock n),
      (∀ n, ∀ᵐ a ∂(α n : Measure (ContinuousBlock n)), continuousOrdered a) ∧
      (∀ n, continuousOutput F (α n : Measure (ContinuousBlock n)) = continuousIidDepartures Q n) ∧
      (∀ n, (α (n + 1) : Measure (ContinuousBlock (n + 1))).map Prod.fst =
        (α n : Measure (ContinuousBlock n))) := by
  have happrox (k : ℕ) (ε : ℝ≥0∞) (hε : 0 < ε) : ∃ β : ProbabilityMeasure (ContinuousBlock k),
      (∀ᵐ a ∂(β : Measure (ContinuousBlock k)), continuousOrdered a) ∧
      klDiv (continuousOutput F (β : Measure (ContinuousBlock k))) (continuousIidDepartures Q k) < ε := by
    cases k with
    | zero =>
      refine ⟨⟨Measure.dirac (), Measure.dirac.isProbabilityMeasure⟩, ae_of_all _ fun _ => trivial, ?_⟩
      simpa [continuousOutput, continuousIidDepartures, continuousServices, continuousSums,
        continuousDeparture, Measure.dirac_prod_dirac] using hε
    | succ k =>
      let k' := k + 1
      let b : ℝ≥0∞ := 2 * (k' : ℝ≥0∞)
      have hb : 0 < b := by dsimp [b, k']; positivity
      have hbt : b ≠ ⊤ := by dsimp [b]; exact ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.natCast_ne_top _)
      have hl := ENNReal.Tendsto.mul_const (b := b) h (.inr hbt)
      rw [zero_mul] at hl
      obtain ⟨j, hj, hd⟩ := ((hN.eventually_ge_atTop k').and (hl.eventually_lt_const hε)).exists
      let r := N j / k'
      let s := N j % k'
      have hlen : r * k' + s = N j := by
        simpa only [r, s, mul_comm] using Nat.div_add_mod (N j) k'
      have hr : 0 < r := by
        dsimp [r]
        exact Nat.div_pos hj (Nat.succ_pos k)
      have hs : s < k' := Nat.mod_lt _ (Nat.succ_pos k)
      have hbound : N j ≤ r * (2 * k') := by
        calc
          N j = r * k' + s := hlen.symm
          _ ≤ r * k' + k' := Nat.add_le_add_left hs.le _
          _ ≤ r * k' + r * k' := Nat.add_le_add_left (Nat.le_mul_of_pos_left _ hr) _
          _ = r * (2 * k') := by ring
      have hbound' : ((N j : ℕ) : ℝ≥0∞) ≤ (r : ℝ≥0∞) * b := by
        dsimp [b]
        exact_mod_cast hbound
      have hr0 : (r : ℝ≥0∞) ≠ 0 := by exact_mod_cast hr.ne'
      have hquot : ((N j : ℕ) : ℝ≥0∞) / (r : ℝ≥0∞) ≤ b :=
        ENNReal.div_le_of_le_mul (by simpa only [mul_comm] using hbound')
      let D := klDiv (continuousOutput F (μ j : Measure (ContinuousBlock (N j))))
        (continuousIidDepartures Q (N j))
      have hNj0 : ((N j : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (lt_of_lt_of_le (Nat.succ_pos k) hj).ne'
      have hNjt : ((N j : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
      have hratio : D / (r : ℝ≥0∞) ≤ (D / ((N j : ℕ) : ℝ≥0∞)) * b := by
        calc
          _ = (D / ((N j : ℕ) : ℝ≥0∞)) * (((N j : ℕ) : ℝ≥0∞) / (r : ℝ≥0∞)) := by
            rw [← mul_div_assoc, ENNReal.div_mul_cancel hNj0 hNjt]
          _ ≤ _ := by gcongr
      have hdiv := (hratio.trans_lt hd)
      have hD : D < (r : ℝ≥0∞) * ε := by
        rw [mul_comm (r : ℝ≥0∞) ε]
        exact (ENNReal.div_lt_iff (.inl hr0) (.inl (ENNReal.natCast_ne_top r))).mp hdiv
      have hshort : ∃ P : ProbabilityMeasure (ContinuousBlock (r * k' + s)),
          (∀ᵐ a ∂(P : Measure (ContinuousBlock (r * k' + s))), continuousOrdered a) ∧
          klDiv (continuousOutput F (P : Measure (ContinuousBlock (r * k' + s))))
            (continuousIidDepartures Q (r * k' + s)) < (r : ℝ≥0∞) * ε := by
        rw [hlen]
        exact ⟨μ j, hμ j, hD⟩
      obtain ⟨P, hP, hDp⟩ := hshort
      let ρ := (P : Measure (ContinuousBlock (r * k' + s))).map (Prod.fst ∘ continuousSplit (r * k') s)
      have hρ : IsProbabilityMeasure ρ := FifoFeedback.probability_map
        (measurable_fst.comp (measurable_continuousSplit (r * k') s)).aemeasurable
      have hprob := continuousOutput_isProbabilityMeasure F (P : Measure (ContinuousBlock (r * k' + s)))
      have hcut := continuousDivergence_prefix_add_suffix Q (r * k') s (continuousOutput F
        (P : Measure (ContinuousBlock (r * k' + s))))
      rw [continuousOutput_split_prefix F] at hcut
      have hρD : klDiv (continuousOutput F ρ) (continuousIidDepartures Q (r * k')) < (r : ℝ≥0∞) * ε :=
        (le_trans (le_add_right (le_refl _)) hcut).trans_lt hDp
      obtain ⟨β, hprobβ, hβ, hβD⟩ := continuous_exists_small_divergence_block F Q r ρ
        (continuousOrdered_split_prefix (r * k') s hP) hρD
      exact ⟨⟨β, hprobβ⟩, hβ, hβD⟩
  let qi (k : ℕ) : ProbabilityMeasure (ContinuousBlock k) :=
    ⟨continuousIidDepartures Q k, continuousIidDepartures_isProbabilityMeasure Q k⟩
  choose β hβ hβD using fun k j : ℕ => happrox k (ENNReal.ofReal (1 / ((j : ℝ) + 1))) (by positivity)
  have hδ : Tendsto (fun j : ℕ => ENNReal.ofReal (1 / ((j : ℝ) + 1))) atTop (𝓝 0) := by
    have hl := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 1)
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp hl
  have hconv (k : ℕ) := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hδ
    (fun _ => zero_le) (fun j => (hβD k j).le)
  obtain ⟨α, hα, he, hp⟩ := continuousExactBlocks_of_klDiv_tendsto F hF qi
    (continuousIidDepartures_prefix Q) β hβ hconv
  exact ⟨α, hα, fun n => congrArg Subtype.val (he n), hp⟩

end FifoFeedback
