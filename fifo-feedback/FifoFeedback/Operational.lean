module

public import FifoFeedback.UniformMessages

public import FifoFeedback.BlockInverse
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Topology.Instances.ENNReal.Lemmas

@[expose] public section


/-!
# Operational capacities for the slotted queue

The parameter `M` represents `M + 1` messages, with a uniform prior. Encoders
receive the exact departure history of earlier packets. An admissible code
must have strictly increasing arrivals on the support of its trials. Rates
are measured in nats per slot.
-/

namespace FifoFeedback

open Filter
open scoped ENNReal Topology

inductive Feedback
  | none
  | full

abbrev Encoder (M : ℕ) := (i : ℕ) → Fin (M + 1) → Block i → ℕ

def lastDeparture {n : ℕ} (d : Block n) : ℕ :=
  if hn : 0 < n then d ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ else 0

def run {M : ℕ} (f : Encoder M) (u : Fin (M + 1)) (s : ℕ → ℕ) :
    (n : ℕ) → Block n
  | 0 => Fin.elim0
  | i + 1 =>
    let d := run f u s i
    Fin.snoc d (max (f i u d) (lastDeparture d) + s i)

@[simp] theorem lastDeparture_snoc {n : ℕ} (d : Block n) (x : ℕ) :
    lastDeparture (Fin.snoc d x : Block (n + 1)) = x := by
  rw [lastDeparture, dif_pos (Nat.succ_pos n)]
  change (Fin.snoc d x : Block (n + 1)) (Fin.last n) = x
  simp

@[simp] theorem run_castSucc {M i : ℕ} (f : Encoder M) (u : Fin (M + 1))
    (s : ℕ → ℕ) (j : Fin i) :
    run f u s (i + 1) j.castSucc = run f u s i j := by
  rw [run, Fin.snoc_castSucc]

theorem run_eq_departure {M : ℕ} (f : Encoder M) (u : Fin (M + 1)) (s : ℕ → ℕ)
    (i : ℕ) :
    lastDeparture (run f u s i) =
      departure (fun j => f j u (run f u s j)) s i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [run, lastDeparture_snoc, departure_succ, ih]

theorem run_coord {M n : ℕ} (f : Encoder M) (u : Fin (M + 1)) (s : ℕ → ℕ)
    (i : Fin n) : run f u s n i = lastDeparture (run f u s (i.val + 1)) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change run f u s (n + 1) (Fin.last n) = lastDeparture (run f u s (n + 1))
      rw [run, Fin.snoc_last, lastDeparture_snoc]
    · rw [run_castSucc]
      exact ih j

structure Code (n M : ℕ) where
  encode : Encoder M
  decode : Block n → Fin (M + 1)

namespace Code

def permitted {n M : ℕ} (c : Code n M) (fb : Feedback) : Prop :=
  match fb with
  | .none => ∀ i < n, ∀ u d d', c.encode i u d = c.encode i u d'
  | .full => True

def outputs {n M : ℕ} (c : Code n M) (u : Fin (M + 1)) (s : Block n) :
    Block n × Block n :=
  let service := extendBlock s
  (fun i => c.encode i u (run c.encode u service i), run c.encode u service n)

theorem outputs_departureBlock {n M : ℕ} (c : Code n M) (u : Fin (M + 1)) (s : Block n) :
    (c.outputs u s).2 = departureBlock (c.outputs u s).1 s := by
  funext i
  rw [departureBlock]
  change run c.encode u (extendBlock s) n i = _
  rw [run_coord, run_eq_departure]
  apply departure_congr_prefix
  · intro j hj
    have hjn : j < n := by have := i.isLt; omega
    exact (extendBlock_apply (c.outputs u s).1 ⟨j, hjn⟩).symm
  · intros; rfl

def arrivals {n M : ℕ} (c : Code n M) (u : Fin (M + 1)) : Block n :=
  fun i => c.encode i u (fun _ => 0)

theorem outputs_none {n M : ℕ} {c : Code n M} (hc : c.permitted .none)
    (u : Fin (M + 1)) (s : Block n) :
    c.outputs u s = (c.arrivals u, departureBlock (c.arrivals u) s) := by
  have ha : (c.outputs u s).1 = c.arrivals u := by
    funext i
    exact hc i i.isLt u _ _
  exact Prod.ext ha (by rw [outputs_departureBlock, ha])

def freeze {n M : ℕ} (c : Code n M) (s : Block n) : Code n M :=
  ⟨fun i u _ => c.encode i u (run c.encode u (extendBlock s) i), c.decode⟩

theorem freeze_permitted {n M : ℕ} (c : Code n M) (s : Block n) :
    (c.freeze s).permitted .none := by
  simp [permitted, freeze]

theorem freeze_run {n M : ℕ} (c : Code n M) (s : Block n) (u : Fin (M + 1))
    (i : ℕ) :
    run (c.freeze s).encode u (extendBlock s) i =
      run c.encode u (extendBlock s) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [run]
    rw [ih]
    rfl

@[simp] theorem freeze_outputs {n M : ℕ} (c : Code n M) (s : Block n) (u : Fin (M + 1)) :
    (c.freeze s).outputs u s = c.outputs u s := by
  simp only [outputs, freeze_run]
  rfl

end Code

/-- A fresh independent sample at each packet. -/
noncomputable def iidBlock (p : PMF ℕ) : (n : ℕ) → PMF (Block n)
  | 0 => PMF.pure Fin.elim0
  | n + 1 => (iidBlock p n).bind (fun xs => p.map (fun x => Fin.snoc xs x))

@[simp] theorem iidBlock_pure (b n : ℕ) :
    iidBlock (PMF.pure b) n = PMF.pure (fun _ => b) := by
  induction n with
  | zero =>
    rw [iidBlock]
    exact congrArg PMF.pure (Subsingleton.elim _ _)
  | succ n ih =>
    simp only [iidBlock, ih, PMF.pure_bind, PMF.pure_map]
    congr 1
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

namespace Code

noncomputable def outcomeLaw {n M : ℕ} (c : Code n M) (p : PMF ℕ) :
    PMF (Fin (M + 1) × Block n × Block n) :=
  (FifoFeedback.uniformMessages (Fin (M + 1))).bind
    (fun u => (iidBlock p n).map (fun s => (u, c.outputs u s)))

def strictArrivals {n M : ℕ} (c : Code n M) (p : PMF ℕ) : Prop :=
  ∀ x ∈ (c.outcomeLaw p).support, StrictMono x.2.1

noncomputable def expectedTime {n M : ℕ} (c : Code n M) (p : PMF ℕ) : ℝ≥0∞ :=
  ∑' x, c.outcomeLaw p x * (lastDeparture x.2.2 : ℝ≥0∞)

noncomputable def error {n M : ℕ} (c : Code n M) (p : PMF ℕ) : ℝ≥0∞ :=
  ∑' x, if c.decode x.2.2 = x.1 then 0 else c.outcomeLaw p x

structure Meets {n M : ℕ} (c : Code n M) (p : PMF ℕ) (fb : Feedback)
    (T : ℝ) (ε : ℝ≥0∞) : Prop where
  permitted : c.permitted fb
  strictArrivals : c.strictArrivals p
  time : c.expectedTime p ≤ ENNReal.ofReal T
  error : c.error p ≤ ε

theorem Meets.full {n M : ℕ} {c : Code n M} {p : PMF ℕ} {fb : Feedback}
    {T : ℝ} {ε : ℝ≥0∞} (h : c.Meets p fb T ε) :
    c.Meets p .full T ε :=
  ⟨trivial, h.strictArrivals, h.time, h.error⟩

theorem freeze_outcomeLaw_pure {n M : ℕ} (c : Code n M) (b : ℕ) :
    (c.freeze (fun _ => b)).outcomeLaw (PMF.pure b) = c.outcomeLaw (PMF.pure b) := by
  simp only [outcomeLaw, iidBlock_pure, PMF.pure_map, freeze_outputs]

theorem Meets.freeze_pure {n M : ℕ} {c : Code n M} {b : ℕ} {fb : Feedback}
    {T : ℝ} {ε : ℝ≥0∞} (h : c.Meets (PMF.pure b) fb T ε) :
    (c.freeze (fun _ => b)).Meets (PMF.pure b) .none T ε := by
  refine ⟨c.freeze_permitted _, ?_, ?_, ?_⟩
  · simpa only [Code.strictArrivals, freeze_outcomeLaw_pure] using h.strictArrivals
  · simpa only [Code.expectedTime, freeze_outcomeLaw_pure] using h.time
  · change (∑' x, if c.decode x.2.2 = x.1 then 0 else
      (c.freeze (fun _ => b)).outcomeLaw (PMF.pure b) x) ≤ ε
    rw [freeze_outcomeLaw_pure]
    exact h.error

end Code

noncomputable def mean (p : PMF ℕ) : ℝ≥0∞ :=
  ∑' k, p k * (k : ℝ≥0∞)

def interior (p : PMF ℕ) (rate : ℝ) : Prop :=
  0 < rate ∧ rate * (mean p).toReal < 1

def AchievableAt (p : PMF ℕ) (fb : Feedback) (rate R : ℝ) : Prop :=
  ∀ γ : ℝ, 0 < γ →
    ∃ ε : ℕ → ℝ≥0∞, Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, ∃ (M : ℕ) (c : Code n M),
        c.Meets p fb (n / rate) (ε n) ∧
          R - γ < rate * Real.log (M + 1) / n

def Achievable (p : PMF ℕ) (fb : Feedback) (R : ℝ) : Prop :=
  ∀ γ : ℝ, 0 < γ →
    ∃ (T : ℕ → ℝ) (ε : ℕ → ℝ≥0∞), Tendsto T atTop atTop ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ j in atTop, ∃ (n M : ℕ) (c : Code n M),
        0 < n ∧ 0 < T j ∧ c.Meets p fb (T j) (ε j) ∧ R - γ < Real.log (M + 1) / T j

noncomputable def capacityAt (p : PMF ℕ) (fb : Feedback) (rate : ℝ) : ℝ≥0∞ :=
  ⨆ R : {R : ℝ // AchievableAt p fb rate R}, ENNReal.ofReal (R : ℝ)

noncomputable def capacity (p : PMF ℕ) (fb : Feedback) : ℝ≥0∞ :=
  ⨆ R : {R : ℝ // Achievable p fb R}, ENNReal.ofReal (R : ℝ)

theorem achievableAt_full {p : PMF ℕ} {fb : Feedback} {rate R : ℝ}
    (h : AchievableAt p fb rate R) : AchievableAt p .full rate R := by
  intro γ hγ
  obtain ⟨ε, hε, hcode⟩ := h γ hγ
  refine ⟨ε, hε, hcode.mono ?_⟩
  rintro n ⟨M, c, hc, hr⟩
  exact ⟨M, c, hc.full, hr⟩

theorem achievable_full {p : PMF ℕ} {fb : Feedback} {R : ℝ}
    (h : Achievable p fb R) : Achievable p .full R := by
  intro γ hγ
  obtain ⟨T, ε, hT, hε, hcode⟩ := h γ hγ
  refine ⟨T, ε, hT, hε, hcode.mono ?_⟩
  rintro j ⟨n, M, c, hn, htime, hc, hr⟩
  exact ⟨n, M, c, hn, htime, hc.full, hr⟩

theorem capacityAt_le_full (p : PMF ℕ) (fb : Feedback) (rate : ℝ) :
    capacityAt p fb rate ≤ capacityAt p .full rate := by
  refine iSup_le fun R => ?_
  exact le_iSup (fun S : {S : ℝ // AchievableAt p .full rate S} =>
    ENNReal.ofReal (S : ℝ)) ⟨R, achievableAt_full R.property⟩

theorem capacity_le_full (p : PMF ℕ) (fb : Feedback) :
    capacity p fb ≤ capacity p .full := by
  refine iSup_le fun R => ?_
  exact le_iSup (fun S : {S : ℝ // Achievable p .full S} =>
    ENNReal.ofReal (S : ℝ)) ⟨R, achievable_full R.property⟩

theorem achievableAt_none_of_pure {b : ℕ} {fb : Feedback} {rate R : ℝ}
    (h : AchievableAt (PMF.pure b) fb rate R) :
    AchievableAt (PMF.pure b) .none rate R := by
  intro γ hγ
  obtain ⟨ε, hε, hcode⟩ := h γ hγ
  refine ⟨ε, hε, hcode.mono ?_⟩
  rintro n ⟨M, c, hc, hr⟩
  exact ⟨M, c.freeze (fun _ => b), hc.freeze_pure, hr⟩

theorem achievable_none_of_pure {b : ℕ} {fb : Feedback} {R : ℝ}
    (h : Achievable (PMF.pure b) fb R) :
    Achievable (PMF.pure b) .none R := by
  intro γ hγ
  obtain ⟨T, ε, hT, hε, hcode⟩ := h γ hγ
  refine ⟨T, ε, hT, hε, hcode.mono ?_⟩
  rintro j ⟨n, M, c, hn, htime, hc, hr⟩
  exact ⟨n, M, c.freeze (fun _ => b), hn, htime, hc.freeze_pure, hr⟩

theorem capacityAt_pure (b : ℕ) (rate : ℝ) :
    capacityAt (PMF.pure b) .none rate = capacityAt (PMF.pure b) .full rate := by
  apply le_antisymm (capacityAt_le_full _ _ _)
  refine iSup_le fun R => ?_
  exact le_iSup (fun S : {S : ℝ // AchievableAt (PMF.pure b) .none rate S} =>
    ENNReal.ofReal (S : ℝ)) ⟨R, achievableAt_none_of_pure R.property⟩

theorem capacity_pure (b : ℕ) :
    capacity (PMF.pure b) .none = capacity (PMF.pure b) .full := by
  apply le_antisymm (capacity_le_full _ _)
  refine iSup_le fun R => ?_
  exact le_iSup (fun S : {S : ℝ // Achievable (PMF.pure b) .none S} =>
    ENNReal.ofReal (S : ℝ)) ⟨R, achievable_none_of_pure R.property⟩

def DeterministicService (p : PMF ℕ) : Prop :=
  ∃ b : ℕ, 0 < b ∧ p = PMF.pure b

def ShiftedGeometricService (p : PMF ℕ) : Prop :=
  ∃ (shift : ℕ) (θ : ℝ), 0 < θ ∧ θ < 1 ∧
    ∀ k : ℕ, (p k).toReal =
      if shift < k then θ * (1 - θ) ^ (k - shift - 1) else 0

/-- The fixed-rate slotted conclusion of Theorem 1.1. -/
def SlottedFixedRateClassification : Prop :=
  ∀ (p : PMF ℕ) (rate : ℝ), p 0 = 0 → mean p ≠ ⊤ → interior p rate →
    (capacityAt p .none rate = capacityAt p .full rate ↔
      DeterministicService p ∨ ShiftedGeometricService p)

/-- The unrestricted-budget slotted conclusion of Theorem 1.1. -/
def SlottedOptimizedClassification : Prop :=
  ∀ p : PMF ℕ, p 0 = 0 → mean p ≠ ⊤ →
    (capacity p .none = capacity p .full ↔
      DeterministicService p ∨ ShiftedGeometricService p)

end FifoFeedback
