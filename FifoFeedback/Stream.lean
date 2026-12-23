module

public import FifoFeedback.MapProbability

public import FifoFeedback.Prefix
public import FifoFeedback.DiscreteInformation
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj

@[expose] public section

set_option backward.privateInPublic true


/-! # Infinite slotted arrival laws from consistent prefixes -/

namespace FifoFeedback

open MeasureTheory Set ProbabilityTheory Preorder

abbrev Schedule := ℕ → ℕ

def takePrefix (n : ℕ) (a : Schedule) : Block n := fun i => a i

theorem takePrefix_measurable (n : ℕ) : Measurable (takePrefix n) :=
  Measurable.of_eval (fun _ => measurable_pi_apply _)

private def fromIic (n : ℕ) (a : Finset.Iic n → ℕ) : Block (n + 1) :=
  fun i => a ⟨i, Finset.mem_Iic.mpr (Nat.le_of_lt_succ i.isLt)⟩

private def toIic (n : ℕ) (a : Block (n + 1)) : Finset.Iic n → ℕ :=
  fun i => a ⟨i, Nat.lt_succ_of_le (Finset.mem_Iic.mp i.property)⟩

private theorem measurable_fromIic (n : ℕ) : Measurable (fromIic n) :=
  Measurable.of_eval (fun _ => measurable_pi_apply _)

private theorem measurable_toIic (n : ℕ) : Measurable (toIic n) :=
  Measurable.of_eval (fun _ => measurable_pi_apply _)

private noncomputable def prefixMeasure (α : (n : ℕ) → PMF (Block n)) (n : ℕ) :
    Measure (Finset.Iic n → ℕ) :=
  (α (n + 1)).toMeasure.map (toIic n)

private instance (α : (n : ℕ) → PMF (Block n)) (n : ℕ) :
    IsProbabilityMeasure (prefixMeasure α n) :=
  FifoFeedback.probability_map (measurable_toIic n).aemeasurable

private noncomputable def nextPrefixLaw (α : (n : ℕ) → PMF (Block n)) (n : ℕ) :
    Measure ((Finset.Iic n → ℕ) × ℕ) :=
  (prefixMeasure α (n + 1)).map (fun a => (frestrictLe₂ (π := fun _ : ℕ => ℕ) (Nat.le_succ n) a, a ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩))

private instance (α : (n : ℕ) → PMF (Block n)) (n : ℕ) :
    IsProbabilityMeasure (nextPrefixLaw α n) := by
  unfold nextPrefixLaw
  exact FifoFeedback.probability_map (by fun_prop)

private theorem nextPrefixLaw_fst {α : (n : ℕ) → PMF (Block n)}
    (h : ∀ n, (α (n + 1)).map (fun a : Block (n + 1) => Fin.init a) = α n) (n : ℕ) :
    (nextPrefixLaw α n).fst = prefixMeasure α n := by
  unfold nextPrefixLaw prefixMeasure Measure.fst
  rw [Measure.map_map measurable_fst (by fun_prop), Measure.map_map (by fun_prop) (measurable_toIic _)]
  rw [← h (n + 1), pmf_toMeasure_map _ (measurable_of_countable _),
    Measure.map_map (measurable_toIic n) (measurable_of_countable _)]
  rfl

private def joinIic (n : ℕ) (z : (Finset.Iic n → ℕ) × ℕ) : Finset.Iic (n + 1) → ℕ :=
  fun i => if hi : i.val ≤ n then z.1 ⟨i, Finset.mem_Iic.mpr hi⟩ else z.2

private theorem joinIic_measurable (n : ℕ) : Measurable (joinIic n) := by
  apply measurable_pi_lambda
  intro i
  by_cases h : i.val ≤ n
  · simpa [joinIic, h, Function.comp_def] using (measurable_pi_apply (⟨i, Finset.mem_Iic.mpr h⟩ : Finset.Iic n)).comp measurable_fst
  · simpa [joinIic, h] using (measurable_snd : Measurable (Prod.snd : ((Finset.Iic n → ℕ) × ℕ) → ℕ))

private theorem joinIic_split (n : ℕ) (a : Finset.Iic (n + 1) → ℕ) :
    joinIic n (frestrictLe₂ (π := fun _ : ℕ => ℕ) (Nat.le_succ n) a, a ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩) = a := by
  funext i
  by_cases h : i.val ≤ n
  · simp only [joinIic, dif_pos h]
    rfl
  · rw [joinIic, dif_neg h]
    have hi := Finset.mem_Iic.mp i.property
    have he : i = ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩ := Subtype.ext (by change i.val = n + 1; omega)
    rw [he]

private theorem nextPrefixLaw_join (α : (n : ℕ) → PMF (Block n)) (n : ℕ) :
    (nextPrefixLaw α n).map (joinIic n) = prefixMeasure α (n + 1) := by
  rw [nextPrefixLaw, Measure.map_map (joinIic_measurable n) (by fun_prop)]
  have he : joinIic n ∘ (fun a : Finset.Iic (n + 1) → ℕ =>
      (frestrictLe₂ (π := fun _ : ℕ => ℕ) (Nat.le_succ n) a, a ⟨n + 1, Finset.mem_Iic.mpr le_rfl⟩)) = id :=
    funext (joinIic_split n)
  rw [he, Measure.map_id]

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 20000 in
/-- A consistent sequence of finite laws extends to a probability law on
its entire schedule, using the conditional law of each next arrival. -/
theorem exists_schedule_measure (α : (n : ℕ) → PMF (Block n))
    (h : ∀ n, (α (n + 1)).map (fun a : Block (n + 1) => Fin.init a) = α n) :
    ∃ P : Measure Schedule, IsProbabilityMeasure P ∧
      ∀ n, P.map (takePrefix n) = (α n).toMeasure := by
  let κ (n : ℕ) : Kernel (Finset.Iic n → ℕ) ℕ := (nextPrefixLaw α n).condKernel
  let _ : ∀ n, IsMarkovKernel (κ n) := fun _ => inferInstance
  let μ₀ := (α 1).map (fun a => a 0)
  let P : Measure Schedule := Kernel.trajMeasure (X := fun _ : ℕ => ℕ) μ₀.toMeasure κ
  let _ : IsProbabilityMeasure P := inferInstanceAs (IsProbabilityMeasure (Kernel.trajMeasure (X := fun _ : ℕ => ℕ) μ₀.toMeasure κ))
  have hprefix (n : ℕ) : P.map (frestrictLe (π := fun _ : ℕ => ℕ) n) = prefixMeasure α n := by
    induction n with
    | zero =>
      unfold P Kernel.trajMeasure
      rw [Measure.map_comp _ _ (measurable_frestrictLe _), Kernel.traj_map_frestrictLe,
        Kernel.partialTraj_self, Measure.id_comp]
      unfold μ₀ prefixMeasure
      rw [pmf_toMeasure_map _ (measurable_of_countable _),
        Measure.map_map (by fun_prop) (measurable_of_countable _)]
      congr 1
      funext a i
      have h0 : i.val = 0 := Nat.eq_zero_of_le_zero (Finset.mem_Iic.mp i.property)
      simp [toIic, h0]
    | succ n ih =>
      have hh := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
        (X := fun _ : ℕ => ℕ) (μ₀ := μ₀.toMeasure) (κ := κ) (a := n)
      change P.map (frestrictLe (π := fun _ : ℕ => ℕ) n) ⊗ₘ κ n =
        P.map (fun x => (frestrictLe n x, x (n + 1))) at hh
      rw [ih, ← nextPrefixLaw_fst h n] at hh
      have hdis := (nextPrefixLaw α n).disintegrate (κ n)
      rw [hdis] at hh
      have he := congrArg (Measure.map (joinIic n)) hh
      rw [nextPrefixLaw_join, Measure.map_map (joinIic_measurable n) (by fun_prop)] at he
      have hf : joinIic n ∘ (fun x : Schedule => (frestrictLe n x, x (n + 1))) =
          frestrictLe (π := fun _ : ℕ => ℕ) (n + 1) :=
        funext (fun x => joinIic_split n (frestrictLe (π := fun _ : ℕ => ℕ) (n + 1) x))
      rw [hf] at he
      exact he.symm
  refine ⟨P, inferInstance, fun n => ?_⟩
  cases n with
  | zero =>
    apply Measure.ext_of_singleton
    intro a
    have hs : ({a} : Set (Block 0)) = univ := Set.eq_univ_of_forall
      (fun x => Set.mem_singleton_iff.mpr (Subsingleton.elim x a))
    rw [hs, Measure.map_apply (takePrefix_measurable 0) MeasurableSet.univ, preimage_univ,
      measure_univ, measure_univ]
  | succ n =>
    have he := congrArg (Measure.map (fromIic n)) (hprefix n)
    rw [Measure.map_map (measurable_fromIic n) (by fun_prop), prefixMeasure,
      Measure.map_map (measurable_fromIic n) (measurable_toIic n)] at he
    have h₁ : fromIic n ∘ frestrictLe n = takePrefix (n + 1) := rfl
    have h₂ : fromIic n ∘ toIic n = id := by funext a i; rfl
    rwa [h₁, h₂, Measure.map_id] at he

end FifoFeedback
