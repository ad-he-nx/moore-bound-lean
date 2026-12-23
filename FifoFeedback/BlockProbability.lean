module

public import FifoFeedback.UniformMessages

public import FifoFeedback.Operational
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section


/-!
# Probability laws of finite queue blocks

The service vector is sampled independently of the arrival vector. The
transition formula connects the signed finite inverse to the actual law.
-/

namespace FifoFeedback

open scoped BigOperators ENNReal

theorem iidBlock_apply (p : PMF ℕ) {n : ℕ} (v : Block n) :
    iidBlock p n v = ∏ i, p (v i) := by
  classical
  induction n with
  | zero =>
    have hv : v = Fin.elim0 := Subsingleton.elim _ _
    simp [iidBlock, hv]
  | succ n ih =>
    rw [iidBlock, PMF.bind_apply, Fin.prod_univ_castSucc]
    have h (xs : Block n) :
        (p.map (fun x => (Fin.snoc xs x : Block (n + 1)))) v =
          if xs = Fin.init v then p (v (Fin.last n)) else 0 := by
      rw [PMF.map_apply]
      by_cases hxs : xs = Fin.init v
      · subst xs
        rw [if_pos rfl, tsum_eq_single (v (Fin.last n))]
        · rw [Fin.snoc_init_self, if_pos rfl]
        · intro x hx
          rw [if_neg]
          intro heq
          exact hx (by simpa using (congrFun heq (Fin.last n)).symm)
      · rw [if_neg hxs]
        apply ENNReal.tsum_eq_zero.mpr
        intro x
        rw [if_neg]
        intro heq
        exact hxs (by simpa using (congrArg Fin.init heq).symm)
    simp_rw [h, mul_ite, mul_zero]
    rw [tsum_eq_single (Fin.init v)]
    · simp [ih, Fin.init]
    · intro xs hne
      rw [if_neg hne]

noncomputable def serviceTransition {n : ℕ} (p : PMF ℕ) (a : Block n) : PMF (Block n) :=
  (iidBlock p n).map (departureBlock a)

theorem serviceTransition_apply {n : ℕ} (p : PMF ℕ) (a d : Block n) :
    serviceTransition p a d =
      if ∀ i, max (a i) (previous d i) ≤ d i then ∏ i, p (serviceVector a d i) else 0 := by
  classical
  rw [serviceTransition, PMF.map_apply]
  by_cases h : ∀ i, max (a i) (previous d i) ≤ d i
  · rw [if_pos h, tsum_eq_single (serviceVector a d)]
    · rw [if_pos (departureBlock_eq_iff.mpr ⟨h, rfl⟩).symm, iidBlock_apply]
    · intro s hne
      rw [if_neg]
      intro heq
      exact hne (departureBlock_eq_iff.mp heq.symm).2
  · rw [if_neg h]
    apply ENNReal.tsum_eq_zero.mpr
    intro s
    rw [if_neg]
    intro heq
    exact h (departureBlock_eq_iff.mp heq.symm).1

theorem serviceTransition_eq_zero_of_not_le {n : ℕ} (p : PMF ℕ) {a d : Block n}
    (h : ¬a ≤ d) : serviceTransition p a d = 0 := by
  classical
  rw [serviceTransition_apply, if_neg]
  intro h'
  exact h fun i => (le_max_left _ _).trans (h' i)

theorem serviceTransition_eq_zero_of_not_mono {n : ℕ} (p : PMF ℕ) (a : Block n)
    {d : Block n} (hd : ¬Monotone d) : serviceTransition p a d = 0 := by
  apply ((serviceTransition p a).apply_eq_zero_iff d).mpr
  intro h
  obtain ⟨s, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
  exact hd (departureBlock_mono a s)

@[simp] theorem serviceTransition_toReal {n : ℕ} (p : PMF ℕ) (a d : Block n) :
    (serviceTransition p a d).toReal = transition (fun i => (p i).toReal) a d := by
  classical
  rw [serviceTransition_apply, transition]
  split
  · rw [ENNReal.toReal_prod]
  · exact ENNReal.toReal_zero

noncomputable def blockOutput {n : ℕ} (p : PMF ℕ) (α : PMF (Block n)) : PMF (Block n) :=
  α.bind (serviceTransition p)

theorem blockOutput_apply {n : ℕ} (p : PMF ℕ) (α : PMF (Block n)) (d : Block n) :
    blockOutput p α d = ∑ a ∈ Finset.Iic d, α a * serviceTransition p a d := by
  classical
  rw [blockOutput, PMF.bind_apply, tsum_eq_sum]
  intro a ha
  rw [serviceTransition_eq_zero_of_not_le p (fun h => ha (Finset.mem_Iic.mpr h)), mul_zero]

theorem blockOutput_toReal {n : ℕ} (p : PMF ℕ) (α : PMF (Block n)) (d : Block n) :
    (blockOutput p α d).toReal =
      outputWeights (fun i => (p i).toReal) (fun a => (α a).toReal) d := by
  classical
  rw [blockOutput_apply, outputWeights, ENNReal.toReal_sum]
  · simp_rw [ENNReal.toReal_mul, serviceTransition_toReal]
  · intro a _
    exact ENNReal.mul_ne_top (α.apply_ne_top a) ((serviceTransition p a).apply_ne_top d)

def Ordered {n : ℕ} (α : PMF (Block n)) : Prop :=
  ∀ a ∈ α.support, Monotone a

theorem Ordered.eq_zero {n : ℕ} {α : PMF (Block n)} (hα : Ordered α) {a : Block n}
    (ha : ¬Monotone a) : α a = 0 :=
  (α.apply_eq_zero_iff a).mpr (fun h => ha (hα a h))

theorem blockOutput_ordered {n : ℕ} (p : PMF ℕ) (α : PMF (Block n)) :
    Ordered (blockOutput p α) := by
  intro d hd
  by_contra! h
  rw [blockOutput, PMF.mem_support_bind_iff] at hd
  obtain ⟨a, -, ha⟩ := hd
  exact ha (serviceTransition_eq_zero_of_not_mono p a h)

theorem blockOutput_inj {n : ℕ} {p : PMF ℕ} (h₀ : p 0 ≠ 0)
    {α β : PMF (Block n)} (hα : Ordered α) (hβ : Ordered β)
    (h : blockOutput p α = blockOutput p β) : α = β := by
  have hout (d : Block n) := congrArg (fun q : PMF (Block n) => (q d).toReal) h
  simp only [blockOutput_toReal] at hout
  have h' : (fun a => (α a).toReal) = fun a => (β a).toReal :=
    outputWeights_inj (ENNReal.toReal_ne_zero.mpr ⟨h₀, p.apply_ne_top _⟩)
      (fun _ ha => by simp [hα.eq_zero ha]) (fun _ ha => by simp [hβ.eq_zero ha])
      (fun d _ => hout d)
  ext a
  exact ENNReal.toReal_eq_toReal_iff' (α.apply_ne_top a) (β.apply_ne_top a) |>.mp (congrFun h' a)

def departureGaps {n : ℕ} (d : Block n) : Block n :=
  serviceVector (fun _ => 0) d

theorem departures_of_gaps_inverse {n : ℕ} (s : Block n) :
    departureGaps (departureBlock (fun _ => 0) s) = s := by
  exact ((departureBlock_eq_iff.mp (rfl : departureBlock (fun _ => 0) s =
    departureBlock (fun _ => 0) s)).2).symm

theorem departures_of_gaps {n : ℕ} {d : Block n} (hd : Monotone d) :
    departureBlock (fun _ => 0) (departureGaps d) = d :=
  departureBlock_eq_iff.mpr ⟨fun i => by simpa using previous_le_self hd i, rfl⟩

noncomputable def gapOutput {n : ℕ} (p : PMF ℕ) (α : PMF (Block n)) : PMF (Block n) :=
  (blockOutput p α).map departureGaps

theorem pmf_map_congr_support {α β : Type*} (p : PMF α) {f g : α → β}
    (h : ∀ a ∈ p.support, f a = g a) : p.map f = p.map g := by
  classical
  ext b
  simp only [PMF.map_apply]
  congr 1
  funext a
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · simp [(p.apply_eq_zero_iff a).mpr ha]

theorem gapOutput_inj {n : ℕ} {p : PMF ℕ} (h₀ : p 0 ≠ 0)
    {α β : PMF (Block n)} (hα : Ordered α) (hβ : Ordered β)
    (h : gapOutput p α = gapOutput p β) : α = β := by
  apply blockOutput_inj h₀ hα hβ
  have hr (q : PMF (Block n)) (hq : Ordered q) :
      (q.map departureGaps).map (departureBlock (fun _ => 0)) = q := by
    rw [PMF.map_comp]
    convert pmf_map_congr_support q (f := departureBlock (fun _ => 0) ∘ departureGaps)
      (g := id) (fun a ha => departures_of_gaps (hq a ha)) using 1
    rw [PMF.map_id]
  have h' := congrArg (PMF.map (departureBlock (fun _ => 0))) h
  rw [gapOutput, gapOutput, hr _ (blockOutput_ordered _ _), hr _ (blockOutput_ordered _ _)] at h'
  exact h'

noncomputable def Code.departureLaw {n M : ℕ} (c : Code n M) (p : PMF ℕ) : PMF (Block n) :=
  (c.outcomeLaw p).map (fun x => x.2.2)

noncomputable def Code.arrivalLaw {n M : ℕ} (c : Code n M) : PMF (Block n) :=
  (FifoFeedback.uniformMessages (Fin (M + 1))).map c.arrivals

theorem Code.departureLaw_none {n M : ℕ} {c : Code n M} (hc : c.permitted .none) (p : PMF ℕ) :
    c.departureLaw p = blockOutput p c.arrivalLaw := by
  simp only [Code.departureLaw, Code.arrivalLaw, Code.outcomeLaw, PMF.map_bind, PMF.map_comp,
    Function.comp_def, blockOutput, PMF.bind_map, Code.outputs_none hc, serviceTransition]

theorem Code.arrivalLaw_ordered {n M : ℕ} {c : Code n M} {p : PMF ℕ}
    (hc : c.permitted .none) (h : c.strictArrivals p) :
    Ordered c.arrivalLaw := by
  intro a ha
  obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ha
  obtain ⟨s, hs⟩ := (iidBlock p n).support_nonempty
  have hx : (u, c.outputs u s) ∈ (c.outcomeLaw p).support := by
    apply (PMF.mem_support_bind_iff _ _ _).mpr
    exact ⟨u, hu, (PMF.mem_support_map_iff _ _ _).mpr ⟨s, hs, rfl⟩⟩
  have hmono := (h _ hx).monotone
  rw [Code.outputs_none hc] at hmono
  exact hmono

end FifoFeedback
