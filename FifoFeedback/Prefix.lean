module

public import FifoFeedback.Residual

@[expose] public section


/-! # Prefix consistency of exact slotted realizations -/

namespace FifoFeedback

def prefixBlock {n m : ℕ} (h : n ≤ m) (a : Block m) : Block n :=
  fun i => a (Fin.castLE h i)

private theorem extend_prefix_agrees {n m : ℕ} (h : n ≤ m) (a : Block m)
    {j : ℕ} (hj : j < n) : extendBlock (prefixBlock h a) j = extendBlock a j := by
  have h₁ := extendBlock_apply (prefixBlock h a) (⟨j, hj⟩ : Fin n)
  have h₂ := extendBlock_apply a (Fin.castLE h (⟨j, hj⟩ : Fin n))
  exact h₁.trans h₂.symm

theorem departureGaps_prefix {n m : ℕ} (h : n ≤ m) (a s : Block m) :
    prefixBlock h (departureGaps (departureBlock a s)) =
      departureGaps (departureBlock (prefixBlock h a) (prefixBlock h s)) := by
  funext i
  rw [prefixBlock, departureGaps_departureBlock, departureGaps_departureBlock]
  have hdep (j : ℕ) (hj : j ≤ n) :
      departure (extendBlock (prefixBlock h a)) (extendBlock (prefixBlock h s)) j =
        departure (extendBlock a) (extendBlock s) j :=
    departure_congr_prefix
      (fun k hk => extend_prefix_agrees h a (hk.trans_le hj))
      (fun k hk => extend_prefix_agrees h s (hk.trans_le hj))
  rw [hdep _ (Nat.succ_le_of_lt i.isLt), hdep _ i.isLt.le]
  rfl

private theorem prefixBlock_init {n : ℕ} (a : Block (n + 1)) :
    prefixBlock (Nat.le_succ n) a = Fin.init a := rfl

@[simp] theorem iidBlock_init (p : PMF ℕ) (n : ℕ) :
    (iidBlock p (n + 1)).map (fun a : Block (n + 1) => Fin.init a) = iidBlock p n := by
  rw [iidBlock, PMF.map_bind]
  have h (a : Block n) :
      (p.map (fun x => (Fin.snoc a x : Block (n + 1)))).map (fun b : Block (n + 1) => Fin.init b) =
        PMF.pure a := by
    rw [PMF.map_comp]
    have he : (fun b : Block (n + 1) => Fin.init b) ∘ (fun x => Fin.snoc a x) = Function.const ℕ a :=
      funext (fun x => by change Fin.init (Fin.snoc a x : Block (n + 1)) = a; simp)
    rw [he, PMF.map_const]
  simp_rw [h, PMF.bind_pure]

theorem gapOutput_init {n : ℕ} (p : PMF ℕ) (α : PMF (Block (n + 1))) :
    (gapOutput p α).map (fun a : Block (n + 1) => Fin.init a) =
      gapOutput p (α.map (fun a : Block (n + 1) => Fin.init a)) := by
  simp only [gapOutput, blockOutput, serviceTransition, PMF.map_bind, PMF.map_comp,
    Function.comp_def, PMF.bind_map]
  congr 1
  funext a
  have h (s : Block (n + 1)) :
      Fin.init (departureGaps (departureBlock a s)) =
        departureGaps (departureBlock (Fin.init a) (Fin.init s)) := by
    simpa only [prefixBlock_init] using departureGaps_prefix (Nat.le_succ n) a s
  simp_rw [h]
  change (iidBlock p (n + 1)).map ((fun s => departureGaps (departureBlock (Fin.init a) s)) ∘
    (fun s : Block (n + 1) => Fin.init s)) = _
  rw [← PMF.map_comp, iidBlock_init]

theorem ordered_init {n : ℕ} {α : PMF (Block (n + 1))} (hα : Ordered α) :
    Ordered (α.map (fun a : Block (n + 1) => Fin.init a)) := by
  intro a ha
  obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ha
  exact (hα b hb).comp (fun _ _ h => h)

theorem exact_prefix_init {p q : PMF ℕ} (hp : p 0 ≠ 0) {n : ℕ}
    {α : PMF (Block (n + 1))} {β : PMF (Block n)} (hα : Ordered α) (hβ : Ordered β)
    (hαout : gapOutput p α = iidBlock q (n + 1)) (hβout : gapOutput p β = iidBlock q n) :
    α.map (fun a : Block (n + 1) => Fin.init a) = β := by
  apply gapOutput_inj hp (ordered_init hα) hβ
  rw [← gapOutput_init, hαout, hβout, iidBlock_init]

theorem prefix_consistent_of_init (α : (n : ℕ) → PMF (Block n))
    (h : ∀ n, (α (n + 1)).map (fun a : Block (n + 1) => Fin.init a) = α n)
    {n m : ℕ} (hnm : n ≤ m) : (α m).map (prefixBlock hnm) = α n := by
  induction m, hnm using Nat.le_induction with
  | base =>
    have he : prefixBlock (le_refl n) = id := by funext a i; rfl
    rw [he, PMF.map_id]
  | succ m hm ih =>
    have he : prefixBlock (Nat.le.step hm) =
        prefixBlock hm ∘ (fun a : Block (m + 1) => Fin.init a) := by funext a i; rfl
    rw [he, ← PMF.map_comp, h, ih]

theorem iidBlock_prefix (p : PMF ℕ) {n m : ℕ} (h : n ≤ m) :
    (iidBlock p m).map (prefixBlock h) = iidBlock p n :=
  prefix_consistent_of_init (iidBlock p) (iidBlock_init p) h

theorem ordered_prefix {n m : ℕ} (h : n ≤ m) {α : PMF (Block m)} (hα : Ordered α) :
    Ordered (α.map (prefixBlock h)) := by
  intro a ha
  obtain ⟨b, hb, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ha
  exact (hα b hb).comp (fun _ _ hh => hh)

theorem gapOutput_prefix {n m : ℕ} (h : n ≤ m) (p : PMF ℕ) (α : PMF (Block m)) :
    (gapOutput p α).map (prefixBlock h) = gapOutput p (α.map (prefixBlock h)) := by
  simp only [gapOutput, blockOutput, serviceTransition, PMF.map_bind, PMF.map_comp,
    Function.comp_def, PMF.bind_map]
  congr 1
  funext a
  simp_rw [departureGaps_prefix]
  change (iidBlock p m).map ((fun s => departureGaps (departureBlock (prefixBlock h a) s)) ∘
    prefixBlock h) = _
  rw [← PMF.map_comp, iidBlock_prefix]

@[simp] theorem iidBlock_dropFirst (p : PMF ℕ) (n : ℕ) :
    (iidBlock p (n + 1)).map dropFirst = iidBlock p n := by
  rw [iidBlock_cons, PMF.map_bind]
  have h (x : ℕ) : ((iidBlock p n).map (Fin.cons x)).map dropFirst = iidBlock p n := by
    rw [PMF.map_comp]
    have he : (dropFirst (n := n)) ∘ (fun a : Block n => (Fin.cons x a : Block (n + 1))) = id := by
      funext a
      exact dropFirst_cons x a
    rw [he, PMF.map_id]
  simp_rw [h, PMF.bind_const]

end FifoFeedback
