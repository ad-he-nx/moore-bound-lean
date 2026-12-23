module

public import NilpotentLoops.Marked
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Order.Hom.Bounded

/-! Cancellation of nonempty flags in the presence of automorphisms. -/

@[expose] public section

namespace NilpotentLoops

open scoped BigOperators

universe u v

/-- A finite, nonempty chain of nonzero elements of a bounded poset. -/
abbrev Flag (P : Type u) [PartialOrder P] [OrderBot P] :=
  {s : Finset P // s.Nonempty ∧ ⊥ ∉ s ∧ (s : Set P).Pairwise (fun a b => a ≤ b ∨ b ≤ a)}

namespace Flag

variable {P : Type u} [PartialOrder P] [OrderBot P]
variable {G : Type v} [Group G] [MulAction G P]

noncomputable instance [Fintype P] : Fintype (Flag P) := by
  classical
  exact Subtype.fintype _

def map (e : P ≃o P) (s : Flag P) : Flag P := by
  refine ⟨s.1.map e.toEquiv.toEmbedding, s.2.1.map, ?_, ?_⟩
  · intro hm
    obtain ⟨x, hx, he⟩ := Finset.mem_map.mp hm
    have : x = ⊥ := e.injective (he.trans e.map_bot.symm)
    exact s.2.2.1 (this ▸ hx)
  · intro a ha b hb hne
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hb
    exact (s.2.2.2 hx hy (fun h => hne (congrArg e h))).imp (fun h => e.monotone h) (fun h => e.monotone h)

def orderPerm (mono : ∀ g : G, Monotone (fun p : P => g • p)) (g : G) : P ≃o P where
  toEquiv := MulAction.toPerm g
  map_rel_iff' := by
    intro x y
    change g • x ≤ g • y ↔ x ≤ y
    constructor
    · intro h
      have hm := mono g⁻¹ h
      simpa only [inv_smul_smul] using hm
    · exact fun h => mono g h

theorem map_orderPerm_one (mono : ∀ g : G, Monotone (fun p : P => g • p)) (s : Flag P) :
    map (orderPerm mono 1) s = s := by
  apply Subtype.ext
  apply Finset.ext
  intro x
  simp [map, orderPerm]

theorem map_orderPerm_mul (mono : ∀ g : G, Monotone (fun p : P => g • p))
    (g h : G) (s : Flag P) :
    map (orderPerm mono (g * h)) s = map (orderPerm mono g) (map (orderPerm mono h) s) := by
  apply Subtype.ext
  change s.1.map _ = (s.1.map _).map _
  rw [Finset.map_map]
  congr 1
  ext x
  exact mul_smul g h x

@[instance_reducible] def flagAction (mono : ∀ g : G, Monotone (fun p : P => g • p)) : MulAction G (Flag P) where
  smul g := map (orderPerm mono g)
  one_smul := map_orderPerm_one mono
  mul_smul := map_orderPerm_mul mono

def orbitRel (mono : ∀ g : G, Monotone (fun p : P => g • p)) : Setoid (Flag P) :=
  letI := flagAction mono
  MulAction.orbitRel G (Flag P)

theorem orbitRel_iff (mono : ∀ g : G, Monotone (fun p : P => g • p)) (s t : Flag P) :
    (orbitRel mono).r s t ↔ ∃ g : G, map (orderPerm mono g) s = t := by
  let _ := flagAction mono
  constructor
  · intro h
    exact (MulAction.orbitRel G (Flag P)).symm h
  · intro h
    exact (MulAction.orbitRel G (Flag P)).symm h

variable [OrderTop P]

noncomputable def singletonTop (hne : (⊤ : P) ≠ ⊥) : Flag P :=
  ⟨{⊤}, by simp, by simpa [eq_comm] using hne, by simp⟩

theorem top_ne_bot (s : Flag P) : (⊤ : P) ≠ ⊥ := by
  intro h
  obtain ⟨x, hx⟩ := s.2.1
  have he : x = ⊥ := le_antisymm (h ▸ le_top) bot_le
  exact s.2.2.1 (he ▸ hx)

noncomputable def insertTop (s : Flag P) : Flag P := by
  classical
  refine ⟨insert ⊤ s.1, Finset.insert_nonempty _ _, ?_, ?_⟩
  · simp [s.top_ne_bot.symm, s.2.2.1]
  · intro a ha b hb hne
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact Or.inr le_top
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact Or.inl le_top
    · exact s.2.2.2 ha hb hne

noncomputable def eraseTop (s : Flag P) (h : s.1 ≠ {⊤}) : Flag P := by
  classical
  refine ⟨s.1.erase ⊤, ?_, ?_, ?_⟩
  · by_contra hempty
    apply h
    have ht (x : P) (hx : x ∈ s.1) : x = ⊤ := by
      by_contra hne
      exact hempty ⟨x, Finset.mem_erase.mpr ⟨hne, hx⟩⟩
    obtain ⟨x, hx⟩ := s.2.1
    have hmem : ⊤ ∈ s.1 := ht x hx ▸ hx
    ext y
    exact ⟨fun hy => Finset.mem_singleton.mpr (ht y hy),
      fun hy => Finset.mem_singleton.mp hy ▸ hmem⟩
  · exact fun hbot => s.2.2.1 (Finset.mem_erase.mp hbot).2
  · exact s.2.2.2.mono (by
      intro x hx
      exact (Finset.mem_erase.mp hx).2)

/-- Fix the singleton top flag and toggle the top term in every other flag. -/
noncomputable def toggleTop (s : Flag P) : Flag P := by
  classical
  exact if h : s.1 = {⊤} then s else if ⊤ ∈ s.1 then s.eraseTop h else s.insertTop

theorem toggle_cases (s : Flag P) :
    (s.1 = {⊤} ∧ s.toggleTop = s) ∨
    (s.1 ≠ {⊤} ∧ ⊤ ∈ s.1 ∧ ∃ h : s.1 ≠ {⊤}, s.toggleTop = s.eraseTop h) ∨
    (⊤ ∉ s.1 ∧ s.toggleTop = s.insertTop) := by
  classical
  by_cases h : s.1 = {⊤}
  · exact Or.inl ⟨h, by simp [toggleTop, h]⟩
  · by_cases ht : ⊤ ∈ s.1
    · exact Or.inr (Or.inl ⟨h, ht, h, by simp [toggleTop, h, ht]⟩)
    · exact Or.inr (Or.inr ⟨ht, by simp [toggleTop, h, ht]⟩)

theorem toggle_involutive : Function.Involutive (toggleTop : Flag P → Flag P) := by
  classical
  intro s
  rcases s.toggle_cases with ⟨_, hs⟩ | ⟨_, ht, h, hs⟩ | ⟨ht, hs⟩
  · rw [hs, hs]
  · have hn : (s.eraseTop h).1 ≠ {⊤} := by
      intro he
      have hm : ⊤ ∈ (s.eraseTop h).1 := he ▸ Finset.mem_singleton_self _
      exact Finset.notMem_erase _ _ hm
    have he : ⊤ ∉ (s.eraseTop h).1 := Finset.notMem_erase _ _
    rw [hs, toggleTop, dite_eq_right hn, ite_eq_right he]
    exact Subtype.ext (Finset.insert_erase ht)
  · have hn : s.insertTop.1 ≠ {⊤} := by
      intro he
      obtain ⟨x, hx⟩ := s.2.1
      have hm : x ∈ ({⊤} : Finset P) := he ▸ Finset.mem_insert_of_mem hx
      exact ht (Finset.mem_singleton.mp hm ▸ hx)
    have he : ⊤ ∈ s.insertTop.1 := Finset.mem_insert_self _ _
    rw [hs, toggleTop, dite_eq_right hn, ite_eq_left he]
    exact Subtype.ext (Finset.erase_insert ht)

def sign (s : Flag P) : Int := (-1) ^ (s.1.card - 1)

theorem singleton_sign (s : Flag P) (h : s.1 = {⊤}) : s.sign = 1 := by
  simp [sign, h]

theorem toggle_sign (s : Flag P) (h : s.1 ≠ {⊤}) : s.toggleTop.sign = -s.sign := by
  classical
  rcases s.toggle_cases with ⟨he, _⟩ | ⟨_, ht, h, hs⟩ | ⟨ht, hs⟩
  · exact (h he).elim
  · rw [hs]
    have hc : 0 < (s.eraseTop h).1.card := Finset.card_pos.mpr (s.eraseTop h).2.1
    change 0 < (s.1.erase ⊤).card at hc
    rw [Finset.card_erase_of_mem ht] at hc
    unfold sign
    change (-1 : Int) ^ ((s.1.erase ⊤).card - 1) = -((-1 : Int) ^ (s.1.card - 1))
    rw [Finset.card_erase_of_mem ht]
    rw [show s.1.card - 1 = (s.1.card - 1 - 1) + 1 by omega, pow_succ]
    simp
  · rw [hs]
    have hc := Finset.card_pos.mpr s.2.1
    unfold sign
    change (-1 : Int) ^ ((insert ⊤ s.1).card - 1) = -((-1 : Int) ^ (s.1.card - 1))
    rw [Finset.card_insert_of_notMem ht]
    rw [show s.1.card + 1 - 1 = (s.1.card - 1) + 1 by omega, pow_succ]
    simp

theorem map_top_mem (e : P ≃o P) (s : Flag P) :
    ⊤ ∈ (map e s).1 ↔ ⊤ ∈ s.1 := by
  change ⊤ ∈ s.1.map e.toEquiv.toEmbedding ↔ _
  rw [Finset.mem_map]
  constructor
  · rintro ⟨x, hx, he⟩
    exact e.injective (he.trans e.map_top.symm) ▸ hx
  · intro h
    exact ⟨⊤, h, e.map_top⟩

theorem map_top_eq (e : P ≃o P) (s : Flag P) :
    (map e s).1 = {⊤} ↔ s.1 = {⊤} := by
  change s.1.map e.toEquiv.toEmbedding = {⊤} ↔ _
  have hm : ({⊤} : Finset P).map e.toEquiv.toEmbedding = {⊤} := by
    rw [Finset.map_singleton]
    exact congrArg (fun x : P => ({x} : Finset P)) e.map_top
  constructor
  · intro h
    exact Finset.map_injective _ (h.trans hm.symm)
  · intro h
    rw [h, hm]

theorem map_toggle (e : P ≃o P) (s : Flag P) :
    map e s.toggleTop = (map e s).toggleTop := by
  classical
  unfold toggleTop
  by_cases he : s.1 = {⊤}
  · rw [dite_eq_left he, dite_eq_left ((map_top_eq e s).mpr he)]
  · rw [dite_eq_right he, dite_eq_right (fun h => he ((map_top_eq e s).mp h))]
    by_cases hm : ⊤ ∈ s.1
    · rw [ite_eq_left hm, ite_eq_left ((map_top_mem e s).mpr hm)]
      apply Subtype.ext
      change (s.1.erase ⊤).map e.toEquiv.toEmbedding =
        (s.1.map e.toEquiv.toEmbedding).erase ⊤
      rw [Finset.map_erase]
      exact congrArg (fun x => (s.1.map e.toEquiv.toEmbedding).erase x) e.map_top
    · rw [ite_eq_right hm, ite_eq_right (fun h => hm ((map_top_mem e s).mp h))]
      apply Subtype.ext
      change (insert ⊤ s.1).map e.toEquiv.toEmbedding = insert ⊤ (s.1.map e.toEquiv.toEmbedding)
      rw [Finset.map_insert]
      exact congrArg (fun x => insert x (s.1.map e.toEquiv.toEmbedding)) e.map_top

omit [OrderTop P] in
theorem map_sign (e : P ≃o P) (s : Flag P) : (map e s).sign = s.sign := by
  change (-1 : Int) ^ ((s.1.map e.toEquiv.toEmbedding).card - 1) = _
  rw [Finset.card_map]
  rfl

abbrev Orbits (mono : ∀ g : G, Monotone (fun p : P => g • p)) := Quotient (orbitRel mono)

def orbitSign (mono : ∀ g : G, Monotone (fun p : P => g • p)) :
    Orbits mono → Int :=
  Quotient.lift sign (fun s t h => by
    obtain ⟨g, rfl⟩ := (orbitRel_iff mono s t).mp h
    exact (map_sign (orderPerm mono g) s).symm)

noncomputable def orbitToggle (mono : ∀ g : G, Monotone (fun p : P => g • p)) :
    Orbits mono → Orbits mono :=
  Quotient.map toggleTop (fun s t h => by
    obtain ⟨g, rfl⟩ := (orbitRel_iff mono s t).mp h
    exact (orbitRel_iff mono _ _).mpr ⟨g, map_toggle _ _⟩)

theorem orbitToggle_involutive (mono : ∀ g : G, Monotone (fun p : P => g • p)) :
    Function.Involutive (orbitToggle mono) := by
  intro s
  refine Quotient.inductionOn s fun f => ?_
  exact congrArg (Quotient.mk (orbitRel mono)) (toggle_involutive f)

noncomputable def topOrbit (mono : ∀ g : G, Monotone (fun p : P => g • p))
    (hne : (⊤ : P) ≠ ⊥) : Orbits mono :=
  Quotient.mk _ (singletonTop hne)

theorem class_eq_topOrbit (mono : ∀ g : G, Monotone (fun p : P => g • p))
    (hne : (⊤ : P) ≠ ⊥) (s : Flag P) :
    Quotient.mk (orbitRel mono) s = topOrbit mono hne ↔ s.1 = {⊤} := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := (orbitRel_iff mono _ _).mp (Quotient.exact h)
    exact (map_top_eq (orderPerm mono g) s).mp (congrArg Subtype.val hg)
  · intro h
    exact congrArg (Quotient.mk (orbitRel mono)) (Subtype.ext h)

theorem orbitToggle_topOrbit (mono : ∀ g : G, Monotone (fun p : P => g • p))
    (hne : (⊤ : P) ≠ ⊥) : orbitToggle mono (topOrbit mono hne) = topOrbit mono hne := by
  classical
  change Quotient.mk _ (toggleTop (singletonTop hne)) = Quotient.mk _ (singletonTop hne)
  congr 1
  simp [toggleTop, singletonTop]

theorem orbitSign_toggle_other (mono : ∀ g : G, Monotone (fun p : P => g • p))
    (hne : (⊤ : P) ≠ ⊥) (q : Orbits mono) (h : q ≠ topOrbit mono hne) :
    orbitSign mono (orbitToggle mono q) = -orbitSign mono q := by
  revert h
  refine Quotient.inductionOn q fun s h => ?_
  exact toggle_sign s (fun he => h ((class_eq_topOrbit mono hne s).mpr he))

/-- The signed sum over flag orbits is one when the top is nonzero. -/
theorem signed_orbits_of_nonzero
    (mono : ∀ g : G, Monotone (fun p : P => g • p)) [Fintype (Orbits mono)] (hne : (⊤ : P) ≠ ⊥) :
    (∑ q : Orbits mono, orbitSign mono q) = 1 := by
  classical
  let top := topOrbit mono hne
  let S := Finset.univ.erase top
  have not_top (q : Orbits mono) (hq : q ≠ top) : orbitToggle mono q ≠ top := by
    intro he
    apply hq
    calc
      q = orbitToggle mono (orbitToggle mono q) := (orbitToggle_involutive mono q).symm
      _ = top := by rw [he]; exact orbitToggle_topOrbit mono hne
  have sumflip : (∑ q ∈ S, orbitSign mono q) = ∑ q ∈ S, -orbitSign mono q := by
    apply Finset.sum_bij' (fun q _ => orbitToggle mono q) (fun q _ => orbitToggle mono q)
    · intro q hq
      exact Finset.mem_erase.mpr ⟨not_top q (Finset.mem_erase.mp hq).1, Finset.mem_univ _⟩
    · intro q hq
      exact Finset.mem_erase.mpr ⟨not_top q (Finset.mem_erase.mp hq).1, Finset.mem_univ _⟩
    · intro q _
      exact orbitToggle_involutive mono q
    · intro q _
      exact orbitToggle_involutive mono q
    · intro q hq
      rw [orbitSign_toggle_other mono hne q (Finset.mem_erase.mp hq).1, neg_neg]
  rw [Finset.sum_neg_distrib] at sumflip
  have hzero : (∑ q ∈ S, orbitSign mono q) = 0 := by omega
  have ht : orbitSign mono top = 1 := by
    change sign (singletonTop hne) = 1
    exact singleton_sign _ rfl
  simpa only [S, hzero, ht, zero_add] using
    (Finset.sum_erase_add (s := Finset.univ) (orbitSign mono) (Finset.mem_univ top)).symm

/-- If the center has no nonzero 2-torsion, the flag sum is empty. -/
theorem signed_orbits_of_zero (mono : ∀ g : G, Monotone (fun p : P => g • p))
    [Fintype (Orbits mono)] (he : (⊤ : P) = ⊥) :
    (∑ q : Orbits mono, orbitSign mono q) = 0 := by
  have : IsEmpty (Flag P) := ⟨fun s => s.top_ne_bot he⟩
  have : IsEmpty (Orbits mono) := ⟨fun q => Quotient.inductionOn q isEmptyElim⟩
  exact Fintype.sum_empty _

end Flag
end NilpotentLoops
