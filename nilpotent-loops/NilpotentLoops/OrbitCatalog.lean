module

public import NilpotentLoops.BaseLoops
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.List.GetD
public import Mathlib.Data.Nat.Bitwise

/-! A proved finite orbit scanner. The bit mask represents the union of
the full orbits of the representatives already accepted. -/

@[expose] public section

namespace NilpotentLoops.OrbitCatalog

universe u v

variable {G : Type u} [Group G] {X : Type v} [MulAction G X]

abbrev SameOrbit (x y : X) := (MulAction.orbitRel G X).r x y

structure State (X : Type v) where
  mask : Nat
  reps : List X

def mark (key : X → Nat) (gs : List G) (x : X) (mask : Nat) : Nat :=
  gs.foldl (fun m g => m ||| (1 <<< key (g • x))) mask

theorem testBit_single (i j : Nat) : (1 <<< i).testBit j = true ↔ j = i := by
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
    Nat.testBit_one_eq_true_iff_self_eq_zero]
  omega

theorem testBit_mark (key : X → Nat) (gs : List G) (x : X) (mask i : Nat) :
    (mark key gs x mask).testBit i = true ↔ mask.testBit i = true ∨ ∃ g ∈ gs, i = key (g • x) := by
  induction gs generalizing mask with
  | nil => simp [mark]
  | cons g rest ih =>
    change (mark key rest x (mask ||| (1 <<< key (g • x)))).testBit i = true ↔ _
    rw [ih, Nat.testBit_or, Bool.or_eq_true, testBit_single]
    simp only [List.mem_cons, exists_eq_or_imp, or_assoc]

def step (key : X → Nat) (gs : List G) (good : X → Bool) (s : State X) (x : X) : State X :=
  if good x && (!(s.mask.testBit (key x))) then ⟨mark key gs x s.mask, x :: s.reps⟩ else s

def run (key : X → Nat) (gs : List G) (good : X → Bool) (xs : List X) : List X :=
  (xs.foldl (step key gs good) ⟨0, []⟩).reps

structure Valid (key : X → Nat) (good : X → Bool) (s : State X) : Prop where
  marked : ∀ x : X, s.mask.testBit (key x) = true ↔ ∃ r ∈ s.reps, SameOrbit (G := G) x r
  allGood : ∀ x ∈ s.reps, good x = true
  distinct : s.reps.Pairwise (fun x y => ¬ SameOrbit (G := G) x y)

theorem init_valid (key : X → Nat) (good : X → Bool) :
    Valid (G := G) key good ⟨0, []⟩ := by
  constructor <;> simp

theorem step_valid (key : X → Nat) (hk : Function.Injective key)
    (gs : List G) (hg : ∀ g : G, g ∈ gs)
    (good : X → Bool) (s : State X) (hs : Valid (G := G) key good s) (x : X) :
    Valid (G := G) key good (step key gs good s x) := by
  by_cases h : (good x && !s.mask.testBit (key x)) = true
  · have hx := (Bool.and_eq_true_iff.mp h).1
    have hnew : ¬ ∃ r ∈ s.reps, SameOrbit (G := G) x r := by
      rw [← hs.marked x]
      exact fun he => by simp [he] at h
    rw [step, ite_eq_left h]
    constructor
    · intro y
      change (mark key gs x _).testBit (key y) = true ↔
        ∃ r ∈ x :: s.reps, SameOrbit (G := G) y r
      rw [testBit_mark, hs.marked]
      simp only [List.mem_cons, exists_eq_or_imp]
      have he : (∃ g ∈ gs, key y = key (g • x)) ↔ SameOrbit (G := G) y x := by
        constructor
        · rintro ⟨g, _, hh⟩
          exact ⟨g, (hk hh).symm⟩
        · rintro ⟨g, rfl⟩
          exact ⟨g, hg g, rfl⟩
      rw [he, or_comm]
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hx
      · exact hs.allGood y hy
    · exact List.pairwise_cons.mpr ⟨fun r hr he => hnew ⟨r, hr, he⟩, hs.distinct⟩
  · rwa [step, ite_eq_right h]

theorem step_keeps (key : X → Nat) (gs : List G) (good : X → Bool)
    (s : State X) (x : X) : ∀ y ∈ s.reps, y ∈ (step key gs good s x).reps := by
  intro y hy
  unfold step
  split
  · exact List.mem_cons_of_mem _ hy
  · exact hy

theorem step_covers (key : X → Nat) (gs : List G) (good : X → Bool)
    (s : State X) (hs : Valid (G := G) key good s) (x : X) (hx : good x = true) :
    ∃ r ∈ (step key gs good s x).reps, SameOrbit (G := G) x r := by
  by_cases h : s.mask.testBit (key x) = true
  · obtain ⟨r, hr, hre⟩ := (hs.marked x).mp h
    exact ⟨r, step_keeps key gs good s x r hr, hre⟩
  · have hnew : (good x && !s.mask.testBit (key x)) = true := by simpa [hx] using h
    rw [step, ite_eq_left hnew]
    exact ⟨x, List.mem_cons_self, (MulAction.orbitRel G X).refl x⟩

theorem fold_valid (key : X → Nat) (hk : Function.Injective key)
    (gs : List G) (hg : ∀ g : G, g ∈ gs) (good : X → Bool) (xs : List X) (s : State X)
    (hs : Valid (G := G) key good s) :
    Valid (G := G) key good (xs.foldl (step key gs good) s) ∧
    (∀ r ∈ s.reps, r ∈ (xs.foldl (step key gs good) s).reps) ∧
    (∀ x ∈ xs, good x = true → ∃ r ∈ (xs.foldl (step key gs good) s).reps,
      SameOrbit (G := G) x r) := by
  induction xs generalizing s with
  | nil => simp [hs]
  | cons x xs ih =>
    have h₁ := step_valid key hk gs hg good s hs x
    obtain ⟨hv, hk', hc⟩ := ih _ h₁
    constructor
    · exact hv
    constructor
    · intro y hy
      exact hk' y (step_keeps key gs good s x y hy)
    · intro y hy hg'
      rcases List.mem_cons.mp hy with he | hy
      · subst y
        obtain ⟨r, hr, hre⟩ := step_covers key gs good s hs x hg'
        exact ⟨r, hk' r hr, hre⟩
      · exact hc y hy hg'

theorem run_spec (key : X → Nat) (hk : Function.Injective key)
    (gs : List G) (hg : ∀ g : G, g ∈ gs) (good : X → Bool) (xs : List X) :
    (∀ r ∈ run key gs good xs, good r = true) ∧
    (run key gs good xs).Pairwise (fun x y => ¬ SameOrbit (G := G) x y) ∧
    (∀ x ∈ xs, good x = true → ∃ r ∈ run key gs good xs, SameOrbit (G := G) x r) := by
  obtain ⟨hv, _, hc⟩ := fold_valid key hk gs hg good xs _ (init_valid key good)
  exact ⟨hv.allGood, hv.distinct, hc⟩

def eligibleOrbits (good : X → Bool) : Setoid {x : X // good x = true} :=
  (MulAction.orbitRel G X).comap Subtype.val

/-- A complete, pairwise inequivalent list gives a finite enumeration of the
isomorphism classes of eligible objects. -/
noncomputable def equivFin (l : List X) (good : X → Bool)
    (hgood : ∀ r ∈ l, good r = true)
    (hdist : l.Pairwise (fun x y => ¬ SameOrbit (G := G) x y))
    (hc : ∀ x, good x = true → ∃ r ∈ l, SameOrbit (G := G) x r) :
    Fin l.length ≃ Quotient (eligibleOrbits (G := G) good) := by
  let f (i : Fin l.length) : Quotient (eligibleOrbits (G := G) good) :=
    Quotient.mk _ ⟨l.get i, hgood _ (List.get_mem _ _)⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro i j h
    have hh' := Quotient.exact h
    have hh : SameOrbit (G := G) (l.get i) (l.get j) := hh'

    have hnd := List.pairwise_iff_get.mp hdist
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with hlt | he | hgt
    · exact (hnd _ _ hlt hh).elim
    · exact he
    · exact (hnd _ _ hgt ((MulAction.orbitRel G X).symm hh)).elim
  · intro q
    refine Quotient.inductionOn q fun x => ?_
    obtain ⟨r, hr, hre⟩ := hc x.1 x.2
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hr
    exact ⟨i, Quotient.sound ((MulAction.orbitRel G X).symm hre)⟩

end NilpotentLoops.OrbitCatalog
