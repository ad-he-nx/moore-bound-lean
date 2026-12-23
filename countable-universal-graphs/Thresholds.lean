module

public import FiniteDiagrams

@[expose] public section


/-!
# Finite bounds for universal families

The empty-base incompatibility test extends to any prescribed family size.
For a fixed size, a packing is a finite witness. Excluding all such
witnesses still requires a universal quantifier over finite diagrams.
-/

set_option autoImplicit false

namespace FiniteDiagrams
namespace Thresholds
open Classical
noncomputable section

variable {C : Constraints} {n : Nat}

/-- A finite family of pairwise incompatible unlabelled diagrams. -/
def Packing (C : Constraints) (n : Nat) :=
  ∃ D : Fin n → Diagram C, (∀ i, (D i).a = []) ∧
    ∀ i j, i ≠ j → Mark (D i) (D j)

/-- Allow zero hosts if the class is empty. -/
def AtMost (C : Constraints) (n : Nat) :=
  ∃ (α : Type) (U : α → Graph) (c : α → Fin n), Covers C U ∧ Injective c

theorem finite_upper (I : RootIdeal C) (P : Fin n → Diagram C → Prop)
    (mono : ∀ i D E, P i D → Over D.toPoint E.toPoint → P i E)
    (w : ∀ i, ∃ D, I.val D ∧ P i D) :
    ∃ D, I.val D ∧ ∀ i, P i D := by
  induction n with
  | zero =>
    obtain ⟨D,h⟩ := I.property.1.1.inhabited
    exact ⟨D,h,fun i => Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨B,hb,b⟩ := w 0
    obtain ⟨D,hd,d⟩ := ih (fun i => P i.succ)
      (fun i => mono i.succ) (fun i => w i.succ)
    obtain ⟨E,he,e,f⟩ := I.property.1.1.directed B D hb hd
    refine ⟨E,he,?_⟩
    intro i
    exact Fin.cases (motive := fun j => P j E)
      (mono 0 B E b e) (fun j => mono _ D E (d j) f) i

/-- A single finite diagram in one maximal ideal distinguishes it from
all different ideals in a prescribed finite list. -/
theorem distinguish (I : RootIdeal C) (J : Fin n → RootIdeal C) :
    ∃ D, I.val D ∧ ∀ i, I ≠ J i → ¬ (J i).val D := by
  refine finite_upper I (fun i D => I ≠ J i → ¬ (J i).val D) ?_ ?_
  · intro i D E h le diff he
    exact h diff ((J i).property.1.1.lower E D he le)
  · intro i
    by_cases h : I = J i
    · obtain ⟨D,d⟩ := I.property.1.1.inhabited
      exact ⟨D,d,fun neq => (neq h).elim⟩
    · apply Classical.byContradiction
      intro contra
      have sub (D) (d : I.val D) : (J i).val D := by
        apply Classical.byContradiction
        exact fun e => contra ⟨D,d,fun _ => e⟩
      have back := I.property.1.2 _ (J i).property.1.1 sub
      exact h (Subtype.ext (funext fun D => propext ⟨sub D,back D⟩))

theorem enlarge (I : RootIdeal C) (B : Diagram C) (hb : I.val B)
    (D : Fin n → Diagram C) :
    ∃ E, I.val E ∧ Over B.toPoint E.toPoint ∧ ∀ i, ¬ I.val (D i) → Mark (D i) E := by
  obtain ⟨F,hf,s⟩ := finite_upper I (fun i A => ¬ I.val (D i) → Mark (D i) A)
      (fun i _ _ m e miss => mark_iff.mpr (fun j =>
        mark_iff.mp (m miss) ((j.symm.down e).symm))) (by
        intro i
        by_cases h : I.val (D i)
        · exact ⟨B,hb,fun h' => (h' h).elim⟩
        · obtain ⟨A,a,m⟩ := (lemma2 I.property.1.1).mp I.property.1 _ h
          exact ⟨A,a,fun _ => m⟩)
  obtain ⟨E,he,b,f⟩ := I.property.1.1.directed B F hb hf
  exact ⟨E,he,b,fun i miss => mark_iff.mpr
    (fun j => mark_iff.mp (s i miss) (j.symm.down f).symm)⟩

theorem extend_bare (D : Diagram C) (d : D.a = []) :
    ∃ I : RootIdeal C, I.val D := by
  obtain ⟨P,e,c⟩ := closed_extension D.toPoint
  have t : P.a = [] := by obtain ⟨_,_,u⟩ := e; rw [← u,d]; rfl
  have bare : ∀ B, age P B → B.a = [] := by
    rintro B ⟨_,_,u⟩
    simpa using u.trans t
  exact ⟨⟨age P, maximal_iff_profile.mpr ⟨P,c,rfl⟩,bare⟩,e⟩

theorem packing_iff (C : Constraints) (n : Nat) :
    Packing C n ↔ ∃ I : Fin n → RootIdeal C, Injective I := by
  constructor
  · rintro ⟨D,b,m⟩
    obtain ⟨I,h⟩ := Classical.skolem.mp (fun i => extend_bare (D i) (b i))
    refine ⟨I,?_⟩
    intro i j eq
    apply Classical.byContradiction
    intro ne
    have d : (I j).val (D i) := eq ▸ h i
    obtain ⟨E,_,e,f⟩ := (I j).property.1.1.directed _ _ d (h j)
    exact m i j ne ⟨E,e,f⟩
  · rintro ⟨I,inj⟩
    obtain ⟨D,h⟩ := Classical.skolem.mp (fun i => distinguish (I i) I)
    obtain ⟨E,k⟩ := Classical.skolem.mp (fun i => enlarge (I i) (D i) (h i).1 D)
    refine ⟨E,fun i => (I i).property.2 _ (k i).1,?_⟩
    intro i j diff
    have m := (k j).2.2 i ((h i).2 j (fun e => diff (inj e)))
    exact mark_iff.mpr (fun joint => mark_iff.mp m (joint.down (k i).2.1))

theorem alternative (α : Type) (n : Nat) :
    (∃ f : α → Fin n, Injective f) ∨ (∃ g : Fin (n+1) → α, Injective g) := by
  induction n generalizing α with
  | zero =>
    by_cases h : Nonempty α
    · obtain ⟨x⟩ := h
      exact Or.inr ⟨fun _ => x,fun i j _ => by omega⟩
    · exact Or.inl ⟨fun x => (h ⟨x⟩).elim,fun x => (h ⟨x⟩).elim⟩
  | succ n ih =>
    by_cases h : Nonempty α
    · obtain ⟨x⟩ := h
      rcases ih {y : α // y ≠ x} with ⟨f,hf⟩ | ⟨g,hg⟩
      · let c (y : α) : Fin (n+1) := if e : y = x then 0 else (f ⟨y,e⟩).succ
        refine Or.inl ⟨c,?_⟩
        intro a b eq
        unfold c at eq
        split at eq <;> split at eq
        · next ha hb => exact ha.trans hb.symm
        · exact (Fin.succ_ne_zero _ eq.symm).elim
        · exact (Fin.succ_ne_zero _ eq).elim
        · exact congrArg Subtype.val (hf (Fin.succ_inj.mp eq))
      · let d : Fin (n+2) → α := Fin.cases x (fun i => (g i).val)
        refine Or.inr ⟨d,?_⟩
        intro i j
        refine Fin.cases (motive := fun a => d a = d j → a = j) ?_ ?_ i
        · exact Fin.cases (motive := fun b => d 0 = d b → (0 : Fin (n+2)) = b)
            (fun _ => rfl) (fun b e => ((g b).property e.symm).elim) j
        · intro a
          exact Fin.cases (motive := fun b => d a.succ = d b → a.succ = b)
            (fun e => ((g a).property e).elim)
            (fun b e => congrArg Fin.succ (hg (Subtype.ext e))) j
    · exact Or.inl ⟨fun _ => 0,fun x => (h ⟨x⟩).elim⟩

theorem pigeon (n : Nat) (f : Fin (n+1) → Fin n) : ¬ Injective f := by
  induction n with
  | zero => exact Fin.elim0 (f 0)
  | succ k ih =>
    intro h
    have ne (i : Fin (k+1)) : (f i.succ).val ≠ (f 0).val :=
      fun e => Fin.succ_ne_zero i (h (Fin.val_inj.mp e))
    let g (i : Fin (k+1)) : Fin k :=
      ⟨if (f i.succ).val < (f 0).val then (f i.succ).val else (f i.succ).val - 1,
        by have := ne i; split <;> omega⟩
    apply ih g
    intro i j e
    have q := congrArg Fin.val e
    dsimp [g] at q
    apply Fin.succ_inj.mp
    apply h
    apply Fin.val_inj.mp
    have := ne i
    have := ne j
    split at q <;> split at q <;> omega

/-- Exact finite thresholds, including the empty class. -/
theorem threshold (C : Constraints) (n : Nat) :
    AtMost C n ↔ ¬ Split C ∧ ¬ Packing C (n+1) := by
  constructor
  · rintro ⟨α,U,c,u,h⟩
    refine ⟨fun sp => no_small_cover sp u (fun a => (c a).val)
      (fun _ _ e => h (Fin.val_inj.mp e)),?_⟩
    intro p
    obtain ⟨f,hf⟩ := root_lower u
    obtain ⟨I,hi⟩ := (packing_iff C _).mp p
    exact pigeon n (fun i => c (f (I i))) (fun _ _ e => hi (hf (h e)))
  · rintro ⟨ns,np⟩
    obtain ⟨U,u,_⟩ := root_upper ns
    rcases alternative (RootIdeal C) n with ⟨f,h⟩ | bad
    · exact ⟨_,U,f,u,h⟩
    · exact (np ((packing_iff C _).mpr bad)).elim

/-- Exact positive finite sizes via two consecutive packing thresholds. -/
theorem finite_exact (C : Constraints) (n : Nat) :
    (AtMost C (n+1) ∧ ¬ AtMost C n) ↔
      (¬ Split C ∧ Packing C (n+1) ∧ ¬ Packing C (n+2)) := by
  rw [threshold, threshold]
  constructor
  · rintro ⟨⟨ns,np⟩,lo⟩
    exact ⟨ns,Classical.byContradiction (fun h => lo ⟨ns,h⟩),np⟩
  · rintro ⟨ns,p,np⟩
    exact ⟨⟨ns,np⟩,fun h => h.2 p⟩

/-- Countable cofinality with no finite cover. -/
theorem infinite_exact (C : Constraints) :
    ((∃ (α : Type) (U : α → Graph) (c : α → Nat), Covers C U ∧ Injective c)
      ∧ ∀ n, ¬ AtMost C n) ↔
    (¬ Split C ∧ ∀ n, Packing C (n+1)) := by
  rw [countable_cover_iff]
  constructor
  · rintro ⟨ns,h⟩
    exact ⟨ns,fun n => Classical.byContradiction
      (fun p => h n ((threshold C n).mpr ⟨ns,p⟩))⟩
  · rintro ⟨ns,h⟩
    exact ⟨ns,fun n j => ((threshold C n).mp j).2 (h n)⟩

end
end Thresholds
end FiniteDiagrams

#print axioms FiniteDiagrams.Thresholds.packing_iff
#print axioms FiniteDiagrams.Thresholds.threshold
#print axioms FiniteDiagrams.Thresholds.finite_exact
#print axioms FiniteDiagrams.Thresholds.infinite_exact
