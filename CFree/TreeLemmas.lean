module
-- Adapted from Qiyuan (Alex) Gu’s CFree for Lean 4.35.0. See NOTICE.md and licenses/Apache-2.0.txt.

public import Mathlib.Basic.Countable.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Logic.Equiv.List
public import Mathlib.Tactic

@[expose] public section

set_option backward.privateInPublic true


/-!
# General Lemmas on Leveled Trees

This module provides:
- `LeveledTree`: a tree stratified by levels `d : ℕ` with a `parent : Node (d + 1) → Node d` map.
- `konig_inverse_limit`: König's lemma / nonemptiness of inverse limits of nonempty finite sets.
- `not_countable_branches_iff_hasBinarySubdivision`: for any leveled tree with countable levels,
  having uncountably many infinite branches is equivalent to containing a binary subdivision
  of `2^{<ω}`.
-/

namespace CFree

/-- A leveled tree with vertex type `Node d` at depth `d : ℕ` and parent map `parent`. -/
structure LeveledTree where
  Node : ℕ → Type
  parent : ∀ {d : ℕ}, Node (d + 1) → Node d

namespace LeveledTree

/-- Restriction from level `d₂` to level `d₁ ≤ d₂`, defined directly by recursion on `d₂`. -/
def restrict (T : LeveledTree) {d₁ : ℕ} : ∀ {d₂ : ℕ}, d₁ ≤ d₂ → T.Node d₂ → T.Node d₁
  | 0, h, x => cast (by congr 1; exact (Nat.eq_zero_of_le_zero h).symm) x
  | d₂ + 1, h, x =>
    if heq : d₁ = d₂ + 1 then
      cast (by rw [heq]) x
    else
      T.restrict (show d₁ ≤ d₂ by omega) (T.parent x)

lemma restrict_refl (T : LeveledTree) {d : ℕ} (x : T.Node d) :
    T.restrict (le_refl d) x = x := by
  cases d with
  | zero => rfl
  | succ d => simp [restrict]

lemma restrict_parent (T : LeveledTree) {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) (x : T.Node (d₂ + 1)) :
    T.restrict (Nat.le_succ_of_le h) x = T.restrict h (T.parent x) := by
  have hne : d₁ ≠ d₂ + 1 := by omega
  simp [restrict, hne]

lemma restrict_trans (T : LeveledTree) {d₁ d₂ d₃ : ℕ} (h₁₂ : d₁ ≤ d₂) (h₂₃ : d₂ ≤ d₃)
    (x : T.Node d₃) :
    T.restrict (le_trans h₁₂ h₂₃) x = T.restrict h₁₂ (T.restrict h₂₃ x) := by
  induction d₃ with
  | zero =>
    have h2 : d₂ = 0 := by omega
    have h1 : d₁ = 0 := by omega
    subst h1; subst h2
    simp [restrict_refl]
  | succ d₃ ih =>
    by_cases hlt : d₂ ≤ d₃
    · rw [restrict_parent T (le_trans h₁₂ hlt), restrict_parent T hlt, ih hlt]
    · have heq : d₂ = d₃ + 1 := by omega
      subst heq
      rw [restrict_refl]

/-- An infinite branch through a leveled tree. -/
def Branch (T : LeveledTree) : Type :=
  { b : ∀ d : ℕ, T.Node d // ∀ d : ℕ, T.parent (b (d + 1)) = b d }

lemma Branch.restrict_eq {T : LeveledTree} (b : T.Branch) {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    T.restrict h (b.1 d₂) = b.1 d₁ := by
  induction d₂ with
  | zero =>
    have h1 : d₁ = 0 := by omega
    subst h1
    exact T.restrict_refl (b.1 0)
  | succ d₂ ih =>
    by_cases hle : d₁ ≤ d₂
    · rw [T.restrict_parent hle, b.2 d₂, ih hle]
    · have heq : d₁ = d₂ + 1 := by omega
      subst heq
      exact T.restrict_refl (b.1 (d₂ + 1))

/-- König's lemma for inverse limits of finite nonempty types. -/
theorem konig_inverse_limit (T : LeveledTree) [∀ d, Finite (T.Node d)]
    (hne : ∀ d, Nonempty (T.Node d)) :
    Nonempty T.Branch := by
  classical
  let Good (d : ℕ) (x : T.Node d) : Prop :=
    ∀ k (h : d ≤ k), ∃ y : T.Node k, T.restrict h y = x
  have hgood0 : ∃ x : T.Node 0, Good 0 x := by
    by_contra hno
    have hbd : ∀ x : T.Node 0, ∃ k, ∀ y : T.Node k, T.restrict (Nat.zero_le k) y ≠ x := by
      intro x
      have hx : ¬ Good 0 x := fun hx => hno ⟨x, hx⟩
      dsimp only [Good] at hx
      push Not at hx
      obtain ⟨k, _, hk⟩ := hx
      exact ⟨k, hk⟩
    choose f hf using hbd
    haveI : Fintype (T.Node 0) := Fintype.ofFinite (T.Node 0)
    let K : ℕ := Finset.univ.sup f
    obtain ⟨y⟩ := hne K
    let x0 := T.restrict (Nat.zero_le K) y
    have hle : f x0 ≤ K := Finset.le_sup (Finset.mem_univ x0)
    let y' := T.restrict hle y
    have heq : T.restrict (Nat.zero_le (f x0)) y' = x0 := by
      dsimp [y', x0]
      rw [← T.restrict_trans (Nat.zero_le (f x0)) hle]
    exact hf x0 y' heq
  have hstep : ∀ d (x : T.Node d), Good d x →
      ∃ y : T.Node (d + 1), T.parent y = x ∧ Good (d + 1) y := by
    intro d x hx
    by_contra hno
    haveI : Fintype (T.Node (d + 1)) := Fintype.ofFinite (T.Node (d + 1))
    let S : Finset (T.Node (d + 1)) := Finset.univ.filter (fun y => T.parent y = x)
    have hbd : ∀ y : T.Node (d + 1), T.parent y = x →
        ∃ k, ∃ h : d + 1 ≤ k, ∀ z : T.Node k, T.restrict h z ≠ y := by
      intro y hp
      have hy : ¬ Good (d + 1) y := fun hg => hno ⟨y, hp, hg⟩
      dsimp only [Good] at hy
      push Not at hy
      exact hy
    let f : T.Node (d + 1) → ℕ := fun y =>
      if hp : T.parent y = x then (hbd y hp).choose else d + 1
    let K : ℕ := max (d + 1) (S.sup f)
    have hK : d + 1 ≤ K := le_max_left _ _
    obtain ⟨z, hz⟩ := hx K (Nat.le_of_succ_le hK)
    let y : T.Node (d + 1) := T.restrict hK z
    have hpy : T.parent y = x := by
      have h1 : T.restrict (Nat.le_succ d) y = x := by
        dsimp [y]
        rw [← T.restrict_trans (Nat.le_succ d) hK]
        exact hz
      rw [T.restrict_parent (le_refl d), T.restrict_refl] at h1
      exact h1
    have hyS : y ∈ S := by simp [S, hpy]
    have hfy : f y ≤ K := le_trans (Finset.le_sup hyS) (le_max_right _ _)
    have hspec := (hbd y hpy).choose_spec
    have hfy_eq : f y = (hbd y hpy).choose := dif_pos hpy
    rw [hfy_eq] at hfy
    let z' := T.restrict hfy z
    have hz' : T.restrict hspec.choose z' = y := by
      dsimp [z', y]
      rw [← T.restrict_trans hspec.choose hfy]
    exact hspec.choose_spec z' hz'
  let seq : ∀ d : ℕ, { x : T.Node d // Good d x } :=
    Nat.rec ⟨hgood0.choose, hgood0.choose_spec⟩ fun d prev =>
      let ex := hstep d prev.1 prev.2
      ⟨ex.choose, ex.choose_spec.2⟩
  refine ⟨⟨fun d => (seq d).1, fun d => ?_⟩⟩
  exact (hstep d (seq d).1 (seq d).2).choose_spec.1

/-- General node `Σ d, T.Node d`. -/
abbrev AnyNode (T : LeveledTree) : Type := Σ d : ℕ, T.Node d

/-- `x` is an ancestor of `y` (possibly equal). -/
def Ancestor (T : LeveledTree) (x y : T.AnyNode) : Prop :=
  ∃ h : x.1 ≤ y.1, T.restrict h y.2 = x.2

/-- `y` is a strict descendant of `x`. -/
def StrictDesc (T : LeveledTree) (x y : T.AnyNode) : Prop :=
  x.1 < y.1 ∧ T.Ancestor x y

/-- Two nodes are incomparable in the tree order. -/
def Incomparable (T : LeveledTree) (x y : T.AnyNode) : Prop :=
  ¬ T.Ancestor x y ∧ ¬ T.Ancestor y x

lemma Ancestor.refl (T : LeveledTree) (x : T.AnyNode) : T.Ancestor x x :=
  ⟨le_refl x.1, T.restrict_refl x.2⟩

lemma Ancestor.trans (T : LeveledTree) {x y z : T.AnyNode}
    (h1 : T.Ancestor x y) (h2 : T.Ancestor y z) : T.Ancestor x z := by
  rcases h1 with ⟨hle1, heq1⟩
  rcases h2 with ⟨hle2, heq2⟩
  refine ⟨le_trans hle1 hle2, ?_⟩
  rw [T.restrict_trans hle1 hle2, heq2, heq1]

lemma StrictDesc.trans (T : LeveledTree) {x y z : T.AnyNode}
    (h1 : T.StrictDesc x y) (h2 : T.StrictDesc y z) : T.StrictDesc x z :=
  ⟨lt_trans h1.1 h2.1, h1.2.trans T h2.2⟩

/-- `T` contains a binary tree subdivision `2^{<ω}`. -/
def HasBinarySubdivision (T : LeveledTree) : Prop :=
  ∃ p : List Bool → T.AnyNode,
    ∀ s : List Bool,
      T.StrictDesc (p s) (p (s ++ [false])) ∧
      T.StrictDesc (p s) (p (s ++ [true])) ∧
      T.Incomparable (p (s ++ [false])) (p (s ++ [true]))

/-- Helper for recursively building a binary subdivision from a root and a splitter. -/
private noncomputable def buildBinSub {α : Type*} (root : α) (split : α → α × α) :
    List Bool → α
  | [] => root
  | b :: s =>
    let pair := split (buildBinSub root split s)
    if b then pair.2 else pair.1

/-- A leveled tree with countable levels has uncountably many branches if and only if
it contains a binary subdivision. -/
theorem not_countable_branches_iff_hasBinarySubdivision
    (T : LeveledTree) [∀ d, Countable (T.Node d)] :
    ¬ Countable T.Branch ↔ T.HasBinarySubdivision := by
  constructor
  · intro hunc
    let Heavy (x : T.AnyNode) : Prop :=
      ¬ Countable { b : T.Branch // b.1 x.1 = x.2 }
    have hroot : ∃ x : T.Node 0, Heavy ⟨0, x⟩ := by
      by_contra hall
      have hcnt_all : ∀ x : T.Node 0, Countable { b : T.Branch // b.1 0 = x } := by
        intro x
        by_contra hnot
        exact hall ⟨x, hnot⟩
      apply hunc
      let φ : T.Branch → Σ x : T.Node 0, { b : T.Branch // b.1 0 = x } :=
        fun b => ⟨b.1 0, ⟨b, rfl⟩⟩
      have hinj : Function.Injective φ := fun _ _ h =>
        congrArg (fun p : Σ x : T.Node 0, { b : T.Branch // b.1 0 = x } => p.2.1) h
      exact Function.Injective.countable hinj
    have hsplit : ∀ x : T.AnyNode, Heavy x →
        ∃ y₀ y₁ : T.AnyNode,
          T.StrictDesc x y₀ ∧ T.StrictDesc x y₁ ∧ T.Incomparable y₀ y₁ ∧
          Heavy y₀ ∧ Heavy y₁ := by
      intro x hx
      by_contra hno
      have huniq : ∀ (d : ℕ) (y₁ y₂ : T.Node d),
          x.1 < d → T.Ancestor x ⟨d, y₁⟩ → T.Ancestor x ⟨d, y₂⟩ →
          Heavy ⟨d, y₁⟩ → Heavy ⟨d, y₂⟩ → y₁ = y₂ := by
        intro d y₁ y₂ hlt ha₁ ha₂ hh₁ hh₂
        by_contra hne
        have hinc : T.Incomparable ⟨d, y₁⟩ ⟨d, y₂⟩ := by
          constructor
          · rintro ⟨_, heq⟩
            rw [T.restrict_refl] at heq
            exact hne heq.symm
          · rintro ⟨_, heq⟩
            rw [T.restrict_refl] at heq
            exact hne heq
        exact hno ⟨⟨d, y₁⟩, ⟨d, y₂⟩, ⟨hlt, ha₁⟩, ⟨hlt, ha₂⟩, hinc, hh₁, hh₂⟩
      let MainBranch (b : { b : T.Branch // b.1 x.1 = x.2 }) : Prop :=
        ∀ d, x.1 < d → Heavy ⟨d, b.1.1 d⟩
      have hmain_sub : Subsingleton { b : { b : T.Branch // b.1 x.1 = x.2 } // MainBranch b } := by
        refine ⟨fun ⟨⟨b₁, hb₁⟩, hm₁⟩ ⟨⟨b₂, hb₂⟩, hm₂⟩ => ?_⟩
        apply Subtype.ext
        apply Subtype.ext
        apply Subtype.ext
        funext d
        by_cases hlt : x.1 < d
        · refine huniq d (b₁.1 d) (b₂.1 d) hlt ?_ ?_ (hm₁ d hlt) (hm₂ d hlt)
          · exact ⟨le_of_lt hlt, by rw [b₁.restrict_eq, hb₁]⟩
          · exact ⟨le_of_lt hlt, by rw [b₂.restrict_eq, hb₂]⟩
        · have hle : d ≤ x.1 := by omega
          rw [← b₁.restrict_eq hle, ← b₂.restrict_eq hle, hb₁, hb₂]
      let LightPair : Type := { y : T.AnyNode // ¬ Heavy y }
      haveI : Countable T.AnyNode := inferInstance
      haveI : Countable LightPair := inferInstance
      haveI : ∀ y : LightPair, Countable { b : T.Branch // b.1 y.1.1 = y.1.2 } := fun y =>
        not_not.mp y.2
      classical
      let f : { b : T.Branch // b.1 x.1 = x.2 } →
          Option (Σ y : LightPair, { b : T.Branch // b.1 y.1.1 = y.1.2 }) := fun b =>
        if h : MainBranch b then none
        else
          have hex : ∃ d, x.1 < d ∧ ¬ Heavy ⟨d, b.1.1 d⟩ := by
            dsimp only [MainBranch] at h
            push Not at h
            exact h
          let d := hex.choose
          let hd := hex.choose_spec.2
          some ⟨⟨⟨d, b.1.1 d⟩, hd⟩, ⟨b.1, rfl⟩⟩
      have hinj : Function.Injective f := by
        intro b₁ b₂ heq
        by_cases h1 : MainBranch b₁ <;> by_cases h2 : MainBranch b₂
        · exact congrArg Subtype.val (hmain_sub.elim ⟨b₁, h1⟩ ⟨b₂, h2⟩)
        · simp [f, h1, h2] at heq
        · simp [f, h1, h2] at heq
        · dsimp only [f] at heq
          rw [dite_cond_eq_false (eq_false h1), dite_cond_eq_false (eq_false h2)] at heq
          have heq' := Option.some.inj heq
          exact Subtype.ext (congrArg
            (fun p : Σ y : LightPair, { b : T.Branch // b.1 y.1.1 = y.1.2 } => p.2.1) heq')
      exact hx (Function.Injective.countable hinj)
    let rootNode : { x : T.AnyNode // Heavy x } := ⟨⟨0, hroot.choose⟩, hroot.choose_spec⟩
    let splitter : { x : T.AnyNode // Heavy x } →
        { x : T.AnyNode // Heavy x } × { x : T.AnyNode // Heavy x } := fun prev =>
      let ex := hsplit prev.1 prev.2
      (⟨ex.choose, ex.choose_spec.choose_spec.2.2.2.1⟩,
       ⟨ex.choose_spec.choose, ex.choose_spec.choose_spec.2.2.2.2⟩)
    refine ⟨fun s => (buildBinSub rootNode splitter s.reverse).1, fun s => ?_⟩
    simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.singleton_append, buildBinSub, Bool.false_eq_true, ↓reduceIte, splitter]
    let prev := buildBinSub rootNode splitter s.reverse
    have hsp := (hsplit prev.1 prev.2).choose_spec.choose_spec
    exact ⟨hsp.1, hsp.2.1, hsp.2.2.1⟩
  · rintro ⟨p, hp⟩ hcnt
    have hstep_ofFn : ∀ (f : ℕ → Bool) (k : ℕ),
        List.ofFn (fun i : Fin (k + 1) => f i) = List.ofFn (fun i : Fin k => f i) ++ [f k] := by
      intro f k
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        simp only [List.getElem_ofFn]
        by_cases hi : i < k
        · rw [List.getElem_append_left (by simp [hi])]; simp
        · have heq : i = k := by simp only [List.length_ofFn] at h1; omega
          subst heq
          rw [List.getElem_append_right (by simp)]; simp
    have hlen : ∀ (f : ℕ → Bool) (k : ℕ),
        k ≤ (p (List.ofFn fun i : Fin k => f i)).1 := by
      intro f k
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        rw [hstep_ofFn]
        cases hfk : f k with
        | false =>
          have := (hp (List.ofFn fun i : Fin k => f i)).1.1
          omega
        | true =>
          have := (hp (List.ofFn fun i : Fin k => f i)).2.1.1
          omega
    have hanc : ∀ (f : ℕ → Bool) (k₁ k₂ : ℕ), k₁ ≤ k₂ →
        T.Ancestor (p (List.ofFn fun i : Fin k₁ => f i)) (p (List.ofFn fun i : Fin k₂ => f i)) := by
      intro f k₁ k₂ hle
      induction k₂ with
      | zero =>
        have hk : k₁ = 0 := by omega
        subst hk
        exact Ancestor.refl T _
      | succ k₂ ih =>
        by_cases h12 : k₁ ≤ k₂
        · refine (ih h12).trans T ?_
          rw [hstep_ofFn]
          cases f k₂ with
          | false => exact (hp _).1.2
          | true => exact (hp _).2.1.2
        · have hk : k₁ = k₂ + 1 := by omega
          subst hk
          exact Ancestor.refl T _
    let branchOf (f : ℕ → Bool) : T.Branch :=
      ⟨fun d => T.restrict (hlen f d) (p (List.ofFn fun i : Fin d => f i)).2, fun d => by
        obtain ⟨hle, heq⟩ := hanc f d (d + 1) (Nat.le_succ d)
        have h1 : T.restrict (hlen f d) (p (List.ofFn fun i : Fin d => f i)).2 =
            T.restrict (le_trans (hlen f d) hle) (p (List.ofFn fun i : Fin (d + 1) => f i)).2 := by
          rw [T.restrict_trans (hlen f d) hle, heq]
        have h2 : T.parent (T.restrict (hlen f (d + 1)) (p (List.ofFn fun i : Fin (d + 1) => f i)).2) =
            T.restrict (Nat.le_succ d)
              (T.restrict (hlen f (d + 1)) (p (List.ofFn fun i : Fin (d + 1) => f i)).2) := by
          rw [T.restrict_parent (le_refl d), T.restrict_refl]
        dsimp only
        rw [h2, ← T.restrict_trans (Nat.le_succ d) (hlen f (d + 1)), h1]⟩
    have hbranch_passes : ∀ (f : ℕ → Bool) (k : ℕ),
        (branchOf f).1 (p (List.ofFn fun i : Fin k => f i)).1 =
          (p (List.ofFn fun i : Fin k => f i)).2 := by
      intro f k
      let d := (p (List.ofFn fun i : Fin k => f i)).1
      have hkd : k ≤ d := hlen f k
      obtain ⟨hle, heq⟩ := hanc f k d hkd
      dsimp only [branchOf, d]
      exact heq
    have hinj : Function.Injective branchOf := by
      intro f₁ f₂ heq
      by_contra hne
      have hex : ∃ k, f₁ k ≠ f₂ k := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      let k := Nat.find hex
      have hfk : f₁ k ≠ f₂ k := Nat.find_spec hex
      have hprev : ∀ i < k, f₁ i = f₂ i := fun i hi => by
        by_contra hne'; exact Nat.find_min hex hi hne'
      let s : List Bool := List.ofFn fun i : Fin k => f₁ i
      have hs₂ : List.ofFn (fun i : Fin k => f₂ i) = s := by
        apply List.ext_getElem
        · simp [s]
        · intro i h1 h2
          simp only [s, List.getElem_ofFn]
          exact (hprev i (by simpa using h1)).symm
      have hstep₁ : List.ofFn (fun i : Fin (k + 1) => f₁ i) = s ++ [f₁ k] := hstep_ofFn f₁ k
      have hstep₂ : List.ofFn (fun i : Fin (k + 1) => f₂ i) = s ++ [f₂ k] := by
        rw [hstep_ofFn f₂ k, hs₂]
      have hp₁ := hbranch_passes f₁ (k + 1)
      have hp₂ := hbranch_passes f₂ (k + 1)
      rw [hstep₁, heq] at hp₁
      rw [hstep₂] at hp₂
      have hcomp : T.Ancestor (p (s ++ [f₁ k])) (p (s ++ [f₂ k])) ∨
          T.Ancestor (p (s ++ [f₂ k])) (p (s ++ [f₁ k])) := by
        rcases le_total (p (s ++ [f₁ k])).1 (p (s ++ [f₂ k])).1 with hle | hle
        · left
          refine ⟨hle, ?_⟩
          rw [← hp₂, (branchOf f₂).restrict_eq hle, hp₁]
        · right
          refine ⟨hle, ?_⟩
          rw [← hp₁, (branchOf f₂).restrict_eq hle, hp₂]
      cases h1 : f₁ k <;> cases h2 : f₂ k
      · exact hfk (by rw [h1, h2])
      · rw [h1, h2] at hcomp
        exact hcomp.elim (hp s).2.2.1 (hp s).2.2.2
      · rw [h1, h2] at hcomp
        exact hcomp.elim (hp s).2.2.2 (hp s).2.2.1
      · exact hfk (by rw [h1, h2])
    have hcb : Countable (ℕ → Bool) := Function.Injective.countable hinj
    obtain ⟨g, hg⟩ := exists_surjective_nat (ℕ → Bool)
    let diag : ℕ → Bool := fun n => !(g n n)
    obtain ⟨m, hm⟩ := hg diag
    have hcontra := congrFun hm m
    simp [diag] at hcontra

end LeveledTree

end CFree
