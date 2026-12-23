module

public import NilpotentLoops.FixedSystems

/-! Exact Burnside sums using exhaustive, duplicate-free executable lists. -/

@[expose] public section

namespace NilpotentLoops

open scoped BigOperators

structure Enumeration (A : Type*) where
  values : List A
  complete : ∀ a : A, a ∈ values
  nodup : values.Nodup

namespace Enumeration

variable {A B : Type*}

def ofAut {X : Type*} {Q : Loop X} (a : AutEnumeration Q) : Enumeration (Iso Q Q) :=
  ⟨a.values, a.complete, a.nodup⟩

def map (a : Enumeration A) (e : A ≃ B) : Enumeration B :=
  ⟨a.values.map e, fun b => List.mem_map.mpr
    ⟨e.symm b, a.complete _, e.apply_symm_apply b⟩, a.nodup.map e.injective⟩

@[instance_reducible] def fintype (a : Enumeration A) : Fintype A :=
  ⟨⟨(a.values : Multiset A), a.nodup⟩, a.complete⟩

theorem card (a : Enumeration A) : Nat.card A = a.values.length := by
  let _ := a.fintype
  rw [Nat.card_eq_fintype_card]
  rfl

theorem sigma_card (a : Enumeration A) (P : A → Type*) [∀ x, Finite (P x)] :
    Nat.card (Σ x, P x) = (a.values.map fun x => Nat.card (P x)).sum := by
  let _ := a.fintype
  rw [Nat.card_sigma]
  rfl

def prod (a : Enumeration A) (b : Enumeration B) : Enumeration (A × B) :=
  ⟨a.values.product b.values,
    fun x => List.mem_product.mpr ⟨a.complete x.1, b.complete x.2⟩,
    a.nodup.product b.nodup⟩

def ofMembers {X : Type*} (l : List X) (h : l.Nodup) : Enumeration (Member l) :=
  ⟨l.attach, fun x => List.mem_attach l x, h.attach⟩

def fin (n : Nat) : Enumeration (Fin n) :=
  ⟨List.finRange n, List.mem_finRange, List.nodup_finRange n⟩

def sum (a : Enumeration A) (b : Enumeration B) : Enumeration (A ⊕ B) :=
  ⟨a.values.map Sum.inl ++ b.values.map Sum.inr, fun x => by
    cases x with
    | inl x => exact List.mem_append_left _ (List.mem_map.mpr ⟨x,a.complete x,rfl⟩)
    | inr x => exact List.mem_append_right _ (List.mem_map.mpr ⟨x,b.complete x,rfl⟩),
    by
      rw [List.nodup_append']
      refine ⟨a.nodup.map Sum.inl_injective, b.nodup.map Sum.inr_injective, ?_⟩
      intro x hx hy
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨_,_,hh⟩ := List.mem_map.mp hy
      contradiction⟩

end Enumeration

namespace FixedSystem

variable {X A : Type*} {Q : Loop X} [AddCommGroup A]

abbrev Allowed (A : Type*) [AddCommGroup A] :=
  Subgroup (Multiplicative (AddAut A))

def addAutOfIso {A : Type*} [AddGroup A] :
    Iso (Loop.ofAddGroup A) (Loop.ofAddGroup A) ≃ Multiplicative (AddAut A) where
  toFun e := Multiplicative.ofAdd e.toAddEquiv
  invFun e := ⟨(Multiplicative.toAdd e).toEquiv, map_zero (Multiplicative.toAdd e),
    map_add (Multiplicative.toAdd e)⟩
  left_inv e := Relabel.iso_ext (fun _ => rfl)
  right_inv e := by
    apply AddEquiv.ext
    intro x
    rfl

def allowedEnumeration [DecidableEq A] [Fintype A] {n : Nat}
    (labels : PointLabels (0 : A) n) (B : Allowed A) [DecidablePred (· ∈ B)] :
    Enumeration B := by
  let all := (Enumeration.ofAut (AutEnumeration.literal (Loop.ofAddGroup A) labels)).map addAutOfIso
  let vals := all.values.filterMap (fun b => if h : b ∈ B then some (⟨b, h⟩ : B) else none)
  refine ⟨vals, ?_, ?_⟩
  · intro b
    exact List.mem_filterMap.mpr ⟨b.1, all.complete b.1, by simp [b.2]⟩
  · apply List.Nodup.filterMap _ all.nodup
    intro b b' a ha ha'
    split at ha <;> split at ha' <;> simp_all
    exact congrArg Subtype.val (ha.trans ha'.symm)

def fixedMassEquiv (B : Allowed A) :
    (Σ r : Relabel Q B, MulAction.fixedBy (Cochain Q A) r) ≃
      (Σ a : Iso Q Q, Σ b : B, FixedOn a (Multiplicative.toAdd b.1)) where
  toFun z := ⟨z.1.p, z.1.b, ⟨(z.2.1, ⟨z.1.shift, z.1.shift_one⟩),
    (Cochain.relabel_fixed_iff B z.1 z.2.1).mp z.2.2⟩⟩
  invFun z :=
    let r : Relabel Q B := ⟨z.1, z.2.1, z.2.2.1.2.1, z.2.2.1.2.2⟩
    ⟨r, ⟨z.2.2.1.1, (Cochain.relabel_fixed_iff B r z.2.2.1.1).mpr z.2.2.2⟩⟩
  left_inv z := by rcases z with ⟨⟨a, b, t, ht⟩, h, hh⟩; rfl
  right_inv z := by rcases z with ⟨a, b, ⟨h, t, ht⟩, hh⟩; rfl

def average [Fintype A] (B : Allowed A) (a : Enumeration (Iso Q Q)) (b : Enumeration B)
    (n : Nat) (eval : Iso Q Q → B → Nat) : Nat :=
  (a.values.map fun g => (b.values.map fun t => eval g t).sum).sum /
    (a.values.length * b.values.length * Fintype.card A ^ n)

theorem average_eq_card [Fintype X] [Fintype A] (B : Allowed A)
    (a : Enumeration (Iso Q Q)) (b : Enumeration B) (n : Nat)
    (hn : Fintype.card X = n + 1) (eval : Iso Q Q → B → Nat)
    (he : ∀ g t, eval g t = Nat.card (FixedOn g (Multiplicative.toAdd t.1))) :
    average B a b n eval = Nat.card (Cochain.MarkedClasses (Q := Q) B) := by
  classical
  let _ := a.fintype
  let _ := b.fintype
  have : Finite (Cochain Q A) := Finite.of_injective Cochain.eval
    (fun _ _ h => Cochain.ext _ _ (fun x y => congrFun (congrFun h x) y))
  have : Finite (Relabel Q B) := Finite.of_equiv _ Relabel.partsEquiv.symm
  let _ := Fintype.ofFinite (Relabel Q B)
  let _ (r : Relabel Q B) := Fintype.ofFinite ↥(MulAction.fixedBy (Cochain Q A) r)
  let _ := Fintype.ofFinite (Cochain.MarkedClasses (Q := Q) B)
  have hf : Nat.card (Σ r : Relabel Q B, MulAction.fixedBy (Cochain Q A) r) =
      Nat.card (Cochain.MarkedClasses (Q := Q) B) * Nat.card (Relabel Q B) := by
    rw [Nat.card_sigma]
    simp_rw [Nat.card_eq_fintype_card]
    exact Cochain.marked_burnside B
  let _ (g : Iso Q Q) (t : B) : Finite (FixedOn g (Multiplicative.toAdd t.1)) := by
    unfold FixedOn
    infer_instance
  have hm : Nat.card (Σ g : Iso Q Q, Σ t : B, FixedOn g (Multiplicative.toAdd t.1)) =
      (a.values.map fun g => (b.values.map fun t => eval g t).sum).sum := by
    rw [a.sigma_card]
    congr 1
    apply List.map_congr_left
    intro g _
    rw [b.sigma_card]
    simp only [he]
  have hden : Nat.card (Relabel Q B) =
      a.values.length * b.values.length * (Fintype.card A) ^ n := by
    rw [Relabel.card_relabels, a.card, b.card, Nat.card_eq_fintype_card (α := X),
      Nat.card_eq_fintype_card (α := A), hn, Nat.add_sub_cancel]
  rw [average, ← hm, ← Nat.card_congr (fixedMassEquiv (Q := Q) B), hf, ← hden]
  exact Nat.mul_div_cancel _ Finite.card_pos

end FixedSystem
end NilpotentLoops
