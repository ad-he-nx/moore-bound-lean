module

public import NilpotentLoops.FlagKernels

/-! Splitting the 2- and 3-primary fixed systems for each common base map. -/

@[expose] public section

namespace NilpotentLoops.FixedSystem

variable {X A D : Type*} {Q : Loop X} [AddCommGroup A] [AddCommGroup D]

def productFixedEquiv (a : Iso Q Q) (b : AddAut A) (c : AddAut D) :
    FixedOn a (b.prodCongr c) ≃ FixedOn a b × FixedOn a c where
  toFun h :=
    (⟨(⟨fun x y => (h.1.1.eval x y).1,
        fun y => congrArg Prod.fst (h.1.1.left_zero y),
        fun x => congrArg Prod.fst (h.1.1.right_zero x)⟩,
       ⟨fun x => (h.1.2.1 x).1, congrArg Prod.fst h.1.2.2⟩),
      fun x y => congrArg Prod.fst (h.2 x y)⟩,
     ⟨(⟨fun x y => (h.1.1.eval x y).2,
        fun y => congrArg Prod.snd (h.1.1.left_zero y),
        fun x => congrArg Prod.snd (h.1.1.right_zero x)⟩,
       ⟨fun x => (h.1.2.1 x).2, congrArg Prod.snd h.1.2.2⟩),
      fun x y => congrArg Prod.snd (h.2 x y)⟩)
  invFun h :=
    ⟨(⟨fun x y => (h.1.1.1.eval x y, h.2.1.1.eval x y),
        fun y => Prod.ext (h.1.1.1.left_zero y) (h.2.1.1.left_zero y),
        fun x => Prod.ext (h.1.1.1.right_zero x) (h.2.1.1.right_zero x)⟩,
       ⟨fun x => (h.1.1.2.1 x, h.2.1.2.1 x), Prod.ext h.1.1.2.2 h.2.1.2.2⟩),
      fun x y => Prod.ext (h.1.2 x y) (h.2.2 x y)⟩
  left_inv h := by rcases h with ⟨⟨⟨_, _, _⟩, ⟨_, _⟩⟩, _⟩; rfl
  right_inv h := by rcases h with ⟨⟨⟨⟨_, _, _⟩, ⟨_, _⟩⟩, _⟩, ⟨⟨⟨_, _, _⟩, ⟨_, _⟩⟩, _⟩⟩; rfl

def productKernelHom (B : Allowed A) (C : Allowed D) :
    B × C →* Multiplicative (AddAut (A × D)) where
  toFun a := Multiplicative.ofAdd ((Multiplicative.toAdd a.1.1).prodCongr (Multiplicative.toAdd a.2.1))
  map_one' := by
    change _ = Multiplicative.ofAdd (AddEquiv.refl (A × D))
    congr 1
  map_mul' x y := by
    change Multiplicative.ofAdd _ = Multiplicative.ofAdd _
    congr 1

theorem productKernel_inj (B : Allowed A) (C : Allowed D) :
    Function.Injective (productKernelHom B C) := by
  intro a b h
  have he : (Multiplicative.toAdd a.1.1).prodCongr (Multiplicative.toAdd a.2.1) =
      (Multiplicative.toAdd b.1.1).prodCongr (Multiplicative.toAdd b.2.1) := h
  apply Prod.ext
  · apply Subtype.ext
    change Multiplicative.toAdd a.1.1 = Multiplicative.toAdd b.1.1
    apply AddEquiv.ext
    intro x
    exact congrArg (fun g : AddAut (A × D) => (g (x, 0)).1) he
  · apply Subtype.ext
    change Multiplicative.toAdd a.2.1 = Multiplicative.toAdd b.2.1
    apply AddEquiv.ext
    intro x
    exact congrArg (fun g : AddAut (A × D) => (g (0, x)).2) he

abbrev productKernel (B : Allowed A) (C : Allowed D) := (productKernelHom B C).range

noncomputable def productKernelEquiv (B : Allowed A) (C : Allowed D) :
    (B × C) ≃ productKernel B C :=
  Equiv.ofInjective (productKernelHom B C) (productKernel_inj B C)

theorem sum_product {B C : Type*} (xs : List B) (ys : List C) (f : B → Nat) (g : C → Nat) :
    ((xs.product ys).map fun x => f x.1 * g x.2).sum =
      (xs.map f).sum * (ys.map g).sum := by
  have hleft (c : Nat) : (ys.map (fun y => c * g y)).sum = c * (ys.map g).sum := by
    induction ys with
    | nil => simp
    | cons y ys ih => simp [ih, Nat.mul_add]
  induction xs with
  | nil => simp [List.product]
  | cons x xs ih =>
    simp only [List.product, List.flatMap_cons, List.map_append, List.sum_append, List.map_map,
      Function.comp_def, List.map_cons, List.sum_cons, add_mul]
    rw [hleft, ← ih]
    rfl

variable [DecidableEq X] [Fintype X] {n : Nat}

theorem mixedCount_eq_card (l : PointLabels Q.one n) (a : AutEnumeration Q)
    (r : Nat) (ranks : List Nat) :
    mixedCount l a r ranks = Nat.card (Cochain.MarkedClasses (Q := Q)
      (productKernel (flagGroup r ranks) (⊤ : Allowed (Kernel 3 1)))) := by
  let B := flagGroup r ranks
  let C : Allowed (Kernel 3 1) := ⊤
  let e := productKernelEquiv B C
  let u := flagEnumeration r ranks
  let v := ternaryEnumeration
  let f (p : Iso Q Q) (b : B) := number Affine.sparseBinary l p (Multiplicative.toAdd b.val)
  let g (p : Iso Q Q) (b : C) := number Affine.Ternary.encoding l p (Multiplicative.toAdd b.val)
  let ev (p : Iso Q Q) (z : productKernel B C) :=
    f p (e.symm z).1 * g p (e.symm z).2
  have hc (p : Iso Q Q) (z : productKernel B C) :
      ev p z = Nat.card (FixedOn p (Multiplicative.toAdd z.val)) := by
    obtain ⟨x, rfl⟩ := e.surjective z
    have hz : e.symm (e x) = x := e.symm_apply_apply x
    change f p (e.symm (e x)).1 * g p (e.symm (e x)).2 =
      Nat.card (FixedOn p ((Multiplicative.toAdd x.1.val).prodCongr (Multiplicative.toAdd x.2.val)))
    rw [hz, Nat.card_congr (productFixedEquiv _ _ _), Nat.card_prod]
    dsimp only [f, g]
    rw [number_eq_card, number_eq_card]
  rw [← average_eq_card _ (.ofAut a) ((u.prod v).map e) n
    (by simpa using Fintype.card_congr l.equiv) ev hc]
  have hs (p : Iso Q Q) : ((((u.prod v).map e).values.map (ev p))).sum =
      (u.values.map (f p)).sum * (v.values.map (g p)).sum := by
    change (((u.values.product v.values).map e).map (ev p)).sum = _
    rw [List.map_map, ← sum_product]
    congr 1
    apply List.map_congr_left
    intro z _
    change f p (e.symm (e z)).1 * g p (e.symm (e z)).2 = _
    rw [e.symm_apply_apply]
  simp only [mixedCount, average, Enumeration.ofAut, Enumeration.map, Enumeration.prod,
    List.length_map, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    ZMod.card, pow_one]
  congr 2
  · apply List.map_congr_left
    intro p _
    exact (hs p).symm
  · have hl {U V : Type} (xs : List U) (ys : List V) :
        (xs.product ys).length = xs.length * ys.length := by
      induction xs with
      | nil => simp [List.product]
      | cons x xs ih =>
        simp only [List.product, List.flatMap_cons, List.length_append, List.length_map,
          List.length_cons]
        rw [← List.product, ih, Nat.add_mul]
        simp [Nat.add_comm]
    exact (Nat.mul_assoc _ _ _).trans (congrArg (a.values.length * ·) (hl u.values v.values).symm)

end NilpotentLoops.FixedSystem

namespace NilpotentLoops.FixedSystem

theorem mixed_addAut_split {r : Nat} (e : AddAut (Kernel 2 r × Kernel 3 1)) :
    ∃ a : AddAut (Kernel 2 r), ∃ b : AddAut (Kernel 3 1), e = a.prodCongr b := by
  have ha (f : AddAut (Kernel 2 r × Kernel 3 1)) (x : Kernel 2 r) : (f (x,0)).2 = 0 := by
    have hx : 2 • (x, (0 : Kernel 3 1)) = 0 := by
      apply Prod.ext
      · funext j
        exact (by decide : ∀ z : ZMod 2, 2 • z = 0) (x j)
      · exact nsmul_zero _
    have he := congrArg f hx
    rw [map_nsmul, map_zero] at he
    funext j
    exact (by decide : ∀ z : ZMod 3, 2 • z = 0 → z = 0) _
      (congrArg (fun z : Kernel 2 r × Kernel 3 1 => z.2 j) he)
  have hb (f : AddAut (Kernel 2 r × Kernel 3 1)) (y : Kernel 3 1) : (f (0,y)).1 = 0 := by
    have hy : 3 • ((0 : Kernel 2 r), y) = 0 := by
      apply Prod.ext
      · exact nsmul_zero _
      · funext j
        exact (by decide : ∀ z : ZMod 3, 3 • z = 0) (y j)
    have he := congrArg f hy
    rw [map_nsmul, map_zero] at he
    funext j
    exact (by decide : ∀ z : ZMod 2, 3 • z = 0 → z = 0) _
      (congrArg (fun z : Kernel 2 r × Kernel 3 1 => z.1 j) he)
  have el (f : AddAut (Kernel 2 r × Kernel 3 1)) (x : Kernel 2 r) :
      f (x,0) = ((f (x,0)).1,0) := Prod.ext rfl (ha f x)
  have er (f : AddAut (Kernel 2 r × Kernel 3 1)) (y : Kernel 3 1) :
      f (0,y) = (0,(f (0,y)).2) := Prod.ext (hb f y) rfl
  let a : AddAut (Kernel 2 r) :=
    { toFun := fun x => (e (x,0)).1
      invFun := fun x => (e.symm (x,0)).1
      left_inv := fun x => by
        exact congrArg Prod.fst ((congrArg e.symm (el e x).symm).trans (e.symm_apply_apply (x,0)))
      right_inv := fun x => by
        exact congrArg Prod.fst ((congrArg e (el e.symm x).symm).trans (e.apply_symm_apply (x,0)))
      map_add' := fun x y => by
        have ee := e.map_add (x,0) (y,0)
        have hxy : (x,(0 : Kernel 3 1)) + (y,0) = (x+y,0) := Prod.ext rfl (add_zero _)
        exact congrArg Prod.fst ((congrArg e hxy).symm.trans ee) }
  let b : AddAut (Kernel 3 1) :=
    { toFun := fun y => (e (0,y)).2
      invFun := fun y => (e.symm (0,y)).2
      left_inv := fun y => by
        exact congrArg Prod.snd ((congrArg e.symm (er e y).symm).trans (e.symm_apply_apply (0,y)))
      right_inv := fun y => by
        exact congrArg Prod.snd ((congrArg e (er e.symm y).symm).trans (e.apply_symm_apply (0,y)))
      map_add' := fun x y => by
        have ee := e.map_add (0,x) (0,y)
        have hxy : ((0 : Kernel 2 r),x) + (0,y) = (0,x+y) := Prod.ext (add_zero _) rfl
        exact congrArg Prod.snd ((congrArg e hxy).symm.trans ee) }
  refine ⟨a,b,?_⟩
  ext1 p
  rcases p with ⟨x,y⟩
  have h : (x,y) = (x,0) + (0,y) := by simp
  change e (x,y) = ((e (x,0)).1, (e (0,y)).2)
  conv_lhs => rw [h, map_add]
  rw [el e x, er e y]
  simp

theorem mixed_flagGroup_iff (r : Nat) (s : List Nat)
    (e : Multiplicative (AddAut (Kernel 2 r × Kernel 3 1))) :
    e ∈ productKernel (flagGroup r s) (⊤ : Allowed (Kernel 3 1)) ↔
      ∀ i : Fin s.length, ∀ (x : Kernel 2 r) (y : Kernel 3 1),
        ((Multiplicative.toAdd e) (x,y)).1 ∈ coordinatePrefix r (s.get i) ↔
          x ∈ coordinatePrefix r (s.get i) := by
  constructor
  · rintro ⟨⟨a,b⟩,rfl⟩ i x y
    exact a.property i x
  · intro h
    obtain ⟨a,b,he⟩ := mixed_addAut_split (Multiplicative.toAdd e)
    refine ⟨(⟨Multiplicative.ofAdd a,?_⟩, ⟨Multiplicative.ofAdd b,Subgroup.mem_top _⟩),he.symm⟩
    intro i x
    have hh := h i x 0
    rw [he] at hh
    exact hh

end NilpotentLoops.FixedSystem
