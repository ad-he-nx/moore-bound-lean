module

public import NilpotentLoops.FastFlagMatrices
public import NilpotentLoops.Automorphisms

/-! Enumerate the automorphisms of the three abelian order-eight types
using the images of their additive generators. -/

@[expose] public section

namespace NilpotentLoops.FixedSystem

open Loop Function

variable {X : Type} [Fintype X] [DecidableEq X]

def isoFromTable (L : Loop X) (f : X → X) : Option (Iso L L) :=
  if h : (∀ x y, f x = f y → x = y) ∧ f L.one = L.one ∧ ∀ x y, f (L.mul x y) = L.mul (f x) (f y) then
    let b : Bijective f := Finite.injective_iff_bijective.mp (fun {_ _} he => h.1 _ _ he)
    some ⟨⟨f,Fintype.bijInv b,Fintype.leftInverse_bijInv b,Fintype.rightInverse_bijInv b⟩,h.2.1,h.2.2⟩
  else none

theorem isoFromTable_complete (L : Loop X) (a : Iso L L) (f : X → X)
    (ha : ∀ x, f x = a x) : isoFromTable L f = some a := by
  unfold isoFromTable
  have he : (∀ x y, f x = f y → x = y) ∧ f L.one = L.one ∧ ∀ x y, f (L.mul x y) = L.mul (f x) (f y) := by
    simp only [ha]
    exact ⟨fun _ _ he => a.toEquiv.injective he,a.map_one,a.map_mul⟩
  rw [dite_eq_left he]
  exact congrArg some (Relabel.iso_ext ha)

def AutEnumeration.fromTables (L : Loop X) {C : Type} (e : Enumeration C)
    (f : C → X → X) (hf : Injective f) (hc : ∀ a : Iso L L, ∃ c, ∀ x, f c x = a x) :
    AutEnumeration L := ⟨e.values.filterMap (isoFromTable L ∘ f),by
      intro a
      obtain ⟨c,h⟩ := hc a
      exact List.mem_filterMap.mpr ⟨c,e.complete c,isoFromTable_complete L a (f c) h⟩,by
      apply List.Nodup.filterMap _ e.nodup
      intro i j a hi hj
      have hstep (i : C) (h : (isoFromTable L ∘ f) i = some a) : f i = a.toEquiv := by
        change isoFromTable L (f i) = _ at h
        unfold isoFromTable at h
        split at h
        · exact congrArg (fun e : Iso L L => e.toEquiv.toFun) (Option.some.inj h)
        · contradiction
      exact hf ((hstep i hi).trans (hstep j hj).symm)⟩

def cyclicTable (u x : ZMod 8) : ZMod 8 := x.val • u

theorem cyclic_table_complete (a : Iso (cyc 8) (cyc 8)) :
    ∀ x, cyclicTable (a 1) x = a x := by
  intro x
  have hx : x.val • (1 : ZMod 8) = x := by
    simp [nsmul_eq_mul]
  change x.val • a.toAddEquiv 1 = a.toAddEquiv x
  rw [← map_nsmul, hx]

def cyclicEightFast : AutEnumeration (cyc 8) :=
  AutEnumeration.fromTables (cyc 8) (Enumeration.fin 8) cyclicTable (by
    intro u v he
    have h := congrFun he (1 : ZMod 8)
    change (1 : Nat) • u = (1 : Nat) • v at h
    simpa only [one_nsmul] using h) (fun a => ⟨a 1,cyclic_table_complete a⟩)

abbrev FourTwo := ZMod 4 × ZMod 2

def fourTwoTable (u : FourTwo × FourTwo) (x : FourTwo) : FourTwo := x.1.val • u.1 + x.2.val • u.2

theorem fourTwo_table_complete (a : Iso c4c2 c4c2) :
    ∀ x, fourTwoTable (a (1,0),a (0,1)) x = a x := by
  intro x
  have hx : x.1.val • ((1,0) : FourTwo) + x.2.val • ((0,1) : FourTwo) = x := by
    apply Prod.ext
    · change x.1.val • (1 : ZMod 4) + x.2.val • (0 : ZMod 4) = x.1
      simp [nsmul_eq_mul]
    · change x.1.val • (0 : ZMod 2) + x.2.val • (1 : ZMod 2) = x.2
      simp [nsmul_eq_mul]
  change x.1.val • a.toAddEquiv (1,0) + x.2.val • a.toAddEquiv (0,1) = a.toAddEquiv x
  rw [← map_nsmul, ← map_nsmul, ← map_add, hx]

def fourTwoEightFast : AutEnumeration c4c2 :=
  let e := (Enumeration.fin 4).prod (Enumeration.fin 2)
  AutEnumeration.fromTables c4c2 (e.prod e) fourTwoTable
    (by
      intro a b he
      apply Prod.ext
      · have h := congrFun he ((1,0) : FourTwo)
        change (1 : Nat) • a.1 + (0 : Nat) • a.2 = (1 : Nat) • b.1 + (0 : Nat) • b.2 at h
        simpa only [one_nsmul,zero_nsmul,add_zero] using h
      · have h := congrFun he ((0,1) : FourTwo)
        change (0 : Nat) • a.1 + (1 : Nat) • a.2 = (0 : Nat) • b.1 + (1 : Nat) • b.2 at h
        simpa only [one_nsmul,zero_nsmul,zero_add] using h)
    (fun a => ⟨(a (1,0),a (0,1)),fourTwo_table_complete a⟩)

def vectorEightIso : Iso (Loop.ofAddGroup (Kernel 2 3)) v8 where
  toEquiv := ⟨fun x => ((x 0,x 1),x 2),fun x => ![x.1.1,x.1.2,x.2],
    fun _ => funext fun i => by fin_cases i <;> rfl,fun _ => rfl⟩
  map_one := rfl
  map_mul _ _ := rfl

def transportAut {X Y : Type} {L : Loop X} {K : Loop Y} (e : Iso L K) : Iso L L ≃ Iso K K where
  toFun a := e.symm.trans (a.trans e)
  invFun a := e.trans (a.trans e.symm)
  left_inv a := by
    apply Relabel.iso_ext
    intro x
    change e.toEquiv.symm (e.toEquiv (a (e.toEquiv.symm (e.toEquiv x)))) = a x
    rw [e.toEquiv.symm_apply_apply,e.toEquiv.symm_apply_apply]
  right_inv a := by
    apply Relabel.iso_ext
    intro x
    change e.toEquiv (e.toEquiv.symm (a (e.toEquiv (e.toEquiv.symm x)))) = a x
    rw [e.toEquiv.apply_symm_apply,e.toEquiv.apply_symm_apply]

def fullFlags (r : Nat) : flagGroup r [] ≃ Multiplicative (AddAut (Kernel 2 r)) where
  toFun := Subtype.val
  invFun g := ⟨g,fun i => i.elim0⟩
  left_inv _ := rfl
  right_inv _ := rfl

def vectorEightAutEquiv : flagGroup 3 [] ≃ Iso v8 v8 :=
  (fullFlags 3).trans (addAutOfIso.symm.trans (transportAut vectorEightIso))

def vectorEightAut (e : Enumeration (flagGroup 3 [])) : AutEnumeration v8 :=
  let r := e.map vectorEightAutEquiv
  ⟨r.values,r.complete,r.nodup⟩

end NilpotentLoops.FixedSystem
