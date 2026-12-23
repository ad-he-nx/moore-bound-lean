module

public import NilpotentLoops.RowNormalization
public import NilpotentLoops.FixedBurnside

/-! A coprime section change separates the row-normalized fixed arrays
from the freely chosen normalized section. -/

@[expose] public section

namespace NilpotentLoops.FixedSystem

open Function
open scoped BigOperators

variable {X A : Type} {Q : Loop X} [AddCommGroup A]

def shiftArray (h : Cochain Q A) (s : SectionChanges Q A) : Cochain Q A where
  eval x y := h.eval x y + (s.1 (Q.mul x y) - s.1 x - s.1 y)
  left_zero _ := by simp [s.2]
  right_zero _ := by simp [s.2]

def FixedRows [Fintype X] (a : Iso Q Q) (b : AddAut A) :=
  {h : Cochain Q A // h.RowNormalized ∧ ∀ x y, h.eval (a x) (a y) = b (h.eval x y)}

variable [Fintype X]

theorem rowSum_shiftArray (h : Cochain Q A) (s : SectionChanges Q A) (x : X) :
    (shiftArray h s).rowSum x = h.rowSum x - Fintype.card X • s.1 x := by
  let r : Relabel.All Q A := ⟨Iso.refl Q,1,s.1,s.2⟩
  have hr : r.push h = shiftArray h s := by
    apply Cochain.ext
    intro u v
    have hp := Relabel.push_eval r h u v
    change (r.push h).eval u v = h.eval u v + s.1 (Q.mul u v) - s.1 u - s.1 v at hp
    rw [hp]
    change _ = h.eval u v + (s.1 (Q.mul u v) - s.1 u - s.1 v)
    abel
  have hp := Cochain.rowSum_push r h x
  rw [hr] at hp
  exact hp

noncomputable def rowSection (e : A ≃+ A) (h : Cochain Q A) : SectionChanges Q A :=
  ⟨fun x => e.symm (h.rowSum x), by simp [Cochain.rowSum]⟩

theorem rowSection_nsmul (e : A ≃+ A) (he : ∀ x, e x = Fintype.card X • x)
    (h : Cochain Q A) (x : X) :
    Fintype.card X • (rowSection e h).1 x = h.rowSum x := by
  rw [← he]
  exact e.apply_symm_apply _

def adjustSection (a : Iso Q Q) (b : AddAut A) (s : SectionChanges Q A) : SectionChanges Q A :=
  ⟨fun x => b (s.1 x) - s.1 (a x), by
    change b (s.1 Q.one) - s.1 (a Q.one) = 0
    rw [a.map_one, s.2, map_zero, sub_zero]⟩

theorem fixedSection (a : Iso Q Q) (b : AddAut A) (e : A ≃+ A)
    (he : ∀ x, e x = Fintype.card X • x) (z : FixedOn a b) :
    z.1.2 = adjustSection a b (rowSection e z.1.1) := by
  let r : Relabel.All Q A := ⟨a,⟨Multiplicative.ofAdd b,Subgroup.mem_top _⟩,z.1.2.1,z.1.2.2⟩
  have hf : r.push z.1.1 = z.1.1 :=
    (Cochain.relabel_fixed_iff (⊤ : Allowed A) r z.1.1).mpr z.2
  apply Subtype.ext
  funext x
  have hsum := Cochain.rowSum_push r z.1.1 x
  rw [hf] at hsum
  change z.1.1.rowSum (a x) = b (z.1.1.rowSum x) - Fintype.card X • z.1.2.1 x at hsum
  apply e.injective
  rw [he, he]
  change Fintype.card X • z.1.2.1 x =
    Fintype.card X • (b ((rowSection e z.1.1).1 x) - (rowSection e z.1.1).1 (a x))
  rw [nsmul_sub, ← map_nsmul, rowSection_nsmul e he, rowSection_nsmul e he]
  apply eq_sub_iff_add_eq.mpr
  rw [add_comm]
  exact eq_sub_iff_add_eq.mp hsum

noncomputable def fixedGauge (a : Iso Q Q) (b : AddAut A) (e : A ≃+ A)
    (he : ∀ x, e x = Fintype.card X • x) : FixedOn a b ≃ FixedRows a b × SectionChanges Q A where
  toFun z := by
    let s := rowSection e z.1.1
    refine ⟨⟨shiftArray z.1.1 s, ?_, ?_⟩,s⟩
    · intro x
      rw [rowSum_shiftArray, rowSection_nsmul e he, sub_self]
    · intro x y
      have hc := z.2 x y
      rw [fixedSection a b e he z] at hc
      change z.1.1.eval (a x) (a y) - b (z.1.1.eval x y) =
        (b (s.1 (Q.mul x y)) - s.1 (a (Q.mul x y))) - (b (s.1 x) - s.1 (a x)) -
        (b (s.1 y) - s.1 (a y)) at hc
      simp only [shiftArray, ← a.map_mul, map_add, map_sub]
      linear_combination (norm := abel) hc
  invFun p := by
    obtain ⟨⟨h,hn,hf⟩,s⟩ := p
    let t : SectionChanges Q A := ⟨fun x => -s.1 x,by change -s.1 Q.one = 0; rw [s.2,neg_zero]⟩
    refine ⟨(shiftArray h t, adjustSection a b s),fun x y => ?_⟩
    change h.eval (a x) (a y) + (-s.1 (Q.mul (a x) (a y)) - -s.1 (a x) - -s.1 (a y)) -
      b (h.eval x y + (-s.1 (Q.mul x y) - -s.1 x - -s.1 y)) = _
    rw [hf, ← a.map_mul]
    simp only [adjustSection, map_add, map_sub, map_neg]
    abel
  left_inv z := by
    apply Subtype.ext
    apply Prod.ext
    · apply Cochain.ext
      intro x y
      change z.1.1.eval x y + _ + _ = z.1.1.eval x y
      simp only [rowSection]
      abel
    · exact (fixedSection a b e he z).symm
  right_inv p := by
    obtain ⟨⟨h,hn,hf⟩,s⟩ := p
    let t : SectionChanges Q A := ⟨fun x => -s.1 x,by change -s.1 Q.one = 0; rw [s.2,neg_zero]⟩
    have hs : rowSection e (shiftArray h t) = s := by
      apply Subtype.ext
      funext x
      apply e.injective
      change e (e.symm ((shiftArray h t).rowSum x)) = e (s.1 x)
      rw [e.apply_symm_apply, rowSum_shiftArray, hn]
      change 0 - Fintype.card X • -s.1 x = _
      rw [← he, map_neg, zero_sub, neg_neg]
    apply Prod.ext
    · apply Subtype.ext
      change shiftArray (shiftArray h t) (rowSection e (shiftArray h t)) = h
      rw [hs]
      apply Cochain.ext
      intro x y
      change h.eval x y + (-s.1 (Q.mul x y) - -s.1 x - -s.1 y) +
        (s.1 (Q.mul x y) - s.1 x - s.1 y) = _
      abel
    · exact hs

end NilpotentLoops.FixedSystem
