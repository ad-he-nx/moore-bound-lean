module

public import NilpotentLoops.CycleWeights
public import NilpotentLoops.FlagKernels

/-! The marked C₃ extension count over an eight-point base depends on the
permutation of the seven nonidentity points for each automorphism. -/

@[expose] public section

namespace NilpotentLoops.FixedSystem

open scoped BigOperators

abbrev TernaryKernel := Kernel 3 1

def colorEquivOne : TernaryKernel ≃+ Color where
  toFun x := x 0
  invFun z := fun _ => z
  left_inv x := funext fun j => congrArg x (Subsingleton.elim (0 : Fin 1) j)
  right_inv _ := rfl
  map_add' _ _ := rfl

theorem colorScalar (b : AddAut TernaryKernel) (a : TernaryKernel) :
    colorEquivOne (b a) = colorEquivOne (b (fun _ => 1)) * colorEquivOne a := by
  have hb := kernelLinear b a 0
  rw [Fin.sum_univ_one] at hb
  have hone : (Pi.single (0 : Fin 1) 1 : TernaryKernel) = (fun _ => 1) := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    simp
  rw [hone] at hb
  exact hb

variable {X : Type} {Q : Loop X}

def outsideAut (a : Iso Q Q) : Equiv.Perm {x : X // x ≠ Q.one} :=
  a.toEquiv.subtypeEquiv (fun _ => not_congr
    ⟨fun hx => hx ▸ a.map_one,fun hx => a.toEquiv.injective (hx.trans a.map_one.symm)⟩)

def tailPerm (l : PointLabels Q.one 7) (a : Iso Q Q) : Equiv.Perm (Fin 7) :=
  l.outside.symm.trans ((outsideAut a).trans l.outside)

def colorRows (l : PointLabels Q.one 7) [DecidableEq X] :
    Cochain Q TernaryKernel ≃ (Fin 7 × Fin 7 → Color) :=
  Cochain.cellsEquiv.trans (Equiv.arrowCongr (l.outside.prodCongr l.outside) colorEquivOne.toEquiv)

theorem colorRows_apply (l : PointLabels Q.one 7) [DecidableEq X]
    (h : Cochain Q TernaryKernel) (i j : Fin 7) :
    colorRows l h (i,j) = colorEquivOne (h.eval (l.outside.symm i).1 (l.outside.symm j).1) := rfl

private theorem readPerm (l : PointLabels Q.one 7) (a : Iso Q Q) (i : Fin 7) :
    (l.outside.symm (tailPerm l a i)).1 = a (l.outside.symm i).1 := by
  change (l.outside.symm (l.outside (outsideAut a (l.outside.symm i)))).1 = _
  rw [l.outside.symm_apply_apply]
  rfl

def RowColors (p : Equiv.Perm (Fin 7)) (v : Color) :=
  {f : FixedColors (p.prodCongr p) v // ∀ i, ∑ j, f.1 (i,j) = 0}

theorem equivariance_of_colorRows [DecidableEq X] (l : PointLabels Q.one 7) (a : Iso Q Q)
    (b : AddAut TernaryKernel) (h : Cochain Q TernaryKernel) :
    (∀ x y, h.eval (a x) (a y) = b (h.eval x y)) ↔
      ∀ x, colorRows l h ((tailPerm l a).prodCongr (tailPerm l a) x) =
        colorEquivOne (b (fun _ => 1)) * colorRows l h x := by
  constructor
  · intro hf x
    rcases x with ⟨i,j⟩
    change colorRows l h (tailPerm l a i,tailPerm l a j) = _
    rw [colorRows_apply, colorRows_apply, readPerm, readPerm, hf, colorScalar]
  · intro hf x y
    by_cases hx : x = Q.one
    · subst x
      rw [a.map_one,h.eval_one_left,h.eval_one_left,map_zero]
    by_cases hy : y = Q.one
    · subst y
      rw [a.map_one,h.eval_one_right,h.eval_one_right,map_zero]
    have he := hf (l.outside ⟨x,hx⟩, l.outside ⟨y,hy⟩)
    change colorRows l h (tailPerm l a _,tailPerm l a _) = _ at he
    rw [colorRows_apply, colorRows_apply, readPerm, readPerm, ← colorScalar,
      l.outside.symm_apply_apply, l.outside.symm_apply_apply] at he
    exact colorEquivOne.injective he

theorem rowSums_of_colorRows [DecidableEq X] [Fintype X] (l : PointLabels Q.one 7)
    (h : Cochain Q TernaryKernel) : h.RowNormalized ↔ ∀ i, ∑ j, colorRows l h (i,j) = 0 := by
  have hsum (x : {x : X // x ≠ Q.one}) :
      (∑ j, colorRows l h (l.outside x,j)) = colorEquivOne (h.rowSum x.1) := by
    simp only [colorRows_apply, Equiv.symm_apply_apply]
    rw [Cochain.rowSum_outside l, map_sum]
  constructor
  · intro hr i
    have he := hsum (l.outside.symm i)
    rw [l.outside.apply_symm_apply, hr, map_zero] at he
    exact he
  · intro hs x
    by_cases hx : x = Q.one
    · subst x
      simp [Cochain.rowSum]
    · apply colorEquivOne.injective
      rw [map_zero, ← hsum ⟨x,hx⟩]
      exact hs _

noncomputable def fixedRows_equiv [Fintype X] [DecidableEq X]
    (l : PointLabels Q.one 7) (a : Iso Q Q) (b : AddAut TernaryKernel) :
    FixedRows a b ≃ RowColors (tailPerm l a) (colorEquivOne (b (fun _ => 1))) := by
  let p := tailPerm l a
  let v := colorEquivOne (b (fun _ => 1))
  let f (h : FixedRows a b) : RowColors p v :=
    ⟨⟨colorRows l h.1,(equivariance_of_colorRows l a b h.1).mp h.2.2⟩,
      (rowSums_of_colorRows l h.1).mp h.2.1⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro h k hh
    exact Subtype.ext ((colorRows l).injective (congrArg (fun r : RowColors p v => r.1.1) hh))
  · intro t
    let h := (colorRows l).symm t.1.1
    have hh : colorRows l h = t.1.1 := (colorRows l).apply_symm_apply _
    refine ⟨⟨h,(rowSums_of_colorRows l h).mpr ?_,(equivariance_of_colorRows l a b h).mpr ?_⟩,?_⟩
    · rw [hh]
      exact t.2
    · rw [hh]
      exact t.1.2
    · exact Subtype.ext (Subtype.ext hh)

theorem seven_mul (z : Color) : (∑ _ : Fin 7, z) = z := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  exact (by decide : ∀ x : Color, 7 • x = x) z

noncomputable def colorSplit (p : Equiv.Perm (Fin 7)) (v : Color) :
    FixedColors (p.prodCongr p) v ≃ RowColors p v × FixedColors p v := by
  let u (f : Fin 7 × Fin 7 → Color) (i : Fin 7) := ∑ j, f (i,j)
  have hu (f : FixedColors (p.prodCongr p) v) (i : Fin 7) : u f.1 (p i) = v * u f.1 i := by
    unfold u
    rw [← Equiv.sum_comp p (fun j => f.1 (p i,j)), Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => f.2 (i,j)
  refine ⟨fun f => ⟨⟨⟨fun (i,j) => f.1 (i,j) - u f.1 i, ?_⟩, ?_⟩,⟨u f.1, hu f⟩⟩,
    fun (g,u') => ⟨fun (i,j) => g.1.1 (i,j) + u'.1 i, ?_⟩, ?_, ?_⟩
  · rintro ⟨i,j⟩
    change f.1 (p i,p j) - u f.1 (p i) = _
    rw [hu f i, mul_sub]
    exact congrArg (· - v * u f.1 i) (f.2 (i,j))
  · intro i
    simp only [Finset.sum_sub_distrib, seven_mul, u, sub_self]
  · rintro ⟨i,j⟩
    change g.1.1 (p i,p j) + u'.1 (p i) = _
    rw [u'.2, mul_add]
    exact congrArg (· + v * u'.1 i) (g.1.2 (i,j))
  · intro f
    exact Subtype.ext (funext fun ⟨i,j⟩ => sub_add_cancel _ _)
  · rintro ⟨g,u'⟩
    have hsum (i : Fin 7) : u (fun (i,j) => g.1.1 (i,j) + u'.1 i) i = u'.1 i := by
      simp only [u, Finset.sum_add_distrib, seven_mul, g.2, zero_add]
    apply Prod.ext
    · apply Subtype.ext
      apply Subtype.ext
      funext xy
      rcases xy with ⟨i,j⟩
      change g.1.1 (i,j) + u'.1 i - u _ i = _
      rw [hsum, add_sub_cancel_right]
    · exact Subtype.ext (funext hsum)

theorem rowColors_weight {n m : Nat} (p : Equiv.Perm (Fin 7)) (v : Color)
    (d : CycleData (Fin 7) n) (d' : CycleData (Fin 7 × Fin 7) m)
    (hd : d.Valid p) (hd' : d'.Valid (p.prodCongr p)) :
    Nat.card (RowColors p v) = 3 ^ cycleDimension v d' / 3 ^ cycleDimension v d := by
  have hc := Nat.card_congr (colorSplit p v)
  rw [Nat.card_prod, fixedColors_card p v d hd, fixedColors_card (p.prodCongr p) v d' hd'] at hc
  rw [hc, Nat.mul_div_cancel _ (Nat.pow_pos (by decide))]

end NilpotentLoops.FixedSystem

namespace NilpotentLoops.FixedSystem

variable {X : Type} {Q : Loop X} [Fintype X] [DecidableEq X]

/-- The two scalars of the one-dimensional ternary kernel. -/
def rowWeight {n m : Nat} (d : CycleData (Fin 7) n) (d' : CycleData (Fin 7 × Fin 7) m)
    (v : Color) : Nat := 3 ^ cycleDimension v d' / 3 ^ cycleDimension v d

def twoWeights {n m : Nat} (d : CycleData (Fin 7) n) (d' : CycleData (Fin 7 × Fin 7) m) : Nat :=
  rowWeight d d' 1 + rowWeight d d' 2

omit [DecidableEq X] in
private theorem tail_card (l : PointLabels Q.one 7) : Fintype.card X = 8 := by
  simpa only [Fintype.card_fin] using Fintype.card_congr l.equiv

omit [DecidableEq X] in
private theorem eight_scale (l : PointLabels Q.one 7) (a : TernaryKernel) :
    AddEquiv.neg TernaryKernel a = Fintype.card X • a := by
  rw [tail_card l]
  funext i
  exact (by decide : ∀ v : Color, -v = 8 • v) (a i)

omit [Fintype X] in
private theorem section_card (l : PointLabels Q.one 7) : Nat.card (SectionChanges Q TernaryKernel) = 3 ^ 7 := by
  let sh := (Relabel.shiftEquiv (Q := Q) (A := TernaryKernel)).trans
    (Equiv.arrowCongr l.outside colorEquivOne.toEquiv)
  rw [Nat.card_congr sh, Nat.card_fun, Nat.card_zmod, Nat.card_fin]

theorem ternary_fixed_weight (l : PointLabels Q.one 7) (a : Iso Q Q) (b : AddAut TernaryKernel)
    {n m : Nat} (d : CycleData (Fin 7) n) (d' : CycleData (Fin 7 × Fin 7) m)
    (hd : d.Valid (tailPerm l a)) (hd' : d'.Valid ((tailPerm l a).prodCongr (tailPerm l a))) :
    number Affine.Ternary.encoding l a b = 3 ^ 7 * rowWeight d d' (colorEquivOne (b (fun _ => 1))) := by
  rw [number_eq_card, Nat.card_congr (fixedGauge a b (AddEquiv.neg _) (eight_scale l)), Nat.card_prod,
    Nat.card_congr (fixedRows_equiv l a b), section_card l, rowColors_weight _ _ d d' hd hd']
  exact Nat.mul_comm ..

def scalarValue (b : (⊤ : Allowed TernaryKernel)) : Color :=
  colorEquivOne ((Multiplicative.toAdd b.val : AddAut TernaryKernel) (fun _ => 1))

theorem ternary_scalar_list : ternaryEnumeration.values.map scalarValue = [1,2] := by
  decide +kernel

def ternaryAverageWeighted (es : List (Iso Q Q)) (weight : Iso Q Q → Nat) : Nat :=
  (es.map weight).sum / (es.length * 2)

theorem ternaryCount_eq_weighted (l : PointLabels Q.one 7) (e : AutEnumeration Q)
    (weight : Iso Q Q → Nat)
    (hw : ∀ a ∈ e.values, ∃ (n m : Nat) (d : CycleData (Fin 7) n) (d' : CycleData (Fin 7 × Fin 7) m),
      d.Valid (tailPerm l a) ∧ d'.Valid ((tailPerm l a).prodCongr (tailPerm l a)) ∧
      weight a = twoWeights d d') :
    ternaryCount l e = ternaryAverageWeighted e.values weight := by
  have hlen := congrArg List.length ternary_scalar_list
  simp only [List.length_map] at hlen
  have hstep (a : Iso Q Q) (ha : a ∈ e.values) :
      (ternaryEnumeration.values.map (fun b => number Affine.Ternary.encoding l a
        (Multiplicative.toAdd b.1))).sum = 3 ^ 7 * weight a := by
    obtain ⟨n,m,d,d',hd,hd',hw'⟩ := hw a ha
    simp_rw [ternary_fixed_weight l a _ d d' hd hd']
    rw [List.sum_map_mul_left]
    have hm : (ternaryEnumeration.values.map fun b => rowWeight d d' (scalarValue b)) =
        (ternaryEnumeration.values.map scalarValue).map (rowWeight d d') := by
      rw [List.map_map]; rfl
    change 3 ^ 7 * (ternaryEnumeration.values.map fun b => rowWeight d d' (scalarValue b)).sum = _
    rw [hm, ternary_scalar_list, hw']
    simp [twoWeights]
  unfold ternaryCount average
  change ((e.values.map _).sum / (e.values.length * ternaryEnumeration.values.length *
    Fintype.card TernaryKernel ^ 7)) = _
  rw [List.map_congr_left hstep, List.sum_map_mul_left, hlen]
  have hT : Fintype.card TernaryKernel = 3 := by decide
  rw [hT, Nat.mul_comm (3 ^ 7), Nat.mul_div_mul_right _ _ (by decide)]
  rfl

end NilpotentLoops.FixedSystem
