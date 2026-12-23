module

public import NilpotentLoops.TowerConjugacy

/-! Linear certificates for splitting upper shifts. To check an inverse
matrix it suffices to test the unit vectors of the two coordinate blocks. -/

@[expose] public section

namespace NilpotentLoops.Tower

open FixedSystem
open scoped BigOperators

abbrev BitVecOf (n : Nat) := Fin n → Bit

def binaryMatrix {n m : Nat} (columns : Fin n → BitVecOf m) : BitVecOf n →+ BitVecOf m where
  toFun v j := ∑ i, v i * columns i j
  map_zero' := by ext i; simp
  map_add' := by intro v w; ext i; simp [add_mul,Finset.sum_add_distrib]

def unitVector {n : Nat} (i : Fin n) : BitVecOf n := Pi.single i 1

theorem binaryMatrix_unit {n m : Nat} (columns : Fin n → BitVecOf m) (i : Fin n) :
    binaryMatrix columns (unitVector i) = columns i := by
  funext j
  simp [binaryMatrix, unitVector, Pi.single_apply, ite_mul, Finset.sum_ite_eq']

theorem binaryLinear_unit_ext {n : Nat} {A : Type} [AddCommGroup A] (f g : BitVecOf n →+ A)
    (h : ∀ i, f (unitVector i) = g (unitVector i)) : f = g := by
  apply AddMonoidHom.ext
  intro v
  have hv : v = ∑ i, (if v i = 0 then (0 : Nat) else 1) • unitVector i := by
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply]
    rw [Finset.sum_eq_single j]
    · rcases bit_cases (v j) with hj | hj <;> simp [hj,unitVector]
    · intro i _ hij
      rw [show unitVector i j = 0 by simp [unitVector,hij.symm], nsmul_zero]
    · simp
  rw [hv,map_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_nsmul,map_nsmul,h]

variable {X : Type} {Q : Loop X} [DecidableEq X] {m : Nat}

def upperVec (p : PointLabels (Q.one,(0 : Bit)) m) : UpperShifts Q ≃ BitVecOf m :=
  (Relabel.shiftEquiv (Q := referenceLaw Q)).trans (Equiv.arrowCongr p.outside (Equiv.refl _))

theorem upperVec_apply (p : PointLabels (Q.one,(0 : Bit)) m) (s : UpperShifts Q) (i : Fin m) :
    upperVec p s i = s.1 (p.outside.symm i).1 := rfl

def upperMod (p : PointLabels (Q.one,(0 : Bit)) m) (r : Relabel.All Q Bit) : Fin m → Fin m :=
  fun i => p.outside ⟨r.apply (p.outside.symm i).1,fun e => (p.outside.symm i).2
    (r.perm.injective (e.trans r.apply_one.symm))⟩

def upperDifference (p : PointLabels (Q.one,(0 : Bit)) m) (r : Relabel.All Q Bit) : BitVecOf m →+ BitVecOf m where
  toFun v i := v i + v (upperMod p r i)
  map_zero' := by ext i; simp
  map_add' := by
    intro a b
    funext i
    change (a i + b i) + (a (upperMod p r i) + b (upperMod p r i)) =
      (a i + a (upperMod p r i)) + (b i + b (upperMod p r i))
    abel

theorem upperDifference_spec (p : PointLabels (Q.one,(0 : Bit)) m) (r : Relabel.All Q Bit)
    (v : BitVecOf m) (i : Fin m) :
    upperDifference p r v i = ((upperVec p).symm v).1 (p.outside.symm i).1 +
      ((upperVec p).symm v).1 (r.apply (p.outside.symm i).1) := by
  have h (j : Fin m) : ((upperVec p).symm v).1 (p.outside.symm j).1 = v j := by
    exact congrFun ((upperVec p).apply_symm_apply v) j
  change v i + v (upperMod p r i) = _
  rw [← h i, ← h (upperMod p r i)]
  unfold upperMod
  rw [Equiv.symm_apply_apply]

def combinedSplit {a b : Nat} (p : PointLabels (Q.one,(0 : Bit)) m) (r : Relabel.All Q Bit)
    (f : BitVecOf a →+ BitVecOf m) (g : BitVecOf b →+ BitVecOf m) :
    BitVecOf a × BitVecOf b →+ BitVecOf m :=
  f.coprod ((upperDifference p r).comp g)

omit [DecidableEq X] in
theorem isLeftInverse {a b : Nat} (p : PointLabels (Q.one,(0 : Bit)) m) (r : Relabel.All Q Bit)
    (f : BitVecOf a →+ BitVecOf m) (g : BitVecOf b →+ BitVecOf m)
    (inverse : BitVecOf m →+ (BitVecOf a × BitVecOf b))
    (hf : ∀ i, inverse (f (unitVector i)) = (unitVector i,0))
    (hg : ∀ j, inverse (upperDifference p r (g (unitVector j))) = (0,unitVector j)) :
    Function.LeftInverse inverse (combinedSplit p r f g) := by
  have hf' : inverse.comp f = AddMonoidHom.inl _ _ := binaryLinear_unit_ext _ _ hf
  have hg' : inverse.comp ((upperDifference p r).comp g) = AddMonoidHom.inr _ _ :=
    binaryLinear_unit_ext _ _ hg
  rintro ⟨v,w⟩
  change inverse (f v + upperDifference p r (g w)) = _
  rw [map_add]
  change (inverse.comp f) v + (inverse.comp ((upperDifference p r).comp g)) w = _
  rw [hf',hg']
  exact Prod.ext (add_zero _) (zero_add _)

noncomputable def splitFromLeftInverse {a b : Nat} (p : PointLabels (Q.one,(0 : Bit)) m)
    (r : Relabel.All Q Bit) (f : BitVecOf a →+ BitVecOf m) (g : BitVecOf b →+ BitVecOf m)
    (inverse : BitVecOf m →+ (BitVecOf a × BitVecOf b)) (hm : a+b = m)
    (hf : ∀ i, inverse (f (unitVector i)) = (unitVector i,0))
    (hg : ∀ j, inverse (upperDifference p r (g (unitVector j))) = (0,unitVector j)) : ShiftSplit r := by
  let ep := (digits 2 a).symm.prodCongr (digits 2 b).symm
  let action := combinedSplit p r f g
  have hi := (isLeftInverse p r f g inverse hf hg).injective
  have hcard : Fintype.card (BitVecOf a × BitVecOf b) = Fintype.card (BitVecOf m) := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fun]
    simp [← pow_add,hm]
  let e := Equiv.ofBijective action ⟨hi,(Fintype.bijective_iff_injective_and_card _).mpr ⟨hi,hcard⟩ |>.2⟩
  let es := ep.trans (e.trans (upperVec p).symm)
  let repr := fun i => (upperVec p).symm (f ((digits 2 a).symm i))
  let conj := fun j => (upperVec p).symm (g ((digits 2 b).symm j))
  refine ⟨a,b,es,repr,conj,fun i j => ?_⟩
  apply Relabeling.apply_injective
  funext z
  refine Prod.ext rfl ?_
  change z.2 + (es (i,j)).1 z.1 = z.2 + ((repr i).1 z.1 + (conj j).1 z.1 + (conj j).1 (r.apply z.1))
  by_cases hz : z.1 = (Q.one,0)
  · rw [hz,show (es (i,j)).1 (Q.one,0) = 0 from (es (i,j)).2,
      show (repr i).1 (Q.one,0) = 0 from (repr i).2,
      show (conj j).1 (Q.one,0) = 0 from (conj j).2,r.apply_one]
    simp [show (conj j).1 (Q.one,0) = 0 from (conj j).2]
  · let k := p.outside ⟨z.1,hz⟩
    have hk : (p.outside.symm k).1 = z.1 := congrArg Subtype.val (p.outside.symm_apply_apply _)
    rw [← hk]
    let v := f ((digits 2 a).symm i)
    let w := g ((digits 2 b).symm j)
    have hq : (es (i,j)).1 (p.outside.symm k).1 = (v + upperDifference p r w) k :=
      congrFun ((upperVec p).apply_symm_apply _) k
    rw [hq]
    change z.2 + (v k + upperDifference p r w k) = _
    rw [upperDifference_spec,show v k = (repr i).1 (p.outside.symm k).1 from
      (congrFun ((upperVec p).apply_symm_apply v) k).symm]
    abel

end NilpotentLoops.Tower
