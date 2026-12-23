module

public import NilpotentLoops.AffineCycle
public import NilpotentLoops.TowerMassReduction

/-! A tower's upper coefficients permute the array positions. Cycles give
an alternative to eliminating the large upper matrix. -/

@[expose] public section

namespace NilpotentLoops.Tower

open Affine FixedSystem
open scoped BigOperators

variable {X : Type} {Q : Loop X} [DecidableEq X] {n m : Nat}

def nonidentityPerm (p : PointLabels (Q.one,(0 : Bit)) m) (r : Relabel.All Q Bit) : Equiv.Perm (Fin m) :=
  let e := r.perm.subtypeEquiv (fun _ => not_congr
    ⟨fun h => h ▸ r.apply_one,fun h => r.perm.injective (h.trans r.apply_one.symm)⟩)
  p.outside.symm.trans (e.trans p.outside)

omit [DecidableEq X] in
theorem nonidentityPerm_eq (p : PointLabels (Q.one,(0 : Bit)) m) (r : Relabel.All Q Bit) :
    (nonidentityPerm p r).toFun = upperMod p r := rfl

def pairPerm (p : PointLabels (Q.one,(0 : Bit)) m) (r : Relabel.All Q Bit) :
    Equiv.Perm (Fin m × Fin m) := (nonidentityPerm p r).prodCongr (nonidentityPerm p r)

def labelledPair (p : PointLabels (Q.one,(0 : Bit)) m) (i : Fin m × Fin m) : Points X × Points X :=
  ((p.outside.symm i.1).1,(p.outside.symm i.2).1)

def orbitWord {Y : Type} (a : Equiv.Perm Y) (x : Y) : Nat → List Y
  | 0 => []
  | n+1 => orbitWord a x n ++ [((a ^ n) x)]

theorem orbitWord_sum {Y : Type} (a : Equiv.Perm Y) (x : Y) (b : Y → Bit) (n : Nat) :
    ((orbitWord a x n).map b).sum = accumulate a b x n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [orbitWord,accumulate,List.map_append,List.sum_append,
      List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,ih]

def cycleWords (p : PointLabels (Q.one,(0 : Bit)) m) (r : Relabel.All Q Bit)
    {k : Nat} (d : CycleData (Fin m × Fin m) k) : List (List (Points X × Points X)) :=
  (List.finRange k).map fun i => (orbitWord (pairPerm p r) (d.seed i) (d.period i)).map (labelledPair p)

omit [DecidableEq X] in
private theorem readPairPerm (p : PointLabels (Q.one,(0 : Bit)) m) (r : Relabel.All Q Bit)
    (i : Fin m) : (p.outside.symm (nonidentityPerm p r i)).1 = r.apply (p.outside.symm i).1 := by
  change (p.outside.symm (p.outside _)).1 = _
  rw [Equiv.symm_apply_apply]
  rfl

private def arrayCells {h : Cochain Q Bit} (p : PointLabels (Q.one,(0 : Bit)) m) :
    Cochain h.extension Bit ≃ (Fin m × Fin m → Bit) :=
  Cochain.cellsEquiv.trans (Equiv.arrowCongr (p.outside.prodCongr p.outside) (Equiv.refl _))

private theorem arrayCells_eval {h : Cochain Q Bit} (p : PointLabels (Q.one,(0 : Bit)) m)
    (f : Cochain h.extension Bit) (i : Fin m × Fin m) :
    arrayCells p f i = f.eval (labelledPair p i).1 (labelledPair p i).2 := rfl

private theorem arrayCycles {h : Cochain Q Bit} (p : PointLabels (Q.one,(0 : Bit)) m)
    (r : Relabeling Q) (f : Cochain h.extension Bit) :
    UpperEquation r h f ↔ ∀ i, arrayCells p f ((pairPerm p r.lower) i) =
      arrayCells p f i + upperRhs r h (labelledPair p i) := by
  constructor
  · intro hf i
    rw [arrayCells_eval, arrayCells_eval]
    obtain ⟨x,y⟩ := i
    change f.eval (p.outside.symm (nonidentityPerm p r.lower x)).1
      (p.outside.symm (nonidentityPerm p r.lower y)).1 = _
    rw [readPairPerm,readPairPerm]
    exact sub_eq_iff_eq_add'.mp (hf (p.outside.symm x).1 (p.outside.symm y).1)
  · intro hf x y
    by_cases hx : x = h.extension.one
    · subst x
      change f.eval (r.lower.apply (Q.one,0)) (r.lower.apply y) - f.eval h.extension.one y =
        r.upper (h.extension.mul h.extension.one y) - r.upper (Q.one,0) - r.upper y
      have hu : r.lower.apply (Q.one,0) = h.extension.one := r.lower.apply_one
      simp only [hu,Cochain.eval_one_left,Loop.one_mul,r.upper_one,sub_zero,sub_self]
    by_cases hy : y = h.extension.one
    · subst y
      change f.eval (r.lower.apply x) (r.lower.apply (Q.one,0)) - f.eval x h.extension.one =
        r.upper (h.extension.mul x h.extension.one) - r.upper x - r.upper (Q.one,0)
      have hu : r.lower.apply (Q.one,0) = h.extension.one := r.lower.apply_one
      simp only [hu,Cochain.eval_one_right,Loop.mul_one,r.upper_one,sub_self]
    have he := hf (p.outside ⟨x,hx⟩,p.outside ⟨y,hy⟩)
    simp only [arrayCells_eval] at he
    change f.eval (p.outside.symm (nonidentityPerm p r.lower _)).1
      (p.outside.symm (nonidentityPerm p r.lower _)).1 = _ at he
    rw [readPairPerm,readPairPerm,Equiv.symm_apply_apply,Equiv.symm_apply_apply] at he
    have ha : labelledPair p (p.outside ⟨x,hx⟩,p.outside ⟨y,hy⟩) = (x,y) := by
      unfold labelledPair
      rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    rw [ha] at he
    exact sub_eq_iff_eq_add'.mpr he

theorem upper_count_cycles (p : PointLabels (Q.one,(0 : Bit)) m) (r : Relabeling Q) (h : Cochain Q Bit)
    {k : Nat} (d : CycleData (Fin m × Fin m) k) (hd : d.Valid (pairPerm p r.lower)) :
    Nat.card {f : Cochain h.extension Bit // UpperEquation r h f} = 2 ^ k *
      (if (cycleWords p r.lower d).all (fun row => (row.map (upperRhs r h)).sum == 0)
        then 1 else 0) := by
  let e : {f : Cochain h.extension Bit // UpperEquation r h f} ≃
      AffineColor (pairPerm p r.lower) (upperRhs r h ∘ labelledPair p) :=
    (arrayCells p).subtypeEquiv (fun f => arrayCycles p r f)
  rw [Nat.card_congr e,affineCycle_card _ _ d hd]
  simp only [cycleWords,List.all_map,Function.comp_def,List.map_map,orbitWord_sum]

end NilpotentLoops.Tower

namespace NilpotentLoops.Tower

open FixedSystem

variable {X : Type} {Q : Loop X} [DecidableEq X] [Fintype X] {n m k : Nat}

def fixedCountCycles (l : PointLabels Q.one n) (p : PointLabels (Q.one,(0 : Bit)) m)
    (r : Relabeling Q) (d : CycleData (Fin m × Fin m) k) : Nat :=
  2 ^ k * countAvoiding (n*n)
    (lowerRows l r.lower ++ consistencyRows l r.upper (cycleWords p r.lower d))
    (pruneEvents (n*n) (centerEvents l))

theorem fixedCountCycles_eq (l : PointLabels Q.one n) (p : PointLabels (Q.one,(0 : Bit)) m)
    (r : Relabeling Q) (d : CycleData (Fin m × Fin m) k) (hd : d.Valid (pairPerm p r.lower)) :
    fixedCountCycles l p r d = fixedCount l p r := by
  let r₀ : Relabeling Q := ⟨r.lower,fun _ => 0,rfl⟩
  let zero : Cochain Q Bit := ⟨fun _ _ => 0,fun _ => rfl,fun _ => rfl⟩
  let pr := upperProjection p r.lower
  let cs := cycleWords p r.lower d
  have hz (xs : List (List (Points X × Points X))) :
      xs.all (fun ys => (ys.map (upperRhs r₀ zero)).sum == 0) = true := by
    apply List.all_eq_true.mpr
    intro ys _
    have hzero : upperRhs r₀ zero = fun _ => 0 := by
      funext f
      exact (by decide : (0 : Bit) - 0 - 0 = 0)
    simp [hzero]
  have h₀ : 2 ^ pr.1 = 2 ^ k := by
    have hA := upper_count p r₀ zero
    have hB := upper_count_cycles p r₀ zero d hd
    change _ = 2 ^ pr.1 * (if pr.2.all _ then 1 else 0) at hA
    change _ = 2 ^ k * (if cs.all _ then 1 else 0) at hB
    simp only [hz,ite_true,mul_one] at hA hB
    exact hA.symm.trans hB
  have hsame (a : Cochain Q Bit) :
      Satisfies (ArrayCoords.cells l a) (consistencyRows l r.upper pr.2) ↔
        Satisfies (ArrayCoords.cells l a) (consistencyRows l r.upper cs) := by
    rw [consistencyRows_iff,consistencyRows_iff]
    have hA := upper_count p r a
    have hB := upper_count_cycles p r a d hd
    change _ = 2 ^ pr.1 * _ at hA
    rw [h₀] at hA
    have he := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2)) (hA.symm.trans hB)
    change (if pr.2.all _ then (1 : Nat) else 0) = (if cs.all _ then 1 else 0) at he
    have hl (b : Bool) : (if b then (1 : Nat) else 0) = 1 ↔ b = true := by cases b <;> decide
    exact (hl _).symm.trans ((iff_of_eq (congrArg (fun q : Nat => q = 1) he)).trans (hl _))
  change 2 ^ k * countAvoiding (n*n) (lowerRows l r.lower ++ consistencyRows l r.upper cs)
      (pruneEvents (n*n) (centerEvents l)) =
    2 ^ pr.1 * countAvoiding (n*n) (lowerRows l r.lower ++ consistencyRows l r.upper pr.2) (centerEvents l)
  rw [h₀,countAvoiding_prune_eq]
  congr 1
  rw [countAvoiding_eq_card,countAvoiding_eq_card]
  apply Nat.card_congr (Equiv.subtypeEquivRight _)
  intro x
  obtain ⟨a,rfl⟩ := (ArrayCoords.cells l).surjective x
  simp only [Satisfies,List.mem_append,or_imp,forall_and]
  exact and_congr_left (fun _ => and_congr_right (fun _ => (hsame a).symm))

end NilpotentLoops.Tower

namespace NilpotentLoops.Tower

open FixedSystem

/-- Read a certified orbit using its point map, without reducing powers of an
isomorphism or its inverse during a numerical check. -/
def rawOrbitWord {Y : Type} (f : Y → Y) (x : Y) : Nat → List Y
  | 0 => []
  | n+1 => rawOrbitWord f x n ++ [iteratePoint f x n]

theorem orbitWord_raw {Y : Type} (f : Equiv.Perm Y) (x : Y) (n : Nat) :
    orbitWord f x n = rawOrbitWord f x n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [orbitWord,rawOrbitWord,ih,iteratePoint_eq]

variable {X : Type} {Q : Loop X} {m k : Nat}

theorem cycleWords_raw (p : PointLabels (Q.one,(0 : Bit)) m) (r : Relabel.All Q Bit)
    (d : CycleData (Fin m × Fin m) k) (f : Fin m × Fin m → Fin m × Fin m)
    (hf : (pairPerm p r).toFun = f) :
    cycleWords p r d = ((List.finRange k).map (fun i => rawOrbitWord f (d.seed i) (d.period i))).map
      (List.map (labelledPair p)) := by
  unfold cycleWords
  rw [List.map_map]
  have hu : (pairPerm p r : Fin m × Fin m → Fin m × Fin m) = f := hf
  simp only [Function.comp_def,orbitWord_raw,hu]

end NilpotentLoops.Tower
