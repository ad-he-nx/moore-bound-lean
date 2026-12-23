module

public import NilpotentLoops.AffineCycle
public import NilpotentLoops.TowerCycleCount
public import NilpotentLoops.ExceptionalNormalized

/-! In a one-level binary extension the only compatibility equations are
on the section changes. They are obtained by summing around array cycles. -/

@[expose] public section

namespace NilpotentLoops.FixedSystem

open Affine Tower
open scoped BigOperators

variable {X : Type} {Q : Loop X} [DecidableEq X] {n : Nat}

def pointPerm (l : PointLabels Q.one n) (a : Iso Q Q) : Equiv.Perm (Fin n) :=
  l.outside.symm.trans ((outsideAut a).trans l.outside)

def cellPerm (l : PointLabels Q.one n) (a : Iso Q Q) : Equiv.Perm (Fin n × Fin n) :=
  (pointPerm l a).prodCongr (pointPerm l a)

def unlabel (l : PointLabels Q.one n) (xy : Fin n × Fin n) : X × X :=
  ((l.outside.symm xy.1).1,(l.outside.symm xy.2).1)

def bitCoord : Kernel 2 1 ≃ Tower.Bit :=
  ⟨fun a => a 0,fun b _ => b,fun a => funext fun i => congrArg a (Subsingleton.elim (0 : Fin 1) i),fun _ => rfl⟩

def cellBits (l : PointLabels Q.one n) : Cochain Q (Kernel 2 1) ≃ (Fin n × Fin n → Tower.Bit) :=
  Cochain.cellsEquiv.trans (Equiv.arrowCongr (l.outside.prodCongr l.outside) bitCoord)

def shiftBits (l : PointLabels Q.one n) : SectionChanges Q (Kernel 2 1) ≃ (Fin n → Tower.Bit) :=
  (Relabel.shiftEquiv (Q := Q)).trans (Equiv.arrowCongr l.outside bitCoord)

def ShiftLaw (a : Iso Q Q) (h : Cochain Q (Kernel 2 1)) (t : SectionChanges Q (Kernel 2 1)) : Prop :=
  ∀ x y, h.eval (a x) (a y) - h.eval x y = t.1 (Q.mul x y) - t.1 x - t.1 y

def changeValue (l : PointLabels Q.one n) (t : SectionChanges Q (Kernel 2 1)) (xy : Fin n × Fin n) : Tower.Bit :=
  let w := unlabel l xy
  (t.1 (Q.mul w.1 w.2) - t.1 w.1 - t.1 w.2) 0

omit [DecidableEq X] in
private theorem unlabel_perm (l : PointLabels Q.one n) (a : Iso Q Q) (xy : Fin n × Fin n) :
    unlabel l (cellPerm l a xy) = (a (unlabel l xy).1,a (unlabel l xy).2) := by
  rcases xy with ⟨i,j⟩
  change ((l.outside.symm (l.outside _)).1,(l.outside.symm (l.outside _)).1) = _
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  rfl

private theorem cellBits_eq (l : PointLabels Q.one n) (h : Cochain Q (Kernel 2 1)) (xy : Fin n × Fin n) :
    cellBits l h xy = h.eval (unlabel l xy).1 (unlabel l xy).2 0 := rfl

private theorem affineCell (l : PointLabels Q.one n) (a : Iso Q Q) (t : SectionChanges Q (Kernel 2 1))
    (h : Cochain Q (Kernel 2 1)) : ShiftLaw a h t ↔
      ∀ xy, cellBits l h (cellPerm l a xy) = cellBits l h xy + changeValue l t xy := by
  constructor
  · intro hs xy
    rw [cellBits_eq,cellBits_eq,unlabel_perm]
    exact sub_eq_iff_eq_add'.mp (congrFun (hs (unlabel l xy).1 (unlabel l xy).2) 0)
  · intro hs x y
    by_cases hx : x = Q.one
    · subst x
      simp [a.map_one,t.2]
    by_cases hy : y = Q.one
    · subst y
      simp [a.map_one,t.2]
    let w := (l.outside ⟨x,hx⟩,l.outside ⟨y,hy⟩)
    have hw : unlabel l w = (x,y) := by
      exact Prod.ext (congrArg Subtype.val (l.outside.symm_apply_apply _))
        (congrArg Subtype.val (l.outside.symm_apply_apply _))
    have h₀ := hs w
    rw [cellBits_eq,cellBits_eq,unlabel_perm,changeValue,hw] at h₀
    exact bitCoord.injective (sub_eq_iff_eq_add'.mpr h₀)

def tKey (l : PointLabels Q.one n) (x : X) : Form n :=
  Form.ofKey (if hx : x = Q.one then none else some (l.outside ⟨x,hx⟩))

theorem read_tKey (l : PointLabels Q.one n) (t : SectionChanges Q (Kernel 2 1)) (x : X) :
    Form.eval (tKey l x) (shiftBits l t) = t.1 x 0 := by
  rw [tKey,Form.eval_variable]
  by_cases hx : x = Q.one
  · subst x
    simp [t.2]
  · have hv : shiftBits l t (l.outside ⟨x,hx⟩) = t.1 x 0 := by
      change t.1 (l.outside.symm (l.outside ⟨x,hx⟩)).1 0 = _
      rw [Equiv.symm_apply_apply]
    rw [dite_eq_right hx,Option.elim_some]
    exact hv

def changeRow (l : PointLabels Q.one n) (xy : Fin n × Fin n) : Form n :=
  let v := unlabel l xy
  Form.sum [tKey l (Q.mul v.1 v.2), tKey l v.1, tKey l v.2]

theorem changeRow_eval (l : PointLabels Q.one n) (t : SectionChanges Q (Kernel 2 1)) (xy : Fin n × Fin n) :
    Form.eval (changeRow l xy) (shiftBits l t) = changeValue l t xy := by
  unfold changeRow changeValue
  simp only [Form.eval_sum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,read_tKey]
  change _ = (t.1 (Q.mul (unlabel l xy).1 (unlabel l xy).2) 0 - t.1 (unlabel l xy).1 0) - t.1 (unlabel l xy).2 0
  rw [bit_sub,bit_sub,add_assoc]

def bitCycleRows (l : PointLabels Q.one n) (a : Iso Q Q)
    {k : Nat} (d : CycleData (Fin n × Fin n) k) : List (Form n) :=
  (List.finRange k).map (fun i => Form.sum ((orbitWord (cellPerm l a) (d.seed i) (d.period i)).map (changeRow l)))

theorem bitCycleRows_iff (l : PointLabels Q.one n) (a : Iso Q Q) (t : SectionChanges Q (Kernel 2 1))
    {k : Nat} (d : CycleData (Fin n × Fin n) k) :
    Satisfies (shiftBits l t) (bitCycleRows l a d) ↔
      ((List.finRange k).all (fun i => accumulate (cellPerm l a) (changeValue l t) (d.seed i) (d.period i) == 0)) = true := by
  have he (i : Fin k) : Form.eval (Form.sum ((orbitWord (cellPerm l a) (d.seed i) (d.period i)).map (changeRow l)))
      (shiftBits l t) = accumulate (cellPerm l a) (changeValue l t) (d.seed i) (d.period i) := by
    rw [Form.eval_sum,List.map_map]
    simp only [Function.comp_def,changeRow_eval,orbitWord_sum]
  simp only [Satisfies,bitCycleRows,List.all_eq_true,beq_iff_eq]
  constructor
  · intro h i hi
    rw [← he]
    exact h _ (List.mem_map.mpr ⟨i,hi,rfl⟩)
  · intro h v hv
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
    exact (he i).trans (h i hi)

variable [Fintype X]

theorem binaryNumberCycles_eq (l : PointLabels Q.one n) (a : Iso Q Q)
    {k : Nat} (d : CycleData (Fin n × Fin n) k) (hd : d.Valid (cellPerm l a)) :
    binaryNumberPacked l a (AddEquiv.refl (Kernel 2 1)) = 2 ^ k * PackedBinary.count n (bitCycleRows l a d) := by
  rw [binaryNumberPacked_eq,number_eq_card]
  let T := SectionChanges Q (Kernel 2 1)
  let fibers (t : T) := {h : Cochain Q (Kernel 2 1) // ShiftLaw a h t}
  have e : FixedOn a (AddEquiv.refl (Kernel 2 1)) ≃ Σ t : T, fibers t :=
    ⟨fun p => ⟨p.1.2,⟨p.1.1,p.2⟩⟩,fun p => ⟨(p.2.1,p.1),p.2.2⟩,fun _ => rfl,fun _ => rfl⟩
  have : Finite T := Finite.of_equiv _ (shiftBits l).symm
  have hf (t : T) : Finite (fibers t) := by
    have : Finite (Cochain Q (Kernel 2 1)) := Finite.of_equiv _ (cellBits l).symm
    infer_instance
  let _ := Fintype.ofFinite T
  rw [Nat.card_congr e,Nat.card_sigma]
  classical
  have hc (t : T) : Nat.card (fibers t) = 2 ^ k *
      (if Satisfies (shiftBits l t) (bitCycleRows l a d) then 1 else 0) := by
    let ev : fibers t ≃ AffineColor (cellPerm l a) (changeValue l t) :=
      (cellBits l).subtypeEquiv (affineCell l a t)
    rw [Nat.card_congr ev, affineCycle_card _ _ d hd]
    simp only [bitCycleRows_iff]
  simp_rw [hc]
  rw [← Finset.mul_sum, ← Finset.sum_filter]
  have he : (∑ t ∈ (Finset.univ.filter fun t : T => Satisfies (shiftBits l t) (bitCycleRows l a d)), (1 : Nat)) =
      Nat.card {t : T // Satisfies (shiftBits l t) (bitCycleRows l a d)} := by
    rw [Finset.sum_const_nat (fun _ _ => rfl), Nat.mul_one, Nat.card_eq_fintype_card, Fintype.card_subtype]
  let ev : {t : T // Satisfies (shiftBits l t) (bitCycleRows l a d)} ≃
      {v : Fin n → Tower.Bit // Satisfies v (bitCycleRows l a d)} :=
    (shiftBits l).subtypeEquiv (fun _ => Iff.rfl)
  rw [he,Nat.card_congr ev,satisfies_card]

end NilpotentLoops.FixedSystem
