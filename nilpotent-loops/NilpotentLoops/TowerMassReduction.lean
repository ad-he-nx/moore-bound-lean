module

public import NilpotentLoops.TowerIdentityContribution
public import NilpotentLoops.TowerSplitCertificate

/-! Reduce the tower mass to one lower relabeling at a time. The scalar
and the base equations are shared by all upper shifts in a slice. -/

@[expose] public section

namespace NilpotentLoops.Tower

open FixedSystem

variable {X : Type} {Q : Loop X} [DecidableEq X] [Fintype X] {n m : Nat}

def upperMass (l : PointLabels Q.one n) (p : PointLabels (Q.one,(0 : Bit)) m)
    (r : Relabel.All Q Bit) : Nat :=
  ((shifts p).values.map fun s => fixedCount l p (Relabeling.partsEquiv.symm (r,s))).sum

theorem upperMass_eq_zero (l : PointLabels Q.one n) (p : PointLabels (Q.one,(0 : Bit)) m)
    (r : Relabel.All Q Bit) (h : countAvoiding (n*n) (lowerRows l r) (centerEvents l) = 0) :
    upperMass l p r = 0 := by
  rw [lowerFixedCount_eq_card] at h
  have hfin : Finite (Lower Q) := by
    let _ : Finite (Cochain Q Bit) := cochain_finite
    infer_instance
  have h0 : IsEmpty (MulAction.fixedBy (Lower Q) r) := (Nat.card_eq_zero.mp h).resolve_right
    (fun hf => hf.not_finite inferInstance)
  apply List.sum_eq_zero_iff_forall_eq_nat.mpr
  intro t ht
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp ht
  rw [fixedCount_eq_card]
  have : IsEmpty (MulAction.fixedBy (Data Q) (Relabeling.partsEquiv.symm (r,s))) := by
    constructor
    intro f
    exact h0.false ⟨f.1.1,Subtype.ext ((lower_push_eq_iff _ _).mpr ((fixed_iff _ _).mp f.2).1)⟩
  exact Nat.card_eq_zero.mpr (Or.inl inferInstance)

theorem upperMass_eq_identity (l : PointLabels Q.one n) (p : PointLabels (Q.one,(0 : Bit)) m)
    (z : X) (hz : Q.Central z) (hnz : z ≠ Q.one) :
    upperMass l p (1 : Relabel.All Q Bit) = Nat.card (BitHom Q) * Nat.card (Data Q) :=
  identity_mass l p z hz hnz

theorem count_eq_upperMass (l : PointLabels Q.one n) (p : PointLabels (Q.one,(0 : Bit)) m) :
    count l p = ((lowerLabels l).values.map (upperMass l p)).sum /
      ((lowerLabels l).values.length * (shifts p).values.length) := by
  rw [count]
  simp only [List.map_map,Function.comp_def]
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro r _
  have hs (s : UpperShifts Q) :
      (fun x => (shiftTable p s.val)[p.equiv x]) = s.val := by
    funext x
    simp [shiftTable]
  simp only [hs, countAvoiding_prune_eq]
  by_cases h : countAvoiding (n*n) (lowerRows l r) (centerEvents l) = 0
  · rw [ite_eq_left h,upperMass_eq_zero l p r h]
  · rw [ite_eq_right h,upperMass, ← List.sum_map_mul_left]
    rfl

def reducedMass (l : PointLabels Q.one n) (p : PointLabels (Q.one,(0 : Bit)) m)
    (r : Relabel.All Q Bit) (reps : List (UpperShifts Q)) : Nat :=
  let proj := upperProjection p r
  let events := pruneEvents (n*n) (centerEvents l)
  let low := lowerRows l r
  2 ^ proj.1 * (reps.map (fun t =>
    countAvoiding (n*n) (low ++ consistencyRows l t.val proj.2) events)).sum

theorem reducedMass_eq (l : PointLabels Q.one n) (p : PointLabels (Q.one,(0 : Bit)) m)
    (r : Relabel.All Q Bit) (c : ShiftSplit r) :
    upperMass l p r = 2 ^ c.redundant * reducedMass l p r
      ((List.finRange (2 ^ c.retained)).map c.representative) := by
  unfold upperMass
  rw [← compressedUpperMass_eq l p r c]
  unfold compressedUpperMass reducedMass
  congr 1
  simp only [List.map_map,Function.comp_def,countAvoiding_prune_eq]
  rw [← List.sum_map_mul_left]
  rfl

end NilpotentLoops.Tower

namespace NilpotentLoops.Tower

open FixedSystem

variable {X : Type} {Q : Loop X}

def liftLower (c : Relabel.All Q Bit) : Relabeling Q := ⟨c,fun _ => 0,rfl⟩

def transportUpper (c : Relabel.All Q Bit) : UpperShifts Q ≃ UpperShifts Q where
  toFun s := ⟨fun x => s.1 ((c⁻¹).apply x), by
    change s.1 ((c⁻¹).apply (Q.one,0)) = 0
    rw [Relabel.apply_one]
    exact s.2⟩
  invFun s := ⟨fun x => s.1 (c.apply x),by
    change s.1 (c.apply (Q.one,0)) = 0
    rw [Relabel.apply_one]
    exact s.2⟩
  left_inv s := by
    apply Subtype.ext
    funext x
    change s.1 ((c⁻¹).apply (c.apply x)) = _
    rw [Relabel.inv_apply_cancel]
  right_inv s := by
    apply Subtype.ext
    funext x
    change s.1 (c.apply ((c⁻¹).apply x)) = _
    rw [← Relabel.mul_apply,mul_inv_cancel,Relabel.one_apply]

theorem lower_intertwine (c a : Relabel.All Q Bit) (s : UpperShifts Q) :
    Relabeling.partsEquiv.symm (c * a * c⁻¹,transportUpper c s) * liftLower c =
      liftLower c * Relabeling.partsEquiv.symm (a,s) := by
  apply Relabeling.apply_injective
  funext z
  simp only [Relabeling.mul_apply]
  change ((c * a * c⁻¹).apply (c.apply z.1), z.2 + 0 + s.1 ((c⁻¹).apply (c.apply z.1))) =
    (c.apply (a.apply z.1), z.2 + s.1 z.1 + 0)
  rw [Relabel.mul_apply,Relabel.inv_apply_cancel,Relabel.mul_apply,add_zero,add_zero]

variable [Fintype X] [DecidableEq X] {n m : Nat}

theorem upperMass_conj (l : PointLabels Q.one n) (p : PointLabels (Q.one,(0 : Bit)) m)
    (c a : Relabel.All Q Bit) : upperMass l p (c * a * c⁻¹) = upperMass l p a := by
  have : Finite (Data Q) := data_finite
  let e := shifts p
  let f (r : Relabel.All Q Bit) (s : UpperShifts Q) : Type :=
    ↥(MulAction.fixedBy (Data Q) (Relabeling.partsEquiv.symm (r,s)))
  unfold upperMass
  simp only [fixedCount_eq_card]
  change (e.values.map (fun s => Nat.card (f (c * a * c⁻¹) s))).sum = (e.values.map (fun s => Nat.card (f a s))).sum
  rw [← e.sigma_card (f (c * a * c⁻¹)),← e.sigma_card (f a)]
  symm
  apply Nat.card_congr
  exact Equiv.sigmaCongr (transportUpper c) (fun s => fixedByEquivOfIntertwine (lower_intertwine c a s))

end NilpotentLoops.Tower
