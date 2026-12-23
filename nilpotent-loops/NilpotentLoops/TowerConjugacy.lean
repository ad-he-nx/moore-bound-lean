module

public import NilpotentLoops.TowerCount

/-! Conjugating by a pure upper section change translates the upper shift
by the sum of that change and its pullback along the lower permutation. -/

@[expose] public section

namespace NilpotentLoops.Tower

open FixedSystem

variable {X : Type} {Q : Loop X}

abbrev UpperShifts (Q : Loop X) := SectionChanges (referenceLaw Q) Bit

def pureUpper (s : UpperShifts Q) : Relabeling Q := ⟨1,s.1,s.2⟩

def twistUpper (r : Relabeling Q) (s : UpperShifts Q) : Relabeling Q :=
  ⟨r.lower,fun x => r.upper x + s.1 x + s.1 (r.lower.apply x),by
    rw [r.lower.apply_one,r.upper_one]
    have he : s.1 (Q.one,0) = 0 := s.2
    rw [he,zero_add,zero_add]⟩

theorem twistUpper_mul (r : Relabeling Q) (s : UpperShifts Q) :
    twistUpper r s * pureUpper s = pureUpper s * r := by
  apply Relabeling.apply_injective
  funext z
  rcases z with ⟨x,v⟩
  simp only [Relabeling.mul_apply]
  change (r.lower.apply ((1 : Relabel.All Q Bit).apply x),
    v + s.1 x + (r.upper ((1 : Relabel.All Q Bit).apply x) +
      s.1 ((1 : Relabel.All Q Bit).apply x) + s.1 (r.lower.apply ((1 : Relabel.All Q Bit).apply x)))) =
    ((1 : Relabel.All Q Bit).apply (r.lower.apply x), v + r.upper x + s.1 (r.lower.apply x))
  rw [Relabel.one_apply,Relabel.one_apply]
  refine Prod.ext rfl ?_
  change v + s.1 x + (r.upper x + s.1 x + s.1 (r.lower.apply x)) = _
  calc
    v + s.1 x + (r.upper x + s.1 x + s.1 (r.lower.apply x)) =
        v + r.upper x + (s.1 x + s.1 x) + s.1 (r.lower.apply x) := by abel
    _ = _ := by rw [bit_add_self,add_zero]

/-- Intertwining relabelings have bijective fixed-point sets. -/
def fixedByEquivOfIntertwine {G S : Type} [Group G] [MulAction G S] {r r' s : G}
    (he : r' * s = s * r) : MulAction.fixedBy S r ≃ MulAction.fixedBy S r' where
  toFun x := ⟨s • x.1,by
    change r' • (s • x.1) = s • x.1
    rw [← mul_smul,he,mul_smul,x.2]⟩
  invFun x := ⟨s⁻¹ • x.1,by
    have hc : r * s⁻¹ = s⁻¹ * r' := by
      calc
        r * s⁻¹ = s⁻¹ * ((s * r) * s⁻¹) := by rw [← mul_assoc (s⁻¹),inv_mul_cancel_left]
        _ = s⁻¹ * r' := by rw [← he,mul_inv_cancel_right]
    change r • (s⁻¹ • x.1) = s⁻¹ • x.1
    rw [← mul_smul,hc,mul_smul,x.2]⟩
  left_inv x := Subtype.ext (inv_smul_smul _ _)
  right_inv x := Subtype.ext (smul_inv_smul _ _)

variable [Fintype X] [DecidableEq X] {n m : Nat}

theorem fixedCount_twistUpper (l : PointLabels Q.one n) (p : PointLabels (Q.one,(0 : Bit)) m)
    (r : Relabeling Q) (s : UpperShifts Q) :
    fixedCount l p (twistUpper r s) = fixedCount l p r := by
  rw [fixedCount_eq_card,fixedCount_eq_card]
  exact (Nat.card_congr (fixedByEquivOfIntertwine (S := Data Q) (twistUpper_mul r s))).symm

/-- A split of the upper shifts keeps one value per cycle and parametrizes
all other shifts by conjugacy. Its inverse is only used for the mass proof. -/
structure ShiftSplit (r : Relabel.All Q Bit) where
  retained : Nat
  redundant : Nat
  shifts : Fin (2 ^ retained) × Fin (2 ^ redundant) ≃ UpperShifts Q
  representative : Fin (2 ^ retained) → UpperShifts Q
  conjugator : Fin (2 ^ redundant) → UpperShifts Q
  eq_twist : ∀ i j,
    Relabeling.partsEquiv.symm (r,shifts (i,j)) =
      twistUpper (Relabeling.partsEquiv.symm (r,representative i)) (conjugator j)

def compressedUpperMass (l : PointLabels Q.one n) (p : PointLabels (Q.one,(0 : Bit)) m)
    (r : Relabel.All Q Bit) (c : ShiftSplit r) : Nat :=
  2 ^ c.redundant * ((List.finRange (2 ^ c.retained)).map fun i =>
    fixedCount l p (Relabeling.partsEquiv.symm (r,c.representative i))).sum

theorem compressedUpperMass_eq (l : PointLabels Q.one n) (p : PointLabels (Q.one,(0 : Bit)) m)
    (r : Relabel.All Q Bit) (c : ShiftSplit r) :
    compressedUpperMass l p r c = ((shifts p).values.map fun s =>
      fixedCount l p (Relabeling.partsEquiv.symm (r,s))).sum := by
  have : Finite (Data Q) := data_finite
  let f (s : UpperShifts Q) := Nat.card (MulAction.fixedBy (Data Q) (Relabeling.partsEquiv.symm (r,s)))
  let e := (Enumeration.fin (2 ^ c.retained)).prod (Enumeration.fin (2 ^ c.redundant))
  have hm := ((e.map c.shifts).sigma_card (fun s => MulAction.fixedBy (Data Q)
    (Relabeling.partsEquiv.symm (r,s)))).symm.trans
    ((shifts p).sigma_card (fun s => MulAction.fixedBy (Data Q)
      (Relabeling.partsEquiv.symm (r,s))))
  simp only [Enumeration.map, List.map_map, Function.comp_def] at hm
  change (e.values.map fun ij => f (c.shifts ij)).sum = ((shifts p).values.map f).sum at hm
  have he : (fun ij : Fin (2 ^ c.retained) × Fin (2 ^ c.redundant) => f (c.shifts ij)) =
      fun ij => fixedCount l p (Relabeling.partsEquiv.symm (r,c.representative ij.1)) := by
    funext ij
    change Nat.card (MulAction.fixedBy (Data Q) (Relabeling.partsEquiv.symm (r,c.shifts ij))) = _
    rw [← fixedCount_eq_card l p, ← Prod.eta ij, c.eq_twist, fixedCount_twistUpper]
  rw [he] at hm
  unfold compressedUpperMass
  have he' (a b : Nat) (g : Fin a → Nat) :
      (((List.finRange a).product (List.finRange b)).map (fun z => g z.1)).sum =
        b * ((List.finRange a).map g).sum := by
    generalize (List.finRange a) = as
    induction as with
    | nil => simp [List.product]
    | cons i is ih =>
      change (List.map (fun z => g z.1) ((List.finRange b).map (fun j => (i,j)) ++
        is.product (List.finRange b))).sum = _
      rw [List.map_append, List.sum_append, ih, List.map_map]
      simp [Function.comp_def, Nat.mul_add]
  change (((List.finRange _).product (List.finRange _)).map _).sum = _ at hm
  rw [he' (2 ^ c.retained) (2 ^ c.redundant)
    (fun i => fixedCount l p (Relabeling.partsEquiv.symm (r,c.representative i)))] at hm
  simpa only [f,fixedCount_eq_card] using hm

end NilpotentLoops.Tower
