module

public import NilpotentLoops.FixedBurnside
public import NilpotentLoops.TernaryEncoding
public import Mathlib.Data.Fintype.Inv

/-! Coordinate flags and the full groups used in the small Burnside sums. -/

@[expose] public section

namespace NilpotentLoops.FixedSystem

open scoped BigOperators

def coordinatePrefix (r d : Nat) : AddSubgroup (Kernel 2 r) where
  carrier := {v | ∀ j : Fin r, d ≤ j.val → v j = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro x y hx hy j hj
    change x j + y j = 0
    rw [hx j hj, hy j hj, add_zero]
  neg_mem' := by
    intro x hx j hj
    change -x j = 0
    rw [hx j hj, neg_zero]

instance coordinatePrefix.decideMem (r d : Nat) : DecidablePred (· ∈ coordinatePrefix r d) :=
  fun v => inferInstanceAs (Decidable (∀ j : Fin r, d ≤ j.val → v j = 0))

/-- Automorphisms preserving each designated coordinate subspace in both
directions. The top of a flag imposes no extra condition on the kernel. -/
def flagGroup (r : Nat) (ranks : List Nat) : Allowed (Kernel 2 r) where
  carrier := {g | ∀ i : Fin ranks.length, ∀ x : Kernel 2 r,
    (Multiplicative.toAdd g) x ∈ coordinatePrefix r (ranks.get i) ↔ x ∈ coordinatePrefix r (ranks.get i)}
  one_mem' := fun _ _ => Iff.rfl
  mul_mem' := by
    intro a b ha hb i x
    exact (ha i ((Multiplicative.toAdd b) x)).trans (hb i x)
  inv_mem' := by
    intro a ha i x
    have he := ha i ((Multiplicative.toAdd a).symm x)
    change (Multiplicative.toAdd a).symm x ∈ coordinatePrefix r _ ↔ _
    simpa only [AddEquiv.apply_symm_apply] using he.symm

instance flagGroup.decideMem (r : Nat) (s : List Nat) : DecidablePred (· ∈ flagGroup r s) :=
  fun b => inferInstanceAs (Decidable (∀ i : Fin s.length, ∀ x : Kernel 2 r,
    (Multiplicative.toAdd b) x ∈ coordinatePrefix r (s.get i) ↔ x ∈ coordinatePrefix r (s.get i)))

theorem digits_zero (p : Nat) [NeZero p] (r : Nat) :
    (digits p r (fun _ => 0)).val = 0 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp [digits, Fin.succFunEquiv, finProdFinEquiv, ih]

def binaryLabels (r : Nat) : PointLabels (0 : Kernel 2 r) (2 ^ r - 1) where
  equiv := (digits 2 r).trans (finCongr (by have := Nat.two_pow_pos r; omega))
  equiv_one := Fin.ext (digits_zero 2 r)

def ternaryLabels : PointLabels (0 : Kernel 3 1) 2 where
  equiv := ⟨(· 0), fun x _ => x, fun f => funext fun i =>
    congrArg f (Subsingleton.elim (0 : Fin 1) i), fun _ => rfl⟩
  equiv_one := rfl

def matrixHom {r : Nat} (v : Fin r → Kernel 2 r) : Kernel 2 r →+ Kernel 2 r where
  toFun x j := ∑ i, v i j * x i
  map_zero' := by ext j; simp
  map_add' := by intro x y; ext j; simp [mul_add, Finset.sum_add_distrib]

theorem matrixHom_column {r : Nat} (v : Fin r → Kernel 2 r) (i : Fin r) :
    matrixHom v (Pi.single i 1) = v i := by
  ext j
  simp [matrixHom, Pi.single_apply, mul_ite, Finset.sum_ite_eq']

def matrixBijective {r : Nat} (f : Kernel 2 r → Kernel 2 r) : Decidable (Function.Bijective f) :=
  decidable_of_iff
    ((∀ x y, f x = f y → x = y) ∧ (∀ y, ∃ x, f x = y))
    ⟨fun h => ⟨fun {_ _} he => h.1 _ _ he, h.2⟩, fun h => ⟨fun _ _ he => h.1 he, h.2⟩⟩

def matrixAut {r : Nat} (v : Fin r → Kernel 2 r) (h : Function.Bijective (matrixHom v)) :
    AddAut (Kernel 2 r) where
  toFun := matrixHom v
  invFun := Fintype.bijInv h
  left_inv := Fintype.leftInverse_bijInv h
  right_inv := Fintype.rightInverse_bijInv h
  map_add' := map_add (matrixHom v)

def candidate {r : Nat} (s : List Nat) (v : Fin r → Kernel 2 r) : Option (flagGroup r s) :=
  letI := matrixBijective (matrixHom v)
  if h : Function.Bijective (matrixHom v) then
    let b := Multiplicative.ofAdd (matrixAut v h)
    if hb : b ∈ flagGroup r s then some ⟨b,hb⟩ else none
  else none

def columnCode (r : Nat) : (Fin r → Kernel 2 r) ≃ Fin ((2 ^ r - 1 + 1) ^ r) :=
  (Equiv.arrowCongr (Equiv.refl (Fin r)) (binaryLabels r).equiv).trans (digits _ r)

def flagEnumeration (r : Nat) (ranks : List Nat) : Enumeration (flagGroup r ranks) := by
  let codes := (Enumeration.fin ((2 ^ r - 1 + 1) ^ r)).map (columnCode r).symm
  refine ⟨codes.values.filterMap (candidate ranks), ?_, ?_⟩
  · intro b
    let β := Multiplicative.toAdd b.val
    let cols := fun i : Fin r => β (Pi.single i 1)
    have he (x : Kernel 2 r) : matrixHom cols x = β x := by
      funext j
      exact (kernelLinear β x j).symm
    have hb : Function.Bijective (matrixHom cols) := by
      rw [funext he]
      exact β.bijective
    have heq : Multiplicative.ofAdd (matrixAut cols hb) = b.val := by
      apply AddEquiv.ext
      exact he
    apply List.mem_filterMap.mpr
    refine ⟨cols,codes.complete cols,?_⟩
    unfold candidate
    rw [dite_eq_left hb]
    dsimp only
    rw [dite_eq_left (heq.symm ▸ b.property)]
    exact congrArg some (Subtype.ext heq)
  · refine List.Nodup.filterMap ?_ codes.nodup
    intro v w b hv hw
    unfold candidate at hv hw
    split at hv <;> split at hw <;> simp_all
    have he := hv.trans hw.symm
    funext i
    have hm := congrArg (fun x : Multiplicative (AddAut (Kernel 2 r)) =>
      (Multiplicative.toAdd x) (Pi.single i 1)) he
    change matrixHom v (Pi.single i 1) = matrixHom w (Pi.single i 1) at hm
    simpa only [matrixHom_column] using hm

def ternaryEnumeration : Enumeration (⊤ : Allowed (Kernel 3 1)) :=
  let _ : DecidablePred (fun x => x ∈ (⊤ : Allowed (Kernel 3 1))) :=
    fun _ => isTrue (Subgroup.mem_top _)
  allowedEnumeration ternaryLabels _

variable {X : Type*} {Q : Loop X} [DecidableEq X] [Fintype X] {n : Nat}

def binaryCount (l : PointLabels Q.one n) (a : AutEnumeration Q) (r : Nat)
    (ranks : List Nat) : Nat :=
  average (flagGroup r ranks) (.ofAut a) (flagEnumeration r ranks) n
    (fun p b => number Affine.sparseBinary l p (Multiplicative.toAdd b.1))

theorem binaryCount_eq_card (l : PointLabels Q.one n) (a : AutEnumeration Q) (r : Nat)
    (ranks : List Nat) :
    binaryCount l a r ranks = Nat.card (Cochain.MarkedClasses (Q := Q) (flagGroup r ranks)) :=
  average_eq_card _ _ _ _ (by simpa using Fintype.card_congr l.equiv) _
    (fun _ _ => number_eq_card _ _ _ _)

def ternaryCount (l : PointLabels Q.one n) (a : AutEnumeration Q) : Nat :=
  average (⊤ : Allowed (Kernel 3 1)) (.ofAut a) ternaryEnumeration n
    (fun p b => number Affine.Ternary.encoding l p (Multiplicative.toAdd b.1))

theorem ternaryCount_eq_card (l : PointLabels Q.one n) (a : AutEnumeration Q) :
    ternaryCount l a = Nat.card (Cochain.MarkedClasses (Q := Q) (⊤ : Allowed (Kernel 3 1))) :=
  average_eq_card _ _ _ _ (by simpa using Fintype.card_congr l.equiv) _
    (fun _ _ => number_eq_card _ _ _ _)

def mixedCount (l : PointLabels Q.one n) (a : AutEnumeration Q) (r : Nat)
    (ranks : List Nat) : Nat :=
  let bs := (flagEnumeration r ranks).values
  let ts := ternaryEnumeration.values
  let numerator := (a.values.map fun p =>
    (bs.map (fun b => number Affine.sparseBinary l p (Multiplicative.toAdd b.1))).sum *
    (ts.map (fun b => number Affine.Ternary.encoding l p (Multiplicative.toAdd b.1))).sum).sum
  numerator / (a.values.length * bs.length * ts.length * (2 ^ r * 3) ^ n)

end NilpotentLoops.FixedSystem
