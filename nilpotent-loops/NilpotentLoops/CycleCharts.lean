module

public import NilpotentLoops.TernaryWeights

/-! The chart list is computed by following a point until it returns to its
seed. The validity check is independent of the chart-construction algorithm. -/

@[expose] public section

namespace NilpotentLoops.FixedSystem

variable {X : Type}

def iteratePoint (p : X → X) (x : X) : Nat → X
  | 0 => x
  | n+1 => p (iteratePoint p x n)

theorem iteratePoint_eq (p : Equiv.Perm X) (x : X) (n : Nat) :
    iteratePoint p x n = (p ^ n) x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iteratePoint, ih, pow_succ', Equiv.Perm.mul_apply]

variable [DecidableEq X]

def walk (p : X → X) (root : X) : Nat → X → List X
  | 0, _ => []
  | n+1, x => x :: if p x = root then [] else walk p root n (p x)

def cycleLists (p : X → X) (xs : List X) : List (List X) :=
  (xs.foldl (fun (seen,cs) x => if seen.contains x then (seen,cs) else
    let c := walk p x xs.length x
    (c ++ seen,c :: cs)) ([],[])).2

def dataOfCycleLists [Inhabited X] (cs : List (List X)) (hn : cs.length ≠ 0) : CycleData X cs.length :=
  letI := NeZero.mk hn
  let block := fun x => Fin.ofNat cs.length (cs.findIdx (·.contains x))
  ⟨block,fun i => (cs.get i).head!,fun i => (cs.get i).length,fun x => (cs.get (block x)).idxOf x⟩

def proposedChart [Inhabited X] (p : X → X) (xs : List X) : Option (Σ n, CycleData X n) :=
  let cs := cycleLists p xs
  if hn : cs.length = 0 then none else some ⟨cs.length,dataOfCycleLists cs hn⟩

def CycleData.Check {n : Nat} (p : X → X) (d : CycleData X n) : Prop :=
  (∀ i, d.block (d.seed i) = i) ∧
  (∀ i, d.distance (d.seed i) = 0) ∧
  (∀ x, iteratePoint p (d.seed (d.block x)) (d.distance x) = x) ∧
  (∀ i, iteratePoint p (d.seed i) (d.period i) = d.seed i) ∧
  (∀ x, d.block (p x) = d.block x) ∧
  (∀ x, d.distance (p x) = d.distance x + 1 ∨
    (d.distance (p x) = 0 ∧ d.distance x + 1 = d.period (d.block x)))

instance CycleData.decCheck [Fintype X] {n : Nat} (p : X → X) (d : CycleData X n) :
    Decidable (d.Check p) := by unfold CycleData.Check; infer_instance

omit [DecidableEq X] in
theorem CycleData.check_valid {n : Nat} {p : Equiv.Perm X} {d : CycleData X n}
    (h : d.Check p) : d.Valid p := by
  rcases h with ⟨ha,hb,hc,hd,he,hf⟩
  simp only [iteratePoint_eq p] at hc hd
  exact ⟨ha,hb,hc,hd,he,hf⟩

abbrev TailFunction := Fin 7 → Fin 7

def pairFunction (p : TailFunction) (x : Fin 7 × Fin 7) : Fin 7 × Fin 7 := (p x.1,p x.2)

def singles := List.finRange 7
def pairs := singles.product singles

def chartChecks [Fintype X] [Inhabited X] (p : X → X) (xs : List X) : Bool :=
  match proposedChart p xs with
  | some d => decide (d.2.Check p)
  | none => false

def checkCharts (p : TailFunction) : Prop :=
  (chartChecks p singles && chartChecks (pairFunction p) pairs) = true

instance decCheckCharts (p : TailFunction) : Decidable (checkCharts p) :=
  instDecidableEqBool _ _

def tailWeight (p : TailFunction) : Nat :=
  match proposedChart p singles, proposedChart (pairFunction p) pairs with
  | some d, some d' => twoWeights d.2 d'.2
  | _, _ => 0

/-- The computed chart only contributes through an independently checked certificate. -/
theorem tailWeight_spec (p : Equiv.Perm (Fin 7)) (h : checkCharts p) :
    ∃ (n m : Nat) (d : CycleData (Fin 7) n) (d' : CycleData (Fin 7 × Fin 7) m),
      d.Valid p ∧ d'.Valid (p.prodCongr p) ∧ tailWeight p = twoWeights d d' := by
  unfold checkCharts chartChecks at h
  unfold tailWeight
  cases hd : proposedChart p singles with
  | none => simp [hd] at h
  | some d =>
    cases hd' : proposedChart (pairFunction p) pairs with
    | none => simp [hd,hd'] at h
    | some d' =>
      simp only [hd,hd',Bool.and_eq_true,decide_eq_true_eq] at h ⊢
      exact ⟨d.1,d'.1,d.2,d'.2,d.2.check_valid h.1,d'.2.check_valid h.2,rfl⟩

variable [Fintype X] {Q : Loop X}

def ternaryWeighted (l : PointLabels Q.one 7) (e : AutEnumeration Q) : Nat :=
  ternaryAverageWeighted e.values (fun a => tailWeight (tailPerm l a))

attribute [local irreducible] proposedChart checkCharts tailWeight ternaryCount in
set_option maxHeartbeats 350000 in
theorem ternaryWeighted_eq (l : PointLabels Q.one 7) (e : AutEnumeration Q)
    (h : ∀ a ∈ e.values, checkCharts (tailPerm l a)) :
    ternaryWeighted l e = ternaryCount l e := by
  unfold ternaryWeighted
  symm
  apply ternaryCount_eq_weighted
  intro a ha
  exact tailWeight_spec (tailPerm l a) (h a ha)

end NilpotentLoops.FixedSystem
