module

public import NilpotentLoops.CycleCharts
public import NilpotentLoops.EightAutomorphismsFast

/-! Check the chart and weight of each finite permutation independently of
where the permutation was obtained. -/

@[expose] public section

namespace NilpotentLoops.FixedSystem

abbrev TailCode := Vector (Fin 7) 7

def checkedWeight (p : TailCode) (n : Nat) : Prop := checkCharts (fun i => p[i]) ∧ tailWeight (fun i => p[i]) = n

instance decCheckedWeight (p : TailCode) (n : Nat) : Decidable (checkedWeight p n) :=
  @instDecidableAnd _ _ (decCheckCharts (fun i => p[i])) (inferInstanceAs (Decidable (tailWeight (fun i => p[i]) = n)))

attribute [local irreducible] checkCharts tailWeight ternaryCount

set_option maxRecDepth 18000
set_option maxHeartbeats 600000

structure WeightCert (points : List TailCode) (weights : List Nat) : Prop where
  charts : ∀ c ∈ points, checkCharts (fun i => c[i])
  values : points.map (fun p => tailWeight (fun i => p[i])) = weights

theorem WeightCert.nil : WeightCert [] [] := ⟨by simp,rfl⟩

theorem WeightCert.cons {p : TailCode} {n : Nat} {ps : List TailCode} {ns : List Nat}
    (h : checkedWeight p n) (hs : WeightCert ps ns) : WeightCert (p :: ps) (n :: ns) := by
  refine ⟨?_,?_⟩
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h.1
    · exact hs.charts c hc
  · exact congrArg₂ List.cons h.2 hs.values

theorem checkedWeight_code (p : TailFunction) : (fun i => (Vector.ofFn p)[i]) = p := by
  funext i
  simp

variable {X : Type} {Q : Loop X} [Fintype X] [DecidableEq X]

def autTailCodes (l : PointLabels Q.one 7) (es : List (Iso Q Q)) : List TailCode :=
  es.map (fun a => Vector.ofFn (tailPerm l a))

theorem ternaryCount_of_cert (l : PointLabels Q.one 7) (a : AutEnumeration Q)
    (ps : List TailCode) (ws : List Nat) (hc : autTailCodes l a.values = ps)
    (cert : WeightCert ps ws) : ternaryCount l a = ws.sum / (ws.length * 2) := by
  have hg (e : Iso Q Q) (he : e ∈ a.values) : checkCharts (tailPerm l e) := by
    have hn : Vector.ofFn (tailPerm l e) ∈ ps := hc ▸ List.mem_map_of_mem he
    have hv := cert.charts _ hn
    exact Eq.mp (congrArg checkCharts (checkedWeight_code (tailPerm l e))) hv
  rw [← ternaryWeighted_eq l a hg]
  have hv := cert.values
  rw [← hc] at hv
  unfold autTailCodes at hv
  simp only [List.map_map, Function.comp_def, checkedWeight_code] at hv
  unfold ternaryWeighted ternaryAverageWeighted
  rw [hv]
  exact congrArg (fun n => ws.sum / (n * 2)) (by
    simpa only [List.length_map] using congrArg List.length hv)

def splitFlagCodes (cs : List (Fin 512)) : List (flagGroup 3 []) :=
  cs.filterMap fun c => matrixCandidateFast [] ((columnCode 3).symm c)

theorem splitFlagCodes_eq (cs : List (Fin 512)) : splitFlagCodes cs =
    cs.filterMap (fun c => candidate [] ((columnCode 3).symm c)) := by
  unfold splitFlagCodes
  apply congrArg (fun f => cs.filterMap f)
  funext c
  unfold matrixCandidateFast candidate
  by_cases h : Function.Bijective (matrixHom ((columnCode 3).symm c))
  · rw [dite_eq_left h, dite_eq_left ((matrix_bijective_iff _).mp h)]
  · rw [dite_eq_right h, dite_eq_right (mt (matrix_bijective_iff _).mpr h)]

theorem flag_values_eq (r : Nat) (s : List Nat) : (flagEnumeration r s).values =
    (((List.finRange ((2 ^ r - 1 + 1) ^ r)).map (columnCode r).symm).filterMap (candidate s)) := rfl

theorem splitFlagCodes_all : splitFlagCodes (List.finRange 512) = (flagEnumeration 3 []).values := by
  rw [splitFlagCodes_eq, flag_values_eq, List.filterMap_map]
  rfl

def v8Labels : PointLabels v8.one 7 :=
  ⟨((finProdFinEquiv.prodCongr (Equiv.refl (Fin 2))).trans finProdFinEquiv), rfl⟩

def v8CodeBlock (cs : List (Fin 512)) : List TailCode :=
  autTailCodes v8Labels ((splitFlagCodes cs).map vectorEightAutEquiv)

theorem v8CodeBlock_append (as bs : List (Fin 512)) :
    v8CodeBlock (as ++ bs) = v8CodeBlock as ++ v8CodeBlock bs := by
  simp only [v8CodeBlock, autTailCodes, splitFlagCodes, List.filterMap_append,List.map_append]

theorem v8CodeBlock_all : v8CodeBlock (List.finRange 512) =
    autTailCodes v8Labels (vectorEightAut (flagEnumeration 3 [])).values := by
  rw [v8CodeBlock, splitFlagCodes_all]
  rfl

end NilpotentLoops.FixedSystem
