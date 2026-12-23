module

public import NilpotentLoops.ThreeMarkCensus
public import NilpotentLoops.RelabelWeights
public import NilpotentLoops.ChartBatches

/-! Aggregate the central-three count using the certified weights. -/

@[expose] public section

namespace NilpotentLoops.RoundFour

open Loop CatalogData FixedSystem

attribute [local irreducible] checkCharts lowerWeights weightCochain ternaryCount
attribute [local irreducible] relabelTail Relabel.enum liftLabels eightTerm order8C4 order8V4
attribute [local irreducible] order8C4Exact order8V4Exact Cochain.fullCenterIsKernel

set_option maxHeartbeats 400000
set_option maxRecDepth 12000

theorem sum_filter_weights {X : Type} (l : List X) (test : X → Bool) (f : X → Nat) :
    ((l.filter test).map f).sum = (l.map fun x => if test x then f x else 0).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    cases h : test x <;> simp [h,ih]

variable {X : Type} {Q : Loop X} [DecidableEq X] [Fintype X]

def exactTerms (q : PointLabels Q.one 3) (ws : RelabelWeights Q) (xs : List (Cochain Q BinaryKernel)) :
    List Nat := xs.map (fun h => if h.fullCenterIsKernel then weightCochain q ws h else 0)

theorem exactTerms_append (q : PointLabels Q.one 3) (ws : RelabelWeights Q)
    (ls rs : List (Cochain Q BinaryKernel)) :
    exactTerms q ws (ls ++ rs) = exactTerms q ws ls ++ exactTerms q ws rs := by
  unfold exactTerms
  rw [List.map_append]

theorem term_from_lower_weights (q : PointLabels Q.one 3) (h : Cochain Q BinaryKernel)
    (hc : h.fullCenterIsKernel = true)
    (charts : ∀ r ∈ Relabel.enum q (PointLabels.zmod 1), checkCharts (relabelTail q r)) :
    weightCochain q (lowerWeights q) h = Nat.card (Cochain.MarkedClasses (Q := h.extension) ThreeAllowed) := by
  have hf := (Cochain.fullCenterIsKernel_iff h).mp hc
  let char (f : Iso h.extension h.extension) := Cochain.preserves_full_kernel f hf hf
  let l : PointLabels h.extension.one 7 := liftLabels q
  let e := AutEnumeration.extension q (PointLabels.zmod 1) h char
  have hm : weightCochain q (lowerWeights q) h = ternaryCount (Q := h.extension) l e :=
    weightCochain_eq q h char charts
  exact hm.trans (ternaryCount_eq_card (Q := h.extension) l e)

theorem eightC4_subtotal
    (charts : ∀ r ∈ Relabel.enum (Q := cyc 4) (PointLabels.zmod 3) (PointLabels.zmod 1),
      checkCharts (relabelTail (PointLabels.zmod 3) r)) :
    (order8C4Exact.attach.map (fun h => eightTerm (.inl (.inl h)))).sum =
    (exactTerms (PointLabels.zmod 3) (lowerWeights (Q := cyc 4) (PointLabels.zmod 3)) order8C4).sum := by
  let q := PointLabels.zmod 3
  have he : (order8C4Exact.attach.map (fun h => eightTerm (.inl (.inl h)))) =
      (order8C4Exact.attach.map (fun h => weightCochain q (lowerWeights q) h.1)) := by
    apply List.map_congr_left
    intro h _
    have hf := (Cochain.fullCenterIsKernel_iff h.1).mpr (order8_full_c4 h)
    exact (eightTerm_eq_card (.inl (.inl h))).trans (term_from_lower_weights (Q := cyc 4) q h.1 hf charts).symm
  rw [he, List.attach_map_val]
  unfold order8C4Exact
  exact sum_filter_weights _ _ _

theorem eightV4_subtotal
    (charts : ∀ r ∈ Relabel.enum (Q := klein) PointLabels.v4 (PointLabels.zmod 1),
      checkCharts (relabelTail PointLabels.v4 r)) :
    (order8V4Exact.attach.map (fun h => eightTerm (.inl (.inr h)))).sum =
    (exactTerms PointLabels.v4 (lowerWeights (Q := klein) PointLabels.v4) order8V4).sum := by
  let q := PointLabels.v4
  have he : (order8V4Exact.attach.map (fun h => eightTerm (.inl (.inr h)))) =
      (order8V4Exact.attach.map (fun h => weightCochain q (lowerWeights q) h.1)) := by
    apply List.map_congr_left
    intro h _
    have hf := (Cochain.fullCenterIsKernel_iff h.1).mpr (order8_full_v4 h)
    exact (eightTerm_eq_card (.inl (.inr h))).trans (term_from_lower_weights (Q := klein) q h.1 hf charts).symm
  rw [he, List.attach_map_val]
  unfold order8V4Exact
  exact sum_filter_weights _ _ _

end NilpotentLoops.RoundFour
