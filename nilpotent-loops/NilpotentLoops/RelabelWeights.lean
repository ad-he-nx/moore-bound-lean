module

public import NilpotentLoops.CycleCharts
public import NilpotentLoops.RoundFourEval

/-! Weight all possible automorphisms of the lower extension once. Each
actual cochain selects the weights of the relabelings that fix it. -/

@[expose] public section

namespace NilpotentLoops.FixedSystem

abbrev BinaryKernel := ZMod 2

variable {X : Type} {Q : Loop X} [Fintype X] [DecidableEq X]

def liftLabels (q : PointLabels Q.one 3) : PointLabels (Q.one, (0 : BinaryKernel)) 7 :=
  q.prod (PointLabels.zmod 1) rfl

def relabelTail (q : PointLabels Q.one 3) (r : Relabel.All Q BinaryKernel) : TailFunction :=
  let l := liftLabels q
  fun i => l.outside ⟨r.apply (l.outside.symm i).1, fun he => (l.outside.symm i).2
    (r.perm.injective (he.trans r.apply_one.symm))⟩

omit [Fintype X] [DecidableEq X] in
theorem tailPerm_cast (q : PointLabels Q.one 3) (r : Relabel.All Q BinaryKernel)
    {h : Cochain Q BinaryKernel} (hh : r.push h = h) :
    (tailPerm (liftLabels q) (Cochain.castTarget hh (r.pushIso h))).toFun = relabelTail q r := by
  funext i
  unfold tailPerm relabelTail
  apply congrArg (liftLabels q).outside
  apply Subtype.ext
  exact Cochain.cast_pushIso_apply r hh _

abbrev RelabelWeights (Q : Loop X) := List (Relabel.All Q BinaryKernel × Nat)

def lowerWeights (q : PointLabels Q.one 3) : RelabelWeights Q :=
  (Relabel.enum q (PointLabels.zmod 1)).map fun r => (r,tailWeight (relabelTail q r))

def weightCochain (q : PointLabels Q.one 3) (ws : RelabelWeights Q)
    (h : Cochain Q BinaryKernel) : Nat :=
  let enc := Cochain.code q (PointLabels.zmod 1).equiv
  let selected := ws.filterMap fun (r,w) => if enc (r.push h) = enc h then some w else none
  selected.sum / (selected.length * 2)

attribute [local irreducible] checkCharts tailWeight ternaryCount tailPerm liftLabels relabelTail Relabel.enum in
set_option maxHeartbeats 350000 in
theorem weightCochain_eq (q : PointLabels Q.one 3) (h : Cochain Q BinaryKernel)
    (hc : ∀ f : Iso h.extension h.extension, ∀ z,
      (f z).1 = Q.one ↔ z.1 = Q.one)
    (charts : ∀ r ∈ Relabel.enum q (PointLabels.zmod 1), checkCharts (relabelTail q r)) :
    weightCochain q (lowerWeights q) h =
      ternaryCount (liftLabels q) (AutEnumeration.extension q (PointLabels.zmod 1) h hc) := by
  let es := AutEnumeration.extension q (PointLabels.zmod 1) h hc
  let enc := Cochain.code q (PointLabels.zmod 1).equiv
  have hchart (a : Iso h.extension h.extension) (ha : a ∈ es.values) :
      checkCharts (tailPerm (liftLabels q) a) := by
    change a ∈ Cochain.automorphismList q (PointLabels.zmod 1) h at ha
    unfold Cochain.automorphismList at ha
    obtain ⟨r,hr,he⟩ := List.mem_filterMap.mp ha
    split at he
    · rename_i hh
      have ha' := Option.some.inj he
      rw [← ha']
      have hfun := tailPerm_cast q r (enc.injective hh)
      exact Eq.mpr (congrArg checkCharts hfun) (charts r hr)
    · have hn : (none : Option (Iso h.extension h.extension)) ≠ some a := by simp
      exact (hn he).elim
  let l : PointLabels h.extension.one 7 := liftLabels q
  have hb : ternaryWeighted (Q := h.extension) l es = ternaryCount (Q := h.extension) l es :=
    ternaryWeighted_eq (Q := h.extension) l es hchart
  refine Eq.trans (b := ternaryWeighted (Q := h.extension) l es) ?_ hb
  have he : es.values.map (fun a => tailWeight (tailPerm (liftLabels q) a)) =
      (lowerWeights q).filterMap (fun (r,w) => if enc (r.push h) = enc h then some w else none) := by
    change (Cochain.automorphismList q (PointLabels.zmod 1) h).map _ = _
    simp only [Cochain.automorphismList, lowerWeights, List.map_filterMap, List.filterMap_map]
    apply congrArg (fun k => (Relabel.enum q (PointLabels.zmod 1)).filterMap k)
    funext r
    change (if hh : enc (r.push h) = enc h then some (Cochain.castTarget (enc.injective hh) (r.pushIso h))
      else none).map (fun a => tailWeight (tailPerm (liftLabels q) a)) = _
    split
    · rename_i hh
      simp only [Option.map_some, Function.comp_apply, hh, ite_true]
      apply congrArg some
      exact congrArg tailWeight (tailPerm_cast q r (enc.injective hh))
    · rename_i hh
      simp [hh]
  have hl := congrArg List.length he
  rw [List.length_map] at hl
  unfold weightCochain ternaryWeighted ternaryAverageWeighted
  change _ = (es.values.map (fun a => tailWeight (tailPerm (liftLabels q) a))).sum / _
  rw [he, hl]

end NilpotentLoops.FixedSystem
