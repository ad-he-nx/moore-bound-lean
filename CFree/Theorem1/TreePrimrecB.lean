module
-- Adapted from Qiyuan (Alex) Gu’s CFree for Lean 4.35.0. See NOTICE.md and licenses/Apache-2.0.txt.

public import CFree.Theorem1.TreePrimrecA
public import CFree.Theorem1.TreeTables

@[expose] public section


/-!
# Primitive recursiveness of the checks in `TreeTables`
-/

namespace CFree

open SimpleGraph

set_option maxHeartbeats 4000000

section ComputableTree

/-! #### 3.4 Concrete row tables, iterated `Δ`, stability, validity, and profile isomorphism -/

lemma primrec_splitL : Primrec₂ splitL :=
  (primrec_list_filter (Primrec.list_range.comp (primrec_finGraph_n.comp Primrec.fst))
    (Primrec.beq.comp ((Primrec.list_getD 3).comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
      (Primrec.const 0)).to₂).to₂

lemma primrec_splitS : Primrec₂ splitS :=
  (primrec_list_filter (Primrec.list_range.comp (primrec_finGraph_n.comp Primrec.fst))
    (Primrec.beq.comp ((Primrec.list_getD 3).comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
      (Primrec.const 1)).to₂).to₂

lemma primrec_splitR : Primrec₂ splitR :=
  (primrec_list_filter (Primrec.list_range.comp (primrec_finGraph_n.comp Primrec.fst))
    (Primrec.beq.comp ((Primrec.list_getD 3).comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
      (Primrec.const 2)).to₂).to₂

lemma primrec_splitLS : Primrec₂ splitLS :=
  (primrec_list_filter (Primrec.list_range.comp (primrec_finGraph_n.comp Primrec.fst))
    (Primrec.or.comp
      (Primrec.beq.comp ((Primrec.list_getD 3).comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
        (Primrec.const 0))
      (Primrec.beq.comp ((Primrec.list_getD 3).comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
        (Primrec.const 1))).to₂).to₂

lemma primrec_isRootMapB :
    Primrec (fun p : ((FinGraph × List ℕ) × FinGraph) × List ℕ =>
      isRootMapB p.1.1.1 p.1.1.2 p.1.2 p.2) := by
  dsimp only [isRootMapB]
  let P := ((FinGraph × List ℕ) × FinGraph) × List ℕ
  have hF : Primrec (fun p : P => p.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hcol : Primrec (fun p : P => p.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hG : Primrec (fun p : P => p.1.2) := Primrec.snd.comp Primrec.fst
  have hr : Primrec (fun p : P => p.2) := Primrec.snd
  have hS : Primrec (fun p : P => splitS p.1.1.1 p.1.1.2) := primrec_splitS.comp hF hcol
  have h1 : Primrec (fun p : P => p.2.length == (splitS p.1.1.1 p.1.1.2).length) :=
    Primrec.beq.comp (Primrec.list_length.comp hr) (Primrec.list_length.comp hS)
  have h2 : Primrec (fun p : P => isNodupNatB p.2) := primrec_isNodupNatB.comp hr
  have h3 : Primrec (fun p : P => p.2.all (fun v => decide (v < p.1.2.n))) := by
    refine primrec_list_all hr ?_
    apply primrec₂_of_uncurry; try dsimp only
    exact (Primrec.nat_lt.comp Primrec.snd (primrec_finGraph_n.comp (hG.comp Primrec.fst))).decide
  have h4 : Primrec (fun p : P =>
      (splitS p.1.1.1 p.1.1.2).all fun u => (splitS p.1.1.1 p.1.1.2).all fun v =>
        !adjB p.1.1.1 u v ||
          adjB p.1.2 (evalTuple (splitS p.1.1.1 p.1.1.2) p.2 u)
                     (evalTuple (splitS p.1.1.1 p.1.1.2) p.2 v)) := by
    refine primrec_list_all hS ?_
    apply primrec₂_of_uncurry; try dsimp only
    refine primrec_list_all (hS.comp Primrec.fst) ?_
    apply primrec₂_of_uncurry; try dsimp only
    have hbase : Primrec (fun q : (P × ℕ) × ℕ => q.1.1) := Primrec.fst.comp Primrec.fst
    have hu : Primrec (fun q : (P × ℕ) × ℕ => q.1.2) := Primrec.snd.comp Primrec.fst
    have hv : Primrec (fun q : (P × ℕ) × ℕ => q.2) := Primrec.snd
    refine Primrec.or.comp ?_ ?_
    · exact Primrec.not.comp (primrec_adjB.comp (Primrec.pair (Primrec.pair (hF.comp hbase) hu) hv))
    · exact primrec_adjB.comp
        (Primrec.pair
          (Primrec.pair (hG.comp hbase)
            (primrec_evalTuple.comp (Primrec.pair (Primrec.pair (hS.comp hbase) (hr.comp hbase)) hu)))
          (primrec_evalTuple.comp (Primrec.pair (Primrec.pair (hS.comp hbase) (hr.comp hbase)) hv)))
  exact Primrec.and.comp (Primrec.and.comp (Primrec.and.comp h1 h2) h3) h4

lemma primrec_isPExtB :
    Primrec (fun p : (((FinGraph × List ℕ) × FinGraph) × List ℕ) × List ℕ =>
      isPExtB p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2) := by
  dsimp only [isPExtB]
  let P := (((FinGraph × List ℕ) × FinGraph) × List ℕ) × List ℕ
  have hF : Primrec (fun p : P => p.1.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have hcol : Primrec (fun p : P => p.1.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have hG : Primrec (fun p : P => p.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hr : Primrec (fun p : P => p.1.2) := Primrec.snd.comp Primrec.fst
  have hf : Primrec (fun p : P => p.2) := Primrec.snd
  have hS : Primrec (fun p : P => splitS p.1.1.1.1 p.1.1.1.2) := primrec_splitS.comp hF hcol
  have hLS : Primrec (fun p : P => splitLS p.1.1.1.1 p.1.1.1.2) := primrec_splitLS.comp hF hcol
  have h1 : Primrec (fun p : P => p.2.length == (splitLS p.1.1.1.1 p.1.1.1.2).length) :=
    Primrec.beq.comp (Primrec.list_length.comp hf) (Primrec.list_length.comp hLS)
  have h2 : Primrec (fun p : P => isNodupNatB p.2) := primrec_isNodupNatB.comp hf
  have h3 : Primrec (fun p : P => p.2.all (fun v => decide (v < p.1.1.2.n))) := by
    refine primrec_list_all hf ?_
    apply primrec₂_of_uncurry; try dsimp only
    exact (Primrec.nat_lt.comp Primrec.snd (primrec_finGraph_n.comp (hG.comp Primrec.fst))).decide
  have h4 : Primrec (fun p : P => (splitS p.1.1.1.1 p.1.1.1.2).all fun u =>
      evalTuple (splitLS p.1.1.1.1 p.1.1.1.2) p.2 u == evalTuple (splitS p.1.1.1.1 p.1.1.1.2) p.1.2 u) := by
    refine primrec_list_all hS ?_
    apply primrec₂_of_uncurry; try dsimp only
    exact Primrec.beq.comp
      ((primrec_evalTuple.comp (Primrec.pair (Primrec.pair (hLS.comp Primrec.fst) (hf.comp Primrec.fst))
        Primrec.snd)).of_eq fun _ => rfl)
      ((primrec_evalTuple.comp (Primrec.pair (Primrec.pair (hS.comp Primrec.fst) (hr.comp Primrec.fst))
        Primrec.snd)).of_eq fun _ => rfl)
  have h5 : Primrec (fun p : P =>
      (splitLS p.1.1.1.1 p.1.1.1.2).all fun u => (splitLS p.1.1.1.1 p.1.1.1.2).all fun v =>
        !adjB p.1.1.1.1 u v ||
          adjB p.1.1.2 (evalTuple (splitLS p.1.1.1.1 p.1.1.1.2) p.2 u)
                       (evalTuple (splitLS p.1.1.1.1 p.1.1.1.2) p.2 v)) := by
    refine primrec_list_all hLS ?_
    apply primrec₂_of_uncurry; try dsimp only
    refine primrec_list_all (hLS.comp Primrec.fst) ?_
    apply primrec₂_of_uncurry; try dsimp only
    have hbase : Primrec (fun q : (P × ℕ) × ℕ => q.1.1) := Primrec.fst.comp Primrec.fst
    have hu : Primrec (fun q : (P × ℕ) × ℕ => q.1.2) := Primrec.snd.comp Primrec.fst
    have hv : Primrec (fun q : (P × ℕ) × ℕ => q.2) := Primrec.snd
    refine Primrec.or.comp ?_ ?_
    · exact Primrec.not.comp ((primrec_adjB.comp
        (Primrec.pair (Primrec.pair (hF.comp hbase) hu) hv)).of_eq fun _ => rfl)
    · exact (primrec_adjB.comp
        (Primrec.pair
          (Primrec.pair (hG.comp hbase)
            (primrec_evalTuple.comp (Primrec.pair (Primrec.pair (hLS.comp hbase) (hf.comp hbase)) hu)))
          (primrec_evalTuple.comp (Primrec.pair (Primrec.pair (hLS.comp hbase) (hf.comp hbase)) hv)))).of_eq
        fun _ => rfl
  exact Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp h1 h2) h3) h4) h5

lemma primrec_pExtEdgeB :
    Primrec (fun p : (FinGraph × List ℕ) × List ℕ => pExtEdgeB p.1.1 p.1.2 p.2) :=
  Primrec.list_map (primrec_splitL.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst))
    (primrec_evalTuple.comp
      (Primrec.pair
        (Primrec.pair
          (primrec_splitLS.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
            (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
          (Primrec.snd.comp Primrec.fst))
        Primrec.snd)).to₂

lemma primrec_hyperedgesB :
    Primrec (fun p : ((FinGraph × List ℕ) × FinGraph) × List ℕ =>
      hyperedgesB p.1.1.1 p.1.1.2 p.1.2 p.2) := by
  let P := ((FinGraph × List ℕ) × FinGraph) × List ℕ
  have hF : Primrec (fun p : P => p.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hcol : Primrec (fun p : P => p.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hG : Primrec (fun p : P => p.1.2) := Primrec.snd.comp Primrec.fst
  have hLS : Primrec (fun p : P => splitLS p.1.1.1 p.1.1.2) := primrec_splitLS.comp hF hcol
  have hall : Primrec (fun p : P => allTuples (List.range p.1.2.n) (splitLS p.1.1.1 p.1.1.2).length) :=
    primrec_allTuples.comp (Primrec.list_range.comp (primrec_finGraph_n.comp hG))
      (Primrec.list_length.comp hLS)
  have hfilt : Primrec (fun p : P =>
      (allTuples (List.range p.1.2.n) (splitLS p.1.1.1 p.1.1.2).length).filter
        (isPExtB p.1.1.1 p.1.1.2 p.1.2 p.2)) :=
    primrec_list_filter hall primrec_isPExtB.to₂
  exact Primrec.list_map hfilt
    (primrec_pExtEdgeB.comp (Primrec.pair (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)).to₂

lemma primrec_isTransversalB :
    Primrec (fun p : (List (List ℕ) × List ℕ) × List ℕ => isTransversalB p.1.1 p.1.2 p.2) :=
  Primrec.and.comp
    (primrec_disjListB.comp Primrec.snd (Primrec.snd.comp Primrec.fst))
    (primrec_list_all (Primrec.fst.comp Primrec.fst)
      (primrec_hitsListB.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂)

lemma primrec_isMinTransversalB :
    Primrec (fun p : ((List (List ℕ) × List ℕ) × ℕ) × List ℕ =>
      isMinTransversalB p.1.1.1 p.1.1.2 p.1.2 p.2) := by
  let P := ((List (List ℕ) × List ℕ) × ℕ) × List ℕ
  have hE : Primrec (fun p : P => p.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hr : Primrec (fun p : P => p.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hrc : Primrec (fun p : P => p.1.2) := Primrec.snd.comp Primrec.fst
  have hA : Primrec (fun p : P => p.2) := Primrec.snd
  have h1 : Primrec (fun p : P => decide (p.2.length ≤ p.1.2)) :=
    (Primrec.nat_le.comp (Primrec.list_length.comp hA) hrc).decide
  have h2 : Primrec (fun p : P => isTransversalB p.1.1.1 p.1.1.2 p.2) :=
    primrec_isTransversalB.comp (Primrec.pair (Primrec.pair hE hr) hA)
  have h3 : Primrec (fun p : P =>
      p.2.all fun v => !isTransversalB p.1.1.1 p.1.1.2 (p.2.filter fun x => !(x == v))) := by
    refine primrec_list_all hA ?_
    apply primrec₂_of_uncurry; try dsimp only
    have hfilt : Primrec (fun q : P × ℕ => q.1.2.filter fun x => !(x == q.2)) :=
      primrec_list_filter (hA.comp Primrec.fst)
        (Primrec.not.comp (Primrec.beq.comp Primrec.snd (Primrec.snd.comp Primrec.fst))).to₂
    exact Primrec.not.comp (primrec_isTransversalB.comp
      (Primrec.pair (Primrec.pair (hE.comp Primrec.fst) (hr.comp Primrec.fst)) hfilt))
  exact Primrec.and.comp (Primrec.and.comp h1 h2) h3

lemma primrec_rowTableB :
    Primrec (fun p : ((FinGraph × List ℕ) × FinGraph) × List ℕ =>
      rowTableB p.1.1.1 p.1.1.2 p.1.2 p.2) := by
  let P := ((FinGraph × List ℕ) × FinGraph) × List ℕ
  have hF : Primrec (fun p : P => p.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hcol : Primrec (fun p : P => p.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hG : Primrec (fun p : P => p.1.2) := Primrec.snd.comp Primrec.fst
  have hr : Primrec (fun p : P => p.2) := Primrec.snd
  have hE : Primrec (fun p : P => hyperedgesB p.1.1.1 p.1.1.2 p.1.2 p.2) := primrec_hyperedgesB
  have hrc : Primrec (fun p : P => (splitR p.1.1.1 p.1.1.2).length) :=
    Primrec.list_length.comp (primrec_splitR.comp hF hcol)
  refine primrec_list_filter (primrec_allSublists.comp (Primrec.list_range.comp (primrec_finGraph_n.comp hG))) ?_
  apply primrec₂_of_uncurry; try dsimp only
  exact primrec_isMinTransversalB.comp
    (Primrec.pair (Primrec.pair (Primrec.pair (hE.comp Primrec.fst) (hr.comp Primrec.fst))
      (hrc.comp Primrec.fst)) Primrec.snd)

lemma primrec_deltaStepB :
    Primrec (fun p : (List FinGraph × FinGraph) × List ℕ => deltaStepB p.1.1 p.1.2 p.2) := by
  let P := (List FinGraph × FinGraph) × List ℕ
  have hC : Primrec (fun p : P => p.1.1) := Primrec.fst.comp Primrec.fst
  have hG : Primrec (fun p : P => p.1.2) := Primrec.snd.comp Primrec.fst
  have hX : Primrec (fun p : P => p.2) := Primrec.snd
  refine primrec_list_filter (Primrec.list_range.comp (primrec_finGraph_n.comp hG)) ?_
  apply primrec₂_of_uncurry; try dsimp only
  refine Primrec.or.comp (primrec_memNatB.comp Primrec.snd (hX.comp Primrec.fst)) ?_
  refine primrec_list_any (primrec_allSplitsB.comp (hC.comp Primrec.fst)) ?_
  apply primrec₂_of_uncurry; try dsimp only
  have hC1 : Primrec (fun q : (P × ℕ) × (ℕ × List ℕ) => q.1.1.1.1) :=
    hC.comp (Primrec.fst.comp Primrec.fst)
  have hG1 : Primrec (fun q : (P × ℕ) × (ℕ × List ℕ) => q.1.1.1.2) :=
    hG.comp (Primrec.fst.comp Primrec.fst)
  have hX1 : Primrec (fun q : (P × ℕ) × (ℕ × List ℕ) => q.1.1.2) :=
    hX.comp (Primrec.fst.comp Primrec.fst)
  have hv1 : Primrec (fun q : (P × ℕ) × (ℕ × List ℕ) => q.1.2) := Primrec.snd.comp Primrec.fst
  have hs1 : Primrec (fun q : (P × ℕ) × (ℕ × List ℕ) => q.2) := Primrec.snd
  have hF1 : Primrec (fun q : (P × ℕ) × (ℕ × List ℕ) => q.1.1.1.1.getD q.2.1 emptyFinGraph) :=
    (Primrec.list_getD emptyFinGraph).comp hC1 (Primrec.fst.comp hs1)
  have hcol1 : Primrec (fun q : (P × ℕ) × (ℕ × List ℕ) => q.2.2) := Primrec.snd.comp hs1
  have htups : Primrec (fun q : (P × ℕ) × (ℕ × List ℕ) =>
      allTuples q.1.1.2 (splitS (q.1.1.1.1.getD q.2.1 emptyFinGraph) q.2.2).length) :=
    primrec_allTuples.comp hX1 (Primrec.list_length.comp (primrec_splitS.comp hF1 hcol1))
  refine primrec_list_any htups ?_
  apply primrec₂_of_uncurry; try dsimp only
  let Q := ((P × ℕ) × (ℕ × List ℕ)) × List ℕ
  have hF2 : Primrec (fun q : Q => q.1.1.1.1.1.getD q.1.2.1 emptyFinGraph) := hF1.comp Primrec.fst
  have hcol2 : Primrec (fun q : Q => q.1.2.2) := hcol1.comp Primrec.fst
  have hG2 : Primrec (fun q : Q => q.1.1.1.1.2) := hG1.comp Primrec.fst
  have hv2 : Primrec (fun q : Q => q.1.1.2) := hv1.comp Primrec.fst
  have hr2 : Primrec (fun q : Q => q.2) := Primrec.snd
  have hrm := primrec_isRootMapB.comp (Primrec.pair (Primrec.pair (Primrec.pair hF2 hcol2) hG2) hr2)
  have htab := primrec_rowTableB.comp (Primrec.pair (Primrec.pair (Primrec.pair hF2 hcol2) hG2) hr2)
  have hany : Primrec (fun q : Q => (rowTableB (q.1.1.1.1.1.getD q.1.2.1 emptyFinGraph) q.1.2.2 q.1.1.1.1.2 q.2).any (memNatB q.1.1.2)) :=
    primrec_list_any htab (primrec_memNatB.comp (hv2.comp Primrec.fst) Primrec.snd).to₂
  exact Primrec.and.comp hrm hany

lemma primrec_iterDeltaB :
    Primrec (fun p : ((List FinGraph × FinGraph) × ℕ) × ℕ => iterDeltaB p.1.1.1 p.1.1.2 p.1.2 p.2) := by
  have h : ∀ C G n i, iterDeltaB C G n i =
      Nat.rec (motive := fun _ => List ℕ) (List.range n) (fun _ ih => deltaStepB C G ih) i := by
    intro C G n i; induction i with
    | zero => rfl
    | succ i ih => dsimp only [iterDeltaB]; rw [ih]
  have hp : Primrec (fun p : ((List FinGraph × FinGraph) × ℕ) × ℕ =>
      Nat.rec (motive := fun _ => List ℕ) (List.range p.1.2) (fun _ ih => deltaStepB p.1.1.1 p.1.1.2 ih) p.2) :=
    Primrec.nat_rec' Primrec.snd (Primrec.list_range.comp (Primrec.snd.comp Primrec.fst))
      (primrec_deltaStepB.comp (Primrec.pair (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.snd.comp Primrec.snd))).to₂
  exact hp.of_eq fun p => (h p.1.1.1 p.1.1.2 p.1.2 p.2).symm

lemma primrec_isExtOfB : Primrec₂ isExtOfB := by
  have h1 : Primrec (fun p : FinGraph × FinGraph => decide (p.1.n ≤ p.2.n)) :=
    (Primrec.nat_le.comp (primrec_finGraph_n.comp Primrec.fst)
      (primrec_finGraph_n.comp Primrec.snd)).decide
  have h2 : Primrec (fun p : FinGraph × FinGraph =>
      (List.range p.1.n).all fun u => (List.range p.1.n).all fun v => adjB p.2 u v == adjB p.1 u v) := by
    refine primrec_list_all (Primrec.list_range.comp (primrec_finGraph_n.comp Primrec.fst)) ?_
    apply primrec₂_of_uncurry; try dsimp only
    refine primrec_list_all (Primrec.list_range.comp
      (primrec_finGraph_n.comp (Primrec.fst.comp Primrec.fst))) ?_
    apply primrec₂_of_uncurry; try dsimp only
    exact Primrec.beq.comp
      (primrec_adjB.comp (Primrec.pair (Primrec.pair (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.snd.comp Primrec.fst)) Primrec.snd))
      (primrec_adjB.comp (Primrec.pair (Primrec.pair (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.snd.comp Primrec.fst)) Primrec.snd))
  exact (Primrec.and.comp h1 h2).to₂

lemma primrec_rowStableCheckOneB :
    Primrec (fun p : (((FinGraph × List ℕ) × List ℕ) × List (List ℕ)) × FinGraph =>
      rowStableCheckOneB p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2) := by
  dsimp only [rowStableCheckOneB]
  let P := (((FinGraph × List ℕ) × List ℕ) × List (List ℕ)) × FinGraph
  have hF : Primrec (fun p : P => p.1.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have hcol : Primrec (fun p : P => p.1.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have hr : Primrec (fun p : P => p.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have htab : Primrec (fun p : P => p.1.2) := Primrec.snd.comp Primrec.fst
  have hH : Primrec (fun p : P => p.2) := Primrec.snd
  have hE : Primrec (fun p : P => hyperedgesB p.1.1.1.1 p.1.1.1.2 p.2 p.1.1.2) :=
    (primrec_hyperedgesB.comp (Primrec.pair (Primrec.pair (Primrec.pair hF hcol) hH) hr)).of_eq
      fun _ => rfl
  refine primrec_list_all htab ?_
  apply primrec₂_of_uncurry; try dsimp only
  exact (primrec_isTransversalB.comp
    (Primrec.pair (Primrec.pair (hE.comp Primrec.fst) (hr.comp Primrec.fst)) Primrec.snd)).of_eq
    fun _ => rfl

lemma primrec_rowStableCheckMB :
    Primrec (fun p : (((List FinGraph × FinGraph) × (ℕ × List ℕ)) × List ℕ) × ℕ =>
      rowStableCheckMB p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2) := by
  dsimp only [rowStableCheckMB]
  let P := (((List FinGraph × FinGraph) × (ℕ × List ℕ)) × List ℕ) × ℕ
  have hC : Primrec (fun p : P => p.1.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have hG : Primrec (fun p : P => p.1.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have hs : Primrec (fun p : P => p.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hr : Primrec (fun p : P => p.1.2) := Primrec.snd.comp Primrec.fst
  have hm : Primrec (fun p : P => p.2) := Primrec.snd
  have hF : Primrec (fun p : P => p.1.1.1.1.getD p.1.1.2.1 emptyFinGraph) :=
    (Primrec.list_getD emptyFinGraph).comp hC (Primrec.fst.comp hs)
  have hcol : Primrec (fun p : P => p.1.1.2.2) := Primrec.snd.comp hs
  have htab : Primrec (fun p : P => rowTableB (p.1.1.1.1.getD p.1.1.2.1 emptyFinGraph) p.1.1.2.2 p.1.1.1.2 p.1.2) :=
    (primrec_rowTableB.comp (Primrec.pair (Primrec.pair (Primrec.pair hF hcol) hG) hr)).of_eq
      fun _ => rfl
  have hGm : Primrec (fun p : P => p.1.1.1.2.n + p.2) :=
    Primrec.nat_add.comp (primrec_finGraph_n.comp hG) hm
  refine primrec_list_all (primrec_allFinGraphsEq.comp hGm) ?_
  apply primrec₂_of_uncurry; try dsimp only
  refine Primrec.or.comp ?_ ?_
  · exact Primrec.not.comp (Primrec.and.comp
      (primrec_isExtOfB.comp (hG.comp Primrec.fst) Primrec.snd)
      (primrec_avoidsFinB.comp (hC.comp Primrec.fst) Primrec.snd))
  · exact (primrec_rowStableCheckOneB.comp
      (Primrec.pair
        (Primrec.pair
          (Primrec.pair (Primrec.pair (hF.comp Primrec.fst) (hcol.comp Primrec.fst))
            (hr.comp Primrec.fst))
          (htab.comp Primrec.fst))
        Primrec.snd)).of_eq fun _ => rfl

lemma primrec_rowStableBoundedB :
    Primrec (fun p : ((List FinGraph × FinGraph) × (ℕ × List ℕ)) × List ℕ =>
      rowStableBoundedB p.1.1.1 p.1.1.2 p.1.2 p.2) :=
  primrec_list_all
    (Primrec.list_range.comp (Primrec.succ.comp (primrec_maxVerts.comp
      (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))))
    primrec_rowStableCheckMB.to₂

lemma primrec_recordedRowsStableB :
    Primrec (fun p : ((List FinGraph × ℕ) × ℕ) × FinGraph =>
      recordedRowsStableB p.1.1.1 p.1.1.2 p.1.2 p.2) := by
  let P := ((List FinGraph × ℕ) × ℕ) × FinGraph
  have hC : Primrec (fun p : P => p.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hn : Primrec (fun p : P => p.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hd : Primrec (fun p : P => p.1.2) := Primrec.snd.comp Primrec.fst
  have hG : Primrec (fun p : P => p.2) := Primrec.snd
  refine primrec_list_all (Primrec.list_range.comp hd) ?_
  apply primrec₂_of_uncurry; try dsimp only
  have hC1 : Primrec (fun q : P × ℕ => q.1.1.1.1) := hC.comp Primrec.fst
  have hn1 : Primrec (fun q : P × ℕ => q.1.1.1.2) := hn.comp Primrec.fst
  have hG1 : Primrec (fun q : P × ℕ => q.1.2) := hG.comp Primrec.fst
  have hi1 : Primrec (fun q : P × ℕ => q.2) := Primrec.snd
  have hXi1 : Primrec (fun q : P × ℕ => iterDeltaB q.1.1.1.1 q.1.2 q.1.1.1.2 q.2) :=
    primrec_iterDeltaB.comp (Primrec.pair (Primrec.pair (Primrec.pair hC1 hG1) hn1) hi1)
  refine primrec_list_all (primrec_allSplitsB.comp hC1) ?_
  apply primrec₂_of_uncurry; try dsimp only
  let P2 := (P × ℕ) × (ℕ × List ℕ)
  have hC2 : Primrec (fun q : P2 => q.1.1.1.1.1) := hC1.comp Primrec.fst
  have hG2 : Primrec (fun q : P2 => q.1.1.2) := hG1.comp Primrec.fst
  have hXi2 : Primrec (fun q : P2 => iterDeltaB q.1.1.1.1.1 q.1.1.2 q.1.1.1.1.2 q.1.2) :=
    hXi1.comp Primrec.fst
  have hs2 : Primrec (fun q : P2 => q.2) := Primrec.snd
  have hF2 : Primrec (fun q : P2 => q.1.1.1.1.1.getD q.2.1 emptyFinGraph) :=
    (Primrec.list_getD emptyFinGraph).comp hC2 (Primrec.fst.comp hs2)
  have hcol2 : Primrec (fun q : P2 => q.2.2) := Primrec.snd.comp hs2
  have htups : Primrec (fun q : P2 =>
      allTuples (iterDeltaB q.1.1.1.1.1 q.1.1.2 q.1.1.1.1.2 q.1.2)
        (splitS (q.1.1.1.1.1.getD q.2.1 emptyFinGraph) q.2.2).length) :=
    primrec_allTuples.comp hXi2 (Primrec.list_length.comp (primrec_splitS.comp hF2 hcol2))
  refine primrec_list_all htups ?_
  apply primrec₂_of_uncurry; try dsimp only
  let P3 := P2 × List ℕ
  have hC3 : Primrec (fun q : P3 => q.1.1.1.1.1.1) := hC2.comp Primrec.fst
  have hG3 : Primrec (fun q : P3 => q.1.1.1.2) := hG2.comp Primrec.fst
  have hs3 : Primrec (fun q : P3 => q.1.2) := hs2.comp Primrec.fst
  have hF3 : Primrec (fun q : P3 => q.1.1.1.1.1.1.getD q.1.2.1 emptyFinGraph) := hF2.comp Primrec.fst
  have hcol3 : Primrec (fun q : P3 => q.1.2.2) := hcol2.comp Primrec.fst
  have hr3 : Primrec (fun q : P3 => q.2) := Primrec.snd
  exact Primrec.or.comp
    (Primrec.not.comp (primrec_isRootMapB.comp (Primrec.pair (Primrec.pair (Primrec.pair hF3 hcol3) hG3) hr3)))
    (primrec_rowStableBoundedB.comp (Primrec.pair (Primrec.pair (Primrec.pair hC3 hG3) hs3) hr3))

lemma primrec_isValidWitnessB :
    Primrec (fun p : ((List FinGraph × ℕ) × ℕ) × FinGraph =>
      isValidWitnessB p.1.1.1 p.1.1.2 p.1.2 p.2) := by
  let P := ((List FinGraph × ℕ) × ℕ) × FinGraph
  have hC : Primrec (fun p : P => p.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hn : Primrec (fun p : P => p.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hd : Primrec (fun p : P => p.1.2) := Primrec.snd.comp Primrec.fst
  have hW : Primrec (fun p : P => p.2) := Primrec.snd
  have h1 : Primrec (fun p : P => decide (p.1.1.2 ≤ p.2.n)) :=
    (Primrec.nat_le.comp hn (primrec_finGraph_n.comp hW)).decide
  have h2 : Primrec (fun p : P => decide (p.2.n ≤ MBound p.1.1.1 p.1.1.2 p.1.2)) :=
    (Primrec.nat_le.comp (primrec_finGraph_n.comp hW)
      (primrec_MBound.comp (Primrec.pair (Primrec.pair hC hn) hd))).decide
  have h3 : Primrec (fun p : P => avoidsFinB p.1.1.1 p.2) := primrec_avoidsFinB.comp hC hW
  have h4 : Primrec (fun p : P => recordedRowsStableB p.1.1.1 p.1.1.2 p.1.2 p.2) :=
    primrec_recordedRowsStableB
  exact Primrec.and.comp (Primrec.and.comp (Primrec.and.comp h1 h2) h3) h4

lemma primrec_mapEvalB :
    Primrec (fun p : (List ℕ × List ℕ) × List ℕ => mapEvalB p.1.1 p.1.2 p.2) :=
  Primrec.list_map Primrec.snd
    (primrec_evalTuple.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd)).to₂

lemma primrec_tableHitB :
    Primrec (fun p : ((List ℕ × List ℕ) × List ℕ) × List (List ℕ) =>
      tableHitB p.1.1.1 p.1.1.2 p.1.2 p.2) := by
  dsimp only [tableHitB]
  have hAmap : Primrec (fun p : ((List ℕ × List ℕ) × List ℕ) × List (List ℕ) =>
      mapEvalB p.1.1.1 p.1.1.2 p.1.2) := primrec_mapEvalB.comp Primrec.fst
  refine primrec_list_any Primrec.snd ?_
  apply primrec₂_of_uncurry; try dsimp only
  exact primrec_sameSetB.comp (hAmap.comp Primrec.fst) Primrec.snd

lemma primrec_tableMatchDirB :
    Primrec (fun p : ((List ℕ × List ℕ) × List (List ℕ)) × List (List ℕ) =>
      tableMatchDirB p.1.1.1 p.1.1.2 p.1.2 p.2) := by
  dsimp only [tableMatchDirB]
  refine primrec_list_all (Primrec.snd.comp Primrec.fst) ?_
  apply primrec₂_of_uncurry; try dsimp only
  exact primrec_tableHitB.comp
    (Primrec.pair (Primrec.pair (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
      (Primrec.snd.comp Primrec.fst))

lemma primrec_tableHitRevB :
    Primrec (fun p : ((List ℕ × List ℕ) × List ℕ) × List (List ℕ) =>
      tableHitRevB p.1.1.1 p.1.1.2 p.1.2 p.2) := by
  dsimp only [tableHitRevB]
  refine primrec_list_any Primrec.snd ?_
  apply primrec₂_of_uncurry; try dsimp only
  exact primrec_sameSetB.comp
    (primrec_mapEvalB.comp (Primrec.pair (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd))
    (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))

lemma primrec_tableMatchRevB :
    Primrec (fun p : ((List ℕ × List ℕ) × List (List ℕ)) × List (List ℕ) =>
      tableMatchRevB p.1.1.1 p.1.1.2 p.1.2 p.2) := by
  dsimp only [tableMatchRevB]
  refine primrec_list_all Primrec.snd ?_
  apply primrec₂_of_uncurry; try dsimp only
  exact primrec_tableHitRevB.comp
    (Primrec.pair (Primrec.pair (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
      (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))

lemma primrec_isoRowOkB :
    Primrec (fun p : (((FinGraph × List ℕ) × (FinGraph × FinGraph)) × (List ℕ × List ℕ)) × List ℕ =>
      isoRowOkB p.1.1.1.1 p.1.1.1.2 p.1.1.2.1 p.1.1.2.2 p.1.2.1 p.1.2.2 p.2) := by
  dsimp only [isoRowOkB]
  let P := (((FinGraph × List ℕ) × (FinGraph × FinGraph)) × (List ℕ × List ℕ)) × List ℕ
  have hFc : Primrec (fun p : P => p.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hW₁ : Primrec (fun p : P => p.1.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have hW₂ : Primrec (fun p : P => p.1.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have hXφ : Primrec (fun p : P => p.1.2) := Primrec.snd.comp Primrec.fst
  have hr : Primrec (fun p : P => p.2) := Primrec.snd
  have hrm := primrec_isRootMapB.comp (Primrec.pair (Primrec.pair hFc hW₁) hr)
  have ht₁ := primrec_rowTableB.comp (Primrec.pair (Primrec.pair hFc hW₁) hr)
  have hrmap := primrec_mapEvalB.comp (Primrec.pair hXφ hr)
  have ht₂ := primrec_rowTableB.comp (Primrec.pair (Primrec.pair hFc hW₂) hrmap)
  have hdir1 := primrec_tableMatchDirB.comp (Primrec.pair (Primrec.pair hXφ ht₁) ht₂)
  have hdir2 := primrec_tableMatchRevB.comp (Primrec.pair (Primrec.pair hXφ ht₁) ht₂)
  exact Primrec.or.comp (Primrec.not.comp hrm) (Primrec.and.comp hdir1 hdir2)

lemma primrec_isoSplitOkB :
    Primrec (fun p : (((List FinGraph × (FinGraph × FinGraph)) × (List ℕ × List ℕ)) × List ℕ) × (ℕ × List ℕ) =>
      isoSplitOkB p.1.1.1.1 p.1.1.1.2.1 p.1.1.1.2.2 p.1.1.2.1 p.1.1.2.2 p.1.2 p.2) := by
  dsimp only [isoSplitOkB]
  let P := (((List FinGraph × (FinGraph × FinGraph)) × (List ℕ × List ℕ)) × List ℕ) × (ℕ × List ℕ)
  have hC : Primrec (fun p : P => p.1.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have hWW : Primrec (fun p : P => p.1.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have hXφ : Primrec (fun p : P => p.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hX₁i : Primrec (fun p : P => p.1.2) := Primrec.snd.comp Primrec.fst
  have hs : Primrec (fun p : P => p.2) := Primrec.snd
  have hF : Primrec (fun p : P => p.1.1.1.1.getD p.2.1 emptyFinGraph) :=
    (Primrec.list_getD emptyFinGraph).comp hC (Primrec.fst.comp hs)
  have hcol : Primrec (fun p : P => p.2.2) := Primrec.snd.comp hs
  have htups : Primrec (fun p : P => allTuples p.1.2 (splitS (p.1.1.1.1.getD p.2.1 emptyFinGraph) p.2.2).length) :=
    primrec_allTuples.comp hX₁i (Primrec.list_length.comp (primrec_splitS.comp hF hcol))
  refine primrec_list_all htups ?_
  apply primrec₂_of_uncurry; try dsimp only
  refine Primrec.comp (g := fun q : P × List ℕ =>
      ((((q.1.1.1.1.1.getD q.1.2.1 emptyFinGraph, q.1.2.2), q.1.1.1.1.2), q.1.1.1.2), q.2))
    primrec_isoRowOkB ?_
  exact Primrec.pair
    (Primrec.pair
      (Primrec.pair (Primrec.pair (hF.comp Primrec.fst) (hcol.comp Primrec.fst))
        (hWW.comp Primrec.fst))
      (hXφ.comp Primrec.fst))
    Primrec.snd

lemma primrec_isoLevelOkB :
    Primrec (fun p : (((List FinGraph × ℕ) × (FinGraph × FinGraph)) × (List ℕ × List ℕ)) × ℕ =>
      isoLevelOkB p.1.1.1.1 p.1.1.1.2 p.1.1.2.1 p.1.1.2.2 p.1.2.1 p.1.2.2 p.2) := by
  dsimp only [isoLevelOkB]
  let P := (((List FinGraph × ℕ) × (FinGraph × FinGraph)) × (List ℕ × List ℕ)) × ℕ
  have hC : Primrec (fun p : P => p.1.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have hn : Primrec (fun p : P => p.1.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have hWW : Primrec (fun p : P => p.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hW₁ : Primrec (fun p : P => p.1.1.2.1) := Primrec.fst.comp hWW
  have hXφ : Primrec (fun p : P => p.1.2) := Primrec.snd.comp Primrec.fst
  have hi : Primrec (fun p : P => p.2) := Primrec.snd
  have hX₁i : Primrec (fun p : P => iterDeltaB p.1.1.1.1 p.1.1.2.1 p.1.1.1.2 p.2) :=
    primrec_iterDeltaB.comp (Primrec.pair (Primrec.pair (Primrec.pair hC hW₁) hn) hi)
  refine primrec_list_all (primrec_allSplitsB.comp hC) ?_
  apply primrec₂_of_uncurry; try dsimp only
  exact primrec_isoSplitOkB.comp
    (Primrec.pair
      (Primrec.pair
        (Primrec.pair (Primrec.pair (hC.comp Primrec.fst) (hWW.comp Primrec.fst))
          (hXφ.comp Primrec.fst))
        (hX₁i.comp Primrec.fst))
      Primrec.snd)

lemma primrec_isoSetLevelOkB :
    Primrec (fun p : (((List FinGraph × ℕ) × (FinGraph × FinGraph)) × (List ℕ × List ℕ)) × ℕ =>
      isoSetLevelOkB p.1.1.1.1 p.1.1.1.2 p.1.1.2.1 p.1.1.2.2 p.1.2.1 p.1.2.2 p.2) := by
  dsimp only [isoSetLevelOkB]
  let P := (((List FinGraph × ℕ) × (FinGraph × FinGraph)) × (List ℕ × List ℕ)) × ℕ
  have hC : Primrec (fun p : P => p.1.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have hn : Primrec (fun p : P => p.1.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have hW₁ : Primrec (fun p : P => p.1.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have hW₂ : Primrec (fun p : P => p.1.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
  have hXφ : Primrec (fun p : P => p.1.2) := Primrec.snd.comp Primrec.fst
  have hX₁ : Primrec (fun p : P => p.1.2.1) := Primrec.fst.comp hXφ
  have hj : Primrec (fun p : P => p.2) := Primrec.snd
  have hX₁j : Primrec (fun p : P => iterDeltaB p.1.1.1.1 p.1.1.2.1 p.1.1.1.2 p.2) :=
    primrec_iterDeltaB.comp (Primrec.pair (Primrec.pair (Primrec.pair hC hW₁) hn) hj)
  have hX₂j : Primrec (fun p : P => iterDeltaB p.1.1.1.1 p.1.1.2.2 p.1.1.1.2 p.2) :=
    primrec_iterDeltaB.comp (Primrec.pair (Primrec.pair (Primrec.pair hC hW₂) hn) hj)
  refine primrec_list_all hX₁ ?_
  apply primrec₂_of_uncurry; try dsimp only
  exact Primrec.beq.comp
    (primrec_memNatB.comp Primrec.snd (hX₁j.comp Primrec.fst))
    (primrec_memNatB.comp
      (primrec_evalTuple.comp (Primrec.pair (hXφ.comp Primrec.fst) Primrec.snd))
      (hX₂j.comp Primrec.fst))

lemma primrec_isoAdjRowOkB :
    Primrec (fun p : ((FinGraph × FinGraph) × (List ℕ × List ℕ)) × ℕ =>
      isoAdjRowOkB p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2) := by
  dsimp only [isoAdjRowOkB]
  let P := ((FinGraph × FinGraph) × (List ℕ × List ℕ)) × ℕ
  have hW₁ : Primrec (fun p : P => p.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hW₂ : Primrec (fun p : P => p.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hXφ : Primrec (fun p : P => p.1.2) := Primrec.snd.comp Primrec.fst
  have hX₁ : Primrec (fun p : P => p.1.2.1) := Primrec.fst.comp hXφ
  have hx : Primrec (fun p : P => p.2) := Primrec.snd
  have hex : Primrec (fun p : P => evalTuple p.1.2.1 p.1.2.2 p.2) :=
    primrec_evalTuple.comp (Primrec.pair hXφ hx)
  refine primrec_list_all hX₁ ?_
  apply primrec₂_of_uncurry; try dsimp only
  exact Primrec.beq.comp
    (primrec_adjB.comp (Primrec.pair (Primrec.pair (hW₁.comp Primrec.fst) (hx.comp Primrec.fst)) Primrec.snd))
    (primrec_adjB.comp (Primrec.pair
      (Primrec.pair (hW₂.comp Primrec.fst) (hex.comp Primrec.fst))
      (primrec_evalTuple.comp (Primrec.pair (hXφ.comp Primrec.fst) Primrec.snd))))

lemma primrec_isProfileIsoMapB :
    Primrec (fun p : ((((List FinGraph × ℕ) × ℕ) × FinGraph) × FinGraph) × List ℕ =>
      isProfileIsoMapB p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2 p.2) := by
  dsimp only [isProfileIsoMapB]
  let P := ((((List FinGraph × ℕ) × ℕ) × FinGraph) × FinGraph) × List ℕ
  have hCn : Primrec (fun p : P => p.1.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have hC : Primrec (fun p : P => p.1.1.1.1.1) := Primrec.fst.comp hCn
  have hn : Primrec (fun p : P => p.1.1.1.1.2) := Primrec.snd.comp hCn
  have hd : Primrec (fun p : P => p.1.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have hW₁ : Primrec (fun p : P => p.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hW₂ : Primrec (fun p : P => p.1.2) := Primrec.snd.comp Primrec.fst
  have hφ : Primrec (fun p : P => p.2) := Primrec.snd
  have hX₁ : Primrec (fun p : P => iterDeltaB p.1.1.1.1.1 p.1.1.2 p.1.1.1.1.2 p.1.1.1.2) :=
    primrec_iterDeltaB.comp (Primrec.pair (Primrec.pair (Primrec.pair hC hW₁) hn) hd)
  have hX₂ : Primrec (fun p : P => iterDeltaB p.1.1.1.1.1 p.1.2 p.1.1.1.1.2 p.1.1.1.2) :=
    primrec_iterDeltaB.comp (Primrec.pair (Primrec.pair (Primrec.pair hC hW₂) hn) hd)
  have hWW := Primrec.pair hW₁ hW₂
  have hXφ := Primrec.pair hX₁ hφ
  have hBase := Primrec.pair (Primrec.pair hCn hWW) hXφ
  have hc1 := Primrec.beq.comp (Primrec.list_length.comp hX₁) (Primrec.list_length.comp hX₂)
  have hc2 := Primrec.beq.comp (Primrec.list_length.comp hφ) (Primrec.list_length.comp hX₁)
  have hc3 := primrec_isNodupNatB.comp hφ
  have hc4 := primrec_subListB.comp hφ hX₂
  have hc5 : Primrec (fun p : P => (List.range p.1.1.1.1.2).all fun k =>
      evalTuple (iterDeltaB p.1.1.1.1.1 p.1.1.2 p.1.1.1.1.2 p.1.1.1.2) p.2 k == k) := by
    refine primrec_list_all (Primrec.list_range.comp hn) ?_
    apply primrec₂_of_uncurry; try dsimp only
    exact Primrec.beq.comp (primrec_evalTuple.comp (Primrec.pair (hXφ.comp Primrec.fst) Primrec.snd)) Primrec.snd
  have hc6 := primrec_list_all (Primrec.list_range.comp (Primrec.succ.comp hd))
    (primrec_isoSetLevelOkB.comp (Primrec.pair (hBase.comp Primrec.fst) Primrec.snd)).to₂
  have hc7 := primrec_list_all hX₁
    (primrec_isoAdjRowOkB.comp (Primrec.pair (Primrec.pair (hWW.comp Primrec.fst) (hXφ.comp Primrec.fst)) Primrec.snd)).to₂
  have hc8 := primrec_list_all (Primrec.list_range.comp hd)
    (primrec_isoLevelOkB.comp (Primrec.pair (hBase.comp Primrec.fst) Primrec.snd)).to₂
  exact Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
    (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp hc1 hc2) hc3) hc4) hc5) hc6) hc7) hc8

lemma primrec_sameProfileB :
    Primrec (fun p : (((List FinGraph × ℕ) × ℕ) × FinGraph) × FinGraph =>
      sameProfileB p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2) := by
  let P := (((List FinGraph × ℕ) × ℕ) × FinGraph) × FinGraph
  have hC : Primrec (fun p : P => p.1.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have hn : Primrec (fun p : P => p.1.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have hd : Primrec (fun p : P => p.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hW₁ : Primrec (fun p : P => p.1.2) := Primrec.snd.comp Primrec.fst
  have hW₂ : Primrec (fun p : P => p.2) := Primrec.snd
  have hX₁ := primrec_iterDeltaB.comp (Primrec.pair (Primrec.pair (Primrec.pair hC hW₁) hn) hd)
  have hX₂ := primrec_iterDeltaB.comp (Primrec.pair (Primrec.pair (Primrec.pair hC hW₂) hn) hd)
  exact primrec_list_any (primrec_allTuples.comp hX₂ (Primrec.list_length.comp hX₁))
    primrec_isProfileIsoMapB.to₂

end ComputableTree

end CFree
