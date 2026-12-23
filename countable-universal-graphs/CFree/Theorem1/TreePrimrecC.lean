module
-- Adapted from Qiyuan (Alex) Gu’s CFree for Lean 4.35.0. See NOTICE.md and licenses/Apache-2.0.txt.

public import CFree.Theorem1.TreePrimrecB
public import CFree.Theorem1.CriterionTree

@[expose] public section


/-!
# Computability of `criterionTree` (`B_C`)
-/

namespace CFree

open SimpleGraph

set_option maxHeartbeats 4000000

section ComputableTree

/-! #### 3.5 Witness-to-node bridge, heap indexing, and `criterionTree` (`B_C`) -/

lemma primrec_cond1FailsAtB : Primrec₂ cond1FailsAtB := by
  have hWs : Primrec (fun p : List FinGraph × ℕ =>
      (allFinGraphsLe (MBound p.1 0 p.2)).filter (isValidWitnessB p.1 0 p.2)) :=
    primrec_list_filter
      (primrec_allFinGraphsLe.comp (primrec_MBound.comp
        (Primrec.pair (Primrec.pair Primrec.fst (Primrec.const 0)) Primrec.snd)))
      (primrec_isValidWitnessB.comp
        (Primrec.pair (Primrec.pair (Primrec.pair (Primrec.fst.comp Primrec.fst) (Primrec.const 0))
          (Primrec.snd.comp Primrec.fst)) Primrec.snd)).to₂
  have hemp : Primrec (fun p : List FinGraph × ℕ =>
      ((allFinGraphsLe (MBound p.1 0 p.2)).filter (isValidWitnessB p.1 0 p.2)).isEmpty) :=
    (Primrec.beq.comp (Primrec.list_length.comp hWs) (Primrec.const 0)).of_eq fun p => by
      cases (allFinGraphsLe (MBound p.1 0 p.2)).filter (isValidWitnessB p.1 0 p.2) <;> rfl
  have hne : Primrec (fun p : List FinGraph × ℕ =>
      let Ws := (allFinGraphsLe (MBound p.1 0 p.2)).filter (isValidWitnessB p.1 0 p.2)
      Ws.any fun W₁ => Ws.any fun W₂ => !sameProfileB p.1 0 p.2 W₁ W₂) := by
    refine primrec_list_any hWs ?_
    apply primrec₂_of_uncurry; try dsimp only
    refine primrec_list_any (hWs.comp Primrec.fst) ?_
    apply primrec₂_of_uncurry; try dsimp only
    exact Primrec.not.comp (primrec_sameProfileB.comp
      (Primrec.pair
        (Primrec.pair
          (Primrec.pair (Primrec.pair (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
            (Primrec.const 0))
            (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
          (Primrec.snd.comp Primrec.fst))
        Primrec.snd))
  exact (Primrec.or.comp hemp hne).to₂

lemma primrec_ancestorB :
    Primrec (fun q : ((List FinGraph × ℕ) × (ℕ × FinGraph)) × (ℕ × FinGraph) =>
      ancestorB q.1.1.1 q.1.1.2 q.1.2 q.2) := by
  let Q := ((List FinGraph × ℕ) × (ℕ × FinGraph)) × (ℕ × FinGraph)
  have hC : Primrec (fun q : Q => q.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hn : Primrec (fun q : Q => q.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hp₁ : Primrec (fun q : Q => q.1.2) := Primrec.snd.comp Primrec.fst
  have hp₂ : Primrec (fun q : Q => q.2) := Primrec.snd
  exact Primrec.and.comp
    ((Primrec.nat_le.comp (Primrec.fst.comp hp₁) (Primrec.fst.comp hp₂)).decide)
    (primrec_sameProfileB.comp
      (Primrec.pair (Primrec.pair (Primrec.pair (Primrec.pair hC hn) (Primrec.fst.comp hp₁))
        (Primrec.snd.comp hp₁)) (Primrec.snd.comp hp₂)))

lemma primrec_strictDescB :
    Primrec (fun q : ((List FinGraph × ℕ) × (ℕ × FinGraph)) × (ℕ × FinGraph) =>
      strictDescB q.1.1.1 q.1.1.2 q.1.2 q.2) := by
  let Q := ((List FinGraph × ℕ) × (ℕ × FinGraph)) × (ℕ × FinGraph)
  have hC : Primrec (fun q : Q => q.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hn : Primrec (fun q : Q => q.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hp₁ : Primrec (fun q : Q => q.1.2) := Primrec.snd.comp Primrec.fst
  have hp₂ : Primrec (fun q : Q => q.2) := Primrec.snd
  exact Primrec.and.comp
    ((Primrec.nat_lt.comp (Primrec.fst.comp hp₁) (Primrec.fst.comp hp₂)).decide)
    (primrec_sameProfileB.comp
      (Primrec.pair (Primrec.pair (Primrec.pair (Primrec.pair hC hn) (Primrec.fst.comp hp₁))
        (Primrec.snd.comp hp₁)) (Primrec.snd.comp hp₂)))

lemma primrec_incomparableB :
    Primrec (fun q : ((List FinGraph × ℕ) × (ℕ × FinGraph)) × (ℕ × FinGraph) =>
      incomparableB q.1.1.1 q.1.1.2 q.1.2 q.2) := by
  let Q := ((List FinGraph × ℕ) × (ℕ × FinGraph)) × (ℕ × FinGraph)
  have h1 : Primrec (fun q : Q => !ancestorB q.1.1.1 q.1.1.2 q.1.2 q.2) :=
    Primrec.not.comp primrec_ancestorB
  have h2 : Primrec (fun q : Q => !ancestorB q.1.1.1 q.1.1.2 q.2 q.1.2) :=
    Primrec.not.comp (primrec_ancestorB.comp
      (Primrec.pair (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd)
        (Primrec.snd.comp Primrec.fst)))
  exact Primrec.and.comp h1 h2

lemma primrec_decodeNodePair : Primrec decodeNodePair :=
  Primrec.decode

lemma primrec_binSubPrefixB :
    Primrec (fun q : (List FinGraph × ℕ) × List ℕ => binSubPrefixB q.1.1 q.1.2 q.2) := by
  let Q := (List FinGraph × ℕ) × List ℕ
  have hC : Primrec (fun q : Q => q.1.1) := Primrec.fst.comp Primrec.fst
  have hn : Primrec (fun q : Q => q.1.2) := Primrec.snd.comp Primrec.fst
  have hrest : Primrec (fun q : Q => q.2) := Primrec.snd
  have hpart1 : Primrec (fun q : Q =>
      q.2.all fun code =>
        Option.casesOn (decodeNodePair code) false fun p => isValidWitnessB q.1.1 q.1.2 p.1 p.2) := by
    refine primrec_list_all hrest ?_
    apply primrec₂_of_uncurry; try dsimp only
    refine Primrec.option_casesOn (primrec_decodeNodePair.comp Primrec.snd) (Primrec.const false) ?_
    apply primrec₂_of_uncurry; try dsimp only
    exact primrec_isValidWitnessB.comp
      (Primrec.pair
        (Primrec.pair (Primrec.pair (hC.comp (Primrec.fst.comp Primrec.fst))
          (hn.comp (Primrec.fst.comp Primrec.fst)))
          (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd))
  have hpart2 : Primrec (fun q : Q =>
      (List.range q.2.length).all fun m =>
        Option.casesOn (q.2[m]?.bind decodeNodePair) false fun pm =>
          (Option.casesOn (q.2[2 * m + 1]?.bind decodeNodePair) true fun pl =>
            strictDescB q.1.1 q.1.2 pm pl) &&
          (Option.casesOn (q.2[2 * m + 2]?.bind decodeNodePair) true fun pr =>
            strictDescB q.1.1 q.1.2 pm pr &&
            Option.casesOn (q.2[2 * m + 1]?.bind decodeNodePair) false fun pl =>
              incomparableB q.1.1 q.1.2 pl pr)) := by
    refine primrec_list_all (Primrec.list_range.comp (Primrec.list_length.comp hrest)) ?_
    apply primrec₂_of_uncurry; try dsimp only
    have hgetm : Primrec (fun a : Q × ℕ => a.1.2[a.2]?.bind decodeNodePair) :=
      Primrec.option_bind (Primrec.list_getElem?.comp (hrest.comp Primrec.fst) Primrec.snd)
        (primrec_decodeNodePair.comp Primrec.snd).to₂
    have hgetl : Primrec (fun a : Q × ℕ => a.1.2[2 * a.2 + 1]?.bind decodeNodePair) :=
      Primrec.option_bind
        (Primrec.list_getElem?.comp (hrest.comp Primrec.fst)
          (Primrec.nat_double_succ.comp Primrec.snd))
        (primrec_decodeNodePair.comp Primrec.snd).to₂
    have hgetr : Primrec (fun a : Q × ℕ => a.1.2[2 * a.2 + 2]?.bind decodeNodePair) :=
      Primrec.option_bind
        (Primrec.list_getElem?.comp (hrest.comp Primrec.fst)
          (Primrec.succ.comp (Primrec.nat_double_succ.comp Primrec.snd)))
        (primrec_decodeNodePair.comp Primrec.snd).to₂
    refine Primrec.option_casesOn hgetm (Primrec.const false) ?_
    apply primrec₂_of_uncurry; try dsimp only
    have hleft : Primrec (fun b : (Q × ℕ) × (ℕ × FinGraph) =>
        Option.casesOn (motive := fun _ => Bool) (b.1.1.2[2 * b.1.2 + 1]?.bind decodeNodePair) true
          fun pl => strictDescB b.1.1.1.1 b.1.1.1.2 b.2 pl) := by
      refine Primrec.option_casesOn (hgetl.comp Primrec.fst) (Primrec.const true) ?_
      apply primrec₂_of_uncurry; try dsimp only
      exact primrec_strictDescB.comp
        (Primrec.pair
          (Primrec.pair (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
            (Primrec.snd.comp Primrec.fst))
          Primrec.snd)
    have hright : Primrec (fun b : (Q × ℕ) × (ℕ × FinGraph) =>
        Option.casesOn (motive := fun _ => Bool) (b.1.1.2[2 * b.1.2 + 2]?.bind decodeNodePair) true
          fun pr => strictDescB b.1.1.1.1 b.1.1.1.2 b.2 pr &&
          Option.casesOn (b.1.1.2[2 * b.1.2 + 1]?.bind decodeNodePair) false fun pl =>
            incomparableB b.1.1.1.1 b.1.1.1.2 pl pr) := by
      refine Primrec.option_casesOn (hgetr.comp Primrec.fst) (Primrec.const true) ?_
      apply primrec₂_of_uncurry; try dsimp only
      let C3 := ((Q × ℕ) × (ℕ × FinGraph)) × (ℕ × FinGraph)
      have hsd : Primrec (fun c : C3 => strictDescB c.1.1.1.1.1 c.1.1.1.1.2 c.1.2 c.2) :=
        primrec_strictDescB.comp
          (Primrec.pair
            (Primrec.pair (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
              (Primrec.snd.comp Primrec.fst))
            Primrec.snd)
      have hinc : Primrec (fun c : C3 =>
          Option.casesOn (motive := fun _ => Bool) (c.1.1.1.2[2 * c.1.1.2 + 1]?.bind decodeNodePair)
            false fun pl => incomparableB c.1.1.1.1.1 c.1.1.1.1.2 pl c.2) := by
        refine Primrec.option_casesOn (hgetl.comp (Primrec.fst.comp Primrec.fst)) (Primrec.const false) ?_
        apply primrec₂_of_uncurry; try dsimp only
        exact primrec_incomparableB.comp
          (Primrec.pair
            (Primrec.pair
              (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
              Primrec.snd)
            (Primrec.snd.comp Primrec.fst))
      exact Primrec.and.comp hsd hinc
    exact Primrec.and.comp hleft hright
  exact Primrec.and.comp hpart1 hpart2

lemma primrec_criterionTree :
    Primrec (fun p : List FinGraph × List ℕ => criterionTree p.1 p.2) := by
  have h : ∀ C s, criterionTree C s = List.casesOn (motive := fun _ => Bool) s true fun h rest =>
      bif h % 2 == 0 then
        cond1FailsAtB C (h / 2) && rest.all (fun x => x == 0)
      else
        binSubPrefixB C (h / 2) rest := fun C s => by cases s <;> rfl
  simp_rw [h]
  refine Primrec.list_casesOn
    (f := fun p : List FinGraph × List ℕ => p.2)
    (g := fun _ : List FinGraph × List ℕ => true)
    (h := fun p hr =>
      bif hr.1 % 2 == 0 then
        cond1FailsAtB p.1 (hr.1 / 2) && hr.2.all (fun x => x == 0)
      else
        binSubPrefixB p.1 (hr.1 / 2) hr.2)
    Primrec.snd (Primrec.const true) ?_
  apply primrec₂_of_uncurry; try dsimp only
  let R := (List FinGraph × List ℕ) × (ℕ × List ℕ)
  have hC : Primrec (fun r : R => r.1.1) := Primrec.fst.comp Primrec.fst
  have hh : Primrec (fun r : R => r.2.1) := Primrec.fst.comp Primrec.snd
  have hrest : Primrec (fun r : R => r.2.2) := Primrec.snd.comp Primrec.snd
  have hmod : Primrec (fun r : R => r.2.1 % 2 == 0) :=
    Primrec.beq.comp (Primrec.nat_mod.comp hh (Primrec.const 2)) (Primrec.const 0)
  have hdiv : Primrec (fun r : R => r.2.1 / 2) := Primrec.nat_div.comp hh (Primrec.const 2)
  have hthen : Primrec (fun r : R => cond1FailsAtB r.1.1 (r.2.1 / 2) && r.2.2.all (fun x => x == 0)) :=
    Primrec.and.comp
      (primrec_cond1FailsAtB.comp hC hdiv)
      (primrec_list_all hrest (Primrec.beq.comp Primrec.snd (Primrec.const 0)).to₂)
  have helse : Primrec (fun r : R => binSubPrefixB r.1.1 (r.2.1 / 2) r.2.2) :=
    primrec_binSubPrefixB.comp (Primrec.pair (Primrec.pair hC hdiv) hrest)
  exact Primrec.cond hmod hthen helse

/-- `criterionTree` is uniformly computable in `(C, s)`. -/
theorem computable_criterionTree :
    Computable (fun p : List FinGraph × List ℕ => criterionTree p.1 p.2) :=
  primrec_criterionTree.to_comp

end ComputableTree

end CFree
