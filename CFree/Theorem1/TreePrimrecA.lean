module
-- Adapted from Qiyuan (Alex) Gu’s CFree for Lean 4.35.0. See NOTICE.md and licenses/Apache-2.0.txt.

public import CFree.Theorem1.TreeComb

@[expose] public section


/-!
# Primitive recursiveness of the helpers in `TreeComb`
-/

namespace CFree

open SimpleGraph

set_option maxHeartbeats 4000000

section ComputableTree

/-! #### 3.1 Primitive recursive combinators and concrete list helpers -/

lemma primrec₂_of_uncurry {α β σ : Type*} [Primcodable α] [Primcodable β] [Primcodable σ]
    {f : α → β → σ} (h : Primrec (fun p : α × β => f p.1 p.2)) : Primrec₂ f := h

lemma primrec_list_all {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec (fun a => (f a).all (p a)) := by
  have h : ∀ a (l : List β), l.all (p a) = l.foldr (fun b s => p a b && s) true := by
    intro a l; induction l <;> simp [*]
  simp_rw [h]
  exact Primrec.list_foldr hf (Primrec.const true)
    ((Primrec.and.comp (hp.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂)

lemma primrec_list_any {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec (fun a => (f a).any (p a)) := by
  have h : ∀ a (l : List β), l.any (p a) = l.foldr (fun b s => p a b || s) false := by
    intro a l; induction l <;> simp [*]
  simp_rw [h]
  exact Primrec.list_foldr hf (Primrec.const false)
    ((Primrec.or.comp (hp.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂)

lemma primrec_list_filter {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec (fun a => (f a).filter (p a)) := by
  have h : ∀ a (l : List β), l.filter (p a) = l.foldr (fun b s => bif p a b then b :: s else s) [] := by
    intro a l
    induction l with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.filter_cons, List.foldr_cons, ih]
      cases p a x <;> rfl
  simp_rw [h]
  exact Primrec.list_foldr hf (Primrec.const [])
    ((Primrec.cond (hp.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂)

lemma primrec_nat_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := by
  have h : ∀ a b : ℕ, a ^ b = Nat.rec (motive := fun _ => ℕ) 1 (fun _ ih => ih * a) b := by
    intro a b; induction b <;> simp [Nat.pow_succ, *]
  have hp : Primrec (fun p : ℕ × ℕ => Nat.rec (motive := fun _ => ℕ) 1 (fun _ ih => ih * p.1) p.2) :=
    Primrec.nat_rec' (f := fun p : ℕ × ℕ => p.2) (g := fun _ => 1) (h := fun p ni => ni.2 * p.1)
      Primrec.snd (Primrec.const 1)
      (primrec₂_of_uncurry (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.fst)))
  exact hp.to₂.of_eq fun a b => (h a b).symm

lemma primrec_geomSum : Primrec₂ geomSum := by
  have h : ∀ k m : ℕ, geomSum k m = Nat.rec (motive := fun _ => ℕ) 1 (fun i ih => ih + k ^ (i + 1)) m := by
    intro k m
    induction m with
    | zero => simp [geomSum]
    | succ m ih =>
      simp only [geomSum, Finset.sum_range_succ] at ih ⊢
      omega
  have hp : Primrec (fun p : ℕ × ℕ =>
      Nat.rec (motive := fun _ => ℕ) 1 (fun i ih => ih + p.1 ^ (i + 1)) p.2) :=
    Primrec.nat_rec' (f := fun p : ℕ × ℕ => p.2) (g := fun _ => 1)
      (h := fun p ni => ni.2 + p.1 ^ (ni.1 + 1))
      Primrec.snd (Primrec.const 1)
      (primrec₂_of_uncurry (Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd)
        (primrec_nat_pow.comp (Primrec.fst.comp Primrec.fst) (Primrec.succ.comp (Primrec.fst.comp Primrec.snd)))))
  exact hp.to₂.of_eq fun k m => (h k m).symm

lemma primrec_memNatB : Primrec₂ memNatB :=
  (primrec_list_any Primrec.snd (Primrec.beq.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂).to₂

lemma primrec_subListB : Primrec₂ subListB :=
  (primrec_list_all Primrec.fst
    (primrec_memNatB.comp Primrec.snd (Primrec.snd.comp Primrec.fst)).to₂).to₂

lemma primrec_sameSetB : Primrec₂ sameSetB :=
  (Primrec.and.comp (primrec_subListB.comp Primrec.fst Primrec.snd)
    (primrec_subListB.comp Primrec.snd Primrec.fst)).to₂

lemma primrec_disjListB : Primrec₂ disjListB :=
  (primrec_list_all Primrec.fst
    (Primrec.not.comp (primrec_memNatB.comp Primrec.snd (Primrec.snd.comp Primrec.fst))).to₂).to₂

lemma primrec_hitsListB : Primrec₂ hitsListB :=
  (primrec_list_any Primrec.fst
    (primrec_memNatB.comp Primrec.snd (Primrec.snd.comp Primrec.fst)).to₂).to₂

lemma primrec_isNodupNatB : Primrec isNodupNatB := by
  have h : ∀ l, isNodupNatB l = List.recOn (motive := fun _ => Bool) l true (fun x xs ih => !memNatB x xs && ih) := by
    intro l; induction l with
    | nil => rfl
    | cons x xs ih => dsimp only [isNodupNatB]; rw [ih]
  refine Primrec.of_eq ?_ (fun l => (h l).symm)
  exact Primrec.list_rec (f := id) (g := fun _ => true)
    (h := fun _ r => !memNatB r.1 r.2.1 && r.2.2) Primrec.id (Primrec.const true)
    (primrec₂_of_uncurry (Primrec.and.comp
      (Primrec.not.comp (primrec_memNatB.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))

lemma primrec_allBoolLists : Primrec allBoolLists := by
  have h : ∀ k, allBoolLists k =
      Nat.rec (motive := fun _ => List (List Bool)) [[]]
        (fun _ prev => prev.map (false :: ·) ++ prev.map (true :: ·)) k := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => dsimp only [allBoolLists]; rw [ih]
  refine Primrec.of_eq ?_ (fun k => (h k).symm)
  refine Primrec.nat_rec₁ [[]] ?_
  have hF : Primrec (fun prev : List (List Bool) => prev.map (false :: ·)) :=
    Primrec.list_map Primrec.id (Primrec.list_cons.comp (Primrec.const false) Primrec.snd).to₂
  have hT : Primrec (fun prev : List (List Bool) => prev.map (true :: ·)) :=
    Primrec.list_map Primrec.id (Primrec.list_cons.comp (Primrec.const true) Primrec.snd).to₂
  exact primrec₂_of_uncurry (Primrec.list_append.comp (hF.comp Primrec.snd) (hT.comp Primrec.snd))

lemma primrec_allTuples : Primrec₂ allTuples := by
  have h : ∀ cod k, allTuples cod k =
      Nat.rec (motive := fun _ => List (List ℕ)) [[]]
        (fun _ prev => prev.flatMap fun xs => cod.map fun x => x :: xs) k := by
    intro cod k; induction k with
    | zero => rfl
    | succ k ih => dsimp only [allTuples]; rw [ih]
  refine Primrec₂.of_eq ?_ (fun cod k => (h cod k).symm)
  refine Primrec.nat_rec (f := fun _ : List ℕ => [[]])
    (g := fun cod r => r.2.flatMap fun xs => cod.map fun x => x :: xs) (Primrec.const [[]]) ?_
  apply primrec₂_of_uncurry; try dsimp only
  refine Primrec.list_flatMap (Primrec.snd.comp Primrec.snd) ?_
  apply primrec₂_of_uncurry; try dsimp only
  exact Primrec.list_map (Primrec.fst.comp Primrec.fst)
    (Primrec.list_cons.comp Primrec.snd (Primrec.snd.comp Primrec.fst)).to₂

lemma primrec_allSublists : Primrec allSublists := by
  have h : ∀ l, allSublists l =
      List.recOn (motive := fun _ => List (List ℕ)) l [[]]
        (fun x _ rest => rest ++ rest.map (x :: ·)) := by
    intro l; induction l with
    | nil => rfl
    | cons x xs ih => dsimp only [allSublists]; rw [ih]
  refine Primrec.of_eq ?_ (fun l => (h l).symm)
  refine Primrec.list_rec (f := id) (g := fun _ => [[]])
    (h := fun _ r => r.2.2 ++ r.2.2.map (r.1 :: ·)) Primrec.id (Primrec.const [[]]) ?_
  apply primrec₂_of_uncurry; try dsimp only
  have hrest : Primrec (fun p : List ℕ × (ℕ × List ℕ × List (List ℕ)) => p.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hmap : Primrec (fun p : List ℕ × (ℕ × List ℕ × List (List ℕ)) =>
      p.2.2.2.map (p.2.1 :: ·)) :=
    Primrec.list_map hrest
      (Primrec.list_cons.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd).to₂
  exact Primrec.list_append.comp hrest hmap

lemma primrec_evalTuple :
    Primrec (fun p : (List ℕ × List ℕ) × ℕ => evalTuple p.1.1 p.1.2 p.2) :=
  (Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.fst)
    (Primrec.list_idxOf.comp Primrec.snd (Primrec.fst.comp Primrec.fst))

/-! #### 3.2 Concrete `FinGraph` enumeration, adjacency, and `avoidsFinB` -/

lemma primrec_finGraph_toRaw : Primrec FinGraph.toRaw :=
  Primrec.subtype_val.comp Primrec.of_equiv

lemma primrec_finGraph_n : Primrec (fun G : FinGraph => G.n) :=
  Primrec.fst.comp primrec_finGraph_toRaw

lemma primrec_finGraph_rawBits : Primrec (fun G : FinGraph => G.toRaw.2) :=
  Primrec.snd.comp primrec_finGraph_toRaw

lemma primrec_tryOfRaw : Primrec tryOfRaw :=
  Primrec.decode₂.comp Primrec.encode

lemma primrec_allFinGraphsEq : Primrec allFinGraphsEq :=
  Primrec.listFilterMap (primrec_allBoolLists.comp (Primrec.nat_mul.comp Primrec.id Primrec.id))
    (primrec_tryOfRaw.comp (Primrec.pair Primrec.fst Primrec.snd)).to₂

lemma primrec_allFinGraphsLe : Primrec allFinGraphsLe :=
  Primrec.list_flatMap (Primrec.list_range.comp Primrec.succ)
    (primrec_allFinGraphsEq.comp Primrec.snd).to₂

lemma primrec_adjB :
    Primrec (fun p : (FinGraph × ℕ) × ℕ => adjB p.1.1 p.1.2 p.2) := by
  have hG : Primrec (fun p : (FinGraph × ℕ) × ℕ => p.1.1) := Primrec.fst.comp Primrec.fst
  have hi : Primrec (fun p : (FinGraph × ℕ) × ℕ => p.1.2) := Primrec.snd.comp Primrec.fst
  have hj : Primrec (fun p : (FinGraph × ℕ) × ℕ => p.2) := Primrec.snd
  have hn : Primrec (fun p : (FinGraph × ℕ) × ℕ => p.1.1.n) := primrec_finGraph_n.comp hG
  have hbits : Primrec (fun p : (FinGraph × ℕ) × ℕ => p.1.1.toRaw.2) := primrec_finGraph_rawBits.comp hG
  have hlti : Primrec (fun p : (FinGraph × ℕ) × ℕ => decide (p.1.2 < p.1.1.n)) :=
    (Primrec.nat_lt.comp hi hn).decide
  have hltj : Primrec (fun p : (FinGraph × ℕ) × ℕ => decide (p.2 < p.1.1.n)) :=
    (Primrec.nat_lt.comp hj hn).decide
  have hget : Primrec (fun p : (FinGraph × ℕ) × ℕ => p.1.1.toRaw.2.getD (p.1.2 * p.1.1.n + p.2) false) :=
    FinGraph.primrec_getD_bool.comp hbits (Primrec.nat_add.comp (Primrec.nat_mul.comp hi hn) hj)
  exact Primrec.and.comp (Primrec.and.comp hlti hltj) hget

lemma primrec_isCopyB :
    Primrec (fun p : (FinGraph × FinGraph) × List ℕ => isCopyB p.1.1 p.1.2 p.2) := by
  have hF : Primrec (fun p : (FinGraph × FinGraph) × List ℕ => p.1.1) := Primrec.fst.comp Primrec.fst
  have hG : Primrec (fun p : (FinGraph × FinGraph) × List ℕ => p.1.2) := Primrec.snd.comp Primrec.fst
  have hxs : Primrec (fun p : (FinGraph × FinGraph) × List ℕ => p.2) := Primrec.snd
  have h1 : Primrec (fun p : (FinGraph × FinGraph) × List ℕ => p.2.length == p.1.1.n) :=
    Primrec.beq.comp (Primrec.list_length.comp hxs) (primrec_finGraph_n.comp hF)
  have h2 : Primrec (fun p : (FinGraph × FinGraph) × List ℕ => isNodupNatB p.2) :=
    primrec_isNodupNatB.comp hxs
  have h3 : Primrec (fun p : (FinGraph × FinGraph) × List ℕ => p.2.all (fun v => decide (v < p.1.2.n))) :=
    primrec_list_all hxs ((Primrec.nat_lt.comp Primrec.snd (primrec_finGraph_n.comp (hG.comp Primrec.fst))).decide).to₂
  have h4 : Primrec (fun p : (FinGraph × FinGraph) × List ℕ =>
      (List.range p.1.1.n).all fun i =>
        (List.range p.1.1.n).all fun j =>
          !adjB p.1.1 i j || adjB p.1.2 (p.2.getD i 0) (p.2.getD j 0)) := by
    refine primrec_list_all (Primrec.list_range.comp (primrec_finGraph_n.comp hF)) ?_
    apply primrec₂_of_uncurry; try dsimp only
    refine primrec_list_all (Primrec.list_range.comp (primrec_finGraph_n.comp (hF.comp Primrec.fst))) ?_
    apply primrec₂_of_uncurry; try dsimp only
    refine Primrec.or.comp ?_ ?_
    · exact Primrec.not.comp (primrec_adjB.comp
        (Primrec.pair (Primrec.pair (hF.comp (Primrec.fst.comp Primrec.fst)) (Primrec.snd.comp Primrec.fst))
          Primrec.snd))
    · exact primrec_adjB.comp
        (Primrec.pair
          (Primrec.pair (hG.comp (Primrec.fst.comp Primrec.fst))
            ((Primrec.list_getD 0).comp (hxs.comp (Primrec.fst.comp Primrec.fst)) (Primrec.snd.comp Primrec.fst)))
          ((Primrec.list_getD 0).comp (hxs.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd))
  exact Primrec.and.comp (Primrec.and.comp (Primrec.and.comp h1 h2) h3) h4

lemma primrec_hasCopyB : Primrec₂ hasCopyB :=
  (primrec_list_any
    (primrec_allTuples.comp (Primrec.list_range.comp (primrec_finGraph_n.comp Primrec.snd))
      (primrec_finGraph_n.comp Primrec.fst))
    primrec_isCopyB.to₂).to₂

lemma primrec_avoidsFinB : Primrec₂ avoidsFinB :=
  (primrec_list_all Primrec.fst
    (Primrec.not.comp (primrec_hasCopyB.comp Primrec.snd (Primrec.snd.comp Primrec.fst))).to₂).to₂

/-! #### 3.3 Concrete splits `allSplitsB` and `Primrec` of explicit bounds -/

lemma primrec_isValidSplitColorB : Primrec₂ isValidSplitColorB := by
  have hF : Primrec (fun p : FinGraph × List ℕ => p.1) := Primrec.fst
  have hcol : Primrec (fun p : FinGraph × List ℕ => p.2) := Primrec.snd
  have h1 : Primrec (fun p : FinGraph × List ℕ => p.2.length == p.1.n) :=
    Primrec.beq.comp (Primrec.list_length.comp hcol) (primrec_finGraph_n.comp hF)
  have h2 : Primrec (fun p : FinGraph × List ℕ => p.2.all (fun c => decide (c < 3))) :=
    primrec_list_all hcol ((Primrec.nat_lt.comp Primrec.snd (Primrec.const 3)).decide).to₂
  have h3 : Primrec (fun p : FinGraph × List ℕ => p.2.any (fun c => c == 0)) :=
    primrec_list_any hcol (Primrec.beq.comp Primrec.snd (Primrec.const 0)).to₂
  have h4 : Primrec (fun p : FinGraph × List ℕ => p.2.any (fun c => c == 2)) :=
    primrec_list_any hcol (Primrec.beq.comp Primrec.snd (Primrec.const 2)).to₂
  have h5 : Primrec (fun p : FinGraph × List ℕ =>
      (List.range p.1.n).all fun u =>
        (List.range p.1.n).all fun v =>
          !(p.2.getD u 3 == 0 && p.2.getD v 3 == 2) || !adjB p.1 u v) := by
    refine primrec_list_all (Primrec.list_range.comp (primrec_finGraph_n.comp hF)) ?_
    apply primrec₂_of_uncurry; try dsimp only
    refine primrec_list_all (Primrec.list_range.comp (primrec_finGraph_n.comp (hF.comp Primrec.fst))) ?_
    apply primrec₂_of_uncurry; try dsimp only
    refine Primrec.or.comp ?_ ?_
    · exact Primrec.not.comp (Primrec.and.comp
        (Primrec.beq.comp ((Primrec.list_getD 3).comp (hcol.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.snd.comp Primrec.fst)) (Primrec.const 0))
        (Primrec.beq.comp ((Primrec.list_getD 3).comp (hcol.comp (Primrec.fst.comp Primrec.fst))
          Primrec.snd) (Primrec.const 2)))
    · exact Primrec.not.comp (primrec_adjB.comp
        (Primrec.pair (Primrec.pair (hF.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.snd.comp Primrec.fst)) Primrec.snd))
  exact (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp h1 h2) h3) h4) h5).to₂

lemma primrec_allSplitsB : Primrec allSplitsB := by
  refine Primrec.list_flatMap (Primrec.list_range.comp Primrec.list_length) ?_
  have hF : Primrec (fun p : List FinGraph × ℕ => p.1.getD p.2 emptyFinGraph) :=
    (Primrec.list_getD emptyFinGraph).comp Primrec.fst Primrec.snd
  have hfilt : Primrec (fun p : List FinGraph × ℕ =>
      (allTuples [0, 1, 2] (p.1.getD p.2 emptyFinGraph).n).filter
        (isValidSplitColorB (p.1.getD p.2 emptyFinGraph))) :=
    primrec_list_filter
      (primrec_allTuples.comp (Primrec.const [0, 1, 2]) (primrec_finGraph_n.comp hF))
      (primrec_isValidSplitColorB.comp (hF.comp Primrec.fst) Primrec.snd).to₂
  exact (Primrec.list_map hfilt
    (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂

lemma primrec_numSplits : Primrec Split.numSplits :=
  (Primrec.list_length.comp primrec_allSplitsB).of_eq fun C => (numSplits_eq_length C).symm

lemma primrec_maxVerts : Primrec maxVerts := by
  unfold maxVerts
  refine Primrec.nat_max.comp (Primrec.const 1) ?_
  exact Primrec.list_foldr Primrec.id (Primrec.const 0)
    ((Primrec.nat_max.comp (primrec_finGraph_n.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂)

lemma primrec_hBound : Primrec hBound :=
  (primrec_geomSum.comp primrec_maxVerts primrec_maxVerts).of_eq fun C => rfl

lemma primrec_bBound : Primrec bBound := by
  have hk := primrec_maxVerts
  have hh := primrec_hBound
  have hksq : Primrec (fun C : List FinGraph => (maxVerts C) ^ 2) :=
    primrec_nat_pow.comp hk (Primrec.const 2)
  have hgs : Primrec (fun C : List FinGraph => geomSum ((maxVerts C) ^ 2) (maxVerts C)) :=
    primrec_geomSum.comp hksq hk
  exact (Primrec.nat_add.comp (Primrec.nat_mul.comp hk hh)
    (Primrec.nat_mul.comp hh (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hk)
      (Primrec.nat_mul.comp hk hgs)))).of_eq fun C => rfl

lemma primrec_xBound :
    Primrec (fun p : (List FinGraph × ℕ) × ℕ => xBound p.1.1 p.1.2 p.2) := by
  have h : ∀ C n i, xBound C n i = Nat.rec (motive := fun _ => ℕ) n (fun _ ih =>
      ih + Split.numSplits C * (ih + 1) ^ maxVerts C * hBound C * maxVerts C) i := by
    intro C n i; induction i with
    | zero => rfl
    | succ i ih => dsimp only [xBound]; rw [ih]
  have hp : Primrec (fun p : (List FinGraph × ℕ) × ℕ =>
      Nat.rec (motive := fun _ => ℕ) p.1.2 (fun _ ih =>
        ih + Split.numSplits p.1.1 * (ih + 1) ^ maxVerts p.1.1 * hBound p.1.1 * maxVerts p.1.1) p.2) := by
    refine Primrec.nat_rec'
      (f := fun p : (List FinGraph × ℕ) × ℕ => p.2)
      (g := fun p : (List FinGraph × ℕ) × ℕ => p.1.2)
      (h := fun p ni => ni.2 + Split.numSplits p.1.1 * (ni.2 + 1) ^ maxVerts p.1.1 * hBound p.1.1 * maxVerts p.1.1)
      Primrec.snd (Primrec.snd.comp Primrec.fst) ?_
    apply primrec₂_of_uncurry; try dsimp only
    have hC : Primrec (fun q : ((List FinGraph × ℕ) × ℕ) × (ℕ × ℕ) => q.1.1.1) :=
      Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
    have hih : Primrec (fun q : ((List FinGraph × ℕ) × ℕ) × (ℕ × ℕ) => q.2.2) :=
      Primrec.snd.comp Primrec.snd
    have hns := primrec_numSplits.comp hC
    have hmv := primrec_maxVerts.comp hC
    have hhb := primrec_hBound.comp hC
    have hpow := primrec_nat_pow.comp (Primrec.succ.comp hih) hmv
    exact Primrec.nat_add.comp hih
      (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp hns hpow) hhb) hmv)
  exact hp.of_eq fun p => (h p.1.1 p.1.2 p.2).symm

lemma primrec_MBound :
    Primrec (fun p : (List FinGraph × ℕ) × ℕ => MBound p.1.1 p.1.2 p.2) := by
  have hC : Primrec (fun p : (List FinGraph × ℕ) × ℕ => p.1.1) := Primrec.fst.comp Primrec.fst
  have hx := primrec_xBound
  have hns := primrec_numSplits.comp hC
  have hmv := primrec_maxVerts.comp hC
  have hbb := primrec_bBound.comp hC
  have hpow := primrec_nat_pow.comp (Primrec.succ.comp hx) hmv
  exact (Primrec.nat_add.comp hx (Primrec.nat_mul.comp (Primrec.nat_mul.comp hns hpow) hbb)).of_eq
    fun p => rfl

end ComputableTree

end CFree
