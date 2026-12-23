module

public import NilpotentLoops.TowerCenter

/-! Burnside's lemma for exact-center lower extensions. -/

@[expose] public section

namespace NilpotentLoops.Tower

open Affine FixedSystem
open scoped BigOperators

section Exclusions

variable {n : Nat}

def Satisfies (x : Fin n → Bit) (rows : List (Form n)) : Prop :=
  ∀ row ∈ rows, Form.eval row x = 0

def Avoids (x : Fin n → Bit) (events : List (List (Form n))) : Prop :=
  ∀ rows ∈ events, ¬ Satisfies x rows

/-- Remove the union of the center-lift events by successive differences.
Every subtracted term counts a subset of the preceding term. -/
def countAvoiding (n : Nat) (rows : List (Form n)) : List (List (Form n)) → Nat
  | [] => PackedBinary.count n rows
  | e :: events => countAvoiding n rows events - countAvoiding n (e ++ rows) events

theorem countAvoiding_eq_card (rows : List (Form n)) (events : List (List (Form n))) :
    countAvoiding n rows events = Nat.card {x : Fin n → Bit // Satisfies x rows ∧ Avoids x events} := by
  classical
  induction events generalizing rows with
  | nil =>
    rw [countAvoiding, PackedBinary.count_eq_count]
    refine (binaryEncoding.count_eq_card n rows).trans (Nat.card_congr (Equiv.subtypeEquivRight ?_))
    intro x
    simp only [Satisfies, Avoids, List.not_mem_nil, false_implies, implies_true, and_true]
    exact forall_congr' fun r => forall_congr' fun _ => Form.solve_iff r x
  | cons e events ih =>
    let T := {x : Fin n → Bit // Satisfies x rows ∧ Avoids x events}
    let p (x : T) := Satisfies x.1 e
    let left : {x : T // p x} ≃
        {x : Fin n → Bit // Satisfies x (e ++ rows) ∧ Avoids x events} := by
      refine ⟨fun x => ⟨x.1.1, ?_⟩, fun x => ⟨⟨x.1, ?_⟩, ?_⟩,
        fun _ => rfl, fun _ => rfl⟩
      · exact ⟨fun r hr => (List.mem_append.mp hr).elim (x.2 r) (x.1.2.1 r), x.1.2.2⟩
      · exact ⟨fun r hr => x.2.1 r (List.mem_append_right _ hr), x.2.2⟩
      · exact fun r hr => x.2.1 r (List.mem_append_left _ hr)
    let right : {x : T // ¬ p x} ≃
        {x : Fin n → Bit // Satisfies x rows ∧ Avoids x (e :: events)} := by
      refine ⟨fun x => ⟨x.1.1, ?_⟩, fun x => ⟨⟨x.1, ?_⟩, ?_⟩,
        fun _ => rfl, fun _ => rfl⟩
      · refine ⟨x.1.2.1, fun r hr => ?_⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · exact x.2
        · exact x.1.2.2 r hr
      · exact ⟨x.2.1, fun r hr => x.2.2 r (List.mem_cons_of_mem _ hr)⟩
      · exact x.2.2 e (List.mem_cons_self ..)
    have hc := Nat.card_congr ((Equiv.sumCompl p).symm.trans (left.sumCongr right))
    rw [Nat.card_sum] at hc
    rw [countAvoiding, ih, ih]
    change Nat.card T - _ = _
    rw [hc, Nat.add_sub_cancel_left]

theorem satisfies_card (rows : List (Form n)) :
    PackedBinary.count n rows = Nat.card {x : Fin n → Bit // Satisfies x rows} := by
  refine (PackedBinary.count_eq_count n rows).trans
    ((binaryEncoding.count_eq_card n rows).trans (Nat.card_congr (Equiv.subtypeEquivRight ?_)))
  intro x
  exact forall_congr' fun r => forall_congr' fun _ => Form.solve_iff r x

def impliesEvent (n : Nat) (a b : List (Form n)) : Bool :=
  PackedBinary.count n (a ++ b) == PackedBinary.count n a

theorem impliesEvent_spec {a b : List (Form n)} (h : impliesEvent n a b = true)
    {x : Fin n → Bit} (hx : Satisfies x a) : Satisfies x b := by
  classical
  let A := {x : Fin n → Bit // Satisfies x a}
  let AB := {x : Fin n → Bit // Satisfies x (a ++ b)}
  let incl : AB → A := fun y => ⟨y.1,fun r hr => y.2 r (List.mem_append_left b hr)⟩
  have hinj : Function.Injective incl := fun _ _ he =>
    Subtype.ext (congrArg (fun y : A => y.1) he)
  have hc : Nat.card AB = Nat.card A := by
    change PackedBinary.count n (a ++ b) == PackedBinary.count n a at h
    simpa only [satisfies_card] using beq_iff_eq.mp h
  have hsurj : Function.Surjective incl := by
    by_contra hn
    let _ := Fintype.ofFinite A
    let _ := Fintype.ofFinite AB
    have hlt := Fintype.card_lt_of_injective_not_surjective incl hinj hn
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at hlt
    omega
  obtain ⟨y,he⟩ := hsurj ⟨x,hx⟩
  have heq : y.1 = x := congrArg (fun z : A => z.1) he
  exact heq ▸ (fun r hr => y.2 r (List.mem_append_right a hr))

/-- An event contained in another event has no effect on their union. -/
def pruneEvents (n : Nat) : List (List (Form n)) → List (List (Form n))
  | [] => []
  | a :: events =>
    let rest := pruneEvents n events
    if rest.any (impliesEvent n a) then rest
    else a :: rest.filter (fun b => !impliesEvent n b a)

theorem avoids_pruneEvents (x : Fin n → Bit) (events : List (List (Form n))) :
    Avoids x (pruneEvents n events) ↔ Avoids x events := by
  induction events with
  | nil => rfl
  | cons a rest ih =>
    rw [pruneEvents]
    let pruned := pruneEvents n rest
    change Avoids x (if pruned.any (impliesEvent n a) then _ else _) ↔ _
    split
    · rename_i he
      obtain ⟨b,hb,hab⟩ := List.any_eq_true.mp he
      constructor
      · intro hf c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact fun ha => hf b hb (impliesEvent_spec hab ha)
        · exact ih.mp hf c hc
      · intro hf
        exact ih.mpr (fun c hc => hf c (List.mem_cons_of_mem _ hc))
    · constructor
      · intro hf c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact hf _ (List.mem_cons_self ..)
        · have hpr : Avoids x pruned := by
            intro b hb hSat
            cases he : impliesEvent n b a with
            | false =>
              exact hf b (List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hb,by simp [he]⟩)) hSat
            | true => exact hf a (List.mem_cons_self ..) (impliesEvent_spec he hSat)
          exact ih.mp hpr c hc
      · intro hf c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact hf _ (List.mem_cons_self ..)
        · have hpr := ih.mpr (fun b hb => hf b (List.mem_cons_of_mem _ hb))
          exact hpr c (List.mem_filter.mp hc).1

theorem countAvoiding_prune_eq (rows : List (Form n)) (events : List (List (Form n))) :
    countAvoiding n rows (pruneEvents n events) = countAvoiding n rows events := by
  rw [countAvoiding_eq_card, countAvoiding_eq_card]
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun x =>
    and_congr_right (fun _ => avoids_pruneEvents x events)))

end Exclusions

variable {X : Type} {Q : Loop X} [DecidableEq X] [Fintype X] {n m : Nat}

def lowerRows (l : PointLabels Q.one n) (r : Relabel.All Q Bit) : List (Form (n*n)) :=
  (l.all.product l.all).map (fun (x,y) => lowerRow l r x y)

omit [Fintype X] in
theorem lowerRows_iff (l : PointLabels Q.one n) (r : Relabel.All Q Bit) (h : Cochain Q Bit) :
    Satisfies (ArrayCoords.cells l h) (lowerRows l r) ↔ LowerEquation r h := by
  constructor
  · intro he x y
    exact (lowerRow_iff l r h x y).mp (he _ (List.mem_map.mpr
      ⟨(x,y),List.mem_product.mpr ⟨l.mem_all x,l.mem_all y⟩,rfl⟩))
  · intro he row hr
    obtain ⟨⟨x,y⟩,_,rfl⟩ := List.mem_map.mp hr
    exact (lowerRow_iff l r h x y).mpr (he x y)

def consistencyRows (l : PointLabels Q.one n) (t : Points X → Bit)
    (forms : List (List (Points X × Points X))) : List (Form (n*n)) :=
  forms.map (fun f => Form.sum (f.map (upperForm l t)))

omit [Fintype X] in
theorem consistencyRows_iff (l : PointLabels Q.one n) (r : Relabeling Q) (h : Cochain Q Bit)
    (forms : List (List (Points X × Points X))) :
    Satisfies (ArrayCoords.cells l h) (consistencyRows l r.upper forms) ↔
      (forms.all (fun f => (f.map (upperRhs r h)).sum == 0)) = true := by
  have he (f : List (Points X × Points X)) :
      Form.eval (Form.sum (f.map (upperForm l r.upper))) (ArrayCoords.cells l h) =
        (f.map (upperRhs r h)).sum := by
    simp only [Form.eval_sum, List.map_map, Function.comp_def, eval_upperForm]
  simp only [Satisfies, consistencyRows, List.all_eq_true, beq_iff_eq]
  constructor
  · intro hs f hf
    rw [← he]
    exact hs _ (List.mem_map.mpr ⟨f,hf,rfl⟩)
  · intro hs row hr
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hr
    rw [he]
    exact hs f hf

def fixedCount (l : PointLabels Q.one n) (p : PointLabels (Q.one, (0 : Bit)) m)
    (r : Relabeling Q) : Nat :=
  let projected := upperProjection p r.lower
  let rows := lowerRows l r.lower ++ consistencyRows l r.upper projected.2
  2 ^ projected.1 * countAvoiding (n*n) rows (centerEvents l)

private def fixedOverLower (r : Relabeling Q) :=
  Σ h : {h : Lower Q // LowerEquation r.lower h.1},
    {f : Cochain h.1.1.extension Bit // UpperEquation r h.1.1 f}

private def fixedEquiv (r : Relabeling Q) :
    MulAction.fixedBy (Data Q) r ≃ fixedOverLower r where
  toFun q :=
    let h := (fixed_iff r q.1).mp q.2
    ⟨⟨q.1.1,h.1⟩,⟨q.1.2,h.2⟩⟩
  invFun q := ⟨⟨q.1.1,q.2.1⟩, (fixed_iff _ _).mpr ⟨q.1.2,q.2.2⟩⟩
  left_inv := by rintro ⟨⟨_,_⟩,_⟩; rfl
  right_inv := by rintro ⟨⟨_,_⟩,⟨_,_⟩⟩; rfl

theorem cochain_finite {Y : Type} [Finite Y] {L : Loop Y} : Finite (Cochain L Bit) :=
  Finite.of_injective Cochain.eval (fun _ _ he =>
    Cochain.ext _ _ (fun x y => congrFun (congrFun he x) y))

omit [DecidableEq X] in
theorem data_finite : Finite (Data Q) := by
  have : Finite (Cochain Q Bit) := cochain_finite
  have (h : Lower Q) : Finite (Cochain h.1.extension Bit) := cochain_finite
  infer_instance

theorem fixedCount_eq_card (l : PointLabels Q.one n) (p : PointLabels (Q.one, (0 : Bit)) m)
    (r : Relabeling Q) : fixedCount l p r = Nat.card (MulAction.fixedBy (Data Q) r) := by
  classical
  have : Finite (Cochain Q Bit) := cochain_finite
  let _ := Fintype.ofFinite {h : Lower Q // LowerEquation r.lower h.1}
  let proj := upperProjection p r.lower
  let good (h : Cochain Q Bit) :=
    proj.2.all (fun f => (f.map (upperRhs r h)).sum == 0) = true
  let (h : Cochain Q Bit) : Decidable (good h) := instDecidableEqBool _ _
  let _ (h : {h : Lower Q // LowerEquation r.lower h.1}) :
      Finite {f : Cochain h.1.1.extension Bit // UpperEquation r h.1.1 f} := by
    have : Finite (Cochain h.1.1.extension Bit) := cochain_finite
    infer_instance
  rw [Nat.card_congr (fixedEquiv r)]
  change fixedCount l p r = Nat.card (Σ h : {h : Lower Q // LowerEquation r.lower h.1},
    {f : Cochain h.1.1.extension Bit // UpperEquation r h.1.1 f})
  rw [Nat.card_sigma]
  have hf (h : {h : Lower Q // LowerEquation r.lower h.1}) :
      Nat.card {f : Cochain h.1.1.extension Bit // UpperEquation r h.1.1 f} =
        2 ^ proj.1 * (if good h.1.1 then 1 else 0) := upper_count p r h.1.1
  simp_rw [hf]
  rw [← Finset.mul_sum]
  have hsum : (∑ h : {h : Lower Q // LowerEquation r.lower h.1}, if good h.1.1 then (1 : Nat) else 0) =
      Nat.card {h : {h : Lower Q // LowerEquation r.lower h.1} // good h.1.1} := by
    rw [← Finset.sum_filter, Finset.sum_const_nat (m := 1) (fun _ _ => rfl), mul_one,
      Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hsum, fixedCount, countAvoiding_eq_card]
  congr 1
  let e : {h : {h : Lower Q // LowerEquation r.lower h.1} // good h.1.1} ≃
      {h : Cochain Q Bit // ExactCenter h ∧ LowerEquation r.lower h ∧ good h} :=
    ⟨fun h => ⟨h.1.1.1,h.1.1.2,h.1.2,h.2⟩, fun h => ⟨⟨⟨h.1,h.2.1⟩,h.2.2.1⟩,h.2.2.2⟩,
      fun _ => rfl, fun _ => rfl⟩
  rw [Nat.card_congr e]
  apply Nat.card_congr ((ArrayCoords.cells l).subtypeEquiv _).symm
  intro h
  simp only [Avoids, ← exactCenter_rows_iff, Satisfies, List.mem_append, or_imp, forall_and]
  rw [show (∀ row, row ∈ lowerRows l r.lower → Form.eval row (ArrayCoords.cells l h) = 0) ↔
    LowerEquation r.lower h from lowerRows_iff l r.lower h]
  rw [show (∀ row, row ∈ consistencyRows l r.upper proj.2 →
    Form.eval row (ArrayCoords.cells l h) = 0) ↔ good h from consistencyRows_iff l r h proj.2]
  tauto

def shifts (p : PointLabels (Q.one, (0 : Bit)) m) :
    Enumeration (SectionChanges (referenceLaw Q) Bit) :=
  (Enumeration.fin (2^m)).map
    (Relabel.shiftCode (Q := referenceLaw Q) p (Equiv.refl _)).symm

def lowerLabels (l : PointLabels Q.one n) : Enumeration (Relabel.All Q Bit) :=
  let b := PointLabels.zmod 1
  ⟨Relabel.enum l b, Relabel.mem_enum l b, Relabel.enum_nodup l b⟩

def relabelings (l : PointLabels Q.one n) (p : PointLabels (Q.one, (0 : Bit)) m) :
    Enumeration (Relabeling Q) :=
  ((lowerLabels l).prod (shifts p)).map Relabeling.partsEquiv.symm

def shiftTable (p : PointLabels (Q.one, (0 : Bit)) m)
    (t : Points X → Bit) : Vector Bit (m+1) :=
  Vector.ofFn (fun i => t (p.equiv.symm i))

omit [DecidableEq X] [Fintype X] in
private theorem shiftTable_read (p : PointLabels (Q.one, (0 : Bit)) m) (t : Points X → Bit) :
    (fun x => (shiftTable p t)[p.equiv x]) = t := by
  funext x
  simp [shiftTable]

/-- The projected matrix and center tests can be shared by every upper
section change over the same lower relabeling. -/
def count (l : PointLabels Q.one n) (p : PointLabels (Q.one, (0 : Bit)) m) : Nat :=
  let a := lowerLabels l
  let b := shifts p
  let tables := b.values.map (fun t => shiftTable p t.val)
  let events := pruneEvents (n*n) (centerEvents l)
  (a.values.map fun r =>
    let proj := upperProjection p r
    let low := lowerRows l r
    if countAvoiding (n*n) low events = 0 then 0 else
    2 ^ proj.1 * (tables.map fun t =>
      countAvoiding (n*n) (low ++ consistencyRows l (fun x => t[p.equiv x]) proj.2) events).sum).sum /
    (a.values.length * b.values.length)

private theorem countAvoiding_append_le (a b : List (Form n)) (events : List (List (Form n))) :
    countAvoiding n (a ++ b) events ≤ countAvoiding n a events := by
  rw [countAvoiding_eq_card, countAvoiding_eq_card]
  exact Nat.card_le_card_of_injective
    (fun x => ⟨x.1, (fun r hr => x.2.1 r (List.mem_append_left b hr)),x.2.2⟩)
    (fun x y he => Subtype.ext (congrArg (fun z : {x : Fin n → Bit //
      Satisfies x a ∧ Avoids x events} => z.val) he))

private theorem sum_product {A B : Type*} (a : List A) (b : List B) (f : A × B → Nat) :
    ((a.product b).map f).sum = (a.map fun x => (b.map (fun y => f (x,y))).sum).sum := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    change ((b.map (fun y => (x,y)) ++ a.product b).map f).sum = _
    simp only [List.map_append, List.sum_append, ih,
      List.map_map, Function.comp_def, List.map_cons, List.sum_cons]

private theorem burnsideSum {G S : Type} [Group G] [MulAction G S] [Finite S]
    (e : Enumeration G) (f : G → Nat)
    (hf : ∀ g, f g = Nat.card (MulAction.fixedBy S g)) :
    (e.values.map f).sum = Nat.card (Quotient (MulAction.orbitRel G S)) * Nat.card G := by
  let _ := e.fintype
  let _ := Fintype.ofFinite S
  let _ := Fintype.ofFinite (Quotient (MulAction.orbitRel G S))
  let _ (g : G) := Fintype.ofFinite ↥(MulAction.fixedBy S g)
  have hmass : Nat.card (Σ g : G, MulAction.fixedBy S g) =
      Nat.card (Quotient (MulAction.orbitRel G S)) * Nat.card G := by
    rw [Nat.card_sigma]
    simp_rw [Nat.card_eq_fintype_card]
    exact MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group _ _
  rw [e.sigma_card] at hmass
  rw [show f = (fun g => Nat.card (MulAction.fixedBy S g)) from funext hf]
  exact hmass

def lowerCount (l : PointLabels Q.one n) : Nat :=
  let a := lowerLabels l
  let events := centerEvents l
  (a.values.map (fun r => countAvoiding (n*n) (lowerRows l r) events)).sum / a.values.length

theorem lowerFixedCount_eq_card (l : PointLabels Q.one n) (r : Relabel.All Q Bit) :
    countAvoiding (n*n) (lowerRows l r) (centerEvents l) = Nat.card (MulAction.fixedBy (Lower Q) r) := by
  let e : MulAction.fixedBy (Lower Q) r ≃
      {h : Cochain Q Bit // LowerEquation r h ∧ ExactCenter h} :=
    ⟨fun x => ⟨x.1.1, (lower_push_eq_iff r x.1.1).mp
        (congrArg (fun h : Lower Q => h.1) x.2), x.1.2⟩,
      fun x => ⟨⟨x.1,x.2.2⟩, Subtype.ext ((lower_push_eq_iff r x.1).mpr x.2.1)⟩,
      fun _ => rfl, fun _ => rfl⟩
  rw [countAvoiding_eq_card, Nat.card_congr e]
  apply Nat.card_congr ((ArrayCoords.cells l).subtypeEquiv _).symm
  intro h
  exact (lowerRows_iff l r h).symm.and (exactCenter_rows_iff l h)

theorem lowerCount_eq_card (l : PointLabels Q.one n) :
    lowerCount l = Nat.card (LowerClasses Q) := by
  let a := lowerLabels l
  let _ := a.fintype
  have : Finite (Cochain Q Bit) := cochain_finite
  rw [lowerCount, burnsideSum a _ (lowerFixedCount_eq_card l), ← a.card]
  exact Nat.mul_div_cancel _ Finite.card_pos

theorem relabelings_card (l : PointLabels Q.one n) (p : PointLabels (Q.one, (0 : Bit)) m) :
    Nat.card (Relabeling Q) = Nat.card (Iso Q Q) * 2 ^ n * 2 ^ m := by
  have hX := Nat.card_congr l.equiv
  have hB : Nat.card (⊤ : Allowed Bit) = 1 := by
    let _ : Unique (⊤ : Allowed Bit) := uniqueOfSubsingleton 1
    exact Nat.card_unique
  rw [Nat.card_congr Relabeling.partsEquiv, Nat.card_prod, Relabel.card_relabels, hX,
    Nat.card_fin, Nat.add_sub_cancel, hB, mul_one, Nat.card_zmod]
  rw [(shifts p).card]
  simp [shifts, Enumeration.map, Enumeration.fin]

theorem count_eq_card (l : PointLabels Q.one n) (p : PointLabels (Q.one, (0 : Bit)) m) :
    count l p = Nat.card (Classes Q) := by
  classical
  let e := relabelings l p
  let _ := e.fintype
  let _ : Finite (Data Q) := data_finite
  have hf := burnsideSum e (fixedCount l p) (fixedCount_eq_card l p)
  have hlen : Nat.card (Relabeling Q) = (lowerLabels l).values.length * (shifts p).values.length := by
    rw [e.card]
    simp only [e, relabelings, Enumeration.map, Enumeration.prod, List.length_map]
    exact List.length_product _ _
  have hsum :
      (e.values.map (fixedCount l p)).sum =
        ((lowerLabels l).values.map fun r =>
          let proj := upperProjection p r
          let low := lowerRows l r
          if countAvoiding (n*n) low (centerEvents l) = 0 then 0 else
          2 ^ proj.1 * ((shifts p).values.map fun t =>
            countAvoiding (n*n) (low ++ consistencyRows l t.val proj.2) (centerEvents l)).sum).sum := by
    simp only [e, relabelings, Enumeration.map, Enumeration.prod, List.map_map, Function.comp_def, sum_product]
    congr 1
    apply List.map_congr_left
    intro r _
    by_cases hr : countAvoiding (n*n) (lowerRows l r) (centerEvents l) = 0
    · rw [ite_eq_left hr]
      apply List.sum_eq_zero_iff_forall_eq_nat.mpr
      intro k hk
      obtain ⟨t,_,rfl⟩ := List.mem_map.mp hk
      have hm := countAvoiding_append_le (lowerRows l r)
        (consistencyRows l t.val (upperProjection p r).2) (centerEvents l)
      rw [hr] at hm
      change 2 ^ (upperProjection p r).1 * countAvoiding (n*n) (lowerRows l r ++
        consistencyRows l t.val (upperProjection p r).2) (centerEvents l) = 0
      rw [Nat.eq_zero_of_le_zero hm, mul_zero]
    · rw [ite_eq_right hr]
      change ((shifts p).values.map fun t => 2 ^ (upperProjection p r).1 *
        countAvoiding (n*n) (lowerRows l r ++ consistencyRows l t.val (upperProjection p r).2)
          (centerEvents l)).sum = _
      rw [List.sum_map_mul_left]
  rw [count]
  simp only [List.map_map, Function.comp_def, shiftTable_read, countAvoiding_prune_eq]
  rw [← hsum, hf, ← hlen]
  exact Nat.mul_div_cancel _ Finite.card_pos

end NilpotentLoops.Tower
