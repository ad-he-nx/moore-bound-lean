module

public import NilpotentLoops.ExceptionalCatalogueTransfer
public import NilpotentLoops.BinaryCycleNumber

/-! Count using verified cycle words instead of eliminating array variables. -/

@[expose] public section

namespace NilpotentLoops.FixedSystem

open Tower Affine

variable {X : Type} {L : Loop X} [DecidableEq X] {n : Nat}

def weightByWords (l : PointLabels L.one n) (words : List (List (Fin n × Fin n))) : Nat :=
  2 ^ words.length * PackedBinary.count n (words.map (fun xs => Tower.Form.sum (xs.map (changeRow l))))

structure WordProfile (n : Nat) where
  words : List (List (Fin n × Fin n))

def WordProfile.Valid (w : WordProfile n) (p : Equiv.Perm (Fin n × Fin n)) : Prop :=
  ∃ (k : Nat) (d : CycleData (Fin n × Fin n) k), d.Valid p ∧
    w.words = (List.finRange k).map (fun i => orbitWord p (d.seed i) (d.period i))

theorem wordProfile_weight [Fintype X] (l : PointLabels L.one n) (a : Iso L L) (w : WordProfile n)
    (hw : w.Valid (cellPerm l a)) : weightByWords l w.words = binaryNumberPacked l a (AddEquiv.refl (Kernel 2 1)) := by
  obtain ⟨k,d,hd,h⟩ := hw
  rw [binaryNumberCycles_eq l a d hd,weightByWords,h,List.length_map,List.length_finRange,bitCycleRows,List.map_map]
  rfl

def WordProfile.ofChart {n k : Nat} (p : Fin n × Fin n → Fin n × Fin n) (d : CycleData (Fin n × Fin n) k) :
    WordProfile n := ⟨(List.finRange k).map (fun i => rawOrbitWord p (d.seed i) (d.period i))⟩

theorem WordProfile.ofChart_valid {n k : Nat} (p : Equiv.Perm (Fin n × Fin n))
    (d : CycleData (Fin n × Fin n) k) (hd : d.Check p) : (ofChart p d).Valid p := by
  exact ⟨k,d,d.check_valid hd,by simp only [ofChart,orbitWord_raw]⟩

end NilpotentLoops.FixedSystem

namespace NilpotentLoops.RoundFour

open Loop FixedSystem Tower

variable {X A : Type} {Q : Loop X} [DecidableEq X] [Fintype X] [AddCommGroup A] [DecidableEq A] [Fintype A]
variable {n k : Nat}

def zeroShiftChoice (q : PointLabels Q.one n) (a : PointLabels (0 : A) k)
    (h : Cochain Q A) (r : ZeroShift Q A) : Bool :=
  Cochain.code q a.equiv (r.1.push h) == Cochain.code q a.equiv h

def tailRelabelWords (p : PointLabels (Q.one,(0 : A)) 11) (r : ZeroShift Q A) : Equiv.Perm (Fin 11) :=
  let e := r.1.perm.subtypeEquiv (fun _ => not_congr
    ⟨fun h => h ▸ r.1.apply_one,fun h => r.1.perm.injective (h.trans r.1.apply_one.symm)⟩)
  p.outside.symm.trans (e.trans p.outside)

omit [DecidableEq X] [Fintype X] [DecidableEq A] [Fintype A] in
theorem pointPerm_cast (p : PointLabels (Q.one,(0 : A)) 11) (r : ZeroShift Q A)
    (h : Cochain Q A) (hh : r.1.push h = h) :
    pointPerm (Q := h.extension) p (Cochain.castTarget hh (r.1.pushIso h)) = tailRelabelWords p r := by
  apply Equiv.ext
  intro x
  unfold pointPerm tailRelabelWords
  apply congrArg p.outside
  apply Subtype.ext
  exact Cochain.cast_pushIso_apply r.1 hh _

def compiledExceptionalWeight (q : PointLabels Q.one n) (a : PointLabels (0 : A) k)
    (p : PointLabels (Q.one,(0 : A)) 11) (plans : List (ZeroShift Q A × WordProfile 11))
    (h : Cochain Q A) : Nat :=
  let sc := plans.filter (fun (r,_) => zeroShiftChoice q a h r)
  (sc.map (fun (_,w) => weightByWords (L := h.extension) p w.words)).sum / (sc.length * 2 ^ 11)

private theorem map_filtered_as_filterMap {U V : Type} (xs : List U) (test : U → Bool) (f : U → V) :
    (xs.filter test).map f = xs.filterMap (fun x => if test x then some (f x) else none) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases hx : test x <;> simp [hx,ih]

private theorem mass_of_map {D E : Type} {xs : List D} {ys : List E} {f : D → Nat} {g : E → Nat}
    (h : xs.map f = ys.map g) : (ys.map g).sum / (ys.length * 2 ^ 11) =
      (xs.map f).sum / (xs.length * 2 ^ 11) := by
  have hl := congrArg List.length h
  simp only [List.length_map] at hl
  rw [h,hl]

set_option maxHeartbeats 500000 in
theorem compiledExceptionalWeight_eq (q : PointLabels Q.one n) (a : PointLabels (0 : A) k)
    (p : PointLabels (Q.one,(0 : A)) 11) (plans : List (ZeroShift Q A × WordProfile 11))
    (h : Cochain Q A) (hps : plans.map Prod.fst = (normalizedRelabels q a).values)
    (hvg : ∀ r w, (r,w) ∈ plans → w.Valid ((tailRelabelWords p r).prodCongr (tailRelabelWords p r))) :
    compiledExceptionalWeight q a p plans h = exceptionalWeight (L := h.extension) p (normalizedAutList q a h) := by
  let num (f : Iso h.extension h.extension) := binaryNumberPacked p f (AddEquiv.refl (Kernel 2 1))
  have he : (normalizedAutList q a h).map num =
      (plans.filter (fun (r,_) => zeroShiftChoice q a h r)).map
        (fun (_,w) => weightByWords (L := h.extension) p w.words) := by
    unfold normalizedAutList
    rw [← hps,List.filterMap_map,List.map_filterMap,map_filtered_as_filterMap]
    apply List.filterMap_congr
    intro point hm
    rcases point with ⟨r,w⟩
    unfold testRelabel zeroShiftChoice
    dsimp only [Function.comp_apply]
    split
    · rename_i hf
      have he := (Cochain.code q a.equiv).injective hf
      have ht : Cochain.code q a.equiv (r.1.push h) == Cochain.code q a.equiv h := beq_iff_eq.mpr hf
      simp only [ht,Option.map_some,ite_true]
      apply congrArg some
      have hall := hvg r w hm
      have hperm := pointPerm_cast p r h he
      have hc : cellPerm (Q := h.extension) p (Cochain.castTarget he (r.1.pushIso h)) =
          (tailRelabelWords p r).prodCongr (tailRelabelWords p r) := by
        unfold cellPerm
        rw [hperm]
      let aut : Iso h.extension h.extension := Cochain.castTarget he (r.1.pushIso h)
      have hv : w.Valid (cellPerm p aut) := Eq.mpr (congrArg w.Valid hc) hall
      have hw := wordProfile_weight (L := h.extension) p aut w hv
      exact hw.symm
    · rename_i hf
      have hx : ((Cochain.code q a.equiv) (r.1.push h) == (Cochain.code q a.equiv) h) = false :=
        Bool.eq_false_iff.mpr (mt beq_iff_eq.mp hf)
      simp [hx]
  exact mass_of_map he

end NilpotentLoops.RoundFour

namespace NilpotentLoops.FixedSystem

open Tower

abbrev TablePerm := Vector (Fin 11) 11

def pairOfTable (t : TablePerm) (xy : Fin 11 × Fin 11) : Fin 11 × Fin 11 := (t[xy.1],t[xy.2])

def WordProfile.Supports (w : WordProfile 11) (t : TablePerm) : Prop :=
  ∃ (k : Nat) (d : CycleData (Fin 11 × Fin 11) k), d.Check (pairOfTable t) ∧ w = WordProfile.ofChart (pairOfTable t) d

theorem WordProfile.certified (p : Equiv.Perm (Fin 11)) (w : WordProfile 11) (t : TablePerm)
    (hc : Vector.ofFn p = t) (hw : w.Supports t) : w.Valid (p.prodCongr p) := by
  have hpt (i : Fin 11) : p i = t[i] := by
    have h₀ := congrArg (fun v : TablePerm => v[i.val]'i.isLt) hc
    simpa using h₀
  have hpp : (p.prodCongr p : Fin 11 × Fin 11 → Fin 11 × Fin 11) = pairOfTable t := by
    funext v
    exact Prod.ext (hpt v.1) (hpt v.2)
  obtain ⟨k,d,hd,hw⟩ := hw
  rw [hw,← hpp]
  exact WordProfile.ofChart_valid (p.prodCongr p) d (Eq.mpr (congrArg d.Check hpp) hd)

end NilpotentLoops.FixedSystem

namespace NilpotentLoops.RoundFour

open FixedSystem

variable {U : Type}

theorem chartZip_fst (xs : List U) (ys : List (TablePerm × WordProfile 11))
    (key : U → TablePerm) (hm : xs.map key = ys.map Prod.fst) :
    (xs.zip (ys.map Prod.snd)).map Prod.fst = xs := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih =>
    cases ys with
    | nil => simp at hm
    | cons y ys =>
      have he := (List.cons.inj hm).2
      simp only [List.map_cons,List.zip_cons_cons,ih _ he]

theorem chartZip_valid (xs : List U) (ys : List (TablePerm × WordProfile 11))
    (p : U → Equiv.Perm (Fin 11)) (hm : xs.map (fun r => Vector.ofFn (p r)) = ys.map Prod.fst)
    (hs : ∀ t w, (t,w) ∈ ys → w.Supports t) :
    ∀ r w, (r,w) ∈ xs.zip (ys.map Prod.snd) → w.Valid ((p r).prodCongr (p r)) := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil => simp at hm
    | cons y ys =>
      obtain ⟨he,ht⟩ := List.cons.inj hm
      intro r w hr
      rcases List.mem_cons.mp hr with h | h
      · injection h with ha hb
        subst r
        subst w
        exact WordProfile.certified (p x) y.2 y.1 he (hs _ _ (List.mem_cons_self ..))
      · exact ih ys ht (fun a b h => hs a b (List.mem_cons_of_mem _ h)) r w h

end NilpotentLoops.RoundFour
