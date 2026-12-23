module

public import NilpotentLoops.FastCatalogue
public import Mathlib.Algebra.BigOperators.Fin

/-! When multiplication by the order of the base is invertible on the
kernel, normalized changes of section can make every row sum zero. -/

@[expose] public section

namespace NilpotentLoops.Cochain

open scoped BigOperators
open Function

variable {X A : Type} {Q : Loop X} [Fintype X] [AddCommGroup A]
variable {B : Subgroup (Multiplicative (AddAut A))}

def rowSum (h : Cochain Q A) (x : X) : A := ∑ y, h.eval x y

def RowNormalized (h : Cochain Q A) : Prop := ∀ x, h.rowSum x = 0

theorem rowSum_push (r : Relabel Q B) (h : Cochain Q A) (x : X) :
    (r.push h).rowSum (r.p x) = r.kernel (h.rowSum x) - Fintype.card X • r.shift x := by
  let t := r.shift
  let left : X ≃ X := Equiv.ofBijective (Q.mul x) (Q.left_bijective x)
  have hs : ∑ y, t (Q.mul x y) = ∑ y, t y := left.sum_comp t
  unfold rowSum
  rw [← r.p.toEquiv.sum_comp (fun y => (r.push h).eval (r.p x) y), map_sum]
  simp only [Relabel.push_eval, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ]
  change (∑ y, r.kernel (h.eval x y)) + (∑ y, t (Q.mul x y)) -
    Fintype.card X • t x - (∑ y, t y) =
    (∑ y, r.kernel (h.eval x y)) - Fintype.card X • t x
  rw [hs]
  abel

theorem zero_shift_of_rows (hn : Injective (fun a : A => Fintype.card X • a))
    (h k : Cochain Q A) (hh : h.RowNormalized) (hk : k.RowNormalized)
    (r : Relabel Q B) (he : r.push h = k) (x : X) : r.shift x = 0 := by
  have hf := rowSum_push r h x
  rw [he, hk, hh, map_zero, zero_sub, eq_comm, neg_eq_zero] at hf
  exact hn (hf.trans (nsmul_zero _).symm)

theorem exists_rowNormalized (hn : Surjective (fun a : A => Fintype.card X • a))
    (B : Subgroup (Multiplicative (AddAut A))) (h : Cochain Q A) :
    ∃ r : Relabel Q B, (r.push h).RowNormalized := by
  classical
  let t x := if x = Q.one then 0 else (hn (h.rowSum x)).choose
  have ht : t Q.one = 0 := by simp [t]
  let r : Relabel Q B := ⟨Iso.refl Q, 1, t, ht⟩
  refine ⟨r, fun x => ?_⟩
  have he := rowSum_push r h x
  change (r.push h).rowSum x = h.rowSum x - Fintype.card X • t x at he
  rw [he, sub_eq_zero]
  by_cases hx : x = Q.one
  · subst x
    simp [rowSum, ht]
  · simpa only [t, ite_eq_right hx] using (hn (h.rowSum x)).choose_spec.symm

end NilpotentLoops.Cochain

namespace NilpotentLoops.Relabel

variable {X A : Type} {Q : Loop X} [AddCommGroup A]
variable (B : Subgroup (Multiplicative (AddAut A)))

def zeroShift : Subgroup (Relabel Q B) where
  carrier := {r | ∀ x, r.shift x = 0}
  one_mem' := fun _ => rfl
  mul_mem' := fun {r s} hr hs x => by
    change r.kernel (s.shift x) + r.shift (s.p x) = 0
    rw [hs, hr, map_zero, add_zero]
  inv_mem' := fun {r} hr x => by
    change -r.kernel.symm (r.shift (r.p.toEquiv.symm x)) = 0
    rw [hr, map_zero, neg_zero]

theorem zeroShift_iff (r : Relabel Q B) : r ∈ zeroShift B ↔ ∀ x, r.shift x = 0 := Iff.rfl

/-- List the pure quotient and kernel changes of coordinates. -/
def zeroShiftList (ps : List (Iso Q Q)) (bs : List B) : List (zeroShift (Q := Q) B) :=
  ps.flatMap fun p => bs.map fun b => ⟨⟨p,b,fun _ => 0,rfl⟩,fun _ => rfl⟩

theorem mem_zeroShiftList (ps : List (Iso Q Q)) (bs : List B)
    (hp : ∀ p : Iso Q Q, p ∈ ps) (hb : ∀ b : B, b ∈ bs) (r : zeroShift B) :
    r ∈ zeroShiftList B ps bs := by
  rcases r with ⟨⟨p,b,t,ht⟩,hr⟩
  have he : t = fun _ => 0 := funext hr
  subst t
  exact List.mem_flatMap.mpr ⟨p,hp p,List.mem_map.mpr ⟨b,hb b,rfl⟩⟩

end NilpotentLoops.Relabel

namespace NilpotentLoops.Cochain

open Function

variable {X A : Type} {Q : Loop X} [Fintype X] [AddCommGroup A]
variable {B : Subgroup (Multiplicative (AddAut A))}

theorem normalizedScan_spec (key : Cochain Q A → Nat) (hi : Injective key)
    (gs : List (Relabel.zeroShift (Q := Q) B)) (hg : ∀ g, g ∈ gs)
    (good : Cochain Q A → Bool)
    (hgood : ∀ (h k : Cochain Q A), OrbitCatalog.SameOrbit (G := Relabel Q B) h k →
      good h = good k)
    (xs : List (Cochain Q A)) (hx : ∀ h, h ∈ xs ↔ h.RowNormalized)
    (hn : Bijective (fun a : A => Fintype.card X • a)) :
    let reps := OrbitCatalog.runFast key gs good xs
    (∀ r ∈ reps, good r = true) ∧
    reps.Pairwise (fun x y => ¬ OrbitCatalog.SameOrbit (G := Relabel Q B) x y) ∧
    (∀ x, good x = true → ∃ r ∈ reps, OrbitCatalog.SameOrbit (G := Relabel Q B) x r) := by
  dsimp only
  rw [OrbitCatalog.runFast_eq]
  have hsub : ∀ x ∈ OrbitCatalog.run key gs good xs, x ∈ xs := by
    unfold OrbitCatalog.run
    have hstep (ys : List (Cochain Q A)) (s : OrbitCatalog.State (Cochain Q A)) :
        ∀ x ∈ (ys.foldl (OrbitCatalog.step key gs good) s).reps, x ∈ s.reps ∨ x ∈ ys := by
      induction ys generalizing s with
      | nil => simp
      | cons y ys ih =>
        intro x hx
        obtain h | h := ih _ x hx
        · simp only [OrbitCatalog.step] at h
          split at h
          · rcases List.mem_cons.mp h with rfl | h
            · exact Or.inr (List.mem_cons_self ..)
            · exact Or.inl h
          · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem _ h)
    intro x hx
    exact (hstep xs ⟨0,[]⟩ x hx).resolve_left (by simp)
  obtain ⟨h₁,h₂,h₃⟩ := OrbitCatalog.run_spec key hi gs hg good xs
  refine ⟨h₁, ?_, ?_⟩
  · rw [List.pairwise_iff_get] at h₂ ⊢
    intro i j hij horb
    obtain ⟨r,hr⟩ := horb
    have hi' := (hx _).mp (hsub _ (List.get_mem _ i))
    have hj' := (hx _).mp (hsub _ (List.get_mem _ j))
    have hz : r ∈ Relabel.zeroShift (Q := Q) B := zero_shift_of_rows hn.1 _ _ hj' hi' r hr
    exact h₂ i j hij ⟨⟨r,hz⟩,hr⟩
  · intro x hxg
    obtain ⟨r,hr⟩ := exists_rowNormalized hn.2 B x
    have horb : OrbitCatalog.SameOrbit (G := Relabel Q B) (r.push x) x := ⟨r,rfl⟩
    obtain ⟨k,hk,⟨s,hs⟩⟩ := h₃ _ ((hx _).mpr hr) ((hgood _ _ horb).trans hxg)
    have hs' : OrbitCatalog.SameOrbit (G := Relabel Q B) (r.push x) k := ⟨s.val,hs⟩
    exact ⟨k,hk,(MulAction.orbitRel _ _).trans ((MulAction.orbitRel _ _).symm horb) hs'⟩

end NilpotentLoops.Cochain

namespace NilpotentLoops.Cochain

open scoped BigOperators

variable {X A : Type} {Q : Loop X} [Fintype X] [DecidableEq X] [AddCommGroup A]
variable {n k : Nat}

/-- After normalization the first nonidentity column is determined by the
remaining columns. -/
def fromRowCells (l : PointLabels Q.one (n+1)) (v : Fin (n+1) → Fin n → A) :
    Cochain Q A :=
  cellsEquiv.symm fun xy =>
    let u := v (l.outside xy.1)
    Fin.cases (-(∑ j, u j)) u (l.outside xy.2)

omit [Fintype X] in
theorem fromRowCells_value (l : PointLabels Q.one (n+1)) (v : Fin (n+1) → Fin n → A)
    (x y : {x : X // x ≠ Q.one}) :
    (fromRowCells l v).eval x.1 y.1 =
      Fin.cases (-(∑ j, v (l.outside x) j)) (v (l.outside x)) (l.outside y) := by
  let e := cellsEquiv (Q := Q) (A := A)
  let f : {x : X // x ≠ Q.one} × {x : X // x ≠ Q.one} → A := fun xy =>
    let u := v (l.outside xy.1)
    Fin.cases (-(∑ j, u j)) u (l.outside xy.2)
  change e (e.symm f) (x,y) = f (x,y)
  exact congrFun (e.apply_symm_apply f) (x,y)

omit [DecidableEq X] in
theorem rowSum_outside (l : PointLabels Q.one (n+1)) (h : Cochain Q A) (x : X) :
    h.rowSum x = ∑ j, h.eval x (l.outside.symm j).1 := by
  have h0 : l.equiv.symm 0 = Q.one := l.equiv.symm_apply_eq.mpr l.equiv_one.symm
  unfold rowSum
  rw [← l.equiv.symm.sum_comp (h.eval x)]
  rw [Fin.sum_univ_succ, h0, h.eval_one_right, zero_add]
  rfl

theorem fromRowCells_normalized (l : PointLabels Q.one (n+1)) (v : Fin (n+1) → Fin n → A) :
    (fromRowCells l v).RowNormalized := by
  intro x
  by_cases hx : x = Q.one
  · subst x
    simp [rowSum]
  · rw [rowSum_outside l]
    have hv (j : Fin (n+1)) := fromRowCells_value l v ⟨x,hx⟩ (l.outside.symm j)
    simp_rw [Equiv.apply_symm_apply] at hv
    simp_rw [hv]
    rw [Fin.sum_univ_succ]
    simp

theorem fromRowCells_surj (l : PointLabels Q.one (n+1)) (h : Cochain Q A) (hh : h.RowNormalized) :
    ∃ v, fromRowCells l v = h := by
  let v (i : Fin (n+1)) (j : Fin n) := h.eval (l.outside.symm i).1 (l.outside.symm j.succ).1
  refine ⟨v,cellsEquiv.injective (funext fun xy => ?_)⟩
  change (fromRowCells l v).eval xy.1.1 xy.2.1 = h.eval xy.1.1 xy.2.1
  rw [fromRowCells_value]
  let j := l.outside xy.2
  have he : (l.outside.symm j).1 = xy.2.1 := congrArg Subtype.val (l.outside.symm_apply_apply _)
  rw [← he]
  change Fin.cases (-(∑ j, v (l.outside xy.1) j)) (v (l.outside xy.1)) j =
    h.eval xy.1.1 (l.outside.symm j).1
  refine Fin.cases ?_ (fun d => ?_) j
  · simp only [Fin.cases_zero]
    have hz := hh xy.1.1
    rw [rowSum_outside l, Fin.sum_univ_succ] at hz
    rw [eq_neg_of_add_eq_zero_left hz]
    simp only [v, Equiv.symm_apply_apply]
  · simp only [Fin.cases_succ, v, Equiv.symm_apply_apply]

def rowCellsCode (a : A ≃ Fin k) : (Fin (n+1) → Fin n → A) ≃ Fin (k^((n+1)*n)) :=
  ((Equiv.curry _ _ _).symm.trans (Equiv.arrowCongr finProdFinEquiv a)).trans (digits k _)

def rowNormalizedArrays (l : PointLabels Q.one (n+1)) (a : A ≃ Fin k) : List (Cochain Q A) :=
  (List.finRange (k^((n+1)*n))).map fun i => fromRowCells l ((rowCellsCode a).symm i)

theorem mem_rowNormalizedArrays (l : PointLabels Q.one (n+1)) (a : A ≃ Fin k) (h : Cochain Q A) :
    h ∈ rowNormalizedArrays l a ↔ h.RowNormalized := by
  constructor
  · intro hh
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hh
    exact fromRowCells_normalized _ _
  · intro hh
    obtain ⟨v,rfl⟩ := fromRowCells_surj l h hh
    exact List.mem_map.mpr ⟨rowCellsCode a v,List.mem_finRange _,
      congrArg (fromRowCells l) ((rowCellsCode a).symm_apply_apply v)⟩

end NilpotentLoops.Cochain

namespace NilpotentLoops.Cochain

open Function

variable {X A : Type} {Q : Loop X} [Fintype X] [DecidableEq X] [AddCommGroup A]
variable {B : Subgroup (Multiplicative (AddAut A))} {n k : Nat}

def normalizedCatalogue (q : PointLabels Q.one (n+1)) (a : A ≃ Fin k)
    (ps : List (Iso Q Q)) (bs : List B) (good : Cochain Q A → Bool) : List (Cochain Q A) :=
  OrbitCatalog.runFast (fun h => (code q a h).val) (Relabel.zeroShiftList B ps bs) good
    (rowNormalizedArrays q a)

theorem normalizedCatalogue_spec (q : PointLabels Q.one (n+1)) (a : A ≃ Fin k)
    (ps : List (Iso Q Q)) (bs : List B) (hp : ∀ p, p ∈ ps) (hb : ∀ b, b ∈ bs)
    (good : Cochain Q A → Bool)
    (hgood : ∀ (h j : Cochain Q A), OrbitCatalog.SameOrbit (G := Relabel Q B) h j →
      good h = good j)
    (hn : Bijective (fun v : A => Fintype.card X • v)) :
    let reps := normalizedCatalogue q a ps bs good
    (∀ r ∈ reps, good r = true) ∧
    reps.Pairwise (fun x y => ¬ OrbitCatalog.SameOrbit (G := Relabel Q B) x y) ∧
    (∀ x, good x = true → ∃ r ∈ reps, OrbitCatalog.SameOrbit (G := Relabel Q B) x r) :=
  normalizedScan_spec _ (fun _ _ h => (code q a).injective (Fin.ext h)) _
    (Relabel.mem_zeroShiftList B ps bs hp hb) good hgood _ (mem_rowNormalizedArrays q a) hn

end NilpotentLoops.Cochain
