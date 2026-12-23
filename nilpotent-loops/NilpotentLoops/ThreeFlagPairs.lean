module

public import NilpotentLoops.RowNormalization
public import NilpotentLoops.FastFlagMatrices
public import NilpotentLoops.RoundFourEval

/-! In a binary extension of C₃, row sums fix the section uniquely.
The two nonidentity rows are then described by two binary vectors. -/

@[expose] public section

namespace NilpotentLoops.RoundFour.ThreeFlagPairs

open Loop FixedSystem Function
open scoped BigOperators

abbrev V := Kernel 2 3
abbrev PairCode := Fin 8 × Fin 8

def vec : Fin 8 ≃ V := (digits 2 3).symm

def rep (a b : V) : Cochain (cyc 3) V where
  eval x y := if x = 0 ∨ y = 0 then 0 else if x = 1 then a else b
  left_zero _ := by change (if (0 : ZMod 3) = 0 ∨ _ then _ else _) = _; simp
  right_zero _ := by change (if _ ∨ (0 : ZMod 3) = 0 then _ else _) = _; simp

def codeRep (c : PairCode) : Cochain (cyc 3) V := rep (vec c.1) (vec c.2)

theorem vec_double (v : V) : v + v = 0 := by
  ext i
  exact (by decide : ∀ x : ZMod 2, x + x = 0) (v i)

private theorem sum_rows (h : Cochain (cyc 3) V) (x : ZMod 3) :
    h.rowSum x = h.eval x 1 + h.eval x 2 := by
  have he := Fin.sum_univ_three (h.eval x)
  change (∑ y : Fin 3, h.eval x y) = _
  rw [he]
  change h.eval x (cyc 3).one + h.eval x 1 + h.eval x 2 = _
  rw [h.eval_one_right,zero_add]

theorem rep_normalized (a b : V) : (rep a b).RowNormalized := by
  intro x
  rw [sum_rows]
  fin_cases x
  · change (0 : V) + 0 = 0
    exact zero_add _
  · exact vec_double a
  · exact vec_double b

theorem rep_cover (h : Cochain (cyc 3) V) (hh : h.RowNormalized) :
    h = rep (h.eval 1 1) (h.eval 2 1) := by
  have hcol (x : ZMod 3) : h.eval x 2 = h.eval x 1 := by
    have he := hh x
    rw [sum_rows] at he
    exact add_left_cancel (he.trans (vec_double _).symm)
  apply Cochain.ext
  intro x y
  fin_cases x <;> fin_cases y
  · exact h.eval_one_left _
  · exact h.eval_one_left _
  · exact h.eval_one_left _
  · exact h.eval_one_right _
  · rfl
  · exact hcol _
  · exact h.eval_one_right _
  · rfl
  · exact hcol _

theorem rep_injective : Injective codeRep := by
  intro c d he
  apply Prod.ext <;> apply vec.injective
  · exact congrArg (fun h : Cochain (cyc 3) V => h.eval 1 1) he
  · exact congrArg (fun h : Cochain (cyc 3) V => h.eval 2 1) he

private theorem scalarThree (v : V) : Fintype.card (ZMod 3) • v = v := by
  change 3 • v = v
  calc
    3 • v = (2 + 1 : Nat) • v := rfl
    _ = v := by rw [add_nsmul, two_nsmul, one_nsmul, vec_double, zero_add]

private def inversion : Iso (cyc 3) (cyc 3) where
  toEquiv := Equiv.swap 1 2
  map_one := by decide
  map_mul := by decide

private theorem nonzero_images (p : Iso (cyc 3) (cyc 3)) :
    (p 1 = 1 ∧ p 2 = 2) ∨ (p 1 = 2 ∧ p 2 = 1) := by
  have h0 : p 0 = 0 := p.map_one
  have h1 : p 1 ≠ 0 := fun he => (by decide : (1 : ZMod 3) ≠ 0)
    (p.toEquiv.injective (he.trans h0.symm))
  have h2 : p 2 ≠ 0 := fun he => (by decide : (2 : ZMod 3) ≠ 0)
    (p.toEquiv.injective (he.trans h0.symm))
  have hne : p 1 ≠ p 2 := fun he => (by decide : (1 : ZMod 3) ≠ 2) (p.toEquiv.injective he)
  exact (by decide : ∀ x y : ZMod 3, x ≠ 0 → y ≠ 0 → x ≠ y →
    (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1)) _ _ h1 h2 hne

def images {s : List Nat} (b : flagGroup 3 s) (c : PairCode) (flip : Bool) : PairCode :=
  let β := Multiplicative.toAdd b.1
  let x := vec.symm (β (vec c.1))
  let y := vec.symm (β (vec c.2))
  if flip then (y,x) else (x,y)

theorem images_orbit {s : List Nat} (b : flagGroup 3 s) (c : PairCode) (flip : Bool) :
    OrbitCatalog.SameOrbit (G := Relabel (cyc 3) (flagGroup 3 s))
      (codeRep (images b c flip)) (codeRep c) := by
  let p := if flip then inversion else Iso.refl (cyc 3)
  let r : Relabel (cyc 3) (flagGroup 3 s) := ⟨p,b,fun _ => 0,rfl⟩
  refine ⟨r,Cochain.ext _ _ ?_⟩
  intro x y
  obtain ⟨x,rfl⟩ := p.toEquiv.surjective x
  obtain ⟨y,rfl⟩ := p.toEquiv.surjective y
  change (r.push (codeRep c)).eval (r.p x) (r.p y) = _
  rw [Relabel.push_eval]
  have ht (z : ZMod 3) : r.shift z = 0 := rfl
  simp only [ht, add_zero, sub_zero]
  change Multiplicative.toAdd b.1 ((codeRep c).eval x y) =
    (codeRep (images b c flip)).eval (p x) (p y)
  cases flip <;>
    simp only [images, codeRep, Bool.false_eq_true, ite_false, ite_true, Equiv.apply_symm_apply] <;>
    fin_cases x <;> fin_cases y <;>
    first | exact map_zero (Multiplicative.toAdd b.1) | rfl

def vecGrade (s : List Nat) (a : V) : Nat :=
  (if a = 0 then 1 else 0) + (s.filter fun d => decide (a ∈ coordinatePrefix 3 d)).length

private theorem grade_eq {s : List Nat} (b : flagGroup 3 s) (a : V) :
    vecGrade s (Multiplicative.toAdd b.1 a) = vecGrade s a := by
  have hf : (s.filter fun d => decide (Multiplicative.toAdd b.1 a ∈ coordinatePrefix 3 d)) =
      s.filter fun d => decide (a ∈ coordinatePrefix 3 d) := by
    apply List.filter_congr
    intro d hd
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hd
    rw [← hi]
    exact decide_eq_decide.mpr (b.2 i a)
  let β := Multiplicative.toAdd b.1
  have hz : β a = 0 ↔ a = 0 :=
    ⟨fun h => β.injective (h.trans β.map_zero.symm),fun h => h ▸ β.map_zero⟩
  simp only [vecGrade, hf, show Multiplicative.toAdd b.1 a = 0 ↔ a = 0 from hz]

def pairGrade (s : List Nat) (c : PairCode) : Nat × Nat × Nat :=
  let x := vec c.1
  let y := vec c.2
  (min (vecGrade s x) (vecGrade s y), max (vecGrade s x) (vecGrade s y), vecGrade s (x+y))

theorem grade_of_orbit (s : List Nat) (c d : PairCode)
    (he : OrbitCatalog.SameOrbit (G := Relabel (cyc 3) (flagGroup 3 s))
      (codeRep c) (codeRep d)) : pairGrade s c = pairGrade s d := by
  obtain ⟨r,hr⟩ := he
  change r.push (codeRep d) = codeRep c at hr
  have hscalar : Injective (fun a : V => Fintype.card (ZMod 3) • a) := by
    intro x y hxy
    simpa only [scalarThree] using hxy
  have hs := Cochain.zero_shift_of_rows hscalar (codeRep d) (codeRep c)
    (rep_normalized _ _) (rep_normalized _ _) r hr
  have h (x y : ZMod 3) : (codeRep c).eval (r.p x) (r.p y) = r.kernel ((codeRep d).eval x y) := by
    rw [← hr, Relabel.push_eval, hs, hs, hs, add_zero, sub_zero, sub_zero]
  rcases nonzero_images r.p with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · have h₁ := h 1 1
    have h₂ := h 2 1
    rw [h1] at h₁
    rw [h2,h1] at h₂
    change vec c.1 = Multiplicative.toAdd r.b.1 (vec d.1) at h₁
    change vec c.2 = Multiplicative.toAdd r.b.1 (vec d.2) at h₂
    simp only [pairGrade, h₁, h₂, ← map_add, grade_eq]
  · have h₁ := h 1 1
    have h₂ := h 2 1
    rw [h1] at h₁
    rw [h2,h1] at h₂
    change vec c.2 = Multiplicative.toAdd r.b.1 (vec d.1) at h₁
    change vec c.1 = Multiplicative.toAdd r.b.1 (vec d.2) at h₂
    have hsum : vec c.1 + vec c.2 = Multiplicative.toAdd r.b.1 (vec d.1 + vec d.2) := by
      rw [h₁, h₂, map_add, add_comm]
    unfold pairGrade
    dsimp only
    rw [hsum]
    simp only [h₁, h₂, grade_eq, min_comm, max_comm]

def hits (s : List Nat) (src dst : PairCode) (move : Fin 512 × Bool) : Prop :=
  match matrixCandidateFast s ((columnCode 3).symm move.1) with
  | none => False
  | some g => images g src move.2 = dst

instance hitsDecidable (s : List Nat) (src dst : PairCode) (move : Fin 512 × Bool) :
    Decidable (hits s src dst move) := by
  unfold hits
  split <;> infer_instance

theorem hits_orbit {s : List Nat} {src dst : PairCode} {move : Fin 512 × Bool}
    (h : hits s src dst move) :
    OrbitCatalog.SameOrbit (G := Relabel (cyc 3) (flagGroup 3 s))
      (codeRep dst) (codeRep src) := by
  unfold hits at h
  split at h
  · contradiction
  · rw [← h]
    exact images_orbit _ _ _

theorem count_of_reps (s : List Nat) (rs : List PairCode)
    (hd : (rs.map (pairGrade s)).Nodup)
    (hc : ∀ a : PairCode, ∃ (c : PairCode) (_ : c ∈ rs) (move : Fin 512 × Bool), hits s c a move) :
    threeBinary 3 s = rs.length := by
  let l := PointLabels.zmod 2
  refine (binaryCount_eq_card (Q := cyc 3) l (AutEnumeration.literal (cyc 3) l) 3 s).trans ?_
  let G := Relabel (cyc 3) (flagGroup 3 s)
  let q (i : Fin rs.length) : Cochain.MarkedClasses (Q := cyc 3) (flagGroup 3 s) :=
    Quotient.mk _ (codeRep (rs[i]))
  have hq : Bijective q := by
    constructor
    · intro i j he
      apply Fin.ext
      have h := grade_of_orbit s (rs.get i) (rs.get j) (Quotient.exact he)
      let si : Fin (rs.map (pairGrade s)).length := ⟨i.val,by simpa only [List.length_map] using i.isLt⟩
      let sj : Fin (rs.map (pairGrade s)).length := ⟨j.val,by simpa only [List.length_map] using j.isLt⟩
      have hij : (rs.map (pairGrade s)).get si = (rs.map (pairGrade s)).get sj := by
        simpa only [List.get_eq_getElem, List.getElem_map, si, sj] using h
      have hh : si = sj := hd.injective_get hij
      exact congrArg (fun k : Fin (rs.map (pairGrade s)).length => k.val) hh
    · intro cc
      refine Quotient.inductionOn cc fun h => ?_
      have hscalar : Surjective (fun a : V => Fintype.card (ZMod 3) • a) := fun a => ⟨a,scalarThree a⟩
      obtain ⟨r,hr⟩ := Cochain.exists_rowNormalized hscalar (flagGroup 3 s) h
      let a : PairCode := (vec.symm ((r.push h).eval 1 1), vec.symm ((r.push h).eval 2 1))
      have hz : codeRep a = r.push h := by
        simp only [codeRep, a, Equiv.apply_symm_apply]
        exact (rep_cover _ hr).symm
      obtain ⟨c,hm,move,hh⟩ := hc a
      obtain ⟨i,hi⟩ := List.mem_iff_get.mp hm
      refine ⟨i,Quotient.sound ?_⟩
      change OrbitCatalog.SameOrbit (G := G) (codeRep (rs.get i)) h
      rw [hi]
      have he := hits_orbit hh
      rw [hz] at he
      exact (MulAction.orbitRel G _).trans ((MulAction.orbitRel G _).symm he) ⟨r,rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective q hq)).symm.trans (Nat.card_fin _)

end NilpotentLoops.RoundFour.ThreeFlagPairs
