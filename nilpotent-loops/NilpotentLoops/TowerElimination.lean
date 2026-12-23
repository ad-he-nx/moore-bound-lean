module

public import NilpotentLoops.FixedSystems

/-! The upper coefficients depend only on the lower relabeling. Eliminate
them once, retaining a list of original right-hand sides for each residual row. -/

@[expose] public section

namespace NilpotentLoops.Affine

abbrev SymbolicRow (ι : Type*) := Nat × List ι

def specialize {ι : Type*} {n : Nat} (rhs : ι → Bit)
    (row : SymbolicRow ι) : binaryEncoding.Equation n :=
  (row.1, (row.2.map rhs).sum)

def symbolicTail {ι : Type*} (row : SymbolicRow ι) : SymbolicRow ι :=
  (row.1 >>> 1, row.2)

def symbolicEliminate {ι : Type*} (pivot row : SymbolicRow ι) : SymbolicRow ι :=
  if row.1.testBit 0 then ((row.1 ^^^ pivot.1) >>> 1, row.2 ++ pivot.2)
  else symbolicTail row

def project {ι : Type*} : Nat → List (SymbolicRow ι) → Nat × List (List ι)
  | 0, rows => (0, rows.map Prod.snd)
  | n + 1, rows =>
    match rows.find? (fun r => r.1.testBit 0) with
    | none =>
      let remaining := project n (rows.map symbolicTail)
      (remaining.1 + 1, remaining.2)
    | some pivot => project n (rows.map (symbolicEliminate pivot))

theorem specialize_tail {ι : Type*} {n : Nat} (rhs : ι → Bit) (row : SymbolicRow ι) :
    specialize (n := n) rhs (symbolicTail row) =
      (binaryEncoding.tail (n := n) (specialize (n := n+1) rhs row).1,
        (specialize (n := n+1) rhs row).2) := rfl

theorem specialize_eliminate {ι : Type*} {n : Nat} (rhs : ι → Bit)
    (pivot row : SymbolicRow ι) (hp : pivot.1.testBit 0 = true) :
    specialize (n := n) rhs (symbolicEliminate pivot row) =
      (binaryEncoding.eliminate (specialize (n := n+1) rhs pivot)
        [specialize (n := n+1) rhs row]).head (by simp [Encoding.eliminate]) := by
  rcases row with ⟨mask, entries⟩
  rcases pivot with ⟨p, ps⟩
  change p.testBit 0 = true at hp
  have one_ne : (1 : Bit) ≠ 0 := by decide
  change specialize (n := n) rhs (symbolicEliminate (p,ps) (mask,entries)) =
    ((if toBit (mask.testBit 0) / toBit (p.testBit 0) = 0 then mask >>> 1
      else (mask >>> 1) ^^^ (p >>> 1)),
      (entries.map rhs).sum -
        toBit (mask.testBit 0) / toBit (p.testBit 0) * (ps.map rhs).sum)
  cases hr : mask.testBit 0 <;>
    simp only [symbolicEliminate, symbolicTail, specialize, hp, hr,
      toBit_true, toBit_false, div_one, zero_mul, one_mul, sub_zero, ite_true, Bool.false_eq_true,
      ite_false, one_ne, Nat.shiftRight_xor_distrib, List.map_append, List.sum_append, bit_sub_eq_add] <;> rfl

theorem project_count {ι : Type*} (rhs : ι → Bit) (n : Nat)
    (rows : List (SymbolicRow ι)) :
    binaryEncoding.count n (rows.map (specialize rhs)) =
      2 ^ (project n rows).1 *
        (if (project n rows).2.all (fun f => (f.map rhs).sum == 0) then 1 else 0) := by
  induction n generalizing rows with
  | zero =>
    simp only [project, Encoding.count, pow_zero, one_mul, List.all_map, Function.comp_def, specialize]
  | succ n ih =>
    have hpred : (fun r : SymbolicRow ι =>
        binaryEncoding.coefficient (n := n+1) (specialize (n := n+1) rhs r).1 0 != 0) =
        (fun r : SymbolicRow ι => r.1.testBit 0) := by
      funext r
      change (toBit (r.1.testBit 0) != 0) = r.1.testBit 0
      cases r.1.testBit 0 <;> decide
    rw [Encoding.count, project, List.find?_map]
    rw [show (fun r => (binaryEncoding.coefficient (n := n+1) r.1 0 != 0)) ∘
      specialize (n := n+1) rhs = _ from hpred]
    cases hfind : rows.find? (fun r => r.1.testBit 0) with
    | none =>
      have hdrop : binaryEncoding.drop (rows.map (specialize (n := n+1) rhs)) =
          (rows.map symbolicTail).map (specialize (n := n) rhs) := by
        simp only [Encoding.drop, List.map_map, Function.comp_def]
        apply List.map_congr_left
        intro r _
        exact (specialize_tail rhs r).symm
      rw [Option.map_none, hdrop, ih]
      have hc : Fintype.card Bit = 2 := by decide
      simp only [hc]
      rw [pow_succ, ← Nat.mul_assoc, Nat.mul_comm 2 (2 ^ _), Nat.mul_assoc]
    | some pivot =>
      have hp := List.find?_some hfind
      have helim : binaryEncoding.eliminate (specialize (n := n+1) rhs pivot)
          (rows.map (specialize (n := n+1) rhs)) =
          (rows.map (symbolicEliminate pivot)).map (specialize (n := n) rhs) := by
        simp only [Encoding.eliminate, List.map_map, Function.comp_def]
        apply List.map_congr_left
        intro r _
        exact (specialize_eliminate rhs pivot r hp).symm
      simp only [Option.map_some]
      change binaryEncoding.count n (binaryEncoding.eliminate (specialize rhs pivot)
        (rows.map (specialize rhs))) = _
      rw [helim, ih]

namespace PackedBinary

/-- The right-hand side occupies bit zero. Skipping a column therefore
requires no change to the stored rows. -/
def pack (r : Nat × Bit) : Nat := (r.1 <<< 1) ||| (if r.2 = 0 then 0 else 1)

def view (n column r : Nat) : binaryEncoding.Equation n :=
  (r >>> (column+1), toBit (r.testBit 0))

def step (column pivot row : Nat) : Nat :=
  if row.testBit (column+1) then row ^^^ pivot else row

def run : Nat → Nat → List Nat → Nat
  | 0, _, rows => if rows.all (fun r => !r.testBit 0) then 1 else 0
  | n+1, c, rows =>
    match rows.find? (fun r => r.testBit (c+1)) with
    | none => 2 * run n (c+1) rows
    | some pivot => run n (c+1) ((rows.map (step c pivot)).filter (· != 0))

theorem view_pack (n : Nat) (r : Nat × Bit) : view n 0 (pack r) = r := by
  rcases r with ⟨mask,b⟩
  have h := (by decide : ∀ b : Bit, b = 0 ∨ b = 1) b
  have h10 : (1 : Bit) ≠ 0 := by decide
  rcases h with rfl | rfl
  all_goals
    apply Prod.ext
    · simp [view, pack, h10, Nat.shiftRight_or_distrib]; rfl
    · simp [view, pack, h10]

theorem view_step (n c pivot row : Nat) (hp : pivot.testBit (c+1) = true) :
    view n (c+1) (step c pivot row) =
      (binaryEncoding.eliminate (view (n+1) c pivot) [view (n+1) c row]).head
        (by simp [Encoding.eliminate]) := by
  have h10 : (1 : Bit) ≠ 0 := by decide
  change ((step c pivot row) >>> ((c+1)+1), toBit ((step c pivot row).testBit 0)) =
    ((if toBit ((row >>> (c+1)).testBit 0) / toBit ((pivot >>> (c+1)).testBit 0) = 0 then
        (row >>> (c+1)) >>> 1
      else ((row >>> (c+1)) >>> 1) ^^^ ((pivot >>> (c+1)) >>> 1)),
      toBit (row.testBit 0) -
        toBit ((row >>> (c+1)).testBit 0) / toBit ((pivot >>> (c+1)).testBit 0) *
          toBit (pivot.testBit 0))
  cases hr : row.testBit (c+1) <;>
    simp only [step, hr, hp, Nat.testBit_shiftRight, Nat.add_zero, toBit_true, toBit_false,
      div_one, zero_mul, one_mul, sub_zero, ite_true, Bool.false_eq_true, ite_false,
      h10, ← Nat.shiftRight_add, Nat.shiftRight_xor_distrib, Nat.testBit_xor,
      toBit_xor, bit_sub_eq_add]

theorem filtered_count (n c : Nat) (rows : List Nat) :
    binaryEncoding.count n ((rows.filter (· != 0)).map (view n c)) =
      binaryEncoding.count n (rows.map (view n c)) := by
  rw [binaryEncoding.count_eq_card, binaryEncoding.count_eq_card]
  apply Nat.card_congr (Equiv.subtypeEquivRight _)
  intro x
  constructor
  · intro hx r hr
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
    by_cases hs0 : s = 0
    · subst s
      simp only [view, Nat.zero_shiftRight, Nat.zero_testBit, toBit_false]
      exact sparseBinary.dot_zero (n := n) x
    · exact hx _ (List.mem_map.mpr ⟨s,List.mem_filter.mpr ⟨hs, by simp [hs0]⟩,rfl⟩)
  · intro hx r hr
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
    exact hx _ (List.mem_map.mpr ⟨s,(List.mem_filter.mp hs).1,rfl⟩)

theorem run_eq_count (n c : Nat) (rows : List Nat) :
    run n c rows = binaryEncoding.count n (rows.map (view n c)) := by
  induction n generalizing c rows with
  | zero =>
    rw [run, Encoding.count, List.all_map]
    have he : (rows.all fun r => !r.testBit 0) =
        rows.all ((fun r => r.2 == 0) ∘ view 0 c) := List.all_congr rfl (fun a => by
      change (!a.testBit 0) = (toBit (a.testBit 0) == 0)
      cases a.testBit 0 <;> decide)
    rw [he]
  | succ n ih =>
    rw [run, Encoding.count, List.find?_map]
    have he : ((fun r => binaryEncoding.coefficient (n := n+1) r.1 0 != 0) ∘ view (n+1) c) =
        (fun r => r.testBit (c+1)) := by
      funext r
      change (toBit ((r >>> (c+1)).testBit 0) != 0) = _
      rw [Nat.testBit_shiftRight, Nat.add_zero]
      cases r.testBit (c+1) <;> decide
    rw [he]
    cases hfind : rows.find? (fun r => r.testBit (c+1)) with
    | none =>
      have hdrop : binaryEncoding.drop (rows.map (view (n+1) c)) =
          rows.map (view n (c+1)) := by
        simp only [Encoding.drop, List.map_map, Function.comp_def]
        apply List.map_congr_left
        intro r _
        change ((r >>> (c+1)) >>> 1, toBit (r.testBit 0)) = _
        rw [← Nat.shiftRight_add]
        rfl
      rw [Option.map_none, hdrop, ih]
      rfl
    | some p =>
      have hp := List.find?_some hfind
      have helim : binaryEncoding.eliminate (view (n+1) c p)
          (rows.map (view (n+1) c)) = (rows.map (step c p)).map (view n (c+1)) := by
        simp only [Encoding.eliminate, List.map_map, Function.comp_def]
        apply List.map_congr_left
        intro r _
        exact (view_step n c p r hp).symm
      simp only [Option.map_some]
      change run n (c+1) ((rows.map (step c p)).filter (· != 0)) =
        binaryEncoding.count n (binaryEncoding.eliminate (view (n+1) c p) (rows.map (view (n+1) c)))
      rw [ih, filtered_count, helim]

def count (n : Nat) (rows : List (Nat × Bit)) : Nat :=
  run n 0 ((rows.map pack).filter (· != 0))

theorem count_eq_count (n : Nat) (rows : List (Nat × Bit)) :
    count n rows = binaryEncoding.count n rows := by
  rw [count, run_eq_count, filtered_count]
  congr 1
  rw [List.map_map]
  exact List.map_id'' (view_pack n) rows

end PackedBinary

end NilpotentLoops.Affine
