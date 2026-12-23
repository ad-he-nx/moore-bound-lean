module

public import PreprintProofs.Chen.OctahedralSharp
public import PreprintProofs.Pollock.Result
public import Mathlib.Tactic.FinCases

@[expose] public section


/-! Seven positive octahedral numbers, Theorem 1.
The exceptional set is stated explicitly. -/
namespace Pollock.PositiveDraft
open Octahedral

def exceptions85 : List ℕ := [
  1,2,3,4,5,6,8,9,10,11,13,14,15,16,18,19,20,21,23,24,26,28,29,31,33,34,
  36,38,39,41,44,46,47,49,51,52,54,56,57,59,62,64,67,69,72,74,77,82,85,87,
  90,92,95,99,100,105,110,112,117,123,125,128,130,135,138,143,148,153,161,
  166,171,174,176,178,191,196,201,204,209,212,214,217,219,244,250]

set_option maxHeartbeats 1500000 in
theorem exceptions_exact : exceptions85.toFinset = exceptions := by decide +kernel

theorem exceptions_card : exceptions85.toFinset.card = 85 := by
  rw [exceptions_exact,exception_count]

theorem exception_spec (n : ℕ) :
    n ∈ exceptions85 ↔ 1 ≤ n ∧ n ≤ 250 ∧ ¬Positive 7 n := by
  rw [← List.mem_toFinset,exceptions_exact,exception_iff]

def PosBand (k a b : ℕ) := ∀ n : ℕ, a ≤ n → n ≤ b → Positive k n
def cut : ℕ := 90000000000000000000000000000

theorem six_start : PosBand 6 1509 1000000 := by
  have check : (iter posval 114 6 >>> 1509) &&& ((1 <<< 998492)-1) =
      (1 <<< 998492)-1 := by decide +kernel
  intro n lo hi
  obtain ⟨t,_,he⟩ := (mask_spec posval 114 6 n).mp (run_bits check lo (by omega))
  exact ⟨fun j => t j+1,fun j => Nat.succ_pos _,he⟩

theorem seven_start : PosBand 7 251 236595731 := by
  intro n lo hi
  by_cases a : n < 1510
  · exact small_pos lo (by omega)
  exact extend_positive six_start 706 (by decide) n (by omega) hi

/-- The gap check and all numbers in the four lines of the extension table. -/
theorem finite_from_four (four : PosBand 4 70000000 2999999999) :
    PosBand 7 251 93209219297258917314350907124 := by
  have a : PosBand 5 70000001 37384294710674 := extend_positive four 38274 (by decide)
  have b : PosBand 6 70000002 53876174197239394268 :=
    extend_positive a 4323437 (by decide)
  have c : PosBand 7 70000003 93209219297258917314350907124 :=
    extend_positive b 5190191431 (by decide)
  intro n lo hi
  by_cases e : n ≤ 236595731
  · exact seven_start n lo e
  · exact c n (by omega) hi

theorem exceptional_iff {n d : ℕ} (h : PosBand 7 251 d) (lo : 1 ≤ n) (hi : n ≤ d) :
    ¬ Positive 7 n ↔ n ∈ exceptions85 := by
  rw [exception_spec]
  refine ⟨fun hn => ⟨lo,?_,hn⟩,fun a => a.2.2⟩
  by_contra! hh
  exact hn (h _ hh hi)

theorem classified_start {n : ℕ} (lo : 1 ≤ n) (hi : n ≤ 236595731) :
    ¬ Positive 7 n ↔ n ∈ exceptions85 := exceptional_iff seven_start lo hi

/-- The first example beyond the cutoff, verified without any table. -/
theorem first_large : Positive 7 (cut + 1) := by
  refine ⟨![3914072065,3145167685,1441303739,2193216613,
    1819945883,2423212089,2163259335],?_,?_⟩
  · intro j
    fin_cases j <;> decide
  · simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty]
    decide +kernel

def ExactPositive := ∀ n : ℕ, 1 ≤ n → (¬ Positive 7 n ↔ n ∈ exceptions85)

theorem to_nonnegative (h : ∀ n, 251 ≤ n → Positive 7 n) : Statement := by
  apply statement_iff.mpr
  intro n
  by_cases hi : n ≤ 250
  · obtain ⟨f,eq⟩ := small_zero hi
    exact ⟨f,by simpa only [oct_eq] using eq⟩
  obtain ⟨f,_,eq⟩ := h n (by omega)
  exact ⟨f,by simpa only [oct_eq] using eq⟩

theorem both (four : PosBand 4 70000000 2999999999)
    (tail : ∀ n, cut < n → Positive 7 n) : Statement ∧ ExactPositive := by
  have h (n : ℕ) (lo : 251 ≤ n) : Positive 7 n := by
    rcases le_or_gt n cut with hi | hi
    · exact finite_from_four four _ lo (hi.trans (by decide))
    · exact tail _ hi
  refine ⟨to_nonnegative h,?_⟩
  exact fun n lo => exceptional_iff (d:=n) (fun m l _ => h m l) lo le_rfl

end Pollock.PositiveDraft
