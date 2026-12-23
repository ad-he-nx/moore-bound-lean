module

/- Adapted from Chen Yanxi, pollock-octahedral-conjecture, Apache-2.0.
Qualified imports. The large five-term section of OctahedralFinite is omitted. -/
public import PreprintProofs.Chen.OctahedralBase

@[expose] public section


set_option autoImplicit false

namespace Octahedral

def advance (f : ℕ → ℕ) (bits : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => advance f bits i ||| (bits <<< f i)

def iter (f : ℕ → ℕ) (bound : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => advance f (iter f bound k) bound

def posval (i : ℕ) := octahedral (i+1)

theorem pos_gap250_check : (iter posval 7 7).testBit 250 = false := by decide +kernel

theorem pos_early_check :
    (iter posval 29 7 >>> 251) &&& ((1 <<< 13925)-1) = (1 <<< 13925)-1 := by
  decide +kernel

theorem zeros_check :
    (iter octahedral 8 7) &&& ((1 <<< 251)-1) = (1 <<< 251)-1 := by
  decide +kernel

/-- A mask bit is set precisely at a sum, with multiplicity ignored. -/
theorem advance_spec (f : ℕ → ℕ) (bits b n : ℕ) :
    (advance f bits b).testBit n = true ↔
    ∃ j < b, f j ≤ n ∧ bits.testBit (n-f j) = true := by
  induction b with
  | zero => simp [advance]
  | succ b ih =>
    rw [advance,Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,Bool.and_eq_true,
      decide_eq_true_eq,ih]
    constructor
    · rintro (⟨j,hj,h⟩|h)
      · exact ⟨j,by omega,h⟩
      · exact ⟨b,Nat.lt_succ_self _,h⟩
    · rintro ⟨j,hj,h⟩
      by_cases e : j=b
      · subst j; exact Or.inr h
      · exact Or.inl ⟨j,by omega,h⟩

theorem mask_spec (f : ℕ → ℕ) (b k n : ℕ) :
    (iter f b k).testBit n = true ↔
    ∃ t : Fin k → ℕ, (∀ j, t j < b) ∧ n = ∑ j, f (t j) := by
  induction k generalizing n with
  | zero =>
    rw [iter,Nat.testBit_one_eq_true_iff_self_eq_zero]
    constructor
    · rintro rfl
      exact ⟨fun _ => 0, fun j => Fin.elim0 j, by simp⟩
    · rintro ⟨t,_,ht⟩
      simpa using ht
  | succ k ih =>
    rw [iter,advance_spec]
    constructor
    · rintro ⟨a,ha,h1,h2⟩
      obtain ⟨t,ht,h⟩ := (ih _).mp h2
      refine ⟨Fin.cons a t,?_,?_⟩
      · intro j
        cases j using Fin.cases with
        | zero => simpa using ha
        | succ j => simpa using ht j
      · rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero,Fin.cons_succ]
        omega
    · rintro ⟨t,ht,h⟩
      rw [Fin.sum_univ_succ] at h
      exact ⟨t 0,ht 0,by omega,(ih _).mpr
        ⟨fun j => t j.succ,fun j => ht j.succ,by simp only; omega⟩⟩

theorem run_bits {x a b n : ℕ}
    (h : (x >>> a) &&& ((1 <<< b)-1) = (1 <<< b)-1)
    (lo : a ≤ n) (hi : n < a+b) : x.testBit n = true := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le lo
  have hj : j < b := by omega
  have hh := congrArg (fun v : ℕ => v.testBit j) h
  simp only [Nat.shiftLeft_eq,one_mul,Nat.testBit_and,Nat.testBit_two_pow_sub_one,
    Nat.testBit_shiftRight,decide_eq_true hj,Bool.and_true] at hh
  exact hh

theorem small_pos {n : ℕ} (lo : 251 ≤ n) (hi : n < 14176) :
    ∃ k : Fin 7 → ℕ, (∀ j, 0 < k j) ∧ n = ∑ j, octahedral (k j) := by
  obtain ⟨t,_,he⟩ := (mask_spec posval 29 7 n).mp (run_bits pos_early_check lo hi)
  exact ⟨fun j => t j+1,fun j => Nat.succ_pos _,he⟩

theorem small_zero {n : ℕ} (hi : n ≤ 250) :
    ∃ k : Fin 7 → ℕ, n = ∑ j, octahedral (k j) := by
  have h : (iter octahedral 8 7 >>> 0) &&& ((1 <<< 251)-1) = (1 <<< 251)-1 :=
    zeros_check
  obtain ⟨t,_,he⟩ := (mask_spec octahedral 8 7 n).mp (run_bits h (Nat.zero_le _) (by omega))
  exact ⟨t,he⟩

theorem mono_oct {x y : ℕ} (h : x ≤ y) : octahedral x ≤ octahedral y := by
  induction y, h using Nat.le_induction with
  | base => exact le_rfl
  | succ y _ ih => rw [oct_step]; omega

theorem sharp : ¬ ∃ k : Fin 7 → ℕ, (∀ j, 0 < k j) ∧
    250 = ∑ j, octahedral (k j) := by
  rintro ⟨k,hk,he⟩
  have sm (j : Fin 7) : k j ≤ 7 := by
    have h : octahedral (k j) ≤ ∑ i, octahedral (k i) :=
      Finset.single_le_sum (f := fun i => octahedral (k i))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    by_contra! h'
    have hh := mono_oct (x:=8) h'
    change 344 ≤ _ at hh
    omega
  have bit : (iter posval 7 7).testBit 250 = true := by
    refine (mask_spec _ _ _ _).mpr ⟨fun j => k j - 1,?_,?_⟩
    · intro j
      have h := sm j
      simp only
      omega
    · simpa only [posval,Nat.sub_add_cancel (hk _)] using he
  rw [pos_gap250_check] at bit
  contradiction

def Positive (k n : ℕ) : Prop :=
  ∃ t : Fin k → ℕ, (∀ i, 0 < t i) ∧ n = ∑ i, octahedral (t i)

theorem extend_positive {k L U : ℕ} (H : ∀ n, L ≤ n → n ≤ U → Positive k n)
    (a : ℕ) (ha : 2*a*(a+1)+L ≤ U) :
    ∀ n, L+1 ≤ n → n ≤ U+octahedral (a+1) → Positive (k+1) n := by
  induction a with
  | zero =>
    intro n hn ht
    change n ≤ U+1 at ht
    have h := pos_cons (H (n-1) (by omega) (by omega)) 1 (by decide)
    change Positive (k+1) (1+(n-1)) at h
    rwa [show 1+(n-1)=n by omega] at h
  | succ a ih =>
    intro n hlo hhi
    by_cases h : n ≤ U+octahedral (a+1)
    · exact ih (by nlinarith) n hlo h
    · have he := oct_step (a+1)
      have h := pos_cons (H (n-octahedral (a+1+1)) (by omega) (by omega))
        (a+1+1) (by omega)
      rwa [Nat.add_sub_of_le (by omega : octahedral (a+1+1) ≤ n)] at h

end Octahedral
