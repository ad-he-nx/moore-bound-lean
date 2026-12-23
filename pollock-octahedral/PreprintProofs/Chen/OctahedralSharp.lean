module

/- Adapted from Chen Yanxi, pollock-octahedral-conjecture, Apache-2.0.
Qualified imports. The large five-term section of OctahedralFinite is omitted. -/
public import PreprintProofs.Chen.OctahedralFinite
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section


set_option autoImplicit false

namespace Octahedral

/-- An explicit sum at the transition to the covering construction. -/
theorem at_threshold :
    2^80 = octahedral 67108864 + octahedral 18296747 + octahedral 82366549 +
      octahedral 33381279 + octahedral 67282017 + octahedral 67108846 +
      octahedral 67108882 := by
  decide +kernel

/-- Six summands do not suffice even with zero allowed. -/
theorem six_fail : ¬ ∃ k : Fin 6 → ℕ, 17 = ∑ j, octahedral (k j) := by
  rintro ⟨k,he⟩
  have sm (j : Fin 6) : k j < 3 := by
    have h : octahedral (k j) ≤ ∑ i, octahedral (k i) :=
      Finset.single_le_sum (f := fun i => octahedral (k i))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    by_contra! h'
    have hh := mono_oct h'
    change 19 ≤ _ at hh
    omega
  have h := (mask_spec octahedral 3 6 17).mpr ⟨k,sm,he⟩
  exact (by decide +kernel : (iter octahedral 3 6).testBit 17 ≠ true) h

theorem small_positive_iff {n : ℕ} (hn : n ≤ 250) :
    Positive 7 n ↔ (iter posval 7 7).testBit n = true := by
  rw [mask_spec]
  constructor
  · rintro ⟨k,hk,he⟩
    refine ⟨fun j => k j-1,?_,?_⟩
    · intro j
      have h : octahedral (k j) ≤ ∑ i, octahedral (k i) :=
        Finset.single_le_sum (f := fun i => octahedral (k i))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      by_contra! h'
      have hh := mono_oct (x:=8) (y:=k j) (by omega)
      change 344 ≤ _ at hh
      omega
    · simpa only [posval,Nat.sub_add_cancel (hk _)] using he
  · rintro ⟨k,_,he⟩
    exact ⟨fun j => k j+1,fun j => Nat.succ_pos _,he⟩

def exceptions : Finset ℕ :=
  (Finset.Icc 1 250).filter (fun n => (iter posval 7 7).testBit n = false)

theorem exception_count : exceptions.card = 85 := by
  decide +kernel

theorem exception_iff (n : ℕ) :
    n ∈ exceptions ↔ 1 ≤ n ∧ n ≤ 250 ∧ ¬Positive 7 n := by
  rw [exceptions,Finset.mem_filter,Finset.mem_Icc]
  by_cases hn : n ≤ 250
  · rw [small_positive_iff hn]
    simp [hn]
  simp [hn]

end Octahedral
