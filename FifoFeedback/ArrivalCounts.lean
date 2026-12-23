module

public import FifoFeedback.InitialZeros
public import FifoFeedback.CountMonotonicity

@[expose] public section


/-! # Arrival schedules and slot counts -/

namespace FifoFeedback

open MeasureTheory Set
open scoped ENNReal BigOperators

noncomputable def arrivalsThrough (t : ℕ) (a : Schedule) : ℕ := by
  classical
  exact if h : ∃ i, t < a i then Nat.find h else 0

theorem arrivalsThrough_eq {a : Schedule} (_hm : Monotone a) {t n : ℕ}
    (hn : t < a n) (hp : ∀ i < n, a i ≤ t) :
    arrivalsThrough t a = n := by
  classical
  have he : ∃ i, t < a i := ⟨n, hn⟩
  rw [arrivalsThrough, dif_pos he]
  apply le_antisymm (Nat.find_min' he hn)
  by_contra! h
  exact (not_lt_of_ge (hp _ h)) (Nat.find_spec he)

theorem arrivalsThrough_measurable (t : ℕ) : Measurable (arrivalsThrough t) := by
  classical
  apply measurable_to_countable'
  intro n
  have he (i : ℕ) : MeasurableSet {a : Schedule | t < a i} :=
    (measurable_pi_apply i) ((Ioi t : Set ℕ).to_countable.measurableSet)
  have H (n : ℕ) :
      MeasurableSet {a : Schedule | t < a n ∧ ∀ i < n, a i ≤ t} := by
    have hset : {a : Schedule | t < a n ∧ ∀ i < n, a i ≤ t} =
        {a : Schedule | t < a n} ∩ ⋂ i : Fin n, {a : Schedule | ¬ t < a i.val} := by
      ext a
      simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, not_lt]
      exact and_congr_right (fun _ => ⟨fun h i => h _ i.isLt, fun h i hi => h ⟨i, hi⟩⟩)
    rw [hset]
    exact (he n).inter (MeasurableSet.iInter (fun i => (he i.val).compl))
  have he' : MeasurableSet {a : Schedule | ¬ ∃ i, t < a i} := by
    have hset : {a : Schedule | ∃ i, t < a i} = ⋃ i : ℕ, {a : Schedule | t < a i} := by
      ext a
      simp
    rw [← Set.compl_ofPred, hset]
    exact (MeasurableSet.iUnion he).compl
  have hset : arrivalsThrough t ⁻¹' {n} =
      {a : Schedule | t < a n ∧ ∀ i < n, a i ≤ t} ∪
        (if n = 0 then {a : Schedule | ¬ ∃ i, t < a i} else ∅) := by
    ext a
    by_cases h : ∃ i, t < a i
    · rw [mem_preimage, mem_singleton_iff, arrivalsThrough, dif_pos h]
      have heq : Nat.find h = n ↔ t < a n ∧ ∀ i < n, a i ≤ t := by
        constructor
        · rintro rfl
          exact ⟨Nat.find_spec h, fun i hi => not_lt.mp (Nat.find_min h hi)⟩
        · rintro ⟨hn, hpre⟩
          apply le_antisymm (Nat.find_min' h hn)
          by_contra! hl
          exact (not_lt_of_ge (hpre _ hl)) (Nat.find_spec h)
      by_cases h0 : n = 0 <;> simp [h0, h, heq]
    · have hh (i : ℕ) : ¬ t < a i := fun hi => h ⟨i, hi⟩
      by_cases h0 : n = 0 <;> simp [arrivalsThrough, h0, hh, eq_comm, fun i => le_of_not_gt (hh i)]
  rw [hset]
  exact (H n).union (by split <;> simp_all)

theorem arrivalsThrough_spec {a : Schedule} (hm : Monotone a) (hl : LocallyFinite a)
    (t i : ℕ) : t < a i ↔ arrivalsThrough t a ≤ i := by
  classical
  obtain ⟨N, hN⟩ := hl t
  have he : ∃ j, t < a j := ⟨N, hN N le_rfl⟩
  rw [arrivalsThrough, dif_pos he]
  exact ⟨Nat.find_min' he, fun h => (Nat.find_spec he).trans_le (hm h)⟩

theorem arrivalsThrough_mono {a : Schedule} (hm : Monotone a) (hl : LocallyFinite a) :
    Monotone (fun t => arrivalsThrough t a) := by
  intro t u htu
  exact (arrivalsThrough_spec hm hl _ _).mp
    (htu.trans_lt ((arrivalsThrough_spec hm hl _ _).mpr le_rfl))

noncomputable def scheduleCounts (a : Schedule) : CountSchedule :=
  fun i => arrivalsThrough (i + 1) a - arrivalsThrough i a

theorem scheduleCounts_measurable : Measurable scheduleCounts :=
  Measurable.of_eval (fun i => (arrivalsThrough_measurable (i + 1)).sub (arrivalsThrough_measurable i))

theorem countThrough_scheduleCounts {a : Schedule} (hm : Monotone a) (hl : LocallyFinite a)
    (t : ℕ) :
    countThrough t (scheduleCounts a) = arrivalsThrough t a - arrivalsThrough 0 a := by
  induction t with
  | zero => simp [countThrough]
  | succ t ih =>
    rw [countThrough, Finset.sum_range_succ, ← countThrough, ih, scheduleCounts]
    have h1 : arrivalsThrough 0 a ≤ arrivalsThrough t a :=
      arrivalsThrough_mono hm hl (Nat.zero_le t)
    have h2 : arrivalsThrough t a ≤ arrivalsThrough (t + 1) a :=
      arrivalsThrough_mono hm hl (Nat.le_succ t)
    omega

theorem advanceSchedule_arrivalsThrough {a : Schedule} (hm : Monotone a) (hl : LocallyFinite a)
    (y t : ℕ) :
    arrivalsThrough t (advanceSchedule a y) = arrivalsThrough (t + y) a - 1 := by
  let n := arrivalsThrough (t + y) a
  have hs (i : ℕ) : t < advanceSchedule a y i ↔ n ≤ i + 1 := by
    rw [advanceSchedule, Nat.lt_sub_iff_add_lt, arrivalsThrough_spec hm hl]
  apply arrivalsThrough_eq (fun i j hij => Nat.sub_le_sub_right (hm (Nat.succ_le_succ hij)) _)
  · exact (hs _).mpr (by omega)
  · intro i hi
    exact le_of_not_gt (fun ht => by have := (hs i).mp ht; omega)

theorem advanceSchedule_counts {a : Schedule} (hm : Monotone a) (hl : LocallyFinite a)
    (y : ℕ) (hy : a 0 ≤ y) :
    scheduleCounts (advanceSchedule a y) = countShift y (scheduleCounts a) := by
  funext i
  have h₀ : 0 < arrivalsThrough y a := by
    by_contra! h
    exact (not_lt_of_ge hy) ((arrivalsThrough_spec hm hl y 0).mpr h)
  have h₁ : 0 < arrivalsThrough (y + i) a :=
    h₀.trans_le (arrivalsThrough_mono hm hl (Nat.le_add_right y i))
  have h₂ : 0 < arrivalsThrough (y + i + 1) a :=
    h₁.trans_le (arrivalsThrough_mono hm hl (Nat.le_succ (y + i)))
  simp only [scheduleCounts, countShift, advanceSchedule_arrivalsThrough hm hl]
  rw [show i + 1 + y = y + i + 1 by omega, show i + y = y + i by omega]
  omega

end FifoFeedback

namespace FifoFeedback

open MeasureTheory Set
open scoped ENNReal

theorem arrivalsThrough_drop {a : Schedule} (hm : Monotone a) (hl : LocallyFinite a)
    (n t : ℕ) : arrivalsThrough t (dropSchedule n a) = arrivalsThrough t a - n := by
  apply arrivalsThrough_eq (fun _ _ hij => hm (Nat.add_le_add_left hij n))
  · apply (arrivalsThrough_spec hm hl t (n + (arrivalsThrough t a - n))).mpr
    omega
  · intro i hi
    apply le_of_not_gt
    intro hb
    have hh := (arrivalsThrough_spec hm hl t (n + i)).mp hb
    omega

theorem scheduleCounts_drop {a : Schedule} (hm : Monotone a) (hl : LocallyFinite a)
    {n : ℕ} (hn : n ≤ arrivalsThrough 0 a) :
    scheduleCounts (dropSchedule n a) = scheduleCounts a := by
  funext i
  simp only [scheduleCounts, arrivalsThrough_drop hm hl]
  have h₁ : n ≤ arrivalsThrough i a :=
    hn.trans (arrivalsThrough_mono hm hl (Nat.zero_le i))
  have h₂ : n ≤ arrivalsThrough (i + 1) a :=
    h₁.trans (arrivalsThrough_mono hm hl (Nat.le_succ i))
  omega

theorem firstWithin_scheduleCounts {a : Schedule} (hm : Monotone a) (hl : LocallyFinite a)
    (n t : ℕ) (hn : n = arrivalsThrough 0 a) (ht : a n ≤ t) :
    firstWithin t (scheduleCounts a) = a n := by
  have hzero : 0 < a n := (arrivalsThrough_spec hm hl 0 n).mpr hn.ge
  let g := scheduleCounts a
  have hgs (i : ℕ) (hi : i + 1 < a n) : g i = 0 := by
    have h₁ : arrivalsThrough (i + 1) a ≤ n := (arrivalsThrough_spec hm hl _ _).mp hi
    have h₂ : n ≤ arrivalsThrough i a := hn.le.trans (arrivalsThrough_mono hm hl (Nat.zero_le i))
    have h₃ := arrivalsThrough_mono hm hl (Nat.le_succ i)
    change arrivalsThrough (i + 1) a - arrivalsThrough i a = 0
    omega
  have hgp : g (a n - 1) ≠ 0 := by
    have h₁ : arrivalsThrough (a n - 1) a ≤ n := (arrivalsThrough_spec hm hl _ _).mp (by omega)
    have h₂ : ¬ arrivalsThrough (a n) a ≤ n := fun h =>
      (lt_irrefl _) ((arrivalsThrough_spec hm hl _ _).mpr h)
    change arrivalsThrough (a n - 1 + 1) a - arrivalsThrough (a n - 1) a ≠ 0
    rw [show a n - 1 + 1 = a n by omega]
    omega
  have aux (u k : ℕ) (hu : u < a n) (hk : a n ≤ u + k) :
      firstWithin k (countShift u g) = a n - u := by
    induction k generalizing u with
    | zero => omega
    | succ k ih =>
      by_cases h : u + 1 = a n
      · rw [firstWithin, if_neg]
        · omega
        · change g (u + 0) ≠ 0
          rw [Nat.add_zero, show u = a n - 1 by omega]
          exact hgp
      · have h' : u + 1 < a n := by omega
        rw [firstWithin, if_pos (show countShift u g 0 = 0 by simpa [countShift] using hgs u h')]
        have hshift : countShift 1 (countShift u g) = countShift (u + 1) g := by
          funext i
          simp only [countShift, Nat.add_assoc]
        rw [hshift, ih (u + 1) h' (by omega)]
        omega
  have hh := aux 0 t hzero (by simpa using ht)
  have he : countShift 0 g = g := by funext i; simp [countShift]
  simpa only [he, Nat.sub_zero] using hh

end FifoFeedback
