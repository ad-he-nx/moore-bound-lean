module

public import FifoFeedback.UniformMessages

public import FifoFeedback.AdditiveOutput
public import FifoFeedback.DiscreteInformation

@[expose] public section

set_option backward.privateInPublic true


/-! # The relative-entropy bound for FIFO code trajectories -/

namespace FifoFeedback

open scoped ENNReal BigOperators

private theorem run_congr_service_prefix {M i : ℕ} (f : Encoder M) (u : Fin (M + 1))
    {s s' : ℕ → ℕ} (h : ∀ j < i, s j = s' j) :
    run f u s i = run f u s' i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [run]
    rw [ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h i (Nat.lt_succ_self i)]

private theorem extendBlock_snoc_prefix {i j x : ℕ} (a : Block i) (hj : j < i) :
    extendBlock (Fin.snoc a x : Block (i + 1)) j = extendBlock a j := by
  have heq := extendBlock_apply (Fin.snoc a x : Block (i + 1)) ((⟨j, hj⟩ : Fin i).castSucc)
  have hr := extendBlock_apply a ⟨j, hj⟩
  have heq' : extendBlock (Fin.snoc a x : Block (i + 1)) j = a ⟨j, hj⟩ := by
    simpa only [Fin.val_castSucc, Fin.snoc_castSucc] using heq
  exact heq'.trans hr.symm

private theorem extendBlock_snoc_last {i x : ℕ} (a : Block i) :
    extendBlock (Fin.snoc a x : Block (i + 1)) i = x := by
  simpa only [Fin.val_last, Fin.snoc_last] using
    extendBlock_apply (Fin.snoc a x : Block (i + 1)) (Fin.last i)

namespace Code

abbrev History (M i : ℕ) := Fin (M + 1) × Block i

noncomputable def jointDepartureLaw {n M : ℕ} (c : Code n M) (p : PMF ℕ) (i : ℕ) :
    PMF (History M i) :=
  (FifoFeedback.uniformMessages (Fin (M + 1))).bind
    (fun u => (iidBlock p i).map (fun s => (u, run c.encode u (extendBlock s) i)))

def historyIdle {n M i : ℕ} (c : Code n M) (h : History M i) : ℕ :=
  c.encode i h.1 h.2 - lastDeparture h.2

def nextHistory {M i : ℕ} (z : History M i × ℕ) : History M (i + 1) :=
  (z.1.1, Fin.snoc z.1.2 (lastDeparture z.1.2 + z.2))

private def splitHistory {M i : ℕ} (h : History M (i + 1)) : History M i × ℕ :=
  ((h.1, Fin.init h.2), lastDeparture h.2 - lastDeparture (Fin.init h.2))

private theorem split_nextHistory {M i : ℕ} :
    Function.LeftInverse (splitHistory (M := M) (i := i)) nextHistory := by
  rintro ⟨⟨u, d⟩, y⟩
  simp [splitHistory, nextHistory]

private theorem run_snocService {M i : ℕ} (f : Encoder M) (u : Fin (M + 1))
    (a : Block i) (s : ℕ) :
    run f u (extendBlock (Fin.snoc a s : Block (i + 1))) (i + 1) =
      Fin.snoc (run f u (extendBlock a) i)
        (max (f i u (run f u (extendBlock a) i)) (lastDeparture (run f u (extendBlock a) i)) + s) := by
  rw [run]
  rw [run_congr_service_prefix f u (fun _ hj => extendBlock_snoc_prefix a hj),
    extendBlock_snoc_last]

/-- Conditional on a realized departure history, the next gap is the idle
time plus a fresh service sample. -/
theorem jointDepartureLaw_succ {n M : ℕ} (c : Code n M) (p : PMF ℕ) (i : ℕ) :
    c.jointDepartureLaw p (i + 1) =
      (jointLaw (c.jointDepartureLaw p i) (fun h => shiftLaw p (c.historyIdle h))).map nextHistory := by
  simp only [jointDepartureLaw, iidBlock, jointLaw, shiftLaw, PMF.bind_bind, PMF.bind_map,
    PMF.map_bind, PMF.map_comp, Function.comp_def]
  congr 1
  funext u
  congr 1
  funext a
  congr 1
  funext s
  rw [run_snocService]
  unfold nextHistory historyIdle
  dsimp only
  congr 2
  have ha := le_max_left (c.encode i u (run c.encode u (extendBlock a) i))
    (lastDeparture (run c.encode u (extendBlock a) i))
  have hd := le_max_right (c.encode i u (run c.encode u (extendBlock a) i))
    (lastDeparture (run c.encode u (extendBlock a) i))
  omega

private def emptyEncoderCode (n M : ℕ) : Code n M :=
  ⟨fun _ _ _ => 0, fun _ => 0⟩

noncomputable def referenceLaw (M i : ℕ) (q : PMF ℕ) : PMF (History M i) :=
  (emptyEncoderCode i M).jointDepartureLaw q i

noncomputable def referenceDepartures (q : PMF ℕ) (i : ℕ) : PMF (Block i) :=
  (iidBlock q i).map (departureBlock (fun _ => 0))

theorem jointDepartureLaw_fst {n M : ℕ} (c : Code n M) (p : PMF ℕ) (i : ℕ) :
    (c.jointDepartureLaw p i).map Prod.fst = FifoFeedback.uniformMessages (Fin (M + 1)) := by
  simp only [jointDepartureLaw, PMF.map_bind, PMF.map_comp, Function.comp_def]
  change (FifoFeedback.uniformMessages (Fin (M + 1))).bind
    (fun u => (iidBlock p i).map (Function.const (Block i) u)) = _
  simp only [PMF.map_const, PMF.bind_pure]

theorem referenceLaw_product (M i : ℕ) (q : PMF ℕ) :
    referenceLaw M i q = productLaw (FifoFeedback.uniformMessages (Fin (M + 1))) (referenceDepartures q i) := by
  have hnone : (emptyEncoderCode i M).permitted .none := by simp [permitted, emptyEncoderCode]
  have h (u : Fin (M + 1)) (s : Block i) :
      run (emptyEncoderCode i M).encode u (extendBlock s) i = departureBlock (fun _ => 0) s :=
    congrArg Prod.snd (outputs_none hnone u s)
  simp_rw [referenceLaw, jointDepartureLaw, productLaw, referenceDepartures, PMF.map_comp,
    Function.comp_def, h]

private theorem referenceLaw_succ (M i : ℕ) (q : PMF ℕ) :
    referenceLaw M (i + 1) q =
      (jointLaw (referenceLaw M i q) (fun _ => q)).map nextHistory := by
  unfold referenceLaw
  rw [jointDepartureLaw_succ]
  have hcode : (emptyEncoderCode (i + 1) M).jointDepartureLaw q i =
      (emptyEncoderCode i M).jointDepartureLaw q i := rfl
  rw [hcode]
  have hw (h : History M i) : shiftLaw q ((emptyEncoderCode (i + 1) M).historyIdle h) = q := by
    change shiftLaw q (0 - lastDeparture h.2) = q
    simp only [Nat.zero_sub, shiftLaw, Nat.zero_add]
    exact PMF.map_id q
  simp_rw [hw]

theorem departureDivergence_succ {n M : ℕ} (c : Code n M) (p q : PMF ℕ) (i : ℕ) :
    blockDivergence (c.jointDepartureLaw p (i + 1)) (referenceLaw M (i + 1) q) =
      blockDivergence (c.jointDepartureLaw p i) (referenceLaw M i q) +
        ∑' h, c.jointDepartureLaw p i h * blockDivergence (shiftLaw p (c.historyIdle h)) q := by
  rw [jointDepartureLaw_succ, referenceLaw_succ, blockDivergence_map_of_leftInverse _ _ split_nextHistory]
  exact jointDivergence_chain _ _ _ _

noncomputable def expectedLast {n M : ℕ} (c : Code n M) (p : PMF ℕ) (i : ℕ) : ℝ≥0∞ :=
  ∑' h, c.jointDepartureLaw p i h * (lastDeparture h.2 : ℝ≥0∞)

noncomputable def expectedIdle {n M : ℕ} (c : Code n M) (p : PMF ℕ) (i : ℕ) : ℝ≥0∞ :=
  ∑' h, c.jointDepartureLaw p i h * (c.historyIdle h : ℝ≥0∞)

theorem expectedLast_succ {n M : ℕ} (c : Code n M) (p : PMF ℕ) (i : ℕ) :
    c.expectedLast p (i + 1) = c.expectedLast p i + c.expectedIdle p i + mean p := by
  rw [expectedLast, jointDepartureLaw_succ, expect_map, ENNReal.tsum_prod']
  simp_rw [jointLaw_apply, nextHistory, lastDeparture_snoc, Nat.cast_add, mul_assoc]
  have hinner (h : History M i) :
      (∑' y, shiftLaw p (c.historyIdle h) y * ((lastDeparture h.2 : ℝ≥0∞) + y)) =
        (lastDeparture h.2 : ℝ≥0∞) + c.historyIdle h + mean p := by
    simp_rw [mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    change (lastDeparture h.2 : ℝ≥0∞) + mean (shiftLaw p (c.historyIdle h)) = _
    rw [mean_shiftLaw, add_assoc]
  simp_rw [ENNReal.tsum_mul_left, hinner, mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right,
    PMF.tsum_coe, one_mul]
  rfl

theorem expectedLast_eq_time {n M : ℕ} (c : Code n M) (p : PMF ℕ) :
    c.expectedLast p n = c.expectedTime p := by
  unfold expectedLast expectedTime jointDepartureLaw outcomeLaw
  simp_rw [expect_bind, expect_map, outputs]

theorem expectedLast_eq_sum {n M : ℕ} (c : Code n M) (p : PMF ℕ) (i : ℕ) :
    c.expectedLast p i = (∑ j ∈ Finset.range i, c.expectedIdle p j) + i * mean p := by
  induction i with
  | zero => simp [expectedLast, lastDeparture]
  | succ i ih =>
    rw [expectedLast_succ, ih, Finset.sum_range_succ, Nat.cast_succ, add_mul, one_mul]
    ac_rfl

/-- A pointwise bound on each shifted service law gives the corresponding
block divergence bound for arbitrary causal FIFO encoders. -/
theorem departureDivergence_le {n M : ℕ} (c : Code n M) (p q : PMF ℕ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ w : ℕ, blockDivergence (shiftLaw p w) q ≤ ENNReal.ofReal (a + b * w)) (i : ℕ) :
    blockDivergence (c.jointDepartureLaw p i) (referenceLaw M i q) ≤
      i * ENNReal.ofReal a + ENNReal.ofReal b * ∑ j ∈ Finset.range i, c.expectedIdle p j := by
  induction i with
  | zero =>
    have hh : c.jointDepartureLaw p 0 = referenceLaw M 0 q := rfl
    rw [hh, blockDivergence_eq_klDiv, InformationTheory.klDiv_self]
    exact zero_le
  | succ i ih =>
    rw [departureDivergence_succ, Finset.sum_range_succ, Nat.cast_succ, add_mul, one_mul, mul_add]
    have hh :
        (∑' x, c.jointDepartureLaw p i x * blockDivergence (shiftLaw p (c.historyIdle x)) q) ≤
          ENNReal.ofReal a + ENNReal.ofReal b * c.expectedIdle p i := by
      calc
        _ ≤ ∑' x, c.jointDepartureLaw p i x * ENNReal.ofReal (a + b * c.historyIdle x) :=
          ENNReal.tsum_le_tsum (fun x => mul_le_mul' le_rfl (h _))
        _ = _ := by
          simp_rw [ENNReal.ofReal_add ha (mul_nonneg hb (Nat.cast_nonneg _)), ENNReal.ofReal_mul hb,
            ENNReal.ofReal_natCast, mul_add, ENNReal.tsum_add]
          rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
          simp_rw [mul_left_comm (c.jointDepartureLaw p i _), ENNReal.tsum_mul_left]
          rfl
    exact (add_le_add ih hh).trans (le_of_eq (by ac_rfl))

/-- A divergence bound in terms of total elapsed time, useful for
unrestricted-budget codes. -/
theorem departureDivergence_le_time {n M : ℕ} (c : Code n M) (p q : PMF ℕ)
    {b : ℝ≥0∞}
    (h : ∀ w : ℕ, blockDivergence (shiftLaw p w) q ≤ b * ((w : ℝ≥0∞) + mean p))
    (i : ℕ) :
    blockDivergence (c.jointDepartureLaw p i) (referenceLaw M i q) ≤ b * c.expectedLast p i := by
  induction i with
  | zero =>
    have hh : c.jointDepartureLaw p 0 = referenceLaw M 0 q := rfl
    rw [hh, blockDivergence_eq_klDiv, InformationTheory.klDiv_self]
    exact zero_le
  | succ i ih =>
    rw [departureDivergence_succ, expectedLast_succ, mul_add, mul_add]
    have hh :
        (∑' x, c.jointDepartureLaw p i x * blockDivergence (shiftLaw p (c.historyIdle x)) q) ≤
          b * c.expectedIdle p i + b * mean p := by
      calc
        _ ≤ ∑' x, c.jointDepartureLaw p i x * (b * ((c.historyIdle x : ℝ≥0∞) + mean p)) :=
          ENNReal.tsum_le_tsum (fun x => mul_le_mul' le_rfl (h _))
        _ = _ := by
          simp_rw [mul_left_comm (c.jointDepartureLaw p i _)]
          rw [ENNReal.tsum_mul_left]
          simp_rw [mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
          exact mul_add _ _ _
    exact (add_le_add ih hh).trans (le_of_eq (by ac_rfl))

end Code

end FifoFeedback
