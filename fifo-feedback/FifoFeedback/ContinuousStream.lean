module

public import FifoFeedback.MapProbability

public import FifoFeedback.ContinuousResidual
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj

@[expose] public section

set_option backward.privateInPublic true


/-! # Continuous arrival streams from consistent finite laws -/

namespace FifoFeedback

open MeasureTheory ProbabilityTheory Preorder Set
open scoped NNReal ProbabilityTheory

abbrev ContinuousSchedule := ℕ → ℝ≥0

/-- The first `n` timestamps of an infinite schedule. -/
def continuousPrefix (a : ContinuousSchedule) : (n : ℕ) → ContinuousBlock n
  | 0 => ()
  | n + 1 => (continuousPrefix a n, a n)

@[fun_prop]
theorem measurable_continuousPrefix (n : ℕ) : Measurable (fun a => continuousPrefix a n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact ih.prodMk (measurable_pi_apply n)

private def blockCoord : {n : ℕ} → ContinuousBlock n → Fin n → ℝ≥0
  | n + 1, a, i => if h : i.val < n then blockCoord a.1 ⟨i, h⟩ else a.2

private theorem measurable_blockCoord {n : ℕ} (i : Fin n) :
    Measurable (fun a : ContinuousBlock n => blockCoord a i) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    by_cases h : i.val < n
    · simpa only [blockCoord, dif_pos h, Function.comp_def] using (ih ⟨i, h⟩).comp measurable_fst
    · simpa only [blockCoord, dif_neg h] using (measurable_snd : Measurable
          (Prod.snd : ContinuousBlock n × ℝ≥0 → ℝ≥0))

private theorem blockCoord_prefix (a : ContinuousSchedule) (n : ℕ) (i : Fin n) :
    blockCoord (continuousPrefix a n) i = a i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    by_cases h : i.val < n
    · exact (dif_pos h).trans (ih ⟨i, h⟩)
    · have he : i.val = n := by have := i.isLt; omega
      change (if h : i.val < n then blockCoord (continuousPrefix a n) ⟨i, h⟩ else a n) = a i
      rw [dif_neg h, he]

theorem continuousServices_prefix_infinitePi (F : Measure ℝ≥0) [IsProbabilityMeasure F] (n : ℕ) :
    (Measure.infinitePi (fun _ : ℕ => F)).map (fun a => continuousPrefix a n) = continuousServices F n := by
  let P : Measure ContinuousSchedule := Measure.infinitePi (fun _ : ℕ => F)
  have hP : IsProbabilityMeasure P := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))
  induction n with
  | zero => simp [continuousPrefix, continuousServices, P, Measure.map_const]
  | succ n ih =>
    let unpack (a : Finset.range n → ℝ≥0) : ContinuousBlock n :=
      continuousPrefix (fun i => if hi : i < n then a ⟨i, Finset.mem_range.mpr hi⟩ else 0) n
    have hu : Measurable unpack := by
      apply (measurable_continuousPrefix n).comp
      apply measurable_pi_lambda
      intro i
      by_cases hi : i < n
      · simpa only [dif_pos hi] using measurable_pi_apply (⟨i, Finset.mem_range.mpr hi⟩ : Finset.range n)
      · simpa only [dif_neg hi] using (measurable_const : Measurable (fun _ : Finset.range n → ℝ≥0 => (0 : ℝ≥0)))
    have pack (a : ContinuousSchedule) (k : ℕ) (hk : k ≤ n) :
        continuousPrefix (fun i => if _ : i < n then a i else 0) k = continuousPrefix a k := by
      induction k with
      | zero => rfl
      | succ k ik =>
        change (continuousPrefix (fun i => if _ : i < n then a i else 0) k,
          if _ : k < n then a k else 0) = (continuousPrefix a k, a k)
        rw [ik (by omega), dif_pos (by omega)]
    have hpack : unpack ∘ (Finset.range n).restrict = (fun a : ContinuousSchedule => continuousPrefix a n) :=
      funext (fun a => pack a n le_rfl)
    have hind : iIndepFun (fun i (a : ContinuousSchedule) => a i) P :=
      iIndepFun_infinitePi (P := fun _ : ℕ => F) (X := fun _ => id) (fun _ => measurable_id)
    have hdis : Disjoint (Finset.range n) {n} := Finset.disjoint_singleton_right.mpr Finset.notMem_range_self
    have hpair := (hind.indepFun_finset (Finset.range n) {n} hdis (fun i => measurable_pi_apply i)).comp
      hu (measurable_pi_apply (⟨n, Finset.mem_singleton_self n⟩ : ({n} : Finset ℕ)))
    change IndepFun (unpack ∘ (Finset.range n).restrict) (fun a : ContinuousSchedule => a n) P at hpair
    rw [hpack] at hpair
    have hm := (IndepFun.map_prod_eq_prod_map_map ((measurable_continuousPrefix n).aemeasurable)
      (measurable_pi_apply n).aemeasurable hpair)
    change P.map (fun a => continuousPrefix a (n + 1)) = _ at hm
    change P.map (fun a => continuousPrefix a n) = _ at ih
    rw [ih, show P.map (fun a : ContinuousSchedule => a n) = F from
      Measure.infinitePi_map_eval (fun _ : ℕ => F) n] at hm
    exact hm

private def unpackPrefix (n : ℕ) (a : ContinuousBlock (n + 1)) : Finset.Iic n → ℝ≥0 :=
  fun i => blockCoord a ⟨i, Nat.lt_succ_of_le (Finset.mem_Iic.mp i.property)⟩

private def packPrefix (n : ℕ) (x : Finset.Iic n → ℝ≥0) : ContinuousBlock (n + 1) :=
  continuousPrefix (fun i => if h : i ≤ n then x ⟨i, Finset.mem_Iic.mpr h⟩ else 0) (n + 1)

private theorem unpackPrefix_measurable (n : ℕ) : Measurable (unpackPrefix n) :=
  Measurable.of_eval (fun _ => measurable_blockCoord _)

private theorem packPrefix_measurable (n : ℕ) : Measurable (packPrefix n) := by
  apply (measurable_continuousPrefix (n + 1)).comp
  apply measurable_pi_lambda
  intro i
  by_cases h : i ≤ n
  · simpa only [dif_pos h] using (measurable_pi_apply (⟨i, Finset.mem_Iic.mpr h⟩ : Finset.Iic n))
  · simpa only [dif_neg h] using (measurable_const : Measurable (fun _ : Finset.Iic n → ℝ≥0 => (0 : ℝ≥0)))

private theorem unpack_restrict (a : ContinuousSchedule) (n : ℕ) :
    unpackPrefix n (continuousPrefix a (n + 1)) = frestrictLe n a := by
  funext i
  exact blockCoord_prefix a _ _

private theorem pack_restrict (a : ContinuousSchedule) (n : ℕ) :
    packPrefix n (frestrictLe n a) = continuousPrefix a (n + 1) := by
  have auxiliary (k : ℕ) (hk : k ≤ n + 1) :
      continuousPrefix (fun i => if h : i ≤ n then a i else 0) k = continuousPrefix a k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change (continuousPrefix (fun i => if _ : i ≤ n then a i else 0) k,
        if _ : k ≤ n then a k else 0) = (continuousPrefix a k, a k)
      rw [ih (by omega), dif_pos (by omega)]
  exact auxiliary _ le_rfl

private theorem pack_unpack (n : ℕ) (a : ContinuousBlock (n + 1)) :
    packPrefix n (unpackPrefix n a) = a := by
  have auxiliary (k : ℕ) (v : ContinuousBlock k) :
      continuousPrefix (fun i => if h : i < k then blockCoord v ⟨i, h⟩ else 0) k = v := by
    induction k with
    | zero => cases v; rfl
    | succ k ih =>
      apply Prod.ext
      · change continuousPrefix (fun i => if h : i < k + 1 then blockCoord v ⟨i, h⟩ else 0) k = v.1
        have hc (m : ℕ) (hm : m ≤ k) :
            continuousPrefix (fun i => if h : i < k + 1 then blockCoord v ⟨i, h⟩ else 0) m =
              continuousPrefix (fun i => if h : i < k then blockCoord v.1 ⟨i, h⟩ else 0) m := by
          induction m with
          | zero => rfl
          | succ m im =>
            simp only [continuousPrefix, im (by omega), dif_pos (show m < k by omega),
              dif_pos (show m < k + 1 by omega)]
            rw [blockCoord, dif_pos (show m < k by omega)]
        rw [hc _ le_rfl, ih]
      · change (if h : k < k + 1 then blockCoord v ⟨k, h⟩ else 0) = v.2
        rw [dif_pos (Nat.lt_succ_self _), blockCoord, dif_neg (Nat.lt_irrefl _)]
  unfold packPrefix
  convert auxiliary (n + 1) a using 2
  funext i
  by_cases h : i ≤ n
  · simp only [dif_pos h, dif_pos (Nat.lt_succ_of_le h), unpackPrefix]
  · simp only [dif_neg h, dif_neg (show ¬ i < n + 1 by omega)]

private def joinIicContinuous (n : ℕ) (z : (Finset.Iic n → ℝ≥0) × ℝ≥0) :
    Finset.Iic (n + 1) → ℝ≥0 :=
  fun i => if hi : i.val ≤ n then z.1 ⟨i, Finset.mem_Iic.mpr hi⟩ else z.2

private theorem joinIicContinuous_measurable (n : ℕ) : Measurable (joinIicContinuous n) := by
  apply measurable_pi_lambda
  intro i
  by_cases h : i.val ≤ n
  · simpa [joinIicContinuous, h, Function.comp_def] using
      (measurable_pi_apply (⟨i, Finset.mem_Iic.mpr h⟩ : Finset.Iic n)).comp measurable_fst
  · simpa [joinIicContinuous, h] using (measurable_snd : Measurable
      (Prod.snd : ((Finset.Iic n → ℝ≥0) × ℝ≥0) → ℝ≥0))

private theorem joinIicContinuous_unpack (n : ℕ) (a : ContinuousBlock (n + 2)) :
    joinIicContinuous n (unpackPrefix n a.1, a.2) = unpackPrefix (n + 1) a := by
  funext i
  by_cases h : i.val ≤ n
  · simp only [joinIicContinuous, dif_pos h, unpackPrefix]
    conv_rhs => rw [blockCoord, dif_pos (Nat.lt_succ_of_le h)]
  · simp only [joinIicContinuous, dif_neg h, unpackPrefix]
    rw [blockCoord, dif_neg (by exact fun hh => h (Nat.le_of_lt_succ hh))]

/-- Extend consistent continuous arrival laws to one infinite stream. -/
theorem exists_continuous_schedule_measure
    (α : (n : ℕ) → ProbabilityMeasure (ContinuousBlock n))
    (h : ∀ n, (α (n + 1) : Measure (ContinuousBlock (n + 1))).map Prod.fst =
      (α n : Measure (ContinuousBlock n))) :
    ∃ P : Measure ContinuousSchedule, IsProbabilityMeasure P ∧
      ∀ n, P.map (fun a => continuousPrefix a n) = (α n : Measure (ContinuousBlock n)) := by
  let prefixLaw (n : ℕ) := (α (n + 1) : Measure (ContinuousBlock (n + 1))).map (unpackPrefix n)
  let J (n : ℕ) := (α (n + 2) : Measure (ContinuousBlock (n + 2))).map
    (Prod.map (unpackPrefix n) id)
  have hj (n : ℕ) : IsProbabilityMeasure (J n) :=
    FifoFeedback.probability_map ((unpackPrefix_measurable n).prodMap measurable_id).aemeasurable
  have hjfst (n : ℕ) : (J n).fst = prefixLaw n := by
    change ((α (n + 2) : Measure (ContinuousBlock (n + 2))).map _).map Prod.fst = _
    rw [Measure.map_map measurable_fst ((unpackPrefix_measurable n).prodMap measurable_id)]
    change (α (n + 2) : Measure (ContinuousBlock (n + 2))).map (unpackPrefix n ∘ Prod.fst) = _
    rw [← Measure.map_map (unpackPrefix_measurable n) measurable_fst, h (n + 1)]
  have hjjoin (n : ℕ) : (J n).map (joinIicContinuous n) = prefixLaw (n + 1) := by
    unfold J prefixLaw
    rw [Measure.map_map (joinIicContinuous_measurable n) ((unpackPrefix_measurable n).prodMap measurable_id)]
    exact congrArg (fun f => (α (n + 2) : Measure (ContinuousBlock (n + 2))).map f)
      (funext (joinIicContinuous_unpack n))
  have hpolish : PolishSpace ℝ≥0 := (isClosed_Ici : IsClosed (Ici (0 : ℝ))).polishSpace
  let κ (n : ℕ) : Kernel (Finset.Iic n → ℝ≥0) ℝ≥0 := (J n).condKernel
  have hκ (n : ℕ) : IsMarkovKernel (κ n) := inferInstanceAs (IsMarkovKernel (J n).condKernel)
  let μ₀ := (α 1 : Measure (ContinuousBlock 1)).map Prod.snd
  have hμ₀ : IsProbabilityMeasure μ₀ := FifoFeedback.probability_map measurable_snd.aemeasurable
  let P : Measure ContinuousSchedule := Kernel.trajMeasure (X := fun _ : ℕ => ℝ≥0) μ₀ κ
  have hP : IsProbabilityMeasure P := inferInstanceAs
    (IsProbabilityMeasure (Kernel.trajMeasure (X := fun _ : ℕ => ℝ≥0) μ₀ κ))
  have hprefix (n : ℕ) : P.map (frestrictLe (π := fun _ : ℕ => ℝ≥0) n) = prefixLaw n := by
    induction n with
    | zero =>
      unfold P Kernel.trajMeasure
      rw [Measure.map_comp _ _ (measurable_frestrictLe _), Kernel.traj_map_frestrictLe,
        Kernel.partialTraj_self, Measure.id_comp]
      unfold μ₀ prefixLaw
      rw [Measure.map_map (by fun_prop) measurable_snd]
      rfl
    | succ n ih =>
      have hh := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
        (X := fun _ : ℕ => ℝ≥0) (μ₀ := μ₀) (κ := κ) (a := n)
      change P.map (frestrictLe (π := fun _ : ℕ => ℝ≥0) n) ⊗ₘ κ n =
        P.map (fun a => (frestrictLe n a, a (n + 1))) at hh
      rw [ih, ← hjfst n, (J n).disintegrate (κ n)] at hh
      have he := congrArg (Measure.map (joinIicContinuous n)) hh
      rw [hjjoin, Measure.map_map (joinIicContinuous_measurable n) (by fun_prop)] at he
      have hf : joinIicContinuous n ∘ (fun a : ContinuousSchedule =>
          (frestrictLe n a, a (n + 1))) = frestrictLe (π := fun _ : ℕ => ℝ≥0) (n + 1) := by
        funext a i
        simp only [Function.comp_apply, joinIicContinuous, frestrictLe_apply]
        split
        · rfl
        · have hi : i.val = n + 1 := by have := Finset.mem_Iic.mp i.property; omega
          exact congrArg a hi.symm
      rw [hf] at he
      exact he.symm
  refine ⟨P, hP, fun n => ?_⟩
  cases n with
  | zero => simp only [continuousPrefix, Measure.map_const, measure_univ, one_smul]
            ext A _
            by_cases hA : () ∈ A
            · rw [show A = univ from eq_univ_of_forall (fun x => by cases x; exact hA)]
              simp
            · rw [show A = ∅ from eq_empty_iff_forall_notMem.mpr (fun x => by cases x; exact hA)]
              simp
  | succ n =>
    have he := congrArg (Measure.map (packPrefix n)) (hprefix n)
    dsimp only [prefixLaw] at he
    rw [Measure.map_map (packPrefix_measurable n) (measurable_frestrictLe n),
      Measure.map_map (packPrefix_measurable n) (unpackPrefix_measurable n)] at he
    rwa [show packPrefix n ∘ frestrictLe n = (fun a : ContinuousSchedule => continuousPrefix a (n + 1))
        from funext (fun a => pack_restrict a n),
      show packPrefix n ∘ unpackPrefix n = id from funext (pack_unpack n), Measure.map_id] at he

theorem measure_continuousSchedule_ext {P Q : Measure ContinuousSchedule} [IsFiniteMeasure P]
    (h : ∀ n, P.map (fun a => continuousPrefix a n) = Q.map (fun a => continuousPrefix a n)) : P = Q := by
  let M (I : Finset ℕ) := P.map I.restrict
  have hP : IsProjectiveLimit P M := fun _ => rfl
  have hQ : IsProjectiveLimit Q M := by
    intro I
    let n := I.sup Nat.succ
    let r (a : ContinuousBlock n) (i : I) := blockCoord a ⟨i, Finset.le_sup (f := Nat.succ) i.property⟩
    have hr : Measurable r := Measurable.of_eval (fun _ => measurable_blockCoord _)
    have he : r ∘ (fun a => continuousPrefix a n) = I.restrict := by
      funext a i
      exact blockCoord_prefix a _ _
    unfold M
    rw [← he, ← Measure.map_map hr (measurable_continuousPrefix n),
      ← Measure.map_map hr (measurable_continuousPrefix n), h n]
  have hfinite (I : Finset ℕ) : IsFiniteMeasure (M I) := inferInstanceAs (IsFiniteMeasure (P.map I.restrict))
  exact hP.unique hQ

theorem measure_markedContinuousSchedule_ext {X : Type*} [MeasurableSpace X]
    {P Q : Measure (X × ContinuousSchedule)} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (h : ∀ n, P.map (fun z => (z.1, continuousPrefix z.2 n)) =
      Q.map (fun z => (z.1, continuousPrefix z.2 n))) : P = Q := by
  apply Measure.ext_prod
  intro A B hA hB
  let sectionOf (L : Measure (X × ContinuousSchedule)) := (L.restrict (A ×ˢ univ)).map Prod.snd
  have hfinite : IsFiniteMeasure (sectionOf P) := inferInstanceAs
    (IsFiniteMeasure ((P.restrict (A ×ˢ univ)).map Prod.snd))
  have en (L : Measure (X × ContinuousSchedule)) (n : ℕ) :
      (sectionOf L).map (fun a => continuousPrefix a n) =
        ((L.map (fun z => (z.1, continuousPrefix z.2 n))).restrict (A ×ˢ univ)).map Prod.snd := by
    have hm : Measurable (fun z : X × ContinuousSchedule => (z.1, continuousPrefix z.2 n)) :=
      measurable_fst.prodMk ((measurable_continuousPrefix n).comp measurable_snd)
    rw [Measure.restrict_map hm (hA.prod MeasurableSet.univ)]
    have he : (fun z : X × ContinuousSchedule => (z.1, continuousPrefix z.2 n)) ⁻¹' (A ×ˢ univ) =
        A ×ˢ univ := by ext z; simp
    dsimp only [sectionOf]
    rw [he, Measure.map_map measurable_snd hm,
      Measure.map_map (measurable_continuousPrefix n) measurable_snd]
    rfl
  have he := measure_continuousSchedule_ext (P := sectionOf P) (Q := sectionOf Q)
    (fun n => by rw [en P n, en Q n, h n])
  have happ (L : Measure (X × ContinuousSchedule)) : sectionOf L B = L (A ×ˢ B) := by
    dsimp only [sectionOf]
    rw [Measure.map_apply measurable_snd hB, Measure.restrict_apply (measurable_snd hB)]
    congr 1
    ext z
    simp [and_comm]
  exact (happ P).symm.trans ((congrArg (fun ν : Measure ContinuousSchedule => ν B) he).trans (happ Q))

theorem continuousSchedule_ordered {P : Measure ContinuousSchedule}
    (h : ∀ n, ∀ᵐ b ∂(P.map (fun a => continuousPrefix a n)), continuousOrdered b) :
    ∀ᵐ a ∂P, Monotone a := by
  have hh (n : ℕ) : ∀ᵐ a ∂P, a n ≤ a (n + 1) := by
    have he := (ae_map_iff (p := @continuousOrdered (n + 2))
      (measurable_continuousPrefix (n + 2)).aemeasurable
      (measurableSet_continuousOrdered (n + 2))).mp (h (n + 2))
    exact he.mono (fun _ h => h.2)
  exact (ae_all_iff.mpr hh).mono (fun _ ha => monotone_nat_of_le_succ ha)

def continuousAdvance (a : ContinuousSchedule) (y : ℝ≥0) : ContinuousSchedule :=
  fun i => a (i + 1) - y

def continuousFirstAndResidual (z : ContinuousSchedule × ℝ≥0) : ℝ≥0 × ContinuousSchedule :=
  (z.1 0 + z.2, continuousAdvance z.1 (z.1 0 + z.2))

theorem measurable_continuousFirstAndResidual : Measurable continuousFirstAndResidual := by
  have hy : Measurable (fun z : ContinuousSchedule × ℝ≥0 => z.1 0 + z.2) :=
    ((measurable_pi_apply 0).comp measurable_fst).add measurable_snd
  exact hy.prodMk (Measurable.of_eval (fun i =>
    ((measurable_pi_apply (i + 1)).comp measurable_fst).sub hy))

private theorem continuousSplit_first_prefix (a : ContinuousSchedule) (n : ℕ) :
    continuousSplit 1 n (continuousPrefix a (1 + n)) =
      (((), a 0), continuousPrefix (fun j => a (j + 1)) n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ((continuousSplit 1 n (continuousPrefix a (1 + n))).1,
        (continuousSplit 1 n (continuousPrefix a (1 + n))).2, a (1 + n)) =
      (((), a 0), continuousPrefix (fun j => a (j + 1)) n, a (n + 1))
    rw [ih, Nat.add_comm 1 n]

private theorem continuousPrefix_advance (a : ContinuousSchedule) (y : ℝ≥0) (n : ℕ) :
    continuousPrefix (continuousAdvance a y) n =
      continuousShift (continuousPrefix (fun i => a (i + 1)) n) y := by
  induction n with
  | zero => rfl
  | succ n ih => exact Prod.ext ih rfl

theorem continuousCutArrivalLaw_stream (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure ContinuousSchedule) [IsProbabilityMeasure P] (n : ℕ) :
    ((P.prod F).map continuousFirstAndResidual).map (fun z => (z.1, continuousPrefix z.2 n)) =
      (continuousCutArrivalLaw F 1 n (P.map (fun a => continuousPrefix a (1 + n)))).map
        (Prod.map continuousLast id) := by
  have hm := measurable_continuousPrefix (1 + n)
  have hsp := measurable_continuousSplit 1 n
  have hpr : Measurable (fun z : ℝ≥0 × ContinuousSchedule => (z.1, continuousPrefix z.2 n)) :=
    measurable_fst.prodMk ((measurable_continuousPrefix n).comp measurable_snd)
  rw [Measure.map_map hpr measurable_continuousFirstAndResidual]
  have hf : continuousServices F 1 = F.map (fun s => ((), s)) := by
    change (Measure.dirac ()).prod F = _
    rw [Measure.dirac_prod]
  unfold continuousCutArrivalLaw
  rw [Measure.map_map hsp hm, hf]
  have hprod := Measure.map_prod_map P F (hsp.comp hm)
    (measurable_prodMk_left : Measurable (fun s : ℝ≥0 => ((), s)))
  rw [hprod]
  rw [Measure.map_map (show Measurable (Prod.map (@continuousLast 1) (id : ContinuousBlock n → _))
    from (measurable_continuousLast 1).prodMap measurable_id) (measurable_markedCut 1 n),
    Measure.map_map (((measurable_continuousLast 1).prodMap measurable_id).comp
      (measurable_markedCut 1 n)) ((hsp.comp hm).prodMap measurable_prodMk_left)]
  congr 1
  funext z
  simp only [Function.comp_def, Prod.map_apply, continuousFirstAndResidual, id_eq,
    continuousSplit_first_prefix, continuousPrefix_advance, cutArrival, continuousDeparture, continuousLast]
  rw [max_eq_left zero_le]
  rfl

private theorem continuousIidDepartures_one (Q : Measure ℝ≥0) [IsProbabilityMeasure Q] :
    (continuousIidDepartures Q 1).map continuousLast = Q := by
  have h : continuousIidDepartures Q 1 = continuousServices Q 1 := by
    unfold continuousIidDepartures
    have he : @continuousSums 1 = id := by
      funext a
      rcases a with ⟨⟨⟩, y⟩
      simp [continuousSums, continuousLast]
    rw [he, Measure.map_id]
  rw [h]
  change ((Measure.dirac ()).prod Q).snd = Q
  exact Measure.snd_prod

/-- The projective limit of exact ordered arrival laws retains its law after
one departure, independently of the value of that departure. -/
theorem continuousSchedule_regenerates (F Q : Measure ℝ≥0)
    [IsProbabilityMeasure F] [IsProbabilityMeasure Q]
    (hF : ∀ δ : ℝ≥0, 0 < δ → F (Iic δ) ≠ 0)
    (P : Measure ContinuousSchedule) [IsProbabilityMeasure P]
    (hordered : ∀ n, ∀ᵐ a ∂(P.map (fun a => continuousPrefix a n)), continuousOrdered a)
    (hout : ∀ n, continuousOutput F (P.map (fun a => continuousPrefix a n)) = continuousIidDepartures Q n) :
    (P.prod F).map continuousFirstAndResidual = Q.prod P := by
  have hp : IsProbabilityMeasure ((P.prod F).map continuousFirstAndResidual) :=
    FifoFeedback.probability_map measurable_continuousFirstAndResidual.aemeasurable
  apply measure_markedContinuousSchedule_ext
  intro n
  rw [continuousCutArrivalLaw_stream]
  have hαk : IsProbabilityMeasure (P.map (fun a => continuousPrefix a (1 + n))) :=
    FifoFeedback.probability_map (measurable_continuousPrefix (1 + n)).aemeasurable
  have hαn : IsProbabilityMeasure (P.map (fun a => continuousPrefix a n)) :=
    FifoFeedback.probability_map (measurable_continuousPrefix n).aemeasurable
  rw [continuousCutArrivalLaw_eq_prod F Q hF 1 n _ _ (hordered _) (hordered _) (hout _) (hout _)]
  have hQ := continuousIidDepartures_isProbabilityMeasure Q 1
  rw [← Measure.map_prod_map _ _ (measurable_continuousLast 1) measurable_id,
    continuousIidDepartures_one Q, Measure.map_id]
  have he := Measure.map_prod_map Q P measurable_id (measurable_continuousPrefix n)
  rw [Measure.map_id] at he
  exact he

theorem exists_regenerating_continuousSchedule (F Q : Measure ℝ≥0)
    [IsProbabilityMeasure F] [IsProbabilityMeasure Q]
    (hF : ∀ δ : ℝ≥0, 0 < δ → F (Iic δ) ≠ 0)
    (α : (n : ℕ) → ProbabilityMeasure (ContinuousBlock n))
    (hα : ∀ n, ∀ᵐ a ∂(α n : Measure (ContinuousBlock n)), continuousOrdered a)
    (hout : ∀ n, continuousOutput F (α n : Measure (ContinuousBlock n)) = continuousIidDepartures Q n) :
    ∃ P : Measure ContinuousSchedule, IsProbabilityMeasure P ∧
      (∀ᵐ a ∂P, Monotone a) ∧
      (∀ n, P.map (fun a => continuousPrefix a n) = (α n : Measure (ContinuousBlock n))) ∧
      (P.prod F).map continuousFirstAndResidual = Q.prod P := by
  have hpre := continuousExactBlocks_prefix_consistent F hF
    (fun n => (α n : Measure (ContinuousBlock n))) (continuousIidDepartures Q) hα hout
    (continuousIidDepartures_prefix Q)
  obtain ⟨P, hP, hp⟩ := exists_continuous_schedule_measure α hpre
  have ho (n : ℕ) : ∀ᵐ a ∂(P.map (fun a => continuousPrefix a n)), continuousOrdered a := by
    rw [hp]; exact hα n
  exact ⟨P, hP, continuousSchedule_ordered ho, hp,
    continuousSchedule_regenerates F Q hF P ho (fun n => by rw [hp]; exact hout n)⟩

end FifoFeedback
