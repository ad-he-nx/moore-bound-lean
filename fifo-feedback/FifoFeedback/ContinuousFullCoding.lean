module

public import FifoFeedback.ContinuousCodes
public import FifoFeedback.ContinuousCapacityRigidity

@[expose] public section


/-! # Full-feedback achievability for continuous service of finite entropy -/

namespace FifoFeedback

open MeasureTheory InformationTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

theorem measurePreserving_inverse_equiv {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (e : X ≃ᵐ Y) {P : Measure X} {Q : Measure Y} (h : MeasurePreserving e P Q) :
    MeasurePreserving e.symm Q P :=
  ⟨e.symm.measurable, by rw [← h.map_eq, e.map_symm_map]⟩

theorem measurePreserving_shuffle {A B C D : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    (P : Measure A) (Q : Measure B) (R : Measure C) (S : Measure D)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure R] [IsProbabilityMeasure S] :
    MeasurePreserving (fun z : (A × B) × (C × D) => ((z.1.1, z.2.1), (z.1.2, z.2.2)))
      ((P.prod Q).prod (R.prod S)) ((P.prod R).prod (Q.prod S)) := by
  have h1 := measurePreserving_prodAssoc P Q (R.prod S)
  have h2 := (MeasurePreserving.id P).prod (measurePreserving_inverse_equiv _
    (measurePreserving_prodAssoc Q R S))
  have h3 := (MeasurePreserving.id P).prod
    ((Measure.measurePreserving_swap (μ := Q) (ν := R)).prod (MeasurePreserving.id S))
  have h4 := (MeasurePreserving.id P).prod (measurePreserving_prodAssoc R Q S)
  have h5 := measurePreserving_inverse_equiv _ (measurePreserving_prodAssoc P R (Q.prod S))
  exact h5.comp (h4.comp (h3.comp (h2.comp h1)))

def continuousBlockAdd : {n : ℕ} → ContinuousBlock n → ContinuousBlock n → ContinuousBlock n
  | 0, _, _ => ()
  | _ + 1, w, s => (continuousBlockAdd w.1 s.1, w.2 + s.2)

theorem measurable_continuousBlockAdd (n : ℕ) :
    Measurable (fun z : ContinuousBlock n × ContinuousBlock n => continuousBlockAdd z.1 z.2) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact (ih.comp ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))).prodMk
      ((measurable_snd.comp measurable_fst).add (measurable_snd.comp measurable_snd))

theorem continuousBlockAdd_output (W F : Measure ℝ≥0)
    [IsProbabilityMeasure W] [IsProbabilityMeasure F] (n : ℕ) :
    ((continuousServices W n).prod (continuousServices F n)).map
      (fun z : ContinuousBlock n × ContinuousBlock n => continuousBlockAdd z.1 z.2) =
        continuousServices (continuousAdditiveOutput W F) n := by
  induction n with
  | zero =>
    change ((Measure.dirac ()).prod (Measure.dirac ())).map (fun _ : Unit × Unit => ()) = Measure.dirac ()
    rw [Measure.dirac_prod_dirac, Measure.map_dirac' measurable_const]
  | succ n ih =>
    let A := continuousServices W n
    let B := continuousServices F n
    let swap := fun z : (ContinuousBlock n × ℝ≥0) × (ContinuousBlock n × ℝ≥0) =>
      ((z.1.1, z.2.1), (z.1.2, z.2.2))
    let add := fun z : ContinuousBlock n × ContinuousBlock n => continuousBlockAdd z.1 z.2
    let tm := fun z : ℝ≥0 × ℝ≥0 => z.1 + z.2
    have htm : Measurable tm := measurable_fst.add measurable_snd
    have hs : ((A.prod W).prod (B.prod F)).map swap = (A.prod B).prod (W.prod F) :=
      (measurePreserving_shuffle A W B F).map_eq
    change ((A.prod W).prod (B.prod F)).map (Prod.map add tm ∘ swap) =
      (continuousServices (continuousAdditiveOutput W F) n).prod (continuousAdditiveOutput W F)
    rw [← Measure.map_map ((measurable_continuousBlockAdd n).prodMap htm)
      (measurePreserving_shuffle A W B F).measurable, hs,
      ← Measure.map_prod_map _ _ (measurable_continuousBlockAdd n) htm, ih]
    rfl

theorem continuousServiceSum_blockAdd {n : ℕ} (w s : ContinuousBlock n) :
    continuousServiceSum (continuousBlockAdd w s) = continuousServiceSum w + continuousServiceSum s := by
  induction n with
  | zero => simp [continuousServiceSum, continuousBlockAdd]
  | succ n ih =>
    simp only [continuousServiceSum, continuousBlockAdd, ih]
    ac_rfl

theorem continuousPolicyGaps_congr_prefix {w v : (i : ℕ) → ContinuousBlock i → ℝ≥0}
    {n : ℕ} (s : ContinuousBlock n) (h : ∀ i < n, w i = v i) :
    continuousPolicyGaps w s = continuousPolicyGaps v s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [continuousPolicyGaps]
    rw [ih s.1 (fun i hi => h i (hi.trans n.lt_succ_self)), h n n.lt_succ_self]

theorem continuousPolicyGaps_idleWord {n : ℕ} (w s : ContinuousBlock n) :
    continuousPolicyGaps (fun i _ => continuousExtendBlock w i) s = continuousBlockAdd w s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (continuousPolicyGaps (fun i _ => continuousExtendBlock w i) s.1,
      continuousExtendBlock w n + s.2) = (continuousBlockAdd w.1 s.1, w.2 + s.2)
    rw [continuousPolicyGaps_congr_prefix s.1 (v := fun i _ => continuousExtendBlock w.1 i)
      (fun i hi => by funext; exact if_neg hi.ne), ih]
    simp [continuousExtendBlock]

theorem continuousIdleEncoder_ordered {M : ℕ} (w : Fin (M + 1) → ContinuousSchedule)
    (u : Fin (M + 1)) (n : ℕ) (s : ContinuousBlock n) :
    continuousOrdered (continuousRunArrivals (fun i u d => continuousLast d + w u i) u n s) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    let f : ContinuousEncoder M := fun i u d => continuousLast d + w u i
    refine ⟨ih s.1, ?_⟩
    change continuousLast (continuousRunArrivals f u n s.1) ≤
      continuousLast (continuousRun f u n s.1) + w u n
    rw [continuousRun_eq_departure f u n s.1]
    exact (continuousLast_le_departure _ _).trans le_self_add

theorem continuousIdleEncoder_gaps {n M : ℕ} (w : Fin (M + 1) → ContinuousBlock n)
    (u : Fin (M + 1)) (s : ContinuousBlock n) :
    continuousGaps
      (continuousRun (fun i u d => continuousLast d + continuousExtendBlock (w u) i) u n s) =
        continuousBlockAdd (w u) s := by
  rw [continuousRun_gaps_eq_policy, ← continuousPolicyGaps_idleWord]
  apply continuousPolicyGaps_congr_prefix
  intro i _
  funext y
  exact add_tsub_cancel_left _ _

theorem eventual_continuous_full_codes (W F : Measure ℝ≥0)
    [IsProbabilityMeasure W] [IsProbabilityMeasure F]
    (hF : ContinuousFiniteEntropy F) (hWm : continuousMean W ≠ ⊤)
    (hFm : continuousMean F ≠ ⊤)
    {rate r : ℝ} (hrate : 0 < rate) (hr : 0 < r)
    (hm : (continuousMean W).toReal + (continuousMean F).toReal < 1 / rate)
    (hR : r < continuousEntropy (continuousAdditiveOutput W F) - continuousEntropy F)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ (M : ℕ) (c : ContinuousCode n M),
      c.Meets F .full (n / rate) ε ∧ (n : ℝ) * r < Real.log ((M + 1 : ℕ) : ℝ) := by
  let Q := continuousAdditiveOutput W F
  let m := 1 / rate - (continuousMean F).toReal
  have hW : (continuousMean W).toReal < m := by dsimp [m]; linarith
  have hm0 : 0 ≤ m := ENNReal.toReal_nonneg.trans hW.le
  let G (n : ℕ) : Set (ContinuousBlock n) := {w | (continuousServiceSum w : ℝ) ≤ n * m}
  have hGm (n : ℕ) : MeasurableSet (G n) :=
    measurableSet_le (NNReal.continuous_coe.measurable.comp (ContinuousCode.measurable_continuousServiceSum n))
      measurable_const
  let w (n : ℕ) (x : ContinuousBlock n) (i : ℕ) (_ : ContinuousBlock i) :=
    continuousExtendBlock x i
  have hw (n i : ℕ) : Measurable (fun z : ContinuousBlock n × ContinuousBlock i => w n z.1 i z.2) :=
    (measurable_continuousExtendBlock n i).comp measurable_fst
  have hout (n : ℕ) : (((continuousServices W n).prod (continuousServices F n)).map
      (fun z : ContinuousBlock n × ContinuousBlock n => continuousPolicyGaps (w n z.1) z.2)) =
        continuousServices Q n := by
    simpa only [w, continuousPolicyGaps_idleWord] using continuousBlockAdd_output W F n
  have h := eventual_continuous_iid_output_packing F Q hF
    (continuousAdditiveOutput_finiteEntropy W F hF hWm hFm).1 (continuousServices W) w hw hout
    G hGm (show 0 < (1 / 2 : ℝ≥0∞) by norm_num) hε
    (continuousServices_good_idle_mass W hWm hW) hr hR
  filter_upwards [h] with n hn
  obtain ⟨M, word, decode, hd, hword, herr, hrate'⟩ := hn
  let c : ContinuousCode n M := {
    encode := fun i u d => continuousLast d + continuousExtendBlock (word u) i
    measurable_encode := fun i _ => (measurable_continuousLast i).add measurable_const
    decode := decode ∘ continuousGaps
    measurable_decode := hd.comp (measurable_continuousGaps n) }
  refine ⟨M, c, ?_, hrate'⟩
  apply c.meets_of_conditional F (fb := .full) trivial
  · intro u
    exact ae_of_all _ (continuousIdleEncoder_ordered (fun u => continuousExtendBlock (word u)) u n)
  · intro u
    have he (s : ContinuousBlock n) : continuousLast (continuousRun c.encode u n s) =
        continuousServiceSum (word u) + continuousServiceSum s := by
      rw [← continuousBlockSum_gaps_of_run, continuousIdleEncoder_gaps, continuousServiceSum_blockAdd]
    simp_rw [he, ENNReal.coe_add]
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
      continuousServices_mean_sum]
    have hwc : (continuousServiceSum (word u) : ℝ) ≤ n * m := hword u
    have hwm := ENNReal.ofReal_le_ofReal hwc
    rw [ENNReal.ofReal_coe_nnreal] at hwm
    refine (add_le_add hwm (le_refl _)).trans ?_
    rw [← ENNReal.ofReal_toReal hFm, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n),
      ← ENNReal.ofReal_add (mul_nonneg (Nat.cast_nonneg n) hm0)
        (mul_nonneg (Nat.cast_nonneg n) ENNReal.toReal_nonneg)]
    apply ENNReal.ofReal_le_ofReal
    dsimp [m]
    ring_nf
    exact le_rfl
  · intro u
    have hm : MeasurableSet {y : ContinuousBlock n | decode y ≠ u} :=
      (measurableSet_eq_fun hd measurable_const).compl
    have hh := herr u
    rw [continuousPolicyLaw, Measure.map_apply (measurable_continuousPolicyGaps_fixed
      (fun _ => measurable_const) n) hm] at hh
    change continuousServices F n {s | decode (continuousGaps (continuousRun c.encode u n s)) ≠ u} ≤ ε
    have hpath (s : ContinuousBlock n) : continuousGaps (continuousRun c.encode u n s) =
        continuousBlockAdd (word u) s := continuousIdleEncoder_gaps word u s
    simp_rw [hpath]
    simpa only [Set.preimage, Set.mem_ofPred_eq, w, continuousPolicyGaps_idleWord] using hh

theorem continuousCapacityAt_full_eq_variational (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hF : ContinuousFiniteEntropy F) (hFm : continuousMean F ≠ ⊤)
    {rate : ℝ} (hI : continuousInterior F rate) :
    continuousCapacityAt F .full rate =
      ENNReal.ofReal (rate * continuousOptimum F (1 / rate - (continuousMean F).toReal)) := by
  let m := 1 / rate - (continuousMean F).toReal
  have hm : 0 < m := sub_pos.mpr ((lt_div_iff₀ hI.1).mpr (by simpa only [mul_comm] using hI.2))
  obtain ⟨β, hβ, hline⟩ := continuousOptimum_supporting_slope F hF hFm hm
  obtain ⟨W, hW, hopt, _⟩ := continuousOptimum_attained F hF hFm m
  let A := continuousOptimum F m - β * m
  let Q := continuousAdditiveOutput (W : Measure ℝ≥0) F
  obtain ⟨_, hA, hKL, _⟩ := continuousOptimum_supporting_KL F hF hFm hm.le hβ hline W hW hopt
  have hbr : A + β * (1 / rate - (continuousMean F).toReal) = continuousOptimum F m := by
    dsimp [m, A]
    ring
  apply le_antisymm
  · rw [← hbr]
    exact continuousCapacityAt_upper_of_support F Q .full hI.1 hA hβ.le hFm hI.2.le hKL
  refine le_iSup (fun R : {R : ℝ // ContinuousAchievableAt F .full rate R} =>
    ENNReal.ofReal (R : ℝ)) ⟨rate * continuousOptimum F m, ?_⟩
  apply continuousAchievableAt_of_all_fixed_errors
  intro γ hγ j
  have hc : 0 < continuousOptimum F m := continuousOptimum_positive F hF hFm hm
  let r := max ((continuousOptimum F m) / 2) (continuousOptimum F m - γ / (2 * rate))
  have hr : 0 < r := (by linarith : 0 < continuousOptimum F m / 2).trans_le (le_max_left _ _)
  have hrm : r < continuousOptimum F m := by
    exact max_lt (by linarith) (sub_lt_self _ (div_pos hγ (mul_pos zero_lt_two hI.1)))
  have hrate : rate * continuousOptimum F m - γ < rate * r := by
    have hq := mul_le_mul_of_nonneg_left (le_max_right
      (continuousOptimum F m / 2) (continuousOptimum F m - γ / (2 * rate))) hI.1.le
    have he : rate * (γ / (2 * rate)) = γ / 2 := by field_simp [hI.1.ne']
    rw [mul_sub, he] at hq
    linarith
  have hcont : ContinuousWithinAt (continuousOptimum F) (Ioi (0 : ℝ)) m := by
    have H := (continuousOptimum_concave F hF hFm).continuousOn_interior
    rw [interior_Ici] at H
    exact H m hm
  have hnear : ∀ᶠ t in 𝓝[Ioo (0 : ℝ) m] m, r < continuousOptimum F t :=
    (hcont.eventually (eventually_gt_nhds hrm)).filter_mono
      (nhdsWithin_mono _ Ioo_subset_Ioi_self)
  haveI : NeBot (𝓝[Ioo (0 : ℝ) m] m) := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hm.ne]
    exact ⟨hm.le, le_rfl⟩
  obtain ⟨m', hm', hu⟩ := (eventually_mem_nhdsWithin.and hnear).exists
  obtain ⟨V, hV, hv, _⟩ := continuousOptimum_attained F hF hFm m'
  have hVm := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hV
  have hVreal : (continuousMean (V : Measure ℝ≥0)).toReal ≤ m' := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hV
    rwa [ENNReal.toReal_ofReal hm'.1.le] at h
  have hf := eventual_continuous_full_codes (V : Measure ℝ≥0) F hF hVm hFm hI.1 hr
    (by dsimp [m] at hm'; linarith [hm'.2]) (hv ▸ hu)
    (ENNReal.ofReal_pos.mpr (by positivity : 0 < 1 / ((j : ℝ) + 1)))
  filter_upwards [hf, eventually_gt_atTop (0 : ℕ)] with n hn hn0
  obtain ⟨M, c, hc, ht⟩ := hn
  refine ⟨M, c, hc, hrate.trans ?_⟩
  apply (lt_div_iff₀ (show 0 < (n : ℝ) by exact_mod_cast hn0)).mpr
  rw [mul_assoc, mul_comm r (n : ℝ)]
  exact mul_lt_mul_of_pos_left (by exact_mod_cast ht) hI.1

end FifoFeedback
