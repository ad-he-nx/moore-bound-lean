module

public import CookBorromean.TripleConservation

@[expose] public section

set_option backward.privateInPublic true
set_option backward.isDefEq.respectTransparency false


/-! Endpoint identity for the signed triple integral of three disjoint moving loops. -/

open Set MeasureTheory Metric
open scoped ContDiff Matrix

namespace CookBorromean.Borromean

noncomputable section

local notation "strip" => Icc (0 : ℝ) 1
local notation "angles" => Icc (0 : ℝ) period

private theorem swap_interval_volume {f : ℝ → V → ℝ} {a b R : ℝ} (hab : a ≤ b)
    (hf : Continuous (Function.uncurry f)) (hz : ∀ t ∈ Icc a b, ∀ x, R < ‖x‖ → f t x = 0) :
    (∫ t in a..b, ∫ x, f t x) = ∫ x, ∫ t in a..b, f t x := by
  apply intervalIntegral_integral_swap
  rw [uIoc_of_le hab]
  let K := closedBall (0 : V) R
  have hI : IntegrableOn (Function.uncurry f) (Ioc a b ×ˢ K) ((volume : Measure ℝ).prod volume) :=
    (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod (isCompact_closedBall (0 : V) R))).mono_set
      (prod_mono Ioc_subset_Icc_self Subset.rfl)
  have he : ((volume : Measure ℝ).restrict (Ioc a b)).prod (volume : Measure V) =
      ((volume : Measure ℝ).prod volume).restrict (Ioc a b ×ˢ univ) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [he]
  have h : ∀ᵐ p ∂((volume : Measure ℝ).prod volume).restrict (Ioc a b ×ˢ univ),
      p ∉ Ioc a b ×ˢ K → Function.uncurry f p = 0 := by
    rw [ae_restrict_iff' (measurableSet_Ioc.prod MeasurableSet.univ)]
    apply Filter.Eventually.of_forall
    rintro ⟨t, x⟩ ht hx
    have hxn : x ∉ K := fun hK => hx ⟨ht.1, hK⟩
    exact hz t (Ioc_subset_Icc_self ht.1) x (by
      simpa only [K, mem_closedBall, dist_zero_right, not_le] using hxn)
  have hI' : IntegrableOn (Function.uncurry f) (Ioc a b ×ˢ K)
      (((volume : Measure ℝ).prod volume).restrict (Ioc a b ×ˢ univ)) := by
    rw [IntegrableOn, Measure.restrict_restrict_of_subset (prod_mono Subset.rfl (subset_univ K))]
    exact hI
  exact hI'.integrable_of_ae_notMem_eq_zero h

/-- A spatial potential propagated along one loop. -/
structure SweptPotential (H : LoopMotion) (ρ : V → ℝ) where
  field : ℝ × V → V
  smooth : ContDiff ℝ 1 field
  time_eq : ∀ t x, timeD field (t, x) = H.sweep ρ (t, x)
  curl_eq : ∀ t x, 0 ≤ t → curl (spaceD field (t, x)) = H.flux ρ (t, x)

def SweptPotential.ofInitial (H : LoopMotion) (ρ : V → ℝ) (hρ : ContDiff ℝ 1 ρ)
    (A : V → V) (hA : ContDiff ℝ 1 A) (h : ∀ x, curl (fderiv ℝ A x) = H.flux ρ (0, x)) :
    SweptPotential H ρ where
  field := H.potential ρ A
  smooth := H.potential_smooth ρ hρ hA
  time_eq := H.potential_timeD ρ hρ hA
  curl_eq := H.potential_curl ρ hρ hA h

private theorem fields_closed_on_tube {H G : LoopMotion} {ρ : V → ℝ} (A : SweptPotential G ρ)
    {ε t u : ℝ} {z : V} (ht : 0 ≤ t) (hz : ‖z‖ ≤ ε)
    (hρ : ∀ x, ε < ‖x‖ → ρ x = 0)
    (hgap : ∀ v ∈ angles, 2 * ε < dist (H.curve (t, u)) (G.curve (t, v))) :
    timeD (pullbackAngle H A.field z) (t, u) = spaceD (pullbackTime H A.field z) (t, u) 1 := by
  have h (v : ℝ) (hv : v ∈ angles) : ρ (H.curve (t, u) + z - G.curve (t, v)) = 0 := by
    apply hρ
    have ht := dist_triangle (H.curve (t, u)) (H.curve (t, u) + z) (G.curve (t, v))
    have he : dist (H.curve (t, u)) (H.curve (t, u) + z) = ‖z‖ := by
      rw [dist_comm, dist_eq_norm, add_sub_cancel_left]
    rw [he, dist_eq_norm (H.curve (t, u) + z)] at ht
    linarith only [hgap v hv, ht, hz]
  apply pullback_closed H A.smooth z t u
  · rw [A.time_eq]
    exact G.sweep_zero ρ h
  · rw [A.curl_eq t _ ht]
    exact G.flux_zero ρ h

def signedTriple (a : Fin 3 → V) : ℝ := a 0 ⬝ᵥ (a 2 ⨯₃ a 1)

variable (H : Fin 3 → LoopMotion) (ρ : V → ℝ) (A : ∀ i, SweptPotential (H i) ρ)

private def tripleRate (i : Fin 3) (p : ℝ × V) : ℝ :=
  (H i).sweep ρ p ⬝ᵥ ((A (missedDisk i)).field p ⨯₃ (A (piercedDisk i)).field p)

private theorem tripleRate_continuous (hρ : ContDiff ℝ 1 ρ) (i : Fin 3) :
    Continuous (tripleRate H ρ A i) :=
  (contDiff_dot ((H i).sweep_smooth ρ hρ)
    (contDiff_cross (A (missedDisk i)).smooth (A (piercedDisk i)).smooth)).continuous

private theorem integral_tripleRate_eq_zero (hρ : ContDiff ℝ 1 ρ) {ε R : ℝ}
    (hk : ∀ x, ε < ‖x‖ → ρ x = 0)
    (hbound : ∀ j t, t ∈ strip → ∀ x, R < ‖x‖ → (A j).field (t, x) = 0)
    (hgap : ∀ i j : Fin 3, i ≠ j → ∀ t ∈ strip, ∀ s ∈ angles, ∀ u ∈ angles,
      2 * ε < dist ((H i).curve (t, s)) ((H j).curve (t, u)))
    (hstart : ∀ i s, s ∈ angles → ∀ z, ‖z‖ ≤ ε →
      (A (missedDisk i)).field (0, (H i).curve (0, s) + z) = 0)
    (hend : ∀ i s, s ∈ angles → angleD (H i).curve (1, s) = 0) (i : Fin 3) :
    (∫ t in (0 : ℝ)..1, ∫ x, tripleRate H ρ A i (t, x)) = 0 := by
  let j := missedDisk i
  let k := piercedDisk i
  let G := H i
  let B := (A j).field
  let C := (A k).field
  let W (t s : ℝ) (x : V) := ρ (x - G.curve (t, s)) *
    ((timeD G.curve (t, s) ⨯₃ angleD G.curve (t, s)) ⬝ᵥ (B (t, x) ⨯₃ C (t, x)))
  let Q (t s : ℝ) (z : V) :=
    pullbackTime G B z (t, s) * pullbackAngle G C z (t, s) -
    pullbackAngle G B z (t, s) * pullbackTime G C z (t, s)
  have hW (t : ℝ) : Continuous (Function.uncurry (W t)) := by
    have hB : ContDiff ℝ 1 B := (A j).smooth
    have hC : ContDiff ℝ 1 C := (A k).smooth
    have ht₁ : ContDiff ℝ 1 (fun p : ℝ × V => (t, p.1)) := contDiff_const.prodMk contDiff_fst
    have ht₂ : ContDiff ℝ 1 (fun p : ℝ × V => (t, p.2)) := contDiff_const.prodMk contDiff_snd
    exact ((hρ.comp (contDiff_snd.sub ((G.smooth.of_le (by norm_num)).comp ht₁))).mul
      (contDiff_dot (contDiff_cross ((contDiff_timeD (n := 1) G.smooth).comp ht₁)
        ((contDiff_angleD G.smooth).comp ht₁)) (contDiff_cross (hB.comp ht₂) (hC.comp ht₂)))).continuous
  have hQ : ContDiff ℝ 1 (fun p : (ℝ × V) × ℝ => ρ p.1.2 * Q p.1.1 p.2 p.1.2) := by
    let f (p : (ℝ × V) × ℝ) := (p.1.1, p.2)
    have hf : ContDiff ℝ 1 f := contDiff_fst.fst.prodMk contDiff_snd
    let loc (p : (ℝ × V) × ℝ) := (p.1.1, G.curve (f p) + p.1.2)
    have hl : ContDiff ℝ 1 loc := contDiff_fst.fst.prodMk
      (((G.smooth.of_le (by norm_num)).comp hf).add contDiff_fst.snd)
    have hB := (A j).smooth.comp hl
    have hC := (A k).smooth.comp hl
    have hu := (contDiff_timeD (n := 1) G.smooth).comp hf
    have hv := (contDiff_angleD G.smooth).comp hf
    exact (hρ.comp contDiff_fst.snd).mul
      (((contDiff_dot hB hu).mul (contDiff_dot hC hv)).sub
        ((contDiff_dot hB hv).mul (contDiff_dot hC hu)))
  have hdot (t : ℝ) (x : V) : tripleRate H ρ A i (t, x) = ∫ s in (0 : ℝ)..period, W t s x := by
    let D := dotCLM (B (t, x) ⨯₃ C (t, x))
    have hc : Continuous fun s => G.sweepIntegrand ρ ((t, x), s) :=
      (G.sweepIntegrand_smooth ρ hρ).continuous.comp (continuous_const.prodMk continuous_id)
    rw [show tripleRate H ρ A i (t, x) = D (∫ s in (0 : ℝ)..period,
      G.sweepIntegrand ρ ((t, x), s)) from rfl, ← D.intervalIntegral_comp_comm (hc.intervalIntegrable _ _)]
    apply intervalIntegral.integral_congr
    intro s _
    exact smul_dotProduct (ρ (x - G.curve (t, s)))
      (timeD G.curve (t, s) ⨯₃ angleD G.curve (t, s)) (B (t, x) ⨯₃ C (t, x))
  have htranslate (t s : ℝ) : (∫ x, W t s x) = ∫ z, ρ z * Q t s z := by
    rw [← integral_add_right_eq_self (W t s) (G.curve (t, s))]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro z
    dsimp only [W, Q, pullbackTime, pullbackAngle]
    rw [add_sub_cancel_right, add_comm z, cross_dot_cross]
    simp only [dotProduct_comm (timeD G.curve (t, s)), dotProduct_comm (angleD G.curve (t, s))]
    ring
  have hInt (z : V) : (∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..period, ρ z * Q t s z) = 0 := by
    by_cases hz : ‖z‖ ≤ ε
    · have hij : i ≠ j := by dsimp [j]; fin_cases i <;> decide
      have hik : i ≠ k := by dsimp [k]; fin_cases i <;> decide
      have he := pullback_integral_zero (pullbackTime_smooth G (A j).smooth z)
        (pullbackAngle_smooth G (A j).smooth z) (pullbackTime_smooth G (A k).smooth z)
        (pullbackAngle_smooth G (A k).smooth z)
        (fun t ht s hs => fields_closed_on_tube (A j) ht.1 hz hk (hgap i j hij t ht s hs))
        (fun t ht s hs => fields_closed_on_tube (A k) ht.1 hz hk (hgap i k hik t ht s hs))
        (pullbackTime_seam G B z) (pullbackTime_seam G C z)
        (fun s hs => by
          change (A (missedDisk i)).field (0, (H i).curve (0, s) + z) ⬝ᵥ angleD (H i).curve (0, s) = 0
          rw [hstart i s hs z hz, zero_dotProduct])
        (fun s hs => by
          change C (1, G.curve (1, s) + z) ⬝ᵥ angleD (H i).curve (1, s) = 0
          rw [hend i s hs, dotProduct_zero])
      simp_rw [intervalIntegral.integral_const_mul]
      change ρ z * (∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..period, Q t s z) = 0
      rw [he, mul_zero]
    · simp [hk z (lt_of_not_ge hz)]
  calc
    _ = ∫ t in (0 : ℝ)..1, ∫ x, ∫ s in (0 : ℝ)..period, W t s x := by simp_rw [hdot]
    _ = ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..period, ∫ x, W t s x := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      exact (swap_interval_volume (f := W t) (R := R) period_pos.le (hW t) fun _ _ x hx => by
        simp [W, show B (t, x) = 0 from hbound j t ht x hx]).symm
    _ = ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..period, ∫ z, ρ z * Q t s z := by simp_rw [htranslate]
    _ = ∫ t in (0 : ℝ)..1, ∫ z, ∫ s in (0 : ℝ)..period, ρ z * Q t s z := by
      apply intervalIntegral.integral_congr
      intro t _
      exact swap_interval_volume (f := fun s z => ρ z * Q t s z) (R := ε) period_pos.le
        (hQ.continuous.comp ((continuous_const.prodMk continuous_snd).prodMk continuous_fst))
        (fun _ _ z hz => by simp [hk z hz])
    _ = ∫ z, ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..period, ρ z * Q t s z :=
      swap_interval_volume (f := fun t z => ∫ s in (0 : ℝ)..period, ρ z * Q t s z) (R := ε)
        zero_le_one (contDiff_intervalParameter hQ period_pos.le).continuous
        (fun _ _ z hz => by simp [hk z hz])
    _ = 0 := by simp only [hInt, integral_zero]

/-- The integral of the signed triple product of the initial potentials is
preserved by disjoint motion to constant loops. -/
theorem signedTriple_integral_eq (hρ : ContDiff ℝ 1 ρ) {ε R : ℝ}
    (hk : ∀ x, ε < ‖x‖ → ρ x = 0)
    (hbound : ∀ j t, t ∈ strip → ∀ x, R < ‖x‖ → (A j).field (t, x) = 0)
    (hgap : ∀ i j : Fin 3, i ≠ j → ∀ t ∈ strip, ∀ s ∈ angles, ∀ u ∈ angles,
      2 * ε < dist ((H i).curve (t, s)) ((H j).curve (t, u)))
    (hstart : ∀ i s, s ∈ angles → ∀ z, ‖z‖ ≤ ε →
      (A (missedDisk i)).field (0, (H i).curve (0, s) + z) = 0)
    (hend : ∀ i s, s ∈ angles → angleD (H i).curve (1, s) = 0) :
    (∫ x, signedTriple (fun i => (A i).field (1, x))) =
      ∫ x, signedTriple (fun i => (A i).field (0, x)) := by
  let J (t : ℝ) (x : V) := signedTriple (fun i => (A i).field (t, x))
  have hc (t : ℝ) : Continuous (J t) := (contDiff_dot (A 0).smooth
    (contDiff_cross (A 2).smooth (A 1).smooth)).continuous.comp
    (continuous_const.prodMk continuous_id)
  have hi (t : ℝ) (ht : t ∈ strip) : Integrable (J t) := (hc t).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) fun x hx => by
      by_contra! hn
      exact hx (by simp [J, signedTriple, hbound 0 t ht x (by simpa using hn)]))
  have hdt (t : ℝ) (x : V) : HasDerivAt (fun u => J u x) (∑ i, tripleRate H ρ A i (t, x)) t := by
    have hd (i : Fin 3) : HasDerivAt (fun u => (A i).field (u, x)) ((H i).sweep ρ (t, x)) t := by
      rw [← (A i).time_eq]
      exact hasDerivAt_timeD ((A i).smooth.differentiable (by norm_num) (t, x))
    have h := hasDerivAt_dot (hd 0) (hasDerivAt_cross (hd 2) (hd 1))
    convert h using 1 <;> try rfl
    simp only [Fin.sum_univ_three, tripleRate, dotProduct_add]
    change ((H 0).sweep ρ (t, x) ⬝ᵥ ((A 2).field (t, x) ⨯₃ (A 1).field (t, x))) +
      ((H 1).sweep ρ (t, x) ⬝ᵥ ((A 0).field (t, x) ⨯₃ (A 2).field (t, x))) +
      ((H 2).sweep ρ (t, x) ⬝ᵥ ((A 1).field (t, x) ⨯₃ (A 0).field (t, x))) = _
    rw [triple_product_permutation ((A 0).field (t, x)) ((H 2).sweep ρ (t, x)),
      ← triple_product_permutation ((H 1).sweep ρ (t, x)) ((A 0).field (t, x))]
    abel
  have hFTC (x : V) : (∫ t in (0 : ℝ)..1, ∑ i, tripleRate H ρ A i (t, x)) = J 1 x - J 0 x := by
    have hC : Continuous (fun t => ∑ i, tripleRate H ρ A i (t, x)) :=
      continuous_finset_sum _ fun i _ => (tripleRate_continuous H ρ A hρ i).comp
        (continuous_id.prodMk continuous_const)
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hdt t x) (hC.intervalIntegrable _ _)
  apply sub_eq_zero.mp
  change (∫ x, J 1 x) - (∫ x, J 0 x) = 0
  rw [← integral_sub (hi 1 ⟨zero_le_one, le_rfl⟩) (hi 0 ⟨le_rfl, zero_le_one⟩)]
  have he : (fun x => J 1 x - J 0 x) = fun x => ∑ i, ∫ t in (0 : ℝ)..1, tripleRate H ρ A i (t, x) := by
    funext x
    rw [← hFTC x]
    exact intervalIntegral.integral_finset_sum (f := fun i t => tripleRate H ρ A i (t, x)) fun i _ =>
      ((tripleRate_continuous H ρ A hρ i).comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
  rw [he]
  have hz (i : Fin 3) (t : ℝ) (ht : t ∈ strip) (x : V) (hx : R < ‖x‖) :
      tripleRate H ρ A i (t, x) = 0 := by
    simp [tripleRate, hbound (missedDisk i) t ht x hx]
  have hI (i : Fin 3) : Integrable (fun x => ∫ t in (0 : ℝ)..1, tripleRate H ρ A i (t, x)) := by
    have hC := (contDiff_intervalParameter
      ((contDiff_dot ((H i).sweep_smooth ρ hρ)
        (contDiff_cross (A (missedDisk i)).smooth (A (piercedDisk i)).smooth)).comp
          (contDiff_snd.prodMk contDiff_fst)) zero_le_one).continuous
    apply hC.integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R)
    intro x hx
    by_contra! hn
    apply hx
    conv_rhs => rw [show (0 : ℝ) = (∫ _t in (0 : ℝ)..1, (0 : ℝ)) by simp]
    exact intervalIntegral.integral_congr fun t ht => hz i t
      (by simpa only [uIcc_of_le zero_le_one] using ht) x (by simpa using hn)
  rw [integral_finset_sum _ fun i _ => hI i]
  apply Finset.sum_eq_zero
  intro i _
  rw [← swap_interval_volume (f := fun t x => tripleRate H ρ A i (t, x)) (R := R)
    zero_le_one (tripleRate_continuous H ρ A hρ i) (hz i)]
  exact integral_tripleRate_eq_zero H ρ A hρ hk hbound hgap hstart hend i

end
end CookBorromean.Borromean
