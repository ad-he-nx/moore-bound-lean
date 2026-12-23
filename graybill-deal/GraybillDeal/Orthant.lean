module

public import GraybillDeal.Correction
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

set_option backward.isDefEq.respectTransparency false


/-! # Integration on the positive orthant -/

open MeasureTheory Set Filter
open scoped BigOperators Topology ENNReal

namespace GraybillDeal

noncomputable section

def positiveLine : Measure ℝ := volume.restrict (Ioi 0)

instance : SigmaFinite positiveLine := by unfold positiveLine; infer_instance

def orthantVolume (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ => positiveLine

instance (n : ℕ) : SigmaFinite (orthantVolume n) := by unfold orthantVolume; infer_instance

theorem ae_positive_orthant (n : ℕ) : ∀ᵐ t ∂orthantVolume n, ∀ i, 0 < t i := by
  apply eventually_all.2
  intro i
  exact Measure.tendsto_eval_ae_ae.eventually (ae_restrict_mem measurableSet_Ioi)

@[simp] theorem orthantVolume_eq_restrict (n : ℕ) :
    orthantVolume n = (volume : Measure (Fin n → ℝ)).restrict
      (Set.univ.pi fun _ => Ioi (0 : ℝ)) := by
  exact (Measure.restrict_pi_pi (fun _ : Fin n => volume) (fun _ => Ioi (0 : ℝ))).symm

theorem orthantVolume_ne_zero : orthantVolume 3 ≠ 0 := by
  let box : Set Coordinates := Set.univ.pi fun _ => Ioo (1 : ℝ) 2
  have hbox : orthantVolume 3 box = 1 := by
    change Measure.pi (fun _ : Fin 3 => positiveLine) box = 1
    rw [show box = Set.univ.pi (fun _ : Fin 3 => Ioo (1 : ℝ) 2) from rfl, Measure.pi_pi]
    have h : positiveLine (Ioo (1 : ℝ) 2) = 1 := by
      unfold positiveLine
      rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.2]
      · norm_num [Real.volume_Ioo]
      · intro x hx
        exact zero_lt_one.trans hx.1
    simp [h]
  intro h
  rw [h] at hbox
  simp at hbox

private theorem split_orthant_integral (i : Fin 3) {f : Coordinates → ℝ}
    (hf : Integrable f (orthantVolume 3)) :
    (∫ t, f t ∂orthantVolume 3) =
      ∫ v : Fin 2 → ℝ, (∫ u, f (i.insertNth u v) ∂positiveLine) ∂orthantVolume 2 := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i
  have hmp : MeasurePreserving e.symm (positiveLine.prod (orthantVolume 2)) (orthantVolume 3) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin 3 => positiveLine) i).symm
  have hint : Integrable (f ∘ e.symm) (positiveLine.prod (orthantVolume 2)) :=
    (hmp.integrable_comp_emb e.symm.measurableEmbedding).2 hf
  rw [← hmp.integral_comp']
  exact integral_prod_symm _ hint

private theorem split_orthant_integrable (i : Fin 3) {f : Coordinates → ℝ}
    (hf : Integrable f (orthantVolume 3)) :
    ∀ᵐ v : Fin 2 → ℝ ∂orthantVolume 2,
      Integrable (fun u => f (i.insertNth u v)) positiveLine := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i
  have hmp : MeasurePreserving e.symm (positiveLine.prod (orthantVolume 2)) (orthantVolume 3) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin 3 => positiveLine) i).symm
  have hint : Integrable (f ∘ e.symm) (positiveLine.prod (orthantVolume 2)) :=
    (hmp.integrable_comp_emb e.symm.measurableEmbedding).2 hf
  exact hint.prod_left_ae

theorem orthant_integral_eq_of_slice (i : Fin 3) {f g : Coordinates → ℝ}
    (hf : Integrable f (orthantVolume 3)) (hg : Integrable g (orthantVolume 3))
    (H : ∀ t, positive t →
      Integrable (fun u => f (slice t i u)) positiveLine →
      Integrable (fun u => g (slice t i u)) positiveLine →
      (∫ u, f (slice t i u) ∂positiveLine) = ∫ u, g (slice t i u) ∂positiveLine) :
    (∫ t, f t ∂orthantVolume 3) = ∫ t, g t ∂orthantVolume 3 := by
  rw [split_orthant_integral i hf, split_orthant_integral i hg]
  apply integral_congr_ae
  filter_upwards [ae_positive_orthant 2, split_orthant_integrable i hf,
    split_orthant_integrable i hg] with v hv hfv hgv
  let t : Coordinates := i.insertNth (1 : ℝ) v
  have hpos : positive t := by
    apply (i.forall_iff_succAbove (P := fun k => 0 < t k)).2
    exact ⟨by simp [t], fun j => by simpa [t] using hv j⟩
  have hslice (u : ℝ) : slice t i u = i.insertNth u v := by
    funext j
    have hall : ∀ k, slice t i u k = (i.insertNth (α := fun _ => ℝ) u v) k :=
      i.forall_iff_succAbove.2 ⟨by simp, fun k => by
        rw [slice_other t u (Fin.succAbove_ne i k)]
        simp [t]⟩
    exact hall j
  simpa only [hslice] using H t hpos (by simpa only [hslice]) (by simpa only [hslice])

theorem integrable_rpow_exp {a r : ℝ} (ha : -1 < a) (hr : 0 < r) :
    Integrable (fun u : ℝ => u ^ a * Real.exp (-r * u)) positiveLine := by
  have h := Real.GammaIntegral_convergent (show 0 < a + 1 by linarith)
  rw [add_sub_cancel_right] at h
  have hc := (integrableOn_Ioi_comp_mul_left_iff
    (fun u : ℝ => Real.exp (-u) * u ^ a) 0 hr).2 (by simpa using h)
  refine (hc.const_mul (r ^ a)⁻¹).congr ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))]
    with u hu
  have hu' : 0 < u := hu
  change (r ^ a)⁻¹ * (Real.exp (-(r * u)) * (r * u) ^ a) = u ^ a * Real.exp (-r * u)
  rw [Real.mul_rpow hr.le hu'.le, neg_mul]
  have hne := (Real.rpow_pos_of_pos hr a).ne'
  field_simp [hne]

theorem integrable_rpow_exp_poly {a r : ℝ} (ha : -1 < a) (hr : 0 < r) :
    Integrable (fun u : ℝ => u ^ a * Real.exp (-r * u) * (1 + u) ^ 3) positiveLine := by
  have H (k : ℕ) : Integrable (fun u : ℝ => u ^ a * Real.exp (-r * u) * u ^ k) positiveLine := by
    have hi := integrable_rpow_exp (a := a + k)
      (by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith) hr
    refine hi.congr ?_
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi : MeasurableSet (Ioi (0 : ℝ)))]
      with u hu
    rw [Real.rpow_add (show 0 < u from hu), Real.rpow_natCast]
    ring
  have h := (((H 0).add ((H 1).const_mul 3)).add ((H 2).const_mul 3)).add (H 3)
  refine h.congr (Eventually.of_forall fun u => ?_)
  simp only [Pi.add_apply, pow_zero, pow_one]
  ring

def exponential (r : Coordinates) (t : Coordinates) : ℝ :=
  Real.exp (-∑ i, r i * t i)

theorem exponential_eq_prod (r t : Coordinates) :
    exponential r t = ∏ i, Real.exp (-r i * t i) := by
  unfold exponential
  rw [← Real.exp_sum, ← Finset.sum_neg_distrib]
  simp only [neg_mul]

def gammaKernel (a r : Coordinates) (t : Coordinates) : ℝ :=
  (∏ i, t i ^ (a i - 1)) * exponential r t

theorem gammaKernel_pos (a r : Coordinates) {t : Coordinates} (ht : positive t) :
    0 < gammaKernel a r t :=
  mul_pos (Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (ht i) _) (Real.exp_pos _)

theorem integrable_gammaKernel_poly {a r : Coordinates} (ha : positive a) (hr : positive r) :
    Integrable (fun t => gammaKernel a r t * (1 + W t) ^ 3) (orthantVolume 3) := by
  have hf := Integrable.fin_nat_prod
    (fun i : Fin 3 => integrable_rpow_exp_poly (show -1 < a i - 1 by linarith [ha i]) (hr i))
  refine hf.mono' (by
    unfold gammaKernel exponential W
    apply Measurable.aestronglyMeasurable
    fun_prop) ?_
  filter_upwards [ae_positive_orthant 3] with t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (gammaKernel_pos a r ht).le
    (pow_nonneg (by linarith [W_pos ht]) _))]
  change gammaKernel a r t * (1 + W t) ^ 3 ≤
    ∏ i : Fin 3, t i ^ (a i - 1) * Real.exp (-r i * t i) * (1 + t i) ^ 3
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← exponential_eq_prod, Finset.prod_pow]
  change gammaKernel a r t * (1 + W t) ^ 3 ≤ gammaKernel a r t * (∏ i : Fin 3, (1 + t i)) ^ 3
  apply mul_le_mul_of_nonneg_left _ (gammaKernel_pos a r ht).le
  apply pow_le_pow_left₀ (by linarith [W_pos ht]) _ 3
  rw [W_eq, Fin.prod_univ_three]
  have h₀ := (ht 0).le
  have h₁ := (ht 1).le
  have h₂ := (ht 2).le
  nlinarith [mul_nonneg h₀ h₁, mul_nonneg h₀ h₂, mul_nonneg h₁ h₂,
    mul_nonneg (mul_nonneg h₀ h₁) h₂]

theorem integrable_of_gammaKernel_bound {a r : Coordinates} (ha : positive a) (hr : positive r)
    {f : Coordinates → ℝ} (hf : Measurable f) {K : ℝ}
    (hb : ∀ t, positive t → |f t| ≤ K * (gammaKernel a r t * (1 + W t) ^ 3)) :
    Integrable f (orthantVolume 3) := by
  refine ((integrable_gammaKernel_poly ha hr).const_mul K).mono' hf.aestronglyMeasurable ?_
  filter_upwards [ae_positive_orthant 3] with t ht
  simpa only [Real.norm_eq_abs] using hb t ht

end
end GraybillDeal
