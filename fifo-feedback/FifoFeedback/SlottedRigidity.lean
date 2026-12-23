module

public import FifoFeedback.AdditiveOutput
public import FifoFeedback.SlottedContact
public import Mathlib.Data.Fin.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Ring

@[expose] public section

set_option backward.privateInPublic true


/-!
# Excluding staircase service in slots

A staircase mass is uniform modulo its step width. Adding an independent
idle time preserves that property. A strictly positive exponential tilt
of the staircase assigns different masses to the first two residues.
-/

namespace FifoFeedback

open scoped ENNReal Topology
open Filter

private noncomputable def residues (p : PMF ℕ) (d : ℕ) [NeZero d] : PMF (Fin d) :=
  p.map (Fin.ofNat d)

private theorem residues_apply (p : PMF ℕ) {d : ℕ} [NeZero d] (r : Fin d) :
    residues p d r = ∑' k : ℕ, p (k * d + r.val) := by
  classical
  rw [residues, PMF.map_apply]
  rw [← (Nat.divModEquiv d).symm.tsum_eq, ENNReal.tsum_prod']
  apply tsum_congr
  intro k
  have h (i : Fin d) : Fin.ofNat d (k * d + i.val) = i :=
    Fin.ext (Nat.mul_add_mod_of_lt i.isLt)
  simp only [Nat.divModEquiv_symm_apply, h, tsum_fintype]
  rw [Finset.sum_eq_single r]
  · simp
  · intro b _ hb
    exact if_neg (Ne.symm hb)
  · simp

private theorem residue_shift (d : ℕ) [NeZero d] (w s : ℕ) :
    Fin.ofNat d (w + s) = Fin.ofNat d w + Fin.ofNat d s := by
  apply Fin.ext
  exact Nat.add_mod _ _ _

private theorem residues_uniform_add (idle service : PMF ℕ) {d : ℕ} [NeZero d]
    {c : ℝ≥0∞} (h : ∀ r : Fin d, residues service d r = c) :
    ∀ r : Fin d, residues (additiveOutput idle service) d r = c := by
  classical
  intro r
  rw [residues, additiveOutput, PMF.map_bind, PMF.bind_apply]
  have hshift (w : ℕ) :
      ((service.map (fun s => w + s)).map (Fin.ofNat d)) r = c := by
    rw [PMF.map_comp]
    have hf : Fin.ofNat d ∘ (fun s => w + s) = (fun i => Fin.ofNat d w + i) ∘ Fin.ofNat d :=
      funext (residue_shift d w)
    rw [hf, ← PMF.map_comp]
    change ((residues service d).map (fun i => Fin.ofNat d w + i)) r = c
    rw [PMF.map_apply, tsum_eq_single (r - Fin.ofNat d w)]
    · simp [h]
    · intro b hb
      rw [if_neg]
      intro heq
      apply hb
      rw [heq, add_comm (Fin.ofNat d w), add_sub_cancel_right]
  simp_rw [shiftLaw, hshift, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

private theorem least_period_dvd {h : ℕ → ℝ} {d j : ℕ} (hd : 0 < d)
    (hperiod : IsPeriod h d) (hmin : ∀ i, 0 < i → IsPeriod h i → d ≤ i)
    (hj : IsPeriod h j) :
    d ∣ j := by
  have hmul := hperiod.mul (j / d)
  have hdiv := Nat.div_mul_le_self j d
  have hrem := hmul.sub hj hdiv
  rw [show j - j / d * d = j % d by
    have he := Nat.div_add_mod' j d
    omega] at hrem
  apply Nat.dvd_of_mod_eq_zero
  by_contra! hn
  exact (not_le_of_gt (Nat.mod_lt j hd)) (hmin _ (Nat.pos_of_ne_zero hn) hrem)

private theorem staircase_rows {f : ℕ → ℝ} {h : ℕ → ℝ} {d : ℕ} (hd : 0 < d)
    (hperiod : IsPeriod h d) (hmin : ∀ i, 0 < i → IsPeriod h i → d ≤ i)
    (hmono : Antitone f) (hdrop : ∀ j, f (j + 1) < f j → IsPeriod h (j + 1))
    (k r : ℕ) (hr : r < d) :
    f (k * d + r) = f (k * d) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have he : f (k * d + r + 1) = f (k * d + r) := by
      apply le_antisymm (hmono (Nat.le_succ _))
      by_contra! hh
      have hv := least_period_dvd hd hperiod hmin (hdrop (k * d + r) hh)
      have hmod := Nat.mod_eq_zero_of_dvd hv
      rw [Nat.add_assoc, Nat.mul_add_mod_of_lt hr] at hmod
      omega
    rw [Nat.add_succ, he, ih (by omega)]

private theorem no_tilted_staircase {d : ℕ} (hd : 1 < d) (idle service : PMF ℕ)
    (hs0 : service 0 ≠ 0) {a b : ℝ} (ha : 0 < a) (hb : 1 < b)
    (hrows : ∀ k r : ℕ, r < d → service (k * d + r) = service (k * d))
    (htilt : ∀ n, ((additiveOutput idle service) n).toReal = a * b ^ n * (service n).toReal) :
    False := by
  let _ : NeZero d := ⟨by omega⟩
  let q := additiveOutput idle service
  let r0 : Fin d := ⟨0, by omega⟩
  let r1 : Fin d := ⟨1, hd⟩
  have hf_uniform (r : Fin d) : residues service d r = ∑' k : ℕ, service (k * d) := by
    rw [residues_apply]
    exact tsum_congr (fun k => hrows k r.val r.isLt)
  have hq_uniform := residues_uniform_add idle service hf_uniform
  have hratio (k : ℕ) : q (k * d + 1) = ENNReal.ofReal b * q (k * d) := by
    rw [← ENNReal.ofReal_toReal (q.apply_ne_top (k * d + 1)), htilt, hrows _ _ hd, pow_succ]
    rw [← ENNReal.ofReal_toReal (q.apply_ne_top (k * d)), htilt, ← ENNReal.ofReal_mul (by linarith)]
    congr 1
    ring
  have h : residues q d r1 = residues q d r0 :=
    (hq_uniform r1).trans (hq_uniform r0).symm
  have heq : residues q d r0 = ENNReal.ofReal b * residues q d r0 := by
    calc
      _ = residues q d r1 := h.symm
      _ = _ := by
        rw [residues_apply q r1, residues_apply q r0]
        change (∑' k : ℕ, q (k * d + 1)) = ENNReal.ofReal b * ∑' k : ℕ, q (k * d + 0)
        simp_rw [add_zero, hratio, ENNReal.tsum_mul_left]
  have hpos : 0 < (residues q d r0).toReal := by
    apply ENNReal.toReal_pos _ ((residues q d).apply_ne_top _)
    rw [residues_apply]
    intro hz
    have hq0 : q 0 ≤ ∑' k : ℕ, q (k * d + r0.val) := by
      simpa [r0] using (ENNReal.le_tsum (f := fun k : ℕ => q (k * d + r0.val)) 0)
    have h0 := nonpos_iff_eq_zero.mp (hz ▸ hq0)
    have hs : 0 < (service 0).toReal := ENNReal.toReal_pos hs0 (service.apply_ne_top 0)
    have hh := htilt 0
    change (q 0).toReal = _ at hh
    rw [h0] at hh
    simp only [ENNReal.toReal_zero, pow_zero, mul_one] at hh
    exact (mul_pos ha hs).ne' hh.symm
  have hreal := congrArg ENNReal.toReal heq
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith : 0 ≤ b)] at hreal
  nlinarith

/-- The slotted entropy-contact argument, including the transform obstruction
in the form of an obstruction on residues. -/
theorem geometric_of_affine_contact_and_tilt (idle service : PMF ℕ)
    {A κ m a b : ℝ} (ha : 0 < a) (hb : 1 < b)
    (hf : ∀ i, 0 < (service i).toReal) (hmono : Antitone (fun i => (service i).toReal))
    (hmean : HasSum (fun i : ℕ => (service i).toReal * (i : ℝ)) m)
    (hJ : ∀ w : ℕ, HasSum (fun j : ℕ => (service j).toReal *
      (-Real.log (service (w + j)).toReal)) (A + κ * w))
    (htilt : ∀ n, ((additiveOutput idle service) n).toReal = a * b ^ n * (service n).toReal) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∀ n : ℕ, (service n).toReal = θ * (1 - θ) ^ n := by
  classical
  let f (i : ℕ) := (service i).toReal
  let h := logMassCorrection f κ
  have hs : HasSum f 1 := by
    apply (ENNReal.summable_toReal service.tsum_coe_ne_top).hasSum_iff.mpr
    have hsum := ENNReal.tsum_toReal_eq service.apply_ne_top
    simpa only [PMF.tsum_coe, ENNReal.toReal_one] using hsum.symm
  have hdrop (j : ℕ) (hj : f (j + 1) < f j) : IsPeriod h (j + 1) :=
    service_drop_is_period hf hmono hs hmean hJ hj
  have hex : ∃ d : ℕ, 0 < d ∧ IsPeriod h d := by
    by_contra! hn
    have hconst (j : ℕ) : f j = f 0 := by
      induction j with
      | zero => rfl
      | succ j ih =>
        have hle := hmono (Nat.le_succ j)
        have hge : f j ≤ f (j + 1) := le_of_not_gt (fun hj => hn _ (Nat.succ_pos j) (hdrop j hj))
        exact (le_antisymm hle hge).trans ih
    have hz : Tendsto f atTop (𝓝 0) := hs.summable.tendsto_atTop_zero
    rw [show f = (fun _ => f 0) from funext hconst] at hz
    have hzero : f 0 = 0 := tendsto_nhds_unique tendsto_const_nhds hz
    exact (hf 0).ne' hzero
  let d := Nat.find hex
  have hd : 0 < d := (Nat.find_spec hex).1
  have hp : IsPeriod h d := (Nat.find_spec hex).2
  have hmin (i : ℕ) (hi : 0 < i) (hp' : IsPeriod h i) : d ≤ i :=
    Nat.find_min' hex ⟨hi, hp'⟩
  have h₁ : d = 1 := by
    by_contra hn
    have hd' : 1 < d := by omega
    apply no_tilted_staircase hd' idle service (fun h0 => by simpa [h0] using hf 0)
      ha hb _ htilt
    intro k r hr
    exact (ENNReal.toReal_eq_toReal_iff' (service.apply_ne_top _) (service.apply_ne_top _)).mp
      (staircase_rows hd hp hmin hmono hdrop k r hr)
  have hstep (n : ℕ) : f (n + 1) = f n * Real.exp (-κ) := by
    have hh := hp n
    rw [h₁] at hh
    change logMassCorrection f κ (n + 1) = logMassCorrection f κ n at hh
    unfold logMassCorrection at hh
    push_cast at hh
    have hlog : Real.log (f (n + 1)) = Real.log (f n) + -κ := by linarith
    calc
      _ = Real.exp (Real.log (f (n + 1))) := (Real.exp_log (hf (n + 1))).symm
      _ = _ := by rw [hlog, Real.exp_add, Real.exp_log (show 0 < f n from hf n)]
  let r := Real.exp (-κ)
  have hrpos : 0 < r := Real.exp_pos _
  have hform (n : ℕ) : f n = f 0 * r ^ n := by
    induction n with
    | zero => simp
    | succ n ih => rw [hstep, ih, pow_succ, mul_assoc]
  have hrle : r ≤ 1 := by
    have hh := hmono (Nat.zero_le 1)
    change f 1 ≤ f 0 at hh
    rw [hform, pow_one] at hh
    exact le_of_mul_le_mul_left (by simpa using hh) (hf 0)
  have hr : r < 1 := by
    by_contra! hn
    have hsame : r = 1 := le_antisymm hrle hn
    have hz : Tendsto f atTop (𝓝 0) := hs.summable.tendsto_atTop_zero
    rw [show f = (fun _ => f 0) from funext (fun n => by rw [hform, hsame, one_pow, mul_one])] at hz
    exact (hf 0).ne' (tendsto_nhds_unique tendsto_const_nhds hz)
  have hg := (hasSum_geometric_of_lt_one hrpos.le hr).mul_left (f 0)
  simp_rw [← hform] at hg
  have heq := hs.unique hg
  have h0 : f 0 = 1 - r := by
    apply (eq_div_iff (sub_ne_zero.mpr hr.ne')).mp at heq
    linarith
  refine ⟨f 0, hf 0, by linarith, fun n => ?_⟩
  simpa only [h0, sub_sub_cancel] using hform n

end FifoFeedback
