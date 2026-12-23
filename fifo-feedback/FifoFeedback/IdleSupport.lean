module

public import FifoFeedback.AdditiveOutput
public import FifoFeedback.Residual

@[expose] public section

set_option backward.privateInPublic true


/-! # Full idle support from two independent output gaps -/

namespace FifoFeedback

open scoped ENNReal BigOperators

theorem additiveOutput_inj {F W W' : PMF ℕ} (hf0 : F 0 ≠ 0)
    (h : additiveOutput W F = additiveOutput W' F) : W = W' := by
  ext k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have he := congrArg (fun P : PMF ℕ => (P k).toReal) h
    simp only [additiveOutput_toReal, Finset.sum_range_succ, Nat.sub_self] at he
    have hsum : (∑ j ∈ Finset.range k, (W j).toReal * (F (k - j)).toReal) =
        ∑ j ∈ Finset.range k, (W' j).toReal * (F (k - j)).toReal := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [ih j (Finset.mem_range.mp hj)]
    rw [hsum, add_right_inj] at he
    have h0 := ENNReal.toReal_ne_zero.mpr ⟨hf0, F.apply_ne_top 0⟩
    exact (ENNReal.toReal_eq_toReal_iff' (W.apply_ne_top k) (W'.apply_ne_top k)).mp
      (mul_right_cancel₀ h0 he)

theorem one_gap (p : PMF ℕ) (α : PMF (Block 1)) :
    (gapOutput p α).map (fun d => d 0) = additiveOutput (α.map (fun a => a 0)) p := by
  simp only [gapOutput, blockOutput, serviceTransition, PMF.map_bind, PMF.map_comp,
    Function.comp_def, additiveOutput, PMF.bind_map, shiftLaw]
  congr 1
  funext a
  rw [iidBlock_cons, PMF.map_bind]
  have he (x : ℕ) :
      ((iidBlock p 0).map (Fin.cons x)).map (fun s => departureGaps (departureBlock a s) 0) =
        PMF.pure (a 0 + x) := by
    rw [PMF.map_comp, iidBlock, PMF.pure_map]
    congr 1
    simp [Function.comp_apply, departureGaps, serviceVector, previous, departureBlock_first]
  simp_rw [he]
  rfl

theorem iid_one_gap (q : PMF ℕ) : (iidBlock q 1).map (fun d => d 0) = q := by
  rw [iidBlock_cons, PMF.map_bind]
  have h (s : ℕ) :
      ((iidBlock q 0).map (fun a => (Fin.cons s a : Block 1))).map (fun d : Block 1 => d 0) =
        PMF.pure s := by
    rw [PMF.map_comp, iidBlock, PMF.pure_map, Function.comp_apply, Fin.cons_zero]
  simp_rw [h, PMF.bind_pure]

private theorem residual_first_marginal (F : PMF ℕ) (α : PMF (Block 2)) :
    (residualLaw F α).map Prod.fst = additiveOutput (α.map (fun a => a 0)) F := by
  simp only [residualLaw, PMF.map_bind, PMF.map_comp, Function.comp_def, additiveOutput,
    PMF.bind_map, shiftLaw]

private theorem product_first_marginal {X Y : Type*} (p : PMF X) (q : PMF Y) :
    (productLaw p q).map Prod.fst = p := by
  simp only [productLaw, PMF.map_bind, PMF.map_comp, Function.comp_def]
  change p.bind (fun x => q.map (Function.const Y x)) = p
  simp only [PMF.map_const, PMF.bind_pure]

private def headResidual (x : ℕ × Block 1) : ℕ × ℕ := (x.1, x.2 0)

private theorem product_head (q : PMF ℕ) (β : PMF (Block 1)) :
    (productLaw q β).map headResidual = productLaw q (β.map (fun b => b 0)) := by
  simp only [productLaw, headResidual, PMF.map_bind, PMF.map_comp, Function.comp_def]

private theorem product_mem_support {X Y : Type*} (p : PMF X) (q : PMF Y) (x : X) (y : Y) :
    (x, y) ∈ (productLaw p q).support ↔ x ∈ p.support ∧ y ∈ q.support := by
  simp only [PMF.mem_support_iff, productLaw_apply, mul_ne_zero_iff]

/-- Full support of the shifted service law and exact two-packet invariance
force full support of the optimizing idle law at a positive mean. -/
theorem idle_full_support_of_two_blocks (F W : PMF ℕ) (hf : ∀ s, F s ≠ 0)
    (hW : mean W ≠ 0) {α : PMF (Block 2)} {β : PMF (Block 1)}
    (hα : Ordered α) (hβ : Ordered β)
    (hαout : gapOutput F α = iidBlock (additiveOutput W F) 2)
    (hβout : gapOutput F β = iidBlock (additiveOutput W F) 1) :
    ∀ w, w ∈ W.support := by
  classical
  let Q := additiveOutput W F
  have hWβ : β.map (fun a => a 0) = W := by
    apply additiveOutput_inj (hf 0)
    rw [← one_gap, hβout, iid_one_gap]
  have hres : residualLaw F α = productLaw Q β :=
    residualLaw_eq_product (hf 0) hα hβ hαout hβout
  have hWα : α.map (fun a => a 0) = W := by
    apply additiveOutput_inj (hf 0)
    rw [← residual_first_marginal, hres, product_first_marginal]
  have hpair : (residualLaw F α).map headResidual = productLaw Q W := by
    rw [hres, product_head, hWβ]
  have hpair_in (a : Block 2) (ha : a ∈ α.support) (s : ℕ) :
      (a 0 + s, a 1 - (a 0 + s)) ∈ (productLaw Q W).support := by
    rw [← hpair]
    apply (PMF.mem_support_map_iff _ _ _).mpr
    refine ⟨(a 0 + s, clipAfterFirst a (a 0 + s)), ?_, rfl⟩
    apply (PMF.mem_support_bind_iff _ _ _).mpr
    exact ⟨a, ha, (PMF.mem_support_map_iff _ _ _).mpr ⟨s, hf s, rfl⟩⟩
  have hpair_out (y w : ℕ) (h : (y, w) ∈ (productLaw Q W).support) :
      ∃ (a : Block 2) (s : ℕ), a ∈ α.support ∧ a 0 + s = y ∧ a 1 - (a 0 + s) = w := by
    rw [← hpair] at h
    obtain ⟨r, hr, he⟩ := (PMF.mem_support_map_iff _ _ _).mp h
    obtain ⟨a, ha, hs⟩ := (PMF.mem_support_bind_iff _ _ _).mp hr
    obtain ⟨s, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hs
    exact ⟨a, s, ha, congrArg Prod.fst he, congrArg Prod.snd he⟩
  have hfirst (a : Block 2) (ha : a ∈ α.support) : a 0 ∈ W.support := by
    rw [← hWα]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨a, ha, rfl⟩
  have hspacing (a : Block 2) (ha : a ∈ α.support) : a 1 - a 0 ∈ W.support := by
    have hh := (product_mem_support Q W _ _).mp (hpair_in a ha 0)
    simpa only [add_zero] using hh.2
  have hW_unbounded (L₀ : ℕ) : ∃ w ∈ W.support, L₀ < w := by
    by_contra! hbounded
    let A := (Finset.range (L₀ + 1)).filter (fun w => w ∈ W.support)
    have hA (w : ℕ) : w ∈ A ↔ w ∈ W.support := by
      simp only [A, Finset.mem_filter, Finset.mem_range]
      exact ⟨fun h => h.2, fun h => ⟨Nat.lt_succ_of_le (hbounded w h), h⟩⟩
    obtain ⟨k, hk⟩ := W.support_nonempty
    have hAne : A.Nonempty := ⟨k, (hA k).mpr hk⟩
    let L := A.max' hAne
    have hL : L ∈ W.support := (hA L).mp (Finset.max'_mem _ _)
    have hle (w : ℕ) (hw : w ∈ W.support) : w ≤ L := Finset.le_max' A w ((hA w).mpr hw)
    have hLpos : 0 < L := by
      by_contra! hn
      have hm : mean W = 0 := by
        apply ENNReal.tsum_eq_zero.mpr
        intro i
        by_cases hi : W i = 0
        · simp [hi]
        · have hh := hle i hi
          have hiz : i = 0 := by omega
          simp [hiz]
      exact hW hm
    have hQ : L + 1 ∈ Q.support := by
      apply (PMF.mem_support_bind_iff _ _ _).mpr
      refine ⟨L, hL, ?_⟩
      exact (PMF.mem_support_map_iff _ _ _).mpr ⟨1, hf 1, rfl⟩
    obtain ⟨a, s, ha, hy, hz⟩ := hpair_out (L + 1) L
      ((product_mem_support Q W _ _).mpr ⟨hQ, hL⟩)
    have h0 := hle _ (hfirst a ha)
    have hx := hle _ (hspacing a ha)
    omega
  intro w
  obtain ⟨z, hz, hwz⟩ := hW_unbounded w
  obtain ⟨y, hy⟩ := Q.support_nonempty
  obtain ⟨a, s, ha, -, hw⟩ := hpair_out y z ((product_mem_support Q W _ _).mpr ⟨hy, hz⟩)
  let s' := (a 1 - a 0) - w
  have he : a 1 - (a 0 + s') = w := by dsimp [s']; omega
  have hs := (product_mem_support Q W _ _).mp (hpair_in a ha s')
  exact he ▸ hs.2

end FifoFeedback
