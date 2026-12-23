module

public import GraybillDeal.NormalGroup
public import GraybillDeal.UniformDomination

@[expose] public section

set_option backward.privateInPublic true
set_option backward.isDefEq.respectTransparency false


/-! # Normal-sample bridge and raw-data domination for m,n ≥ 3 -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal BigOperators ProbabilityTheory

namespace GraybillDeal
noncomputable section

private theorem product_reorder {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    (A : Measure α) (B : Measure β) (C : Measure γ) (D : Measure δ)
    [SFinite A] [SFinite B] [SFinite C] [SFinite D] :
    MeasurePreserving (fun t : (α × β) × (γ × δ) => ((t.1.1, t.2.1), (t.1.2, t.2.2)))
      ((A.prod B).prod (C.prod D)) ((A.prod C).prod (B.prod D)) := by
  have h1 := measurePreserving_prodAssoc A B (C.prod D)
  have h2 := (MeasurePreserving.id A).prod (measurePreserving_prodAssoc B C D).symm
  have h3 := (MeasurePreserving.id A).prod
    ((Measure.measurePreserving_swap (μ := B) (ν := C)).prod (MeasurePreserving.id D))
  have h4 := (MeasurePreserving.id A).prod (measurePreserving_prodAssoc C B D)
  have h5 := (measurePreserving_prodAssoc A C (B.prod D)).symm
  exact h5.comp (h4.comp (h3.comp (h2.comp h1)))

private def noiseVariance (a b : ℝ≥0) : ℝ≥0 := a * b / (a + b)^2

private theorem centered_means_transform {a b : ℝ≥0} (ha : 0 < a) (hb : 0 < b) :
    ((gaussianReal 0 a).prod (gaussianReal 0 b)).map
      (fun t : ℝ × ℝ =>
        ((t.1 + ((a : ℝ) / ((a : ℝ) + (b : ℝ))) * (t.2 - t.1)) /
          Real.sqrt ((a : ℝ) + (b : ℝ)),
          (t.2 - t.1) / Real.sqrt ((a : ℝ) + (b : ℝ)))) =
      (gaussianReal 0 (noiseVariance a b)).prod (gaussianReal 0 1) := by
  let v : Fin 2 → ℝ≥0 := ![a, b]
  let V : ℝ := (a : ℝ) + (b : ℝ)
  let w : ℝ := (a : ℝ) / V
  let d := Real.sqrt V
  have ha' : 0 < (a : ℝ) := by exact_mod_cast ha
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  have hV : 0 < V := add_pos ha' hb'
  have hd : 0 < d := Real.sqrt_pos.2 hV
  have hdsq : d^2 = V := Real.sq_sqrt hV.le
  have h1w : 1-w = (b : ℝ) / V := by
    unfold w
    field_simp [hV.ne']
    unfold V
    ring
  let c : Fin 2 → Fin 2 → ℝ := ![![(1-w)/d, w/d], ![-1/d, 1/d]]
  have hcross : ∑ k : Fin 2, c 0 k * c 1 k * (v k : ℝ) = 0 := by
    rw [Fin.sum_univ_two]
    change ((1-w)/d) * (-1/d) * (a : ℝ) + (w/d) * (1/d) * (b : ℝ) = 0
    rw [h1w]
    unfold w
    ring
  have hI := gaussian_forms_independent v c (by
    intro i j hij
    fin_cases i <;> fin_cases j
    · contradiction
    · exact hcross
    · change (∑ k : Fin 2, c 1 k * c 0 k * (v k : ℝ)) = 0
      rw [show (∑ k : Fin 2, c 1 k * c 0 k * (v k : ℝ)) =
        ∑ k : Fin 2, c 0 k * c 1 k * (v k : ℝ) from
          Finset.sum_congr rfl (fun k _ => by ring)]
      exact hcross
    · contradiction)
  have hI' := hI.indepFun (i := 0) (j := 1) (by decide)
  let e := MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)
  have he : (centeredGaussianPi v).map e = (gaussianReal 0 a).prod (gaussianReal 0 b) :=
    (measurePreserving_piFinTwo (μ := fun i : Fin 2 => gaussianReal 0 (v i))).map_eq
  let F : ℝ × ℝ → ℝ × ℝ := fun t =>
    ((t.1 + w * (t.2 - t.1)) / d, (t.2 - t.1) / d)
  have hF : Measurable F := by unfold F; fun_prop
  change (((gaussianReal 0 a).prod (gaussianReal 0 b)).map F) = _
  rw [← he, Measure.map_map hF e.measurable]
  have hform : F ∘ e = fun s => (linearForm (c 0) s, linearForm (c 1) s) := by
    funext s
    apply Prod.ext
    · change (s 0 + w * (s 1 - s 0)) / d = linearForm (c 0) s
      rw [linearForm, Fin.sum_univ_two]
      change _ = ((1-w)/d)*s 0 + (w/d)*s 1
      ring
    · change (s 1 - s 0) / d = linearForm (c 1) s
      rw [linearForm, Fin.sum_univ_two]
      change _ = (-1/d)*s 0 + (1/d)*s 1
      ring
  rw [hform, (indepFun_iff_map_prod_eq_prod_map_map (measurable_linearForm _).aemeasurable
    (measurable_linearForm _).aemeasurable).1 hI', gaussian_form_map, gaussian_form_map]
  have h₀ : (∑ k : Fin 2, c 0 k ^ 2 * (v k : ℝ)) = (noiseVariance a b : ℝ) := by
    rw [Fin.sum_univ_two]
    change ((1-w)/d)^2 * (a : ℝ) + (w/d)^2 * (b : ℝ) = _
    rw [h1w]
    unfold w noiseVariance
    push_cast
    change ((↑b / V) / d)^2 * ↑a + ((↑a / V) / d)^2 * ↑b = ↑a * ↑b / V^2
    simp only [div_pow, hdsq]
    have hsum : (a : ℝ) + (b : ℝ) = V := rfl
    field_simp [hV.ne']
    unfold V at *
    ring
  have h₁ : (∑ k : Fin 2, c 1 k ^ 2 * (v k : ℝ)) = 1 := by
    rw [Fin.sum_univ_two]
    change (-1/d)^2 * (a : ℝ) + (1/d)^2 * (b : ℝ) = 1
    simp only [div_pow, neg_sq, one_pow, hdsq]
    field_simp [hV.ne']
    rfl
  rw [h₀, h₁, Real.toNNReal_coe, Real.toNNReal_one]

private theorem raw_normal_stats_joint (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (μ : ℝ)
    (vx vy : ℝ≥0) (hx : 0 < vx) (hy : 0 < vy) :
    (normalSamples (m+1) (n+1) μ vx vy).map
      (fun s => ((sampleMean s.1 - μ, sampleMean s.2 - μ), (sumSquares s.1, sumSquares s.2))) =
    ((gaussianReal 0 (meanVariance (m+1) vx)).prod (gaussianReal 0 (meanVariance (n+1) vy))).prod
      ((gammaMeasure (m / 2) (1 / (2 * (vx : ℝ)))).prod
        (gammaMeasure (n / 2) (1 / (2 * (vy : ℝ))))) := by
  let P := Measure.pi fun _ : Fin (m+1) => gaussianReal μ vx
  let Q := Measure.pi fun _ : Fin (n+1) => gaussianReal μ vy
  let F : (Fin (m+1) → ℝ) → ℝ × ℝ := fun s => (sampleMean s - μ, sumSquares s)
  let G : (Fin (n+1) → ℝ) → ℝ × ℝ := fun s => (sampleMean s - μ, sumSquares s)
  let R : (ℝ × ℝ) × (ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ) :=
    fun t => ((t.1.1, t.2.1), (t.1.2, t.2.2))
  have hF : Measurable F := by unfold F; fun_prop
  have hG : Measurable G := by unfold G; fun_prop
  have hR : Measurable R := by unfold R; fun_prop
  have h₁ := normal_group_summary m hm μ vx hx
  have h₂ := normal_group_summary n hn μ vy hy
  haveI : IsProbabilityMeasure (gammaMeasure (m / 2) (1 / (2 * (vx : ℝ)))) :=
    isProbabilityMeasure_gammaMeasure (by positivity) (by exact_mod_cast (show 0 < (1 : ℝ≥0) / (2*vx) by positivity))
  haveI : IsProbabilityMeasure (gammaMeasure (n / 2) (1 / (2 * (vy : ℝ)))) :=
    isProbabilityMeasure_gammaMeasure (by positivity) (by exact_mod_cast (show 0 < (1 : ℝ≥0) / (2*vy) by positivity))
  change (P.prod Q).map (R ∘ Prod.map F G) = _
  rw [← Measure.map_map hR (hF.prodMap hG), ← Measure.map_prod_map _ _ hF hG]
  change ((P.map F).prod (Q.map G)).map R = _
  rw [show P.map F = _ from h₁, show Q.map G = _ from h₂]
  exact (product_reorder _ _ _ _).map_eq

private theorem pack_signed_law (A B X Y : Measure ℝ)
    [SigmaFinite A] [SigmaFinite B] [SigmaFinite X] [SigmaFinite Y] :
    ((A.prod B).prod (X.prod Y)).map
      (fun t : (ℝ × ℝ) × (ℝ × ℝ) => (t.1.1, (![t.2.1,t.2.2,t.1.2] : Coordinates))) =
      A.prod (Measure.pi (![X,Y,B] : Fin 3 → Measure ℝ)) := by
  let U : Fin 3 → Measure ℝ := ![X,Y,B]
  letI (i : Fin 3) : SigmaFinite (U i) := by
    fin_cases i
    · exact inferInstanceAs (SigmaFinite X)
    · exact inferInstanceAs (SigmaFinite Y)
    · exact inferInstanceAs (SigmaFinite B)
  let E₁ := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).symm
  let E₂ := (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)).symm
  let J := Prod.map id (E₁ ∘ Prod.map id E₂) ∘
    (MeasurableEquiv.prodAssoc : ((ℝ × ℝ) × (ℝ × ℝ)) ≃ᵐ ℝ × (ℝ × (ℝ × ℝ)))
  have hpi : MeasurePreserving E₁ (B.prod (Measure.pi
      (fun j : Fin 2 => U ((2 : Fin 3).succAbove j)))) (Measure.pi U) :=
    (measurePreserving_piFinSuccAbove U 2).symm
  have hpair : MeasurePreserving E₂ (X.prod Y)
      (Measure.pi (fun j : Fin 2 => U ((2 : Fin 3).succAbove j))) :=
    (measurePreserving_piFinTwo (μ := fun j : Fin 2 => U ((2 : Fin 3).succAbove j))).symm
  have H : MeasurePreserving J ((A.prod B).prod (X.prod Y)) (A.prod (Measure.pi U)) :=
    ((MeasurePreserving.id A).prod (hpi.comp ((MeasurePreserving.id B).prod hpair))).comp
      (measurePreserving_prodAssoc A B (X.prod Y))
  have hEq : (fun t : (ℝ × ℝ) × (ℝ × ℝ) =>
      (t.1.1, (![t.2.1,t.2.2,t.1.2] : Coordinates))) = J := by
    funext t
    apply Prod.ext
    · rfl
    · funext i
      fin_cases i <;> rfl
  rw [hEq]
  exact H.map_eq

set_option maxHeartbeats 900000 in
/-- The normal-sample bridge, including the signed law needed for symmetry. -/
theorem normal_signed_joint {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (μ : ℝ)
    {vx vy : ℝ≥0} (hx : 0 < vx) (hy : 0 < vy) :
    let V := totalVariance m n vx vy
    let w := varianceShare m n vx vy
    let P := normalSamples m n μ vx vy
    let p : ℝ := (m - 1 : ℕ)
    let q : ℝ := (n - 1 : ℕ)
    P.map (fun s => (normalizedNoise μ w V s, normalizedStats V s)) =
      (gaussianReal 0 (noiseVariance (meanVariance m vx) (meanVariance n vy))).prod
      (Measure.pi (fun i : Fin 3 =>
        if i = 2 then gaussianReal 0 1 else gammaMeasure (shape p q i) (rate p q w i))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  have hm0 : 0 < m := by omega
  have hn0 : 0 < n := by omega
  dsimp only [Nat.succ_sub_one]
  let V := totalVariance (m+1) (n+1) vx vy
  let w := varianceShare (m+1) (n+1) vx vy
  let P := normalSamples (m+1) (n+1) μ vx vy
  let a := meanVariance (m+1) vx
  let b := meanVariance (n+1) vy
  let S := fun s : Samples (m+1) (n+1) =>
    ((sampleMean s.1 - μ, sampleMean s.2 - μ), (sumSquares s.1, sumSquares s.2))
  let M : ℝ × ℝ → ℝ × ℝ := fun t =>
    ((t.1 + w*(t.2-t.1))/Real.sqrt V, (t.2-t.1)/Real.sqrt V)
  let cx : ℝ := (1 : ℝ) / ((m : ℝ) * (m+1 : ℕ) * V)
  let cy : ℝ := (1 : ℝ) / ((n : ℝ) * (n+1 : ℕ) * V)
  let N : ℝ × ℝ → ℝ × ℝ := Prod.map (fun t => cx*t) (fun t => cy*t)
  let F : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × Coordinates :=
    fun t => (t.1.1, ![t.2.1, t.2.2, t.1.2])
  let U := fun i : Fin 3 =>
    if i = 2 then gaussianReal 0 1 else gammaMeasure (shape m n i) (rate m n w i)
  have hV : 0 < V := totalVariance_pos hm hn hx hy
  have hV' : V = (a : ℝ) + (b : ℝ) := by simp [V, a, b, totalVariance, coe_meanVariance]
  have hw : w = (a : ℝ) / V := by simp [w, V, a, varianceShare, coe_meanVariance]
  have hu : 1 - w = (b : ℝ) / V := by rw [hw]; field_simp [hV.ne']; rw [hV']; ring
  have hcx : 0 < cx := by
    unfold cx
    have hm' : 0 < (m : ℝ) := by exact_mod_cast hm0
    positivity
  have hcy : 0 < cy := by
    unfold cy
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn0
    positivity
  have hS : Measurable S := by unfold S; fun_prop
  have hM : Measurable M := by unfold M; fun_prop
  have hN : Measurable N := (by fun_prop : Measurable fun t : ℝ => cx*t).prodMap (by fun_prop)
  have hF : Measurable F := by
    apply measurable_fst.comp (measurable_fst : Measurable (Prod.fst : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ)) |>.prodMk
    apply measurable_pi_lambda
    intro i
    fin_cases i <;> simp <;> fun_prop
  have hfun : (fun s : Samples (m+1) (n+1) => (normalizedNoise μ w V s, normalizedStats V s)) =
      F ∘ Prod.map M N ∘ S := by
    funext s
    apply Prod.ext
    · change _ = (M (sampleMean s.1 - μ, sampleMean s.2 - μ)).1
      change ((sampleMean s.1 - μ) + w*(sampleMean s.2 - sampleMean s.1))/Real.sqrt V =
        ((sampleMean s.1 - μ) + w*((sampleMean s.2 - μ)-(sampleMean s.1 - μ)))/Real.sqrt V
      ring
    · funext i
      fin_cases i
      · change sampleVariance s.1 / (m+1 : ℕ) / V = cx * sumSquares s.1
        simp only [sampleVariance, Nat.add_sub_cancel]
        unfold cx sumSquares
        ring
      · change sampleVariance s.2 / (n+1 : ℕ) / V = cy * sumSquares s.2
        simp only [sampleVariance, Nat.add_sub_cancel]
        unfold cy sumSquares
        ring
      · change (sampleMean s.2 - sampleMean s.1) / Real.sqrt V =
          (sampleMean s.2 - μ - (sampleMean s.1 - μ)) / Real.sqrt V
        ring
  change P.map (fun s => (normalizedNoise μ w V s, normalizedStats V s)) =
    (gaussianReal 0 (noiseVariance a b)).prod (Measure.pi U)
  rw [hfun, ← Measure.map_map hF ((hM.prodMap hN).comp hS),
    ← Measure.map_map (hM.prodMap hN) hS]
  rw [show P.map S = _ from raw_normal_stats_joint m n hm0 hn0 μ vx vy hx hy,
    ← Measure.map_prod_map _ _ hM hN]
  have hmeans : ((gaussianReal 0 a).prod (gaussianReal 0 b)).map M =
      (gaussianReal 0 (noiseVariance a b)).prod (gaussianReal 0 1) := by
    unfold M
    rw [hw, hV']
    exact centered_means_transform (by unfold a meanVariance; positivity)
      (by unfold b meanVariance; positivity)
  rw [hmeans]
  unfold N
  rw [← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)]
  have hxx : (gammaMeasure (m / 2) (1 / (2 * (vx : ℝ)))).map (fun t => cx*t) =
      gammaMeasure (m / 2) (m / (2*w)) := by
    have hxx0 : 0 < (vx : ℝ) := by exact_mod_cast hx
    rw [gamma_map_mul (by positivity) (by positivity) hcx]
    congr 1
    unfold cx
    rw [hw, coe_meanVariance]
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
    ring
  have hyy : (gammaMeasure (n / 2) (1 / (2 * (vy : ℝ)))).map (fun t => cy*t) =
      gammaMeasure (n / 2) (n / (2*(1-w))) := by
    have hyy0 : 0 < (vy : ℝ) := by exact_mod_cast hy
    rw [gamma_map_mul (by positivity) (by positivity) hcy]
    congr 1
    unfold cy
    rw [hu, coe_meanVariance]
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
    ring
  rw [hxx, hyy]
  let X := gammaMeasure (m/2) (m/(2*w))
  let Y := gammaMeasure (n/2) (n/(2*(1-w)))
  haveI : SigmaFinite X := by unfold X; infer_instance
  haveI : SigmaFinite Y := by unfold Y; infer_instance
  have hU : U = ![X,Y,gaussianReal 0 1] := by
    funext i
    fin_cases i <;> rfl
  rw [hU]
  exact pack_signed_law (gaussianReal 0 (noiseVariance a b)) (gaussianReal 0 1) X Y

private theorem signed_stats_measurable {m n : ℕ} (V : ℝ) :
    Measurable (normalizedStats (m := m) (n := n) V) := by
  apply measurable_pi_lambda
  intro i
  fin_cases i <;> simp [normalizedStats] <;> fun_prop

private theorem noise_measurable {m n : ℕ} (μ w V : ℝ) :
    Measurable (normalizedNoise (m := m) (n := n) μ w V) := by
  unfold normalizedNoise
  fun_prop

private def signedMarginal (p q w : ℝ) (i : Fin 3) : Measure ℝ :=
  if i = 2 then gaussianReal 0 1 else gammaMeasure (shape p q i) (rate p q w i)

private theorem signedMarginal_two (p q w : ℝ) : signedMarginal p q w 2 = gaussianReal 0 1 :=
  if_pos rfl

private theorem signedMarginal_probability {p q w : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hw : 0 < w) (hw' : w < 1) (i : Fin 3) :
    IsProbabilityMeasure (signedMarginal p q w i) := by
  unfold signedMarginal
  split_ifs
  · infer_instance
  · exact isProbabilityMeasure_gammaMeasure (shape_positive hp hq i) (rate_positive hp hq hw hw' i)

private theorem map_coordinates
    (U T : Fin 3 → Measure ℝ) (f : Fin 3 → ℝ → ℝ)
    (hf : ∀ i, Measurable (f i)) [∀ i, SigmaFinite (T i)]
    (hmap : ∀ i, (U i).map (f i) = T i) :
    (Measure.pi U).map (fun (t : Coordinates) i => f i (t i)) = Measure.pi T := by
  letI (i : Fin 3) : SigmaFinite ((U i).map (f i)) := by rw [hmap]; infer_instance
  exact (Measure.pi_map_pi (fun i => (hf i).aemeasurable)).trans
    (congrArg (fun m : Fin 3 → Measure ℝ => Measure.pi m) (funext hmap))

private theorem map_last_coordinate (U T : Fin 3 → Measure ℝ) (f : ℝ → ℝ)
    (hf : Measurable f) [∀ i, SigmaFinite (T i)]
    (hmap : (U 2).map f = T 2) (hother : ∀ i, i ≠ 2 → U i = T i) :
    (Measure.pi U).map (fun t : Coordinates => ![t 0, t 1, f (t 2)]) = Measure.pi T := by
  let F (i : Fin 3) : ℝ → ℝ := if i = 2 then f else id
  have hF (i : Fin 3) : Measurable (F i) := by
    unfold F
    split_ifs
    · exact hf
    · exact measurable_id
  have hmaps (i : Fin 3) : (U i).map (F i) = T i := by
    by_cases hi : i = 2
    · subst i
      simpa only [F, if_pos rfl] using hmap
    · rw [show F i = id by simp only [F, if_neg hi], Measure.map_id, hother i hi]
  have he : (fun t : Coordinates => ![t 0, t 1, f (t 2)]) =
      (fun (t : Coordinates) i => F i (t i)) := by
    funext t i
    fin_cases i <;> rfl
  rw [he]
  exact map_coordinates U T F hF hmaps

private theorem signedMarginal_reflect {p q w : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hw : 0 < w) (hw' : w < 1) :
    (Measure.pi (signedMarginal p q w)).map reflectDifference =
      Measure.pi (signedMarginal p q w) := by
  let U := signedMarginal p q w
  letI (i : Fin 3) : IsProbabilityMeasure (U i) := signedMarginal_probability hp hq hw hw' i
  have h : (U 2).map (fun x => -x) = U 2 := by
    rw [show U 2 = gaussianReal 0 1 from signedMarginal_two p q w,
      gaussianReal_map_neg, neg_zero]
  unfold reflectDifference
  exact map_last_coordinate U U (fun x => -x) (by fun_prop) h (fun _ _ => rfl)

private theorem signedMarginal_square {p q w : ℝ} :
    (Measure.pi (signedMarginal p q w)).map squareDifference = normalizedLaw p q w := by
  let U := signedMarginal p q w
  let T (i : Fin 3) := gammaMeasure (shape p q i) (rate p q w i)
  letI (i : Fin 3) : SigmaFinite (T i) := by unfold T; infer_instance
  have h : (U 2).map (fun x => x^2) = T 2 := by
    rw [show U 2 = gaussianReal 0 1 from signedMarginal_two p q w,
      show T 2 = gammaMeasure (1/2) (1/2) from rfl]
    exact standardGaussian_square
  have hother (i : Fin 3) (hi : i ≠ 2) : U i = T i := by
    simp only [U, T, signedMarginal, if_neg hi]
  unfold squareDifference normalizedLaw
  exact map_last_coordinate U T (fun x => x^2) (by fun_prop) h hother

private theorem summary_of_signed_joint {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Ω → ℝ} {F : Ω → Coordinates} {a : ℝ≥0}
    {p q w : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hw : 0 < w) (hw' : w < 1)
    (hN : Measurable N) (hF : Measurable F)
    (hjoint : P.map (fun s => (N s, F s)) =
      (gaussianReal 0 a).prod (Measure.pi (signedMarginal p q w))) :
    SummaryLaws P N F p q w := by
  let U := signedMarginal p q w
  let Q := Measure.pi U
  haveI (i : Fin 3) : IsProbabilityMeasure (U i) := signedMarginal_probability hp hq hw hw' i
  have hnoise : P.map N = gaussianReal 0 a := by
    have H := congrArg (Measure.map (Prod.fst : ℝ × Coordinates → ℝ)) hjoint
    rw [Measure.map_map measurable_fst (hN.prodMk hF), measurePreserving_fst.map_eq] at H
    exact H
  have hstats : P.map F = Q := by
    have H := congrArg (Measure.map (Prod.snd : ℝ × Coordinates → Coordinates)) hjoint
    rw [Measure.map_map measurable_snd (hN.prodMk hF), measurePreserving_snd.map_eq] at H
    exact H
  have hd : P.map (fun s => F s 2) = gaussianReal 0 1 := by
    have hE : Q.map (Function.eval (2 : Fin 3)) = U 2 := (measurePreserving_eval U 2).map_eq
    rw [← hstats, Measure.map_map (measurable_pi_apply 2) hF] at hE
    simpa [U, signedMarginal] using! hE
  have hMean : (∫ s, N s ∂P) = 0 := by
    calc
      _ = ∫ x, x ∂P.map N :=
        (integral_map (f := fun x : ℝ => x) hN.aemeasurable aestronglyMeasurable_id).symm
      _ = _ := by rw [hnoise, integral_id_gaussianReal]
  have hSquare {X : Ω → ℝ} {v : ℝ≥0}
      (hX : Measurable X) (hLaw : P.map X = gaussianReal 0 v) :
      Integrable (fun s => X s ^ 2) P :=
    (memLp_two_iff_integrable_sq hX.aestronglyMeasurable).1
      ((show HasLaw X (gaussianReal 0 v) P from ⟨hX.aemeasurable, hLaw⟩).hasGaussianLaw.memLp_two)
  refine ⟨hN, hF, hMean, hSquare hN hnoise, hSquare ((measurable_pi_apply 2).comp hF) hd,
    ?_, ?_, ?_⟩
  · apply (indepFun_iff_map_prod_eq_prod_map_map hN.aemeasurable hF.aemeasurable).2
    rwa [hnoise, hstats]
  · rw [hstats]
    exact signedMarginal_reflect hp hq hw hw'
  · rw [← Measure.map_map measurable_squareDifference hF, hstats]
    exact signedMarginal_square

/-- Every law used in the risk decomposition follows from the raw normal experiment. -/
theorem normal_summary_laws {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (μ : ℝ)
    {vx vy : ℝ≥0} (hx : 0 < vx) (hy : 0 < vy) :
    SummaryLaws (normalSamples m n μ vx vy)
      (normalizedNoise μ (varianceShare m n vx vy) (totalVariance m n vx vy))
      (normalizedStats (totalVariance m n vx vy))
      (m - 1 : ℕ) (n - 1 : ℕ) (varianceShare m n vx vy) := by
  have hp : (1 : ℝ) ≤ ((m-1 : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ m-1 by omega)
  have hq : (1 : ℝ) ≤ ((n-1 : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ n-1 by omega)
  have hw := varianceShare_mem hm hn hx hy
  letI : IsProbabilityMeasure (normalSamples m n μ vx vy) := by
    unfold normalSamples
    infer_instance
  exact summary_of_signed_joint hp hq hw.1 hw.2
    (noise_measurable _ _ _) (signed_stats_measurable _) (normal_signed_joint hm hn μ hx hy)

/-- Transfer a single uniform improvement under the gamma law to the raw normal experiment. -/
theorem estimator_dominates_of_normalized {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {a : Correction} (ha : Measurable a) (hdeg : DegreeZero a)
    {K : ℝ} (hK : 0 ≤ K) (haK : ∀ t, |a t| ≤ K) {ε : ℝ}
    (hweight : ∀ t, h t + ε*a t ∈ Icc (0 : ℝ) 1)
    (hneg : ∀ w ∈ Ioo (0 : ℝ) 1,
      2*ε*linear (m-1 : ℕ) (n-1 : ℕ) w a +
        ε^2*quadratic (m-1 : ℕ) (n-1 : ℕ) w a < 0) :
    DominatesGraybillDeal (estimator (m := m) (n := n) a ε) := by
  refine ⟨measurable_estimator ha ε, fun s => estimator_convex hweight s, ?_⟩
  intro μ vx vy hx hy
  obtain ⟨hi, hu, hδ, hG, hR⟩ := normal_risk_decomposition hm hn hx hy
    (normal_summary_laws hm hn μ hx hy) ha hdeg hK haK ε
  refine ⟨hi, hu, hδ, hG, ?_⟩
  have hw := varianceShare_mem hm hn hx hy
  have hV := totalVariance_pos hm hn hx hy
  have hdiv : (risk (normalSamples m n μ vx vy) μ (estimator a ε) -
    risk (normalSamples m n μ vx vy) μ graybillDeal) / totalVariance m n vx vy < 0 :=
    hR.trans_lt (hneg _ hw)
  exact sub_neg.mp (by simpa using (div_lt_iff₀ hV).1 hdiv)

/-- The raw-data estimator for designs whose sample sizes are both at least three. -/
theorem regular_estimator_dominates {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) :
    let p : ℝ := (m - 1 : ℕ)
    let q : ℝ := (n - 1 : ℕ)
    DominatesGraybillDeal (estimator (m := m) (n := n) (correctionA p q) (uniformStep p q)) := by
  let p : ℝ := (m - 1 : ℕ)
  let q : ℝ := (n - 1 : ℕ)
  have hp : 1 < p := by
    unfold p
    exact_mod_cast (show 1 < m-1 by omega)
  have hq : 1 < q := by
    unfold q
    exact_mod_cast (show 1 < n-1 by omega)
  have hm' : 2 ≤ m := by omega
  have hn' : 2 ≤ n := by omega
  have hbound (t : Coordinates) : |correctionA p q t| ≤ C p q := by
    have ht := h_mem t
    have hC := (C_pos hp.le hq.le).le
    have hb : h t * (1-h t) ≤ 1 := by nlinarith [ht.1, ht.2, sq_nonneg (h t)]
    exact (abs_correctionA_le hp.le hq.le t).trans
      ((mul_le_mul_of_nonneg_left hb hC).trans_eq (mul_one _))
  exact estimator_dominates_of_normalized hm' hn' (measurable_correctionA p q)
    (correctionA_degreeZero p q) (C_pos hp.le hq.le).le hbound (uniformStep_weight hp hq)
    (fun _ hw => uniform_normalized_improvement hp hq hw.1 hw.2)

/-- The full raw-data strict domination theorem for each design with m,n ≥ 3. -/
theorem graybillDeal_inadmissible_ge_three (m n : ℕ) (hm : 3 ≤ m) (hn : 3 ≤ n) :
    ∃ δ : Samples m n → ℝ, DominatesGraybillDeal δ :=
  ⟨_, regular_estimator_dominates hm hn⟩

end
end GraybillDeal
