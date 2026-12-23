module

public import CookBorromean.CompanionLevels
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

@[expose] public section

set_option backward.privateInPublic true
set_option backward.isDefEq.respectTransparency false


/-! Compact families of rigid copies of finitely many templates and round circles. -/

open Set
open scoped Topology

namespace CookBorromean

noncomputable section

set_option maxHeartbeats 1000000

def unitCircle : EmbeddedCircle := ⟨roundParam 0 1, roundParam_isEmbedding 0 zero_lt_one⟩

structure CompanionFamily (ι : Type*) where
  template : ι → EmbeddedCircle
  radii : Set ℝ
  compact_radii : IsCompact radii
  pos_radii : ∀ r ∈ radii, 0 < r

namespace CompanionFamily

variable {ι : Type*}

def templateAt (F : CompanionFamily ι) : Option ι → EmbeddedCircle
  | none => unitCircle
  | some i => F.template i

def scales (F : CompanionFamily ι) : Option ι → Set ℝ
  | none => F.radii
  | some _ => {1}

theorem compact_scales (F : CompanionFamily ι) (j : Option ι) : IsCompact (F.scales j) := by
  cases j
  · exact F.compact_radii
  · exact isCompact_singleton

theorem pos_scale (F : CompanionFamily ι) {j : Option ι} {r : ℝ} (hr : r ∈ F.scales j) : 0 < r := by
  cases j
  · exact F.pos_radii r hr
  · rw [show r = 1 from hr]
    exact zero_lt_one

def placed (g : RigidMotion) (r : ℝ) (K : EmbeddedCircle) (hr : 0 < r) : EmbeddedCircle where
  toLoop := ⟨fun t => g (r • K.toLoop t), g.continuous.comp (K.toLoop.continuous.const_smul r)⟩
  isEmbedding := g.toHomeomorph.isEmbedding.comp
    (((LinearEquiv.smulOfNeZero ℝ Space r hr.ne').toContinuousLinearEquiv.toHomeomorph).isEmbedding.comp
      K.isEmbedding)

theorem placed_carrier (g : RigidMotion) (r : ℝ) (K : EmbeddedCircle) (hr : 0 < r) :
    (placed g r K hr).carrier = g '' ((r • ·) '' K.carrier) := by
  rw [image_image, EmbeddedCircle.carrier, EmbeddedCircle.carrier, ← range_comp]
  rfl

theorem dist_le_scaled_diam (g : RigidMotion) (r : ℝ) (K : EmbeddedCircle) (hr : 0 < r)
    {x y : Space} (hx : x ∈ (placed g r K hr).carrier) (hy : y ∈ (placed g r K hr).carrier) :
    dist x y ≤ r * Metric.diam K.carrier := by
  obtain ⟨s, rfl⟩ := hx
  obtain ⟨t, rfl⟩ := hy
  change dist (g (r • K.toLoop s)) (g (r • K.toLoop t)) ≤ _
  rw [g.dist_eq, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hr, ← dist_eq_norm]
  exact mul_le_mul_of_nonneg_left
    (Metric.dist_le_diam_of_mem K.compact_carrier.isBounded (mem_range_self s) (mem_range_self t)) hr.le

def carriers (F : CompanionFamily ι) : Set (Set Space) :=
  {C | ∃ (j : Option ι) (r : ℝ) (hr : r ∈ F.scales j) (g : RigidMotion),
    (placed g r (F.templateAt j) (F.pos_scale hr)).carrier = C}

theorem test_compact {F : CompanionFamily ι} {C : Set Space} (h : C ∈ F.carriers) : IsCompact C := by
  obtain ⟨j, r, hr, g, rfl⟩ := h
  exact (placed g r (F.templateAt j) (F.pos_scale hr)).compact_carrier

theorem test_nonempty {F : CompanionFamily ι} {C : Set Space} (h : C ∈ F.carriers) : C.Nonempty := by
  obtain ⟨j, r, hr, g, rfl⟩ := h
  exact (placed g r (F.templateAt j) (F.pos_scale hr)).nonempty_carrier

theorem rigid_template_mem (F : CompanionFamily ι) (j : ι) (g : RigidMotion) :
    g '' (F.template j).carrier ∈ F.carriers := by
  refine ⟨some j, 1, rfl, g, ?_⟩
  simp [placed_carrier, templateAt]

theorem round_mem (F : CompanionFamily ι) {r : ℝ} (hr : r ∈ F.radii) (g : RigidMotion) :
    g '' roundCircle 0 r ∈ F.carriers := by
  refine ⟨none, r, hr, g, ?_⟩
  rw [placed_carrier]
  congr 1
  rw [← range_roundParam 0 (F.pos_radii r hr), templateAt, unitCircle, EmbeddedCircle.carrier,
    ← range_comp]
  congr 1
  funext z
  apply point_ext <;> simp [Function.comp_apply, roundParam, PiLp.smul_apply]

theorem unit_diam_le : Metric.diam unitCircle.carrier ≤ 2 := by
  apply Metric.diam_le_of_forall_dist_le (by norm_num)
  intro x hx y hy
  change x ∈ range (roundParam 0 1) at hx
  change y ∈ range (roundParam 0 1) at hy
  rw [range_roundParam 0 zero_lt_one] at hx hy
  have h := dist_triangle x (0 : Space) y
  rw [dist_comm (0 : Space) y] at h
  linarith [(show dist x 0 = 1 from hx.1), (show dist y 0 = 1 from hy.1)]

/-- The manuscript's closed radius band, including a one-radius band. -/
def withRadiusBand (template : ι → EmbeddedCircle) (a A : ℝ) (ha : 0 < a) :
    CompanionFamily ι :=
  ⟨template, Icc a A, isCompact_Icc, fun _ hr => ha.trans_le hr.1⟩

/-- The two inequalities defining the manuscript's diameter threshold give
the stage-width hypothesis of Theorem 2. -/
theorem wide_of_radius_band (template : ι → EmbeddedCircle) {a A : ℝ} (ha : 0 < a)
    {D : ℝ} (hTemplates : ∀ i, Metric.diam (template i).carrier < D) (hRadius : 2 * A < D) :
    ∀ j r, r ∈ (withRadiusBand template a A ha).scales j →
      r * Metric.diam ((withRadiusBand template a A ha).templateAt j).carrier < D := by
  intro j r hr
  cases j with
  | none =>
    change r ∈ Icc a A at hr
    have h : 0 ≤ r := ha.le.trans hr.1
    change r * Metric.diam unitCircle.carrier < D
    calc
      _ ≤ r * 2 := mul_le_mul_of_nonneg_left unit_diam_le h
      _ ≤ 2 * A := by linarith [hr.2]
      _ < D := hRadius
  | some i =>
    have hr' : r = 1 := hr
    change r * Metric.diam (template i).carrier < D
    rw [hr', one_mul]
    exact hTemplates i

end CompanionFamily

namespace Blocking

private def opposite : Circle := Circle.exp Real.pi

private theorem coe_opposite : (opposite : ℂ) = -1 := by
  rw [opposite, Circle.coe_exp, Complex.exp_pi_mul_I]

private theorem opposite_sq : opposite * opposite = 1 := by
  apply Subtype.ext
  change (opposite : ℂ) * (opposite : ℂ) = 1
  rw [coe_opposite]
  norm_num

private theorem circle_puncture_preconnected (z : Circle) : IsPreconnected ({z}ᶜ : Set Circle) := by
  let w := z * opposite
  have hw : w * opposite = z := by simp [w, mul_assoc, opposite_sq]
  let F (t : ℝ) := w * Circle.exp t
  have hF : Continuous F := continuous_const.mul Circle.exp.continuous
  have hπ : -Real.pi < Real.pi := by linarith [Real.pi_pos]
  have he : F '' Ioo (-Real.pi) Real.pi = {z}ᶜ := by
    ext v
    constructor
    · rintro ⟨t, ht, rfl⟩ h
      have hv : F t = z := h
      have hh : Circle.exp t = Circle.exp Real.pi := mul_left_cancel (hv.trans hw.symm)
      have ht' := congrArg angle hh
      change Complex.arg (Circle.exp t : ℂ) = Complex.arg (Circle.exp Real.pi : ℂ) at ht'
      rw [Circle.arg_exp ht.1 ht.2.le, Circle.arg_exp hπ le_rfl] at ht'
      exact ht.2.ne ht'
    · intro hv
      let u := w⁻¹ * v
      have hu : u ≠ opposite := by
        intro h
        have h' := congrArg (w * ·) h
        apply hv
        simpa [u, mul_assoc, hw] using h'
      refine ⟨angle u, ⟨Complex.neg_pi_lt_arg (u : ℂ), lt_of_le_of_ne (Complex.arg_le_pi (u : ℂ)) ?_⟩, ?_⟩
      · intro h
        exact hu ((Circle.exp_arg u).symm.trans (congrArg Circle.exp h))
      · change w * Circle.exp (Complex.arg (u : ℂ)) = v
        rw [Circle.exp_arg]
        simp [u]
  rw [← he]
  exact isPreconnected_Ioo.image _ hF.continuousOn

private theorem circle_no_real_embedding (f : Circle → ℝ) (hf : Continuous f)
    (hi : Function.Injective f) : False := by
  have hne : f 1 ≠ f opposite := fun h => Circle.exp_pi_ne_one (hi h).symm
  let a := (f 1 + f opposite) / 2
  have ha : a ∈ uIcc (f 1) (f opposite) := by
    rw [uIcc]
    rcases le_total (f 1) (f opposite) with h | h
    · rw [min_eq_left h, max_eq_right h]
      exact ⟨by dsimp [a]; linarith, by dsimp [a]; linarith⟩
    · rw [min_eq_right h, max_eq_left h]
      exact ⟨by dsimp [a]; linarith, by dsimp [a]; linarith⟩
  letI : PreconnectedSpace Circle :=
    Subtype.preconnectedSpace (isPreconnected_sphere (by rw [Complex.rank_real_complex]; norm_num)
      (0 : ℂ) 1)
  obtain ⟨z, hz⟩ := (isPreconnected_range hf).ordConnected.uIcc_subset
    (mem_range_self 1) (mem_range_self opposite) ha
  have H := ((circle_puncture_preconnected z).image f hf.continuousOn).ordConnected
  have h₁ : (1 : Circle) ∈ ({z}ᶜ : Set Circle) := by
    intro h
    have he : f 1 = f z := congrArg f h
    rw [hz] at he
    exact hne (by dsimp [a] at he; linarith)
  have h₂ : opposite ∈ ({z}ᶜ : Set Circle) := by
    intro h
    have he : f opposite = f z := congrArg f h
    rw [hz] at he
    exact hne (by dsimp [a] at he; linarith)
  obtain ⟨w, hw, hwa⟩ := H.uIcc_subset (mem_image_of_mem _ h₁) (mem_image_of_mem _ h₂) ha
  exact hw (hi (hwa.trans hz.symm))

theorem embedded_subset_eq {C P : EmbeddedCircle} (h : C.carrier ⊆ P.carrier) :
    C.carrier = P.carrier := by
  by_contra hne
  obtain ⟨p, hp, hpC⟩ := not_subset.mp (fun h' => hne (Subset.antisymm h h'))
  let e : Circle ≃ₜ P.carrier := P.isEmbedding.toHomeomorph
  let q := e.symm ⟨p, hp⟩
  let f (t : Circle) := (q * opposite)⁻¹ * e.symm ⟨C.toLoop t, h (mem_range_self t)⟩
  have hf : Continuous f :=
    continuous_const.mul (e.symm.continuous.comp (C.toLoop.continuous.subtype_mk _))
  have hi : Function.Injective f := by
    intro x y he
    have hh := congrArg Subtype.val (e.symm.injective (mul_left_cancel he))
    exact C.isEmbedding.injective hh
  have hmiss (t : Circle) : f t ≠ opposite := by
    intro he
    have hh := congrArg (fun u => (q * opposite) * u) he
    simp [f, mul_assoc, opposite_sq] at hh
    have hval := congrArg (fun v => (e v).val) hh
    have heq : C.toLoop t = p := by simpa [q] using hval
    exact hpC ⟨t, heq⟩
  apply circle_no_real_embedding (fun t => angle (f t)) _ (Circle.injective_arg.comp hi)
  apply continuous_iff_continuousAt.mpr
  intro t
  change ContinuousAt (fun t => Complex.arg (f t : ℂ)) t
  apply (Complex.continuousAt_arg ?_).comp (continuous_subtype_val.comp hf).continuousAt
  rw [Complex.mem_slitPlane_iff]
  by_contra! hn
  change (f t : ℂ).re ≤ 0 ∧ (f t : ℂ).im = 0 at hn
  have hnorm := (f t).norm_coe
  have hs := Complex.sq_norm (f t : ℂ)
  rw [Complex.normSq_apply, hnorm, hn.2] at hs
  apply hmiss t
  apply Subtype.ext
  rw [coe_opposite]
  apply Complex.ext
  · change (f t : ℂ).re = -1
    nlinarith [sq_nonneg ((f t : ℂ).re + 1)]
  · simpa using hn.2

abbrev AngleInterval := Icc (-Real.pi) Real.pi
abbrev AngularLoop := C(AngleInterval, Space)

instance : Nonempty AngleInterval :=
  ⟨⟨0, by constructor <;> linarith [Real.pi_pos]⟩⟩

def angularPose (K : EmbeddedCircle) (θ : Parameters) (r : ℝ) : AngularLoop :=
  ContinuousMap.curry
    ⟨fun p : (Parameters × ℝ) × AngleInterval => evaluate p.1.1 (p.1.2 • angleCurve K p.2.val),
      continuous_evaluation (X := (Parameters × ℝ) × AngleInterval)
        (fun p => p.1.1) (fun p => p.1.2 • angleCurve K p.2.val)
        continuous_fst.fst (continuous_fst.snd.smul ((continuous_angleCurve K).comp (continuous_subtype_val.comp continuous_snd)))⟩
    (θ, r)

theorem angularPose_continuous (K : EmbeddedCircle) :
    Continuous (fun p : Parameters × ℝ => angularPose K p.1 p.2) :=
  ContinuousMap.continuous _

theorem angularPose_range (K : EmbeddedCircle) {θ : Parameters} (hθ : θ ∈ rigidParameters) {r : ℝ}
    (hr : 0 < r) :
    range (angularPose K θ r) = (CompanionFamily.placed (parameterIsometry θ hθ) r K hr).carrier := by
  rw [CompanionFamily.placed_carrier, image_image, ← range_angleCurve K, image_image]
  ext x
  exact ⟨fun ⟨t, ht⟩ => ⟨t.val, t.property, ht⟩, fun ⟨t, ht, he⟩ => ⟨⟨t, ht⟩, he⟩⟩

def nearby (K P : EmbeddedCircle) (R : Set ℝ) (b : ℝ) : Set AngularLoop :=
  {f | ∃ θ ∈ rigidParameters, ∃ r ∈ R, angularPose K θ r = f ∧
    minSeparation P.carrier (range f) ≤ b}

theorem compact_nearby (K P : EmbeddedCircle) {R : Set ℝ} (hR : IsCompact R) (b : ℝ) :
    IsCompact (nearby K P R b) := by
  obtain ⟨RP, hRP⟩ := P.compact_carrier.isBounded.exists_norm_le
  obtain ⟨RK, hRK⟩ := K.compact_carrier.isBounded.exists_norm_le
  obtain ⟨RR, hRR⟩ := hR.isBounded.exists_norm_le
  let B : Set Parameters := ((univ : Set (Fin 3)).pi (fun _ => Metric.closedBall (0 : Space) 1)) ×ˢ
    Metric.closedBall 0 (RP + b + RR * max 0 RK)
  let D := (B ×ˢ R) ×ˢ (univ : Set (P.carrier × AngleInterval))
  let W : Set ((Parameters × ℝ) × (P.carrier × AngleInterval)) := {p |
    p.1.1 ∈ rigidParameters ∧ dist p.2.1.val (angularPose K p.1.1 p.1.2 p.2.2) ≤ b}
  have hD : IsCompact D := (((isCompact_univ_pi fun _ => isCompact_closedBall _ _).prod
    (isCompact_closedBall _ _)).prod hR).prod isCompact_univ
  have hW : IsClosed W := (rigidParameters_closed.preimage continuous_fst.fst).inter
    (isClosed_le ((continuous_subtype_val.comp continuous_snd.fst).dist
      (continuous_eval.comp (((angularPose_continuous K).comp continuous_fst).prodMk continuous_snd.snd)))
      continuous_const)
  let ψ (p : (Parameters × ℝ) × (P.carrier × AngleInterval)) := angularPose K p.1.1 p.1.2
  have he : nearby K P R b = ψ '' (D ∩ W) := by
    apply le_antisymm
    · rintro f ⟨θ, hθ, r, hr, rfl, hclose⟩
      let g := parameterIsometry θ hθ
      obtain ⟨p, hp, y, ⟨t, rfl⟩, hd⟩ := exists_minSeparation_pair P.compact_carrier
        (isCompact_range (angularPose K θ r).continuous) P.nonempty_carrier (range_nonempty _)
      have hnear := hd.trans_le hclose
      have hnorm : ‖r • angleCurve K t.val‖ ≤ RR * max 0 RK := by
        rw [norm_smul]
        exact mul_le_mul (hRR r hr) ((hRK _ (mem_range_self _)).trans (le_max_right _ _))
          (norm_nonneg _) ((norm_nonneg _).trans (hRR r hr))
      have htrans : θ.2 ∈ Metric.closedBall (0 : Space) (RP + b + RR * max 0 RK) := by
        rw [Metric.mem_closedBall, dist_zero_right]
        have h := dist_triangle (g 0) (g (r • angleCurve K t.val)) (0 : Space)
        have h' := dist_triangle (g (r • angleCurve K t.val)) p (0 : Space)
        rw [g.dist_eq, dist_comm (0 : Space), dist_zero_right, dist_zero_right] at h
        rw [dist_comm _ p, dist_zero_right, dist_zero_right] at h'
        change dist p (g (r • angleCurve K t.val)) ≤ b at hnear
        have hg0 : g 0 = θ.2 := by
          change evaluate θ 0 = θ.2
          exact evaluate_zero θ
        rw [hg0, dist_zero_right] at h
        linarith [hRP p hp]
      exact ⟨((θ, r), (⟨p, hp⟩, t)), ⟨⟨⟨⟨columns_bounded θ hθ, htrans⟩, hr⟩, mem_univ _⟩,
        hθ, hnear⟩, rfl⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨p.1.1, hp.2.1, p.1.2, hp.1.1.2, rfl,
        (minSeparation_le_dist p.2.1.property (mem_range_self p.2.2)).trans hp.2.2⟩
  rw [he]
  exact (hD.inter_right hW).image ((angularPose_continuous K).comp continuous_fst)

end Blocking
end
end CookBorromean
