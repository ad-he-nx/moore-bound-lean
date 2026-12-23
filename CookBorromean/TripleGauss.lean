module

public import CookBorromean.PlacementBasics
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.DotProduct

@[expose] public section

set_option backward.privateInPublic true
set_option backward.isDefEq.respectTransparency false


/-! The Euclidean generalized Gauss map of DeTurck et al. for continuous links.
See DeTurck et al., Algebraic & Geometric Topology 13 (2013), 2897–2923,
https://doi.org/10.2140/agt.2013.13.2897 and https://arxiv.org/abs/1207.1793, Section I. -/

open Set
open scoped Matrix

namespace CookBorromean.Borromean

noncomputable section

abbrev ThreeTorus := Fin 3 → Circle
abbrev UnitSphere := Metric.sphere (0 : Space) 1

/-- The space of ordered triples of distinct points. -/
abbrev Configuration := {p : Fin 3 → Space // Function.Injective p}

private def direction (v : Space) : Space := ‖v‖⁻¹ • v

theorem norm_direction {v : Space} (hv : v ≠ 0) : ‖direction v‖ = 1 := by
  rw [direction, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

theorem continuous_direction {X : Type*} [TopologicalSpace X] {f : X → Space}
    (hf : Continuous f) (hne : ∀ x, f x ≠ 0) : Continuous (fun x => direction (f x)) :=
  (hf.norm.inv₀ fun x => norm_ne_zero_iff.mpr (hne x)).smul hf

private def cross (u v : Space) : Space := WithLp.toLp 2 (u.ofLp ⨯₃ v.ofLp)

theorem continuous_cross {X : Type*} [TopologicalSpace X] {f g : X → Space}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x => cross (f x) (g x)) := by
  have F (i : Fin 3) := (continuous_coordinate i).comp hf
  have G (i : Fin 3) := (continuous_coordinate i).comp hg
  exact continuous_point ((F 1).mul (G 2) |>.sub ((F 2).mul (G 1)))
    ((F 2).mul (G 0) |>.sub ((F 0).mul (G 2))) ((F 0).mul (G 1) |>.sub ((F 1).mul (G 0)))

private theorem cross_direction (u v : Space) :
    cross (direction u) (direction v) = (‖u‖⁻¹ * ‖v‖⁻¹) • cross u v := by
  apply PiLp.ext
  intro i
  change (crossProduct (‖u‖⁻¹ • u.ofLp) (‖v‖⁻¹ • v.ofLp)) i =
    (((‖u‖⁻¹ * ‖v‖⁻¹) • crossProduct u.ofLp v.ofLp) : Fin 3 → ℝ) i
  simp only [map_smul, LinearMap.smul_apply, smul_smul, mul_comm]

private theorem unit_sum_ne_zero_of_cross_eq_zero {a b c : Space}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hx : cross (direction a) (direction b) = 0) :
    direction a + direction b + direction c ≠ 0 := by
  have na := norm_direction ha
  have nb := norm_direction hb
  have nc := norm_direction hc
  have ha' : (direction a).ofLp ≠ 0 := by
    intro h
    have he : direction a = 0 := by apply PiLp.ext; exact congrFun h
    rw [he, norm_zero] at na
    norm_num at na
  have hcross : (direction a).ofLp ⨯₃ (direction b).ofLp = 0 :=
    congrArg WithLp.ofLp hx
  have hn : ¬ LinearIndependent ℝ ![(direction a).ofLp, (direction b).ofLp] :=
    fun h => (crossProduct_ne_zero_iff_linearIndependent.mpr h) hcross
  rw [LinearIndependent.pair_iff' ha', not_forall_not] at hn
  obtain ⟨r, hr⟩ := hn
  have hr' : direction b = r • direction a := by
    apply PiLp.ext
    exact congrFun hr.symm
  rw [hr', norm_smul, na, mul_one, Real.norm_eq_abs] at nb
  intro he
  rw [hr', show direction a + r • direction a = (1 + r) • direction a by simp [add_smul],
    add_eq_zero_iff_eq_neg] at he
  have hce : direction c = -(1 + r) • direction a := by
    simpa only [neg_smul, neg_neg] using (congrArg Neg.neg he).symm
  rw [hce, norm_smul, na, mul_one, Real.norm_eq_abs, abs_neg] at nc
  rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp nb with hr₁ | hr₁ <;>
    norm_num [hr₁] at nc

private def triangleVector (a b c : Space) : Space :=
  direction a + direction b + direction c +
    (cross (direction b) (direction c) + cross (direction c) (direction a) +
      cross (direction a) (direction b))

theorem triangleVector_ne_zero {a b c : Space} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) (hs : c = -(a + b)) : triangleVector a b c ≠ 0 := by
  have hbc : cross b c = cross a b := by
    apply PiLp.ext
    intro i
    change (b.ofLp ⨯₃ c.ofLp) i = (a.ofLp ⨯₃ b.ofLp) i
    rw [hs]
    change (b.ofLp ⨯₃ (-(a.ofLp + b.ofLp))) i = _
    simp only [map_neg, map_add, cross_self, add_zero, cross_anticomm]
  have hca : cross c a = cross a b := by
    apply PiLp.ext
    intro i
    change (c.ofLp ⨯₃ a.ofLp) i = (a.ofLp ⨯₃ b.ofLp) i
    rw [hs]
    change ((-(a.ofLp + b.ofLp)) ⨯₃ a.ofLp) i = _
    simp only [map_neg, map_add, LinearMap.neg_apply, LinearMap.add_apply, cross_self, zero_add, cross_anticomm]
  let n := cross a b
  let k := ‖b‖⁻¹ * ‖c‖⁻¹ + ‖c‖⁻¹ * ‖a‖⁻¹ + ‖a‖⁻¹ * ‖b‖⁻¹
  have hk : 0 < k := by
    dsimp [k]
    have := norm_pos_iff.mpr ha
    have := norm_pos_iff.mpr hb
    have := norm_pos_iff.mpr hc
    positivity
  have hv : triangleVector a b c = direction a + direction b + direction c + k • n := by
    rw [triangleVector, cross_direction b c, cross_direction c a, cross_direction a b,
      hbc, hca, ← add_smul, ← add_smul]
  have hda : a.ofLp ⬝ᵥ n.ofLp = 0 := dot_self_cross _ _
  have hdb : b.ofLp ⬝ᵥ n.ofLp = 0 := dot_cross_self _ _
  have hdc : c.ofLp ⬝ᵥ n.ofLp = 0 := by
    rw [hs]
    change (-(a.ofLp + b.ofLp)) ⬝ᵥ n.ofLp = 0
    simp [neg_dotProduct, add_dotProduct, hda, hdb]
  intro he
  rw [hv] at he
  have hd := congrArg (fun v : Space => v.ofLp ⬝ᵥ n.ofLp) he
  change (‖a‖⁻¹ • a.ofLp + ‖b‖⁻¹ • b.ofLp + ‖c‖⁻¹ • c.ofLp + k • n.ofLp) ⬝ᵥ n.ofLp =
    (0 : Fin 3 → ℝ) ⬝ᵥ n.ofLp at hd
  simp only [add_dotProduct, smul_dotProduct, hda, hdb, hdc, smul_eq_mul, mul_zero, zero_add,
    zero_dotProduct] at hd
  have hn : n.ofLp = 0 := dotProduct_self_eq_zero.mp ((mul_eq_zero.mp hd).resolve_left hk.ne')
  have hzero : n = 0 := by apply PiLp.ext; exact congrFun hn
  rw [hzero, smul_zero, add_zero] at he
  apply unit_sum_ne_zero_of_cross_eq_zero ha hb hc _ he
  rw [cross_direction]
  exact smul_eq_zero_of_right _ hzero

private def sideA (p : Configuration) : Space := p.val 2 - p.val 1
private def sideB (p : Configuration) : Space := p.val 0 - p.val 2
private def sideC (p : Configuration) : Space := p.val 1 - p.val 0

theorem sideA_ne (p : Configuration) : sideA p ≠ 0 :=
  sub_ne_zero.mpr (p.property.ne (by decide))
theorem sideB_ne (p : Configuration) : sideB p ≠ 0 :=
  sub_ne_zero.mpr (p.property.ne (by decide))
theorem sideC_ne (p : Configuration) : sideC p ≠ 0 :=
  sub_ne_zero.mpr (p.property.ne (by decide))

theorem side_sum (p : Configuration) : sideC p = -(sideA p + sideB p) := by
  dsimp [sideA, sideB, sideC]
  abel

/-- The direction of the sum of the oriented unit sides and pairwise cross products. -/
def keyMap : C(Configuration, UnitSphere) := by
  let V (p : Configuration) := triangleVector (sideA p) (sideB p) (sideC p)
  have hne (p : Configuration) : V p ≠ 0 :=
    triangleVector_ne_zero (sideA_ne p) (sideB_ne p) (sideC_ne p) (side_sum p)
  have hcoord (i : Fin 3) : Continuous (fun p : Configuration => p.val i) :=
    (continuous_apply i).comp continuous_subtype_val
  have ha : Continuous (fun p : Configuration => direction (sideA p)) :=
    continuous_direction ((hcoord 2).sub (hcoord 1)) sideA_ne
  have hb : Continuous (fun p : Configuration => direction (sideB p)) :=
    continuous_direction ((hcoord 0).sub (hcoord 2)) sideB_ne
  have hc : Continuous (fun p : Configuration => direction (sideC p)) :=
    continuous_direction ((hcoord 1).sub (hcoord 0)) sideC_ne
  have hV : Continuous V := ((ha.add hb).add hc).add
    (((continuous_cross hb hc).add (continuous_cross hc ha)).add (continuous_cross ha hb))
  exact ⟨fun p => ⟨direction (V p), mem_sphere_zero_iff_norm.mpr (norm_direction (hne p))⟩,
    (continuous_direction hV hne).subtype_mk _⟩

/-- Evaluation of the three loops at independent circle parameters. -/
def configurationMap (L : Fin 3 → Loop) (hL : PairwiseDisjointComponents L) :
    C(ThreeTorus, Configuration) where
  toFun s := ⟨fun i => L i (s i), fun i j h => by
    by_contra hne
    exact disjoint_left.mp (hL hne) (mem_range_self (s i)) ⟨s j, h.symm⟩⟩
  continuous_toFun := (continuous_pi fun i => (L i).continuous.comp (continuous_apply i)).subtype_mk _

def gaussMap (L : Fin 3 → Loop) (hL : PairwiseDisjointComponents L) : C(ThreeTorus, UnitSphere) :=
  keyMap.comp (configurationMap L hL)

/-- A link homotopy induces an ordinary homotopy of generalized Gauss maps.
The construction only uses continuity and disjointness between components. -/
theorem gaussMap_homotopic {L U : Fin 3 → Loop} (hL : PairwiseDisjointComponents L)
    (hU : PairwiseDisjointComponents U) (H : LinkHomotopy L U) :
    (gaussMap L hL).Homotopic (gaussMap U hU) := by
  let D : C(unitInterval × ThreeTorus, Configuration) := {
    toFun ts := ⟨fun i => H.component i (ts.1, ts.2 i), fun i j he => by
      by_contra hne
      exact disjoint_left.mp (H.disjointAt ts.1 hne) (mem_range_self (ts.2 i)) ⟨ts.2 j, he.symm⟩⟩
    continuous_toFun := (continuous_pi fun i => (H.component i).continuous.comp
      (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd))).subtype_mk _ }
  refine ⟨⟨keyMap.comp D, fun s => ?_, fun s => ?_⟩⟩
  · apply congrArg keyMap
    apply Subtype.ext
    exact funext fun i => (H.component i).map_zero_left (s i)
  · apply congrArg keyMap
    apply Subtype.ext
    exact funext fun i => (H.component i).map_one_left (s i)

end
end CookBorromean.Borromean
