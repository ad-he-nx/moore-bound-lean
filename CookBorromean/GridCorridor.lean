module

public import CookBorromean.Blocking
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Topology.Connected.LocPathConnected

@[expose] public section

set_option backward.privateInPublic true
set_option backward.isDefEq.respectTransparency false


open Set
open scoped BigOperators

namespace CookBorromean.Blocking

noncomputable section

private def coordBox (lo hi : Fin 3 → ℝ) : Set Space := {x | ∀ i, x i ∈ Icc (lo i) (hi i)}

private theorem convex_coordBox (lo hi : Fin 3 → ℝ) : Convex ℝ (coordBox lo hi) := by
  have he : coordBox lo hi = ⋂ i : Fin 3, (EuclideanSpace.projₗ i) ⁻¹' Icc (lo i) (hi i) := by
    ext x
    simp [coordBox]
  rw [he]
  exact convex_iInter fun i => (convex_Icc _ _).linear_preimage _

private theorem convex_cube (Q : Cube) : Convex ℝ Q.carrier := convex_coordBox _ _

private def padded (s : ℝ) (p q : Space) : Set Space :=
  coordBox (fun i => min (p i) (q i) - s) (fun i => max (p i) (q i) + s)

private theorem padded_dist {s : ℝ} (hs : 0 ≤ s) {p q x : Space} (hx : x ∈ padded s p q) :
    dist x p ≤ dist q p + 3 * s := by
  let a : Space := (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun i => |q i - p i|)
  let b : Space := (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun _ => s)
  have hb : ‖b‖ ≤ 3 * s := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq]
    change (∑ _ : Fin 3, ‖s‖ ^ 2) ≤ _
    simp [Real.norm_eq_abs, abs_of_nonneg hs]
    nlinarith [sq_nonneg s]
  have ha : ‖a‖ = dist q p := by
    rw [dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    change (∑ i : Fin 3, ‖|q i - p i|‖ ^ 2) = ∑ i : Fin 3, ‖q i - p i‖ ^ 2
    simp [Real.norm_eq_abs]
  have hbound : dist x p ≤ ‖a + b‖ := by
    rw [dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    apply Finset.sum_le_sum
    intro i _
    change ‖x i - p i‖ ^ 2 ≤ ‖|q i - p i| + s‖ ^ 2
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (add_nonneg (abs_nonneg _) hs)]
    apply (sq_le_sq₀ (abs_nonneg _) (add_nonneg (abs_nonneg _) hs)).2
    obtain ⟨hl, hu⟩ := hx i
    change min (p i) (q i) - s ≤ x i at hl
    change x i ≤ max (p i) (q i) + s at hu
    rw [abs_le]
    rcases le_total (p i) (q i) with h | h
    · rw [min_eq_left h] at hl
      rw [max_eq_right h] at hu
      rw [abs_of_nonneg (sub_nonneg.mpr h)]
      exact ⟨by linarith, by linarith⟩
    · rw [min_eq_right h] at hl
      rw [max_eq_left h] at hu
      rw [abs_of_nonpos (sub_nonpos.mpr h)]
      exact ⟨by linarith, by linarith⟩
  exact hbound.trans ((norm_add_le _ _).trans (by rw [ha]; exact add_le_add_right hb _))

private theorem carrier_core_disjoint (s : ℝ) (hs : 0 < s) {k l : Fin 3 → ℤ} (hkl : k ≠ l) :
    Disjoint (gridCube s hs k).carrier (gridCube s hs l).core := by
  obtain ⟨i, hi⟩ : ∃ i, k i ≠ l i := by
    by_contra! h
    exact hkl (funext h)
  refine disjoint_left.mpr fun x hx hy => ?_
  obtain ⟨hxl, hxu⟩ := hx i
  obtain ⟨hyl, hyu⟩ := hy i
  change (k i : ℝ) * s ≤ x i at hxl
  change x i ≤ (k i : ℝ) * s + s at hxu
  change (l i : ℝ) * s < x i at hyl
  change x i < (l i : ℝ) * s + s at hyu
  rcases lt_or_gt_of_ne hi with h | h
  · have he : (k i : ℝ) + 1 ≤ (l i : ℝ) := by exact_mod_cast (Int.add_one_le_iff.mpr h)
    nlinarith [mul_le_mul_of_nonneg_right he hs.le]
  · have he : (l i : ℝ) + 1 ≤ (k i : ℝ) := by exact_mod_cast (Int.add_one_le_iff.mpr h)
    nlinarith [mul_le_mul_of_nonneg_right he hs.le]

private theorem wall_not_core {s : ℝ} (hs : 0 < s) {x : Space} {i : Fin 3} (m : ℤ)
    (h : x i = (m : ℝ) * s) (k : Fin 3 → ℤ) : x ∉ (gridCube s hs k).core := by
  intro hx
  have hl : (k i : ℝ) * s < x i := (hx i).1
  have hu : x i < ((k i : ℝ) + 1) * s := by
    have hu : x i < (k i : ℝ) * s + s := (hx i).2
    linarith
  rw [h] at hl hu
  have hl' : k i < m := by exact_mod_cast (lt_of_mul_lt_mul_right hl hs.le)
  have hu' : (m : ℝ) < (k i : ℝ) + 1 := lt_of_mul_lt_mul_right hu hs.le
  exact (not_lt_of_ge (show (k i : ℝ) + 1 ≤ m by exact_mod_cast Int.add_one_le_iff.mpr hl')) hu'

private theorem segment_wall {s : ℝ} {x y : Space} {i : Fin 3} (k : ℤ)
    (hx : x i = (k : ℝ) * s) (hy : y i = (k : ℝ) * s) {z : Space}
    (hz : z ∈ segment ℝ x y) : z i = (k : ℝ) * s := by
  rw [segment_eq_image_lineMap] at hz
  obtain ⟨t, _, rfl⟩ := hz
  rw [AffineMap.lineMap_apply_module]
  change (1 - t) * x i + t * y i = (k : ℝ) * s
  rw [hx, hy]
  ring

private def vertex (s : ℝ) (k : Fin 3 → ℤ) : Space :=
  point ((k 0 : ℝ) * s) ((k 1 : ℝ) * s) ((k 2 : ℝ) * s)

private theorem vertex_apply (s : ℝ) (k : Fin 3 → ℤ) (i : Fin 3) :
    vertex s k i = (k i : ℝ) * s := by fin_cases i <;> rfl

private theorem vertex_mem {s : ℝ} (hs : 0 < s) (k : Fin 3 → ℤ) :
    vertex s k ∈ (gridCube s hs k).carrier := by
  intro i
  change (k i : ℝ) * s ≤ vertex s k i ∧ vertex s k i ≤ (k i : ℝ) * s + s
  rw [vertex_apply]
  exact ⟨le_rfl, le_add_of_nonneg_right hs.le⟩

private theorem cell_subset_padded {s : ℝ} (hs : 0 < s) {p q : Space} {k : Fin 3 → ℤ}
    (hp : p ∈ (gridCube s hs k).carrier) : (gridCube s hs k).carrier ⊆ padded s p q := by
  intro x hx i
  obtain ⟨hl, hu⟩ := hp i
  obtain ⟨hxl, hxu⟩ := hx i
  change (k i : ℝ) * s ≤ p i at hl
  change p i ≤ (k i : ℝ) * s + s at hu
  change (k i : ℝ) * s ≤ x i at hxl
  change x i ≤ (k i : ℝ) * s + s at hxu
  change min (p i) (q i) - s ≤ x i ∧ x i ≤ max (p i) (q i) + s
  exact ⟨by linarith [min_le_left (p i) (q i)], by linarith [le_max_left (p i) (q i)]⟩

private theorem padded_comm (s : ℝ) (p q : Space) : padded s p q = padded s q p := by
  ext x
  simp [padded, coordBox, min_comm, max_comm]

/-- Three coordinate edges connect the two chosen grid vertices, avoiding the
interior of every grid cell. The first and last segments are in the endpoint cells. -/
private theorem joined_grid {s : ℝ} (hs : 0 < s) {p q y : Space} {k l : Fin 3 → ℤ}
    (hp : p ∈ (gridCube s hs k).carrier) (hq : q ∈ (gridCube s hs l).carrier)
    (hy : y ∈ (gridCube s hs l).carrier) :
    JoinedIn (padded s p q ∩ {x | ∀ j, j ≠ k → j ≠ l → x ∉ (gridCube s hs j).core}) p y := by
  let v := vertex s k
  let w := vertex s l
  let u₁ := point (w 0) (v 1) (v 2)
  let u₂ := point (w 0) (w 1) (v 2)
  have h₁ := cell_subset_padded (q := q) hs hp
  have h₂ : (gridCube s hs l).carrier ⊆ padded s p q := by
    rw [padded_comm]
    exact cell_subset_padded hs hq
  have hv := h₁ (vertex_mem hs k)
  have hw := h₂ (vertex_mem hs l)
  have hu₁ : u₁ ∈ padded s p q := by
    intro i
    fin_cases i
    · exact hw 0
    · exact hv 1
    · exact hv 2
  have hu₂ : u₂ ∈ padded s p q := by
    intro i
    fin_cases i
    · exact hw 0
    · exact hw 1
    · exact hv 2
  let U := padded s p q ∩ {x | ∀ j, j ≠ k → j ≠ l → x ∉ (gridCube s hs j).core}
  have hc : Convex ℝ (padded s p q) := convex_coordBox _ _
  have hedge {x z : Space} (hx : x ∈ padded s p q) (hz : z ∈ padded s p q)
      {i : Fin 3} (j : ℤ) (he : x i = (j : ℝ) * s) (he' : z i = (j : ℝ) * s) :
      JoinedIn U x z :=
    JoinedIn.of_segment_subset fun _ hp =>
      ⟨hc.segment_subset hx hz hp, fun t _ _ => wall_not_core hs j (segment_wall j he he' hp) t⟩
  have hstart : JoinedIn U p v := JoinedIn.of_segment_subset fun _ hx => by
    have he := (convex_cube (gridCube s hs k)).segment_subset hp (vertex_mem hs k) hx
    exact ⟨h₁ he, fun j hj _ hjx => disjoint_left.mp (carrier_core_disjoint s hs hj.symm) he hjx⟩
  have hend : JoinedIn U w y := JoinedIn.of_segment_subset fun _ hx => by
    have he := (convex_cube (gridCube s hs l)).segment_subset (vertex_mem hs l) hy hx
    exact ⟨h₂ he, fun j _ hj hjx => disjoint_left.mp (carrier_core_disjoint s hs hj.symm) he hjx⟩
  exact hstart.trans ((hedge hv hu₁ (k 1) (i := 1) rfl rfl).trans
    ((hedge hu₁ hu₂ (k 2) (i := 2) rfl rfl).trans
      ((hedge hu₂ hw (l 0) (i := 0) rfl rfl).trans hend)))

/-- The first-level blocking grid gives a connected open corridor containing a first-level
cell and a nearby point of the stage curve, while avoiding the other cells. -/
theorem BlockingTower.exists_gridCorridor {P : EmbeddedCircle} {b : ℝ} {tests : Set (Set Space)}
    (T : BlockingTower (P := P) (b := b) tests) (Q : ↥(T.raw 0)) {p q : Space} (hp : p ∈ P.carrier)
    (hq : q ∈ (T.chart 0).symm '' Q.val.carrier) (hpq : dist q p < 3 * b) :
    ∃ V : Set Space, IsOpen V ∧ IsPathConnected V ∧ p ∈ V ∧ T.cell 0 Q ⊆ V ∧
      V ⊆ Metric.ball p (14 * b) ∧ ∀ Q' : ↥(T.raw 0), Q' ≠ Q → Disjoint V (T.cell 0 Q') := by
  let e := T.chart 0
  let s := T.mesh
  let k := gridIndex s (e p)
  choose idx hidx using T.first_on_grid
  have hkp := mem_gridCube s T.mesh_pos (e p)
  have hlq : e q ∈ (gridCube s T.mesh_pos (idx Q)).carrier := by
    rw [← hidx Q]
    obtain ⟨x, hx, rfl⟩ := hq
    change e (e.symm x) ∈ Q.val.carrier
    rwa [Homeomorph.apply_symm_apply]
  have hk (Q' : ↥(T.raw 0)) : idx Q' ≠ k := by
    intro he
    have hh : e p ∈ Q'.val.carrier := by rw [hidx Q', he]; exact hkp
    exact (T.first_raw_safe Q' p ⟨e p, hh, e.symm_apply_apply p⟩).1 hp
  have hidx_inj : Function.Injective idx := fun A B h =>
    Subtype.ext ((hidx A).trans ((congrArg (gridCube s T.mesh_pos) h).trans (hidx B).symm))
  let forbidden := ⋃ Q' : {Q' : ↥(T.raw 0) // Q' ≠ Q}, T.cell 0 Q'.val
  let O := Metric.ball p (14 * b) \ forbidden
  have hO : IsOpen O := Metric.isOpen_ball.sdiff
    (isClosed_iUnion_of_finite fun i => (T.compact_cell 0 i.val).isClosed)
  have hb : 0 < b := by linarith [T.mesh_pos, T.mesh_small]
  have hj (y : Space) (hy : y ∈ e.symm '' Q.val.carrier) : JoinedIn O p y := by
    have hly : e y ∈ (gridCube s T.mesh_pos (idx Q)).carrier := by
      rw [← hidx Q]
      obtain ⟨x, hx, he⟩ := hy
      simpa only [← he, Homeomorph.apply_symm_apply] using hx
    have h := (joined_grid T.mesh_pos hkp hlq hly).map e.symm.continuous.continuousOn
    rw [Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply] at h
    apply h.mono
    rintro _ ⟨x, hx, rfl⟩
    constructor
    · have hf := (T.chartForwardLip 0).dist_le_mul q p
      have hg := (T.chartInverseLip 0).dist_le_mul x (e p)
      change dist (e.symm x) (e.symm (e p)) ≤ 2 * dist x (e p) at hg
      rw [Homeomorph.symm_apply_apply] at hg
      have hd := padded_dist T.mesh_pos.le hx.1
      change dist (e q) (e p) ≤ 2 * dist q p at hf
      change dist (e.symm x) p < 14 * b
      linarith [T.mesh_small]
    · intro hh
      obtain ⟨Q', z, hz, he⟩ := mem_iUnion.mp hh
      have hz' := T.first_expanded_inside Q'.val hz
      have hxz : z = x := e.symm.injective he
      rw [hxz, hidx Q'.val] at hz'
      exact hx.2 _ (hk Q'.val) (fun h => Q'.property (hidx_inj h)) hz'
  let V := pathComponentIn O p
  have hV : V ⊆ O := fun _ h => h.target_mem
  refine ⟨V, hO.pathComponentIn _, isPathConnected_pathComponentIn (hj q hq).source_mem,
    mem_pathComponentIn_self (hj q hq).source_mem, ?_, hV.trans diff_subset, ?_⟩
  · rintro y ⟨z, hz, rfl⟩
    exact hj _ (mem_image_of_mem _ (Q.val.core_subset (T.first_expanded_inside Q hz)))
  · intro Q' hQ'
    exact disjoint_left.mpr fun y hy hy' => (hV hy).2 (mem_iUnion.mpr ⟨⟨Q', hQ'⟩, hy'⟩)

/-- The safe first-level cells admit corridor attachments at points from
any specified dense subset of the stage curve. -/
theorem BlockingTower.exists_gridCorridor_at_dense {P : EmbeddedCircle} {b : ℝ}
    {tests : Set (Set Space)} (T : BlockingTower (P := P) (b := b) tests) (Q : ↥(T.raw 0)) {A : Set Space}
    (hA : A ⊆ P.carrier) (hDense : P.carrier ⊆ closure A) :
    ∃ p ∈ A, ∃ V : Set Space, IsOpen V ∧ IsPathConnected V ∧ p ∈ V ∧ T.cell 0 Q ⊆ V ∧
      V ⊆ Metric.ball p (14 * b) ∧ ∀ Q' : ↥(T.raw 0), Q' ≠ Q → Disjoint V (T.cell 0 Q') := by
  let c := point (Q.val.lower 0) (Q.val.lower 1) (Q.val.lower 2)
  have hc : c ∈ Q.val.carrier := by
    intro i
    have he : c i = Q.val.lower i := by fin_cases i <;> rfl
    rw [he]
    exact ⟨le_rfl, le_add_of_nonneg_right Q.val.width_pos.le⟩
  let q := (T.chart 0).symm c
  have hq : q ∈ (T.chart 0).symm '' Q.val.carrier := mem_image_of_mem _ hc
  have hi := (T.first_raw_safe Q q hq).2
  obtain ⟨y, hy, hqy⟩ := (Metric.infDist_lt_iff P.nonempty_carrier).mp hi
  have hb : 0 < b := by linarith [T.mesh_pos, T.mesh_small]
  have hyball : y ∈ Metric.ball q (3 * b) := by
    rw [Metric.mem_ball, dist_comm]
    linarith
  obtain ⟨p, hpball, hpA⟩ := mem_closure_iff.mp (hDense hy) _ Metric.isOpen_ball hyball
  exact ⟨p, hpA, T.exists_gridCorridor Q (hA hpA) hq (by
    simpa only [Metric.mem_ball, dist_comm] using hpball)⟩

end
end CookBorromean.Blocking
