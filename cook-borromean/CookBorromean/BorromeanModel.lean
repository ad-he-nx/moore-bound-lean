module

public import CookBorromean.PlacementBasics
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section

set_option backward.isDefEq.respectTransparency false


/-! Three cyclically arranged ellipses and their oriented spanning disks. -/

open Set

namespace CookBorromean.Borromean

noncomputable section

def normalAxis : Fin 3 → Fin 3 := ![2, 0, 1]
def majorAxis : Fin 3 → Fin 3 := ![0, 1, 2]
def minorAxis : Fin 3 → Fin 3 := ![1, 2, 0]

/-- The linear maps taking the complex unit circle to the three ellipses. -/
def ellipseMap (i : Fin 3) (z : ℂ) : Space :=
  ![point (((2 : ℕ) : ℝ) * z.re) z.im 0, point 0 (((2 : ℕ) : ℝ) * z.re) z.im, point z.im 0 (((2 : ℕ) : ℝ) * z.re)] i

/-- The three ellipses have semiaxes two and one, in cyclic coordinate planes. -/
def model (i : Fin 3) : Loop := by
  refine ⟨fun z => ellipseMap i z, ?_⟩
  have hx : Continuous (fun z : Circle => (z : ℂ).re) :=
    Complex.continuous_re.comp continuous_subtype_val
  have hy : Continuous (fun z : Circle => (z : ℂ).im) :=
    Complex.continuous_im.comp continuous_subtype_val
  have h₂ : Continuous (fun z : Circle => ((2 : ℕ) : ℝ) * (z : ℂ).re) := continuous_const.mul hx
  fin_cases i
  · exact continuous_point h₂ hy continuous_const
  · exact continuous_point continuous_const h₂ hy
  · exact continuous_point hy continuous_const h₂

@[simp] theorem model_normal (i : Fin 3) (z : Circle) : model i z (normalAxis i) = 0 := by
  fin_cases i <;> rfl

@[simp] theorem model_major (i : Fin 3) (z : Circle) :
    model i z (majorAxis i) = 2 * (z : ℂ).re := by
  fin_cases i <;> rfl

@[simp] theorem model_minor (i : Fin 3) (z : Circle) :
    model i z (minorAxis i) = (z : ℂ).im := by
  fin_cases i <;> rfl

theorem model_embedding (i : Fin 3) : Topology.IsEmbedding (model i) := by
  apply Topology.IsClosedEmbedding.isEmbedding
  apply (model i).continuous.isClosedEmbedding
  intro z w h
  apply Subtype.ext
  apply Complex.ext
  · have he := congrArg (fun p : Space => p (majorAxis i)) h
    simp only [model_major] at he
    linarith
  · simpa only [model_minor] using congrArg (fun p : Space => p (minorAxis i)) h

private theorem circle_sq (z : Circle) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
  have h := Complex.normSq_eq_norm_sq (z : ℂ)
  rw [Complex.normSq_apply, Circle.norm_coe] at h
  nlinarith only [h]

private theorem model_energy (i : Fin 3) (z : Circle) :
    (model i z (majorAxis i) / 2) ^ 2 + model i z (minorAxis i) ^ 2 = 1 := by
  simp only [model_major, model_minor]
  nlinarith only [circle_sq z]

/-- The filled, oriented ellipse with positive normal along `normalAxis i`. -/
def disk (i : Fin 3) : Set Space := {p | p (normalAxis i) = 0 ∧
  (p (majorAxis i) / 2) ^ 2 + p (minorAxis i) ^ 2 ≤ 1}

theorem disk_convex (i : Fin 3) : Convex ℝ (disk i) := by
  intro x hx y hy a b ha hb hab
  change (a • x + b • y) (normalAxis i) = 0 ∧
    ((a • x + b • y) (majorAxis i) / 2) ^ 2 + (a • x + b • y) (minorAxis i) ^ 2 ≤ 1
  have sq_le (u v : ℝ) : (a * u + b * v) ^ 2 ≤ a * u ^ 2 + b * v ^ 2 := by
    have he : a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2 = a * b * (u - v) ^ 2 := by
      linear_combination (-(a * u ^ 2 + b * v ^ 2)) * hab
    exact sub_nonneg.mp (he.symm ▸ mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u - v)))
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  refine ⟨by rw [hx.1, hy.1]; ring, ?_⟩
  rw [show (a * x (majorAxis i) + b * y (majorAxis i)) / 2 =
    a * (x (majorAxis i) / 2) + b * (y (majorAxis i) / 2) by ring]
  calc
    _ ≤ a * (x (majorAxis i) / 2) ^ 2 + b * (y (majorAxis i) / 2) ^ 2 +
        (a * x (minorAxis i) ^ 2 + b * y (minorAxis i) ^ 2) :=
      add_le_add (sq_le _ _) (sq_le _ _)
    _ = a * ((x (majorAxis i) / 2) ^ 2 + x (minorAxis i) ^ 2) +
        b * ((y (majorAxis i) / 2) ^ 2 + y (minorAxis i) ^ 2) := by ring
    _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hx.2 ha)
      (mul_le_mul_of_nonneg_left hy.2 hb)
    _ = 1 := by simpa using hab

theorem model_range (i : Fin 3) : range (model i) =
    {p | p (normalAxis i) = 0 ∧ (p (majorAxis i) / 2) ^ 2 + p (minorAxis i) ^ 2 = 1} := by
  ext p
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨model_normal i z, model_energy i z⟩
  · rintro ⟨hn, he⟩
    let z : ℂ := ⟨p (majorAxis i) / 2, p (minorAxis i)⟩
    have hz : ‖z‖ = 1 := by
      have h := Complex.normSq_eq_norm_sq z
      rw [Complex.normSq_apply] at h
      change (p (majorAxis i) / 2) * (p (majorAxis i) / 2) +
        p (minorAxis i) * p (minorAxis i) = ‖z‖ ^ 2 at h
      nlinarith only [he, h, norm_nonneg z]
    let w : Circle := ⟨z, mem_sphere_zero_iff_norm.mpr hz⟩
    have hm : model i w (majorAxis i) = p (majorAxis i) := by
      rw [model_major]
      change 2 * (p (majorAxis i) / 2) = p (majorAxis i)
      ring
    have hs : model i w (minorAxis i) = p (minorAxis i) := model_minor i w
    have hz' : model i w (normalAxis i) = p (normalAxis i) := (model_normal i w).trans hn.symm
    exact ⟨w, by fin_cases i <;> exact point_ext (by assumption) (by assumption) (by assumption)⟩

theorem model_mem_disk (i : Fin 3) (z : Circle) : model i z ∈ disk i :=
  ⟨model_normal i z, (model_energy i z).le⟩

/-- Boundary `i` pierces the next disk, and misses the remaining disk. -/
def piercedDisk : Fin 3 → Fin 3 := ![1, 2, 0]
def missedDisk : Fin 3 → Fin 3 := ![2, 0, 1]

theorem model_misses_disk (i : Fin 3) : Disjoint (range (model i)) (disk (missedDisk i)) := by
  apply disjoint_left.mpr
  intro p hp hd
  rw [model_range] at hp
  rcases hp with ⟨hp₀, hp₁⟩
  rcases hd with ⟨hd₀, hd₁⟩
  have haxes : normalAxis (missedDisk i) = minorAxis i ∧
      majorAxis (missedDisk i) = normalAxis i ∧ minorAxis (missedDisk i) = majorAxis i := by
    fin_cases i <;> exact ⟨rfl, rfl, rfl⟩
  change p (normalAxis (missedDisk i)) = 0 at hd₀
  change (p (majorAxis (missedDisk i)) / 2) ^ 2 + p (minorAxis (missedDisk i)) ^ 2 ≤ 1 at hd₁
  rw [haxes.1] at hd₀
  rw [haxes.2.1, haxes.2.2, hp₀] at hd₁
  rw [hd₀] at hp₁
  nlinarith only [hp₁, hd₁]

theorem model_disjoint : PairwiseDisjointComponents model := by
  intro i j hij
  have hm : j = missedDisk i ∨ i = missedDisk j := by
    fin_cases i <;> fin_cases j <;> simp_all [missedDisk]
  rcases hm with rfl | rfl
  · exact (model_misses_disk i).mono_right (range_subset_iff.mpr (model_mem_disk _))
  · exact ((model_misses_disk j).mono_right (range_subset_iff.mpr (model_mem_disk _))).symm

private theorem straightHomotopy_mem_convex {S : Set Space} (hS : Convex ℝ S) {f g : Loop}
    (t : unitInterval) (z : Circle) (hf : f z ∈ S) (hg : g z ∈ S) :
    straightHomotopy f g (t, z) ∈ S := by
  change (1 - t.val) • (f z - g z) + g z ∈ S
  rw [show (1 - t.val) • (f z - g z) + g z = (1 - t.val) • f z + t.val • g z by
    have hcancel : g z - (1 - t.val) • g z = t.val • g z := by
      rw [sub_smul, one_smul, sub_sub_cancel]
    rw [smul_sub, sub_add_eq_add_sub, add_sub_assoc, hcancel]]
  exact hS hf hg (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel _ _)

/-- A two-component sublink contracts to distinct points. The first
component stays fixed while the second contracts in the disk it misses. -/
theorem model_pair_contracts_in_disks (i : Fin 3) :
    ∃ c : Fin 2 → Space, c 0 ≠ c 1 ∧
      ∃ H : LinkHomotopy (![model i, model (missedDisk i)] : Fin 2 → Loop)
        (fun j => ContinuousMap.const Circle (c j)),
        ∀ k t s, H.component k (t, s) ∈ ![disk i, disk (missedDisk i)] k := by
  let j := missedDisk i
  let p := model j 1
  have hp : p ∈ disk j := model_mem_disk j 1
  have hp' : p (normalAxis i) = 2 := by
    have he : majorAxis j = normalAxis i := by dsimp [j]; fin_cases i <;> rfl
    change model j 1 (normalAxis i) = 2
    rw [← he, model_major]
    simp
  have hp0 : p ≠ 0 := by intro he; rw [he, PiLp.zero_apply] at hp'; norm_num at hp'
  have hpout : p ∉ disk i := fun h => (by norm_num : (2 : ℝ) ≠ 0) (hp'.symm.trans h.1)
  let f : Loop := ContinuousMap.const Circle p
  let z : Loop := ContinuousMap.const Circle 0
  have h0 : (0 : Space) ∈ disk i := by simp [disk, PiLp.zero_apply]
  let H : LinkHomotopy (![model i, model j] : Fin 2 → Loop) (![model i, f] : Fin 2 → Loop) := {
    component := fun k => by
      refine Fin.cases (.refl (model i)) (fun l => ?_) k
      exact Fin.cases (straightHomotopy (model j) f) (fun l => Fin.elim0 l) l
    disjointAt := by
      intro t k l hkl
      have hd : Disjoint (range (model i)) (range fun s => straightHomotopy (model j) f (t, s)) :=
        (model_misses_disk i).mono_right (range_subset_iff.mpr fun s =>
          straightHomotopy_mem_convex (disk_convex j) t s (model_mem_disk j s) hp)
      fin_cases k <;> fin_cases l <;> first | contradiction | exact hd | exact hd.symm }
  let G : LinkHomotopy (![model i, f] : Fin 2 → Loop) (![z, f] : Fin 2 → Loop) := {
    component := fun k => by
      refine Fin.cases (straightHomotopy (model i) z) (fun l => ?_) k
      exact Fin.cases (.refl f) (fun l => Fin.elim0 l) l
    disjointAt := by
      intro t k l hkl
      have hd : Disjoint (range fun s => straightHomotopy (model i) z (t, s)) (range f) := by
        apply disjoint_left.mpr
        rintro _ ⟨s, rfl⟩ ⟨u, he⟩
        have he' : p = straightHomotopy (model i) z (t, s) := he
        apply hpout
        rw [he']
        exact straightHomotopy_mem_convex (disk_convex i) t s (model_mem_disk i s) h0
      fin_cases k <;> fin_cases l <;> first | contradiction | exact hd | exact hd.symm }
  have he : (![z, f] : Fin 2 → Loop) = fun k => ContinuousMap.const Circle (![0, p] k) := by
    funext k
    fin_cases k <;> rfl
  have hH (k : Fin 2) (t : unitInterval) (s : Circle) :
      H.component k (t, s) ∈ ![disk i, disk j] k := by
    fin_cases k
    · exact model_mem_disk i s
    · exact straightHomotopy_mem_convex (disk_convex j) t s (model_mem_disk j s) hp
  have hG (k : Fin 2) (t : unitInterval) (s : Circle) :
      G.component k (t, s) ∈ ![disk i, disk j] k := by
    fin_cases k
    · exact straightHomotopy_mem_convex (disk_convex i) t s (model_mem_disk i s) h0
    · exact hp
  have htrace : ∀ k (t : unitInterval) (s : Circle),
      (H.trans G).component k (t, s) ∈ ![disk i, disk j] k := by
    intro k t s
    change ((H.component k).trans (G.component k)) (t, s) ∈ _
    rw [ContinuousMap.Homotopy.trans_apply]
    split
    · exact hH k _ s
    · exact hG k _ s
  have transport {L U U' : Fin 2 → Loop} (e : U = U') (K : LinkHomotopy L U)
      (ht : ∀ k t s, K.component k (t, s) ∈ ![disk i, disk j] k) :
      ∀ k t s, (e ▸ K : LinkHomotopy L U').component k (t, s) ∈ ![disk i, disk j] k := by
    subst U'
    exact ht
  exact ⟨![0, p], hp0.symm, he ▸ H.trans G, transport he (H.trans G) htrace⟩

theorem model_pair_contracts (i : Fin 3) :
    ∃ c : Fin 2 → Space, c 0 ≠ c 1 ∧
      Nonempty (LinkHomotopy (![model i, model (missedDisk i)] : Fin 2 → Loop)
        (fun j => ContinuousMap.const Circle (c j))) := by
  obtain ⟨c, hc, H, _⟩ := model_pair_contracts_in_disks i
  exact ⟨c, hc, ⟨H⟩⟩

private theorem circle_real_zero {z : Circle} (hz : (z : ℂ).re = 0) :
    (z : ℂ) = Complex.I ∨ (z : ℂ) = -Complex.I := by
  have he := circle_sq z
  rw [hz, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add] at he
  have h : ((z : ℂ).im - 1) * ((z : ℂ).im + 1) = 0 := by linarith only [he]
  rcases mul_eq_zero.mp h with h | h
  · left
    apply Complex.ext <;> simp [hz, sub_eq_zero.mp h]
  · right
    apply Complex.ext <;> simp [hz, eq_neg_of_add_eq_zero_left h]

theorem model_pierces_disk (i : Fin 3) (z : Circle) :
    model i z ∈ disk (piercedDisk i) ↔ (z : ℂ) = Complex.I ∨ (z : ℂ) = -Complex.I := by
  constructor
  · intro h
    have he := h.1
    have haxis : normalAxis (piercedDisk i) = majorAxis i := by fin_cases i <;> rfl
    rw [haxis, model_major] at he
    exact circle_real_zero (by linarith)
  · intro h
    have hr : (z : ℂ).re = 0 := by rcases h with h | h <;> simp [h]
    have hi : (z : ℂ).im ^ 2 = 1 := by simpa [hr] using circle_sq z
    have haxes : normalAxis (piercedDisk i) = majorAxis i ∧
        majorAxis (piercedDisk i) = minorAxis i ∧ minorAxis (piercedDisk i) = normalAxis i := by
      fin_cases i <;> exact ⟨rfl, rfl, rfl⟩
    change model i z (normalAxis (piercedDisk i)) = 0 ∧
      (model i z (majorAxis (piercedDisk i)) / 2) ^ 2 + model i z (minorAxis (piercedDisk i)) ^ 2 ≤ 1
    rw [haxes.1, haxes.2.1, haxes.2.2, model_major, model_minor, model_normal, hr, mul_zero]
    exact ⟨rfl, by nlinarith only [hi]⟩

/-- The three spanning disks meet only at the origin. -/
theorem disk_triple_intersection : (⋂ i, disk i) = ({0} : Set Space) := by
  ext x
  simp only [mem_iInter, mem_singleton_iff]
  constructor
  · intro h
    apply point_ext (h 1).1 (h 2).1 (h 0).1
  · rintro rfl i
    simp [disk, PiLp.zero_apply]

/-- The ordered plane normals at the triple point are positively oriented. -/
theorem disk_triple_sign : Matrix.det (!![0, 0, 1; 1, 0, 0; 0, 1, 0] :
    Matrix (Fin 3) (Fin 3) ℤ) = 1 := by
  norm_num [Matrix.det_fin_three]


end
end CookBorromean.Borromean
