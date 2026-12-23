module

public import Moore.Counting
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section

set_option backward.isDefEq.respectTransparency false


open scoped BigOperators
open Matrix

namespace Moore

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- A nonnegative matrix with constant row sum bounds each real eigenvalue by that sum. -/
theorem abs_eigenvalue_le_row_sum [Nonempty V] {B : Matrix V V ℝ} {s x : ℝ} {f : V → ℝ}
    (hB : ∀ u v, 0 ≤ B u v) (hrow : ∀ u, ∑ v, B u v = s)
    (hf : f ≠ 0) (heig : B *ᵥ f = x • f) : |x| ≤ s := by
  obtain ⟨u, _, hu⟩ := Finset.exists_max_image Finset.univ (fun v => |f v|) Finset.univ_nonempty
  have hpos : 0 < |f u| := by
    by_contra! hn
    apply hf
    ext v
    exact abs_eq_zero.mp (le_antisymm ((hu v (Finset.mem_univ v)).trans hn) (abs_nonneg _))
  have h := congrFun heig u
  change (∑ v, B u v * f v) = x * f u at h
  apply le_of_mul_le_mul_right _ hpos
  calc
    |x| * |f u| = |∑ v, B u v * f v| := by rw [h, abs_mul]
    _ ≤ ∑ v, |B u v * f v| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ v, B u v * |f u| := by
      apply Finset.sum_le_sum
      intro v _
      rw [abs_mul, abs_of_nonneg (hB u v)]
      exact mul_le_mul_of_nonneg_left (hu v (Finset.mem_univ v)) (hB u v)
    _ = s * |f u| := by rw [← Finset.sum_mul, hrow]

section Graph

variable [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [DecidableEq V] [Nonempty V] in
private theorem sum_adjacency_mulVec {d : ℕ} (hreg : G.IsRegularOfDegree d) (f : V → ℝ) :
    ∑ u, (G.adjMatrix ℝ *ᵥ f) u = (d : ℝ) * ∑ v, f v := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  rw [← Finset.sum_mul]
  congr 1
  calc
    ∑ u, G.adjMatrix ℝ u v = ∑ u, G.adjMatrix ℝ v u := by
      apply Finset.sum_congr rfl
      intro u _
      exact (G.isSymm_adjMatrix (α := ℝ)).apply v u
    _ = d := by
      have h := congrFun (adjacency_mulVec_ones hreg) v
      simpa [Matrix.mulVec, dotProduct] using h

/-- On zero-sum eigenvectors the all-ones matrix vanishes, leaving the defect eigenvalue. -/
theorem abs_cubic_le_deficit_of_eigenvector {d : ℕ} (hd : 1 ≤ d)
    (hreg : G.IsRegularOfDegree d) (hdiam : DiameterAtMostThree G)
    {x : ℝ} {f : V → ℝ} (hf : f ≠ 0)
    (heig : G.adjMatrix ℝ *ᵥ f = x • f) (hzero : ∑ v, f v = 0) :
    |cubic ((d : ℝ) - 1) x| ≤ deficit d (Fintype.card V) := by
  have hj : of (fun _ _ : V => (1 : ℝ)) *ᵥ f = 0 := by
    ext v
    simpa [Matrix.mulVec, dotProduct] using hzero
  have hb : defectMatrix G d *ᵥ f = cubic ((d : ℝ) - 1) x • f := by
    rw [defectMatrix, sub_mulVec, cubicMatrix_mulVec heig, hj, sub_zero]
  exact abs_eigenvalue_le_row_sum (defectMatrix_nonneg hreg hdiam)
    (defectMatrix_row_sum hd hreg) hf hb

private theorem degree_eigenvector_constant {d : ℕ} (hd : 1 ≤ d)
    (hreg : G.IsRegularOfDegree d) (hdiam : DiameterAtMostThree G)
    {f : V → ℝ} (heig : G.adjMatrix ℝ *ᵥ f = (d : ℝ) • f) :
    f = (fun _ => (∑ v, f v) / (Fintype.card V : ℝ)) := by
  let mean : ℝ := (∑ v, f v) / (Fintype.card V : ℝ)
  let g : V → ℝ := f - mean • (fun _ => (1 : ℝ))
  have hn : 0 < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  have hg_sum : ∑ v, g v = 0 := by
    simp only [g, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_one, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mean]
    rw [mul_div_cancel₀ _ (ne_of_gt hn)]
    exact sub_self _
  have hg_eig : G.adjMatrix ℝ *ᵥ g = (d : ℝ) • g := by
    simp only [g, mulVec_sub, heig, Matrix.mulVec_smul, adjacency_mulVec_ones hreg,
      smul_sub, smul_smul]
    rw [mul_comm mean (d : ℝ)]
  have hg_zero : g = 0 := by
    by_contra hne
    have h := abs_cubic_le_deficit_of_eigenvector hd hreg hdiam hne hg_eig hg_sum
    rw [cubic_at_degree hd, abs_of_nonneg (Nat.cast_nonneg _)] at h
    unfold deficit at h
    linarith
  ext v
  have h := congrFun hg_zero v
  change f v - mean * 1 = 0 at h
  simpa only [mul_one, sub_eq_zero] using h

omit [Fintype V] [DecidableEq V] [Nonempty V] in
private theorem adj_isHermitian (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.adjMatrix ℝ).IsHermitian := by
  change (G.adjMatrix ℝ)ᴴ = G.adjMatrix ℝ
  ext u v
  simpa using (G.isSymm_adjMatrix (α := ℝ)).apply u v

omit [Nonempty V] in
/-- Diagonalize once so the second moment and shifted determinant use exactly the same
eigenvalues, with multiplicity. -/
private theorem trace_sq_and_det_shift {A : Matrix V V ℝ} (hA : A.IsHermitian) :
    Matrix.trace (A^2) = ∑ i, (hA.eigenvalues i)^2 ∧
      Matrix.det (1 + (2 : ℝ) • A) = ∏ i, (1 + 2 * hA.eigenvalues i) := by
  let U : Matrix V V ℝ := hA.eigenvectorUnitary
  let D : Matrix V V ℝ := diagonal hA.eigenvalues
  have hU : U * star U = 1 := Unitary.coe_mul_star_self _
  have hU' : star U * U = 1 := Unitary.coe_star_mul_self _
  have hAD : A = U * D * star U := by simpa [U, D, Function.comp_def] using hA.spectral_theorem
  have hsq : A^2 = U * (D * D) * star U := by
    rw [pow_two, hAD]
    calc
      (U * D * star U) * (U * D * star U) =
          U * D * (star U * U) * D * star U := by simp only [mul_assoc]
      _ = _ := by rw [hU', mul_one, ← mul_assoc]
  have hshift : 1 + (2 : ℝ) • A = U * (1 + (2 : ℝ) • D) * star U := by
    rw [hAD, mul_add, add_mul, mul_one, hU, Matrix.mul_smul, Matrix.smul_mul]
  constructor
  · rw [hsq, Matrix.trace_mul_comm, ← mul_assoc, hU', one_mul,
      Matrix.diagonal_mul_diagonal', Matrix.trace_diagonal]
    simp [D, pow_two]
  · rw [hshift, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hU,
      Matrix.det_one, one_mul]
    change Matrix.det (1 + (2 : ℝ) • diagonal hA.eigenvalues) = _
    have hdiag : (1 + (2 : ℝ) • diagonal hA.eigenvalues : Matrix V V ℝ) =
        diagonal (fun i => 1 + 2 * hA.eigenvalues i) := by
      ext i j
      by_cases hij : i = j
      · subst j
        simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      · simp [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hij,
          Matrix.diagonal_apply_ne _ hij]
    rw [hdiag, Matrix.det_diagonal]

/-- A vector in the orthogonal complement of the constants with the given adjacency
eigenvalue. Used with an orthonormal family to retain eigenvalue multiplicities. -/
def IsZeroSumEigenvector (G : SimpleGraph V) [DecidableRel G.Adj] (x : ℝ)
    (v : EuclideanSpace ℝ V) : Prop :=
  G.adjMatrix ℝ *ᵥ ⇑v = x • ⇑v ∧ ∑ u, v u = 0

/-- The spectral data of a regular graph of diameter at most three. The residual spectrum
is indexed by `Fin (card V - 1)` so eigenvalue multiplicities are retained. -/
theorem regular_graph_spectral_data {d : ℕ} (hd : 1 ≤ d) (hreg : G.IsRegularOfDegree d)
    (hdiam : DiameterAtMostThree G) :
    ∃ eigenvalue : Fin (Fintype.card V - 1) → ℝ,
      (∀ i, |cubic ((d : ℝ) - 1) (eigenvalue i)| ≤ deficit d (Fintype.card V)) ∧
      (∑ i, (eigenvalue i)^2) = (Fintype.card V : ℝ) * d - (d : ℝ)^2 ∧
      Matrix.det (1 + (2 : ℝ) • G.adjMatrix ℝ) =
        (2 * (d : ℝ) + 1) * (∏ i, (1 + 2 * eigenvalue i)) ∧
      ∃ v : Fin (Fintype.card V - 1) → EuclideanSpace ℝ V, Orthonormal ℝ v ∧
        (∀ i, IsZeroSumEigenvector G (eigenvalue i) (v i)) := by
  let A := G.adjMatrix ℝ
  let hA : A.IsHermitian := adj_isHermitian G
  let U : Matrix V V ℝ := hA.eigenvectorUnitary
  let f (i : V) : V → ℝ := ⇑(hA.eigenvectorBasis i)
  let ones : V → ℝ := fun _ => 1
  have hU : U * star U = 1 := Unitary.coe_mul_star_self _
  have heig (i : V) : A *ᵥ f i = hA.eigenvalues i • f i := hA.mulVec_eigenvectorBasis i
  have hstar (i : V) : star U *ᵥ f i = Pi.single i 1 := hA.star_eigenvectorUnitary_mulVec i
  have hf (i : V) : f i ≠ 0 := by
    intro hz
    have hi := congrFun (hstar i) i
    rw [hz, Matrix.mulVec_zero] at hi
    simp at hi
  have hsum (i : V) : (star U *ᵥ ones) i = ∑ j, f i j := by
    simp [Matrix.mulVec, dotProduct, U, f, ones, Matrix.star_apply]
  have hex : ∃ i, ∑ j, f i j ≠ 0 := by
    by_contra! hall
    have hzero : star U *ᵥ ones = 0 := funext fun i => (hsum i).trans (hall i)
    have h := congrArg (fun z => U *ᵥ z) hzero
    change U *ᵥ (star U *ᵥ ones) = U *ᵥ (0 : V → ℝ) at h
    rw [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec, Matrix.mulVec_zero] at h
    obtain ⟨i⟩ := ‹Nonempty V›
    have hi := congrFun h i
    exact one_ne_zero hi
  obtain ⟨i₀, hi₀⟩ := hex
  have hdval : hA.eigenvalues i₀ = (d : ℝ) := by
    have h := sum_adjacency_mulVec hreg (f i₀)
    change (∑ u, (A *ᵥ f i₀) u) = _ at h
    rw [heig] at h
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at h
    exact mul_right_cancel₀ hi₀ h
  have hconst := degree_eigenvector_constant hd hreg hdiam
    (show G.adjMatrix ℝ *ᵥ f i₀ = (d : ℝ) • f i₀ by rw [← hdval]; exact heig i₀)
  have hm : (∑ v, f i₀ v) / (Fintype.card V : ℝ) ≠ 0 :=
    div_ne_zero hi₀ (by exact_mod_cast Fintype.card_ne_zero)
  have hzero (i : V) (hi : i ≠ i₀) : ∑ j, f i j = 0 := by
    have hc : f i₀ = ((∑ v, f i₀ v) / (Fintype.card V : ℝ)) • ones := by
      ext v
      simpa [ones, Pi.smul_apply, smul_eq_mul] using congrFun hconst v
    have hh := hstar i₀
    rw [hc, Matrix.mulVec_smul] at hh
    have hz := congrFun hh i
    rw [Pi.smul_apply, hsum, Pi.single_eq_of_ne hi, smul_eq_mul] at hz
    exact (mul_eq_zero.mp hz).resolve_left hm
  let W := {i : V // i ≠ i₀}
  have hW : Fintype.card W = Fintype.card V - 1 := by
    dsimp only [W]
    rw [Fintype.card_subtype, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ i₀),
      Finset.card_univ]
  let e : Fin (Fintype.card V - 1) ≃ W :=
    (finCongr hW.symm).trans (Fintype.equivFin W).symm
  let eigenvalue : Fin (Fintype.card V - 1) → ℝ := fun i => hA.eigenvalues (e i)
  refine ⟨eigenvalue, ?_, ?_, ?_, ?_⟩
  · intro i
    exact abs_cubic_le_deficit_of_eigenvector hd hreg hdiam (hf (e i))
      (heig (e i)) (hzero (e i) (e i).property)
  · have htrace : Matrix.trace (A^2) = (Fintype.card V : ℝ) * d := by
      simp only [A, pow_two, Matrix.trace, Matrix.diag_apply,
        SimpleGraph.adjMatrix_mul_self_apply_self]
      simp_rw [show ∀ v, G.degree v = d from hreg]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h := (trace_sq_and_det_shift hA).1
    rw [htrace] at h
    rw [show (∑ i, (eigenvalue i)^2) = ∑ i : W, (hA.eigenvalues i)^2 by
      exact Equiv.sum_comp e (fun i : W => (hA.eigenvalues i)^2)]
    have hsplit := Fintype.sum_eq_add_sum_subtype_ne (fun i => (hA.eigenvalues i)^2) i₀
    rw [hdval, ← h] at hsplit
    linarith
  · have h := (trace_sq_and_det_shift hA).2
    rw [show (∏ i, (1 + 2*eigenvalue i)) = ∏ i : W, (1 + 2*hA.eigenvalues i) by
      exact Equiv.prod_comp e (fun i : W => 1 + 2*hA.eigenvalues i)]
    rw [Fintype.prod_eq_mul_prod_subtype_ne (fun i => 1 + 2*hA.eigenvalues i) i₀, hdval] at h
    simpa [A, add_comm] using h
  · let j : Fin (Fintype.card V - 1) → V := fun i => e i
    have hj : Function.Injective j := Subtype.val_injective.comp e.injective
    refine ⟨fun i => hA.eigenvectorBasis (j i), hA.eigenvectorBasis.orthonormal.comp j hj, ?_⟩
    intro i
    exact ⟨heig (j i), hzero (j i) (e i).property⟩

/-- The spectral reduction from the original maximum-degree hypotheses. -/
theorem spectral_data_of_small_deficit {d : ℕ} (hd : 1 ≤ d)
    (hdegree : DegreeAtMost G d) (hdiam : DiameterAtMostThree G)
    (hs : deficit d (Fintype.card V) < (1 + (d - 1) + (d - 1)^2 : ℕ)) :
    ∃ eigenvalue : Fin (Fintype.card V - 1) → ℝ,
      (∀ i, |cubic ((d : ℝ) - 1) (eigenvalue i)| ≤ deficit d (Fintype.card V)) ∧
      (∑ i, (eigenvalue i)^2) = (Fintype.card V : ℝ) * d - (d : ℝ)^2 ∧
      Matrix.det (1 + (2 : ℝ) • G.adjMatrix ℝ) =
        (2 * (d : ℝ) + 1) * (∏ i, (1 + 2 * eigenvalue i)) ∧
      ∃ v : Fin (Fintype.card V - 1) → EuclideanSpace ℝ V, Orthonormal ℝ v ∧
        (∀ i, IsZeroSumEigenvector G (eigenvalue i) (v i)) :=
  regular_graph_spectral_data hd
    (regular_of_small_deficit ((degreeAtMost_iff G d).1 hdegree) hdiam hs) hdiam

end Graph
end Moore
