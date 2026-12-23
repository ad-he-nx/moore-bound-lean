module

public import CookBorromean.CollaredCube
public import CookBorromean.FiniteRelocation
public import CookBorromean.DisjointRoutes

@[expose] public section

set_option backward.isDefEq.respectTransparency false


open Set Filter
open scoped Topology

namespace CookBorromean.CollaredCube

noncomputable section

private theorem exists_small_scale {ι : Type*} [Finite ι] (r : ι → ℝ)
    (hr : ∀ i, 0 < r i) : ∃ t > 0, ∀ i, t < r i := by
  have h : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, t < r i := eventually_all.mpr fun i => gt_mem_nhds (hr i)
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, htr⟩ := (hp.and (h.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨t, ht, htr⟩

private theorem patch_images {ι : Type*} [Fintype ι] {V K L : ι → Set Space}
    (h : ∀ i, RelativePL (V i)) (hV : Pairwise fun i j => Disjoint (V i) (V j))
    (hKV : ∀ i, K i ⊆ V i) (he : ∀ i, (h i).homeo '' K i = L i) (i : ι) :
    (RelativePL.patch h Finset.univ.toList).homeo '' K i = L i := by
  classical
  rw [← he i]
  apply image_congr
  intro x hx
  exact RelativePL.patch_eq h hV (Finset.nodup_toList _) (by simp) (hKV i hx)

/-- Match any two equally indexed finite families of disjoint collared cubes
inside a connected open set. The ambient PL match is fixed off that set. -/
theorem exists_finite_match {ι : Type*} [Fintype ι] {U : Set Space} (hU : IsOpen U)
    (hconn : IsConnected U) (S T : ι → CollaredCube)
    (hS : ∀ i, (S i).carrier ⊆ U) (hT : ∀ i, (T i).carrier ⊆ U)
    (hdS : Pairwise fun i j => Disjoint (S i).carrier (S j).carrier)
    (hdT : Pairwise fun i j => Disjoint (T i).carrier (T j).carrier) :
    ∃ h : RelativePL U, ∀ i, h.homeo '' (S i).carrier = (T i).carrier := by
  classical
  obtain ⟨V, hV, hdV⟩ := disjoint_open_neighborhoods (fun i => (S i).compact) (fun _ => hU) hS hdS
  obtain ⟨W, hW, hdW⟩ := disjoint_open_neighborhoods (fun i => (T i).compact) (fun _ => hU) hT hdT
  choose a ha A ε hε shrinkS using fun i => (S i).exists_normalizer (hV i).1 (hV i).2.1
  choose b hb B η hη shrinkT using fun i => (T i).exists_normalizer (hW i).1 (hW i).2.1
  have hinjS : Function.Injective a := fun i j he => by
    by_contra hn
    exact disjoint_left.mp (hdS hn) (ha i) (he.symm ▸ ha j)
  have hinjT : Function.Injective b := fun i j he => by
    by_contra hn
    exact disjoint_left.mp (hdT hn) (hb i) (he.symm ▸ hb j)
  obtain ⟨g, hg⟩ := exists_finite_relocation hU hconn a b (fun i => hS i (ha i))
    (fun i => hT i (hb i)) hinjS hinjT
  choose O hO haO hmove using hg
  choose r hr hball using fun i => Metric.isOpen_iff.mp (hO i) (a i) (haO i)
  choose K hK hnear using fun i => shape_near (a i) (A i)
  choose adjust ρ hρ hAdjust using fun i => exists_shape_adjustment (hW i).1
    ((hW i).2.1 (hb i)) (A i) (B i)
  obtain ⟨t, ht, hscale⟩ := exists_small_scale
    (fun i => min (ε i) (min (η i) (min (ρ i) (r i / K i)))) (fun i =>
      lt_min (hε i) (lt_min (hη i) (lt_min (hρ i) (div_pos (hr i) (hK i)))))
  have hscale' (i : ι) : t < ε i ∧ t < η i ∧ t < ρ i ∧ t < r i / K i := by
    simpa only [lt_min_iff] using hscale i
  choose f hf using fun i => shrinkS i t ht (hscale' i).1
  choose k hk using fun i => shrinkT i t ht (hscale' i).2.1
  have hsV : (⋃ i, V i) ⊆ U := iUnion_subset fun i => (hV i).2.2
  have hsW : (⋃ i, W i) ⊆ U := iUnion_subset fun i => (hW i).2.2
  let F := (RelativePL.patch f Finset.univ.toList).mono hsV
  let H := (RelativePL.patch adjust Finset.univ.toList).mono hsW
  let G := (RelativePL.patch k Finset.univ.toList).mono hsW
  have hF (i : ι) : F.homeo '' (S i).carrier = shape (a i) (A i) t :=
    patch_images f hdV (fun i => (hV i).2.1) hf i
  have hH (i : ι) : H.homeo '' shape (b i) (A i) t = shape (b i) (B i) t :=
    patch_images adjust hdW (fun j => (hAdjust j t ht (hscale' j).2.2.1).1)
      (fun j => (hAdjust j t ht (hscale' j).2.2.1).2) i
  have hG (i : ι) : G.homeo '' (T i).carrier = shape (b i) (B i) t :=
    patch_images k hdW (fun i => (hW i).2.1) hk i
  have hg' (i : ι) : g.homeo '' shape (a i) (A i) t = shape (b i) (A i) t := by
    unfold shape
    rw [image_image]
    apply image_congr
    intro x hx
    have hn := hnear i ht _ (mem_image_of_mem _ hx)
    have hm : a i + t • A i x ∈ Metric.ball (a i) (r i) := by
      apply hn.trans_lt
      rw [mul_comm]
      exact (lt_div_iff₀ (hK i)).mp (hscale' i).2.2.2
    rw [hmove i (hball i hm)]
    change a i + t • A i x + (b i - a i) = b i + t • A i x
    abel
  refine ⟨((F.trans g).trans H).trans G.symm, fun i => ?_⟩
  change (fun x => G.homeo.symm (H.homeo (g.homeo (F.homeo x)))) '' (S i).carrier = _
  calc
    _ = G.homeo.symm '' (H.homeo '' (g.homeo '' (F.homeo '' (S i).carrier))) := by
      simp only [image_image]
    _ = (T i).carrier := by
      rw [hF, hg', hH, ← hG]
      exact G.homeo.symm_image_image _

end
end CookBorromean.CollaredCube
