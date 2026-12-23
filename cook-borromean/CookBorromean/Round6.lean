module

public import CookBorromean.Round5
public import CookBorromean.BorromeanModel
public import CookBorromean.TripleGauss

@[expose] public section

set_option backward.privateInPublic true
set_option backward.isDefEq.respectTransparency false


open Set

namespace CookBorromean.Borromean

noncomputable section

/-- Simultaneously contract loops inside pairwise disjoint closed balls. -/
def contractInBalls {ι : Type*} (L : ι → Loop) (c : ι → Space) (r : ι → ℝ)
    (hr : ∀ i, 0 ≤ r i) (hL : ∀ i s, L i s ∈ Metric.closedBall (c i) (r i))
    (hballs : Pairwise fun i j => Disjoint (Metric.closedBall (c i) (r i))
      (Metric.closedBall (c j) (r j))) : LinkHomotopy L (fun i => ContinuousMap.const Circle (c i)) where
  component i := straightHomotopy (L i) (ContinuousMap.const Circle (c i))
  disjointAt t i j hij := (hballs hij).mono
    (range_subset_iff.mpr fun s => straightHomotopy_mem_closedBall t s (hL i s)
      (Metric.mem_closedBall_self (hr i)))
    (range_subset_iff.mpr fun s => straightHomotopy_mem_closedBall t s (hL j s)
      (Metric.mem_closedBall_self (hr j)))

private theorem constant_components_disjoint {ι : Type*} {c : ι → Space} (hc : Function.Injective c) :
    PairwiseDisjointComponents (fun i => ContinuousMap.const Circle (c i)) := by
  intro i j hij
  apply disjoint_left.mpr
  rintro _ ⟨s, rfl⟩ ⟨t, h⟩
  exact hij (hc h.symm)

private theorem gaussMap_constants (c : Fin 3 → Space) (hc : Function.Injective c) :
    gaussMap (fun i => ContinuousMap.const Circle (c i)) (constant_components_disjoint hc) =
      ContinuousMap.const ThreeTorus (keyMap ⟨c, hc⟩) := by
  ext s
  rfl

theorem splitRoundUnlink_contracts {ι : Type*} {U : ι → Loop} (hU : IsSplitRoundUnlink U) :
    ∃ c : ι → Space, Function.Injective c ∧
      Nonempty (LinkHomotopy U (fun i => ContinuousMap.const Circle (c i))) := by
  obtain ⟨c, r, h, hd⟩ := hU
  have hpos (i : ι) : 0 ≤ r i := (h i).1.le
  have hc : Function.Injective c := by
    intro i j he
    by_contra hij
    exact disjoint_left.mp (hd hij) (Metric.mem_closedBall_self (hpos i))
      (he ▸ Metric.mem_closedBall_self (hpos j))
  refine ⟨c, hc, ⟨contractInBalls U c r hpos ?_ hd⟩⟩
  intro i s
  have hs : U i s ∈ roundCircle (c i) (r i) := (h i).2.2 ▸ mem_range_self s
  exact Metric.mem_closedBall.mpr hs.1.le

/-- The characteristic map of a link homotopic to the unlink is nullhomotopic. -/
theorem gaussMap_nullhomotopic_of_unlink {L : Fin 3 → Loop} (hL : PairwiseDisjointComponents L)
    (h : LinkHomotopicToUnlink L) :
    ∃ p : UnitSphere, (gaussMap L hL).Homotopic (ContinuousMap.const ThreeTorus p) := by
  obtain ⟨U, hU, ⟨H⟩⟩ := h
  obtain ⟨c, hc, ⟨G⟩⟩ := splitRoundUnlink_contracts hU
  refine ⟨keyMap ⟨c, hc⟩, ?_⟩
  rw [← gaussMap_constants c hc]
  exact gaussMap_homotopic hL (constant_components_disjoint hc) (H.trans G)

private def homeoMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) : C(X, Y) :=
  ⟨e, e.continuous⟩

/-- Apply an ambient homeomorphism to all components of a link homotopy. -/
def LinkHomotopy.mapHomeomorph {ι : Type*} {L U : ι → Loop} (H : LinkHomotopy L U)
    (e : Space ≃ₜ Space) : LinkHomotopy (fun i => (homeoMap e).comp (L i))
      (fun i => (homeoMap e).comp (U i)) where
  component i := ContinuousMap.Homotopy.comp (.refl (homeoMap e)) (H.component i)
  disjointAt t i j hij := by
    apply disjoint_left.mpr
    rintro _ ⟨s, rfl⟩ ⟨u, he⟩
    have he' : e (H.component j (t, u)) = e (H.component i (t, s)) := he
    exact disjoint_left.mp (H.disjointAt t hij) (mem_range_self s) ⟨u, e.injective he'⟩

/-- Change the parameter independently on each component. -/
def LinkHomotopy.reparametrize {ι : Type*} {L U : ι → Loop} (H : LinkHomotopy L U)
    (e : ι → Circle ≃ₜ Circle) : LinkHomotopy (fun i => (L i).comp (homeoMap (e i)))
      (fun i => (U i).comp (homeoMap (e i))) where
  component i := ContinuousMap.Homotopy.comp (H.component i) (.refl (homeoMap (e i)))
  disjointAt t i j hij := by
    apply disjoint_left.mpr
    rintro _ ⟨s, rfl⟩ ⟨u, he⟩
    exact disjoint_left.mp (H.disjointAt t hij) (mem_range_self (e i s)) ⟨e j u, he⟩

/-- Reindex the components by a permutation. -/
def LinkHomotopy.reindex {ι κ : Type*} {L U : ι → Loop} (H : LinkHomotopy L U)
    (σ : κ ≃ ι) : LinkHomotopy (L ∘ σ) (U ∘ σ) where
  component i := H.component (σ i)
  disjointAt t _ _ h := H.disjointAt t (σ.injective.ne h)

/-- Unordered, unparametrized realization of the chosen model up to an ambient isotopy.
The optional reflection of space is expressed by allowing any rigid motion of the model. -/
def IsModelPlacement (L : Fin 3 → Loop) : Prop :=
  ∃ (A : AmbientIsotopy) (g : RigidMotion) (σ : Fin 3 ≃ Fin 3)
    (e : Fin 3 → Circle ≃ₜ Circle), ∀ i s,
      (A.toHomeomorph (1, L i s)).2 = g (model (σ i) (e i s))

theorem isModelPlacement_iff_carriers {L : Fin 3 → Loop} (hL : ∀ i, Topology.IsEmbedding (L i)) :
    IsModelPlacement L ↔ ∃ (A : AmbientIsotopy) (g : RigidMotion) (σ : Fin 3 ≃ Fin 3),
      ∀ i, A.imageAtEnd (range (L i)) = g '' range (model (σ i)) := by
  constructor
  · rintro ⟨A, g, σ, e, h⟩
    refine ⟨A, g, σ, fun i => ?_⟩
    unfold AmbientIsotopy.imageAtEnd
    rw [← range_comp, ← range_comp]
    have he : ((fun x => (A.toHomeomorph (1, x)).2) ∘ L i) = (g ∘ model (σ i)) ∘ e i :=
      funext (h i)
    rw [he, range_comp, (e i).surjective.range_eq, image_univ]
  · rintro ⟨A, g, σ, h⟩
    let f (i : Fin 3) (s : Circle) := (A.toHomeomorph (1, L i s)).2
    let q (i : Fin 3) (s : Circle) := g (model (σ i) s)
    have hf (i : Fin 3) : Topology.IsEmbedding (f i) := by
      have hc : Continuous (f i) := (continuous_snd.comp A.toHomeomorph.continuous).comp
        (continuous_const.prodMk (L i).continuous)
      apply (hc.isClosedEmbedding ?_).isEmbedding
      intro s t he
      have hs := A.toHomeomorph.injective (Prod.ext
        ((A.preservesTime 1 (L i s)).trans (A.preservesTime 1 (L i t)).symm) he)
      exact (hL i).injective (congrArg Prod.snd hs)
    have hq (i : Fin 3) : Topology.IsEmbedding (q i) := g.isometry.isEmbedding.comp (model_embedding (σ i))
    have he (i : Fin 3) : range (f i) = range (q i) := by
      unfold f q
      rw [show (fun s => (A.toHomeomorph (1, L i s)).2) = (fun x => (A.toHomeomorph (1, x)).2) ∘ L i from rfl,
        show (fun s => g (model (σ i) s)) = g ∘ model (σ i) from rfl, range_comp, range_comp]
      exact h i
    let e (i : Fin 3) : Circle ≃ₜ Circle :=
      ((hf i).toHomeomorph.trans (Homeomorph.setCongr (he i))).trans (hq i).toHomeomorph.symm
    refine ⟨A, g, σ, e, fun i s => ?_⟩
    have hs := (hq i).toHomeomorph.apply_symm_apply
      (((hf i).toHomeomorph.trans (Homeomorph.setCongr (he i))) s)
    exact congrArg Subtype.val hs.symm

private def endpointLinkHomotopy {L U : Fin 3 → Loop} (A : AmbientIsotopy)
    (hL : PairwiseDisjointComponents L) (hU : ∀ i s, (A.toHomeomorph (1, L i s)).2 = U i s) :
    LinkHomotopy L U where
  component i := {
    toFun ts := (A.toHomeomorph (ts.1, L i ts.2)).2
    continuous_toFun := (continuous_snd.comp A.toHomeomorph.continuous).comp
      (continuous_fst.prodMk ((L i).continuous.comp continuous_snd))
    map_zero_left s := A.startsAtIdentity (L i s)
    map_one_left := hU i }
  disjointAt t i j hij := by
    apply disjoint_left.mpr
    rintro _ ⟨s, rfl⟩ ⟨u, h⟩
    have hs : (A.toHomeomorph (t, L j u)).2 = (A.toHomeomorph (t, L i s)).2 := h
    have he := A.toHomeomorph.injective (Prod.ext
      ((A.preservesTime t (L j u)).trans (A.preservesTime t (L i s)).symm) hs)
    exact disjoint_left.mp (hL hij) (mem_range_self s) ⟨u, congrArg Prod.snd he⟩

/-- Transport an unlinking homotopy for any realization back to the model.
Its endpoint consists of three distinct constant loops. -/
theorem model_contracts_of_placement_unlinks {L : Fin 3 → Loop} (hL : PairwiseDisjointComponents L)
    (hB : IsModelPlacement L) (h : LinkHomotopicToUnlink L) :
    ∃ c : Fin 3 → Space, Function.Injective c ∧
      Nonempty (LinkHomotopy model (fun i => ContinuousMap.const Circle (c i))) := by
  obtain ⟨A, g, σ, e, hA⟩ := hB
  obtain ⟨U, hU, ⟨H⟩⟩ := h
  obtain ⟨c, hc, ⟨G⟩⟩ := splitRoundUnlink_contracts hU
  let B : Fin 3 → Loop := fun i => (homeoMap g.toHomeomorph).comp ((model (σ i)).comp (homeoMap (e i)))
  let J : LinkHomotopy L B := endpointLinkHomotopy A hL hA
  let J' := LinkHomotopy.mapHomeomorph (J.symm.trans (H.trans G)) g.symm.toHomeomorph
  let J'' := LinkHomotopy.reindex (LinkHomotopy.reparametrize J' (fun i => (e i).symm)) σ.symm
  refine ⟨fun i => g.symm (c (σ.symm i)), g.symm.injective.comp (hc.comp σ.symm.injective), ⟨?_⟩⟩
  have hstart : (fun i => ((homeoMap g.symm.toHomeomorph).comp (B (σ.symm i))).comp
      (homeoMap (e (σ.symm i)).symm)) = model := by
    funext i
    apply ContinuousMap.ext
    intro s
    change g.symm (g (model (σ (σ.symm i)) (e (σ.symm i) ((e (σ.symm i)).symm s)))) = model i s
    rw [g.symm_apply_apply, σ.apply_symm_apply, Homeomorph.apply_symm_apply]
  exact hstart ▸ J''

/-- Non-nullhomotopy of the generalized Gauss map is an alternative sufficient
condition for the rigid-motion counterexample. -/
theorem rigid_counterexample_of_model_obstruction
    (hB : ∀ p : UnitSphere, ¬ (gaussMap model model_disjoint).Homotopic
      (ContinuousMap.const ThreeTorus p)) :
    ∃ K : EmbeddedCircle, IsTame K ∧ IsUnknot K ∧ 0 < MeasureTheory.volume K.carrier ∧
      ∀ g : Fin 3 → RigidMotion, PairwiseDisjointComponents (rigidPlacement K g) →
        ¬ IsModelPlacement (rigidPlacement K g) := by
  obtain ⟨K, ht, hu, hvol, hK⟩ := theorem1Geometric
  refine ⟨K, ht, hu, hvol, fun g hD hm => ?_⟩
  obtain ⟨c, hc, ⟨H⟩⟩ := model_contracts_of_placement_unlinks hD hm (hK 3 g hD)
  exact hB (keyMap ⟨c, hc⟩) (by
    simpa only [gaussMap_constants] using!
      gaussMap_homotopic model_disjoint (constant_components_disjoint hc) H)

end
end CookBorromean.Borromean
