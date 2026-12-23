module

public import CookBorromean.BlockingCoordinates
public import CookBorromean.IterationBasics

@[expose] public section

set_option backward.isDefEq.respectTransparency false


open Filter Set
open scoped Topology

namespace CookBorromean

noncomputable section

/-- Uniform convergence is preserved by composition when the limiting outer map
is uniformly continuous. -/
theorem tendstoUniformly_comp_maps {F G : ℕ → Space → Space} {f g : Space → Space}
    (hf : TendstoUniformly F f atTop) (hg : TendstoUniformly G g atTop)
    (hc : UniformContinuous f) :
    TendstoUniformly (fun n x => F n (G n x)) (fun x => f (g x)) atTop := by
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  obtain ⟨r, hr, hmod⟩ := Metric.uniformContinuous_iff.mp hc (ε / 2) (by positivity)
  filter_upwards [Metric.tendstoUniformly_iff.mp hf (ε / 2) (by positivity),
    Metric.tendstoUniformly_iff.mp hg r hr] with n hn hgn x
  exact (dist_triangle _ (f (G n x)) _).trans_lt
    (by linarith [hmod (hgn x), hn (G n x)])

namespace Blocking.AffineCover

def identity : AffineCover (id : Space → Space) where
  Piece := Unit
  finitePieces := inferInstance
  Face := Unit
  finiteFaces := inferInstance
  lower _ _ := AffineMap.const ℝ Space 0
  upper _ _ := AffineMap.const ℝ Space 0
  formula _ := AffineEquiv.refl ℝ Space
  covers _ := ⟨(), fun _ => le_rfl⟩
  agrees _ _ _ := rfl

/-- Intersect each inner polyhedron with the affine preimage of an outer polyhedron. -/
def comp {f g : Space → Space} (C : AffineCover f) (D : AffineCover g) :
    AffineCover (fun x => g (f x)) where
  Piece := C.Piece × D.Piece
  finitePieces := by
    letI := C.finitePieces
    letI := D.finitePieces
    infer_instance
  Face := C.Face ⊕ D.Face
  finiteFaces := by
    letI := C.finiteFaces
    letI := D.finiteFaces
    infer_instance
  lower i := Sum.elim (C.lower i.1) (fun k => (D.lower i.2 k).comp (C.formula i.1).toAffineMap)
  upper i := Sum.elim (C.upper i.1) (fun k => (D.upper i.2 k).comp (C.formula i.1).toAffineMap)
  formula i := (C.formula i.1).trans (D.formula i.2)
  covers x := by
    obtain ⟨i, hi⟩ := C.covers x
    obtain ⟨j, hj⟩ := D.covers (C.formula i x)
    refine ⟨(i, j), ?_⟩
    rintro (k | k)
    · exact hi k
    · exact hj k
  agrees i x h := by
    have he := C.agrees i.1 x (fun k => h (Sum.inl k))
    rw [he]
    exact D.agrees i.2 _ (fun k => h (Sum.inr k))

end Blocking.AffineCover

namespace AmbientPatch

variable {ι : Type*}

/-- A finite composition. On disjoint supports its order is immaterial. -/
def maps (F : ι → Space → Space) (l : List ι) : Space → Space :=
  match l with
  | [] => id
  | j :: tail => fun x => F j (maps F tail x)

theorem maps_eq_self {V : ι → Set Space} {F : ι → Space → Space}
    (hfix : ∀ i x, x ∉ V i → F i x = x) (l : List ι) {x : Space}
    (hx : ∀ i ∈ l, x ∉ V i) : maps F l x = x := by
  induction l with
  | nil => rfl
  | cons i tail ih =>
    change F i (maps F tail x) = x
    rw [ih (fun j hj => hx j (List.mem_cons_of_mem i hj)), hfix i x (hx i (by simp))]

theorem maps_eq_local {V : ι → Set Space} {F : ι → Space → Space}
    (hdisj : Pairwise (fun i j => Disjoint (V i) (V j)))
    (hfix : ∀ i x, x ∉ V i → F i x = x)
    (hinto : ∀ i, MapsTo (F i) (V i) (V i))
    {l : List ι} (hl : l.Nodup) {i : ι} (hi : i ∈ l) {x : Space} (hx : x ∈ V i) :
    maps F l x = F i x := by
  classical
  induction l with
  | nil => simp at hi
  | cons j tail ih =>
    obtain ⟨hjt, htail⟩ := List.nodup_cons.mp hl
    change F j (maps F tail x) = F i x
    rcases List.mem_cons.mp hi with rfl | hit
    · rw [maps_eq_self hfix tail (fun k hk hkv =>
        disjoint_left.mp (hdisj (show i ≠ k from fun h => hjt (h.symm ▸ hk))) hx hkv)]
    · rw [ih htail hit, hfix j _]
      exact fun hj => disjoint_left.mp (hdisj (show i ≠ j from fun h => hjt (h ▸ hit)))
        (hinto i hx) hj

/-- A homeomorphism fixing the complement of a set preserves that set in both directions. -/
theorem homeomorph_mapsTo {f : Space ≃ₜ Space} {V : Set Space}
    (h : ∀ x, x ∉ V → f x = x) : MapsTo f V V := by
  intro x hx
  by_contra hfx
  exact hfx ((f.injective (h (f x) hfx)).symm ▸ hx)

theorem symm_fixes {f : Space ≃ₜ Space} {V : Set Space}
    (h : ∀ x, x ∉ V → f x = x) (x : Space) (hx : x ∉ V) : f.symm x = x :=
  f.symm_apply_eq.mpr (h x hx).symm

def homeomorphs (F : ι → Space ≃ₜ Space) (l : List ι) : Space ≃ₜ Space :=
  match l with
  | [] => Homeomorph.refl Space
  | j :: tail => (homeomorphs F tail).trans (F j)

theorem homeomorphs_apply (F : ι → Space ≃ₜ Space) (l : List ι) (x : Space) :
    homeomorphs F l x = maps (fun i => F i) l x := by
  induction l with
  | nil => rfl
  | cons i tail ih =>
    change F i (homeomorphs F tail x) = F i (maps (fun i => F i) tail x)
    rw [ih]

theorem homeomorphs_symm_apply {V : ι → Set Space} (F : ι → Space ≃ₜ Space)
    (hdisj : Pairwise (fun i j => Disjoint (V i) (V j))) (hfix : ∀ i x, x ∉ V i → F i x = x)
    {l : List ι} (hl : l.Nodup) (x : Space) :
    (homeomorphs F l).symm x = maps (fun i => (F i).symm) l x := by
  apply (homeomorphs F l).injective
  rw [Homeomorph.apply_symm_apply, homeomorphs_apply]
  by_cases hx : ∃ i ∈ l, x ∈ V i
  · obtain ⟨i, hi, hxi⟩ := hx
    have hf := fun i => symm_fixes (hfix i)
    rw [maps_eq_local hdisj hf (fun j => homeomorph_mapsTo (hf j)) hl hi hxi,
      maps_eq_local hdisj hfix (fun j => homeomorph_mapsTo (hfix j)) hl hi
        (homeomorph_mapsTo (hf i) hxi), Homeomorph.apply_symm_apply]
  · have hn : ∀ i ∈ l, x ∉ V i := fun i hi hxi => hx ⟨i, hi, hxi⟩
    rw [maps_eq_self (fun i => symm_fixes (hfix i)) l hn, maps_eq_self hfix l hn]

theorem continuous_maps {A : Type*} [TopologicalSpace A] {F : ι → A × Space → Space}
    (hF : ∀ i, Continuous (F i)) (l : List ι) :
    Continuous (fun p : A × Space => maps (fun i x => F i (p.1, x)) l p.2) := by
  induction l with
  | nil => exact continuous_snd
  | cons i tail ih => exact (hF i).comp (continuous_fst.prodMk ih)

theorem tendstoUniformly_maps {V : ι → Set Space}
    {F : ℕ → ι → Space → Space} {f : ι → Space → Space}
    (hdisj : Pairwise (fun i j => Disjoint (V i) (V j)))
    (hFfix : ∀ n i x, x ∉ V i → F n i x = x) (hffix : ∀ i x, x ∉ V i → f i x = x)
    (hFinto : ∀ n i, MapsTo (F n i) (V i) (V i)) (hfinto : ∀ i, MapsTo (f i) (V i) (V i))
    (htend : ∀ i, TendstoUniformly (fun n => F n i) (f i) atTop)
    {l : List ι} (hl : l.Nodup) :
    TendstoUniformly (fun n => maps (F n) l) (maps f l) atTop := by
  classical
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  letI : Fintype {i // i ∈ l} := Fintype.ofFinite _
  have he : ∀ᶠ n in atTop, ∀ i : {i // i ∈ l}, ∀ x, dist (f i x) (F n i x) < ε :=
    eventually_all.mpr fun i => Metric.tendstoUniformly_iff.mp (htend i) ε hε
  filter_upwards [he] with n hn x
  by_cases hx : ∃ i ∈ l, x ∈ V i
  · obtain ⟨i, hi, hxi⟩ := hx
    rw [maps_eq_local hdisj (hFfix n) (hFinto n) hl hi hxi,
      maps_eq_local hdisj hffix hfinto hl hi hxi]
    exact hn ⟨i, hi⟩ x
  · have hn' : ∀ i ∈ l, x ∉ V i := fun i hi hxi => hx ⟨i, hi, hxi⟩
    simpa only [maps_eq_self (hFfix n) l hn', maps_eq_self hffix l hn', dist_self] using hε

def affineCover_homeomorphs (F : ι → Space ≃ₜ Space) (C : ∀ i, Blocking.AffineCover (F i))
    (l : List ι) : Blocking.AffineCover (homeomorphs F l) := by
  induction l with
  | nil => exact Blocking.AffineCover.identity
  | cons i tail ih => exact ih.comp (C i)

end AmbientPatch
end
end CookBorromean
