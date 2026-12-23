module
-- Adapted from Qiyuan (Alex) Gu’s CFree for Lean 4.35.0. See NOTICE.md and licenses/Apache-2.0.txt.

public import CFree.Theorem1.Transversal

@[expose] public section

set_option backward.privateInPublic true


/-!
# Section 2.2: Row Stability, Countable Stable Extensions, and Pinning (Lemma 2.2)

This module formalizes:
- Direct limits of countable chains of strong graph embeddings (`GraphChain`), preserving
  countability, `C`-freeness, and stability.
- `RowStable C G σ a` and its finite-extension characterization (adding at most `k` vertices).
- Invariance of `rowTable` under `C`-free strong extensions when a row is stable.
- `exists_countable_stable_extension`: every countable `C`-free graph strongly embeds into a
  countable stable `C`-free graph.
- **Lemma 2.2 (`lemma_2_2_pin_row`)**: in a stable graph, any row can be pinned by its root
  together with at most `b(C) = k*h + h*(2k + k * ∑_{i=0}^k (k^2)^i)` additional vertices.
-/

namespace CFree

open SimpleGraph

/-! ### Direct Limit of a Chain of Strong Embeddings -/

section DirectLimit

/-- A chain of graphs `G n` connected by strong embeddings `emb n : G n ↪g G (n + 1)`. -/
structure GraphChain where
  V : ℕ → Type
  G : ∀ n : ℕ, SimpleGraph (V n)
  emb : ∀ n : ℕ, G n ↪g G (n + 1)

namespace GraphChain

/-- Transition embedding from stage `m` to stage `n ≥ m`. -/
def lift (ch : GraphChain) {m : ℕ} : ∀ {n : ℕ}, m ≤ n → ch.G m ↪g ch.G n
  | 0, h =>
    have hm : m = 0 := Nat.eq_zero_of_le_zero h
    hm ▸ SimpleGraph.Embedding.refl
  | n + 1, h =>
    if heq : m = n + 1 then
      heq ▸ SimpleGraph.Embedding.refl
    else
      (ch.emb n).comp (ch.lift (show m ≤ n by omega))

lemma lift_refl (ch : GraphChain) (m : ℕ) (x : ch.V m) :
    ch.lift (le_refl m) x = x := by
  cases m with
  | zero => rfl
  | succ m => simp [lift]

lemma lift_succ (ch : GraphChain) {m n : ℕ} (h : m ≤ n) (x : ch.V m) :
    ch.lift (Nat.le_succ_of_le h) x = ch.emb n (ch.lift h x) := by
  have hne : m ≠ n + 1 := by omega
  simp [lift, hne]

lemma lift_trans (ch : GraphChain) {m n k : ℕ} (h₁ : m ≤ n) (h₂ : n ≤ k) (x : ch.V m) :
    ch.lift (le_trans h₁ h₂) x = ch.lift h₂ (ch.lift h₁ x) := by
  induction k with
  | zero =>
    have hn : n = 0 := by omega
    have hm : m = 0 := by omega
    subst hm; subst hn
    simp [lift_refl]
  | succ k ih =>
    by_cases hnk : n ≤ k
    · rw [ch.lift_succ (le_trans h₁ hnk), ch.lift_succ hnk, ih hnk]
    · have heq : n = k + 1 := by omega
      subst heq
      rw [lift_refl]

/-- Equivalence relation identifying vertices across stages of a chain. -/
def equivRel (ch : GraphChain) (p q : Σ n : ℕ, ch.V n) : Prop :=
  ∃ (k : ℕ) (hp : p.1 ≤ k) (hq : q.1 ≤ k), ch.lift hp p.2 = ch.lift hq q.2

def setoid (ch : GraphChain) : Setoid (Σ n : ℕ, ch.V n) where
  r := ch.equivRel
  iseqv :=
    { refl := fun p => ⟨p.1, le_refl _, le_refl _, rfl⟩
      symm := fun ⟨k, hp, hq, h⟩ => ⟨k, hq, hp, h.symm⟩
      trans := fun {p q r} ⟨k₁, hp1, hq1, h1⟩ ⟨k₂, hq2, hr2, h2⟩ => by
        let k := max k₁ k₂
        refine ⟨k, le_trans hp1 (le_max_left _ _), le_trans hr2 (le_max_right _ _), ?_⟩
        rw [ch.lift_trans hp1 (le_max_left _ _), h1, ← ch.lift_trans hq1 (le_max_left _ _),
            ch.lift_trans hq2 (le_max_right _ _), h2, ← ch.lift_trans hr2 (le_max_right _ _)] }

/-- Vertex type of the direct limit graph. -/
def LimitV (ch : GraphChain) : Type := Quotient ch.setoid

/-- Direct limit adjacency predicate on representatives. -/
def limitAdjAux (ch : GraphChain) (p q : Σ n : ℕ, ch.V n) : Prop :=
  (ch.G (max p.1 q.1)).Adj (ch.lift (le_max_left p.1 q.1) p.2)
    (ch.lift (le_max_right p.1 q.1) q.2)

lemma limitAdjAux_iff (ch : GraphChain) (p q : Σ n : ℕ, ch.V n)
    {k : ℕ} (hp : p.1 ≤ k) (hq : q.1 ≤ k) :
    ch.limitAdjAux p q ↔ (ch.G k).Adj (ch.lift hp p.2) (ch.lift hq q.2) := by
  have hmk : max p.1 q.1 ≤ k := max_le hp hq
  unfold limitAdjAux
  rw [← (ch.lift hmk).map_adj_iff, ← ch.lift_trans (le_max_left p.1 q.1) hmk,
      ← ch.lift_trans (le_max_right p.1 q.1) hmk]

/-- The direct limit `SimpleGraph`. -/
def limitGraph (ch : GraphChain) : SimpleGraph ch.LimitV where
  Adj := Quotient.lift₂ ch.limitAdjAux fun p₁ q₁ p₂ q₂ hp hq => by
    rcases hp with ⟨k₁, hp1, hp2, hep⟩
    rcases hq with ⟨k₂, hq1, hq2, heq⟩
    let k := max k₁ k₂
    have hp1' : p₁.1 ≤ k := le_trans hp1 (le_max_left _ _)
    have hp2' : p₂.1 ≤ k := le_trans hp2 (le_max_left _ _)
    have hq1' : q₁.1 ≤ k := le_trans hq1 (le_max_right _ _)
    have hq2' : q₂.1 ≤ k := le_trans hq2 (le_max_right _ _)
    have hep' : ch.lift hp1' p₁.2 = ch.lift hp2' p₂.2 := by
      rw [ch.lift_trans hp1 (le_max_left _ _), hep, ← ch.lift_trans hp2 (le_max_left _ _)]
    have heq' : ch.lift hq1' q₁.2 = ch.lift hq2' q₂.2 := by
      rw [ch.lift_trans hq1 (le_max_right _ _), heq, ← ch.lift_trans hq2 (le_max_right _ _)]
    apply propext
    rw [ch.limitAdjAux_iff p₁ q₁ hp1' hq1', ch.limitAdjAux_iff p₂ q₂ hp2' hq2', hep', heq']
  symm := ⟨fun x y => Quotient.inductionOn₂ x y fun p q h => by
    change ch.limitAdjAux p q at h
    change ch.limitAdjAux q p
    rw [ch.limitAdjAux_iff q p (le_max_right p.1 q.1) (le_max_left p.1 q.1)]
    exact (ch.G (max p.1 q.1)).adj_symm h⟩
  loopless := ⟨fun x => Quotient.inductionOn x fun p h => by
    change ch.limitAdjAux p p at h
    exact (ch.G (max p.1 p.1)).loopless.irrefl _ h⟩

/-- Canonical strong embedding of stage `n` into the direct limit. -/
def toLimit (ch : GraphChain) (n : ℕ) : ch.G n ↪g ch.limitGraph where
  toFun x := Quotient.mk ch.setoid ⟨n, x⟩
  inj' x y h := by
    have hr : ch.equivRel ⟨n, x⟩ ⟨n, y⟩ := Quotient.exact h
    rcases hr with ⟨k, hn1, _, heq⟩
    exact (ch.lift hn1).injective heq
  map_rel_iff' {x y} := by
    change ch.limitAdjAux ⟨n, x⟩ ⟨n, y⟩ ↔ (ch.G n).Adj x y
    rw [ch.limitAdjAux_iff ⟨n, x⟩ ⟨n, y⟩ (le_refl n) (le_refl n), ch.lift_refl, ch.lift_refl]

lemma toLimit_comp_lift (ch : GraphChain) {m n : ℕ} (h : m ≤ n) (x : ch.V m) :
    ch.toLimit n (ch.lift h x) = ch.toLimit m x := by
  apply Quotient.sound
  exact ⟨n, le_refl n, h, by rw [ch.lift_refl]⟩

lemma toLimit_comp_emb (ch : GraphChain) (n : ℕ) (x : ch.V n) :
    ch.toLimit (n + 1) (ch.emb n x) = ch.toLimit n x := by
  have h := ch.toLimit_comp_lift (Nat.le_succ n) x
  rw [ch.lift_succ (le_refl n), ch.lift_refl] at h
  exact h

instance countable_limitV (ch : GraphChain) [∀ n, Countable (ch.V n)] :
    Countable ch.LimitV := by
  have : Countable (Σ n : ℕ, ch.V n) := inferInstance
  exact Quotient.countable

/-- Every finite subset of `ch.LimitV` lies in the image of some stage `N`. -/
lemma exists_stage_of_finset (ch : GraphChain) (S : Finset ch.LimitV) :
    ∃ N : ℕ, ∀ x ∈ S, ∃ v : ch.V N, ch.toLimit N v = x := by
  classical
  have hex : ∀ x : ch.LimitV, ∃ p : Σ n : ℕ, ch.V n, ch.toLimit p.1 p.2 = x :=
    fun x => Quotient.inductionOn x fun p => ⟨p, rfl⟩
  let stage : ch.LimitV → ℕ := fun x => (hex x).choose.1
  let N : ℕ := S.sup stage
  refine ⟨N, fun x hx => ?_⟩
  let p := (hex x).choose
  have hle : p.1 ≤ N := Finset.le_sup (f := stage) hx
  refine ⟨ch.lift hle p.2, ?_⟩
  rw [ch.toLimit_comp_lift hle]
  exact (hex x).choose_spec

lemma avoidsFin_limit (ch : GraphChain) {C : List FinGraph}
    (hav : ∀ n, AvoidsFin C (ch.G n)) :
    AvoidsFin C ch.limitGraph := by
  classical
  intro F hF ⟨copy⟩
  let S : Finset ch.LimitV := Finset.univ.image copy
  obtain ⟨N, hN⟩ := ch.exists_stage_of_finset S
  have hpre : ∀ i : Fin F.n, ∃ v : ch.V N, ch.toLimit N v = copy i :=
    fun i => hN (copy i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
  choose g hg using hpre
  have hinj : Function.Injective g := fun i j hij =>
    copy.injective (show copy i = copy j by rw [← hg i, ← hg j, hij])
  have hhom : ∀ i j : Fin F.n, F.toSimpleGraph.Adj i j → (ch.G N).Adj (g i) (g j) := by
    intro i j hadj
    rw [← (ch.toLimit N).map_adj_iff, hg i, hg j]
    exact copy.toHom.map_rel hadj
  exact hav N F hF ⟨⟨⟨g, @hhom⟩, hinj⟩⟩

end GraphChain

end DirectLimit

/-! ### Row Stability and Finite Extension Check -/

section Stability

variable {C : List FinGraph}

/-- Adding `m` fresh vertices to `G : SimpleGraph V`: `H` is an induced extension on `V ⊕ Fin m`. -/
def IsBoundedExt {V : Type*} (G : SimpleGraph V) (m : ℕ) (H : SimpleGraph (V ⊕ Fin m)) : Prop :=
  ∀ u v : V, H.Adj (Sum.inl u) (Sum.inl v) ↔ G.Adj u v

/-- The canonical strong embedding `V ↪g V ⊕ Fin m` of a bounded extension. -/
def IsBoundedExt.emb {V : Type*} {G : SimpleGraph V} {m : ℕ} {H : SimpleGraph (V ⊕ Fin m)}
    (h : IsBoundedExt G m H) : G ↪g H where
  toFun := Sum.inl
  inj' := Sum.inl_injective
  map_rel_iff' := @h

/-- A row `(σ, a)` in `G` is stable if in every `C`-free strong extension `G ↪g H` (on any
vertex type `W : Type`), every entry of `rowTable G σ a` remains a transversal. -/
def RowStable (C : List FinGraph) {V : Type} [DecidableEq V] (G : SimpleGraph V)
    (σ : Split C) (a : σ.S → V) : Prop :=
  ∀ (W : Type) [DecidableEq W] (H : SimpleGraph W) (ι : G ↪g H),
    AvoidsFin C H →
    ∀ A ∈ rowTable G σ a,
      IsTransversal (hyperedges H σ (ι ∘ a)) (rootImg (ι ∘ a)) (A.image ι)

/-- Bounded-extension form of row stability (universe-polymorphic and decidable on finite graphs). -/
def RowStableBounded (C : List FinGraph) {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (σ : Split C) (a : σ.S → V) : Prop :=
  ∀ (m : ℕ), m ≤ maxVerts C → ∀ (H : SimpleGraph (V ⊕ Fin m)),
    IsBoundedExt G m H → AvoidsFin C H →
    ∀ A ∈ rowTable G σ a,
      IsTransversal (hyperedges H σ (Sum.inl ∘ a)) (rootImg (Sum.inl ∘ a)) (A.image Sum.inl)

/-- Pushforward of a `P`-extension along a strong embedding. -/
lemma hyperedge_map_embedding {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (ι : G ↪g H)
    {σ : Split C} {a : σ.S → V} {e : Finset V}
    (he : e ∈ hyperedges G σ a) :
    e.image ι ∈ hyperedges H σ (ι ∘ a) := by
  rcases he with ⟨f, ⟨hinj, hrest, hhom⟩, rfl⟩
  refine ⟨ι ∘ f, ⟨ι.injective.comp hinj, fun u => by simp [hrest u],
    fun u v hadj => (ι.map_adj_iff).mpr (hhom u v hadj)⟩, ?_⟩
  ext x
  simp [pExtEdge]

/-- Core pullback lemma: if a `P`-extension avoiding `A.image κ` exists in any `C`-free strong
extension `K`, then one already exists in a `C`-free bounded extension adding `≤ maxVerts C`
vertices. -/
lemma exists_bounded_ext_breaking {V U : Type*} [DecidableEq V] [DecidableEq U]
    {G : SimpleGraph V} {K : SimpleGraph U} (κ : G ↪g K) (hK : AvoidsFin C K)
    {σ : Split C} {a : σ.S → V} {A : Finset V}
    (hbreak : ∃ f : ↑(σ.L ∪ σ.S) → U, IsPExt K σ (κ ∘ a) f ∧ Disjoint (pExtEdge f) (A.image κ)) :
    ∃ (m : ℕ) (_ : m ≤ maxVerts C) (H : SimpleGraph (V ⊕ Fin m)),
      IsBoundedExt G m H ∧ AvoidsFin C H ∧
      ∃ f' : ↑(σ.L ∪ σ.S) → V ⊕ Fin m,
        IsPExt H σ (Sum.inl ∘ a) f' ∧ Disjoint (pExtEdge f') (A.image Sum.inl) := by
  classical
  rcases hbreak with ⟨f, hf, hdisj⟩
  let newSet : Finset U := (pExtEdge f).filter fun w => w ∉ Set.range κ
  have hcard : newSet.card ≤ maxVerts C :=
    le_trans (Finset.card_filter_le _ _) (hyperedge_disjoint_and_card ⟨f, hf, rfl⟩).2
  let m := newSet.card
  let eNew : Fin m ≃ newSet := (Fintype.equivFinOfCardEq (Fintype.card_coe newSet)).symm
  let φ : V ⊕ Fin m → U := Sum.elim κ (fun i => (eNew i).1)
  have hφ_inj : Function.Injective φ := by
    intro x y hxy
    rcases x with v₁ | i₁ <;> rcases y with v₂ | i₂
    · exact congrArg Sum.inl (κ.injective hxy)
    · exfalso
      have hmem := (eNew i₂).2
      rw [Finset.mem_filter] at hmem
      exact hmem.2 ⟨v₁, hxy⟩
    · exfalso
      have hmem := (eNew i₁).2
      rw [Finset.mem_filter] at hmem
      exact hmem.2 ⟨v₂, hxy.symm⟩
    · exact congrArg Sum.inr (eNew.injective (Subtype.ext hxy))
  let H : SimpleGraph (V ⊕ Fin m) := K.comap φ
  have hEmb : H ↪g K := ⟨⟨φ, hφ_inj⟩, Iff.rfl⟩
  have hExt : IsBoundedExt G m H := fun u v => κ.map_adj_iff
  have hAv : AvoidsFin C H := avoidsFin_of_embedding hEmb hK
  have hmem_range : ∀ x : ↑(σ.L ∪ σ.S), ∃ y : V ⊕ Fin m, φ y = f x := by
    intro x
    by_cases hr : f x ∈ Set.range κ
    · rcases hr with ⟨v, hv⟩; exact ⟨Sum.inl v, hv⟩
    · have hxL : x.1 ∈ σ.L := by
        rcases Finset.mem_union.mp x.2 with hL | hS
        · exact hL
        · exfalso
          exact hr ⟨a ⟨x.1, hS⟩, (hf.2.1 ⟨x.1, hS⟩).symm⟩
      have hxnew : f x ∈ newSet := by
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_image.mpr ⟨⟨x.1, hxL⟩, Finset.mem_univ _, rfl⟩, hr⟩
      exact ⟨Sum.inr (eNew.symm ⟨f x, hxnew⟩), by simp [φ]⟩
  choose f' hf' using hmem_range
  have hf'_ext : IsPExt H σ (Sum.inl ∘ a) f' := by
    refine ⟨fun x y hxy => hf.1 (by rw [← hf' x, ← hf' y, hxy]), fun u => ?_, fun x y hadj => ?_⟩
    · apply hφ_inj; rw [hf', hf.2.1 u]; rfl
    · change K.Adj (φ (f' x)) (φ (f' y)); rw [hf' x, hf' y]; exact hf.2.2 x y hadj
  have hf'_disj : Disjoint (pExtEdge f') (A.image Sum.inl) := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    rcases Finset.mem_image.mp hy1 with ⟨u, _, rfl⟩
    rcases Finset.mem_image.mp hy2 with ⟨v, hvA, hv⟩
    have hφeq : f ⟨u.1, Finset.mem_union_left σ.S u.2⟩ = κ v := by
      rw [← hf', ← hv]; rfl
    have hm1 : κ v ∈ pExtEdge f := Finset.mem_image.mpr ⟨u, Finset.mem_univ _, hφeq⟩
    have hm2 : κ v ∈ A.image κ := Finset.mem_image.mpr ⟨v, hvA, rfl⟩
    exact Finset.disjoint_left.mp hdisj hm1 hm2
  exact ⟨m, hcard, H, hExt, hAv, f', hf'_ext, hf'_disj⟩

/-- Pushing a transversal forward along any `C`-free strong embedding when a row is
`RowStableBounded` (stated as a standalone universe-polymorphic lemma). -/
lemma rowStableBounded_push_transversal {V U : Type*} [DecidableEq V] [DecidableEq U]
    {G : SimpleGraph V} {K : SimpleGraph U} (κ : G ↪g K) (hK : AvoidsFin C K)
    {σ : Split C} {a : σ.S → V} (hst : RowStableBounded C G σ a)
    {A : Finset V} (hA : A ∈ rowTable G σ a) :
    IsTransversal (hyperedges K σ (κ ∘ a)) (rootImg (κ ∘ a)) (A.image κ) := by
  refine ⟨?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro x hxA hxR
    rcases Finset.mem_image.mp hxA with ⟨v₁, hv₁, rfl⟩
    rcases Finset.mem_image.mp hxR with ⟨u, _, hu⟩
    have heq := κ.injective hu
    have hdisj := ((mem_rowTable_iff G σ a A).mp hA).2.1.1
    exact Finset.disjoint_left.mp hdisj hv₁ (Finset.mem_image.mpr ⟨u, Finset.mem_univ _, heq⟩)
  · intro e he
    by_contra hmiss
    rcases he with ⟨f, hf, rfl⟩
    have hdisj : Disjoint (pExtEdge f) (A.image κ) := by
      rw [Finset.disjoint_iff_inter_eq_empty]
      by_contra hne
      obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      rw [Finset.mem_inter] at hx
      exact hmiss ⟨x, Finset.mem_inter.mpr ⟨hx.2, hx.1⟩⟩
    obtain ⟨m, hm, K', hExt, hAv', f', hf', hf'disj⟩ :=
      exists_bounded_ext_breaking κ hK ⟨f, hf, hdisj⟩
    have htr := hst m hm K' hExt hAv' A hA
    obtain ⟨y, hy⟩ := htr.2 (pExtEdge f') ⟨f', hf', rfl⟩
    rw [Finset.mem_inter] at hy
    exact Finset.disjoint_left.mp hf'disj hy.2 hy.1

/-- Row stability is equivalent to checking only extensions adding at most `maxVerts C` vertices. -/
theorem rowStable_iff_bounded {V : Type} [DecidableEq V] (G : SimpleGraph V)
    (σ : Split C) (a : σ.S → V) :
    RowStable C G σ a ↔ RowStableBounded C G σ a := by
  constructor
  · intro hst m _ H hH hav A hA
    exact hst (V ⊕ Fin m) H hH.emb hav A hA
  · intro hbd W _ H ι hav A hA
    exact rowStableBounded_push_transversal ι hav hbd hA

/-- Every `RowStableBounded` row remains unchanged in EVERY `C`-free strong extension (any universe). -/
theorem rowTable_eq_of_rowStableBounded {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} (ι : G ↪g H)
    (hav : AvoidsFin C H) {σ : Split C} {a : σ.S → V}
    (hst : RowStableBounded C G σ a) :
    rowTable H σ (ι ∘ a) = (rowTable G σ a).image (Finset.image ι) ∧
    RowStableBounded C H σ (ι ∘ a) := by
  have htab : rowTable H σ (ι ∘ a) = (rowTable G σ a).image (Finset.image ι) := by
    classical
    ext B
    rw [mem_rowTable_iff, Finset.mem_image]
    constructor
    · intro ⟨hBcard, hBtr, hBmin⟩
      let B₀ : Finset V := B.preimage ι (Set.injOn_of_injective ι.injective)
      have hB₀_sub : B₀.image ι ⊆ B := by
        intro w hw
        rcases Finset.mem_image.mp hw with ⟨v, hv, rfl⟩
        exact Finset.mem_preimage.mp hv
      have hB₀_card : B₀.card ≤ σ.R.card := by
        have hceq : (B₀.image ι).card = B₀.card := Finset.card_image_of_injective B₀ ι.injective
        exact le_trans (hceq ▸ Finset.card_le_card hB₀_sub) hBcard
      have hB₀_tr : IsTransversal (hyperedges G σ a) (rootImg a) B₀ := by
        refine ⟨?_, ?_⟩
        · rw [Finset.disjoint_left]
          intro v hvB hvR
          have hvB' : ι v ∈ B := Finset.mem_preimage.mp hvB
          have hvR' : ι v ∈ rootImg (ι ∘ a) := by
            rcases Finset.mem_image.mp hvR with ⟨u, _, rfl⟩
            exact Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩
          exact Finset.disjoint_left.mp hBtr.1 hvB' hvR'
        · intro e he
          obtain ⟨w, hw⟩ := hBtr.2 (e.image ι) (hyperedge_map_embedding ι he)
          rw [Finset.mem_inter] at hw
          rcases Finset.mem_image.mp hw.2 with ⟨v, hve, rfl⟩
          exact ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_preimage.mpr hw.1, hve⟩⟩
      have hex_min : ∀ (n : ℕ) (X : Finset V), X.card ≤ n → X.card ≤ σ.R.card →
          IsTransversal (hyperedges G σ a) (rootImg a) X →
          ∃ A : Finset V, A ⊆ X ∧ IsMinTransversal (hyperedges G σ a) (rootImg a) σ.R.card A := by
        intro n
        induction n with
        | zero =>
          intro X hXc hXr hXtr
          have hXe : X = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hXc)
          subst hXe
          exact ⟨∅, Finset.Subset.refl _, hXr, hXtr, fun _ hss =>
            False.elim (Finset.not_ssubset_empty _ hss)⟩
        | succ n ih =>
          intro X hXc hXr hXtr
          by_cases hmin : ∀ Y : Finset V, Y ⊂ X → ¬ IsTransversal (hyperedges G σ a) (rootImg a) Y
          · exact ⟨X, Finset.Subset.refl _, hXr, hXtr, hmin⟩
          · push Not at hmin
            rcases hmin with ⟨Y, hYX, hYtr⟩
            have hYc : Y.card ≤ n := Nat.lt_succ_iff.mp (lt_of_lt_of_le (Finset.card_lt_card hYX) hXc)
            have hYr : Y.card ≤ σ.R.card := le_trans (Finset.card_le_card hYX.subset) hXr
            obtain ⟨A, hAY, hAmin⟩ := ih Y hYc hYr hYtr
            exact ⟨A, Finset.Subset.trans hAY hYX.subset, hAmin⟩
      obtain ⟨A, hAB₀, hAmin⟩ := hex_min B₀.card B₀ (le_refl _) hB₀_card hB₀_tr
      have hA_mem : A ∈ rowTable G σ a := (mem_rowTable_iff G σ a A).mpr hAmin
      have hA_sub : A.image ι ⊆ B :=
        Finset.Subset.trans (Finset.image_subset_image hAB₀) hB₀_sub
      have hA_trH := rowStableBounded_push_transversal ι hav hst hA_mem
      have heq : A.image ι = B := by
        by_contra hne
        exact hBmin (A.image ι) (Finset.ssubset_iff_subset_ne.mpr ⟨hA_sub, hne⟩) hA_trH
      exact ⟨A, hA_mem, heq⟩
    · rintro ⟨A, hA, rfl⟩
      have hAmin := (mem_rowTable_iff G σ a A).mp hA
      refine ⟨?_, rowStableBounded_push_transversal ι hav hst hA, ?_⟩
      · rw [Finset.card_image_of_injective A ι.injective]; exact hAmin.1
      · intro B hBA hBtr
        let A' : Finset V := B.preimage ι (Set.injOn_of_injective ι.injective)
        have hA'eq : A'.image ι = B := by
          ext w
          simp only [A', Finset.mem_image, Finset.mem_preimage]
          constructor
          · rintro ⟨v, hv, rfl⟩; exact hv
          · intro hw
            have hwA := hBA.subset hw
            rcases Finset.mem_image.mp hwA with ⟨v, _, rfl⟩
            exact ⟨v, hw, rfl⟩
        have hA'ss : A' ⊂ A := by
          rw [Finset.ssubset_iff_subset_ne]
          constructor
          · intro v hv
            have hw : ι v ∈ A.image ι := hBA.subset (Finset.mem_preimage.mp hv)
            rcases Finset.mem_image.mp hw with ⟨v', hv', heq⟩
            rwa [← ι.injective heq]
          · intro heq
            have : B = A.image ι := by rw [← hA'eq, heq]
            exact hBA.ne this
        have hA'tr : IsTransversal (hyperedges G σ a) (rootImg a) A' := by
          refine ⟨Disjoint.mono_left hA'ss.subset hAmin.2.1.1, fun e he => ?_⟩
          obtain ⟨w, hw⟩ := hBtr.2 (e.image ι) (hyperedge_map_embedding ι he)
          rw [Finset.mem_inter] at hw
          rcases Finset.mem_image.mp hw.2 with ⟨v, hve, rfl⟩
          exact ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_preimage.mpr hw.1, hve⟩⟩
        exact hAmin.2.2 A' hA'ss hA'tr
  refine ⟨htab, ?_⟩
  intro m _ K hK hKav B hB
  rw [htab] at hB
  rcases Finset.mem_image.mp hB with ⟨A, hA, rfl⟩
  have hcomp : (A.image ι).image Sum.inl = A.image (hK.emb.comp ι) := by
    ext x
    simp only [Finset.mem_image, SimpleGraph.Embedding.comp, IsBoundedExt.emb]
    constructor
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩; exact ⟨v, hv, rfl⟩
    · rintro ⟨v, hv, rfl⟩; exact ⟨ι v, ⟨v, hv, rfl⟩, rfl⟩
  rw [hcomp]
  exact rowStableBounded_push_transversal (hK.emb.comp ι) hKav hst hA

/-- A graph `G` is stable if every valid row is stable. -/
def IsStable (C : List FinGraph) {V : Type*} [DecidableEq V] (G : SimpleGraph V) : Prop :=
  ∀ (σ : Split C) (a : σ.S → V), IsRootMap G σ a → RowStableBounded C G σ a

/-- The direct limit of a chain of stable `C`-free graphs is stable. -/
theorem GraphChain.isStable_limit (ch : GraphChain)
    (hav : ∀ n, AvoidsFin C (ch.G n))
    (hst : ∀ n, @IsStable C (ch.V n) (Classical.decEq _) (ch.G n)) :
    @IsStable C ch.LimitV (Classical.decEq _) ch.limitGraph := by
  classical
  have havLim : AvoidsFin C ch.limitGraph := ch.avoidsFin_limit hav
  intro σ a ha
  obtain ⟨N, hN⟩ := ch.exists_stage_of_finset (rootImg a)
  have hpre : ∀ u : σ.S, ∃ v : ch.V N, ch.toLimit N v = a u :=
    fun u => hN (a u) (Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩)
  choose a₀ ha₀ using hpre
  have ha_eq : a = (ch.toLimit N) ∘ a₀ := funext fun u => (ha₀ u).symm
  have ha₀_root : IsRootMap (ch.G N) σ a₀ := by
    refine ⟨fun u v h => ha.1 (by rw [ha_eq]; exact congrArg (ch.toLimit N) h), fun u v hadj => ?_⟩
    rw [← (ch.toLimit N).map_adj_iff, ha₀ u, ha₀ v]
    exact ha.2 u v hadj
  rw [ha_eq]
  exact (rowTable_eq_of_rowStableBounded (ch.toLimit N) havLim (hst N σ a₀ ha₀_root)).2

/-! ### Countable Stable Extension (Section 2.2) -/

/-- A bundled countable `C`-free graph in `Type`. -/
structure CountableCFree (C : List FinGraph) where
  V : Type
  cnt : Countable V
  G : SimpleGraph V
  av : AvoidsFin C G

attribute [instance] CountableCFree.cnt

private structure StabTask (C : List FinGraph) (V : Type) where
  σ : Split C
  a : σ.S → V
  A : Finset V

private instance (C : List FinGraph) (V : Type) [Countable V] : Countable (StabTask C V) := by
  let φ : StabTask C V → Σ σ : Split C, (σ.S → V) × Finset V := fun t => ⟨t.σ, t.a, t.A⟩
  have hinj : Function.Injective φ := by
    intro t₁ t₂ h
    rcases t₁ with ⟨σ₁, a₁, A₁⟩
    rcases t₂ with ⟨σ₂, a₂, A₂⟩
    simp only [φ, Sigma.mk.inj_iff] at h
    rcases h with ⟨rfl, h2⟩
    rcases Prod.mk.inj (eq_of_heq h2) with ⟨rfl, rfl⟩
    rfl
  exact Function.Injective.countable hinj

/-- Predicate saying a task `(σ, a, A)` can be broken in some `C`-free bounded extension. -/
private def CanBreak (C : List FinGraph) {V : Type} [DecidableEq V] (G : SimpleGraph V)
    (t : StabTask C V) : Prop :=
  ∃ (m : ℕ) (_ : m ≤ maxVerts C) (H : SimpleGraph (V ⊕ Fin m)),
    IsBoundedExt G m H ∧ AvoidsFin C H ∧
    ∃ f : ↑(t.σ.L ∪ t.σ.S) → V ⊕ Fin m,
      IsPExt H t.σ (Sum.inl ∘ t.a) f ∧ Disjoint (pExtEdge f) (t.A.image Sum.inl)

/-- Process a single task `t` on `X`: if breakable, add a breaking witness; otherwise stay put. -/
private noncomputable def processTask (X : CountableCFree C) (t : StabTask C X.V) :
    Σ Y : CountableCFree C, X.G ↪g Y.G :=
  letI := Classical.decEq X.V
  @dite _ (CanBreak C X.G t) (Classical.propDecidable _)
    (fun h =>
      let m := h.choose
      let h1 := h.choose_spec
      let H := h1.choose_spec.choose
      let h2 := h1.choose_spec.choose_spec
      ⟨⟨X.V ⊕ Fin m, inferInstance, H, h2.2.1⟩, h2.1.emb⟩)
    (fun _ => ⟨X, SimpleGraph.Embedding.refl⟩)

private lemma processTask_spec (X : CountableCFree C) (t : StabTask C X.V) :
    let res := processTask X t
    letI := Classical.decEq res.1.V
    (∃ f : ↑(t.σ.L ∪ t.σ.S) → res.1.V,
        IsPExt res.1.G t.σ (res.2 ∘ t.a) f ∧ Disjoint (pExtEdge f) (t.A.image res.2)) ∨
    ¬ @CanBreak C res.1.V (Classical.decEq _) res.1.G
        ⟨t.σ, res.2 ∘ t.a, t.A.image res.2⟩ := by
  classical
  dsimp only [processTask]
  by_cases h : @CanBreak C X.V (Classical.decEq _) X.G t
  · rw [dite_eq_left_of_eq_true (eq_true h)]
    left
    dsimp only
    rcases h.choose_spec.choose_spec.choose_spec.2.2 with ⟨f, hf, hdisj⟩
    refine ⟨f, hf, ?_⟩
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have hx1' : ∃ u : t.σ.L, f ⟨u.1, Finset.mem_union_left t.σ.S u.2⟩ = x := by
      have h1 := (@Finset.mem_image _ _ (Classical.decEq _) _ _ _).mp hx1
      rcases h1 with ⟨u, _, rfl⟩
      exact ⟨u, rfl⟩
    have hx2' : ∃ v ∈ t.A, Sum.inl v = x := by
      have h2 := (@Finset.mem_image _ _ (Classical.decEq _) _ _ _).mp hx2
      rcases h2 with ⟨v, hv, rfl⟩
      exact ⟨v, hv, rfl⟩
    rcases hx1' with ⟨u, rfl⟩
    rcases hx2' with ⟨v, hvA, hv⟩
    exact Finset.disjoint_left.mp hdisj
      (Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩)
      (Finset.mem_image.mpr ⟨v, hvA, hv⟩)
  · rw [dite_eq_right_of_eq_false (eq_false h)]
    right
    have himg : t.A.image (SimpleGraph.Embedding.refl : X.G ↪g X.G) = t.A := by
      ext v; simp
    have hcomp : (SimpleGraph.Embedding.refl : X.G ↪g X.G) ∘ t.a = t.a := rfl
    simpa [himg, hcomp] using h

private noncomputable def stabTaskEnc (X : CountableCFree C) : Encodable (StabTask C X.V) :=
  Encodable.ofCountable (StabTask C X.V)

/-- One step of `stabRound`, bundled with its connecting embedding and commutativity proof. -/
private noncomputable def stabRoundApply (X : CountableCFree C)
    (prev : Σ Y : CountableCFree C, X.G ↪g Y.G) (opt : Option (StabTask C X.V)) :
    Σ (nxt : Σ Y : CountableCFree C, X.G ↪g Y.G),
      { e : prev.1.G ↪g nxt.1.G // ∀ x : X.V, e (prev.2 x) = nxt.2 x } :=
  match opt with
  | none => ⟨prev, ⟨SimpleGraph.Embedding.refl, fun _ => rfl⟩⟩
  | some t =>
    letI := Classical.decEq prev.1.V
    let t' : StabTask C prev.1.V := ⟨t.σ, prev.2 ∘ t.a, t.A.image prev.2⟩
    let res := processTask prev.1 t'
    ⟨⟨res.1, res.2.comp prev.2⟩, ⟨res.2, fun _ => rfl⟩⟩

private noncomputable def stabRoundStage (X : CountableCFree C) :
    ℕ → Σ Y : CountableCFree C, X.G ↪g Y.G
  | 0 => ⟨X, SimpleGraph.Embedding.refl⟩
  | n + 1 => (stabRoundApply X (stabRoundStage X n) ((stabTaskEnc X).decode n)).1

private noncomputable def stabRoundChain (X : CountableCFree C) : GraphChain where
  V n := (stabRoundStage X n).1.V
  G n := (stabRoundStage X n).1.G
  emb n := (stabRoundApply X (stabRoundStage X n) ((stabTaskEnc X).decode n)).2.1

private lemma stabRoundChain_lift0 (X : CountableCFree C) (n : ℕ) (x : X.V) :
    (stabRoundChain X).lift (Nat.zero_le n) x = (stabRoundStage X n).2 x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hstep := GraphChain.lift_succ (stabRoundChain X) (Nat.zero_le n) x
    rw [hstep, ih]
    exact (stabRoundApply X (stabRoundStage X n) ((stabTaskEnc X).decode n)).2.2 x

/-- One full stabilization round processing all countably many tasks on `X`. -/
private noncomputable def stabRound (X : CountableCFree C) :
    Σ Y : CountableCFree C, X.G ↪g Y.G :=
  let ch := stabRoundChain X
  haveI : ∀ n, Countable (ch.V n) := fun n => (stabRoundStage X n).1.cnt
  ⟨⟨ch.LimitV, inferInstance, ch.limitGraph,
    ch.avoidsFin_limit fun n => (stabRoundStage X n).1.av⟩, ch.toLimit 0⟩

private lemma stabRound_decides (X : CountableCFree C) (t : StabTask C X.V) :
    let res := stabRound X
    letI := Classical.decEq res.1.V
    (∃ f : ↑(t.σ.L ∪ t.σ.S) → res.1.V,
        IsPExt res.1.G t.σ (res.2 ∘ t.a) f ∧ Disjoint (pExtEdge f) (t.A.image res.2)) ∨
    ¬ @CanBreak C res.1.V (Classical.decEq _) res.1.G
        ⟨t.σ, res.2 ∘ t.a, t.A.image res.2⟩ := by
  classical
  let ch := stabRoundChain X
  let k := (stabTaskEnc X).encode t
  have hdec : (stabTaskEnc X).decode k = some t := (stabTaskEnc X).encodek t
  let prev := stabRoundStage X k
  let t' : StabTask C prev.1.V := ⟨t.σ, prev.2 ∘ t.a, t.A.image prev.2⟩
  let resk := processTask prev.1 t'
  have hspec := processTask_spec prev.1 t'
  have hstep_eq : stabRoundStage X (k + 1) = ⟨resk.1, resk.2.comp prev.2⟩ := by
    change (stabRoundApply X prev ((stabTaskEnc X).decode k)).1 = ⟨resk.1, resk.2.comp prev.2⟩
    rw [hdec]
    rfl
  have hexEmb : ∃ embLim : resk.1.G ↪g ch.limitGraph,
      ∀ x : X.V, embLim (resk.2 (prev.2 x)) = ch.toLimit 0 x := by
    have hgen : ∀ (p : Σ Y : CountableCFree C, X.G ↪g Y.G)
        (toLim : p.1.G ↪g ch.limitGraph),
        (∀ x : X.V, toLim (p.2 x) = ch.toLimit 0 x) →
        p = ⟨resk.1, resk.2.comp prev.2⟩ →
        ∃ embLim : resk.1.G ↪g ch.limitGraph,
          ∀ x : X.V, embLim (resk.2 (prev.2 x)) = ch.toLimit 0 x := by
      rintro p toLim hcomm rfl
      exact ⟨toLim, hcomm⟩
    refine hgen (stabRoundStage X (k + 1)) (ch.toLimit (k + 1)) (fun x => ?_) hstep_eq
    have hl := stabRoundChain_lift0 X (k + 1) x
    have htl := ch.toLimit_comp_lift (Nat.zero_le (k + 1)) x
    exact (congrArg (ch.toLimit (k + 1)) hl.symm).trans htl
  rcases hexEmb with ⟨embLim, hemb_eq⟩
  change (∃ f : ↑(t.σ.L ∪ t.σ.S) → ch.LimitV,
        IsPExt ch.limitGraph t.σ (ch.toLimit 0 ∘ t.a) f ∧
        Disjoint (pExtEdge f) (t.A.image (ch.toLimit 0))) ∨
      ¬ @CanBreak C ch.LimitV (Classical.decEq _) ch.limitGraph
        ⟨t.σ, ch.toLimit 0 ∘ t.a, t.A.image (ch.toLimit 0)⟩
  rcases hspec with ⟨f, hf, hfdisj⟩ | hnobrk
  · left
    refine ⟨embLim ∘ f, ⟨embLim.injective.comp hf.1, fun u => ?_,
      fun x y hadj => embLim.map_adj_iff.mpr (hf.2.2 x y hadj)⟩, ?_⟩
    · simp only [Function.comp_apply, hf.2.1 u, t']
      exact hemb_eq (t.a u)
    · rw [Finset.disjoint_left]
      intro w hw1 hw2
      rcases Finset.mem_image.mp hw1 with ⟨u, _, rfl⟩
      rcases Finset.mem_image.mp hw2 with ⟨v, hvA, hv⟩
      have h1 : embLim (f ⟨u.1, Finset.mem_union_left t.σ.S u.2⟩) =
          embLim (resk.2 (prev.2 v)) := by
        rw [hemb_eq v]; exact hv.symm
      have h2 := embLim.injective h1
      have hm1 : f ⟨u.1, Finset.mem_union_left t.σ.S u.2⟩ ∈ pExtEdge f :=
        Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩
      have hm2 : resk.2 (prev.2 v) ∈ t'.A.image resk.2 :=
        Finset.mem_image.mpr ⟨prev.2 v, Finset.mem_image.mpr ⟨v, hvA, rfl⟩, rfl⟩
      exact Finset.disjoint_left.mp hfdisj hm1 (h2 ▸ hm2)
  · right
    intro hbrk
    apply hnobrk
    rcases hbrk with ⟨m, _, H, hExt, hAv, f, hf, hfdisj⟩
    let κ : resk.1.G ↪g H := hExt.emb.comp embLim
    have ha_eq : κ ∘ (resk.2 ∘ t'.a) = Sum.inl ∘ (ch.toLimit 0 ∘ t.a) := by
      funext u
      simp only [Function.comp_apply, κ, SimpleGraph.Embedding.comp, IsBoundedExt.emb, t']
      exact congrArg Sum.inl (hemb_eq (t.a u))
    have hA_eq : (t'.A.image resk.2).image κ = (t.A.image (ch.toLimit 0)).image Sum.inl := by
      ext w
      constructor
      · intro hw
        rcases Finset.mem_image.mp hw with ⟨y, hy, rfl⟩
        rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
        rcases Finset.mem_image.mp hz with ⟨v, hvA, rfl⟩
        refine Finset.mem_image.mpr ⟨ch.toLimit 0 v, Finset.mem_image.mpr ⟨v, hvA, rfl⟩, ?_⟩
        exact congrArg Sum.inl (hemb_eq v).symm
      · intro hw
        rcases Finset.mem_image.mp hw with ⟨y, hy, rfl⟩
        rcases Finset.mem_image.mp hy with ⟨v, hvA, rfl⟩
        refine Finset.mem_image.mpr ⟨resk.2 (prev.2 v),
          Finset.mem_image.mpr ⟨prev.2 v, Finset.mem_image.mpr ⟨v, hvA, rfl⟩, rfl⟩, ?_⟩
        exact congrArg Sum.inl (hemb_eq v)
    rw [← ha_eq] at hf
    rw [← hA_eq] at hfdisj
    exact exists_bounded_ext_breaking κ hAv ⟨f, hf, hfdisj⟩

private noncomputable def stabRounds (X₀ : CountableCFree C) : ℕ → CountableCFree C
  | 0 => X₀
  | r + 1 => (stabRound (stabRounds X₀ r)).1

/-- Every countable `C`-free graph strongly embeds into a countable stable `C`-free graph. -/
theorem exists_countable_stable_extension {V : Type} [Countable V] (G : SimpleGraph V)
    (hG : AvoidsFin C G) :
    ∃ (W : Type) (_ : Countable W) (H : SimpleGraph W),
      AvoidsFin C H ∧ @IsStable C W (Classical.decEq _) H ∧ Nonempty (G ↪g H) := by
  classical
  let X₀ : CountableCFree C := ⟨V, inferInstance, G, hG⟩
  let ch : GraphChain :=
    { V := fun r => (stabRounds X₀ r).V
      G := fun r => (stabRounds X₀ r).G
      emb := fun r => (stabRound (stabRounds X₀ r)).2 }
  have : ∀ r, Countable (ch.V r) := fun r => (stabRounds X₀ r).cnt
  have havLim : AvoidsFin C ch.limitGraph := ch.avoidsFin_limit fun r => (stabRounds X₀ r).av
  refine ⟨ch.LimitV, inferInstance, ch.limitGraph, havLim, ?_, ⟨ch.toLimit 0⟩⟩
  intro σ a ha m hm H hExt hAv A hA
  refine ⟨?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro x hxA hxR
    rcases Finset.mem_image.mp hxA with ⟨v, hvA, rfl⟩
    rcases Finset.mem_image.mp hxR with ⟨u, _, hu⟩
    have hdisj := ((mem_rowTable_iff ch.limitGraph σ a A).mp hA).2.1.1
    exact Finset.disjoint_left.mp hdisj hvA
      (Finset.mem_image.mpr ⟨u, Finset.mem_univ _, Sum.inl_injective hu⟩)
  · intro e he
    by_contra hmiss
    rcases he with ⟨f, hf, rfl⟩
    have hdisj : Disjoint (pExtEdge f) (A.image Sum.inl) := by
      rw [Finset.disjoint_iff_inter_eq_empty]
      by_contra hne
      obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      rw [Finset.mem_inter] at hx
      exact hmiss ⟨x, Finset.mem_inter.mpr ⟨hx.2, hx.1⟩⟩
    obtain ⟨r, hr⟩ := ch.exists_stage_of_finset (rootImg a ∪ A)
    have ha_pre : ∀ u : σ.S, ∃ v : ch.V r, ch.toLimit r v = a u := fun u =>
      hr (a u) (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩))
    choose a₀ ha₀ using ha_pre
    have hA_pre : ∀ x ∈ A, ∃ v : ch.V r, ch.toLimit r v = x := fun x hx =>
      hr x (Finset.mem_union_right _ hx)
    let A₀ : Finset (ch.V r) := A.attach.image fun x => (hA_pre x.1 x.2).choose
    have hA₀_img : A₀.image (ch.toLimit r) = A := by
      ext x
      simp only [A₀, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        rw [(hA_pre y hy).choose_spec]; exact hy
      · intro hx
        exact ⟨(hA_pre x hx).choose, ⟨x, hx, rfl⟩, (hA_pre x hx).choose_spec⟩
    let t : StabTask C (stabRounds X₀ r).V := ⟨σ, a₀, A₀⟩
    rcases stabRound_decides (stabRounds X₀ r) t with ⟨f₁, hf₁, hf₁disj⟩ | hnobrk
    · have he_lim : (pExtEdge f₁).image (ch.toLimit (r + 1)) ∈ hyperedges ch.limitGraph σ a := by
        have h1 : (pExtEdge f₁).image (ch.toLimit (r + 1)) ∈
            hyperedges ch.limitGraph σ ((ch.toLimit (r + 1)) ∘ (stabRound (stabRounds X₀ r)).2 ∘ a₀) :=
          hyperedge_map_embedding (ch.toLimit (r + 1)) ⟨f₁, hf₁, rfl⟩
        have hcomp : (ch.toLimit (r + 1)) ∘ (stabRound (stabRounds X₀ r)).2 ∘ a₀ = a := by
          funext u
          simp only [Function.comp_apply]
          exact (ch.toLimit_comp_emb r (a₀ u)).trans (ha₀ u)
        rwa [hcomp] at h1
      have htr := ((mem_rowTable_iff ch.limitGraph σ a A).mp hA).2.1
      obtain ⟨w, hw⟩ := htr.2 _ he_lim
      rw [Finset.mem_inter] at hw
      rcases Finset.mem_image.mp hw.2 with ⟨y, hy1, rfl⟩
      rw [← hA₀_img] at hw
      rcases Finset.mem_image.mp hw.1 with ⟨v, hvA₀, hv⟩
      rw [← ch.toLimit_comp_emb r v] at hv
      have hyeq := (ch.toLimit (r + 1)).injective hv
      exact Finset.disjoint_left.mp hf₁disj hy1
        (hyeq ▸ Finset.mem_image.mpr ⟨v, hvA₀, rfl⟩)
    · apply hnobrk
      let κ : (stabRounds X₀ (r + 1)).G ↪g H := hExt.emb.comp (ch.toLimit (r + 1))
      have ha_eq : κ ∘ ((stabRound (stabRounds X₀ r)).2 ∘ a₀) = Sum.inl ∘ a := by
        funext u
        simp only [Function.comp_apply, κ, SimpleGraph.Embedding.comp, IsBoundedExt.emb]
        exact congrArg Sum.inl ((ch.toLimit_comp_emb r (a₀ u)).trans (ha₀ u))
      have hA_eq : (A₀.image (stabRound (stabRounds X₀ r)).2).image κ = A.image Sum.inl := by
        ext w
        constructor
        · intro hw
          rcases Finset.mem_image.mp hw with ⟨y, hy, rfl⟩
          rcases Finset.mem_image.mp hy with ⟨v, hvA₀, rfl⟩
          refine Finset.mem_image.mpr ⟨ch.toLimit r v, ?_, ?_⟩
          · rw [← hA₀_img]; exact Finset.mem_image.mpr ⟨v, hvA₀, rfl⟩
          · exact congrArg Sum.inl (ch.toLimit_comp_emb r v).symm
        · intro hw
          rcases Finset.mem_image.mp hw with ⟨x, hxA, rfl⟩
          rw [← hA₀_img] at hxA
          rcases Finset.mem_image.mp hxA with ⟨v, hvA₀, rfl⟩
          refine Finset.mem_image.mpr ⟨(stabRound (stabRounds X₀ r)).2 v,
            Finset.mem_image.mpr ⟨v, hvA₀, rfl⟩, ?_⟩
          exact congrArg Sum.inl (ch.toLimit_comp_emb r v)
      rw [← ha_eq] at hf
      rw [← hA_eq] at hdisj
      exact exists_bounded_ext_breaking κ hAv ⟨f, hf, hdisj⟩

/-! ### Lemma 2.2: Pinning a Row in a Stable Graph -/

/-- Explicit vertex bound `b(C) = k*h + h*(2k + k * ∑_{i=0}^k (k^2)^i)` from Lemma 2.2. -/
def bBound (C : List FinGraph) : ℕ :=
  let k := maxVerts C
  let h := hBound C
  k * h + h * (2 * k + k * ∑ i ∈ Finset.range (k + 1), (k ^ 2) ^ i)

private lemma geom_sq_step (k fuel : ℕ) :
    k + k ^ 2 * (k * ∑ i ∈ Finset.range (fuel + 1), (k ^ 2) ^ i) =
      k * ∑ i ∈ Finset.range (fuel + 2), (k ^ 2) ^ i := by
  have h1 : 1 + k ^ 2 * (∑ i ∈ Finset.range (fuel + 1), (k ^ 2) ^ i) =
      ∑ i ∈ Finset.range (fuel + 2), (k ^ 2) ^ i := by
    induction fuel with
    | zero => simp [Finset.sum_range_succ]
    | succ f ih =>
      rw [Finset.sum_range_succ, Nat.mul_add, ← Nat.add_assoc, ih]
      rw [Finset.sum_range_succ (n := f + 2)]
      congr 1
      ring
  calc k + k ^ 2 * (k * ∑ i ∈ Finset.range (fuel + 1), (k ^ 2) ^ i)
      = k * (1 + k ^ 2 * ∑ i ∈ Finset.range (fuel + 1), (k ^ 2) ^ i) := by ring
    _ = k * ∑ i ∈ Finset.range (fuel + 2), (k ^ 2) ^ i := by rw [h1]

/-- Minimal extension of `H` adding fresh vertices `σ.L \ L₀` with only the edges of `σ.graph`
incident to `σ.L \ L₀` (using `φ` on `L₀ ∪ σ.S`). -/
private def minPExtGraph {V : Type*} (H : SimpleGraph V) (σ : Split C)
    (L₀ : Finset (Fin σ.graph.n)) (φ : Fin σ.graph.n → V) :
    SimpleGraph (V ⊕ ↑(σ.L \ L₀)) where
  Adj x y := match x, y with
    | Sum.inl v₁, Sum.inl v₂ => H.Adj v₁ v₂
    | Sum.inr u₁, Sum.inr u₂ => σ.graph.toSimpleGraph.Adj u₁.1 u₂.1
    | Sum.inl v, Sum.inr u =>
        ∃ z ∈ L₀ ∪ σ.S, φ z = v ∧ σ.graph.toSimpleGraph.Adj z u.1
    | Sum.inr u, Sum.inl v =>
        ∃ z ∈ L₀ ∪ σ.S, φ z = v ∧ σ.graph.toSimpleGraph.Adj u.1 z
  symm := ⟨fun x y h => by
    rcases x with v₁ | u₁ <;> rcases y with v₂ | u₂
    · exact H.adj_symm h
    · rcases h with ⟨z, hz, rfl, hadj⟩
      exact ⟨z, hz, rfl, σ.graph.toSimpleGraph.adj_symm hadj⟩
    · rcases h with ⟨z, hz, rfl, hadj⟩
      exact ⟨z, hz, rfl, σ.graph.toSimpleGraph.adj_symm hadj⟩
    · exact σ.graph.toSimpleGraph.adj_symm h⟩
  loopless := ⟨fun x h => by
    rcases x with v | u
    · exact H.loopless.irrefl v h
    · exact σ.graph.toSimpleGraph.loopless.irrefl u.1 h⟩

private lemma exists_copy_of_not_avoidsFin {W : Type*} {G : SimpleGraph W}
    (h : ¬ AvoidsFin C G) :
    ∃ F' ∈ C, Nonempty (F'.toSimpleGraph.Copy G) := by
  by_contra hno
  apply h
  intro F hF hcopy
  exact hno ⟨F, hF, hcopy⟩

/-- Recursive blocking set for a single transversal `A ∈ rowTable H σ a` in a stable graph `H`. -/
private noncomputable def blockWitnessRec {V : Type*} [DecidableEq V]
    (H : SimpleGraph V) (σ : Split C) (a : σ.S → V) (A : Finset V) :
    ℕ → Finset (Fin σ.graph.n) → (Fin σ.graph.n → V) → Finset V
  | 0, _, _ => ∅
  | fuel' + 1, L₀, φ =>
    @dite _ (∃ x ∈ L₀ ∪ σ.S, ∃ y ∈ L₀ ∪ σ.S,
        σ.graph.toSimpleGraph.Adj x y ∧ ¬ H.Adj (φ x) (φ y)) (Classical.propDecidable _)
      (fun _ => ∅)
      (fun _ =>
        @dite _ ((σ.L \ L₀) = ∅) (Classical.propDecidable _)
          (fun _ => ∅)
          (fun _ =>
            @dite _ (¬ AvoidsFin C (minPExtGraph H σ L₀ φ)) (Classical.propDecidable _)
              (fun hfail =>
                have hex := exists_copy_of_not_avoidsFin hfail
                let F' := hex.choose
                let g := Classical.choice hex.choose_spec.2
                let U_node : Finset V := Finset.univ.biUnion fun z : Fin F'.n =>
                  match g z with
                  | Sum.inl v => {v}
                  | Sum.inr _ => ∅
                let forb : Finset V := rootImg a ∪ A ∪ L₀.image φ
                let pairs : Finset (Fin σ.graph.n × V) := (σ.L \ L₀) ×ˢ (U_node \ forb)
                U_node ∪ pairs.biUnion fun p =>
                  blockWitnessRec H σ a A fuel' (insert p.1 L₀) (Function.update φ p.1 p.2))
              (fun _ => ∅)))

private lemma blockWitnessRec_card {V : Type*} [DecidableEq V]
    (H : SimpleGraph V) (σ : Split C) (a : σ.S → V) (A : Finset V) :
    ∀ (fuel : ℕ) (L₀ : Finset (Fin σ.graph.n)) (φ : Fin σ.graph.n → V),
      (blockWitnessRec H σ a A fuel L₀ φ).card ≤
        maxVerts C * ∑ i ∈ Finset.range (fuel + 1), (maxVerts C ^ 2) ^ i := by
  intro fuel
  induction fuel with
  | zero =>
    intro L₀ φ
    simp [blockWitnessRec]
  | succ fuel' ih =>
    intro L₀ φ
    conv_lhs => unfold blockWitnessRec
    by_cases h1 : ∃ x ∈ L₀ ∪ σ.S, ∃ y ∈ L₀ ∪ σ.S,
        σ.graph.toSimpleGraph.Adj x y ∧ ¬ H.Adj (φ x) (φ y)
    · rw [dite_eq_left_of_eq_true (eq_true h1)]; exact Nat.zero_le _
    · rw [dite_eq_right_of_eq_false (eq_false h1)]
      by_cases h2 : (σ.L \ L₀) = ∅
      · rw [dite_eq_left_of_eq_true (eq_true h2)]; exact Nat.zero_le _
      · rw [dite_eq_right_of_eq_false (eq_false h2)]
        by_cases hfail : ¬ AvoidsFin C (minPExtGraph H σ L₀ φ)
        · rw [dite_eq_left_of_eq_true (eq_true hfail)]
          dsimp only
          set k := maxVerts C
          have hex := exists_copy_of_not_avoidsFin hfail
          let F' := hex.choose
          have hF'C : F' ∈ C := hex.choose_spec.1
          have hF'le : F'.n ≤ k := le_maxVerts hF'C
          let g := Classical.choice hex.choose_spec.2
          let gCell : Fin F'.n → Finset V := fun z =>
            match g z with
            | Sum.inl v => {v}
            | Sum.inr _ => ∅
          let U_node : Finset V := Finset.univ.biUnion gCell
          have hUcard : U_node.card ≤ k := by
            calc U_node.card ≤ ∑ z : Fin F'.n, (gCell z).card :=
                  Finset.card_biUnion_le (s := Finset.univ) (t := gCell)
              _ ≤ ∑ _z : Fin F'.n, 1 := Finset.sum_le_sum fun z _ => by
                  dsimp only [gCell]; cases g z <;> simp
              _ = F'.n := by simp
              _ ≤ k := hF'le
          let forb : Finset V := rootImg a ∪ A ∪ L₀.image φ
          let pairs : Finset (Fin σ.graph.n × V) := (σ.L \ L₀) ×ˢ (U_node \ forb)
          have hpairs_card : pairs.card ≤ k ^ 2 := by
            rw [Finset.card_product]
            have hLle : (σ.L \ L₀).card ≤ k := le_trans (Finset.card_le_card Finset.sdiff_subset) σ.L_card_le
            have hUle : (U_node \ forb).card ≤ k := le_trans (Finset.card_le_card Finset.sdiff_subset) hUcard
            calc (σ.L \ L₀).card * (U_node \ forb).card ≤ k * k := Nat.mul_le_mul hLle hUle
              _ = k ^ 2 := (sq k).symm
          let fRec : Fin σ.graph.n × V → Finset V :=
            fun p => blockWitnessRec H σ a A fuel' (insert p.1 L₀) (Function.update φ p.1 p.2)
          change (U_node ∪ pairs.biUnion fRec).card ≤ k * ∑ i ∈ Finset.range (fuel' + 2), (k ^ 2) ^ i
          calc (U_node ∪ pairs.biUnion fRec).card
              ≤ U_node.card + (pairs.biUnion fRec).card := Finset.card_union_le _ _
            _ ≤ k + ∑ p ∈ pairs, (fRec p).card :=
                Nat.add_le_add hUcard (Finset.card_biUnion_le (s := pairs) (t := fRec))
            _ ≤ k + ∑ _p ∈ pairs, k * ∑ i ∈ Finset.range (fuel' + 1), (k ^ 2) ^ i :=
                Nat.add_le_add_left (Finset.sum_le_sum fun p _ =>
                  ih (insert p.1 L₀) (Function.update φ p.1 p.2)) k
            _ = k + pairs.card * (k * ∑ i ∈ Finset.range (fuel' + 1), (k ^ 2) ^ i) := by
                simp [Finset.sum_const, smul_eq_mul]
            _ ≤ k + k ^ 2 * (k * ∑ i ∈ Finset.range (fuel' + 1), (k ^ 2) ^ i) :=
                Nat.add_le_add_left (Nat.mul_le_mul_right _ hpairs_card) k
            _ = k * ∑ i ∈ Finset.range (fuel' + 2), (k ^ 2) ^ i := geom_sq_step k fuel'
        · rw [dite_eq_right_of_eq_false (eq_false hfail)]; exact Nat.zero_le _

/-- Blocking invariant of `blockWitnessRec`: in any `C`-free strong extension of any induced
subgraph of `H` containing `rootImg a ∪ A ∪ L₀.image φ ∪ blockWitnessRec`, no `P`-extension
can extend `a` and `φ|_{L₀}` while avoiding `A`. -/
private lemma blockWitnessRec_blocks {V : Type*} [DecidableEq V]
    {H : SimpleGraph V} (hStab : IsStable C H)
    {σ : Split C} {a : σ.S → V} (ha : IsRootMap H σ a)
    {A : Finset V} (hA : A ∈ rowTable H σ a) :
    ∀ (fuel : ℕ) (L₀ : Finset (Fin σ.graph.n)) (φ : Fin σ.graph.n → V)
      (hL₀ : L₀ ⊆ σ.L),
      (σ.L \ L₀).card ≤ fuel →
      (∀ u : σ.S, φ u.1 = a u) →
      Set.InjOn φ (L₀ ∪ σ.S : Finset _) →
      Disjoint (L₀.image φ) (rootImg a ∪ A) →
      ∀ (S_sub : Set V)
        (hsub : ↑(rootImg a ∪ A ∪ L₀.image φ ∪ blockWitnessRec H σ a A fuel L₀ φ) ⊆ S_sub)
        (U : Type*) [DecidableEq U] (K : SimpleGraph U) (κ : H.induce S_sub ↪g K),
        AvoidsFin C K →
        ∀ f : ↑(σ.L ∪ σ.S) → U,
          IsPExt K σ (fun u => κ ⟨a u, hsub (by simp [rootImg])⟩) f →
          (∀ (u : Fin σ.graph.n) (hu : u ∈ L₀), f ⟨u, Finset.mem_union_left σ.S (hL₀ hu)⟩ =
            κ ⟨φ u, hsub (by
              simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe]
              left; right; exact Finset.mem_image_of_mem φ hu)⟩) →
          ¬ Disjoint (pExtEdge f)
              (A.attach.image fun x => κ ⟨x.1, hsub (by
                simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe]
                left; left; right; exact x.2)⟩) := by
  intro fuel
  induction fuel with
  | zero =>
    intro L₀ φ hL₀ hcard hφS hφinj hφdisj S_sub hsub U _ K κ hKav f hf hfL₀ hfdisj
    have hsdiff : σ.L \ L₀ = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    have hLeq : L₀ = σ.L := Finset.Subset.antisymm hL₀ (Finset.sdiff_eq_empty_iff_subset.mp hsdiff)
    have hPextH : IsPExt H σ a (fun x => φ x.1) := by
      refine ⟨fun x y hxy => Subtype.ext (hφinj (Finset.mem_coe.mpr (hLeq.symm ▸ x.2))
        (Finset.mem_coe.mpr (hLeq.symm ▸ y.2)) hxy), fun u => hφS u, fun x y hadj => ?_⟩
      have hfx : f x = κ ⟨φ x.1, by
          apply hsub
          simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe]
          rcases Finset.mem_union.mp x.2 with hxL | hxS
          · left; right; exact Finset.mem_image_of_mem φ (hLeq.symm ▸ hxL)
          · left; left; left; rw [hφS ⟨x.1, hxS⟩]
            exact Finset.mem_image.mpr ⟨⟨x.1, hxS⟩, Finset.mem_univ _, rfl⟩⟩ := by
        rcases Finset.mem_union.mp x.2 with hxL | hxS
        · exact hfL₀ x.1 (hLeq.symm ▸ hxL)
        · have h1 := hf.2.1 ⟨x.1, hxS⟩
          exact h1.trans (congrArg κ (Subtype.ext (hφS ⟨x.1, hxS⟩).symm))
      have hfy : f y = κ ⟨φ y.1, by
          apply hsub
          simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe]
          rcases Finset.mem_union.mp y.2 with hyL | hyS
          · left; right; exact Finset.mem_image_of_mem φ (hLeq.symm ▸ hyL)
          · left; left; left; rw [hφS ⟨y.1, hyS⟩]
            exact Finset.mem_image.mpr ⟨⟨y.1, hyS⟩, Finset.mem_univ _, rfl⟩⟩ := by
        rcases Finset.mem_union.mp y.2 with hyL | hyS
        · exact hfL₀ y.1 (hLeq.symm ▸ hyL)
        · have h1 := hf.2.1 ⟨y.1, hyS⟩
          exact h1.trans (congrArg κ (Subtype.ext (hφS ⟨y.1, hyS⟩).symm))
      have hKadj : K.Adj (f x) (f y) := hf.2.2 x y hadj
      rw [hfx, hfy, κ.map_adj_iff] at hKadj
      exact hKadj
    have htr := ((mem_rowTable_iff H σ a A).mp hA).2.1
    obtain ⟨v, hv⟩ := htr.2 (pExtEdge (fun x : ↑(σ.L ∪ σ.S) => φ x.1)) ⟨_, hPextH, rfl⟩
    rw [Finset.mem_inter] at hv
    rcases Finset.mem_image.mp hv.2 with ⟨u, _, rfl⟩
    exact Finset.disjoint_left.mp hφdisj
      (Finset.mem_image_of_mem φ (hLeq.symm ▸ u.2))
      (Finset.mem_union_right _ hv.1)
  | succ fuel' ih =>
    intro L₀ φ hL₀ hcard hφS hφinj hφdisj S_sub hsub U _ K κ hKav f hf hfL₀ hfdisj
    by_cases hmiss : ∃ x ∈ L₀ ∪ σ.S, ∃ y ∈ L₀ ∪ σ.S,
        σ.graph.toSimpleGraph.Adj x y ∧ ¬ H.Adj (φ x) (φ y)
    · rcases hmiss with ⟨x, hx, y, hy, hadj, hnadj⟩
      have hxLS : x ∈ σ.L ∪ σ.S := Finset.union_subset_union_left hL₀ hx
      have hyLS : y ∈ σ.L ∪ σ.S := Finset.union_subset_union_left hL₀ hy
      have hfx : f ⟨x, hxLS⟩ = κ ⟨φ x, by
          apply hsub; simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe]
          rcases Finset.mem_union.mp hx with hxL | hxS
          · left; right; exact Finset.mem_image_of_mem φ hxL
          · left; left; left; rw [hφS ⟨x, hxS⟩]
            exact Finset.mem_image.mpr ⟨⟨x, hxS⟩, Finset.mem_univ _, rfl⟩⟩ := by
        rcases Finset.mem_union.mp hx with hxL | hxS
        · exact hfL₀ x hxL
        · exact (hf.2.1 ⟨x, hxS⟩).trans (congrArg κ (Subtype.ext (hφS ⟨x, hxS⟩).symm))
      have hfy : f ⟨y, hyLS⟩ = κ ⟨φ y, by
          apply hsub; simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe]
          rcases Finset.mem_union.mp hy with hyL | hyS
          · left; right; exact Finset.mem_image_of_mem φ hyL
          · left; left; left; rw [hφS ⟨y, hyS⟩]
            exact Finset.mem_image.mpr ⟨⟨y, hyS⟩, Finset.mem_univ _, rfl⟩⟩ := by
        rcases Finset.mem_union.mp hy with hyL | hyS
        · exact hfL₀ y hyL
        · exact (hf.2.1 ⟨y, hyS⟩).trans (congrArg κ (Subtype.ext (hφS ⟨y, hyS⟩).symm))
      have hKadj := hf.2.2 ⟨x, hxLS⟩ ⟨y, hyLS⟩ hadj
      rw [hfx, hfy, κ.map_adj_iff] at hKadj
      exact hnadj hKadj
    · by_cases hemp : σ.L \ L₀ = ∅
      · have hLeq : L₀ = σ.L := Finset.Subset.antisymm hL₀ (Finset.sdiff_eq_empty_iff_subset.mp hemp)
        have hPextH : IsPExt H σ a (fun x => φ x.1) := by
          refine ⟨fun x y hxy => Subtype.ext (hφinj (Finset.mem_coe.mpr (hLeq.symm ▸ x.2))
            (Finset.mem_coe.mpr (hLeq.symm ▸ y.2)) hxy), fun u => hφS u, fun x y hadj => ?_⟩
          by_contra hnadj
          exact hmiss ⟨x.1, hLeq.symm ▸ x.2, y.1, hLeq.symm ▸ y.2, hadj, hnadj⟩
        have htr := ((mem_rowTable_iff H σ a A).mp hA).2.1
        obtain ⟨v, hv⟩ := htr.2 (pExtEdge (fun x : ↑(σ.L ∪ σ.S) => φ x.1)) ⟨_, hPextH, rfl⟩
        rw [Finset.mem_inter] at hv
        rcases Finset.mem_image.mp hv.2 with ⟨u, _, rfl⟩
        exact Finset.disjoint_left.mp hφdisj
          (Finset.mem_image_of_mem φ (hLeq.symm ▸ u.2))
          (Finset.mem_union_right _ hv.1)
      · have hfail : ¬ AvoidsFin C (minPExtGraph H σ L₀ φ) := by
          intro havExt
          let eNew : Fin (σ.L \ L₀).card ≃ ↑(σ.L \ L₀) :=
            (Fintype.equivFinOfCardEq (Fintype.card_coe (σ.L \ L₀))).symm
          let ψ : V ⊕ Fin (σ.L \ L₀).card ≃ V ⊕ ↑(σ.L \ L₀) := Equiv.sumCongr (Equiv.refl V) eNew
          let H' : SimpleGraph (V ⊕ Fin (σ.L \ L₀).card) := (minPExtGraph H σ L₀ φ).comap ψ
          have hIso : H' ≃g minPExtGraph H σ L₀ φ :=
            { toEquiv := ψ, map_rel_iff' := Iff.rfl }
          have hExtH : IsBoundedExt H (σ.L \ L₀).card H' := fun u v => Iff.rfl
          have hAvH' : AvoidsFin C H' := avoidsFin_of_embedding hIso.toEmbedding havExt
          have hcardL : (σ.L \ L₀).card ≤ maxVerts C :=
            le_trans (Finset.card_le_card Finset.sdiff_subset) σ.L_card_le
          let fExt : ↑(σ.L ∪ σ.S) → V ⊕ ↑(σ.L \ L₀) := fun x =>
            if hx : x.1 ∈ L₀ ∪ σ.S then Sum.inl (φ x.1)
            else Sum.inr ⟨x.1, Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp x.2).resolve_right
              (fun hS => hx (Finset.mem_union_right _ hS)), fun hL => hx (Finset.mem_union_left _ hL)⟩⟩
          let f' : ↑(σ.L ∪ σ.S) → V ⊕ Fin (σ.L \ L₀).card := fun x => ψ.symm (fExt x)
          have hfExt_inj : Function.Injective fExt := by
            intro x y hxy
            dsimp only [fExt] at hxy
            by_cases hx : x.1 ∈ L₀ ∪ σ.S <;> by_cases hy : y.1 ∈ L₀ ∪ σ.S
            · rw [dite_eq_left_of_eq_true (eq_true hx), dite_eq_left_of_eq_true (eq_true hy)] at hxy
              exact Subtype.ext (hφinj hx hy (Sum.inl.inj hxy))
            · rw [dite_eq_left_of_eq_true (eq_true hx), dite_eq_right_of_eq_false (eq_false hy)] at hxy
              exact False.elim (Sum.inl_ne_inr hxy)
            · rw [dite_eq_right_of_eq_false (eq_false hx), dite_eq_left_of_eq_true (eq_true hy)] at hxy
              exact False.elim (Sum.inr_ne_inl hxy)
            · rw [dite_eq_right_of_eq_false (eq_false hx), dite_eq_right_of_eq_false (eq_false hy)] at hxy
              have hinr := Sum.inr.inj hxy
              have hval : x.1 = y.1 := congrArg (Subtype.val : ↑(σ.L \ L₀) → Fin σ.graph.n) hinr
              exact Subtype.ext hval
          have hf'_ext : IsPExt H' σ (Sum.inl ∘ a) f' := by
            refine ⟨ψ.symm.injective.comp hfExt_inj, fun u => ?_, fun x y hadj => ?_⟩
            · apply ψ.injective
              simp only [f', Equiv.apply_symm_apply, fExt,
                dite_eq_left_of_eq_true (eq_true (Finset.mem_union_right L₀ u.2)), hφS u]
              rfl
            · have hgoal : (minPExtGraph H σ L₀ φ).Adj (fExt x) (fExt y) := by
                dsimp only [fExt]
                by_cases hx : x.1 ∈ L₀ ∪ σ.S <;> by_cases hy : y.1 ∈ L₀ ∪ σ.S
                · rw [dite_eq_left_of_eq_true (eq_true hx), dite_eq_left_of_eq_true (eq_true hy)]
                  by_contra hnadj
                  exact hmiss ⟨x.1, hx, y.1, hy, hadj, hnadj⟩
                · rw [dite_eq_left_of_eq_true (eq_true hx), dite_eq_right_of_eq_false (eq_false hy)]
                  exact ⟨x.1, hx, rfl, hadj⟩
                · rw [dite_eq_right_of_eq_false (eq_false hx), dite_eq_left_of_eq_true (eq_true hy)]
                  exact ⟨y.1, hy, rfl, hadj⟩
                · rw [dite_eq_right_of_eq_false (eq_false hx), dite_eq_right_of_eq_false (eq_false hy)]
                  exact hadj
              simpa [H', f'] using hgoal
          have htr := hStab σ a ha (σ.L \ L₀).card hcardL H' hExtH hAvH' A hA
          obtain ⟨w, hw⟩ := htr.2 (pExtEdge f') ⟨f', hf'_ext, rfl⟩
          rw [Finset.mem_inter] at hw
          rcases Finset.mem_image.mp hw.1 with ⟨v, hvA, rfl⟩
          rcases Finset.mem_image.mp hw.2 with ⟨u, _, hu⟩
          have hu' : fExt ⟨u.1, Finset.mem_union_left σ.S u.2⟩ = Sum.inl v := by
            have := congrArg ψ hu
            simpa [f', ψ] using this
          dsimp only [fExt] at hu'
          split_ifs at hu' with hu0
          · have huL₀ : u.1 ∈ L₀ := (Finset.mem_union.mp hu0).resolve_right
              (fun hS => Finset.disjoint_left.mp σ.disj_LS u.2 hS)
            have hφu : φ u.1 = v := Sum.inl.inj hu'
            exact Finset.disjoint_left.mp hφdisj
              (hφu ▸ Finset.mem_image_of_mem φ huL₀) (Finset.mem_union_right _ hvA)
        have hex := exists_copy_of_not_avoidsFin hfail
        let F' := hex.choose
        have hF'C : F' ∈ C := hex.choose_spec.1
        let g := Classical.choice hex.choose_spec.2
        let U_node : Finset V := Finset.univ.biUnion fun z : Fin F'.n =>
          match g z with | Sum.inl v => {v} | Sum.inr _ => ∅
        let forb : Finset V := rootImg a ∪ A ∪ L₀.image φ
        let pairs : Finset (Fin σ.graph.n × V) := (σ.L \ L₀) ×ˢ (U_node \ forb)
        have hblock_eq : blockWitnessRec H σ a A (fuel' + 1) L₀ φ =
            U_node ∪ pairs.biUnion fun p =>
              blockWitnessRec H σ a A fuel' (insert p.1 L₀) (Function.update φ p.1 p.2) := by
          conv_lhs => unfold blockWitnessRec
          rw [dite_eq_right_of_eq_false (eq_false hmiss),
              dite_eq_right_of_eq_false (eq_false hemp),
              dite_eq_left_of_eq_true (eq_true hfail)]
        have hU_sub : ↑U_node ⊆ S_sub := by
          intro v hv
          apply hsub
          rw [hblock_eq]
          simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe]
          right; left; exact hv
        have hgz_mem : ∀ (z : Fin F'.n) (v : V), g z = Sum.inl v → v ∈ U_node := by
          intro z v hgv
          refine Finset.mem_biUnion.mpr ⟨z, Finset.mem_univ _, ?_⟩
          rw [hgv]; exact Finset.mem_singleton_self v
        let hmapAux (z : Fin F'.n) : ∀ (w : V ⊕ ↑(σ.L \ L₀)), g z = w → U
          | Sum.inl v, hg => κ ⟨v, hU_sub (hgz_mem z v hg)⟩
          | Sum.inr u, _ => f ⟨u.1, Finset.mem_union_left σ.S (Finset.mem_sdiff.mp u.2).1⟩
        let hmap : Fin F'.n → U := fun z => hmapAux z (g z) rfl
        have hmap_inl : ∀ (z : Fin F'.n) (v : V) (hg : g z = Sum.inl v),
            hmap z = κ ⟨v, hU_sub (hgz_mem z v hg)⟩ := by
          intro z v hg
          dsimp only [hmap]
          have hgen : ∀ (w : V ⊕ ↑(σ.L \ L₀)) (hw : g z = w) (heq : w = Sum.inl v),
              hmapAux z w hw = κ ⟨v, hU_sub (hgz_mem z v (hw.trans heq))⟩ := by
            rintro w hw rfl; rfl
          exact hgen (g z) rfl hg
        have hmap_inr : ∀ (z : Fin F'.n) (u : ↑(σ.L \ L₀)), g z = Sum.inr u →
            hmap z = f ⟨u.1, Finset.mem_union_left σ.S (Finset.mem_sdiff.mp u.2).1⟩ := by
          intro z u hg
          dsimp only [hmap]
          have hgen : ∀ (w : V ⊕ ↑(σ.L \ L₀)) (hw : g z = w) (heq : w = Sum.inr u),
              hmapAux z w hw = f ⟨u.1, Finset.mem_union_left σ.S (Finset.mem_sdiff.mp u.2).1⟩ := by
            rintro w hw rfl; rfl
          exact hgen (g z) rfl hg
        have hmap_hom : ∀ z₁ z₂ : Fin F'.n, F'.toSimpleGraph.Adj z₁ z₂ →
            K.Adj (hmap z₁) (hmap z₂) := by
          intro z₁ z₂ hadj
          have hadjExt : (minPExtGraph H σ L₀ φ).Adj (g z₁) (g z₂) := g.toHom.map_rel hadj
          cases hg1 : g z₁ with
          | inl v₁ =>
            cases hg2 : g z₂ with
            | inl v₂ =>
              rw [hmap_inl z₁ v₁ hg1, hmap_inl z₂ v₂ hg2]
              rw [hg1, hg2] at hadjExt
              exact κ.map_adj_iff.mpr hadjExt
            | inr u₂ =>
              rw [hmap_inl z₁ v₁ hg1, hmap_inr z₂ u₂ hg2]
              rw [hg1, hg2] at hadjExt
              rcases hadjExt with ⟨x, hx, rfl, hadjP⟩
              have hxLS : x ∈ σ.L ∪ σ.S := Finset.union_subset_union_left hL₀ hx
              have hfx : f ⟨x, hxLS⟩ = κ ⟨φ x, hU_sub (hgz_mem z₁ (φ x) hg1)⟩ := by
                rcases Finset.mem_union.mp hx with hxL | hxS
                · exact hfL₀ x hxL
                · exact (hf.2.1 ⟨x, hxS⟩).trans (congrArg κ (Subtype.ext (hφS ⟨x, hxS⟩).symm))
              rw [← hfx]
              exact hf.2.2 ⟨x, hxLS⟩
                ⟨u₂.1, Finset.mem_union_left σ.S (Finset.mem_sdiff.mp u₂.2).1⟩ hadjP
          | inr u₁ =>
            cases hg2 : g z₂ with
            | inl v₂ =>
              rw [hmap_inr z₁ u₁ hg1, hmap_inl z₂ v₂ hg2]
              rw [hg1, hg2] at hadjExt
              rcases hadjExt with ⟨x, hx, rfl, hadjP⟩
              have hxLS : x ∈ σ.L ∪ σ.S := Finset.union_subset_union_left hL₀ hx
              have hfx : f ⟨x, hxLS⟩ = κ ⟨φ x, hU_sub (hgz_mem z₂ (φ x) hg2)⟩ := by
                rcases Finset.mem_union.mp hx with hxL | hxS
                · exact hfL₀ x hxL
                · exact (hf.2.1 ⟨x, hxS⟩).trans (congrArg κ (Subtype.ext (hφS ⟨x, hxS⟩).symm))
              rw [← hfx]
              exact hf.2.2 ⟨u₁.1, Finset.mem_union_left σ.S (Finset.mem_sdiff.mp u₁.2).1⟩
                ⟨x, hxLS⟩ hadjP
            | inr u₂ =>
              rw [hmap_inr z₁ u₁ hg1, hmap_inr z₂ u₂ hg2]
              rw [hg1, hg2] at hadjExt
              exact hf.2.2 ⟨u₁.1, Finset.mem_union_left σ.S (Finset.mem_sdiff.mp u₁.2).1⟩
                ⟨u₂.1, Finset.mem_union_left σ.S (Finset.mem_sdiff.mp u₂.2).1⟩ hadjExt
        have hnotinj : ¬ Function.Injective hmap := fun hinj =>
          hKav F' hF'C ⟨⟨⟨hmap, @hmap_hom⟩, hinj⟩⟩
        unfold Function.Injective at hnotinj
        push Not at hnotinj
        rcases hnotinj with ⟨z₁, z₂, hmeq, hzne⟩
        have hexPair : ∃ (u : ↑(σ.L \ L₀)) (v : V) (hvU : v ∈ U_node),
            f ⟨u.1, Finset.mem_union_left σ.S (Finset.mem_sdiff.mp u.2).1⟩ =
              κ ⟨v, hU_sub hvU⟩ := by
          cases hg1 : g z₁ with
          | inl v₁ =>
            cases hg2 : g z₂ with
            | inl v₂ =>
              rw [hmap_inl z₁ v₁ hg1, hmap_inl z₂ v₂ hg2] at hmeq
              have hv : v₁ = v₂ := congrArg Subtype.val (κ.injective hmeq)
              exact False.elim (hzne (g.injective (show g z₁ = g z₂ by rw [hg1, hg2, hv])))
            | inr u₂ =>
              rw [hmap_inl z₁ v₁ hg1, hmap_inr z₂ u₂ hg2] at hmeq
              exact ⟨u₂, v₁, hgz_mem z₁ v₁ hg1, hmeq.symm⟩
          | inr u₁ =>
            cases hg2 : g z₂ with
            | inl v₂ =>
              rw [hmap_inr z₁ u₁ hg1, hmap_inl z₂ v₂ hg2] at hmeq
              exact ⟨u₁, v₂, hgz_mem z₂ v₂ hg2, hmeq⟩
            | inr u₂ =>
              rw [hmap_inr z₁ u₁ hg1, hmap_inr z₂ u₂ hg2] at hmeq
              have hval : u₁.1 = u₂.1 :=
                congrArg (Subtype.val : ↑(σ.L ∪ σ.S) → Fin σ.graph.n) (hf.1 hmeq)
              have hu : u₁ = u₂ := Subtype.ext hval
              exact False.elim (hzne (g.injective (show g z₁ = g z₂ by rw [hg1, hg2, hu])))
        rcases hexPair with ⟨u, v, hvU, hfu⟩
        have hvNotForb : v ∉ forb := by
          intro hvf
          simp only [forb, Finset.mem_union] at hvf
          rcases hvf with (hvR | hvA) | hvL₀
          · rcases Finset.mem_image.mp hvR with ⟨s, _, rfl⟩
            have hfs := hf.2.1 s
            have heq : f ⟨u.1, Finset.mem_union_left σ.S (Finset.mem_sdiff.mp u.2).1⟩ =
                f ⟨s.1, Finset.mem_union_right σ.L s.2⟩ := by
              rw [hfu, hfs]
            have huS : u.1 = s.1 := congrArg Subtype.val (hf.1 heq)
            exact Finset.disjoint_left.mp σ.disj_LS (Finset.mem_sdiff.mp u.2).1 (huS ▸ s.2)
          · have hm1 : κ ⟨v, hU_sub hvU⟩ ∈ pExtEdge f :=
              Finset.mem_image.mpr ⟨⟨u.1, (Finset.mem_sdiff.mp u.2).1⟩, Finset.mem_univ _, hfu⟩
            have hm2 : κ ⟨v, hU_sub hvU⟩ ∈ A.attach.image (fun x => κ ⟨x.1, hsub (by
                simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe]
                left; left; right; exact x.2)⟩) :=
              Finset.mem_image.mpr ⟨⟨v, hvA⟩, Finset.mem_attach _ _, rfl⟩
            exact Finset.disjoint_left.mp hfdisj hm1 hm2
          · rcases Finset.mem_image.mp hvL₀ with ⟨w, hwL₀, rfl⟩
            have hfw := hfL₀ w hwL₀
            have heq : f ⟨u.1, Finset.mem_union_left σ.S (Finset.mem_sdiff.mp u.2).1⟩ =
                f ⟨w, Finset.mem_union_left σ.S (hL₀ hwL₀)⟩ := by
              rw [hfu, hfw]
            have huw : u.1 = w := congrArg Subtype.val (hf.1 heq)
            exact (Finset.mem_sdiff.mp u.2).2 (huw ▸ hwL₀)
        let L₀' := insert u.1 L₀
        let φ' := Function.update φ u.1 v
        have hp_mem : (u.1, v) ∈ pairs :=
          Finset.mem_product.mpr ⟨u.2, Finset.mem_sdiff.mpr ⟨hvU, hvNotForb⟩⟩
        have hL₀'sub : L₀' ⊆ σ.L := Finset.insert_subset (Finset.mem_sdiff.mp u.2).1 hL₀
        have hcard' : (σ.L \ L₀').card ≤ fuel' := by
          have hss : σ.L \ L₀' = (σ.L \ L₀).erase u.1 := by
            ext x; simp [L₀', Finset.mem_sdiff, Finset.mem_erase]; tauto
          rw [hss, Finset.card_erase_of_mem u.2]
          have hpos : 0 < (σ.L \ L₀).card := Finset.card_pos.mpr ⟨u.1, u.2⟩
          omega
        have hφ'S : ∀ s : σ.S, φ' s.1 = a s := by
          intro s
          have hne : s.1 ≠ u.1 := fun heq =>
            Finset.disjoint_left.mp σ.disj_LS (Finset.mem_sdiff.mp u.2).1 (heq ▸ s.2)
          simp [φ', Function.update, hne, hφS s]
        have hφ'inj : Set.InjOn φ' (L₀' ∪ σ.S : Finset _) := by
          intro x hx y hy hxy
          simp only [Finset.mem_coe, Finset.mem_union, L₀', Finset.mem_insert] at hx hy
          by_cases hxu : x = u.1 <;> by_cases hyu : y = u.1
          · rw [hxu, hyu]
          · exfalso
            simp only [φ', hxu, Function.update_self, Function.update_of_ne hyu] at hxy
            rcases hy with (hyu' | hyL₀) | hyS
            · exact hyu hyu'
            · exact hvNotForb (Finset.mem_union_right _ (hxy ▸ Finset.mem_image_of_mem φ hyL₀))
            · exact hvNotForb (Finset.mem_union_left _ (Finset.mem_union_left _
                (hxy ▸ hφS ⟨y, hyS⟩ ▸ Finset.mem_image.mpr ⟨⟨y, hyS⟩, Finset.mem_univ _, rfl⟩)))
          · exfalso
            simp only [φ', hyu, Function.update_self, Function.update_of_ne hxu] at hxy
            rcases hx with (hxu' | hxL₀) | hxS
            · exact hxu hxu'
            · exact hvNotForb (Finset.mem_union_right _ (hxy.symm ▸ Finset.mem_image_of_mem φ hxL₀))
            · exact hvNotForb (Finset.mem_union_left _ (Finset.mem_union_left _
                (hxy.symm ▸ hφS ⟨x, hxS⟩ ▸ Finset.mem_image.mpr ⟨⟨x, hxS⟩, Finset.mem_univ _, rfl⟩)))
          · simp only [φ', Function.update_of_ne hxu, Function.update_of_ne hyu] at hxy
            have hx' : x ∈ (L₀ ∪ σ.S : Finset _) := by rw [Finset.mem_union]; tauto
            have hy' : y ∈ (L₀ ∪ σ.S : Finset _) := by rw [Finset.mem_union]; tauto
            exact hφinj hx' hy' hxy
        have hφ'disj : Disjoint (L₀'.image φ') (rootImg a ∪ A) := by
          rw [Finset.disjoint_left]
          intro w hw1 hw2
          rcases Finset.mem_image.mp hw1 with ⟨x, hx, rfl⟩
          rcases Finset.mem_insert.mp hx with rfl | hxL₀
          · simp only [φ', Function.update_self] at hw2
            exact hvNotForb (Finset.mem_union_left _ hw2)
          · have hne : x ≠ u.1 := fun h => (Finset.mem_sdiff.mp u.2).2 (h ▸ hxL₀)
            simp only [φ', Function.update_of_ne hne] at hw2
            exact Finset.disjoint_left.mp hφdisj (Finset.mem_image_of_mem φ hxL₀) hw2
        have hsub' : ↑(rootImg a ∪ A ∪ L₀'.image φ' ∪
            blockWitnessRec H σ a A fuel' L₀' φ') ⊆ S_sub := by
          intro w hw
          simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at hw
          rcases hw with ((hwR | hwA) | hwL₀') | hwB
          · exact hsub (by simp [hwR])
          · exact hsub (by simp [hwA])
          · rcases Finset.mem_image.mp hwL₀' with ⟨x, hx, rfl⟩
            rcases Finset.mem_insert.mp hx with rfl | hxL₀
            · simp only [φ', Function.update_self]; exact hU_sub hvU
            · have hne : x ≠ u.1 := fun h => (Finset.mem_sdiff.mp u.2).2 (h ▸ hxL₀)
              simp only [φ', Function.update_of_ne hne]
              exact hsub (by
                simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe]
                left; right; exact Finset.mem_image_of_mem φ hxL₀)
          · apply hsub
            rw [hblock_eq]
            simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe]
            right; right
            exact Finset.mem_biUnion.mpr ⟨(u.1, v), hp_mem, hwB⟩
        have hfL₀' : ∀ (x : Fin σ.graph.n) (hx : x ∈ L₀'),
            f ⟨x, Finset.mem_union_left σ.S (hL₀'sub hx)⟩ =
            κ ⟨φ' x, hsub' (by
              simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe]
              left; right; exact Finset.mem_image_of_mem φ' hx)⟩ := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxL₀
          · simp only [φ', Function.update_self]; exact hfu
          · have hne : x ≠ u.1 := fun h => (Finset.mem_sdiff.mp u.2).2 (h ▸ hxL₀)
            simp only [φ', Function.update_of_ne hne]
            exact hfL₀ x hxL₀
        exact ih L₀' φ' hL₀'sub hcard' hφ'S hφ'inj hφ'disj S_sub hsub' U K κ hKav f hf hfL₀' hfdisj

/-- **Lemma 2.2**: In a stable graph `H`, every valid row `(σ, a)` can be pinned by its root
plus a finite set `B` of at most `bBound C` vertices, so that in any induced subgraph `W` of `H`
containing `rootImg a ∪ B`, the row `(σ, a)` already has the exact same table as in `H` and is
row-stable. -/
theorem lemma_2_2_pin_row {V : Type*} [DecidableEq V]
    {H : SimpleGraph V} (hAv : AvoidsFin C H) (hStab : IsStable C H)
    {σ : Split C} {a : σ.S → V} (ha : IsRootMap H σ a) :
    ∃ B : Finset V, B.card ≤ bBound C ∧
      ∀ (S_sub : Set V) (hsub : ↑(rootImg a ∪ B) ⊆ S_sub),
        let W : SimpleGraph S_sub := H.induce S_sub
        let aW : σ.S → S_sub := fun u => ⟨a u, hsub (by simp [rootImg])⟩
        (rowTable W σ aW).image (Finset.image Subtype.val) = rowTable H σ a ∧
        RowStableBounded C W σ aW := by
  classical
  let k := maxVerts C
  let E₀ := rowRepHyperedges H σ a
  have hE₀ := rowRepHyperedges_spec H σ a
  let U_rep : Finset V := E₀.biUnion id
  have hU_rep_card : U_rep.card ≤ k * hBound C := by
    calc U_rep.card ≤ ∑ e ∈ E₀, e.card := Finset.card_biUnion_le
      _ ≤ ∑ _e ∈ E₀, k := Finset.sum_le_sum fun e he => (hyperedge_disjoint_and_card (hE₀.1 e he)).2
      _ = E₀.card * k := by simp [Finset.sum_const, smul_eq_mul]
      _ ≤ hBound C * k := Nat.mul_le_mul_right k hE₀.2.1
      _ = k * hBound C := Nat.mul_comm _ _
  by_cases hV : Nonempty V
  · let v₀ : V := Classical.choice hV
    let φ₀ : Fin σ.graph.n → V := fun x => if hx : x ∈ σ.S then a ⟨x, hx⟩ else v₀
    let B_blk : Finset V := (rowTable H σ a).biUnion fun A =>
      A ∪ blockWitnessRec H σ a A k ∅ φ₀
    let B : Finset V := U_rep ∪ B_blk
    have hB_blk_card : B_blk.card ≤
        hBound C * (2 * k + k * ∑ i ∈ Finset.range (k + 1), (k ^ 2) ^ i) := by
      calc B_blk.card ≤ ∑ A ∈ rowTable H σ a, (A ∪ blockWitnessRec H σ a A k ∅ φ₀).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _A ∈ rowTable H σ a, (2 * k + k * ∑ i ∈ Finset.range (k + 1), (k ^ 2) ^ i) := by
            refine Finset.sum_le_sum fun A hA => ?_
            have hAcard : A.card ≤ k := le_trans ((mem_rowTable_iff H σ a A).mp hA).1 σ.R_card_le
            have hblk := blockWitnessRec_card H σ a A k ∅ φ₀
            calc (A ∪ blockWitnessRec H σ a A k ∅ φ₀).card
                ≤ A.card + (blockWitnessRec H σ a A k ∅ φ₀).card := Finset.card_union_le _ _
              _ ≤ k + k * ∑ i ∈ Finset.range (k + 1), (k ^ 2) ^ i := Nat.add_le_add hAcard hblk
              _ ≤ 2 * k + k * ∑ i ∈ Finset.range (k + 1), (k ^ 2) ^ i := by omega
        _ = (rowTable H σ a).card * (2 * k + k * ∑ i ∈ Finset.range (k + 1), (k ^ 2) ^ i) := by
            simp [Finset.sum_const, smul_eq_mul]
        _ ≤ hBound C * (2 * k + k * ∑ i ∈ Finset.range (k + 1), (k ^ 2) ^ i) :=
            Nat.mul_le_mul_right _ (rowTable_card_le H σ a)
    refine ⟨B, le_trans (Finset.card_union_le _ _) (Nat.add_le_add hU_rep_card hB_blk_card), ?_⟩
    intro S_sub hsub
    let W : SimpleGraph S_sub := H.induce S_sub
    let aW : σ.S → S_sub := fun u => ⟨a u, hsub (by simp [rootImg])⟩
    let ι : W ↪g H := SimpleGraph.Embedding.induce S_sub
    have hιa : ι ∘ aW = a := funext fun _ => rfl
    have hE₀_in_W : ∀ e ∈ E₀, ∃ eW ∈ hyperedges W σ aW, eW.image Subtype.val = e := by
      intro e he
      rcases hE₀.1 e he with ⟨f, hf, rfl⟩
      have hf_in_S : ∀ x : ↑(σ.L ∪ σ.S), f x ∈ S_sub := by
        intro x
        apply hsub
        rcases Finset.mem_union.mp x.2 with hxL | hxS
        · simp only [B, Finset.coe_union, Set.mem_union, Finset.mem_coe]
          right; left
          exact Finset.mem_biUnion.mpr ⟨pExtEdge f, he,
            Finset.mem_image.mpr ⟨⟨x.1, hxL⟩, Finset.mem_univ _, rfl⟩⟩
        · simp only [B, Finset.coe_union, Set.mem_union, Finset.mem_coe]
          left
          rw [hf.2.1 ⟨x.1, hxS⟩]
          exact Finset.mem_image.mpr ⟨⟨x.1, hxS⟩, Finset.mem_univ _, rfl⟩
      let fW : ↑(σ.L ∪ σ.S) → S_sub := fun x => ⟨f x, hf_in_S x⟩
      have hfW : IsPExt W σ aW fW :=
        ⟨fun x y hxy => hf.1 (congrArg Subtype.val hxy),
         fun u => Subtype.ext (hf.2.1 u),
         fun x y hadj => hf.2.2 x y hadj⟩
      refine ⟨pExtEdge fW, ⟨fW, hfW, rfl⟩, ?_⟩
      ext v
      simp only [pExtEdge, fW, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, ⟨u, rfl⟩, rfl⟩; exact ⟨u, rfl⟩
      · rintro ⟨u, rfl⟩; exact ⟨⟨f ⟨u.1, Finset.mem_union_left σ.S u.2⟩, hf_in_S _⟩, ⟨u, rfl⟩, rfl⟩
    have htr_iff : ∀ AW : Finset S_sub, AW.card ≤ σ.R.card →
        (IsTransversal (hyperedges W σ aW) (rootImg aW) AW ↔
         IsTransversal (hyperedges H σ a) (rootImg a) (AW.image Subtype.val)) := by
      intro AW hAWc
      have hcardEq : (AW.image Subtype.val).card = AW.card :=
        Finset.card_image_of_injective AW Subtype.val_injective
      rw [← hE₀.2.2.1 (AW.image Subtype.val) (hcardEq.symm ▸ hAWc)]
      constructor
      · intro ⟨hdisj, hhit⟩
        refine ⟨?_, ?_⟩
        · rw [Finset.disjoint_left]
          intro v hvA hvR
          rcases Finset.mem_image.mp hvA with ⟨x, hxA, rfl⟩
          rcases Finset.mem_image.mp hvR with ⟨u, _, hu⟩
          exact Finset.disjoint_left.mp hdisj hxA
            (Finset.mem_image.mpr ⟨u, Finset.mem_univ _, Subtype.ext hu⟩)
        · intro e he
          obtain ⟨eW, heW, rfl⟩ := hE₀_in_W e he
          obtain ⟨x, hx⟩ := hhit eW heW
          rw [Finset.mem_inter] at hx
          exact ⟨x.1, Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ hx.1, Finset.mem_image_of_mem _ hx.2⟩⟩
      · intro ⟨hdisj, hhit⟩
        refine ⟨?_, ?_⟩
        · rw [Finset.disjoint_left]
          intro x hxA hxR
          rcases Finset.mem_image.mp hxR with ⟨u, _, rfl⟩
          exact Finset.disjoint_left.mp hdisj (Finset.mem_image_of_mem _ hxA)
            (Finset.mem_image.mpr ⟨u, Finset.mem_univ _, rfl⟩)
        · intro eW heW
          have heH : eW.image Subtype.val ∈ hyperedges H σ a := by
            have := hyperedge_map_embedding ι heW
            rwa [hιa] at this
          have htrH := (hE₀.2.2.1 (AW.image Subtype.val) (hcardEq.symm ▸ hAWc)).mp ⟨hdisj, hhit⟩
          obtain ⟨v, hv⟩ := htrH.2 _ heH
          rw [Finset.mem_inter] at hv
          rcases Finset.mem_image.mp hv.1 with ⟨x, hxA, rfl⟩
          rcases Finset.mem_image.mp hv.2 with ⟨y, hyE, hyx⟩
          have hxy : x = y := Subtype.ext hyx.symm
          exact ⟨x, Finset.mem_inter.mpr ⟨hxA, hxy ▸ hyE⟩⟩
    have htab_eq : (rowTable W σ aW).image (Finset.image Subtype.val) = rowTable H σ a := by
      ext A
      rw [Finset.mem_image, mem_rowTable_iff]
      constructor
      · rintro ⟨AW, hAW, rfl⟩
        have hminW := (mem_rowTable_iff W σ aW AW).mp hAW
        have hcardEq : (AW.image Subtype.val).card = AW.card :=
          Finset.card_image_of_injective AW Subtype.val_injective
        refine ⟨hcardEq.symm ▸ hminW.1, (htr_iff AW hminW.1).mp hminW.2.1, fun B' hB' hB'tr => ?_⟩
        let B'W : Finset S_sub := B'.preimage Subtype.val (Set.injOn_of_injective Subtype.val_injective)
        have hB'Weq : B'W.image Subtype.val = B' := by
          ext v; simp only [B'W, Finset.mem_image, Finset.mem_preimage]
          constructor
          · rintro ⟨x, hx, rfl⟩; exact hx
          · intro hv
            rcases Finset.mem_image.mp (hB'.subset hv) with ⟨x, _, rfl⟩
            exact ⟨x, hv, rfl⟩
        have hB'Wss : B'W ⊂ AW := by
          rw [Finset.ssubset_iff_subset_ne]
          constructor
          · intro x hx
            rcases Finset.mem_image.mp (hB'.subset (Finset.mem_preimage.mp hx)) with ⟨y, hy, hyx⟩
            rwa [← Subtype.ext hyx]
          · intro heq; exact hB'.ne (by rw [← hB'Weq, heq])
        have hB'Wc : B'W.card ≤ σ.R.card := le_trans (Finset.card_le_card hB'Wss.subset) hminW.1
        exact hminW.2.2 B'W hB'Wss ((htr_iff B'W hB'Wc).mpr (hB'Weq.symm ▸ hB'tr))
      · intro hAmin
        have hA_mem : A ∈ rowTable H σ a := (mem_rowTable_iff H σ a A).mpr hAmin
        have hA_sub : ∀ v ∈ A, v ∈ S_sub := fun v hv => hsub (by
          simp only [B, Finset.coe_union, Set.mem_union, Finset.mem_coe]
          right; left; exact hE₀.2.2.2 A hA_mem hv)
        let AW : Finset S_sub := A.attach.image fun x => ⟨x.1, hA_sub x.1 x.2⟩
        have hAWeq : AW.image Subtype.val = A := by
          ext v
          simp only [AW, Finset.mem_image, Finset.mem_attach, true_and]
          constructor
          · rintro ⟨_, ⟨⟨w, hw⟩, rfl⟩, rfl⟩; exact hw
          · intro hv; exact ⟨⟨v, hA_sub v hv⟩, ⟨⟨v, hv⟩, rfl⟩, rfl⟩
        have hAWc : AW.card ≤ σ.R.card := by
          have : (AW.image Subtype.val).card = AW.card :=
            Finset.card_image_of_injective AW Subtype.val_injective
          rw [← this, hAWeq]; exact hAmin.1
        refine ⟨AW, (mem_rowTable_iff W σ aW AW).mpr ⟨hAWc, (htr_iff AW hAWc).mpr (hAWeq.symm ▸ hAmin.2.1),
          fun BW hBW hBWtr => ?_⟩, hAWeq⟩
        have hBWc : BW.card ≤ σ.R.card := le_trans (Finset.card_le_card hBW.subset) hAWc
        have hBWss : BW.image Subtype.val ⊂ A := by
          rw [← hAWeq, Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.image_subset_image hBW.subset, fun heq => hBW.ne ?_⟩
          ext x
          have := Finset.ext_iff.mp heq x.1
          simp only [Finset.mem_image] at this
          constructor
          · intro hx; exact hBW.subset hx
          · intro hx
            obtain ⟨y, hy, hyx⟩ := this.mpr ⟨x, hx, rfl⟩
            rwa [← Subtype.ext hyx]
        exact hAmin.2.2 (BW.image Subtype.val) hBWss ((htr_iff BW hBWc).mp hBWtr)
    refine ⟨htab_eq, ?_⟩
    intro m _ K hExt hKav AW hAW
    have hA_mem : AW.image Subtype.val ∈ rowTable H σ a := by
      rw [← htab_eq]; exact Finset.mem_image_of_mem _ hAW
    let A := AW.image Subtype.val
    refine ⟨?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro x hxA hxR
      rcases Finset.mem_image.mp hxA with ⟨y, hyA, rfl⟩
      rcases Finset.mem_image.mp hxR with ⟨u, _, hu⟩
      have hdisj := ((mem_rowTable_iff W σ aW AW).mp hAW).2.1.1
      exact Finset.disjoint_left.mp hdisj hyA
        (Finset.mem_image.mpr ⟨u, Finset.mem_univ _, Sum.inl_injective hu⟩)
    · intro e he
      by_contra hmiss
      rcases he with ⟨f, hf, rfl⟩
      have hdisj : Disjoint (pExtEdge f) (AW.image Sum.inl) := by
        rw [Finset.disjoint_iff_inter_eq_empty]
        by_contra hne
        obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        rw [Finset.mem_inter] at hx
        exact hmiss ⟨x, Finset.mem_inter.mpr ⟨hx.2, hx.1⟩⟩
      have hsubA : ↑(rootImg a ∪ A ∪ (∅ : Finset (Fin σ.graph.n)).image φ₀ ∪
          blockWitnessRec H σ a A k ∅ φ₀) ⊆ S_sub := by
        intro v hv
        apply hsub
        simp only [Finset.image_empty, Finset.union_empty, Finset.coe_union, Set.mem_union,
          Finset.mem_coe] at hv
        simp only [B, B_blk, Finset.coe_union, Set.mem_union, Finset.mem_coe]
        rcases hv with (hvR | hvA) | hvB
        · left; exact hvR
        · right; right; exact Finset.mem_biUnion.mpr ⟨A, hA_mem, Finset.mem_union_left _ hvA⟩
        · right; right; exact Finset.mem_biUnion.mpr ⟨A, hA_mem, Finset.mem_union_right _ hvB⟩
      have hφ₀S : ∀ u : σ.S, φ₀ u.1 = a u := fun u => by
        simp [φ₀, dite_eq_left_of_eq_true (eq_true u.2)]
      have hφ₀inj : Set.InjOn φ₀ ((∅ : Finset (Fin σ.graph.n)) ∪ σ.S : Finset _) := by
        intro x hx y hy hxy
        simp only [Finset.empty_union, Finset.mem_coe] at hx hy
        rw [hφ₀S ⟨x, hx⟩, hφ₀S ⟨y, hy⟩] at hxy
        exact congrArg Subtype.val (ha.1 hxy)
      have hA_img_eq : (A.attach.image fun x => hExt.emb ⟨x.1, hsubA (by
            simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe]
            left; left; right; exact x.2)⟩) = AW.image Sum.inl := by
        ext z
        simp only [Finset.mem_image, Finset.mem_attach, true_and, IsBoundedExt.emb]
        constructor
        · rintro ⟨⟨v, hvA⟩, rfl⟩
          rcases Finset.mem_image.mp hvA with ⟨y, hyAW, rfl⟩
          exact ⟨y, hyAW, rfl⟩
        · rintro ⟨y, hyAW, rfl⟩
          exact ⟨⟨y.1, Finset.mem_image_of_mem _ hyAW⟩, rfl⟩
      have hblk := blockWitnessRec_blocks hStab ha hA_mem k ∅ φ₀ (Finset.empty_subset _)
        (by simpa using σ.L_card_le) hφ₀S hφ₀inj (by simp) S_sub hsubA
        (S_sub ⊕ Fin m) K hExt.emb hKav f hf (by simp)
      rw [hA_img_eq] at hblk
      exact hblk hdisj
  · have hEmpty : IsEmpty V := not_nonempty_iff.mp hV
    refine ⟨∅, Nat.zero_le _, ?_⟩
    intro S_sub hsub
    let W : SimpleGraph S_sub := H.induce S_sub
    let aW : σ.S → S_sub := fun u => ⟨a u, hsub (by simp [rootImg])⟩
    have hEqV : S_sub ≃ V :=
      { toFun := Subtype.val
        invFun := fun v => hEmpty.elim v
        left_inv := fun x => hEmpty.elim x.1
        right_inv := fun v => hEmpty.elim v }
    have hIso : W ≃g H :=
      { toEquiv := hEqV
        map_rel_iff' := fun {a _} => hEmpty.elim a.1 }
    have htabH := rowTable_eq_of_rowStableBounded hIso.symm.toEmbedding
      (avoidsFin_of_embedding hIso.toEmbedding hAv) (hStab σ a ha)
    have hcomp2 : hIso.symm.toEmbedding ∘ a = aW := funext fun u => hEmpty.elim (a u)
    rw [hcomp2] at htabH
    refine ⟨?_, htabH.2⟩
    rw [htabH.1]
    ext A
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨A', hA', rfl⟩, rfl⟩
      convert hA' using 1
      ext v; exact hEmpty.elim v
    · intro hA
      refine ⟨A.image hIso.symm.toEmbedding, ⟨A, hA, rfl⟩, ?_⟩
      ext v; exact hEmpty.elim v

end Stability

end CFree
