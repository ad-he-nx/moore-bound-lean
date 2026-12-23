module
-- Adapted from Qiyuan (Alex) Gu’s CFree for Lean 4.35.0. See NOTICE.md and licenses/Apache-2.0.txt.

public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Computability.Primrec.List
public import Mathlib.Computability.Reduce
public import Mathlib.Basic.Countable.Small
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Logic.Encodable.Basic
public import Mathlib.Tactic

@[expose] public section


/-!
# Core definitions for C-free graph universality

This module defines:
- Concrete finite simple graphs `FinGraph` with `DecidableEq` and `Primcodable` instances.
- Forbidden-subgraph avoidance `AvoidsFin` (for finite lists of finite graphs) and
  `AvoidsGen` (for finite lists of arbitrary graphs, possibly infinite).
- Existence of countable strong and weak universal graphs, under both conventions for
  "countable":
  - `HasStrongUniversal` / `HasWeakUniversal`: countable includes finite (`Countable V`).
  - `HasInfStrongUniversal` / `HasInfWeakUniversal`: countably infinite (`Countable V ∧ Infinite V`).
- Natural-number trees (`IsNatTree`, `HasBranch`, `IsWellFoundedTree`).
-/

universe u v

namespace CFree

open SimpleGraph

/-- A concrete finite simple graph on `Fin n`, suitable for decidable computations
and `Primcodable` encodings. -/
structure FinGraph where
  n : ℕ
  adj : Fin n → Fin n → Bool
  symm : ∀ i j, adj i j = adj j i
  loopless : ∀ i, adj i i = false

namespace FinGraph

/-- The `SimpleGraph (Fin G.n)` associated to a concrete `FinGraph`. -/
def toSimpleGraph (G : FinGraph) : SimpleGraph (Fin G.n) where
  Adj i j := G.adj i j = true
  symm := ⟨fun i j h => by rw [G.symm]; exact h⟩
  loopless := ⟨fun i h => by rw [G.loopless] at h; exact Bool.false_ne_true h⟩

instance (G : FinGraph) : DecidableRel G.toSimpleGraph.Adj :=
  fun i j => inferInstanceAs (Decidable (G.adj i j = true))

/-- Convert any decidable `SimpleGraph (Fin n)` to a `FinGraph`. -/
def ofSimpleGraph {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : FinGraph where
  n := n
  adj i j := decide (G.Adj i j)
  symm i j := by
    simp only [decide_eq_decide]
    exact G.adj_comm i j
  loopless i := by
    simp

@[simp]
lemma toSimpleGraph_ofSimpleGraph {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (ofSimpleGraph G).toSimpleGraph = G := by
  ext i j
  simp [ofSimpleGraph, toSimpleGraph]

lemma ext_iff {G H : FinGraph} :
    G = H ↔ ∃ h : G.n = H.n, ∀ i j : Fin G.n, G.adj i j = H.adj (i.cast h) (j.cast h) := by
  constructor
  · rintro rfl
    exact ⟨rfl, fun _ _ => rfl⟩
  · rcases G with ⟨n₁, adj₁, s₁, l₁⟩
    rcases H with ⟨n₂, adj₂, s₂, l₂⟩
    dsimp only
    rintro ⟨rfl, h⟩
    simp only [mk.injEq, heq_eq_eq, true_and]
    funext i j
    exact h i j

instance : DecidableEq FinGraph := fun G H =>
  if hn : G.n = H.n then
    if hadj : ∀ i j : Fin G.n, G.adj i j = H.adj (i.cast hn) (j.cast hn) then
      isTrue (ext_iff.mpr ⟨hn, hadj⟩)
    else
      isFalse (fun h => hadj (ext_iff.mp h).2)
  else
    isFalse (fun h => hn (ext_iff.mp h).1)

/-- Convert a `FinGraph` to a flat raw representation `(n, list of n*n booleans)`. -/
def toRaw (G : FinGraph) : ℕ × List Bool :=
  (G.n, (List.ofFn fun i : Fin G.n => List.ofFn fun j : Fin G.n => G.adj i j).flatten)

/-- Validity predicate for a raw representation `(n, bs)`. -/
def validRaw (p : ℕ × List Bool) : Bool :=
  let n := p.1
  let bs := p.2
  (bs.length == n * n) &&
  (List.range n).all fun i =>
    (bs.getD (i * n + i) true == false) &&
    (List.range n).all fun j =>
      bs.getD (i * n + j) false == bs.getD (j * n + i) false

lemma flatten_ofFn_length {n : ℕ} (f : Fin n → Fin n → Bool) :
    (List.ofFn fun i : Fin n => List.ofFn fun j : Fin n => f i j).flatten.length = n * n := by
  rw [List.length_flatten]
  have h1 : (List.map List.length (List.ofFn fun i : Fin n => List.ofFn fun j : Fin n => f i j)) =
      List.replicate n n := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp
  rw [h1, List.sum_replicate, smul_eq_mul]

lemma getElem_flatten_uniform (L : List (List Bool)) (k : ℕ) (hk : 0 < k)
    (hL : ∀ x ∈ L, x.length = k) (p q : ℕ) (hp : p < L.length) (hq : q < k)
    (hpq : p * k + q < L.flatten.length) :
    L.flatten[p * k + q]'hpq = (L[p]'hp)[q]'(by rw [hL _ (List.getElem_mem hp)]; exact hq) := by
  induction L generalizing p with
  | nil => simp at hp
  | cons x xs ih =>
    have hx : x.length = k := hL x (by simp)
    cases p with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.flatten_cons, List.getElem_cons_zero]
      rw [List.getElem_append_left (by omega)]
    | succ p' =>
      simp only [List.flatten_cons, List.getElem_cons_succ]
      have hge : x.length ≤ (p' + 1) * k + q := by
        rw [hx]; nlinarith
      rw [List.getElem_append_right hge]
      have hsub : (p' + 1) * k + q - x.length = p' * k + q := by
        rw [hx]; rw [Nat.add_mul, Nat.one_mul]; omega
      have hpq' : p' * k + q < xs.flatten.length := by
        rw [List.flatten_cons, List.length_append, hx, Nat.add_mul, Nat.one_mul] at hpq; omega
      have h1 : xs.flatten[(p' + 1) * k + q - x.length]'(by omega) = xs.flatten[p' * k + q]'hpq' := by
        congr 1
      rw [h1]
      exact ih (fun y hy => hL y (by simp [hy])) p' (by simpa using hp) hpq'

lemma getElem_flatten_ofFn {n : ℕ} (f : Fin n → Fin n → Bool)
    (i j : Fin n)
    (hidx : i.1 * n + j.1 < (List.ofFn fun a : Fin n => List.ofFn fun b : Fin n => f a b).flatten.length) :
    (List.ofFn fun a : Fin n => List.ofFn fun b : Fin n => f a b).flatten[i.1 * n + j.1]'hidx =
      f i j := by
  have hn : 0 < n := Nat.pos_of_ne_zero (by intro h; exact Fin.elim0 (h ▸ i))
  have step := getElem_flatten_uniform
    (List.ofFn fun a : Fin n => List.ofFn fun b : Fin n => f a b) n hn
    (by intro x hx; rw [List.mem_ofFn] at hx; rcases hx with ⟨a, rfl⟩; simp)
    i.1 j.1 (by simp) j.2 hidx
  simpa using step

lemma getD_toRaw (G : FinGraph) (i j : Fin G.n) (d : Bool) :
    G.toRaw.2.getD (i.1 * G.n + j.1) d = G.adj i j := by
  have hlen : G.toRaw.2.length = G.n * G.n := flatten_ofFn_length G.adj
  have hlt : i.1 * G.n + j.1 < G.toRaw.2.length := by
    rw [hlen]
    calc i.1 * G.n + j.1 < i.1 * G.n + G.n := Nat.add_lt_add_left j.2 _
      _ = (i.1 + 1) * G.n := by ring
      _ ≤ G.n * G.n := Nat.mul_le_mul_right G.n i.2
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
  exact getElem_flatten_ofFn G.adj i j hlt

lemma validRaw_toRaw (G : FinGraph) : validRaw G.toRaw = true := by
  simp only [validRaw, toRaw, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range]
  refine ⟨flatten_ofFn_length G.adj, fun i hi => ?_⟩
  let fi : Fin G.n := ⟨i, hi⟩
  refine ⟨?_, fun j hj => ?_⟩
  · have h := getD_toRaw G fi fi true
    simp only [toRaw] at h
    rw [h, G.loopless]
  · let fj : Fin G.n := ⟨j, hj⟩
    have h1 := getD_toRaw G fi fj false
    have h2 := getD_toRaw G fj fi false
    simp only [toRaw] at h1 h2
    rw [h1, h2, G.symm]

/-- Reconstruct a `FinGraph` from a valid raw representation. -/
def ofRaw (p : {p : ℕ × List Bool // validRaw p = true}) : FinGraph where
  n := p.1.1
  adj i j := p.1.2.getD (i.1 * p.1.1 + j.1) false
  symm i j := by
    have h := p.2
    simp only [validRaw, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
    exact (h.2 i.1 i.2).2 j.1 j.2
  loopless i := by
    have h := p.2
    simp only [validRaw, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
    have hlen : p.1.2.length = p.1.1 * p.1.1 := h.1
    have hlt : i.1 * p.1.1 + i.1 < p.1.2.length := by
      rw [hlen]
      calc i.1 * p.1.1 + i.1 < i.1 * p.1.1 + p.1.1 := Nat.add_lt_add_left i.2 _
        _ = (i.1 + 1) * p.1.1 := by ring
        _ ≤ p.1.1 * p.1.1 := Nat.mul_le_mul_right p.1.1 i.2
    have h0 := (h.2 i.1 i.2).1
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt] at h0 ⊢
    exact h0

/-- Equivalence between `FinGraph` and valid raw representations. -/
def rawEquiv : FinGraph ≃ {p : ℕ × List Bool // validRaw p = true} where
  toFun G := ⟨G.toRaw, validRaw_toRaw G⟩
  invFun := ofRaw
  left_inv G := by
    rw [ext_iff]
    refine ⟨rfl, fun i j => ?_⟩
    simp only [ofRaw]
    exact getD_toRaw G i j false
  right_inv p := by
    rcases p with ⟨⟨n, bs⟩, hp⟩
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · dsimp only [toRaw, ofRaw]
      have h := hp
      simp only [validRaw, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
      have hlen : bs.length = n * n := h.1
      apply List.ext_getElem
      · rw [flatten_ofFn_length, hlen]
      · intro idx hi1 hi2
        have hidx_lt : idx < n * n := by omega
        have hn : 0 < n := by
          by_contra h0
          have : n = 0 := by omega
          subst this
          omega
        have hi_lt : idx / n < n := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hidx_lt)
        have hj_lt : idx % n < n := Nat.mod_lt idx hn
        let fi : Fin n := ⟨idx / n, hi_lt⟩
        let fj : Fin n := ⟨idx % n, hj_lt⟩
        have hdecomp : fi.1 * n + fj.1 = idx := by
          dsimp [fi, fj]; rw [Nat.mul_comm]; exact Nat.div_add_mod idx n
        have hstep := getElem_flatten_ofFn (fun a b : Fin n => bs.getD (a.1 * n + b.1) false)
          fi fj (by rwa [hdecomp])
        have hget : (List.ofFn fun a : Fin n => List.ofFn fun b : Fin n =>
            bs.getD (a.1 * n + b.1) false).flatten[idx]'hi1 =
            (List.ofFn fun a : Fin n => List.ofFn fun b : Fin n =>
            bs.getD (a.1 * n + b.1) false).flatten[fi.1 * n + fj.1]'(by rwa [hdecomp]) := by
          congr 1; exact hdecomp.symm
        rw [hget, hstep, hdecomp, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2]
        rfl

lemma primrec_getD_bool : Primrec₂ (fun (l : List Bool) (i : ℕ) => l.getD i false) := by
  have h : (fun (l : List Bool) (i : ℕ) => l.getD i false) =
      fun l i => (l[i]?).getD false := by
    funext l i; simp [List.getD_eq_getElem?_getD]
  rw [h]
  exact (Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.fst Primrec.snd)
    (Primrec.const false)).to₂

lemma primrec_getD_bool_true : Primrec₂ (fun (l : List Bool) (i : ℕ) => l.getD i true) := by
  have h : (fun (l : List Bool) (i : ℕ) => l.getD i true) =
      fun l i => (l[i]?).getD true := by
    funext l i; simp [List.getD_eq_getElem?_getD]
  rw [h]
  exact (Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.fst Primrec.snd)
    (Primrec.const true)).to₂

lemma primrec_all_range {α : Type*} [Primcodable α]
    {n : α → ℕ} {f : α → ℕ → Bool}
    (hn : Primrec n) (hf : Primrec₂ f) :
    Primrec (fun a => (List.range (n a)).all (f a)) := by
  have h1 : ∀ a k, (List.range k).all (f a) =
      Nat.rec true (fun i ih => ih && f a i) k := by
    intro a k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true, ih]
  simp_rw [h1]
  exact Primrec.nat_rec' hn (Primrec.const true)
    ((Primrec.and.comp (Primrec.snd.comp Primrec.snd)
      (hf.comp Primrec.fst (Primrec.fst.comp Primrec.snd))).to₂)

lemma primrec_validRaw : Primrec validRaw := by
  unfold validRaw
  have hlen : Primrec (fun p : ℕ × List Bool => p.2.length == p.1 * p.1) :=
    Primrec.beq.comp (Primrec.list_length.comp Primrec.snd)
      (Primrec.nat_mul.comp Primrec.fst Primrec.fst)
  have hdiag : Primrec₂ (fun (p : ℕ × List Bool) (i : ℕ) =>
      p.2.getD (i * p.1 + i) true == false) :=
    (Primrec.beq.comp
      (primrec_getD_bool_true.comp (Primrec.snd.comp Primrec.fst)
        (Primrec.nat_add.comp
          (Primrec.nat_mul.comp Primrec.snd (Primrec.fst.comp Primrec.fst))
          Primrec.snd))
      (Primrec.const false)).to₂
  have hsymm : Primrec₂ (fun (p : ℕ × List Bool) (i : ℕ) =>
      (List.range p.1).all fun j =>
        p.2.getD (i * p.1 + j) false == p.2.getD (j * p.1 + i) false) := by
    have hinner : Primrec (fun pi : (ℕ × List Bool) × ℕ =>
        (List.range pi.1.1).all fun j =>
          pi.1.2.getD (pi.2 * pi.1.1 + j) false == pi.1.2.getD (j * pi.1.1 + pi.2) false) := by
      refine primrec_all_range (Primrec.fst.comp Primrec.fst) ?_
      exact (Primrec.beq.comp
        (primrec_getD_bool.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.nat_add.comp
            (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.fst)
              (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
            Primrec.snd))
        (primrec_getD_bool.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.nat_add.comp
            (Primrec.nat_mul.comp Primrec.snd
              (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
            (Primrec.snd.comp Primrec.fst)))).to₂
    exact hinner.to₂
  have hall : Primrec (fun p : ℕ × List Bool =>
      (List.range p.1).all fun i =>
        (p.2.getD (i * p.1 + i) true == false) &&
        (List.range p.1).all fun j =>
          p.2.getD (i * p.1 + j) false == p.2.getD (j * p.1 + i) false) :=
    primrec_all_range Primrec.fst ((Primrec.and.comp hdiag hsymm).to₂)
  exact Primrec.and.comp hlen hall

instance : Primcodable {p : ℕ × List Bool // validRaw p = true} :=
  Primcodable.subtype (show PrimrecPred (fun p => validRaw p = true) by
    rw [PrimrecPred]
    simpa [decide_eq_true_eq] using primrec_validRaw)

instance : Primcodable FinGraph :=
  Primcodable.ofEquiv {p : ℕ × List Bool // validRaw p = true} rawEquiv

/-- A `FinGraph` is connected if its underlying `SimpleGraph` is connected (nonempty and
preconnected). -/
def Connected (G : FinGraph) : Prop := G.toSimpleGraph.Connected

/-- A `FinGraph` has at least one edge. -/
def HasEdge (G : FinGraph) : Prop := ∃ i j : Fin G.n, G.toSimpleGraph.Adj i j

end FinGraph

/-! ### Avoidance and Universal Graphs -/

/-- A graph `G` avoids a finite list `C` of concrete finite forbidden graphs if no `F ∈ C`
has an edge-preserving injection (`SimpleGraph.Copy`) into `G`. -/
def AvoidsFin {V : Type*} (C : List FinGraph) (G : SimpleGraph V) : Prop :=
  ∀ F ∈ C, F.toSimpleGraph.Free G

/-- A graph `G` avoids a finite list `C` of arbitrary (possibly infinite) forbidden graphs. -/
def AvoidsGen {V : Type*} (C : List (Σ W : Type u, SimpleGraph W)) (G : SimpleGraph V) : Prop :=
  ∀ F ∈ C, F.2.Free G

lemma avoidsFin_of_copy {V W : Type*} {C : List FinGraph} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G.Copy H) (hH : AvoidsFin C H) : AvoidsFin C G :=
  fun F hF ⟨g⟩ => hH F hF ⟨f.comp g⟩

lemma avoidsFin_of_embedding {V W : Type*} {C : List FinGraph} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) (hH : AvoidsFin C H) : AvoidsFin C G :=
  avoidsFin_of_copy f.toCopy hH

lemma avoidsGen_of_copy {V W : Type*} {C : List (Σ X : Type u, SimpleGraph X)}
    {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G.Copy H) (hH : AvoidsGen C H) : AvoidsGen C G :=
  fun F hF ⟨g⟩ => hH F hF ⟨f.comp g⟩

lemma avoidsGen_of_embedding {V W : Type*} {C : List (Σ X : Type u, SimpleGraph X)}
    {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ↪g H) (hH : AvoidsGen C H) : AvoidsGen C G :=
  avoidsGen_of_copy f.toCopy hH

/-- `U` is a countable strong universal member for `C` (countable includes finite). -/
def IsStrongUniversal (C : List FinGraph) (U_V : Type) (U : SimpleGraph U_V) : Prop :=
  Countable U_V ∧ AvoidsFin C U ∧
    ∀ (V : Type) [Countable V] (G : SimpleGraph V), AvoidsFin C G → Nonempty (G ↪g U)

/-- Existence of a countable strong universal `C`-free graph (countable includes finite). -/
def HasStrongUniversal (C : List FinGraph) : Prop :=
  ∃ (U_V : Type) (U : SimpleGraph U_V), IsStrongUniversal C U_V U

/-- Existence of a countable weak universal `C`-free graph (countable includes finite). -/
def HasWeakUniversal (C : List FinGraph) : Prop :=
  ∃ (U_V : Type) (U : SimpleGraph U_V),
    Countable U_V ∧ AvoidsFin C U ∧
      ∀ (V : Type) [Countable V] (G : SimpleGraph V), AvoidsFin C G → Nonempty (G.Copy U)

/-- Existence of a countably infinite strong universal `C`-free graph (Section 7). -/
def HasInfStrongUniversal (C : List FinGraph) : Prop :=
  ∃ (U_V : Type) (U : SimpleGraph U_V),
    Countable U_V ∧ Infinite U_V ∧ AvoidsFin C U ∧
      ∀ (V : Type) [Countable V] [Infinite V] (G : SimpleGraph V),
        AvoidsFin C G → Nonempty (G ↪g U)

/-- Existence of a countably infinite weak universal `C`-free graph (Section 7). -/
def HasInfWeakUniversal (C : List FinGraph) : Prop :=
  ∃ (U_V : Type) (U : SimpleGraph U_V),
    Countable U_V ∧ Infinite U_V ∧ AvoidsFin C U ∧
      ∀ (V : Type) [Countable V] [Infinite V] (G : SimpleGraph V),
        AvoidsFin C G → Nonempty (G.Copy U)

/-- General version of strong universality for finite lists of arbitrary (possibly infinite)
forbidden graphs (Theorem 3). -/
def HasStrongUniversalGen (C : List (Σ W : Type u, SimpleGraph W)) : Prop :=
  ∃ (U_V : Type) (U : SimpleGraph U_V),
    Countable U_V ∧ AvoidsGen C U ∧
      ∀ (V : Type) [Countable V] (G : SimpleGraph V), AvoidsGen C G → Nonempty (G ↪g U)

/-- General version of strong universality for countably infinite graphs (Section 7). -/
def HasInfStrongUniversalGen (C : List (Σ W : Type u, SimpleGraph W)) : Prop :=
  ∃ (U_V : Type) (U : SimpleGraph U_V),
    Countable U_V ∧ Infinite U_V ∧ AvoidsGen C U ∧
      ∀ (V : Type) [Countable V] [Infinite V] (G : SimpleGraph V),
        AvoidsGen C G → Nonempty (G ↪g U)

/-- Universe-invariance: every countable graph in any universe `Type v` is isomorphic to one
in `Type 0`, so `IsStrongUniversal` embeds all countable `C`-free graphs in every universe. -/
theorem IsStrongUniversal.embed_any_univ {C : List FinGraph} {U_V : Type} {U : SimpleGraph U_V}
    (hU : IsStrongUniversal C U_V U)
    {V : Type v} [Countable V] (G : SimpleGraph V) (hG : AvoidsFin C G) :
    Nonempty (G ↪g U) := by
  obtain ⟨e, he⟩ := Countable.exists_injective_nat V
  let S : Type := Set.range e
  haveI : Countable S := inferInstance
  let eEquiv : V ≃ S := Equiv.ofInjective e he
  let G' : SimpleGraph S := G.map eEquiv.toEmbedding
  have hIso : G ≃g G' := SimpleGraph.Iso.map eEquiv G
  have hG' : AvoidsFin C G' := avoidsFin_of_embedding hIso.symm.toEmbedding hG
  obtain ⟨emb⟩ := hU.2.2 S G' hG'
  exact ⟨emb.comp hIso.toEmbedding⟩

theorem hasStrongUniversal_imp_weak {C : List FinGraph} (h : HasStrongUniversal C) :
    HasWeakUniversal C := by
  rcases h with ⟨U_V, U, hcnt, hav, huniv⟩
  exact ⟨U_V, U, hcnt, hav, fun V _ G hG => let ⟨e⟩ := huniv V G hG; ⟨e.toCopy⟩⟩

theorem hasInfStrongUniversal_imp_weak {C : List FinGraph} (h : HasInfStrongUniversal C) :
    HasInfWeakUniversal C := by
  rcases h with ⟨U_V, U, hcnt, hinf, hav, huniv⟩
  exact ⟨U_V, U, hcnt, hinf, hav, fun V _ _ G hG => let ⟨e⟩ := huniv V G hG; ⟨e.toCopy⟩⟩

/-! ### Natural-number trees and well-foundedness -/

/-- A subset `T` of `List ℕ` is a tree if it is closed under prefixes. -/
def IsNatTree (T : List ℕ → Prop) : Prop :=
  ∀ s t, t <+: s → T s → T t

/-- A tree `T ⊆ ℕ^{<ω}` has an infinite branch. -/
def HasBranch (T : List ℕ → Prop) : Prop :=
  ∃ f : ℕ → ℕ, ∀ d : ℕ, T (List.ofFn fun i : Fin d => f i)

/-- A tree `T ⊆ ℕ^{<ω}` is well-founded (has no infinite branch). -/
def IsWellFoundedTree (T : List ℕ → Prop) : Prop :=
  ¬ HasBranch T

/-- Equivalence between `IsWellFoundedTree` and order-theoretic `WellFounded` of the
one-step extension relation on nodes of `T`. -/
theorem isWellFoundedTree_iff_wellFounded {T : List ℕ → Prop} (hT : IsNatTree T) :
    IsWellFoundedTree T ↔
      WellFounded (fun s t : Subtype T => ∃ a : ℕ, s.1 = t.1 ++ [a]) := by
  constructor
  · intro hwf
    rw [wellFounded_iff_isEmpty_descending_chain]
    refine ⟨fun ⟨seq, hseq⟩ => ?_⟩
    apply hwf
    have hstep : ∀ n, ∃ a, (seq (n + 1)).1 = (seq n).1 ++ [a] := hseq
    choose a ha using hstep
    let g : ℕ → ℕ := fun i =>
      if h : i < (seq 0).1.length then (seq 0).1[i]'h
      else a (i - (seq 0).1.length)
    have hpref : ∀ n, (seq n).1 = List.ofFn (fun i : Fin ((seq 0).1.length + n) => g i) := by
      intro n
      induction n with
      | zero =>
        apply List.ext_getElem
        · simp
        · intro i h1 h2
          simp [g, h1]
      | succ n ih =>
        rw [ha n, ih]
        apply List.ext_getElem
        · simp [Nat.add_assoc]
        · intro i h1 h2
          simp only [List.getElem_ofFn]
          by_cases hlt : i < (seq 0).1.length + n
          · rw [List.getElem_append_left (by simp [hlt])]
            simp
          · have heq : i = (seq 0).1.length + n := by
              simp only [List.length_ofFn] at h2; omega
            subst heq
            rw [List.getElem_append_right (by simp)]
            have h0 : ¬ ((seq 0).1.length + n < (seq 0).1.length) := by omega
            simp [g, h0]
    refine ⟨g, fun d => ?_⟩
    have hmem : T (seq d).1 := (seq d).2
    rw [hpref d] at hmem
    refine hT _ _ ?_ hmem
    refine ⟨List.ofFn (fun i : Fin (seq 0).1.length => g (d + i.1)), ?_⟩
    apply List.ext_getElem
    · simp [Nat.add_comm]
    · intro i h1 h2
      simp only [List.getElem_ofFn]
      by_cases hi : i < d
      · rw [List.getElem_append_left (by simp [hi])]
        simp
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_ofFn, List.getElem_ofFn]
        congr 1; omega
  · intro hwf ⟨f, hf⟩
    rw [wellFounded_iff_isEmpty_descending_chain] at hwf
    refine hwf.false ⟨fun d => ⟨List.ofFn (fun i : Fin d => f i), hf d⟩, fun d => ⟨f d, ?_⟩⟩
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_ofFn]
      by_cases hi : i < d
      · rw [List.getElem_append_left (by simp [hi])]
        simp
      · have heq : i = d := by simp only [List.length_ofFn] at h1; omega
        subst heq
        rw [List.getElem_append_right (by simp)]
        simp

end CFree
