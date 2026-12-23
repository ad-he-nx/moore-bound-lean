module
-- Adapted from Qiyuan (Alex) Gu’s CFree for Lean 4.35.0. See NOTICE.md and licenses/Apache-2.0.txt.

public import CFree.Theorem2.RecordSystem
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Tactic

@[expose] public section

set_option backward.privateInPublic true


/-!
# Section 5.1–5.2: Clique Out-Edge Encoding and Finite Connected Forbidden Graphs

This module formalizes Sections 5.1–5.2 of the proof:
- Parameters `outEdgeBound` (`N`), `cliqueSize` (`m = N + 2`), and strictly increasing weight
  sequences `weight M j` summing to `N` whose unordered multisets uniquely determine `j`.
- General positive diagrams `PosDiagram` and finite graph family generation `PosDiagram.toFinGraphs`,
  showing `AvoidsFin D.toFinGraphs G ↔ ¬ D.Realized G` and preservation of connectedness/edges.
- Primitive recursive encoding `encodeRawMachine` (with `Primrec encodeRawMachine`) and
  `encodeMachine M`, producing finite lists of finite connected graphs with edges.
- **Lemma 5.1**: `AvoidsFin (encodeMachine M) G ↔ SatisfiesRules M G`, compatible `readRecordSystem`,
  and `recordEmbOfCopy` from any `SimpleGraph.Copy`.
- **Section 5.2 main theorems**:
  - `hasStrongUniversal_encodeMachine`: countable `InfRun M` implies `HasStrongUniversal (encodeMachine M)`.
  - `not_hasWeakUniversal_encodeMachine`: `2^{ℵ₀}` runs with distinct arrow streams implies
    `¬ HasWeakUniversal (encodeMachine M)`.
-/

namespace CFree

open SimpleGraph

/-! ### Section 5.1.1: Parameters and Weights -/

/-- Upper bound `p = M.numRegs + 3 ≥ max_j recArity M j`. -/
def weightBound (M : CounterMachine) : ℕ := M.numRegs + 3

/-- Raw out-edge bound `N = 10 * (R + 3 + L + 1)^2` written with multiplication for `Primrec`. -/
def rawOutEdgeBound (R L : ℕ) : ℕ :=
  10 * (R + 3 + L + 1) * (R + 3 + L + 1)

/-- Out-edge bound `N = 10 * (p + L + 1)^2`. -/
def outEdgeBound (M : CounterMachine) : ℕ :=
  10 * (weightBound M + M.arrows.length + 1) ^ 2

lemma rawOutEdgeBound_eq (M : CounterMachine) :
    rawOutEdgeBound M.numRegs M.arrows.length = outEdgeBound M := by
  unfold rawOutEdgeBound outEdgeBound weightBound
  ring

/-- Raw clique size `m = N + 2`. -/
def rawCliqueSize (R L : ℕ) : ℕ := rawOutEdgeBound R L + 2

/-- Clique size `m = N + 2`. -/
def cliqueSize (M : CounterMachine) : ℕ := outEdgeBound M + 2

lemma rawCliqueSize_eq (M : CounterMachine) :
    rawCliqueSize M.numRegs M.arrows.length = cliqueSize M := by
  simp [rawCliqueSize, cliqueSize, rawOutEdgeBound_eq]

lemma outEdgeBound_ge (M : CounterMachine) : 160 ≤ outEdgeBound M := by
  unfold outEdgeBound weightBound
  have h4 : 4 ≤ M.numRegs + 3 + M.arrows.length + 1 := by omega
  have hsq : 16 ≤ (M.numRegs + 3 + M.arrows.length + 1) ^ 2 := by
    calc 16 = 4 ^ 2 := by norm_num
      _ ≤ (M.numRegs + 3 + M.arrows.length + 1) ^ 2 := Nat.pow_le_pow_left h4 2
  omega

lemma cliqueSize_ge (M : CounterMachine) : 162 ≤ cliqueSize M := by
  unfold cliqueSize
  have := outEdgeBound_ge M
  omega

/-- Raw weight of position `k` in an arity-`r` record with label index `jv`. -/
def rawWeight (R L r jv k : ℕ) : ℕ :=
  if k < r - 2 then k + 1
  else if k = r - 2 then r + jv
  else rawOutEdgeBound R L - ((r - 2) * (r - 1) / 2 + (r + jv))

/-- Closed-form prefix sum of `rawWeight R L r jv i` for `i < k`. -/
def rawWeightPrefix (R L r jv k : ℕ) : ℕ :=
  if k ≤ r - 2 then k * (k + 1) / 2
  else if k = r - 1 then (r - 2) * (r - 1) / 2 + (r + jv)
  else rawOutEdgeBound R L

/-- Weight sequence `weight M j : Fin (recArity M j) → ℕ` for arrow `j`. -/
def weight (M : CounterMachine) (j : Fin M.arrows.length) (k : Fin (recArity M j)) : ℕ :=
  rawWeight M.numRegs M.arrows.length (recArity M j) j.1 k.1

private lemma prefix_lt_outEdgeBound (R L r jv : ℕ) (hr : r ≤ R + 3) (hj : jv < L) :
    (r - 2) * (r - 1) / 2 + (r + jv) + (r + jv) < rawOutEdgeBound R L := by
  unfold rawOutEdgeBound
  have h1 : (r - 2) * (r - 1) / 2 ≤ (R + 3) * (R + 3) := by
    calc (r - 2) * (r - 1) / 2 ≤ (r - 2) * (r - 1) := Nat.div_le_self _ _
      _ ≤ (R + 3) * (R + 3) := Nat.mul_le_mul (by omega) (by omega)
  have h2 : r + jv ≤ R + 3 + L := by omega
  nlinarith

lemma rawWeightPrefix_zero (R L r jv : ℕ) :
    rawWeightPrefix R L r jv 0 = 0 := by
  simp [rawWeightPrefix]

lemma rawWeightPrefix_succ (R L r jv k : ℕ) (hr2 : 2 ≤ r) (hr : r ≤ R + 3)
    (hj : jv < L) (hk : k < r) :
    rawWeightPrefix R L r jv (k + 1) =
      rawWeightPrefix R L r jv k + rawWeight R L r jv k := by
  have hltN := prefix_lt_outEdgeBound R L r jv hr hj
  unfold rawWeightPrefix rawWeight
  by_cases h1 : k < r - 2
  · have hle1 : k ≤ r - 2 := le_of_lt h1
    have hle2 : k + 1 ≤ r - 2 := h1
    simp only [h1, hle1, hle2, ↓reduceIte]
    have hmul : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by ring
    rw [hmul, Nat.add_mul_div_left _ _ (by omega)]
  · by_cases h2 : k = r - 2
    · subst h2
      have hb : r - 2 + 1 = r - 1 := by omega
      have hnot : ¬ (r - 1 ≤ r - 2) := by omega
      have hc : r - 2 ≤ r - 2 := le_rfl
      have hd : ¬ (r - 2 < r - 2) := Nat.lt_irrefl _
      simp only [hb, hnot, hc, hd, ↓reduceIte]
    · have h3 : k = r - 1 := by omega
      subst h3
      have ha : ¬ (r - 1 + 1 ≤ r - 2) := by omega
      have hb : ¬ (r - 1 + 1 = r - 1) := by omega
      have hc : ¬ (r - 1 ≤ r - 2) := by omega
      have hd : ¬ (r - 1 < r - 2) := by omega
      have he : ¬ (r - 1 = r - 2) := by omega
      simp only [ha, hb, hc, hd, he, ↓reduceIte]
      omega

lemma rawWeightPrefix_full (R L r jv : ℕ) (hr2 : 2 ≤ r) :
    rawWeightPrefix R L r jv r = rawOutEdgeBound R L := by
  unfold rawWeightPrefix
  have h1 : ¬ (r ≤ r - 2) := by omega
  have h2 : r ≠ r - 1 := by omega
  simp [h1, h2]

lemma weight_pos (M : CounterMachine) (j : Fin M.arrows.length) (k : Fin (recArity M j)) :
    0 < weight M j k := by
  have hr2 := two_le_recArity M j
  have hr := recArity_le M j
  have hltN := prefix_lt_outEdgeBound M.numRegs M.arrows.length (recArity M j) j.1 hr j.2
  unfold weight rawWeight
  split_ifs <;> omega

lemma weight_strictMono (M : CounterMachine) (j : Fin M.arrows.length) :
    StrictMono (weight M j) := by
  intro k₁ k₂ hlt
  have hr2 := two_le_recArity M j
  have hr := recArity_le M j
  have hltN := prefix_lt_outEdgeBound M.numRegs M.arrows.length (recArity M j) j.1 hr j.2
  have hk₁ := k₁.2
  have hk₂ := k₂.2
  have hval : k₁.1 < k₂.1 := hlt
  unfold weight rawWeight
  split_ifs <;> omega

lemma sum_weight (M : CounterMachine) (j : Fin M.arrows.length) :
    ∑ k : Fin (recArity M j), weight M j k = outEdgeBound M := by
  have hr2 := two_le_recArity M j
  have hr := recArity_le M j
  have hsum : ∀ n : ℕ, n ≤ recArity M j →
      ∑ i ∈ Finset.range n, rawWeight M.numRegs M.arrows.length (recArity M j) j.1 i =
        rawWeightPrefix M.numRegs M.arrows.length (recArity M j) j.1 n := by
    intro n hn
    induction n with
    | zero => simp [rawWeightPrefix_zero]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih (by omega),
        rawWeightPrefix_succ _ _ _ _ n hr2 hr j.2 (by omega)]
  unfold weight
  rw [Fin.sum_univ_eq_sum_range (fun i => rawWeight M.numRegs M.arrows.length (recArity M j) j.1 i)]
  rw [hsum (recArity M j) le_rfl, rawWeightPrefix_full _ _ _ _ hr2, rawOutEdgeBound_eq]

private lemma strictMono_fin_id {n : ℕ} {e : Fin n ≃ Fin n} (he : StrictMono e) :
    ∀ i : Fin n, e i = i := by
  have hle : ∀ (i : ℕ) (hi : i < n), i ≤ (e ⟨i, hi⟩).1 := by
    intro i
    induction i with
    | zero => intro _; omega
    | succ i ih =>
      intro hi
      have hprev := ih (by omega)
      have hlt : (e ⟨i, by omega⟩).1 < (e ⟨i + 1, hi⟩).1 :=
        he (show (⟨i, by omega⟩ : Fin n) < ⟨i + 1, hi⟩ from Nat.lt_succ_self i)
      omega
  have hsymm : StrictMono e.symm := by
    intro a b hab
    by_contra hnot
    have hge : e.symm b ≤ e.symm a := le_of_not_gt hnot
    have := he.monotone hge
    simp only [Equiv.apply_symm_apply] at this
    exact not_lt_of_ge this hab
  have hle' : ∀ (j : ℕ) (hj : j < n), j ≤ (e.symm ⟨j, hj⟩).1 := by
    intro j
    induction j with
    | zero => intro _; omega
    | succ j ih =>
      intro hj
      have hprev := ih (by omega)
      have hlt : (e.symm ⟨j, by omega⟩).1 < (e.symm ⟨j + 1, hj⟩).1 :=
        hsymm (show (⟨j, by omega⟩ : Fin n) < ⟨j + 1, hj⟩ from Nat.lt_succ_self j)
      omega
  intro i
  have h1 : i.1 ≤ (e i).1 := hle i.1 i.2
  have h2 : (e i).1 ≤ i.1 := by simpa using hle' (e i).1 (e i).2
  exact Fin.ext (le_antisymm h2 h1)

lemma strictMono_eq_of_comp_equiv {n₁ n₂ : ℕ} {f : Fin n₁ → ℕ} {g : Fin n₂ → ℕ}
    (hf : StrictMono f) (hg : StrictMono g) (e : Fin n₁ ≃ Fin n₂)
    (h : ∀ i, f i = g (e i)) :
    ∃ hn : n₁ = n₂, ∀ i : Fin n₁, e i = i.cast hn := by
  have hn : n₁ = n₂ := by
    have := Fintype.card_congr e
    simpa using this
  subst hn
  refine ⟨rfl, strictMono_fin_id ?_⟩
  intro a b hab
  have hlt : g (e a) < g (e b) := by rw [← h a, ← h b]; exact hf hab
  by_contra hnot
  have := hg.monotone (le_of_not_gt hnot)
  exact not_lt_of_ge this hlt

/-- If two weight sequences are related by a bijection, they have the same arrow label `j` and the
bijection is the identity on indices. -/
lemma weight_equiv_unique {M : CounterMachine} {j₁ j₂ : Fin M.arrows.length}
    (e : Fin (recArity M j₁) ≃ Fin (recArity M j₂))
    (h : ∀ k, weight M j₁ k = weight M j₂ (e k)) :
    j₁ = j₂ ∧ ∀ k : Fin (recArity M j₁), (e k).1 = k.1 := by
  rcases strictMono_eq_of_comp_equiv (weight_strictMono M j₁) (weight_strictMono M j₂) e h with
    ⟨hr_eq, he_id⟩
  have hr2 := two_le_recArity M j₁
  have hwk := h ⟨recArity M j₁ - 2, by omega⟩
  rw [he_id ⟨recArity M j₁ - 2, by omega⟩] at hwk
  unfold weight rawWeight at hwk
  simp only [Fin.val_cast] at hwk
  have heq2 : recArity M j₁ - 2 = recArity M j₂ - 2 := by omega
  simp only [heq2, lt_self_iff_false, ↓reduceIte] at hwk
  have hj : j₁ = j₂ := Fin.ext (by omega)
  exact ⟨hj, fun i => by simp [he_id i]⟩

/-- The unordered multiset of weights uniquely determines the arrow label `j`. -/
theorem weight_multiset_unique {M : CounterMachine} {j₁ j₂ : Fin M.arrows.length}
    (h : (Finset.univ.val.map (weight M j₁) : Multiset ℕ) =
         Finset.univ.val.map (weight M j₂)) : j₁ = j₂ := by
  have hcard : recArity M j₁ = recArity M j₂ := by
    have hc := congrArg Multiset.card h
    simp only [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin] at hc
    exact hc
  have hmem : ∀ k : Fin (recArity M j₁), ∃ k' : Fin (recArity M j₂), weight M j₁ k = weight M j₂ k' := by
    intro k
    have hm : weight M j₁ k ∈ (Finset.univ.val.map (weight M j₂) : Multiset ℕ) := by
      rw [← h]
      exact Multiset.mem_map_of_mem _ (Finset.mem_univ k)
    rcases Multiset.mem_map.mp hm with ⟨k', _, hk'⟩
    exact ⟨k', hk'.symm⟩
  choose f hf using hmem
  have hfinj : Function.Injective f := by
    intro a b hab
    have : weight M j₁ a = weight M j₁ b := by rw [hf a, hf b, hab]
    exact (weight_strictMono M j₁).injective this
  have hfbij : Function.Bijective f := by
    refine ⟨hfinj, ?_⟩
    have hc : Fintype.card (Fin (recArity M j₁)) = Fintype.card (Fin (recArity M j₂)) := by
      simp [hcard]
    exact (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, hc⟩ |>.2
  exact (weight_equiv_unique (Equiv.ofBijective f hfbij) hf).1

/-! ### Section 5.1.2: Positive Diagrams and Primitive Recursive Graph Family Generation -/

/-- Raw representation of a positive diagram: `(nv, edges, neqs)` using natural-number vertex IDs. -/
abbrev RawDiagram : Type := ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)

/-- A concrete positive diagram on `Fin nv` specifying required edges and required non-equalities. -/
structure PosDiagram where
  nv : ℕ
  edges : List (Fin nv × Fin nv)
  neqs : List (Fin nv × Fin nv)

namespace PosDiagram

/-- Underlying simple graph on `Fin D.nv` formed by the required edges of `D`. -/
def baseGraph (D : PosDiagram) : SimpleGraph (Fin D.nv) where
  Adj u v := u ≠ v ∧ ((u, v) ∈ D.edges ∨ (v, u) ∈ D.edges)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- `D` is realized in `G` if there is a map `φ : Fin D.nv → V` sending all required edges to edges
of `G` and all required non-equalities to distinct vertices. -/
def Realized (D : PosDiagram) {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ φ : Fin D.nv → V,
    (∀ e ∈ D.edges, G.Adj (φ e.1) (φ e.2)) ∧
    (∀ p ∈ D.neqs, φ p.1 ≠ φ p.2)

/-- Convert a `PosDiagram` to its raw natural-number tuple `(nv, edges, neqs)`. -/
def toRaw (D : PosDiagram) : RawDiagram :=
  (D.nv, D.edges.map fun e => (e.1.1, e.2.1), D.neqs.map fun p => (p.1.1, p.2.1))

/-- Validity predicate for a `RawDiagram`: all vertex indices are `< nv`. -/
def RawValid (D : RawDiagram) : Prop :=
  (∀ e ∈ D.2.1, e.1 < D.1 ∧ e.2 < D.1) ∧
  (∀ p ∈ D.2.2, p.1 < D.1 ∧ p.2 < D.1)

/-- Convert a valid `RawDiagram` into a `PosDiagram`. -/
def ofRaw (D : RawDiagram) (h : RawValid D) : PosDiagram where
  nv := D.1
  edges := D.2.1.attach.map fun ⟨e, he⟩ => (⟨e.1, (h.1 e he).1⟩, ⟨e.2, (h.1 e he).2⟩)
  neqs := D.2.2.attach.map fun ⟨p, hp⟩ => (⟨p.1, (h.2 p hp).1⟩, ⟨p.2, (h.2 p hp).2⟩)

lemma toRaw_ofRaw (D : RawDiagram) (h : RawValid D) : (ofRaw D h).toRaw = D := by
  rcases D with ⟨nv, es, ns⟩
  simp only [toRaw, ofRaw, List.map_map, Prod.mk.injEq, true_and]
  constructor
  · apply List.ext_getElem
    · simp
    · intro i h1 h2; simp
  · apply List.ext_getElem
    · simp
    · intro i h1 h2; simp

lemma mem_edges_ofRaw {D : RawDiagram} (h : RawValid D) (u v : Fin (ofRaw D h).nv) :
    (u, v) ∈ (ofRaw D h).edges ↔ (u.1, v.1) ∈ D.2.1 := by
  change (u, v) ∈ D.2.1.attach.map (fun ⟨e, he⟩ => (⟨e.1, (h.1 e he).1⟩, ⟨e.2, (h.1 e he).2⟩)) ↔ _
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨⟨a, b⟩, hab⟩, _, heq⟩
    simp only [Prod.mk.injEq, Fin.ext_iff] at heq
    rcases heq with ⟨ha, hb⟩
    rw [← ha, ← hb]
    exact hab
  · intro hmem
    exact ⟨⟨(u.1, v.1), hmem⟩, List.mem_attach _ _, by apply Prod.ext <;> exact Fin.ext rfl⟩

lemma mem_neqs_ofRaw {D : RawDiagram} (h : RawValid D) (u v : Fin (ofRaw D h).nv) :
    (u, v) ∈ (ofRaw D h).neqs ↔ (u.1, v.1) ∈ D.2.2 := by
  change (u, v) ∈ D.2.2.attach.map (fun ⟨p, hp⟩ => (⟨p.1, (h.2 p hp).1⟩, ⟨p.2, (h.2 p hp).2⟩)) ↔ _
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨⟨a, b⟩, hab⟩, _, heq⟩
    simp only [Prod.mk.injEq, Fin.ext_iff] at heq
    rcases heq with ⟨ha, hb⟩
    rw [← ha, ← hb]
    exact hab
  · intro hmem
    exact ⟨⟨(u.1, v.1), hmem⟩, List.mem_attach _ _, by apply Prod.ext <;> exact Fin.ext rfl⟩

end PosDiagram

/-! #### Primitive Recursive Combinators for Lists -/

/-- `listAll f l`: `true` iff `f x = true` for all `x ∈ l` (written via `foldl` for `Primrec`). -/
def listAll {α : Type*} (f : α → Bool) (l : List α) : Bool :=
  l.foldl (fun acc x => acc && f x) true

/-- `listAny f l`: `true` iff `f x = true` for some `x ∈ l` (written via `foldl` for `Primrec`). -/
def listAny {α : Type*} (f : α → Bool) (l : List α) : Bool :=
  l.foldl (fun acc x => acc || f x) false

lemma listAll_eq_true {α : Type*} (f : α → Bool) (l : List α) :
    listAll f l = true ↔ ∀ x ∈ l, f x = true := by
  have aux : ∀ (init : Bool) (xs : List α),
      xs.foldl (fun acc x => acc && f x) init = true ↔ init = true ∧ ∀ x ∈ xs, f x = true := by
    intro init xs
    induction xs generalizing init with
    | nil => simp
    | cons a xs ih =>
      simp only [List.foldl_cons, ih, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp]
      tauto
  simpa [listAll] using aux true l

lemma listAny_eq_true {α : Type*} (f : α → Bool) (l : List α) :
    listAny f l = true ↔ ∃ x ∈ l, f x = true := by
  have aux : ∀ (init : Bool) (xs : List α),
      xs.foldl (fun acc x => acc || f x) init = true ↔ init = true ∨ ∃ x ∈ xs, f x = true := by
    intro init xs
    induction xs generalizing init with
    | nil => simp
    | cons a xs ih =>
      simp only [List.foldl_cons, ih, Bool.or_eq_true, List.mem_cons]
      constructor
      · rintro ((h | h) | ⟨x, hx, hfx⟩)
        · exact Or.inl h
        · exact Or.inr ⟨a, Or.inl rfl, h⟩
        · exact Or.inr ⟨x, Or.inr hx, hfx⟩
      · rintro (h | ⟨x, rfl | hx, hfx⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr hfx)
        · exact Or.inr ⟨x, hx, hfx⟩
  simpa [listAny] using aux false l

lemma primrec_listAll {α β : Type*} [Primcodable α] [Primcodable β]
    {l : α → List β} {f : α → β → Bool} (hl : Primrec l) (hf : Primrec₂ f) :
    Primrec fun a => listAll (f a) (l a) := by
  unfold listAll
  exact Primrec.list_foldl hl (Primrec.const true)
    ((Primrec.and.comp (Primrec.fst.comp Primrec.snd)
      (hf.comp Primrec.fst (Primrec.snd.comp Primrec.snd))).to₂)

lemma primrec_listAny {α β : Type*} [Primcodable α] [Primcodable β]
    {l : α → List β} {f : α → β → Bool} (hl : Primrec l) (hf : Primrec₂ f) :
    Primrec fun a => listAny (f a) (l a) := by
  unfold listAny
  exact Primrec.list_foldl hl (Primrec.const false)
    ((Primrec.or.comp (Primrec.fst.comp Primrec.snd)
      (hf.comp Primrec.fst (Primrec.snd.comp Primrec.snd))).to₂)

/-- `listGetDNat l i`: `i`-th element of `l : List ℕ` or `0` if out of bounds. -/
def listGetDNat (l : List ℕ) (i : ℕ) : ℕ :=
  (l[i]?).getD 0

lemma primrec_listGetDNat : Primrec₂ listGetDNat := by
  unfold listGetDNat
  exact (Primrec.option_getD.comp
    (Primrec.list_getElem?.comp Primrec.fst Primrec.snd) (Primrec.const 0)).to₂

/-- All lists of length `n` with entries `< k`. -/
def allLists (k : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | n + 1 => (allLists k n).flatMap fun l => (List.range k).map fun x => x :: l

lemma mem_allLists {k n : ℕ} {l : List ℕ} :
    l ∈ allLists k n ↔ l.length = n ∧ ∀ x ∈ l, x < k := by
  induction n generalizing l with
  | zero =>
    simp only [allLists, List.mem_singleton, List.length_eq_zero_iff]
    constructor
    · rintro rfl; exact ⟨rfl, by simp⟩
    · rintro ⟨rfl, _⟩; rfl
  | succ n ih =>
    simp only [allLists, List.mem_flatMap, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨l', hl', x, hx, rfl⟩
      rcases ih.mp hl' with ⟨hlen, hall⟩
      refine ⟨by simp [hlen], ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact hx
      · exact hall y hy'
    · rintro ⟨hlen, hall⟩
      cases l with
      | nil => simp at hlen
      | cons x xs =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        refine ⟨xs, ih.mpr ⟨hlen, fun y hy => hall y (List.mem_cons_of_mem x hy)⟩,
          x, hall x (List.mem_cons_self), rfl⟩

lemma primrec_allLists : Primrec₂ allLists := by
  have h : (fun p : ℕ × ℕ => allLists p.1 p.2) =
      fun p => Nat.rec ([[]] : List (List ℕ))
        (fun _ ih => ih.flatMap fun l => (List.range p.1).map fun x => x :: l) p.2 := by
    funext ⟨k, n⟩
    induction n with
    | zero => rfl
    | succ n ih => simp only [allLists, ih]
  rw [Primrec₂, h]
  have hstep : Primrec (fun q : (ℕ × ℕ) × (ℕ × List (List ℕ)) =>
      q.2.2.flatMap fun l => (List.range q.1.1).map fun x => x :: l) := by
    refine Primrec.list_flatMap (Primrec.snd.comp Primrec.snd) ?_
    have hinner : Primrec (fun r : ((ℕ × ℕ) × (ℕ × List (List ℕ))) × List ℕ =>
        (List.range r.1.1.1).map fun x => x :: r.2) := by
      refine Primrec.list_map
        (Primrec.list_range.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))) ?_
      exact (Primrec.list_cons.comp Primrec.snd (Primrec.snd.comp Primrec.fst)).to₂
    exact hinner.to₂
  exact Primrec.nat_rec' (Primrec.snd (α := ℕ) (β := ℕ))
    (Primrec.const (α := ℕ × ℕ) ([[]] : List (List ℕ))) hstep.to₂

/-- Check whether `f : List ℕ` represents a valid surjective quotient of a raw diagram onto `Fin k`:
surjective onto `0 .. k - 1`, no edge becomes a self-loop, no `neq` is identified. -/
def validQuotient (edges neqs : List (ℕ × ℕ)) (k : ℕ) (f : List ℕ) : Bool :=
  listAll (fun c => listAny (fun x => x == c) f) (List.range k) &&
  listAll (fun e => !(listGetDNat f e.1 == listGetDNat f e.2)) edges &&
  listAll (fun p => !(listGetDNat f p.1 == listGetDNat f p.2)) neqs

/-- Build the raw adjacency matrix `(k, bs) : ℕ × List Bool` of the quotient graph determined by
`edges` and vertex assignment `f : List ℕ`. -/
def buildRawGraph (edges : List (ℕ × ℕ)) (k : ℕ) (f : List ℕ) : ℕ × List Bool :=
  (k, (List.range k).flatMap fun i => (List.range k).map fun j =>
    listAny (fun e =>
      (listGetDNat f e.1 == i && listGetDNat f e.2 == j) ||
      (listGetDNat f e.1 == j && listGetDNat f e.2 == i)) edges)

/-- Generate all raw graphs `(k, bs)` from a `RawDiagram`. -/
def rawDiagramToRawGraphs (D : RawDiagram) : List (ℕ × List Bool) :=
  (List.range (D.1 + 1)).flatMap fun k =>
    (allLists k D.1).flatMap fun f =>
      bif validQuotient D.2.1 D.2.2 k f then [buildRawGraph D.2.1 k f] else []

/-- Convert a valid raw graph to a singleton `List FinGraph` (empty if invalid). -/
def rawGraphToFinGraphList (p : ℕ × List Bool) : List FinGraph :=
  if h : FinGraph.validRaw p = true then [FinGraph.ofRaw ⟨p, h⟩] else []

/-- Generate the finite list of `FinGraph`s from a `RawDiagram`. -/
def rawDiagramToFinGraphs (D : RawDiagram) : List FinGraph :=
  (rawDiagramToRawGraphs D).flatMap rawGraphToFinGraphList

/-- The finite family of forbidden `FinGraph`s realizing a `PosDiagram`. -/
def PosDiagram.toFinGraphs (D : PosDiagram) : List FinGraph :=
  rawDiagramToFinGraphs D.toRaw

/-! #### Primitive Recursiveness of `rawDiagramToFinGraphs` -/

lemma primrec_validQuotient :
    Primrec fun q : (List (ℕ × ℕ) × List (ℕ × ℕ)) × (ℕ × List ℕ) =>
      validQuotient q.1.1 q.1.2 q.2.1 q.2.2 := by
  unfold validQuotient
  have h1 : Primrec fun q : (List (ℕ × ℕ) × List (ℕ × ℕ)) × (ℕ × List ℕ) =>
      listAll (fun c => listAny (fun x => x == c) q.2.2) (List.range q.2.1) := by
    refine primrec_listAll (Primrec.list_range.comp (Primrec.fst.comp Primrec.snd)) ?_
    have hi : Primrec fun qc : ((List (ℕ × ℕ) × List (ℕ × ℕ)) × (ℕ × List ℕ)) × ℕ =>
        listAny (fun x => x == qc.2) qc.1.2.2 := by
      refine primrec_listAny (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) ?_
      exact (Primrec.beq.comp Primrec.snd (Primrec.snd.comp Primrec.fst)).to₂
    exact hi.to₂
  have h2 : Primrec fun q : (List (ℕ × ℕ) × List (ℕ × ℕ)) × (ℕ × List ℕ) =>
      listAll (fun e => !(listGetDNat q.2.2 e.1 == listGetDNat q.2.2 e.2)) q.1.1 := by
    refine primrec_listAll (Primrec.fst.comp Primrec.fst) ?_
    exact (Primrec.not.comp (Primrec.beq.comp
      (primrec_listGetDNat.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.fst.comp Primrec.snd))
      (primrec_listGetDNat.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.snd.comp Primrec.snd)))).to₂
  have h3 : Primrec fun q : (List (ℕ × ℕ) × List (ℕ × ℕ)) × (ℕ × List ℕ) =>
      listAll (fun p => !(listGetDNat q.2.2 p.1 == listGetDNat q.2.2 p.2)) q.1.2 := by
    refine primrec_listAll (Primrec.snd.comp Primrec.fst) ?_
    exact (Primrec.not.comp (Primrec.beq.comp
      (primrec_listGetDNat.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.fst.comp Primrec.snd))
      (primrec_listGetDNat.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.snd.comp Primrec.snd)))).to₂
  exact Primrec.and.comp (Primrec.and.comp h1 h2) h3

lemma primrec_buildRawGraph :
    Primrec fun q : List (ℕ × ℕ) × (ℕ × List ℕ) =>
      buildRawGraph q.1 q.2.1 q.2.2 := by
  unfold buildRawGraph
  refine Primrec.pair (Primrec.fst.comp Primrec.snd) ?_
  refine Primrec.list_flatMap (Primrec.list_range.comp (Primrec.fst.comp Primrec.snd)) ?_
  have hrow : Primrec fun qi : (List (ℕ × ℕ) × (ℕ × List ℕ)) × ℕ =>
      (List.range qi.1.2.1).map fun j =>
        listAny (fun e =>
          (listGetDNat qi.1.2.2 e.1 == qi.2 && listGetDNat qi.1.2.2 e.2 == j) ||
          (listGetDNat qi.1.2.2 e.1 == j && listGetDNat qi.1.2.2 e.2 == qi.2)) qi.1.1 := by
    refine Primrec.list_map
      (Primrec.list_range.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))) ?_
    have hcell : Primrec fun qij : ((List (ℕ × ℕ) × (ℕ × List ℕ)) × ℕ) × ℕ =>
        listAny (fun e =>
          (listGetDNat qij.1.1.2.2 e.1 == qij.1.2 && listGetDNat qij.1.1.2.2 e.2 == qij.2) ||
          (listGetDNat qij.1.1.2.2 e.1 == qij.2 && listGetDNat qij.1.1.2.2 e.2 == qij.1.2))
          qij.1.1.1 := by
      refine primrec_listAny (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) ?_
      have hf : Primrec fun qije : (((List (ℕ × ℕ) × (ℕ × List ℕ)) × ℕ) × ℕ) × (ℕ × ℕ) =>
          qije.1.1.1.2.2 :=
        Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
      have hi : Primrec fun qije : (((List (ℕ × ℕ) × (ℕ × List ℕ)) × ℕ) × ℕ) × (ℕ × ℕ) =>
          qije.1.1.2 :=
        Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
      have hj : Primrec fun qije : (((List (ℕ × ℕ) × (ℕ × List ℕ)) × ℕ) × ℕ) × (ℕ × ℕ) =>
          qije.1.2 :=
        Primrec.snd.comp Primrec.fst
      have he1 : Primrec fun qije : (((List (ℕ × ℕ) × (ℕ × List ℕ)) × ℕ) × ℕ) × (ℕ × ℕ) =>
          listGetDNat qije.1.1.1.2.2 qije.2.1 :=
        primrec_listGetDNat.comp hf (Primrec.fst.comp Primrec.snd)
      have he2 : Primrec fun qije : (((List (ℕ × ℕ) × (ℕ × List ℕ)) × ℕ) × ℕ) × (ℕ × ℕ) =>
          listGetDNat qije.1.1.1.2.2 qije.2.2 :=
        primrec_listGetDNat.comp hf (Primrec.snd.comp Primrec.snd)
      exact (Primrec.or.comp
        (Primrec.and.comp (Primrec.beq.comp he1 hi) (Primrec.beq.comp he2 hj))
        (Primrec.and.comp (Primrec.beq.comp he1 hj) (Primrec.beq.comp he2 hi))).to₂
    exact hcell.to₂
  exact hrow.to₂

lemma primrec_rawDiagramToRawGraphs : Primrec rawDiagramToRawGraphs := by
  unfold rawDiagramToRawGraphs
  refine Primrec.list_flatMap
    (Primrec.list_range.comp (Primrec.nat_add.comp Primrec.fst (Primrec.const 1))) ?_
  have hmid : Primrec fun dk : RawDiagram × ℕ =>
      (allLists dk.2 dk.1.1).flatMap fun f =>
        bif validQuotient dk.1.2.1 dk.1.2.2 dk.2 f then [buildRawGraph dk.1.2.1 dk.2 f] else [] := by
    refine Primrec.list_flatMap
      (primrec_allLists.comp Primrec.snd (Primrec.fst.comp Primrec.fst)) ?_
    have hbody : Primrec fun dkf : (RawDiagram × ℕ) × List ℕ =>
        bif validQuotient dkf.1.1.2.1 dkf.1.1.2.2 dkf.1.2 dkf.2 then
          [buildRawGraph dkf.1.1.2.1 dkf.1.2 dkf.2]
        else [] := by
      refine Primrec.cond ?_ ?_ (Primrec.const [])
      · exact primrec_validQuotient.comp
          (Primrec.pair (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
            (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd))
      · exact Primrec.list_cons.comp
          (primrec_buildRawGraph.comp
            (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
              (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd)))
          (Primrec.const [])
    exact hbody.to₂
  exact hmid.to₂

lemma primrec_rawGraphToFinGraphList : Primrec rawGraphToFinGraphList := by
  have hpred : PrimrecPred (fun p : ℕ × List Bool => FinGraph.validRaw p = true) := by
    rw [PrimrecPred]
    simpa [decide_eq_true_eq] using FinGraph.primrec_validRaw
  have hofRaw : Primrec (fun s : { p : ℕ × List Bool // FinGraph.validRaw p = true } =>
      FinGraph.ofRaw s) :=
    @Primrec.of_equiv_symm { p : ℕ × List Bool // FinGraph.validRaw p = true } _ FinGraph
      FinGraph.rawEquiv
  let emptyRaw : { p : ℕ × List Bool // FinGraph.validRaw p = true } :=
    ⟨(0, []), by simp [FinGraph.validRaw]⟩
  let toValidSub : ℕ × List Bool → { p : ℕ × List Bool // FinGraph.validRaw p = true } := fun p =>
    if h : FinGraph.validRaw p = true then ⟨p, h⟩ else emptyRaw
  have htoValidSub : Primrec toValidSub := by
    have hval : Primrec (fun p => (toValidSub p).1) := by
      have : (fun p => (toValidSub p).1) = fun p =>
          if FinGraph.validRaw p = true then p else emptyRaw.1 := by
        funext p; dsimp only [toValidSub]; split_ifs <;> rfl
      rw [this]
      exact Primrec.ite hpred Primrec.id (Primrec.const emptyRaw.1)
    exact Primrec.subtype_mk hval
  have heq : rawGraphToFinGraphList = fun p =>
      if FinGraph.validRaw p = true then [FinGraph.ofRaw (toValidSub p)] else [] := by
    funext p
    unfold rawGraphToFinGraphList
    dsimp only [toValidSub]
    split_ifs <;> rfl
  rw [heq]
  exact Primrec.ite hpred
    (Primrec.list_cons.comp (hofRaw.comp htoValidSub) (Primrec.const []))
    (Primrec.const [])

theorem primrec_rawDiagramToFinGraphs : Primrec rawDiagramToFinGraphs := by
  unfold rawDiagramToFinGraphs
  exact Primrec.list_flatMap primrec_rawDiagramToRawGraphs
    (primrec_rawGraphToFinGraphList.comp Primrec.snd).to₂

/-! #### Semantics and Connectedness of `PosDiagram.toFinGraphs` -/

private lemma list_flatMap_eq_flatten_map {α β : Type*} (l : List α) (f : α → List β) :
    l.flatMap f = (l.map f).flatten := by
  induction l with
  | nil => rfl
  | cons a xs ih => simp [ih]

private lemma buildRawGraph_getD (edges : List (ℕ × ℕ)) (k : ℕ) (f : List ℕ)
    (i j : ℕ) (hi : i < k) (hj : j < k) (d : Bool) :
    (buildRawGraph edges k f).2.getD (i * k + j) d =
      listAny (fun e =>
        (listGetDNat f e.1 == i && listGetDNat f e.2 == j) ||
        (listGetDNat f e.1 == j && listGetDNat f e.2 == i)) edges := by
  let g : ℕ → ℕ → Bool := fun a b =>
    listAny (fun e =>
      (listGetDNat f e.1 == a && listGetDNat f e.2 == b) ||
      (listGetDNat f e.1 == b && listGetDNat f e.2 == a)) edges
  have hflat : (buildRawGraph edges k f).2 =
      ((List.range k).map fun a => (List.range k).map fun b => g a b).flatten := by
    exact list_flatMap_eq_flatten_map (List.range k) (fun a => (List.range k).map fun b => g a b)
  have hlen_row : ∀ x ∈ ((List.range k).map fun a => (List.range k).map fun b => g a b),
      x.length = k := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨a, _, rfl⟩
    simp
  have htot_len : ((List.range k).map fun a => (List.range k).map fun b => g a b).flatten.length =
      k * k := by
    rw [List.length_flatten]
    have hmap : (((List.range k).map fun a => (List.range k).map fun b => g a b).map List.length) =
        List.replicate k k := by
      apply List.ext_getElem
      · simp
      · intro idx h1 h2; simp
    rw [hmap, List.sum_replicate, smul_eq_mul]
  have hlt : i * k + j < ((List.range k).map fun a => (List.range k).map fun b => g a b).flatten.length := by
    rw [htot_len]
    calc i * k + j < i * k + k := Nat.add_lt_add_left hj _
      _ = (i + 1) * k := by ring
      _ ≤ k * k := Nat.mul_le_mul_right k hi
  rw [hflat, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
  have hstep := FinGraph.getElem_flatten_uniform
    ((List.range k).map fun a => (List.range k).map fun b => g a b) k (by omega)
    hlen_row i j (by simp [hi]) hj hlt
  simpa using hstep

private lemma buildRawGraph_length (edges : List (ℕ × ℕ)) (k : ℕ) (f : List ℕ) :
    (buildRawGraph edges k f).2.length = k * k := by
  have hflat : (buildRawGraph edges k f).2 =
      ((List.range k).map fun a => (List.range k).map fun b =>
        listAny (fun e =>
          (listGetDNat f e.1 == a && listGetDNat f e.2 == b) ||
          (listGetDNat f e.1 == b && listGetDNat f e.2 == a)) edges).flatten :=
    list_flatMap_eq_flatten_map _ _
  rw [hflat, List.length_flatten]
  have hmap : (List.map List.length ((List.range k).map fun a => (List.range k).map fun b =>
      listAny (fun e =>
        (listGetDNat f e.1 == a && listGetDNat f e.2 == b) ||
        (listGetDNat f e.1 == b && listGetDNat f e.2 == a)) edges)) = List.replicate k k := by
    apply List.ext_getElem
    · simp
    · intro idx h1 h2; simp
  rw [hmap, List.sum_replicate, smul_eq_mul]

lemma validRaw_buildRawGraph {edges neqs : List (ℕ × ℕ)} {k : ℕ} {f : List ℕ}
    (hv : validQuotient edges neqs k f = true) :
    FinGraph.validRaw (buildRawGraph edges k f) = true := by
  unfold validQuotient at hv
  simp only [Bool.and_eq_true, listAll_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at hv
  rcases hv with ⟨⟨_, hnoLoop⟩, _⟩
  simp only [FinGraph.validRaw, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range]
  refine ⟨buildRawGraph_length edges k f, fun i hi => ?_⟩
  refine ⟨?_, fun j hj => ?_⟩
  · change (buildRawGraph edges k f).2.getD (i * k + i) true = false
    rw [buildRawGraph_getD edges k f i i hi hi true]
    cases hval : listAny (fun e =>
        (listGetDNat f e.1 == i && listGetDNat f e.2 == i) ||
        (listGetDNat f e.1 == i && listGetDNat f e.2 == i)) edges
    · rfl
    · exfalso
      rw [listAny_eq_true] at hval
      rcases hval with ⟨e, he, hcond⟩
      simp only [Bool.or_self, Bool.and_eq_true, beq_iff_eq] at hcond
      exact hnoLoop e he (hcond.1.trans hcond.2.symm)
  · change (buildRawGraph edges k f).2.getD (i * k + j) false =
        (buildRawGraph edges k f).2.getD (j * k + i) false
    rw [buildRawGraph_getD edges k f i j hi hj false,
        buildRawGraph_getD edges k f j i hj hi false]
    apply Bool.eq_iff_iff.mpr
    simp only [listAny_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨e, he, h | h⟩
      · exact ⟨e, he, Or.inr h⟩
      · exact ⟨e, he, Or.inl h⟩
    · rintro ⟨e, he, h | h⟩
      · exact ⟨e, he, Or.inr h⟩
      · exact ⟨e, he, Or.inl h⟩

lemma mem_toFinGraphs_iff (D : PosDiagram) (F : FinGraph) :
    F ∈ D.toFinGraphs ↔
      ∃ (k : ℕ) (f : List ℕ) (hv : validQuotient D.toRaw.2.1 D.toRaw.2.2 k f = true),
        k ≤ D.nv ∧ f.length = D.nv ∧ (∀ x ∈ f, x < k) ∧
        F = FinGraph.ofRaw ⟨buildRawGraph D.toRaw.2.1 k f, validRaw_buildRawGraph hv⟩ := by
  unfold PosDiagram.toFinGraphs rawDiagramToFinGraphs rawDiagramToRawGraphs
  simp only [List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨p, ⟨k, hk, f, hf, hp⟩, hFp⟩
    rcases mem_allLists.mp hf with ⟨hlen, hlt⟩
    cases hv : validQuotient D.toRaw.2.1 D.toRaw.2.2 k f with
    | false => simp [hv] at hp
    | true =>
      simp only [hv, Bool.cond_true, List.mem_singleton] at hp
      subst hp
      unfold rawGraphToFinGraphList at hFp
      have hvr := validRaw_buildRawGraph hv
      simp only [hvr, ↓reduceDIte, List.mem_singleton] at hFp
      exact ⟨k, f, hv, Nat.lt_succ_iff.mp hk, hlen, hlt, hFp⟩
  · rintro ⟨k, f, hv, hk, hlen, hlt, rfl⟩
    refine ⟨buildRawGraph D.toRaw.2.1 k f, ?_, ?_⟩
    · refine ⟨k, Nat.lt_succ_of_le hk, f, mem_allLists.mpr ⟨hlen, hlt⟩, ?_⟩
      simp [hv]
    · unfold rawGraphToFinGraphList
      simp [validRaw_buildRawGraph hv]

/-- **Main property of positive diagrams**: a graph `G` avoids `D.toFinGraphs` iff `D` is not
realized in `G`. -/
theorem PosDiagram.avoidsFin_toFinGraphs_iff (D : PosDiagram) {V : Type*} (G : SimpleGraph V) :
    AvoidsFin D.toFinGraphs G ↔ ¬ D.Realized G := by
  classical
  constructor
  · intro hav ⟨φ, hedges, hneqs⟩
    -- Quotient `Fin D.nv` by the fibers of `φ`
    let img : Finset V := Finset.univ.image φ
    let k : ℕ := img.card
    let e : img ≃ Fin k := img.equivFin
    let idxOf : Fin D.nv → Fin k := fun u => e ⟨φ u, Finset.mem_image_of_mem φ (Finset.mem_univ u)⟩
    let f : List ℕ := List.ofFn fun u : Fin D.nv => (idxOf u).1
    have hf_len : f.length = D.nv := by simp [f]
    have hf_lt : ∀ x ∈ f, x < k := by
      intro x hx
      rw [List.mem_ofFn] at hx
      rcases hx with ⟨u, rfl⟩
      exact (idxOf u).2
    have hf_get : ∀ u : Fin D.nv, listGetDNat f u.1 = (idxOf u).1 := by
      intro u
      simp [listGetDNat, f, u.2]
    have hk_le : k ≤ D.nv := by
      calc k = (Finset.univ.image φ).card := rfl
        _ ≤ (Finset.univ : Finset (Fin D.nv)).card := Finset.card_image_le
        _ = D.nv := by simp
    have hv : validQuotient D.toRaw.2.1 D.toRaw.2.2 k f = true := by
      unfold validQuotient
      simp only [Bool.and_eq_true, listAll_eq_true, listAny_eq_true, List.mem_range,
        Bool.not_eq_true', beq_iff_eq, beq_eq_false_iff_ne]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro c hc
        let v : img := e.symm ⟨c, hc⟩
        rcases Finset.mem_image.mp v.2 with ⟨u, _, hu⟩
        refine ⟨(idxOf u).1, ?_, ?_⟩
        · rw [List.mem_ofFn]; exact ⟨u, rfl⟩
        · have hv_eq : (⟨φ u, Finset.mem_image_of_mem φ (Finset.mem_univ u)⟩ : img) = v :=
            Subtype.ext hu
          dsimp only [idxOf]
          rw [hv_eq, Equiv.apply_symm_apply]
      · intro edge hedge
        simp only [PosDiagram.toRaw, List.mem_map] at hedge
        rcases hedge with ⟨⟨u, v⟩, huv, rfl⟩
        rw [hf_get u, hf_get v]
        intro heq
        have huv_eq : idxOf u = idxOf v := Fin.ext heq
        have hφ_eq : φ u = φ v := congrArg Subtype.val (e.injective huv_eq)
        exact G.ne_of_adj (hedges (u, v) huv) hφ_eq
      · intro pair hpair
        simp only [PosDiagram.toRaw, List.mem_map] at hpair
        rcases hpair with ⟨⟨u, v⟩, huv, rfl⟩
        rw [hf_get u, hf_get v]
        intro heq
        have huv_eq : idxOf u = idxOf v := Fin.ext heq
        have hφ_eq : φ u = φ v := congrArg Subtype.val (e.injective huv_eq)
        exact hneqs (u, v) huv hφ_eq
    let F : FinGraph := FinGraph.ofRaw ⟨buildRawGraph D.toRaw.2.1 k f, validRaw_buildRawGraph hv⟩
    have hFmem : F ∈ D.toFinGraphs :=
      (mem_toFinGraphs_iff D F).mpr ⟨k, f, hv, hk_le, hf_len, hf_lt, rfl⟩
    apply hav F hFmem
    -- Construct a Copy F.toSimpleGraph G via `c ↦ (e.symm c).1`
    refine ⟨{
      toHom := {
        toFun := fun c => (e.symm c).1
        map_rel' := by
          intro c₁ c₂ hadj
          change (buildRawGraph D.toRaw.2.1 k f).2.getD (c₁.1 * k + c₂.1) false = true at hadj
          rw [buildRawGraph_getD _ k f c₁.1 c₂.1 c₁.2 c₂.2 false, listAny_eq_true] at hadj
          rcases hadj with ⟨edge, hedge, hcond⟩
          simp only [PosDiagram.toRaw, List.mem_map] at hedge
          rcases hedge with ⟨⟨u, v⟩, huv, rfl⟩
          rw [hf_get u, hf_get v] at hcond
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hcond
          have hφu : (e.symm (idxOf u)).1 = φ u := by simp [idxOf]
          have hφv : (e.symm (idxOf v)).1 = φ v := by simp [idxOf]
          rcases hcond with ⟨hu, hv⟩ | ⟨hu, hv⟩
          · have hc₁ : idxOf u = c₁ := Fin.ext hu
            have hc₂ : idxOf v = c₂ := Fin.ext hv
            rw [← hc₁, ← hc₂, hφu, hφv]
            exact hedges (u, v) huv
          · have hc₂ : idxOf u = c₂ := Fin.ext hu
            have hc₁ : idxOf v = c₁ := Fin.ext hv
            rw [← hc₁, ← hc₂, hφu, hφv]
            exact (hedges (u, v) huv).symm
      }
      injective' := fun c₁ c₂ h => e.symm.injective (Subtype.ext h)
    }⟩
  · intro hnot F hF ⟨g⟩
    apply hnot
    rcases (mem_toFinGraphs_iff D F).mp hF with ⟨k, f, hv, _, hf_len, hf_lt, rfl⟩
    have hv' := hv
    unfold validQuotient at hv'
    simp only [Bool.and_eq_true, listAll_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at hv'
    rcases hv' with ⟨⟨_, hnoLoop⟩, hneq_ok⟩
    have hf_lt_at : ∀ u : Fin D.nv, listGetDNat f u.1 < k := by
      intro u
      have hu : u.1 < f.length := by rw [hf_len]; exact u.2
      have hmem : f[u.1]'hu ∈ f := List.getElem_mem hu
      have hget : listGetDNat f u.1 = f[u.1]'hu := by simp [listGetDNat, hu]
      rw [hget]
      exact hf_lt _ hmem
    let φ : Fin D.nv → V := fun u => g ⟨listGetDNat f u.1, hf_lt_at u⟩
    refine ⟨φ, ?_, ?_⟩
    · intro e he
      apply g.toHom.map_adj
      change (buildRawGraph D.toRaw.2.1 k f).2.getD
        (listGetDNat f e.1.1 * k + listGetDNat f e.2.1) false = true
      rw [buildRawGraph_getD _ k f _ _ (hf_lt_at e.1) (hf_lt_at e.2) false, listAny_eq_true]
      refine ⟨(e.1.1, e.2.1), ?_, by simp⟩
      simp only [PosDiagram.toRaw, List.mem_map]
      exact ⟨e, he, rfl⟩
    · intro p hp heq
      have hidx : (⟨listGetDNat f p.1.1, hf_lt_at p.1⟩ : Fin k) =
          ⟨listGetDNat f p.2.1, hf_lt_at p.2⟩ := g.injective heq
      have hval : listGetDNat f p.1.1 = listGetDNat f p.2.1 := congrArg Fin.val hidx
      have hpmem : (p.1.1, p.2.1) ∈ D.toRaw.2.2 := by
        simp only [PosDiagram.toRaw, List.mem_map]
        exact ⟨p, hp, rfl⟩
      exact hneq_ok (p.1.1, p.2.1) hpmem hval

/-- If the base graph of a positive diagram `D` is connected and has an edge, then every graph
in `D.toFinGraphs` is connected and has an edge. -/
theorem PosDiagram.connected_of_mem_toFinGraphs (D : PosDiagram)
    (hconn : D.baseGraph.Connected) (hedge : ∃ e ∈ D.edges, e.1 ≠ e.2) :
    ∀ F ∈ D.toFinGraphs, F.Connected ∧ F.HasEdge := by
  intro F hF
  rcases (mem_toFinGraphs_iff D F).mp hF with ⟨k, f, hv, _, hf_len, hf_lt, rfl⟩
  have hv' := hv
  unfold validQuotient at hv'
  simp only [Bool.and_eq_true, listAll_eq_true, listAny_eq_true, List.mem_range,
    beq_iff_eq, Bool.not_eq_true', beq_eq_false_iff_ne] at hv'
  rcases hv' with ⟨⟨hsurj, _⟩, _⟩
  have hf_lt_at : ∀ u : Fin D.nv, listGetDNat f u.1 < k := by
    intro u
    have hu : u.1 < f.length := by rw [hf_len]; exact u.2
    have hget : listGetDNat f u.1 = f[u.1]'hu := by simp [listGetDNat, hu]
    rw [hget]
    exact hf_lt _ (List.getElem_mem hu)
  let π : Fin D.nv → Fin k := fun u => ⟨listGetDNat f u.1, hf_lt_at u⟩
  have hπ_adj : ∀ u v : Fin D.nv, D.baseGraph.Adj u v →
      (FinGraph.ofRaw ⟨buildRawGraph D.toRaw.2.1 k f, validRaw_buildRawGraph hv⟩).toSimpleGraph.Adj
        (π u) (π v) := by
    intro u v huv
    change (buildRawGraph D.toRaw.2.1 k f).2.getD ((π u).1 * k + (π v).1) false = true
    rw [buildRawGraph_getD _ k f (π u).1 (π v).1 (π u).2 (π v).2 false, listAny_eq_true]
    rcases huv.2 with h1 | h2
    · refine ⟨(u.1, v.1), ?_, by simp [π]⟩
      simp only [PosDiagram.toRaw, List.mem_map]
      exact ⟨(u, v), h1, rfl⟩
    · refine ⟨(v.1, u.1), ?_, by simp [π]⟩
      simp only [PosDiagram.toRaw, List.mem_map]
      exact ⟨(v, u), h2, rfl⟩
  have hπ_surj : Function.Surjective π := by
    intro c
    rcases hsurj c.1 c.2 with ⟨x, hxf, rfl⟩
    rcases List.getElem_of_mem hxf with ⟨idx, hidx, hval⟩
    refine ⟨⟨idx, by omega⟩, Fin.ext ?_⟩
    simp [π, listGetDNat, hidx, hval]
  refine ⟨?_, ?_⟩
  · -- Connected
    refine { preconnected := ?_, nonempty := ?_ }
    · intro a b
      rcases hπ_surj a with ⟨u, rfl⟩
      rcases hπ_surj b with ⟨v, rfl⟩
      obtain ⟨w⟩ := hconn.preconnected u v
      induction w with
      | nil => exact SimpleGraph.Reachable.refl _
      | cons hstep _ ih => exact SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable (hπ_adj _ _ hstep)) ih
    · rcases hconn.nonempty with ⟨u₀⟩
      exact ⟨π u₀⟩
  · -- HasEdge
    rcases hedge with ⟨e, he, hne⟩
    exact ⟨π e.1, π e.2, hπ_adj e.1 e.2 ⟨hne, Or.inl he⟩⟩

/-! ### Section 5.1.3: Raw Machine Encoding and Primitive Recursiveness -/

/-- Operation tag for raw machine representation: `inc = 0, dec = 1, isZero = 2, noop = 3`. -/
def opTag {R : ℕ} : RegOp R → ℕ
  | .inc _    => 0
  | .dec _    => 1
  | .isZero _ => 2
  | .noop     => 3

/-- Operation register index for raw machine representation (`0` for `noop`). -/
def opReg {R : ℕ} : RegOp R → ℕ
  | .inc r    => r.1
  | .dec r    => r.1
  | .isZero r => r.1
  | .noop     => 0

/-- Raw machine type: `(numStates, numRegs, list of (src, dst, opTag, opReg))`. -/
abbrev RawMachine : Type := ℕ × ℕ × List (ℕ × ℕ × ℕ × ℕ)

/-- Convert a `CounterMachine` to its `RawMachine` representation. -/
def rawOfCounterMachine (M : CounterMachine) : RawMachine :=
  (M.numStates, M.numRegs, M.arrows.map fun a => (a.src.1, a.dst.1, opTag a.op, opReg a.op))

/-- All directed pairs `(start + i, start + j)` with `i < j < len` (edges of a clique `K_len`). -/
def rawCliqueEdges (start len : ℕ) : List (ℕ × ℕ) :=
  (List.range len).flatMap fun i =>
    (List.range len).flatMap fun j =>
      bif i < j then [(start + i, start + j)] else []

/-- All pairs `(a + i, b + j)` with `i < la, j < lb`. -/
def rawCrossPairs (a la b lb : ℕ) : List (ℕ × ℕ) :=
  (List.range la).flatMap fun i =>
    (List.range lb).map fun j => (a + i, b + j)

/-- Diagram 1a: Two distinct intersecting `K_m` cliques (vertices `0..m-1` and `{0} ∪ {m..2m-2}`,
with vertex `1` distinct from `m..2m-2`). -/
def rawDiag1a (m : ℕ) : RawDiagram :=
  let nv := 2 * m - 1
  let c1 := rawCliqueEdges 0 m
  let c2 := (List.range (m - 1)).map (fun i => (0, m + i)) ++ rawCliqueEdges m (m - 1)
  let neqs := (List.range (m - 1)).map fun i => (1, m + i)
  (nv, c1 ++ c2, neqs)

/-- Diagram 1b: Two disjoint `K_m` cliques connected by an edge `(0, m)`. -/
def rawDiag1b (m : ℕ) : RawDiagram :=
  (2 * m, rawCliqueEdges 0 m ++ rawCliqueEdges m m ++ [(0, m)], rawCrossPairs 0 m m m)

/-- Diagram 2a: One `K_m` clique with one internal vertex `0` having two distinct external neighbors
`m` and `m + 1`. -/
def rawDiag2a (m : ℕ) : RawDiagram :=
  (m + 2,
   rawCliqueEdges 0 m ++ [(0, m), (0, m + 1)],
   ((List.range m).map fun c => (m, c)) ++
   ((List.range m).map fun c => (m + 1, c)) ++
   [(m, m + 1)])

/-- Diagram 2b: One `K_m` clique with `N + 1` distinct internal vertices `0..N` each having an
external neighbor `m + i` (external neighbors need not be distinct from each other). -/
def rawDiag2b (m N : ℕ) : RawDiagram :=
  (m + (N + 1),
   rawCliqueEdges 0 m ++ (List.range (N + 1)).map (fun i => (i, m + i)),
   rawCrossPairs m (N + 1) 0 m)

/-- Diagram 3a: Two adjacent endpoints `2*m` and `2*m + 1`, each witnessed by a `K_m` clique
(the two cliques may overlap or coincide). -/
def rawDiag3a (m : ℕ) : RawDiagram :=
  (2 * m + 2,
   rawCliqueEdges 0 m ++ rawCliqueEdges m m ++ [(0, 2 * m), (m, 2 * m + 1), (2 * m, 2 * m + 1)],
   ((List.range m).map fun c => (2 * m, c)) ++
   ((List.range m).map fun c => (2 * m + 1, m + c)) ++
   [(2 * m, 2 * m + 1)])

/-- Diagram 3b: Two distinct endpoints `2*m` and `2*m + 1` with a common neighbor `2*m + 2`. -/
def rawDiag3b (m : ℕ) : RawDiagram :=
  (2 * m + 3,
   rawCliqueEdges 0 m ++ rawCliqueEdges m m ++
     [(0, 2 * m), (m, 2 * m + 1), (2 * m + 2, 2 * m), (2 * m + 2, 2 * m + 1)],
   ((List.range m).map fun c => (2 * m, c)) ++
   ((List.range m).map fun c => (2 * m + 1, m + c)) ++
   [(2 * m, 2 * m + 1)])

/-- Second-record external vertex index in `rawPairRecordDiag` when field `a₂` of record 2 is
merged with field `a₁` of record 1. -/
def pairExt2 (m r₁ a₁ a₂ k : ℕ) : ℕ :=
  if k = a₂ then m + a₁
  else if k < a₂ then 2 * m + r₁ + k
  else 2 * m + r₁ + k - 1

/-- Out-edges from a clique starting at `cStart` to external vertices given by `extFn k` (`k < r`)
according to weight sequence `(R, L, r, jv)`. -/
def rawRecOutEdges (R L r jv cStart : ℕ) (extFn : ℕ → ℕ) : List (ℕ × ℕ) :=
  (List.range r).flatMap fun k =>
    let lo := rawWeightPrefix R L r jv k
    let hi := rawWeightPrefix R L r jv (k + 1)
    (List.range (hi - lo)).map fun d => (cStart + lo + d, extFn k)

/-- Unified positive diagram for two records `(j₁, r₁)` and `(j₂, r₂)` sharing external vertex
`a₁ = a₂`, with an optional extra inequality `b₁ ≠ b₂` when `hasNeq = true`. -/
def rawPairRecordDiag (R L j₁ r₁ j₂ r₂ a₁ a₂ : ℕ) (hasNeq : Bool) (b₁ b₂ : ℕ) : RawDiagram :=
  let m := rawCliqueSize R L
  let nv := 2 * m + r₁ + r₂ - 1
  let e1 := rawCliqueEdges 0 m ++ rawRecOutEdges R L r₁ j₁ 0 (fun k => m + k)
  let e2 := rawCliqueEdges (m + r₁) m ++
    rawRecOutEdges R L r₂ j₂ (m + r₁) (fun k => pairExt2 m r₁ a₁ a₂ k)
  let neq1 := rawCrossPairs m r₁ 0 m ++ rawCliqueEdges m r₁
  let neq2 :=
    ((List.range r₂).flatMap fun k => (List.range m).map fun c => (pairExt2 m r₁ a₁ a₂ k, m + r₁ + c)) ++
    ((List.range r₂).flatMap fun k₁ => (List.range r₂).flatMap fun k₂ =>
      bif k₁ < k₂ then [(pairExt2 m r₁ a₁ a₂ k₁, pairExt2 m r₁ a₁ a₂ k₂)] else [])
  let extra := bif hasNeq then [(m + b₁, pairExt2 m r₁ a₁ a₂ b₂)] else []
  (nv, e1 ++ e2, neq1 ++ neq2 ++ extra)

/-- Raw arrow fields helpers on `(src, dst, tag, reg) : ℕ × ℕ × ℕ × ℕ`. -/
def rawArrowArity (R : ℕ) (a : ℕ × ℕ × ℕ × ℕ) : ℕ :=
  if a.2.2.1 == 0 || a.2.2.1 == 1 then R + 3 else R + 2

/-- Raw `fieldKind`: `0` for time, `r + 1` for register `r`. -/
def rawFieldKindCode (R : ℕ) (a : ℕ × ℕ × ℕ × ℕ) (k : ℕ) : ℕ :=
  if k < 2 then 0
  else if k < R + 2 then (k - 2) + 1
  else a.2.2.2 + 1

/-- Raw `dstRegIdx` for register `r`. -/
def rawDstRegIdx (R : ℕ) (a : ℕ × ℕ × ℕ × ℕ) (r : ℕ) : ℕ :=
  if (a.2.2.1 == 0 || a.2.2.1 == 1) && (a.2.2.2 == r) then R + 2 else 2 + r

/-- Raw `timeRegIdx` for `b : ℕ` (`0 = src`, `1 = dst`) and register `r`. -/
def rawTimeRegIdx (R : ℕ) (a : ℕ × ℕ × ℕ × ℕ) (b r : ℕ) : ℕ :=
  if b == 0 then 2 + r else rawDstRegIdx R a r

/-- Raw `timeState` for `b : ℕ` (`0 = src`, `1 = dst`). -/
def rawTimeState (a : ℕ × ℕ × ℕ × ℕ) (b : ℕ) : ℕ :=
  if b == 0 then a.1 else a.2.1

/-- Get the `j`-th raw arrow from `arrs`, with default `(0, 0, 3, 0)`. -/
def getRawArrow (arrs : List (ℕ × ℕ × ℕ × ℕ)) (j : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (arrs[j]?).getD (0, 0, 3, 0)

/-- Packed version of `rawPairRecordDiag` for fast `Primrec` composition. -/
abbrev PairDiagArgs : Type :=
  ((ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × Bool × (ℕ × ℕ))

def rawPairRecordDiagPack (q : PairDiagArgs) : RawDiagram :=
  rawPairRecordDiag q.1.1.1 q.1.1.2 q.1.2.1.1 q.1.2.1.2 q.1.2.2.1 q.1.2.2.2
    q.2.1.1 q.2.1.2 q.2.2.1 q.2.2.2.1 q.2.2.2.2

/-- Parameters for a pair of arrows `(j₁, a₁)` and `(j₂, a₂)` in a raw machine. -/
abbrev ArrowPairCtx : Type := (ℕ × ℕ) × (ℕ × (ℕ × ℕ × ℕ × ℕ)) × (ℕ × (ℕ × ℕ × ℕ × ℕ))

def rawRule4_d41 (c : ArrowPairCtx) : List RawDiagram :=
  let R := c.1.1; let L := c.1.2
  let j₁ := c.2.1.1; let a₁ := c.2.1.2; let r₁ := rawArrowArity R a₁
  let j₂ := c.2.2.1; let a₂ := c.2.2.2; let r₂ := rawArrowArity R a₂
  (List.range r₁).flatMap fun k₁ =>
    (List.range r₂).flatMap fun k₂ =>
      bif !(rawFieldKindCode R a₁ k₁ == rawFieldKindCode R a₂ k₂) then
        [rawPairRecordDiagPack (((R, L), (j₁, r₁), (j₂, r₂)), ((k₁, k₂), false, (0, 0)))]
      else []

def rawRule4_d42aS (c : ArrowPairCtx) : List RawDiagram :=
  let R := c.1.1; let L := c.1.2
  let j₁ := c.2.1.1; let a₁ := c.2.1.2; let r₁ := rawArrowArity R a₁
  let j₂ := c.2.2.1; let a₂ := c.2.2.2; let r₂ := rawArrowArity R a₂
  (List.range 2).flatMap fun b₁ =>
    (List.range 2).flatMap fun b₂ =>
      bif !(rawTimeState a₁ b₁ == rawTimeState a₂ b₂) then
        [rawPairRecordDiagPack (((R, L), (j₁, r₁), (j₂, r₂)), ((b₁, b₂), false, (0, 0)))]
      else []

def rawRule4_d42aR (c : ArrowPairCtx) : List RawDiagram :=
  let R := c.1.1; let L := c.1.2
  let j₁ := c.2.1.1; let a₁ := c.2.1.2; let r₁ := rawArrowArity R a₁
  let j₂ := c.2.2.1; let a₂ := c.2.2.2; let r₂ := rawArrowArity R a₂
  (List.range 2).flatMap fun b₁ =>
    (List.range 2).flatMap fun b₂ =>
      (List.range R).map fun r =>
        rawPairRecordDiagPack (((R, L), (j₁, r₁), (j₂, r₂)),
          ((b₁, b₂), true, (rawTimeRegIdx R a₁ b₁ r, rawTimeRegIdx R a₂ b₂ r)))

def rawRule4_d42bL (c : ArrowPairCtx) : List RawDiagram :=
  let R := c.1.1; let L := c.1.2
  let j₁ := c.2.1.1; let a₁ := c.2.1.2; let r₁ := rawArrowArity R a₁
  let j₂ := c.2.2.1; let a₂ := c.2.2.2; let r₂ := rawArrowArity R a₂
  bif !(j₁ == j₂) then
    [rawPairRecordDiagPack (((R, L), (j₁, r₁), (j₂, r₂)), ((0, 0), false, (0, 0)))]
  else []

def rawRule4_d42bT (c : ArrowPairCtx) : List RawDiagram :=
  let R := c.1.1; let L := c.1.2
  let j₁ := c.2.1.1; let a₁ := c.2.1.2; let r₁ := rawArrowArity R a₁
  let j₂ := c.2.2.1; let a₂ := c.2.2.2; let r₂ := rawArrowArity R a₂
  bif j₁ == j₂ then
    (List.range r₁).flatMap fun k =>
      bif !(k == 0) then
        [rawPairRecordDiagPack (((R, L), (j₁, r₁), (j₂, r₂)), ((0, 0), true, (k, k)))]
      else []
  else []

def rawRule4_d43 (c : ArrowPairCtx) : List RawDiagram :=
  let R := c.1.1; let L := c.1.2
  let j₁ := c.2.1.1; let a₁ := c.2.1.2; let r₁ := rawArrowArity R a₁
  let j₂ := c.2.2.1; let a₂ := c.2.2.2; let r₂ := rawArrowArity R a₂
  (List.range R).flatMap fun r =>
    let isSucc1 := (a₁.2.2.1 == 0 || a₁.2.2.1 == 1) && (a₁.2.2.2 == r)
    let isSucc2 := (a₂.2.2.1 == 0 || a₂.2.2.1 == 1) && (a₂.2.2.2 == r)
    let s1 := if a₁.2.2.1 == 0 then 2 + r else R + 2
    let t1 := if a₁.2.2.1 == 0 then R + 2 else 2 + r
    let s2 := if a₂.2.2.1 == 0 then 2 + r else R + 2
    let t2 := if a₂.2.2.1 == 0 then R + 2 else 2 + r
    let isZero1 := (a₁.2.2.1 == 2) && (a₁.2.2.2 == r)
    (bif isSucc1 && isSucc2 then
      [rawPairRecordDiagPack (((R, L), (j₁, r₁), (j₂, r₂)), ((s1, s2), true, (t1, t2))),
       rawPairRecordDiagPack (((R, L), (j₁, r₁), (j₂, r₂)), ((t1, t2), true, (s1, s2)))]
    else []) ++
    (bif isZero1 && isSucc2 then
      [rawPairRecordDiagPack (((R, L), (j₁, r₁), (j₂, r₂)), ((2 + r, t2), false, (0, 0)))]
    else [])

/-- All Rule 4 conflict diagrams generated from a `RawMachine`. -/
def rawRule4Diagrams (raw : RawMachine) : List RawDiagram :=
  let R := raw.2.1
  let arrs := raw.2.2
  let L := arrs.length
  (List.range L).flatMap fun j₁ =>
    (List.range L).flatMap fun j₂ =>
      let c : ArrowPairCtx := ((R, L), (j₁, getRawArrow arrs j₁), (j₂, getRawArrow arrs j₂))
      rawRule4_d41 c ++ rawRule4_d42aS c ++ rawRule4_d42aR c ++
        rawRule4_d42bL c ++ rawRule4_d42bT c ++ rawRule4_d43 c

/-- All positive diagrams for Rules 1–4 generated from a `RawMachine`. -/
def rawMachineDiagrams (raw : RawMachine) : List RawDiagram :=
  let R := raw.2.1
  let L := raw.2.2.length
  let N := rawOutEdgeBound R L
  let m := rawCliqueSize R L
  [rawDiag1a m, rawDiag1b m, rawDiag2a m, rawDiag2b m N, rawDiag3a m, rawDiag3b m] ++
    rawRule4Diagrams raw

/-- Primitive recursive encoding of a raw counter machine into a finite list of `FinGraph`s. -/
def encodeRawMachine (raw : RawMachine) : List FinGraph :=
  (rawMachineDiagrams raw).flatMap rawDiagramToFinGraphs

/-- Finite list of forbidden connected graphs encoding a `CounterMachine`. -/
def encodeMachine (M : CounterMachine) : List FinGraph :=
  encodeRawMachine (rawOfCounterMachine M)

lemma encodeRawMachine_rawOfCounterMachine (M : CounterMachine) :
    encodeRawMachine (rawOfCounterMachine M) = encodeMachine M := rfl

/-! #### Primitive Recursiveness of `encodeRawMachine` -/

private lemma primrec_nat_lt_bool : Primrec₂ (fun a b : ℕ => decide (a < b)) := by
  have h : (fun p : ℕ × ℕ => decide (p.1 < p.2)) = fun p => if p.1 < p.2 then true else false := by
    funext p; by_cases hp : p.1 < p.2 <;> simp [hp]
  rw [Primrec₂, h]
  exact Primrec.ite Primrec.nat_lt (Primrec.const true) (Primrec.const false)

private lemma primrec_rawOutEdgeBound : Primrec₂ rawOutEdgeBound := by
  unfold rawOutEdgeBound
  have h1 : Primrec fun p : ℕ × ℕ => p.1 + 3 + p.2 + 1 :=
    Primrec.nat_add.comp
      (Primrec.nat_add.comp (Primrec.nat_add.comp Primrec.fst (Primrec.const 3)) Primrec.snd)
      (Primrec.const 1)
  exact (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 10) h1) h1).to₂

private lemma primrec_rawCliqueSize : Primrec₂ rawCliqueSize := by
  unfold rawCliqueSize
  exact (Primrec.nat_add.comp (primrec_rawOutEdgeBound.comp Primrec.fst Primrec.snd)
    (Primrec.const 2)).to₂

private lemma primrec_rawWeightPrefix :
    Primrec fun q : (ℕ × ℕ) × (ℕ × ℕ × ℕ) => rawWeightPrefix q.1.1 q.1.2 q.2.1 q.2.2.1 q.2.2.2 := by
  unfold rawWeightPrefix
  have hR : Primrec fun q : (ℕ × ℕ) × (ℕ × ℕ × ℕ) => q.1.1 := Primrec.fst.comp Primrec.fst
  have hL : Primrec fun q : (ℕ × ℕ) × (ℕ × ℕ × ℕ) => q.1.2 := Primrec.snd.comp Primrec.fst
  have hr : Primrec fun q : (ℕ × ℕ) × (ℕ × ℕ × ℕ) => q.2.1 := Primrec.fst.comp Primrec.snd
  have hj : Primrec fun q : (ℕ × ℕ) × (ℕ × ℕ × ℕ) => q.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hk : Primrec fun q : (ℕ × ℕ) × (ℕ × ℕ × ℕ) => q.2.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hle : PrimrecPred fun q : (ℕ × ℕ) × (ℕ × ℕ × ℕ) => q.2.2.2 ≤ q.2.1 - 2 :=
    Primrec.nat_le.comp hk (Primrec.nat_sub.comp hr (Primrec.const 2))
  have heq : PrimrecPred fun q : (ℕ × ℕ) × (ℕ × ℕ × ℕ) => q.2.2.2 = q.2.1 - 1 :=
    Primrec.eq.comp hk (Primrec.nat_sub.comp hr (Primrec.const 1))
  have hb1 : Primrec fun q : (ℕ × ℕ) × (ℕ × ℕ × ℕ) => q.2.2.2 * (q.2.2.2 + 1) / 2 :=
    Primrec.nat_div.comp
      (Primrec.nat_mul.comp hk (Primrec.nat_add.comp hk (Primrec.const 1))) (Primrec.const 2)
  have hb2 : Primrec fun q : (ℕ × ℕ) × (ℕ × ℕ × ℕ) =>
      (q.2.1 - 2) * (q.2.1 - 1) / 2 + (q.2.1 + q.2.2.1) :=
    Primrec.nat_add.comp
      (Primrec.nat_div.comp
        (Primrec.nat_mul.comp (Primrec.nat_sub.comp hr (Primrec.const 2))
          (Primrec.nat_sub.comp hr (Primrec.const 1))) (Primrec.const 2))
      (Primrec.nat_add.comp hr hj)
  have hb3 : Primrec fun q : (ℕ × ℕ) × (ℕ × ℕ × ℕ) => rawOutEdgeBound q.1.1 q.1.2 :=
    primrec_rawOutEdgeBound.comp hR hL
  exact Primrec.ite hle hb1 (Primrec.ite heq hb2 hb3)

private lemma primrec_rawCliqueEdges : Primrec₂ rawCliqueEdges := by
  unfold rawCliqueEdges
  have h : Primrec fun p : ℕ × ℕ =>
      (List.range p.2).flatMap fun i =>
        (List.range p.2).flatMap fun j =>
          bif decide (i < j) then [(p.1 + i, p.1 + j)] else [] := by
    refine Primrec.list_flatMap (Primrec.list_range.comp Primrec.snd) ?_
    have h1 : Primrec fun pi : (ℕ × ℕ) × ℕ =>
        (List.range pi.1.2).flatMap fun j =>
          bif decide (pi.2 < j) then [(pi.1.1 + pi.2, pi.1.1 + j)] else [] := by
      refine Primrec.list_flatMap (Primrec.list_range.comp (Primrec.snd.comp Primrec.fst)) ?_
      have h2 : Primrec fun pij : ((ℕ × ℕ) × ℕ) × ℕ =>
          bif decide (pij.1.2 < pij.2) then [(pij.1.1.1 + pij.1.2, pij.1.1.1 + pij.2)] else [] := by
        refine Primrec.cond
          (primrec_nat_lt_bool.comp (Primrec.snd.comp Primrec.fst) Primrec.snd) ?_ (Primrec.const [])
        exact Primrec.list_cons.comp
          (Primrec.pair
            (Primrec.nat_add.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
              (Primrec.snd.comp Primrec.fst))
            (Primrec.nat_add.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd))
          (Primrec.const [])
      exact h2.to₂
    exact h1.to₂
  exact h.to₂

private lemma primrec_rawCrossPairs :
    Primrec fun q : (ℕ × ℕ) × (ℕ × ℕ) => rawCrossPairs q.1.1 q.1.2 q.2.1 q.2.2 := by
  unfold rawCrossPairs
  refine Primrec.list_flatMap (Primrec.list_range.comp (Primrec.snd.comp Primrec.fst)) ?_
  have h1 : Primrec fun qi : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ =>
      (List.range qi.1.2.2).map fun j => (qi.1.1.1 + qi.2, qi.1.2.1 + j) := by
    refine Primrec.list_map (Primrec.list_range.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))) ?_
    exact (Primrec.pair
      (Primrec.nat_add.comp
        (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
        (Primrec.snd.comp Primrec.fst))
      (Primrec.nat_add.comp
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
        Primrec.snd)).to₂
  exact h1.to₂

private lemma primrec_pairExt2 :
    Primrec fun q : (ℕ × ℕ × ℕ × ℕ) × ℕ => pairExt2 q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2 := by
  unfold pairExt2
  have hm : Primrec fun q : (ℕ × ℕ × ℕ × ℕ) × ℕ => q.1.1 := Primrec.fst.comp Primrec.fst
  have hr1 : Primrec fun q : (ℕ × ℕ × ℕ × ℕ) × ℕ => q.1.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have ha1 : Primrec fun q : (ℕ × ℕ × ℕ × ℕ) × ℕ => q.1.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have ha2 : Primrec fun q : (ℕ × ℕ × ℕ × ℕ) × ℕ => q.1.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hk : Primrec fun q : (ℕ × ℕ × ℕ × ℕ) × ℕ => q.2 := Primrec.snd
  have h2m : Primrec fun q : (ℕ × ℕ × ℕ × ℕ) × ℕ => 2 * q.1.1 + q.1.2.1 + q.2 :=
    Primrec.nat_add.comp
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hm) hr1) hk
  exact Primrec.ite (Primrec.eq.comp hk ha2)
    (Primrec.nat_add.comp hm ha1)
    (Primrec.ite (Primrec.nat_lt.comp hk ha2) h2m (Primrec.nat_sub.comp h2m (Primrec.const 1)))

private lemma primrec_rawRecOutEdges {α : Type*} [Primcodable α]
    {fR fL fr fj fc : α → ℕ} {fext : α → ℕ → ℕ}
    (hR : Primrec fR) (hL : Primrec fL) (hr : Primrec fr) (hj : Primrec fj)
    (hc : Primrec fc) (hext : Primrec₂ fext) :
    Primrec fun a => rawRecOutEdges (fR a) (fL a) (fr a) (fj a) (fc a) (fext a) := by
  unfold rawRecOutEdges
  refine Primrec.list_flatMap (Primrec.list_range.comp hr) ?_
  have hlo : Primrec fun ak : α × ℕ => rawWeightPrefix (fR ak.1) (fL ak.1) (fr ak.1) (fj ak.1) ak.2 :=
    primrec_rawWeightPrefix.comp
      (Primrec.pair (Primrec.pair (hR.comp Primrec.fst) (hL.comp Primrec.fst))
        (Primrec.pair (hr.comp Primrec.fst) (Primrec.pair (hj.comp Primrec.fst) Primrec.snd)))
  have hhi : Primrec fun ak : α × ℕ =>
      rawWeightPrefix (fR ak.1) (fL ak.1) (fr ak.1) (fj ak.1) (ak.2 + 1) :=
    primrec_rawWeightPrefix.comp
      (Primrec.pair (Primrec.pair (hR.comp Primrec.fst) (hL.comp Primrec.fst))
        (Primrec.pair (hr.comp Primrec.fst)
          (Primrec.pair (hj.comp Primrec.fst) (Primrec.nat_add.comp Primrec.snd (Primrec.const 1)))))
  have hinner : Primrec fun ak : α × ℕ =>
      (List.range (rawWeightPrefix (fR ak.1) (fL ak.1) (fr ak.1) (fj ak.1) (ak.2 + 1) -
        rawWeightPrefix (fR ak.1) (fL ak.1) (fr ak.1) (fj ak.1) ak.2)).map fun d =>
          (fc ak.1 + rawWeightPrefix (fR ak.1) (fL ak.1) (fr ak.1) (fj ak.1) ak.2 + d, fext ak.1 ak.2) := by
    refine Primrec.list_map (Primrec.list_range.comp (Primrec.nat_sub.comp hhi hlo)) ?_
    exact (Primrec.pair
      (Primrec.nat_add.comp
        (Primrec.nat_add.comp (hc.comp (Primrec.fst.comp Primrec.fst)) (hlo.comp Primrec.fst))
        Primrec.snd)
      (hext.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst))).to₂
  exact hinner.to₂

private lemma primrec_rawPairRecordDiag {α : Type*} [Primcodable α]
    {fR fL fj1 fr1 fj2 fr2 fa1 fa2 fb1 fb2 : α → ℕ} {fhas : α → Bool}
    (hR : Primrec fR) (hL : Primrec fL)
    (hj1 : Primrec fj1) (hr1 : Primrec fr1) (hj2 : Primrec fj2) (hr2 : Primrec fr2)
    (ha1 : Primrec fa1) (ha2 : Primrec fa2) (hhas : Primrec fhas)
    (hb1 : Primrec fb1) (hb2 : Primrec fb2) :
    Primrec fun a => rawPairRecordDiag (fR a) (fL a) (fj1 a) (fr1 a) (fj2 a) (fr2 a)
      (fa1 a) (fa2 a) (fhas a) (fb1 a) (fb2 a) := by
  unfold rawPairRecordDiag
  have hm : Primrec fun a => rawCliqueSize (fR a) (fL a) := primrec_rawCliqueSize.comp hR hL
  have hnv : Primrec fun a => 2 * rawCliqueSize (fR a) (fL a) + fr1 a + fr2 a - 1 :=
    Primrec.nat_sub.comp
      (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hm) hr1) hr2)
      (Primrec.const 1)
  have hext2 : Primrec₂ fun (a : α) (k : ℕ) =>
      pairExt2 (rawCliqueSize (fR a) (fL a)) (fr1 a) (fa1 a) (fa2 a) k :=
    (primrec_pairExt2.comp
      (Primrec.pair
        (Primrec.pair (hm.comp Primrec.fst)
          (Primrec.pair (hr1.comp Primrec.fst)
            (Primrec.pair (ha1.comp Primrec.fst) (ha2.comp Primrec.fst))))
        Primrec.snd)).to₂
  have he1 : Primrec fun a =>
      rawCliqueEdges 0 (rawCliqueSize (fR a) (fL a)) ++
      rawRecOutEdges (fR a) (fL a) (fr1 a) (fj1 a) 0 (fun k => rawCliqueSize (fR a) (fL a) + k) :=
    Primrec.list_append.comp
      (primrec_rawCliqueEdges.comp (Primrec.const 0) hm)
      (primrec_rawRecOutEdges hR hL hr1 hj1 (Primrec.const 0)
        (Primrec.nat_add.comp (hm.comp Primrec.fst) Primrec.snd).to₂)
  have hmr1 : Primrec fun a => rawCliqueSize (fR a) (fL a) + fr1 a := Primrec.nat_add.comp hm hr1
  have he2 : Primrec fun a =>
      rawCliqueEdges (rawCliqueSize (fR a) (fL a) + fr1 a) (rawCliqueSize (fR a) (fL a)) ++
      rawRecOutEdges (fR a) (fL a) (fr2 a) (fj2 a) (rawCliqueSize (fR a) (fL a) + fr1 a)
        (fun k => pairExt2 (rawCliqueSize (fR a) (fL a)) (fr1 a) (fa1 a) (fa2 a) k) :=
    Primrec.list_append.comp
      (primrec_rawCliqueEdges.comp hmr1 hm)
      (primrec_rawRecOutEdges hR hL hr2 hj2 hmr1 hext2)
  have hneq1 : Primrec fun a =>
      rawCrossPairs (rawCliqueSize (fR a) (fL a)) (fr1 a) 0 (rawCliqueSize (fR a) (fL a)) ++
      rawCliqueEdges (rawCliqueSize (fR a) (fL a)) (fr1 a) :=
    Primrec.list_append.comp
      (primrec_rawCrossPairs.comp (Primrec.pair (Primrec.pair hm hr1) (Primrec.pair (Primrec.const 0) hm)))
      (primrec_rawCliqueEdges.comp hm hr1)
  have hneq2a : Primrec fun a =>
      (List.range (fr2 a)).flatMap fun k =>
        (List.range (rawCliqueSize (fR a) (fL a))).map fun c =>
          (pairExt2 (rawCliqueSize (fR a) (fL a)) (fr1 a) (fa1 a) (fa2 a) k,
            rawCliqueSize (fR a) (fL a) + fr1 a + c) := by
    refine Primrec.list_flatMap (Primrec.list_range.comp hr2) ?_
    have hi : Primrec fun ak : α × ℕ =>
        (List.range (rawCliqueSize (fR ak.1) (fL ak.1))).map fun c =>
          (pairExt2 (rawCliqueSize (fR ak.1) (fL ak.1)) (fr1 ak.1) (fa1 ak.1) (fa2 ak.1) ak.2,
            rawCliqueSize (fR ak.1) (fL ak.1) + fr1 ak.1 + c) := by
      refine Primrec.list_map (Primrec.list_range.comp (hm.comp Primrec.fst)) ?_
      exact (Primrec.pair
        (hext2.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst))
        (Primrec.nat_add.comp (hmr1.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)).to₂
    exact hi.to₂
  have hneq2b : Primrec fun a =>
      (List.range (fr2 a)).flatMap fun k₁ =>
        (List.range (fr2 a)).flatMap fun k₂ =>
          bif decide (k₁ < k₂) then
            [(pairExt2 (rawCliqueSize (fR a) (fL a)) (fr1 a) (fa1 a) (fa2 a) k₁,
              pairExt2 (rawCliqueSize (fR a) (fL a)) (fr1 a) (fa1 a) (fa2 a) k₂)]
          else [] := by
    refine Primrec.list_flatMap (Primrec.list_range.comp hr2) ?_
    have h1 : Primrec fun ak : α × ℕ =>
        (List.range (fr2 ak.1)).flatMap fun k₂ =>
          bif decide (ak.2 < k₂) then
            [(pairExt2 (rawCliqueSize (fR ak.1) (fL ak.1)) (fr1 ak.1) (fa1 ak.1) (fa2 ak.1) ak.2,
              pairExt2 (rawCliqueSize (fR ak.1) (fL ak.1)) (fr1 ak.1) (fa1 ak.1) (fa2 ak.1) k₂)]
          else [] := by
      refine Primrec.list_flatMap (Primrec.list_range.comp (hr2.comp Primrec.fst)) ?_
      have h2 : Primrec fun akk : (α × ℕ) × ℕ =>
          bif decide (akk.1.2 < akk.2) then
            [(pairExt2 (rawCliqueSize (fR akk.1.1) (fL akk.1.1)) (fr1 akk.1.1) (fa1 akk.1.1) (fa2 akk.1.1) akk.1.2,
              pairExt2 (rawCliqueSize (fR akk.1.1) (fL akk.1.1)) (fr1 akk.1.1) (fa1 akk.1.1) (fa2 akk.1.1) akk.2)]
          else [] := by
        refine Primrec.cond (primrec_nat_lt_bool.comp (Primrec.snd.comp Primrec.fst) Primrec.snd) ?_ (Primrec.const [])
        exact Primrec.list_cons.comp
          (Primrec.pair
            (hext2.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst))
            (hext2.comp (Primrec.fst.comp Primrec.fst) Primrec.snd))
          (Primrec.const [])
      exact h2.to₂
    exact h1.to₂
  have hextra : Primrec fun a =>
      bif fhas a then
        [(rawCliqueSize (fR a) (fL a) + fb1 a,
          pairExt2 (rawCliqueSize (fR a) (fL a)) (fr1 a) (fa1 a) (fa2 a) (fb2 a))]
      else [] :=
    Primrec.cond hhas
      (Primrec.list_cons.comp
        (Primrec.pair (Primrec.nat_add.comp hm hb1) (hext2.comp Primrec.id hb2))
        (Primrec.const []))
      (Primrec.const [])
  exact Primrec.pair hnv
    (Primrec.pair
      (Primrec.list_append.comp he1 he2)
      (Primrec.list_append.comp
        (Primrec.list_append.comp hneq1 (Primrec.list_append.comp hneq2a hneq2b))
        hextra))

private lemma primrec_getRawArrow : Primrec₂ getRawArrow := by
  unfold getRawArrow
  exact (Primrec.option_getD.comp
    (Primrec.list_getElem?.comp Primrec.fst Primrec.snd)
    (Primrec.const (0, 0, 3, 0))).to₂

private lemma primrec_rawArrowArity : Primrec₂ rawArrowArity := by
  unfold rawArrowArity
  have htag : Primrec fun p : ℕ × (ℕ × ℕ × ℕ × ℕ) => p.2.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hc : Primrec fun p : ℕ × (ℕ × ℕ × ℕ × ℕ) => (p.2.2.2.1 == 0 || p.2.2.2.1 == 1) :=
    Primrec.or.comp (Primrec.beq.comp htag (Primrec.const 0)) (Primrec.beq.comp htag (Primrec.const 1))
  exact (Primrec.ite (Primrec.eq.comp hc (Primrec.const true))
    (Primrec.nat_add.comp Primrec.fst (Primrec.const 3))
    (Primrec.nat_add.comp Primrec.fst (Primrec.const 2))).to₂

private lemma primrec_rawFieldKindCode :
    Primrec fun q : (ℕ × (ℕ × ℕ × ℕ × ℕ)) × ℕ => rawFieldKindCode q.1.1 q.1.2 q.2 := by
  unfold rawFieldKindCode
  have hR : Primrec fun q : (ℕ × (ℕ × ℕ × ℕ × ℕ)) × ℕ => q.1.1 := Primrec.fst.comp Primrec.fst
  have hreg : Primrec fun q : (ℕ × (ℕ × ℕ × ℕ × ℕ)) × ℕ => q.1.2.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
  have hk : Primrec fun q : (ℕ × (ℕ × ℕ × ℕ × ℕ)) × ℕ => q.2 := Primrec.snd
  exact Primrec.ite (Primrec.nat_lt.comp hk (Primrec.const 2)) (Primrec.const 0)
    (Primrec.ite (Primrec.nat_lt.comp hk (Primrec.nat_add.comp hR (Primrec.const 2)))
      (Primrec.nat_add.comp (Primrec.nat_sub.comp hk (Primrec.const 2)) (Primrec.const 1))
      (Primrec.nat_add.comp hreg (Primrec.const 1)))

private lemma primrec_rawDstRegIdx :
    Primrec fun q : (ℕ × (ℕ × ℕ × ℕ × ℕ)) × ℕ => rawDstRegIdx q.1.1 q.1.2 q.2 := by
  unfold rawDstRegIdx
  have hR : Primrec fun q : (ℕ × (ℕ × ℕ × ℕ × ℕ)) × ℕ => q.1.1 := Primrec.fst.comp Primrec.fst
  have htag : Primrec fun q : (ℕ × (ℕ × ℕ × ℕ × ℕ)) × ℕ => q.1.2.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
  have hreg : Primrec fun q : (ℕ × (ℕ × ℕ × ℕ × ℕ)) × ℕ => q.1.2.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
  have hr : Primrec fun q : (ℕ × (ℕ × ℕ × ℕ × ℕ)) × ℕ => q.2 := Primrec.snd
  have hc : Primrec fun q : (ℕ × (ℕ × ℕ × ℕ × ℕ)) × ℕ =>
      (q.1.2.2.2.1 == 0 || q.1.2.2.2.1 == 1) && (q.1.2.2.2.2 == q.2) :=
    Primrec.and.comp
      (Primrec.or.comp (Primrec.beq.comp htag (Primrec.const 0)) (Primrec.beq.comp htag (Primrec.const 1)))
      (Primrec.beq.comp hreg hr)
  exact Primrec.ite (Primrec.eq.comp hc (Primrec.const true))
    (Primrec.nat_add.comp hR (Primrec.const 2))
    (Primrec.nat_add.comp (Primrec.const 2) hr)

private lemma primrec_rawTimeRegIdx :
    Primrec fun q : ((ℕ × (ℕ × ℕ × ℕ × ℕ)) × ℕ) × ℕ => rawTimeRegIdx q.1.1.1 q.1.1.2 q.1.2 q.2 := by
  unfold rawTimeRegIdx
  have hb : Primrec fun q : ((ℕ × (ℕ × ℕ × ℕ × ℕ)) × ℕ) × ℕ => q.1.2 == 0 :=
    Primrec.beq.comp (Primrec.snd.comp Primrec.fst) (Primrec.const 0)
  exact Primrec.ite (Primrec.eq.comp hb (Primrec.const true))
    (Primrec.nat_add.comp (Primrec.const 2) Primrec.snd)
    (primrec_rawDstRegIdx.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd))

private lemma primrec_rawTimeState :
    Primrec₂ rawTimeState := by
  unfold rawTimeState
  have hb : Primrec fun p : (ℕ × ℕ × ℕ × ℕ) × ℕ => p.2 == 0 :=
    Primrec.beq.comp Primrec.snd (Primrec.const 0)
  exact (Primrec.ite (Primrec.eq.comp hb (Primrec.const true))
    (Primrec.fst.comp Primrec.fst)
    (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))).to₂

private lemma primrec_rawPairRecordDiagPack : Primrec rawPairRecordDiagPack := by
  unfold rawPairRecordDiagPack
  exact primrec_rawPairRecordDiag
    (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
    (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
    (Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
    (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
    (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
    (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
    (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
    (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
    (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
    (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
    (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))

private lemma primrec_ctxHeader :
    Primrec fun c : ArrowPairCtx =>
      ((c.1.1, c.1.2), (c.2.1.1, rawArrowArity c.1.1 c.2.1.2),
        (c.2.2.1, rawArrowArity c.1.1 c.2.2.2)) := by
  have hR : Primrec fun c : ArrowPairCtx => c.1.1 := Primrec.fst.comp Primrec.fst
  have ha1 : Primrec fun c : ArrowPairCtx => c.2.1.2 := Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  have ha2 : Primrec fun c : ArrowPairCtx => c.2.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  exact Primrec.pair Primrec.fst
    (Primrec.pair
      (Primrec.pair (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)) (primrec_rawArrowArity.comp hR ha1))
      (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) (primrec_rawArrowArity.comp hR ha2)))

private lemma primrec_rawRule4_d41 : Primrec rawRule4_d41 := by
  unfold rawRule4_d41
  have hR : Primrec fun c : ArrowPairCtx => c.1.1 := Primrec.fst.comp Primrec.fst
  have ha1 : Primrec fun c : ArrowPairCtx => c.2.1.2 := Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  have ha2 : Primrec fun c : ArrowPairCtx => c.2.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  refine Primrec.list_flatMap (Primrec.list_range.comp (primrec_rawArrowArity.comp hR ha1)) ?_
  have h1 : Primrec fun ck : ArrowPairCtx × ℕ =>
      (List.range (rawArrowArity ck.1.1.1 ck.1.2.2.2)).flatMap fun k₂ =>
        bif !(rawFieldKindCode ck.1.1.1 ck.1.2.1.2 ck.2 ==
              rawFieldKindCode ck.1.1.1 ck.1.2.2.2 k₂) then
          [rawPairRecordDiagPack
            (((ck.1.1.1, ck.1.1.2), (ck.1.2.1.1, rawArrowArity ck.1.1.1 ck.1.2.1.2),
              (ck.1.2.2.1, rawArrowArity ck.1.1.1 ck.1.2.2.2)), ((ck.2, k₂), false, (0, 0)))]
        else [] := by
    refine Primrec.list_flatMap
      (Primrec.list_range.comp ((primrec_rawArrowArity.comp hR ha2).comp Primrec.fst)) ?_
    have hc : Primrec fun q : (ArrowPairCtx × ℕ) × ℕ => q.1.1 := Primrec.fst.comp Primrec.fst
    have hk1 : Primrec fun q : (ArrowPairCtx × ℕ) × ℕ => q.1.2 := Primrec.snd.comp Primrec.fst
    exact (Primrec.cond
      (Primrec.not.comp (Primrec.beq.comp
        (primrec_rawFieldKindCode.comp (Primrec.pair (Primrec.pair (hR.comp hc) (ha1.comp hc)) hk1))
        (primrec_rawFieldKindCode.comp (Primrec.pair (Primrec.pair (hR.comp hc) (ha2.comp hc)) Primrec.snd))))
      (Primrec.list_cons.comp
        (primrec_rawPairRecordDiagPack.comp
          (Primrec.pair (primrec_ctxHeader.comp hc)
            (Primrec.pair (Primrec.pair hk1 Primrec.snd) (Primrec.const (false, (0, 0))))))
        (Primrec.const []))
      (Primrec.const [])).to₂
  exact h1.to₂

private lemma primrec_rawRule4_d42aS : Primrec rawRule4_d42aS := by
  unfold rawRule4_d42aS
  have ha1 : Primrec fun c : ArrowPairCtx => c.2.1.2 := Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  have ha2 : Primrec fun c : ArrowPairCtx => c.2.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  refine Primrec.list_flatMap (Primrec.const (List.range 2)) ?_
  have h1 : Primrec fun cb : ArrowPairCtx × ℕ =>
      (List.range 2).flatMap fun b₂ =>
        bif !(rawTimeState cb.1.2.1.2 cb.2 == rawTimeState cb.1.2.2.2 b₂) then
          [rawPairRecordDiagPack
            (((cb.1.1.1, cb.1.1.2), (cb.1.2.1.1, rawArrowArity cb.1.1.1 cb.1.2.1.2),
              (cb.1.2.2.1, rawArrowArity cb.1.1.1 cb.1.2.2.2)), ((cb.2, b₂), false, (0, 0)))]
        else [] := by
    refine Primrec.list_flatMap (Primrec.const (List.range 2)) ?_
    have hc : Primrec fun q : (ArrowPairCtx × ℕ) × ℕ => q.1.1 := Primrec.fst.comp Primrec.fst
    have hb1 : Primrec fun q : (ArrowPairCtx × ℕ) × ℕ => q.1.2 := Primrec.snd.comp Primrec.fst
    exact (Primrec.cond
      (Primrec.not.comp (Primrec.beq.comp
        (primrec_rawTimeState.comp (ha1.comp hc) hb1)
        (primrec_rawTimeState.comp (ha2.comp hc) Primrec.snd)))
      (Primrec.list_cons.comp
        (primrec_rawPairRecordDiagPack.comp
          (Primrec.pair (primrec_ctxHeader.comp hc)
            (Primrec.pair (Primrec.pair hb1 Primrec.snd) (Primrec.const (false, (0, 0))))))
        (Primrec.const []))
      (Primrec.const [])).to₂
  exact h1.to₂

private lemma primrec_rawRule4_d42aR : Primrec rawRule4_d42aR := by
  unfold rawRule4_d42aR
  have hR : Primrec fun c : ArrowPairCtx => c.1.1 := Primrec.fst.comp Primrec.fst
  have ha1 : Primrec fun c : ArrowPairCtx => c.2.1.2 := Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  have ha2 : Primrec fun c : ArrowPairCtx => c.2.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  refine Primrec.list_flatMap (Primrec.const (List.range 2)) ?_
  have h1 : Primrec fun cb : ArrowPairCtx × ℕ =>
      (List.range 2).flatMap fun b₂ =>
        (List.range cb.1.1.1).map fun r =>
          rawPairRecordDiagPack
            (((cb.1.1.1, cb.1.1.2), (cb.1.2.1.1, rawArrowArity cb.1.1.1 cb.1.2.1.2),
              (cb.1.2.2.1, rawArrowArity cb.1.1.1 cb.1.2.2.2)),
              ((cb.2, b₂), true, (rawTimeRegIdx cb.1.1.1 cb.1.2.1.2 cb.2 r,
                rawTimeRegIdx cb.1.1.1 cb.1.2.2.2 b₂ r))) := by
    refine Primrec.list_flatMap (Primrec.const (List.range 2)) ?_
    have h2 : Primrec fun cbb : (ArrowPairCtx × ℕ) × ℕ =>
        (List.range cbb.1.1.1.1).map fun r =>
          rawPairRecordDiagPack
            (((cbb.1.1.1.1, cbb.1.1.1.2), (cbb.1.1.2.1.1, rawArrowArity cbb.1.1.1.1 cbb.1.1.2.1.2),
              (cbb.1.1.2.2.1, rawArrowArity cbb.1.1.1.1 cbb.1.1.2.2.2)),
              ((cbb.1.2, cbb.2), true, (rawTimeRegIdx cbb.1.1.1.1 cbb.1.1.2.1.2 cbb.1.2 r,
                rawTimeRegIdx cbb.1.1.1.1 cbb.1.1.2.2.2 cbb.2 r))) := by
      refine Primrec.list_map (Primrec.list_range.comp (hR.comp (Primrec.fst.comp Primrec.fst))) ?_
      have hc : Primrec fun q : ((ArrowPairCtx × ℕ) × ℕ) × ℕ => q.1.1.1 :=
        Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
      have hb1 : Primrec fun q : ((ArrowPairCtx × ℕ) × ℕ) × ℕ => q.1.1.2 :=
        Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
      have hb2 : Primrec fun q : ((ArrowPairCtx × ℕ) × ℕ) × ℕ => q.1.2 :=
        Primrec.snd.comp Primrec.fst
      exact (primrec_rawPairRecordDiagPack.comp
        (Primrec.pair (primrec_ctxHeader.comp hc)
          (Primrec.pair (Primrec.pair hb1 hb2)
            (Primrec.pair (Primrec.const true)
              (Primrec.pair
                (primrec_rawTimeRegIdx.comp
                  (Primrec.pair (Primrec.pair (Primrec.pair (hR.comp hc) (ha1.comp hc)) hb1) Primrec.snd))
                (primrec_rawTimeRegIdx.comp
                  (Primrec.pair (Primrec.pair (Primrec.pair (hR.comp hc) (ha2.comp hc)) hb2) Primrec.snd))))))).to₂
    exact h2.to₂
  exact h1.to₂

private lemma primrec_rawRule4_d42bL : Primrec rawRule4_d42bL := by
  unfold rawRule4_d42bL
  exact Primrec.cond
    (Primrec.not.comp (Primrec.beq.comp
      (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))))
    (Primrec.list_cons.comp
      (primrec_rawPairRecordDiagPack.comp
        (Primrec.pair primrec_ctxHeader (Primrec.const ((0, 0), false, (0, 0)))))
      (Primrec.const []))
    (Primrec.const [])

private lemma primrec_rawRule4_d42bT : Primrec rawRule4_d42bT := by
  unfold rawRule4_d42bT
  have hR : Primrec fun c : ArrowPairCtx => c.1.1 := Primrec.fst.comp Primrec.fst
  have ha1 : Primrec fun c : ArrowPairCtx => c.2.1.2 := Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  refine Primrec.cond
    (Primrec.beq.comp
      (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
    ?_ (Primrec.const [])
  refine Primrec.list_flatMap (Primrec.list_range.comp (primrec_rawArrowArity.comp hR ha1)) ?_
  exact (Primrec.cond (Primrec.not.comp (Primrec.beq.comp Primrec.snd (Primrec.const 0)))
    (Primrec.list_cons.comp
      (primrec_rawPairRecordDiagPack.comp
        (Primrec.pair (primrec_ctxHeader.comp Primrec.fst)
          (Primrec.pair (Primrec.const (0, 0))
            (Primrec.pair (Primrec.const true) (Primrec.pair Primrec.snd Primrec.snd)))))
      (Primrec.const []))
    (Primrec.const [])).to₂

private lemma primrec_rawRule4_d43 : Primrec rawRule4_d43 := by
  unfold rawRule4_d43
  have hR : Primrec fun c : ArrowPairCtx => c.1.1 := Primrec.fst.comp Primrec.fst
  refine Primrec.list_flatMap (Primrec.list_range.comp hR) ?_
  have hc : Primrec fun cr : ArrowPairCtx × ℕ => cr.1 := Primrec.fst
  have htag1 : Primrec fun cr : ArrowPairCtx × ℕ => cr.1.2.1.2.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp hc)))))
  have hreg1 : Primrec fun cr : ArrowPairCtx × ℕ => cr.1.2.1.2.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp hc)))))
  have htag2 : Primrec fun cr : ArrowPairCtx × ℕ => cr.1.2.2.2.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hc)))))
  have hreg2 : Primrec fun cr : ArrowPairCtx × ℕ => cr.1.2.2.2.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hc)))))
  have hisS1 : Primrec fun cr : ArrowPairCtx × ℕ =>
      (cr.1.2.1.2.2.2.1 == 0 || cr.1.2.1.2.2.2.1 == 1) && (cr.1.2.1.2.2.2.2 == cr.2) :=
    Primrec.and.comp
      (Primrec.or.comp (Primrec.beq.comp htag1 (Primrec.const 0)) (Primrec.beq.comp htag1 (Primrec.const 1)))
      (Primrec.beq.comp hreg1 Primrec.snd)
  have hisS2 : Primrec fun cr : ArrowPairCtx × ℕ =>
      (cr.1.2.2.2.2.2.1 == 0 || cr.1.2.2.2.2.2.1 == 1) && (cr.1.2.2.2.2.2.2 == cr.2) :=
    Primrec.and.comp
      (Primrec.or.comp (Primrec.beq.comp htag2 (Primrec.const 0)) (Primrec.beq.comp htag2 (Primrec.const 1)))
      (Primrec.beq.comp hreg2 Primrec.snd)
  have hisZ1 : Primrec fun cr : ArrowPairCtx × ℕ =>
      (cr.1.2.1.2.2.2.1 == 2) && (cr.1.2.1.2.2.2.2 == cr.2) :=
    Primrec.and.comp (Primrec.beq.comp htag1 (Primrec.const 2)) (Primrec.beq.comp hreg1 Primrec.snd)
  have h2r : Primrec fun cr : ArrowPairCtx × ℕ => 2 + cr.2 := Primrec.nat_add.comp (Primrec.const 2) Primrec.snd
  have hR2 : Primrec fun cr : ArrowPairCtx × ℕ => cr.1.1.1 + 2 :=
    Primrec.nat_add.comp (hR.comp hc) (Primrec.const 2)
  have hs1 : Primrec fun cr : ArrowPairCtx × ℕ => if cr.1.2.1.2.2.2.1 == 0 then 2 + cr.2 else cr.1.1.1 + 2 :=
    Primrec.ite (Primrec.eq.comp (Primrec.beq.comp htag1 (Primrec.const 0)) (Primrec.const true)) h2r hR2
  have ht1 : Primrec fun cr : ArrowPairCtx × ℕ => if cr.1.2.1.2.2.2.1 == 0 then cr.1.1.1 + 2 else 2 + cr.2 :=
    Primrec.ite (Primrec.eq.comp (Primrec.beq.comp htag1 (Primrec.const 0)) (Primrec.const true)) hR2 h2r
  have hs2 : Primrec fun cr : ArrowPairCtx × ℕ => if cr.1.2.2.2.2.2.1 == 0 then 2 + cr.2 else cr.1.1.1 + 2 :=
    Primrec.ite (Primrec.eq.comp (Primrec.beq.comp htag2 (Primrec.const 0)) (Primrec.const true)) h2r hR2
  have ht2 : Primrec fun cr : ArrowPairCtx × ℕ => if cr.1.2.2.2.2.2.1 == 0 then cr.1.1.1 + 2 else 2 + cr.2 :=
    Primrec.ite (Primrec.eq.comp (Primrec.beq.comp htag2 (Primrec.const 0)) (Primrec.const true)) hR2 h2r
  have hhdr := primrec_ctxHeader.comp hc
  have hd3ab : Primrec fun cr : ArrowPairCtx × ℕ =>
      bif ((cr.1.2.1.2.2.2.1 == 0 || cr.1.2.1.2.2.2.1 == 1) && (cr.1.2.1.2.2.2.2 == cr.2)) &&
          ((cr.1.2.2.2.2.2.1 == 0 || cr.1.2.2.2.2.2.1 == 1) && (cr.1.2.2.2.2.2.2 == cr.2)) then
        [rawPairRecordDiagPack
          (((cr.1.1.1, cr.1.1.2), (cr.1.2.1.1, rawArrowArity cr.1.1.1 cr.1.2.1.2),
            (cr.1.2.2.1, rawArrowArity cr.1.1.1 cr.1.2.2.2)),
            ((if cr.1.2.1.2.2.2.1 == 0 then 2 + cr.2 else cr.1.1.1 + 2,
              if cr.1.2.2.2.2.2.1 == 0 then 2 + cr.2 else cr.1.1.1 + 2), true,
              (if cr.1.2.1.2.2.2.1 == 0 then cr.1.1.1 + 2 else 2 + cr.2,
               if cr.1.2.2.2.2.2.1 == 0 then cr.1.1.1 + 2 else 2 + cr.2))),
         rawPairRecordDiagPack
          (((cr.1.1.1, cr.1.1.2), (cr.1.2.1.1, rawArrowArity cr.1.1.1 cr.1.2.1.2),
            (cr.1.2.2.1, rawArrowArity cr.1.1.1 cr.1.2.2.2)),
            ((if cr.1.2.1.2.2.2.1 == 0 then cr.1.1.1 + 2 else 2 + cr.2,
              if cr.1.2.2.2.2.2.1 == 0 then cr.1.1.1 + 2 else 2 + cr.2), true,
              (if cr.1.2.1.2.2.2.1 == 0 then 2 + cr.2 else cr.1.1.1 + 2,
               if cr.1.2.2.2.2.2.1 == 0 then 2 + cr.2 else cr.1.1.1 + 2)))]
      else [] :=
    Primrec.cond (Primrec.and.comp hisS1 hisS2)
      (Primrec.list_cons.comp
        (primrec_rawPairRecordDiagPack.comp
          (Primrec.pair hhdr (Primrec.pair (Primrec.pair hs1 hs2)
            (Primrec.pair (Primrec.const true) (Primrec.pair ht1 ht2)))))
        (Primrec.list_cons.comp
          (primrec_rawPairRecordDiagPack.comp
            (Primrec.pair hhdr (Primrec.pair (Primrec.pair ht1 ht2)
              (Primrec.pair (Primrec.const true) (Primrec.pair hs1 hs2)))))
          (Primrec.const [])))
      (Primrec.const [])
  have hd3c : Primrec fun cr : ArrowPairCtx × ℕ =>
      bif ((cr.1.2.1.2.2.2.1 == 2) && (cr.1.2.1.2.2.2.2 == cr.2)) &&
          ((cr.1.2.2.2.2.2.1 == 0 || cr.1.2.2.2.2.2.1 == 1) && (cr.1.2.2.2.2.2.2 == cr.2)) then
        [rawPairRecordDiagPack
          (((cr.1.1.1, cr.1.1.2), (cr.1.2.1.1, rawArrowArity cr.1.1.1 cr.1.2.1.2),
            (cr.1.2.2.1, rawArrowArity cr.1.1.1 cr.1.2.2.2)),
            ((2 + cr.2, if cr.1.2.2.2.2.2.1 == 0 then cr.1.1.1 + 2 else 2 + cr.2), false, (0, 0)))]
      else [] :=
    Primrec.cond (Primrec.and.comp hisZ1 hisS2)
      (Primrec.list_cons.comp
        (primrec_rawPairRecordDiagPack.comp
          (Primrec.pair hhdr (Primrec.pair (Primrec.pair h2r ht2) (Primrec.const (false, (0, 0))))))
        (Primrec.const []))
      (Primrec.const [])
  exact (Primrec.list_append.comp hd3ab hd3c).to₂

private lemma primrec_rawRule4Diagrams : Primrec rawRule4Diagrams := by
  unfold rawRule4Diagrams
  refine Primrec.list_flatMap
    (Primrec.list_range.comp (Primrec.list_length.comp (Primrec.snd.comp Primrec.snd))) ?_
  have houter : Primrec fun rj1 : RawMachine × ℕ =>
      (List.range rj1.1.2.2.length).flatMap fun j₂ =>
        let c : ArrowPairCtx :=
          ((rj1.1.2.1, rj1.1.2.2.length), (rj1.2, getRawArrow rj1.1.2.2 rj1.2),
            (j₂, getRawArrow rj1.1.2.2 j₂))
        rawRule4_d41 c ++ rawRule4_d42aS c ++ rawRule4_d42aR c ++
          rawRule4_d42bL c ++ rawRule4_d42bT c ++ rawRule4_d43 c := by
    refine Primrec.list_flatMap
      (Primrec.list_range.comp
        (Primrec.list_length.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))) ?_
    have hctx : Primrec fun q : (RawMachine × ℕ) × ℕ =>
        (((q.1.1.2.1, q.1.1.2.2.length),
          (q.1.2, getRawArrow q.1.1.2.2 q.1.2),
          (q.2, getRawArrow q.1.1.2.2 q.2)) : ArrowPairCtx) :=
      Primrec.pair
        (Primrec.pair
          (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
          (Primrec.list_length.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))))
        (Primrec.pair
          (Primrec.pair (Primrec.snd.comp Primrec.fst)
            (primrec_getRawArrow.comp
              (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
              (Primrec.snd.comp Primrec.fst)))
          (Primrec.pair Primrec.snd
            (primrec_getRawArrow.comp
              (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
              Primrec.snd)))
    exact (Primrec.list_append.comp
      (Primrec.list_append.comp
        (Primrec.list_append.comp
          (Primrec.list_append.comp
            (Primrec.list_append.comp
              (primrec_rawRule4_d41.comp hctx) (primrec_rawRule4_d42aS.comp hctx))
            (primrec_rawRule4_d42aR.comp hctx))
          (primrec_rawRule4_d42bL.comp hctx))
        (primrec_rawRule4_d42bT.comp hctx))
      (primrec_rawRule4_d43.comp hctx)).to₂
  exact houter.to₂

private lemma primrec_rawDiag1a : Primrec rawDiag1a := by
  unfold rawDiag1a
  have hnv : Primrec fun m : ℕ => 2 * m - 1 :=
    Primrec.nat_sub.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id) (Primrec.const 1)
  have hm1 : Primrec fun m : ℕ => m - 1 := Primrec.nat_sub.comp Primrec.id (Primrec.const 1)
  have hc1 : Primrec fun m : ℕ => rawCliqueEdges 0 m :=
    primrec_rawCliqueEdges.comp (Primrec.const 0) Primrec.id
  have hc2a : Primrec fun m : ℕ => (List.range (m - 1)).map fun i => (0, m + i) :=
    Primrec.list_map (Primrec.list_range.comp hm1)
      (Primrec.pair (Primrec.const 0) (Primrec.nat_add.comp Primrec.fst Primrec.snd)).to₂
  have hc2b : Primrec fun m : ℕ => rawCliqueEdges m (m - 1) :=
    primrec_rawCliqueEdges.comp Primrec.id hm1
  have hneq : Primrec fun m : ℕ => (List.range (m - 1)).map fun i => (1, m + i) :=
    Primrec.list_map (Primrec.list_range.comp hm1)
      (Primrec.pair (Primrec.const 1) (Primrec.nat_add.comp Primrec.fst Primrec.snd)).to₂
  exact Primrec.pair hnv (Primrec.pair (Primrec.list_append.comp hc1 (Primrec.list_append.comp hc2a hc2b)) hneq)

private lemma primrec_rawDiag1b : Primrec rawDiag1b := by
  unfold rawDiag1b
  have h2m : Primrec fun m : ℕ => 2 * m := Primrec.nat_mul.comp (Primrec.const 2) Primrec.id
  have he : Primrec fun m : ℕ => rawCliqueEdges 0 m ++ rawCliqueEdges m m ++ [(0, m)] :=
    Primrec.list_append.comp
      (Primrec.list_append.comp (primrec_rawCliqueEdges.comp (Primrec.const 0) Primrec.id)
        (primrec_rawCliqueEdges.comp Primrec.id Primrec.id))
      (Primrec.list_cons.comp (Primrec.pair (Primrec.const 0) Primrec.id) (Primrec.const []))
  have hneq : Primrec fun m : ℕ => rawCrossPairs 0 m m m :=
    primrec_rawCrossPairs.comp (Primrec.pair (Primrec.pair (Primrec.const 0) Primrec.id)
      (Primrec.pair Primrec.id Primrec.id))
  exact Primrec.pair h2m (Primrec.pair he hneq)

private lemma primrec_rawDiag2a : Primrec rawDiag2a := by
  unfold rawDiag2a
  have hnv : Primrec fun m : ℕ => m + 2 := Primrec.nat_add.comp Primrec.id (Primrec.const 2)
  have hm1 : Primrec fun m : ℕ => m + 1 := Primrec.nat_add.comp Primrec.id (Primrec.const 1)
  have he : Primrec fun m : ℕ => rawCliqueEdges 0 m ++ [(0, m), (0, m + 1)] :=
    Primrec.list_append.comp (primrec_rawCliqueEdges.comp (Primrec.const 0) Primrec.id)
      (Primrec.list_cons.comp (Primrec.pair (Primrec.const 0) Primrec.id)
        (Primrec.list_cons.comp (Primrec.pair (Primrec.const 0) hm1) (Primrec.const [])))
  have hneq : Primrec fun m : ℕ =>
      ((List.range m).map fun c => (m, c)) ++ ((List.range m).map fun c => (m + 1, c)) ++ [(m, m + 1)] :=
    Primrec.list_append.comp
      (Primrec.list_append.comp
        (Primrec.list_map (Primrec.list_range.comp Primrec.id) (Primrec.pair Primrec.fst Primrec.snd).to₂)
        (Primrec.list_map (Primrec.list_range.comp Primrec.id)
          (Primrec.pair (hm1.comp Primrec.fst) Primrec.snd).to₂))
      (Primrec.list_cons.comp (Primrec.pair Primrec.id hm1) (Primrec.const []))
  exact Primrec.pair hnv (Primrec.pair he hneq)

private lemma primrec_rawDiag2b : Primrec₂ rawDiag2b := by
  unfold rawDiag2b
  have hN1 : Primrec fun p : ℕ × ℕ => p.2 + 1 := Primrec.nat_add.comp Primrec.snd (Primrec.const 1)
  have hnv : Primrec fun p : ℕ × ℕ => p.1 + (p.2 + 1) := Primrec.nat_add.comp Primrec.fst hN1
  have he : Primrec fun p : ℕ × ℕ =>
      rawCliqueEdges 0 p.1 ++ (List.range (p.2 + 1)).map fun i => (i, p.1 + i) :=
    Primrec.list_append.comp (primrec_rawCliqueEdges.comp (Primrec.const 0) Primrec.fst)
      (Primrec.list_map (Primrec.list_range.comp hN1)
        (Primrec.pair Primrec.snd (Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)).to₂)
  have hneq : Primrec fun p : ℕ × ℕ => rawCrossPairs p.1 (p.2 + 1) 0 p.1 :=
    primrec_rawCrossPairs.comp (Primrec.pair (Primrec.pair Primrec.fst hN1) (Primrec.pair (Primrec.const 0) Primrec.fst))
  exact (Primrec.pair hnv (Primrec.pair he hneq)).to₂

private lemma primrec_rawDiag3a : Primrec rawDiag3a := by
  unfold rawDiag3a
  have h2m : Primrec fun m : ℕ => 2 * m := Primrec.nat_mul.comp (Primrec.const 2) Primrec.id
  have h2m1 : Primrec fun m : ℕ => 2 * m + 1 := Primrec.nat_add.comp h2m (Primrec.const 1)
  have hnv : Primrec fun m : ℕ => 2 * m + 2 := Primrec.nat_add.comp h2m (Primrec.const 2)
  have he : Primrec fun m : ℕ =>
      rawCliqueEdges 0 m ++ rawCliqueEdges m m ++ [(0, 2 * m), (m, 2 * m + 1), (2 * m, 2 * m + 1)] :=
    Primrec.list_append.comp
      (Primrec.list_append.comp (primrec_rawCliqueEdges.comp (Primrec.const 0) Primrec.id)
        (primrec_rawCliqueEdges.comp Primrec.id Primrec.id))
      (Primrec.list_cons.comp (Primrec.pair (Primrec.const 0) h2m)
        (Primrec.list_cons.comp (Primrec.pair Primrec.id h2m1)
          (Primrec.list_cons.comp (Primrec.pair h2m h2m1) (Primrec.const []))))
  have hneq : Primrec fun m : ℕ =>
      ((List.range m).map fun c => (2 * m, c)) ++
      ((List.range m).map fun c => (2 * m + 1, m + c)) ++ [(2 * m, 2 * m + 1)] :=
    Primrec.list_append.comp
      (Primrec.list_append.comp
        (Primrec.list_map (Primrec.list_range.comp Primrec.id)
          (Primrec.pair (h2m.comp Primrec.fst) Primrec.snd).to₂)
        (Primrec.list_map (Primrec.list_range.comp Primrec.id)
          (Primrec.pair (h2m1.comp Primrec.fst) (Primrec.nat_add.comp Primrec.fst Primrec.snd)).to₂))
      (Primrec.list_cons.comp (Primrec.pair h2m h2m1) (Primrec.const []))
  exact Primrec.pair hnv (Primrec.pair he hneq)

private lemma primrec_rawDiag3b : Primrec rawDiag3b := by
  unfold rawDiag3b
  have h2m : Primrec fun m : ℕ => 2 * m := Primrec.nat_mul.comp (Primrec.const 2) Primrec.id
  have h2m1 : Primrec fun m : ℕ => 2 * m + 1 := Primrec.nat_add.comp h2m (Primrec.const 1)
  have h2m2 : Primrec fun m : ℕ => 2 * m + 2 := Primrec.nat_add.comp h2m (Primrec.const 2)
  have hnv : Primrec fun m : ℕ => 2 * m + 3 := Primrec.nat_add.comp h2m (Primrec.const 3)
  have he : Primrec fun m : ℕ =>
      rawCliqueEdges 0 m ++ rawCliqueEdges m m ++
        [(0, 2 * m), (m, 2 * m + 1), (2 * m + 2, 2 * m), (2 * m + 2, 2 * m + 1)] :=
    Primrec.list_append.comp
      (Primrec.list_append.comp (primrec_rawCliqueEdges.comp (Primrec.const 0) Primrec.id)
        (primrec_rawCliqueEdges.comp Primrec.id Primrec.id))
      (Primrec.list_cons.comp (Primrec.pair (Primrec.const 0) h2m)
        (Primrec.list_cons.comp (Primrec.pair Primrec.id h2m1)
          (Primrec.list_cons.comp (Primrec.pair h2m2 h2m)
            (Primrec.list_cons.comp (Primrec.pair h2m2 h2m1) (Primrec.const [])))))
  have hneq : Primrec fun m : ℕ =>
      ((List.range m).map fun c => (2 * m, c)) ++
      ((List.range m).map fun c => (2 * m + 1, m + c)) ++ [(2 * m, 2 * m + 1)] :=
    Primrec.list_append.comp
      (Primrec.list_append.comp
        (Primrec.list_map (Primrec.list_range.comp Primrec.id)
          (Primrec.pair (h2m.comp Primrec.fst) Primrec.snd).to₂)
        (Primrec.list_map (Primrec.list_range.comp Primrec.id)
          (Primrec.pair (h2m1.comp Primrec.fst) (Primrec.nat_add.comp Primrec.fst Primrec.snd)).to₂))
      (Primrec.list_cons.comp (Primrec.pair h2m h2m1) (Primrec.const []))
  exact Primrec.pair hnv (Primrec.pair he hneq)

/-- `encodeRawMachine` is primitive recursive. -/
theorem primrec_encodeRawMachine : Primrec encodeRawMachine := by
  unfold encodeRawMachine rawMachineDiagrams
  have hR : Primrec fun raw : RawMachine => raw.2.1 := Primrec.fst.comp Primrec.snd
  have hL : Primrec fun raw : RawMachine => raw.2.2.length :=
    Primrec.list_length.comp (Primrec.snd.comp Primrec.snd)
  have hN : Primrec fun raw : RawMachine => rawOutEdgeBound raw.2.1 raw.2.2.length :=
    primrec_rawOutEdgeBound.comp hR hL
  have hm : Primrec fun raw : RawMachine => rawCliqueSize raw.2.1 raw.2.2.length :=
    primrec_rawCliqueSize.comp hR hL
  have hbase : Primrec fun raw : RawMachine =>
      [rawDiag1a (rawCliqueSize raw.2.1 raw.2.2.length),
       rawDiag1b (rawCliqueSize raw.2.1 raw.2.2.length),
       rawDiag2a (rawCliqueSize raw.2.1 raw.2.2.length),
       rawDiag2b (rawCliqueSize raw.2.1 raw.2.2.length) (rawOutEdgeBound raw.2.1 raw.2.2.length),
       rawDiag3a (rawCliqueSize raw.2.1 raw.2.2.length),
       rawDiag3b (rawCliqueSize raw.2.1 raw.2.2.length)] :=
    Primrec.list_cons.comp (primrec_rawDiag1a.comp hm)
      (Primrec.list_cons.comp (primrec_rawDiag1b.comp hm)
        (Primrec.list_cons.comp (primrec_rawDiag2a.comp hm)
          (Primrec.list_cons.comp (primrec_rawDiag2b.comp hm hN)
            (Primrec.list_cons.comp (primrec_rawDiag3a.comp hm)
              (Primrec.list_cons.comp (primrec_rawDiag3b.comp hm) (Primrec.const []))))))
  have hdiags : Primrec rawMachineDiagrams :=
    Primrec.list_append.comp hbase primrec_rawRule4Diagrams
  exact Primrec.list_flatMap hdiags (primrec_rawDiagramToFinGraphs.comp Primrec.snd).to₂

/-- `encodeRawMachine` is computable. -/
theorem computable_encodeRawMachine : Computable encodeRawMachine :=
  primrec_encodeRawMachine.to_comp

/-! #### Validity and Connectedness of Every Diagram in `rawMachineDiagrams` -/

lemma mem_rawCliqueEdges {start len : ℕ} {e : ℕ × ℕ} :
    e ∈ rawCliqueEdges start len ↔
      ∃ i j, i < len ∧ j < len ∧ i < j ∧ e = (start + i, start + j) := by
  unfold rawCliqueEdges
  simp only [List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨i, hi, j, hj, hmem⟩
    by_cases hlt : i < j
    · simp only [hlt, decide_true, Bool.cond_true, List.mem_singleton] at hmem
      exact ⟨i, j, hi, hj, hlt, hmem⟩
    · simp [hlt] at hmem
  · rintro ⟨i, j, hi, hj, hlt, rfl⟩
    exact ⟨i, hi, j, hj, by simp [hlt]⟩

lemma mem_rawCrossPairs {a la b lb : ℕ} {e : ℕ × ℕ} :
    e ∈ rawCrossPairs a la b lb ↔
      ∃ i j, i < la ∧ j < lb ∧ e = (a + i, b + j) := by
  unfold rawCrossPairs
  simp only [List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, j, hj, rfl⟩; exact ⟨i, j, hi, hj, rfl⟩
  · rintro ⟨i, j, hi, hj, rfl⟩; exact ⟨i, hi, j, hj, rfl⟩

private lemma clique_reachable {D : PosDiagram} {start len : ℕ} (hsub : ∀ e ∈ rawCliqueEdges start len, e ∈ D.toRaw.2.1)
    {u v : Fin D.nv} (hu1 : start ≤ u.1) (hu2 : u.1 < start + len)
    (hv1 : start ≤ v.1) (hv2 : v.1 < start + len) :
    D.baseGraph.Reachable u v := by
  by_cases huv : u = v
  · subst huv; exact SimpleGraph.Reachable.refl _
  · have hmem : ∀ a b : Fin D.nv, (a.1, b.1) ∈ D.toRaw.2.1 → (a, b) ∈ D.edges := by
      intro a b h
      simp only [PosDiagram.toRaw, List.mem_map] at h
      rcases h with ⟨⟨x, y⟩, hxy, hEq⟩
      simp only [Prod.mk.injEq] at hEq
      have hx : x = a := Fin.ext hEq.1
      have hy : y = b := Fin.ext hEq.2
      rwa [← hx, ← hy]
    apply SimpleGraph.Adj.reachable
    refine ⟨huv, ?_⟩
    by_cases hlt : u.1 < v.1
    · left
      apply hmem
      apply hsub
      exact mem_rawCliqueEdges.mpr ⟨u.1 - start, v.1 - start, by omega, by omega, by omega,
        by ext <;> dsimp <;> omega⟩
    · right
      apply hmem
      apply hsub
      exact mem_rawCliqueEdges.mpr ⟨v.1 - start, u.1 - start, by omega, by omega, by omega,
        by ext <;> dsimp <;> omega⟩

private lemma edge_of_mem_toRaw {D : PosDiagram} {u v : Fin D.nv} (hne : u ≠ v)
    (h : (u.1, v.1) ∈ D.toRaw.2.1) : D.baseGraph.Adj u v := by
  simp only [PosDiagram.toRaw, List.mem_map] at h
  rcases h with ⟨⟨x, y⟩, hxy, hEq⟩
  simp only [Prod.mk.injEq] at hEq
  have hx : x = u := Fin.ext hEq.1
  have hy : y = v := Fin.ext hEq.2
  exact ⟨hne, Or.inl (by rwa [← hx, ← hy])⟩

private lemma pairExt2_lt {m r₁ r₂ a₁ a₂ k : ℕ} (ha1 : a₁ < r₁) (ha2 : a₂ < r₂) (hk : k < r₂) :
    pairExt2 m r₁ a₁ a₂ k < 2 * m + r₁ + r₂ - 1 := by
  unfold pairExt2
  split_ifs <;> omega

private lemma rawRecOutEdges_valid {R L r jv cStart nv : ℕ} {extFn : ℕ → ℕ}
    (hr2 : 2 ≤ r) (hr : r ≤ R + 3) (hj : jv < L)
    (hc : cStart + rawOutEdgeBound R L ≤ nv)
    (hext : ∀ k < r, extFn k < nv) :
    ∀ e ∈ rawRecOutEdges R L r jv cStart extFn, e.1 < nv ∧ e.2 < nv := by
  intro e he
  unfold rawRecOutEdges at he
  simp only [List.mem_flatMap, List.mem_map, List.mem_range] at he
  rcases he with ⟨k, hk, d, hd, rfl⟩
  have hmono : ∀ a b, a ≤ b → b ≤ r →
      rawWeightPrefix R L r jv a ≤ rawWeightPrefix R L r jv b := by
    intro a b hab hb
    induction b with
    | zero =>
      have : a = 0 := by omega
      subst this; exact le_rfl
    | succ b ih =>
      by_cases heq : a = b + 1
      · subst heq; exact le_rfl
      · have h1 := ih (by omega) (by omega)
        rw [rawWeightPrefix_succ R L r jv b hr2 hr hj (by omega)]
        omega
  have hhi_le : rawWeightPrefix R L r jv (k + 1) ≤ rawOutEdgeBound R L := by
    rw [← rawWeightPrefix_full R L r jv hr2]
    exact hmono (k + 1) r (by omega) le_rfl
  exact ⟨by omega, hext k hk⟩

private lemma rawPairRecordDiag_valid_connected {R L j₁ r₁ j₂ r₂ a₁ a₂ b₁ b₂ : ℕ} {hasNeq : Bool}
    (hr1_2 : 2 ≤ r₁) (hr1_le : r₁ ≤ R + 3) (hj1 : j₁ < L)
    (hr2_2 : 2 ≤ r₂) (hr2_le : r₂ ≤ R + 3) (hj2 : j₂ < L)
    (ha1 : a₁ < r₁) (ha2 : a₂ < r₂)
    (hb : hasNeq = true → b₁ < r₁ ∧ b₂ < r₂) :
    ∃ hval : PosDiagram.RawValid (rawPairRecordDiag R L j₁ r₁ j₂ r₂ a₁ a₂ hasNeq b₁ b₂),
      (PosDiagram.ofRaw _ hval).baseGraph.Connected ∧
      ∃ e ∈ (PosDiagram.ofRaw _ hval).edges, e.1 ≠ e.2 := by
  set D := rawPairRecordDiag R L j₁ r₁ j₂ r₂ a₁ a₂ hasNeq b₁ b₂
  set m := rawCliqueSize R L
  set N := rawOutEdgeBound R L
  have hN : 160 ≤ N := by unfold N rawOutEdgeBound; nlinarith
  have hm : m = N + 2 := rfl
  have hnv : D.1 = 2 * m + r₁ + r₂ - 1 := rfl
  have hval : PosDiagram.RawValid D := by
    refine ⟨?_, ?_⟩
    · intro e he
      simp only [D, rawPairRecordDiag, List.mem_append] at he
      rcases he with (h | h) | (h | h)
      · rcases mem_rawCliqueEdges.mp h with ⟨i, j, hi, hj, _, rfl⟩; omega
      · exact rawRecOutEdges_valid hr1_2 hr1_le hj1 (by omega) (fun k hk => by omega) e h
      · rcases mem_rawCliqueEdges.mp h with ⟨i, j, hi, hj, _, rfl⟩; omega
      · exact rawRecOutEdges_valid hr2_2 hr2_le hj2 (by omega)
          (fun k hk => pairExt2_lt ha1 ha2 hk) e h
    · intro p hp
      simp only [D, rawPairRecordDiag, List.mem_append] at hp
      rcases hp with ((h | h) | (h | h)) | h
      · rcases mem_rawCrossPairs.mp h with ⟨i, j, hi, hj, rfl⟩; omega
      · rcases mem_rawCliqueEdges.mp h with ⟨i, j, hi, hj, _, rfl⟩; omega
      · simp only [List.mem_flatMap, List.mem_map, List.mem_range] at h
        rcases h with ⟨k, hk, c, hc, rfl⟩
        exact ⟨pairExt2_lt ha1 ha2 hk, by omega⟩
      · simp only [List.mem_flatMap, List.mem_range] at h
        rcases h with ⟨k₁, hk1, k₂, hk2, hmem⟩
        by_cases hlt : k₁ < k₂
        · simp only [hlt, decide_true, Bool.cond_true, List.mem_singleton] at hmem
          subst hmem
          exact ⟨pairExt2_lt ha1 ha2 hk1, pairExt2_lt ha1 ha2 hk2⟩
        · simp [hlt] at hmem
      · cases hasNeq with
        | false => simp at h
        | true =>
          simp only [Bool.cond_true, List.mem_singleton] at h
          subst h
          rcases hb rfl with ⟨hb1, hb2⟩
          exact ⟨by omega, pairExt2_lt ha1 ha2 hb2⟩
  refine ⟨hval, ?_, ?_⟩
  · -- Connectedness of `PosDiagram.ofRaw D hval`
    let PD := PosDiagram.ofRaw D hval
    have hPDnv : PD.nv = 2 * m + r₁ + r₂ - 1 := rfl
    have htoRaw : PD.toRaw = D := PosDiagram.toRaw_ofRaw D hval
    have hC1 : ∀ u v : Fin PD.nv, u.1 < m → v.1 < m → PD.baseGraph.Reachable u v := by
      intro u v hu hv
      refine clique_reachable (start := 0) (len := m) (fun e he => ?_) (by omega) (by omega) (by omega) (by omega)
      rw [htoRaw]
      simp only [D, rawPairRecordDiag, List.mem_append]
      exact Or.inl (Or.inl he)
    have hC2 : ∀ u v : Fin PD.nv, m + r₁ ≤ u.1 → u.1 < 2 * m + r₁ →
        m + r₁ ≤ v.1 → v.1 < 2 * m + r₁ → PD.baseGraph.Reachable u v := by
      intro u v hu1 hu2 hv1 hv2
      refine clique_reachable (start := m + r₁) (len := m) (fun e he => ?_) (by omega) (by omega) (by omega) (by omega)
      rw [htoRaw]
      simp only [D, rawPairRecordDiag, List.mem_append]
      exact Or.inr (Or.inl he)
    let v0 : Fin PD.nv := ⟨0, by omega⟩
    let vC2 : Fin PD.nv := ⟨m + r₁, by omega⟩
    let vShared : Fin PD.nv := ⟨m + a₁, by omega⟩
    have hrawW_pos : ∀ r jv k, 2 ≤ r → r ≤ R + 3 → jv < L → k < r →
        0 < rawWeight R L r jv k := by
      intro r jv k hr2 hr hj hk
      have hltN := prefix_lt_outEdgeBound R L r jv hr hj
      unfold rawWeight; split_ifs <;> omega
    have hmono_pref : ∀ r jv, 2 ≤ r → r ≤ R + 3 → jv < L →
        ∀ a b, a ≤ b → b ≤ r → rawWeightPrefix R L r jv a ≤ rawWeightPrefix R L r jv b := by
      intro r jv hr2 hr hj a b hab hb
      induction b with
      | zero =>
        have ha0 : a = 0 := by omega
        subst ha0; exact le_rfl
      | succ b ih =>
        by_cases heq : a = b + 1
        · subst heq; exact le_rfl
        · have h1 := ih (by omega) (by omega)
          rw [rawWeightPrefix_succ R L r jv b hr2 hr hj (by omega)]
          omega
    have hRec1Reach : ∀ (k : ℕ) (hk : k < r₁),
        PD.baseGraph.Reachable v0 ⟨m + k, by omega⟩ := by
      intro k hk
      let lo := rawWeightPrefix R L r₁ j₁ k
      let hi := rawWeightPrefix R L r₁ j₁ (k + 1)
      have hsucc : hi = lo + rawWeight R L r₁ j₁ k :=
        rawWeightPrefix_succ R L r₁ j₁ k hr1_2 hr1_le hj1 hk
      have hpos := hrawW_pos r₁ j₁ k hr1_2 hr1_le hj1 hk
      have hhi_le : hi ≤ N := by
        calc hi = rawWeightPrefix R L r₁ j₁ (k + 1) := rfl
          _ ≤ rawWeightPrefix R L r₁ j₁ r₁ := hmono_pref r₁ j₁ hr1_2 hr1_le hj1 (k + 1) r₁ (by omega) le_rfl
          _ = N := rawWeightPrefix_full R L r₁ j₁ hr1_2
      let w : Fin PD.nv := ⟨lo, by omega⟩
      have hadj : PD.baseGraph.Adj w ⟨m + k, by omega⟩ := by
        apply edge_of_mem_toRaw (by intro h; have := congrArg Fin.val h; dsimp [w] at this; omega)
        rw [htoRaw]
        simp only [D, rawPairRecordDiag, List.mem_append]
        left; right
        unfold rawRecOutEdges
        simp only [List.mem_flatMap, List.mem_map, List.mem_range]
        refine ⟨k, hk, 0, by omega, ?_⟩
        exact Prod.ext (by dsimp [w, lo]; omega) rfl
      exact (hC1 v0 w (by dsimp [v0]; omega) (by dsimp [w]; omega)).trans hadj.reachable
    have hRec2Reach : ∀ (k : ℕ) (hk : k < r₂),
        PD.baseGraph.Reachable vC2 ⟨pairExt2 m r₁ a₁ a₂ k, pairExt2_lt ha1 ha2 hk⟩ := by
      intro k hk
      let lo := rawWeightPrefix R L r₂ j₂ k
      let hi := rawWeightPrefix R L r₂ j₂ (k + 1)
      have hsucc : hi = lo + rawWeight R L r₂ j₂ k :=
        rawWeightPrefix_succ R L r₂ j₂ k hr2_2 hr2_le hj2 hk
      have hpos := hrawW_pos r₂ j₂ k hr2_2 hr2_le hj2 hk
      have hhi_le : hi ≤ N := by
        calc hi = rawWeightPrefix R L r₂ j₂ (k + 1) := rfl
          _ ≤ rawWeightPrefix R L r₂ j₂ r₂ := hmono_pref r₂ j₂ hr2_2 hr2_le hj2 (k + 1) r₂ (by omega) le_rfl
          _ = N := rawWeightPrefix_full R L r₂ j₂ hr2_2
      let w : Fin PD.nv := ⟨m + r₁ + lo, by omega⟩
      have hne_w : w ≠ ⟨pairExt2 m r₁ a₁ a₂ k, pairExt2_lt ha1 ha2 hk⟩ := by
        intro h
        have hv := congrArg Fin.val h
        dsimp only [w, pairExt2] at hv
        split_ifs at hv <;> omega
      have hadj : PD.baseGraph.Adj w ⟨pairExt2 m r₁ a₁ a₂ k, pairExt2_lt ha1 ha2 hk⟩ := by
        apply edge_of_mem_toRaw hne_w
        rw [htoRaw]
        simp only [D, rawPairRecordDiag, List.mem_append]
        right; right
        unfold rawRecOutEdges
        simp only [List.mem_flatMap, List.mem_map, List.mem_range]
        refine ⟨k, hk, 0, by omega, ?_⟩
        exact Prod.ext rfl rfl
      exact (hC2 vC2 w (by dsimp [vC2]; omega) (by dsimp [vC2]; omega)
        (by dsimp [w]; omega) (by dsimp [w]; omega)).trans hadj.reachable
    have hv0_vC2 : PD.baseGraph.Reachable v0 vC2 := by
      have h1 := hRec1Reach a₁ ha1
      have h2 := hRec2Reach a₂ ha2
      have hsh : (⟨pairExt2 m r₁ a₁ a₂ a₂, pairExt2_lt ha1 ha2 ha2⟩ : Fin PD.nv) = vShared := by
        apply Fin.ext; simp [vShared, pairExt2]
      rw [hsh] at h2
      exact h1.trans h2.symm
    have hall : ∀ u : Fin PD.nv, PD.baseGraph.Reachable v0 u := by
      intro u
      have hu := u.2
      by_cases h1 : u.1 < m
      · exact hC1 v0 u (by dsimp [v0]; omega) h1
      · by_cases h2 : u.1 < m + r₁
        · have hu_eq : u = ⟨m + (u.1 - m), by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hu_eq]; exact hRec1Reach (u.1 - m) (by omega)
        · by_cases h3 : u.1 < 2 * m + r₁
          · exact hv0_vC2.trans (hC2 vC2 u (by dsimp [vC2]; omega) (by dsimp [vC2]; omega) (by omega) h3)
          · let d := u.1 - (2 * m + r₁)
            by_cases hd : d < a₂
            · have hu_eq : u = ⟨pairExt2 m r₁ a₁ a₂ d, pairExt2_lt ha1 ha2 (by omega)⟩ := by
                apply Fin.ext; simp only [pairExt2]; split_ifs <;> omega
              rw [hu_eq]; exact hv0_vC2.trans (hRec2Reach d (by omega))
            · have hu_eq : u = ⟨pairExt2 m r₁ a₁ a₂ (d + 1), pairExt2_lt ha1 ha2 (by omega)⟩ := by
                apply Fin.ext; simp only [pairExt2]; split_ifs <;> omega
              rw [hu_eq]; exact hv0_vC2.trans (hRec2Reach (d + 1) (by omega))
    exact { preconnected := fun u v => (hall u).symm.trans (hall v), nonempty := ⟨v0⟩ }
  · -- HasEdge: `(0, 1)` is in clique 1
    have hPDnv : (PosDiagram.ofRaw D hval).nv = 2 * m + r₁ + r₂ - 1 := rfl
    refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), ?_, by intro h; simp [Fin.ext_iff] at h⟩
    rw [PosDiagram.mem_edges_ofRaw hval]
    simp only [D, rawPairRecordDiag, List.mem_append]
    left; left
    exact mem_rawCliqueEdges.mpr ⟨0, 1, by omega, by omega, by omega, rfl⟩

private lemma rawDiag1a_valid_connected {m : ℕ} (hm : 2 ≤ m) :
    ∃ hval : PosDiagram.RawValid (rawDiag1a m),
      (PosDiagram.ofRaw (rawDiag1a m) hval).baseGraph.Connected ∧
      ∃ e ∈ (PosDiagram.ofRaw (rawDiag1a m) hval).edges, e.1 ≠ e.2 := by
  have hval : PosDiagram.RawValid (rawDiag1a m) := by
    refine ⟨?_, ?_⟩
    · intro e he
      simp only [rawDiag1a, List.mem_append, List.mem_map, List.mem_range] at he
      rcases he with h | ⟨i, hi, rfl⟩ | h
      · rcases mem_rawCliqueEdges.mp h with ⟨i, j, hi, hj, _, rfl⟩
        dsimp [rawDiag1a]; omega
      · dsimp [rawDiag1a]; omega
      · rcases mem_rawCliqueEdges.mp h with ⟨i, j, hi, hj, _, rfl⟩
        dsimp [rawDiag1a]; omega
    · intro p hp
      simp only [rawDiag1a, List.mem_map, List.mem_range] at hp
      rcases hp with ⟨i, hi, rfl⟩
      dsimp [rawDiag1a]; omega
  refine ⟨hval, ?_, ?_⟩
  · let PD := PosDiagram.ofRaw (rawDiag1a m) hval
    have htoRaw := PosDiagram.toRaw_ofRaw (rawDiag1a m) hval
    have hnv : PD.nv = 2 * m - 1 := rfl
    let v0 : Fin PD.nv := ⟨0, by omega⟩
    have hall : ∀ u : Fin PD.nv, PD.baseGraph.Reachable v0 u := by
      intro u
      have hu := u.2
      by_cases h1 : u.1 < m
      · refine clique_reachable (start := 0) (len := m) (fun e he => ?_)
          (by dsimp [v0]; omega) (by dsimp [v0]; omega) (by omega) (by omega)
        rw [htoRaw]; simp [rawDiag1a, he]
      · apply SimpleGraph.Adj.reachable
        apply edge_of_mem_toRaw (by intro h; have := congrArg Fin.val h; dsimp [v0] at this; omega)
        rw [htoRaw]
        simp only [rawDiag1a, List.mem_append, List.mem_map, List.mem_range]
        right; left
        exact ⟨u.1 - m, by omega, Prod.ext rfl (by omega)⟩
    exact { preconnected := fun u v => (hall u).symm.trans (hall v), nonempty := ⟨v0⟩ }
  · have hnv : (PosDiagram.ofRaw (rawDiag1a m) hval).nv = 2 * m - 1 := rfl
    refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), ?_, by intro h; simp [Fin.ext_iff] at h⟩
    rw [PosDiagram.mem_edges_ofRaw hval]
    simp only [rawDiag1a, List.mem_append]
    left; exact mem_rawCliqueEdges.mpr ⟨0, 1, by omega, by omega, by omega, rfl⟩

private lemma rawDiag1b_valid_connected {m : ℕ} (hm : 2 ≤ m) :
    ∃ hval : PosDiagram.RawValid (rawDiag1b m),
      (PosDiagram.ofRaw (rawDiag1b m) hval).baseGraph.Connected ∧
      ∃ e ∈ (PosDiagram.ofRaw (rawDiag1b m) hval).edges, e.1 ≠ e.2 := by
  have hval : PosDiagram.RawValid (rawDiag1b m) := by
    refine ⟨?_, ?_⟩
    · intro e he
      simp only [rawDiag1b, List.mem_append, List.mem_singleton] at he
      rcases he with (h | h) | rfl
      · rcases mem_rawCliqueEdges.mp h with ⟨i, j, hi, hj, _, rfl⟩
        dsimp [rawDiag1b]; omega
      · rcases mem_rawCliqueEdges.mp h with ⟨i, j, hi, hj, _, rfl⟩
        dsimp [rawDiag1b]; omega
      · dsimp [rawDiag1b]; omega
    · intro p hp
      rcases mem_rawCrossPairs.mp hp with ⟨i, j, hi, hj, rfl⟩
      dsimp [rawDiag1b]; omega
  refine ⟨hval, ?_, ?_⟩
  · let PD := PosDiagram.ofRaw (rawDiag1b m) hval
    have htoRaw := PosDiagram.toRaw_ofRaw (rawDiag1b m) hval
    have hnv : PD.nv = 2 * m := rfl
    let v0 : Fin PD.nv := ⟨0, by omega⟩
    let vm : Fin PD.nv := ⟨m, by omega⟩
    have h0m : PD.baseGraph.Adj v0 vm := by
      apply edge_of_mem_toRaw (by intro h; have := congrArg Fin.val h; dsimp [v0, vm] at this; omega)
      rw [htoRaw]; simp [rawDiag1b, v0, vm]
    have hall : ∀ u : Fin PD.nv, PD.baseGraph.Reachable v0 u := by
      intro u
      have hu := u.2
      by_cases h1 : u.1 < m
      · refine clique_reachable (start := 0) (len := m) (fun e he => ?_)
          (by dsimp [v0]; omega) (by dsimp [v0]; omega) (by omega) (by omega)
        rw [htoRaw]; simp [rawDiag1b, he]
      · refine h0m.reachable.trans ?_
        refine clique_reachable (start := m) (len := m) (fun e he => ?_)
          (by dsimp [vm]; omega) (by dsimp [vm]; omega) (by omega) (by omega)
        rw [htoRaw]; simp [rawDiag1b, he]
    exact { preconnected := fun u v => (hall u).symm.trans (hall v), nonempty := ⟨v0⟩ }
  · have hnv : (PosDiagram.ofRaw (rawDiag1b m) hval).nv = 2 * m := rfl
    refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), ?_, by intro h; simp [Fin.ext_iff] at h⟩
    rw [PosDiagram.mem_edges_ofRaw hval]
    simp only [rawDiag1b, List.mem_append]
    left; left; exact mem_rawCliqueEdges.mpr ⟨0, 1, by omega, by omega, by omega, rfl⟩

private lemma rawDiag2a_valid_connected {m : ℕ} (hm : 2 ≤ m) :
    ∃ hval : PosDiagram.RawValid (rawDiag2a m),
      (PosDiagram.ofRaw (rawDiag2a m) hval).baseGraph.Connected ∧
      ∃ e ∈ (PosDiagram.ofRaw (rawDiag2a m) hval).edges, e.1 ≠ e.2 := by
  have hval : PosDiagram.RawValid (rawDiag2a m) := by
    refine ⟨?_, ?_⟩
    · intro e he
      simp only [rawDiag2a, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with h | rfl | rfl
      · rcases mem_rawCliqueEdges.mp h with ⟨i, j, hi, hj, _, rfl⟩
        dsimp [rawDiag2a]; omega
      · dsimp [rawDiag2a]; omega
      · dsimp [rawDiag2a]; omega
    · intro p hp
      simp only [rawDiag2a, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hp
      rcases hp with (⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩) | rfl <;> (dsimp [rawDiag2a]; omega)
  refine ⟨hval, ?_, ?_⟩
  · let PD := PosDiagram.ofRaw (rawDiag2a m) hval
    have htoRaw := PosDiagram.toRaw_ofRaw (rawDiag2a m) hval
    have hnv : PD.nv = m + 2 := rfl
    let v0 : Fin PD.nv := ⟨0, by omega⟩
    have hall : ∀ u : Fin PD.nv, PD.baseGraph.Reachable v0 u := by
      intro u
      have hu := u.2
      by_cases h1 : u.1 < m
      · refine clique_reachable (start := 0) (len := m) (fun e he => ?_)
          (by dsimp [v0]; omega) (by dsimp [v0]; omega) (by omega) (by omega)
        rw [htoRaw]; simp [rawDiag2a, he]
      · apply SimpleGraph.Adj.reachable
        apply edge_of_mem_toRaw (by intro h; have := congrArg Fin.val h; dsimp [v0] at this; omega)
        rw [htoRaw]
        have hor : u.1 = m ∨ u.1 = m + 1 := by omega
        rcases hor with h | h <;> simp [rawDiag2a, v0, h]
    exact { preconnected := fun u v => (hall u).symm.trans (hall v), nonempty := ⟨v0⟩ }
  · have hnv : (PosDiagram.ofRaw (rawDiag2a m) hval).nv = m + 2 := rfl
    refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), ?_, by intro h; simp [Fin.ext_iff] at h⟩
    rw [PosDiagram.mem_edges_ofRaw hval]
    simp only [rawDiag2a, List.mem_append]
    left; exact mem_rawCliqueEdges.mpr ⟨0, 1, by omega, by omega, by omega, rfl⟩

private lemma rawDiag2b_valid_connected {m N : ℕ} (hm : N + 2 = m) (hN : 1 ≤ N) :
    ∃ hval : PosDiagram.RawValid (rawDiag2b m N),
      (PosDiagram.ofRaw (rawDiag2b m N) hval).baseGraph.Connected ∧
      ∃ e ∈ (PosDiagram.ofRaw (rawDiag2b m N) hval).edges, e.1 ≠ e.2 := by
  have hval : PosDiagram.RawValid (rawDiag2b m N) := by
    refine ⟨?_, ?_⟩
    · intro e he
      simp only [rawDiag2b, List.mem_append, List.mem_map, List.mem_range] at he
      rcases he with h | ⟨i, hi, rfl⟩
      · rcases mem_rawCliqueEdges.mp h with ⟨i, j, hi, hj, _, rfl⟩
        dsimp [rawDiag2b]; omega
      · dsimp [rawDiag2b]; omega
    · intro p hp
      rcases mem_rawCrossPairs.mp hp with ⟨i, j, hi, hj, rfl⟩
      dsimp [rawDiag2b]; omega
  refine ⟨hval, ?_, ?_⟩
  · let PD := PosDiagram.ofRaw (rawDiag2b m N) hval
    have htoRaw := PosDiagram.toRaw_ofRaw (rawDiag2b m N) hval
    have hnv : PD.nv = m + N + 1 := rfl
    let v0 : Fin PD.nv := ⟨0, by omega⟩
    have hC1 : ∀ u v : Fin PD.nv, u.1 < m → v.1 < m → PD.baseGraph.Reachable u v := by
      intro u v hu hv
      refine clique_reachable (start := 0) (len := m) (fun e he => ?_)
        (by omega) (by omega) (by omega) (by omega)
      rw [htoRaw]; simp [rawDiag2b, he]
    have hall : ∀ u : Fin PD.nv, PD.baseGraph.Reachable v0 u := by
      intro u
      have hu := u.2
      by_cases h1 : u.1 < m
      · exact hC1 v0 u (by dsimp [v0]; omega) h1
      · let wi : Fin PD.nv := ⟨u.1 - m, by omega⟩
        have hadj : PD.baseGraph.Adj wi u := by
          apply edge_of_mem_toRaw (by intro h; have := congrArg Fin.val h; dsimp [wi] at this; omega)
          rw [htoRaw]
          simp only [rawDiag2b, List.mem_append, List.mem_map, List.mem_range]
          right; exact ⟨u.1 - m, by omega, Prod.ext rfl (by omega)⟩
        exact (hC1 v0 wi (by dsimp [v0]; omega) (by dsimp [wi]; omega)).trans hadj.reachable
    exact { preconnected := fun u v => (hall u).symm.trans (hall v), nonempty := ⟨v0⟩ }
  · have hnv : (PosDiagram.ofRaw (rawDiag2b m N) hval).nv = m + N + 1 := rfl
    refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), ?_, by intro h; simp [Fin.ext_iff] at h⟩
    rw [PosDiagram.mem_edges_ofRaw hval]
    simp only [rawDiag2b, List.mem_append]
    left; exact mem_rawCliqueEdges.mpr ⟨0, 1, by omega, by omega, by omega, rfl⟩

private lemma rawDiag3a_valid_connected {m : ℕ} (hm : 2 ≤ m) :
    ∃ hval : PosDiagram.RawValid (rawDiag3a m),
      (PosDiagram.ofRaw (rawDiag3a m) hval).baseGraph.Connected ∧
      ∃ e ∈ (PosDiagram.ofRaw (rawDiag3a m) hval).edges, e.1 ≠ e.2 := by
  have hval : PosDiagram.RawValid (rawDiag3a m) := by
    refine ⟨?_, ?_⟩
    · intro e he
      simp only [rawDiag3a, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with (h | h) | rfl | rfl | rfl
      · rcases mem_rawCliqueEdges.mp h with ⟨i, j, hi, hj, _, rfl⟩
        dsimp [rawDiag3a]; omega
      · rcases mem_rawCliqueEdges.mp h with ⟨i, j, hi, hj, _, rfl⟩
        dsimp [rawDiag3a]; omega
      · dsimp [rawDiag3a]; omega
      · dsimp [rawDiag3a]; omega
      · dsimp [rawDiag3a]; omega
    · intro p hp
      simp only [rawDiag3a, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hp
      rcases hp with (⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩) | rfl <;> (dsimp [rawDiag3a]; omega)
  refine ⟨hval, ?_, ?_⟩
  · let PD := PosDiagram.ofRaw (rawDiag3a m) hval
    have htoRaw := PosDiagram.toRaw_ofRaw (rawDiag3a m) hval
    have hnv : PD.nv = 2 * m + 2 := rfl
    let v0 : Fin PD.nv := ⟨0, by omega⟩
    let vm : Fin PD.nv := ⟨m, by omega⟩
    let vz1 : Fin PD.nv := ⟨2 * m, by omega⟩
    let vz2 : Fin PD.nv := ⟨2 * m + 1, by omega⟩
    have h0z1 : PD.baseGraph.Adj v0 vz1 := by
      apply edge_of_mem_toRaw (by intro h; have := congrArg Fin.val h; dsimp [v0, vz1] at this; omega)
      rw [htoRaw]; simp [rawDiag3a, v0, vz1]
    have hz1z2 : PD.baseGraph.Adj vz1 vz2 := by
      apply edge_of_mem_toRaw (by intro h; have := congrArg Fin.val h; dsimp [vz1, vz2] at this; omega)
      rw [htoRaw]; simp [rawDiag3a, vz1, vz2]
    have hmz2 : PD.baseGraph.Adj vm vz2 := by
      apply edge_of_mem_toRaw (by intro h; have := congrArg Fin.val h; dsimp [vm, vz2] at this; omega)
      rw [htoRaw]; simp [rawDiag3a, vm, vz2]
    have hall : ∀ u : Fin PD.nv, PD.baseGraph.Reachable v0 u := by
      intro u
      have hu := u.2
      by_cases h1 : u.1 < m
      · refine clique_reachable (start := 0) (len := m) (fun e he => ?_)
          (by dsimp [v0]; omega) (by dsimp [v0]; omega) (by omega) (by omega)
        rw [htoRaw]; simp [rawDiag3a, he]
      · by_cases h2 : u.1 < 2 * m
        · refine ((h0z1.reachable.trans hz1z2.reachable).trans hmz2.reachable.symm).trans ?_
          refine clique_reachable (start := m) (len := m) (fun e he => ?_)
            (by dsimp [vm]; omega) (by dsimp [vm]; omega) (by omega) (by omega)
          rw [htoRaw]; simp [rawDiag3a, he]
        · by_cases h3 : u.1 = 2 * m
          · have : u = vz1 := Fin.ext h3; rw [this]; exact h0z1.reachable
          · have : u = vz2 := Fin.ext (by dsimp [vz2]; omega); rw [this]; exact h0z1.reachable.trans hz1z2.reachable
    exact { preconnected := fun u v => (hall u).symm.trans (hall v), nonempty := ⟨v0⟩ }
  · have hnv : (PosDiagram.ofRaw (rawDiag3a m) hval).nv = 2 * m + 2 := rfl
    refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), ?_, by intro h; simp [Fin.ext_iff] at h⟩
    rw [PosDiagram.mem_edges_ofRaw hval]
    simp only [rawDiag3a, List.mem_append]
    left; left; exact mem_rawCliqueEdges.mpr ⟨0, 1, by omega, by omega, by omega, rfl⟩

private lemma rawDiag3b_valid_connected {m : ℕ} (hm : 2 ≤ m) :
    ∃ hval : PosDiagram.RawValid (rawDiag3b m),
      (PosDiagram.ofRaw (rawDiag3b m) hval).baseGraph.Connected ∧
      ∃ e ∈ (PosDiagram.ofRaw (rawDiag3b m) hval).edges, e.1 ≠ e.2 := by
  have hval : PosDiagram.RawValid (rawDiag3b m) := by
    refine ⟨?_, ?_⟩
    · intro e he
      simp only [rawDiag3b, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with (h | h) | rfl | rfl | rfl | rfl
      · rcases mem_rawCliqueEdges.mp h with ⟨i, j, hi, hj, _, rfl⟩
        dsimp [rawDiag3b]; omega
      · rcases mem_rawCliqueEdges.mp h with ⟨i, j, hi, hj, _, rfl⟩
        dsimp [rawDiag3b]; omega
      · dsimp [rawDiag3b]; omega
      · dsimp [rawDiag3b]; omega
      · dsimp [rawDiag3b]; omega
      · dsimp [rawDiag3b]; omega
    · intro p hp
      simp only [rawDiag3b, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hp
      rcases hp with (⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩) | rfl <;> (dsimp [rawDiag3b]; omega)
  refine ⟨hval, ?_, ?_⟩
  · let PD := PosDiagram.ofRaw (rawDiag3b m) hval
    have htoRaw := PosDiagram.toRaw_ofRaw (rawDiag3b m) hval
    have hnv : PD.nv = 2 * m + 3 := rfl
    let v0 : Fin PD.nv := ⟨0, by omega⟩
    let vm : Fin PD.nv := ⟨m, by omega⟩
    let vz1 : Fin PD.nv := ⟨2 * m, by omega⟩
    let vz2 : Fin PD.nv := ⟨2 * m + 1, by omega⟩
    let vw : Fin PD.nv := ⟨2 * m + 2, by omega⟩
    have h0z1 : PD.baseGraph.Adj v0 vz1 := by
      apply edge_of_mem_toRaw (by intro h; have := congrArg Fin.val h; dsimp [v0, vz1] at this; omega)
      rw [htoRaw]; simp [rawDiag3b, v0, vz1]
    have hwz1 : PD.baseGraph.Adj vw vz1 := by
      apply edge_of_mem_toRaw (by intro h; have := congrArg Fin.val h; dsimp [vw, vz1] at this; omega)
      rw [htoRaw]; simp [rawDiag3b, vw, vz1]
    have hwz2 : PD.baseGraph.Adj vw vz2 := by
      apply edge_of_mem_toRaw (by intro h; have := congrArg Fin.val h; dsimp [vw, vz2] at this; omega)
      rw [htoRaw]; simp [rawDiag3b, vw, vz2]
    have hmz2 : PD.baseGraph.Adj vm vz2 := by
      apply edge_of_mem_toRaw (by intro h; have := congrArg Fin.val h; dsimp [vm, vz2] at this; omega)
      rw [htoRaw]; simp [rawDiag3b, vm, vz2]
    have hv0_vw : PD.baseGraph.Reachable v0 vw := h0z1.reachable.trans hwz1.reachable.symm
    have hv0_vz2 : PD.baseGraph.Reachable v0 vz2 := hv0_vw.trans hwz2.reachable
    have hall : ∀ u : Fin PD.nv, PD.baseGraph.Reachable v0 u := by
      intro u
      have hu := u.2
      by_cases h1 : u.1 < m
      · refine clique_reachable (start := 0) (len := m) (fun e he => ?_)
          (by dsimp [v0]; omega) (by dsimp [v0]; omega) (by omega) (by omega)
        rw [htoRaw]; simp [rawDiag3b, he]
      · by_cases h2 : u.1 < 2 * m
        · refine (hv0_vz2.trans hmz2.reachable.symm).trans ?_
          refine clique_reachable (start := m) (len := m) (fun e he => ?_)
            (by dsimp [vm]; omega) (by dsimp [vm]; omega) (by omega) (by omega)
          rw [htoRaw]; simp [rawDiag3b, he]
        · by_cases h3 : u.1 = 2 * m
          · have : u = vz1 := Fin.ext h3; rw [this]; exact h0z1.reachable
          · by_cases h4 : u.1 = 2 * m + 1
            · have : u = vz2 := Fin.ext h4; rw [this]; exact hv0_vz2
            · have : u = vw := Fin.ext (by dsimp [vw]; omega); rw [this]; exact hv0_vw
    exact { preconnected := fun u v => (hall u).symm.trans (hall v), nonempty := ⟨v0⟩ }
  · have hnv : (PosDiagram.ofRaw (rawDiag3b m) hval).nv = 2 * m + 3 := rfl
    refine ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), ?_, by intro h; simp [Fin.ext_iff] at h⟩
    rw [PosDiagram.mem_edges_ofRaw hval]
    simp only [rawDiag3b, List.mem_append]
    left; left; exact mem_rawCliqueEdges.mpr ⟨0, 1, by omega, by omega, by omega, rfl⟩

private lemma mem_cond_nil {α : Type*} {c : Bool} {l : List α} {x : α} :
    x ∈ (bif c then l else []) ↔ c = true ∧ x ∈ l := by
  cases c <;> simp

/-- Every raw diagram in `rawMachineDiagrams (rawOfCounterMachine M)` is valid, connected, and
has at least one edge. -/
lemma rawMachineDiagrams_valid_connected (M : CounterMachine) :
    ∀ D ∈ rawMachineDiagrams (rawOfCounterMachine M),
      ∃ hval : PosDiagram.RawValid D,
        (PosDiagram.ofRaw D hval).baseGraph.Connected ∧
        ∃ e ∈ (PosDiagram.ofRaw D hval).edges, e.1 ≠ e.2 := by
  intro D hD
  set R := M.numRegs
  set L := M.arrows.length
  set N := rawOutEdgeBound R L
  set m := rawCliqueSize R L
  have hN : 160 ≤ N := by unfold N rawOutEdgeBound; nlinarith
  have hm : m = N + 2 := rfl
  have hR : (rawOfCounterMachine M).2.1 = R := rfl
  have hlen : (rawOfCounterMachine M).2.2.length = L := by simp [rawOfCounterMachine, L]
  unfold rawMachineDiagrams at hD
  simp only [hR, hlen, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with (rfl | rfl | rfl | rfl | rfl | rfl) | h4
  · exact rawDiag1a_valid_connected (by omega)
  · exact rawDiag1b_valid_connected (by omega)
  · exact rawDiag2a_valid_connected (by omega)
  · exact rawDiag2b_valid_connected (by omega) (by omega)
  · exact rawDiag3a_valid_connected (by omega)
  · exact rawDiag3b_valid_connected (by omega)
  · -- rawRule4Diagrams
    unfold rawRule4Diagrams at h4
    simp only [hR, hlen, List.mem_flatMap, List.mem_range] at h4
    rcases h4 with ⟨j₁, hj₁, j₂, hj₂, hmem⟩
    set arrs := (rawOfCounterMachine M).2.2
    set a₁ := getRawArrow arrs j₁
    set a₂ := getRawArrow arrs j₂
    set r₁ := rawArrowArity R a₁
    set r₂ := rawArrowArity R a₂
    have hr1_2 : 2 ≤ r₁ := by dsimp [r₁, rawArrowArity]; split_ifs <;> omega
    have hr1_le : r₁ ≤ R + 3 := by dsimp [r₁, rawArrowArity]; split_ifs <;> omega
    have hr2_2 : 2 ≤ r₂ := by dsimp [r₂, rawArrowArity]; split_ifs <;> omega
    have hr2_le : r₂ ≤ R + 3 := by dsimp [r₂, rawArrowArity]; split_ifs <;> omega
    have htimeReg_lt : ∀ a b r, r < R → rawTimeRegIdx R a b r < rawArrowArity R a := by
      intro a b r hr
      unfold rawTimeRegIdx rawDstRegIdx rawArrowArity
      split_ifs <;> simp_all <;> omega
    simp only [List.mem_append, rawRule4_d41, rawRule4_d42aS, rawRule4_d42aR,
      rawRule4_d42bL, rawRule4_d42bT, rawRule4_d43, rawPairRecordDiagPack] at hmem
    rcases hmem with ((((h41 | h42aS) | h42aR) | h42bL) | h42bT) | h43
    · simp only [List.mem_flatMap, List.mem_range, mem_cond_nil, List.mem_singleton] at h41
      rcases h41 with ⟨k₁, hk₁, k₂, hk₂, _, rfl⟩
      exact rawPairRecordDiag_valid_connected hr1_2 hr1_le hj₁ hr2_2 hr2_le hj₂ hk₁ hk₂ (by simp)
    · simp only [List.mem_flatMap, List.mem_range, mem_cond_nil, List.mem_singleton] at h42aS
      rcases h42aS with ⟨b₁, hb₁, b₂, hb₂, _, rfl⟩
      exact rawPairRecordDiag_valid_connected hr1_2 hr1_le hj₁ hr2_2 hr2_le hj₂
        (by omega) (by omega) (by simp)
    · simp only [List.mem_flatMap, List.mem_map, List.mem_range] at h42aR
      rcases h42aR with ⟨b₁, hb₁, b₂, hb₂, r, hr, rfl⟩
      exact rawPairRecordDiag_valid_connected hr1_2 hr1_le hj₁ hr2_2 hr2_le hj₂
        (by omega) (by omega) (fun _ => ⟨htimeReg_lt a₁ b₁ r hr, htimeReg_lt a₂ b₂ r hr⟩)
    · simp only [mem_cond_nil, List.mem_singleton] at h42bL
      rcases h42bL with ⟨_, rfl⟩
      exact rawPairRecordDiag_valid_connected hr1_2 hr1_le hj₁ hr2_2 hr2_le hj₂
        (by omega) (by omega) (by simp)
    · simp only [mem_cond_nil, List.mem_flatMap, List.mem_range, List.mem_singleton] at h42bT
      rcases h42bT with ⟨hj_eq, k, hk, _, rfl⟩
      have hj_eq' : j₁ = j₂ := by simpa using hj_eq
      exact rawPairRecordDiag_valid_connected hr1_2 hr1_le hj₁ hr2_2 hr2_le hj₂
        (by omega) (by omega) (fun _ => ⟨hk, by dsimp [r₂, a₂]; rw [← hj_eq']; exact hk⟩)
    · simp only [List.mem_flatMap, List.mem_range, List.mem_append, mem_cond_nil,
        List.mem_cons, List.not_mem_nil, or_false] at h43
      rcases h43 with ⟨r, hr, h3ab | h3c⟩
      · rcases h3ab with ⟨hc, rfl | rfl⟩
        · have hr1_eq : r₁ = R + 3 := by
            simp only [Bool.and_eq_true] at hc
            simp [r₁, rawArrowArity, hc.1.1]
          have hr2_eq : r₂ = R + 3 := by
            simp only [Bool.and_eq_true] at hc
            simp [r₂, rawArrowArity, hc.2.1]
          exact rawPairRecordDiag_valid_connected hr1_2 hr1_le hj₁ hr2_2 hr2_le hj₂
            (by split_ifs <;> omega) (by split_ifs <;> omega)
            (fun _ => ⟨by split_ifs <;> omega, by split_ifs <;> omega⟩)
        · have hr1_eq : r₁ = R + 3 := by
            simp only [Bool.and_eq_true] at hc
            simp [r₁, rawArrowArity, hc.1.1]
          have hr2_eq : r₂ = R + 3 := by
            simp only [Bool.and_eq_true] at hc
            simp [r₂, rawArrowArity, hc.2.1]
          exact rawPairRecordDiag_valid_connected hr1_2 hr1_le hj₁ hr2_2 hr2_le hj₂
            (by split_ifs <;> omega) (by split_ifs <;> omega)
            (fun _ => ⟨by split_ifs <;> omega, by split_ifs <;> omega⟩)
      · rcases h3c with ⟨hc, rfl⟩
        have hr1_ge : R + 2 ≤ r₁ := by dsimp [r₁, rawArrowArity]; split_ifs <;> omega
        have hr2_eq : r₂ = R + 3 := by
          simp only [Bool.and_eq_true] at hc
          simp [r₂, rawArrowArity, hc.2.1]
        exact rawPairRecordDiag_valid_connected hr1_2 hr1_le hj₁ hr2_2 hr2_le hj₂
          (by omega) (by split_ifs <;> omega) (by simp)

/-- Every forbidden graph in `encodeMachine M` is finite, connected, and has at least one edge. -/
theorem encodeMachine_connected (M : CounterMachine) :
    ∀ F ∈ encodeMachine M, F.Connected ∧ F.HasEdge := by
  intro F hF
  unfold encodeMachine encodeRawMachine at hF
  rcases List.mem_flatMap.mp hF with ⟨D, hD, hFD⟩
  rcases rawMachineDiagrams_valid_connected M D hD with ⟨hval, hconn, hedge⟩
  have hFD' : F ∈ (PosDiagram.ofRaw D hval).toFinGraphs := by
    unfold PosDiagram.toFinGraphs
    rwa [PosDiagram.toRaw_ofRaw D hval]
  exact PosDiagram.connected_of_mem_toFinGraphs _ hconn hedge F hFD'

/-! ### Section 5.1.4: Lemma 5.1 — Rules 1–4, Read-Out Record System, and Copy Functoriality -/

section Lemma51

/-- An endpoint vertex in `G`: a vertex outside some `m`-clique that is adjacent to a vertex of
that clique. -/
def IsEndpoint (M : CounterMachine) {V : Type*} (G : SimpleGraph V) (z : V) : Prop :=
  ∃ C : Finset V, G.IsNClique (cliqueSize M) C ∧ z ∉ C ∧ ∃ c ∈ C, G.Adj c z

/-- Clique `C` reads record `(j, tup)` in `G`: `C` is an `m`-clique, `tup` is an injective tuple
of vertices outside `C`, and `N` distinct vertices of `C` send edges to `tup 0, ..., tup (r_j - 1)`
in blocks of sizes `weight M j 0, ..., weight M j (r_j - 1)`. -/
def CliqueReads (M : CounterMachine) {V : Type*} (G : SimpleGraph V)
    (C : Finset V) (j : Fin M.arrows.length) (tup : Fin (recArity M j) → V) : Prop :=
  G.IsNClique (cliqueSize M) C ∧
  Function.Injective tup ∧
  (∀ k, tup k ∉ C) ∧
  ∃ emb : Fin (outEdgeBound M) ↪ V,
    (∀ t, emb t ∈ C) ∧
    ∀ k : Fin (recArity M j), ∀ t : Fin (outEdgeBound M),
      rawWeightPrefix M.numRegs M.arrows.length (recArity M j) j.1 k.1 ≤ t.1 →
      t.1 < rawWeightPrefix M.numRegs M.arrows.length (recArity M j) j.1 (k.1 + 1) →
      G.Adj (emb t) (tup k)

/-- The record system read out from a graph `G` by reading all `m`-cliques. -/
def readRecordSystem (M : CounterMachine) {V : Type*} (G : SimpleGraph V) : RecordSystem M V where
  hasRec j tup := ∃ C : Finset V, CliqueReads M G C j tup
  inj := by
    rintro j tup ⟨C, _, hinj, _, _⟩
    exact hinj

/-- Rules 1–4 of Section 5.1 for a graph `G` relative to counter machine `M`. -/
def SatisfiesRules (M : CounterMachine) {V : Type*} (G : SimpleGraph V) : Prop :=
  -- Rule 1a: Distinct `m`-cliques are vertex-disjoint
  (∀ C₁ C₂ : Finset V, G.IsNClique (cliqueSize M) C₁ → G.IsNClique (cliqueSize M) C₂ →
      C₁ ≠ C₂ → Disjoint C₁ C₂) ∧
  -- Rule 1b: No edge between two disjoint `m`-cliques
  (∀ C₁ C₂ : Finset V, G.IsNClique (cliqueSize M) C₁ → G.IsNClique (cliqueSize M) C₂ →
      Disjoint C₁ C₂ → ∀ x ∈ C₁, ∀ y ∈ C₂, ¬ G.Adj x y) ∧
  -- Rule 2a: Each vertex of an `m`-clique has at most one external neighbor
  (∀ C : Finset V, G.IsNClique (cliqueSize M) C →
      ∀ c ∈ C, ∀ z₁ z₂, z₁ ∉ C → z₂ ∉ C → G.Adj c z₁ → G.Adj c z₂ → z₁ = z₂) ∧
  -- Rule 2b: At most `N` vertices of an `m`-clique have an external neighbor
  (∀ C : Finset V, G.IsNClique (cliqueSize M) C →
      ∀ S : Finset V, S ⊆ C → (∀ c ∈ S, ∃ z ∉ C, G.Adj c z) → S.card ≤ outEdgeBound M) ∧
  -- Rule 3a: Endpoints form an independent set
  (∀ z₁ z₂, IsEndpoint M G z₁ → IsEndpoint M G z₂ → ¬ G.Adj z₁ z₂) ∧
  -- Rule 3b: Every vertex is adjacent to at most one endpoint
  (∀ w z₁ z₂, IsEndpoint M G z₁ → IsEndpoint M G z₂ → G.Adj w z₁ → G.Adj w z₂ → z₁ = z₂) ∧
  -- Rule 4: The read-out record system is compatible with `M`
  Compatible M (readRecordSystem M G)

/-! #### Finite-Set Enumeration Helpers -/

private lemma exists_equiv_fin_of_mem {V : Type*} {C : Finset V} {m : ℕ}
    (hm : 0 < m) (hcard : C.card = m) {x : V} (hx : x ∈ C) :
    ∃ f : Fin m ≃ C, (f ⟨0, hm⟩).1 = x := by
  have he : Fintype.card (Fin m) = Fintype.card C := by simp [hcard]
  let e : Fin m ≃ C := Fintype.equivOfCardEq he
  let i₀ := e.symm ⟨x, hx⟩
  refine ⟨(Equiv.swap ⟨0, hm⟩ i₀).trans e, ?_⟩
  simp [i₀]

private lemma exists_equiv_fin_of_two_mem {V : Type*} {C : Finset V} {m : ℕ}
    (hm : 2 ≤ m) (hcard : C.card = m) {x y : V} (hx : x ∈ C) (hy : y ∈ C) (hxy : x ≠ y) :
    ∃ f : Fin m ≃ C, (f ⟨0, by omega⟩).1 = x ∧ (f ⟨1, by omega⟩).1 = y := by
  rcases exists_equiv_fin_of_mem (by omega) hcard hx with ⟨f₁, hf₁⟩
  let i₁ := f₁.symm ⟨y, hy⟩
  have hi₁_ne : i₁ ≠ ⟨0, by omega⟩ := by
    intro h
    have hyx : (f₁ i₁).1 = (f₁ ⟨0, by omega⟩).1 := congrArg (fun i => (f₁ i).1) h
    simp [i₁, hf₁] at hyx
    exact hxy hyx.symm
  have h01 : (⟨0, by omega⟩ : Fin m) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  refine ⟨(Equiv.swap ⟨1, by omega⟩ i₁).trans f₁, ?_, ?_⟩
  · simp [Equiv.swap_apply_of_ne_of_ne h01 hi₁_ne.symm, hf₁]
  · simp [i₁]

private lemma exists_equiv_fin_extend_emb {V : Type*} [DecidableEq V] {C : Finset V} {N m : ℕ}
    (hcard : C.card = m) (hle : N ≤ m) (emb : Fin N ↪ V) (hemb : ∀ t, emb t ∈ C) :
    ∃ f : Fin m ≃ C, ∀ t : Fin N, (f ⟨t.1, by omega⟩).1 = emb t := by
  let S : Finset V := Finset.univ.image emb
  have hSC : S ⊆ C := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨t, _, rfl⟩
    exact hemb t
  have hScard : S.card = N := by
    rw [Finset.card_image_of_injective _ emb.injective, Finset.card_univ, Fintype.card_fin]
  have hdiff : (C \ S).card = m - N := by
    rw [Finset.card_sdiff_of_subset hSC, hcard, hScard]
  have hge : Fintype.card (Fin (m - N)) = Fintype.card (C \ S : Finset V) := by simp [hdiff]
  let g : Fin (m - N) ≃ (C \ S : Finset V) := Fintype.equivOfCardEq hge
  let fFun : Fin m → C := fun i =>
    if h : i.1 < N then ⟨emb ⟨i.1, h⟩, hemb _⟩
    else ⟨(g ⟨i.1 - N, by omega⟩).1, (Finset.mem_sdiff.mp (g _).2).1⟩
  have hfinj : Function.Injective fFun := by
    intro i j hij
    dsimp only [fFun] at hij
    split_ifs at hij with hi hj hj
    · have hEq := congrArg Fin.val (emb.injective (congrArg Subtype.val hij))
      dsimp only at hEq
      exact Fin.ext hEq
    · exfalso
      have hmemS : (g ⟨j.1 - N, by omega⟩).1 ∈ S := by
        rw [← congrArg Subtype.val hij]
        exact Finset.mem_image.mpr ⟨⟨i.1, hi⟩, Finset.mem_univ _, rfl⟩
      exact (Finset.mem_sdiff.mp (g _).2).2 hmemS
    · exfalso
      have hmemS : (g ⟨i.1 - N, by omega⟩).1 ∈ S := by
        rw [congrArg Subtype.val hij]
        exact Finset.mem_image.mpr ⟨⟨j.1, hj⟩, Finset.mem_univ _, rfl⟩
      exact (Finset.mem_sdiff.mp (g _).2).2 hmemS
    · have hval : (g ⟨i.1 - N, by omega⟩).1 = (g ⟨j.1 - N, by omega⟩).1 :=
        congrArg (fun x : C => x.1) hij
      have hsub : g ⟨i.1 - N, by omega⟩ = g ⟨j.1 - N, by omega⟩ := Subtype.ext hval
      have := congrArg Fin.val (g.injective hsub)
      dsimp only at this
      exact Fin.ext (by omega)
  have hfbij : Function.Bijective fFun :=
    (Fintype.bijective_iff_injective_and_card fFun).mpr ⟨hfinj, by simp [hcard]⟩
  refine ⟨Equiv.ofBijective fFun hfbij, fun t => ?_⟩
  simp [Equiv.ofBijective_apply, fFun, t.2]

private lemma isNClique_of_cliqueEdges {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {nv start len : ℕ} (hle : start + len ≤ nv) (φ : Fin nv → V)
    (hadj : ∀ i j (hi : i < len) (hj : j < len), i < j →
      G.Adj (φ ⟨start + i, by omega⟩) (φ ⟨start + j, by omega⟩)) :
    Function.Injective (fun i : Fin len => φ ⟨start + i.1, by omega⟩) ∧
    G.IsNClique len (Finset.univ.image (fun i : Fin len => φ ⟨start + i.1, by omega⟩)) := by
  have hinj : Function.Injective (fun i : Fin len => φ ⟨start + i.1, by omega⟩) := by
    intro a b hab
    dsimp only at hab
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact G.loopless.irrefl _ (hab ▸ hadj a.1 b.1 a.2 b.2 hlt)
    · exact G.loopless.irrefl _ (hab ▸ hadj b.1 a.1 b.2 a.2 hgt)
  refine ⟨hinj, ?_, ?_⟩
  · intro x hx y hy hxy
    rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨b, _, rfl⟩
    have hab : a ≠ b := fun h => hxy (congrArg (fun i : Fin len => φ ⟨start + i.1, by omega⟩) h)
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
    · exact hadj a.1 b.1 a.2 b.2 hlt
    · exact (hadj b.1 a.1 b.2 a.2 hgt).symm
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

/-! #### Raw-to-Semantic Correspondence for `rawOfCounterMachine M` -/

private lemma getRawArrow_rawOfCounterMachine (M : CounterMachine) (j : Fin M.arrows.length) :
    getRawArrow (rawOfCounterMachine M).2.2 j.1 =
      ((M.arrows[j.1]).src.1, (M.arrows[j.1]).dst.1, opTag (M.arrows[j.1]).op, opReg (M.arrows[j.1]).op) := by
  unfold getRawArrow rawOfCounterMachine
  simp [j.2]

private lemma rawArrowArity_rawOfCounterMachine (M : CounterMachine) (j : Fin M.arrows.length) :
    rawArrowArity M.numRegs (getRawArrow (rawOfCounterMachine M).2.2 j.1) = recArity M j := by
  rw [getRawArrow_rawOfCounterMachine]
  unfold rawArrowArity recArity
  cases (M.arrows[j.1]).op <;> simp [opTag, RegOp.hasDstVal]

private lemma rawFieldKindCode_rawOfCounterMachine (M : CounterMachine) (j : Fin M.arrows.length)
    (k : Fin (recArity M j)) :
    rawFieldKindCode M.numRegs (getRawArrow (rawOfCounterMachine M).2.2 j.1) k.1 =
      (fieldKind M j k).elim 0 (fun r => r.1 + 1) := by
  rw [getRawArrow_rawOfCounterMachine]
  unfold rawFieldKindCode fieldKind
  by_cases h0 : k.1 < 2
  · simp [h0]
  · by_cases h1 : k.1 < M.numRegs + 2
    · simp [h0, h1]
    · have hdst : (M.arrows[j.1]).op.hasDstVal = true := hasDstVal_of_ge h1
      simp only [h0, h1, ↓reduceDIte, ↓reduceIte]
      cases hop : (M.arrows[j.1]).op <;> simp [RegOp.hasDstVal, RegOp.modReg, opReg, hop] at hdst ⊢

private lemma rawFieldKindCode_eq_iff (M : CounterMachine)
    (j₁ j₂ : Fin M.arrows.length) (k₁ : Fin (recArity M j₁)) (k₂ : Fin (recArity M j₂)) :
    rawFieldKindCode M.numRegs (getRawArrow (rawOfCounterMachine M).2.2 j₁.1) k₁.1 =
      rawFieldKindCode M.numRegs (getRawArrow (rawOfCounterMachine M).2.2 j₂.1) k₂.1 ↔
      fieldKind M j₁ k₁ = fieldKind M j₂ k₂ := by
  rw [rawFieldKindCode_rawOfCounterMachine, rawFieldKindCode_rawOfCounterMachine]
  cases fieldKind M j₁ k₁ <;> cases fieldKind M j₂ k₂ <;> simp [Fin.ext_iff]

private lemma rawTimeState_rawOfCounterMachine (M : CounterMachine) (j : Fin M.arrows.length) (b : Bool) :
    rawTimeState (getRawArrow (rawOfCounterMachine M).2.2 j.1) (if b then 1 else 0) =
      (timeState M j b).1 := by
  rw [getRawArrow_rawOfCounterMachine]
  cases b <;> simp [rawTimeState, timeState]

private lemma rawDstRegIdx_rawOfCounterMachine (M : CounterMachine) (j : Fin M.arrows.length)
    (r : Fin M.numRegs) :
    rawDstRegIdx M.numRegs (getRawArrow (rawOfCounterMachine M).2.2 j.1) r.1 = (dstRegIdx M j r).1 := by
  rw [getRawArrow_rawOfCounterMachine]
  simp only [dstRegIdx]
  split_ifs with hmod
  · cases hop : (M.arrows[j.1]).op <;> simp [RegOp.modReg, hop] at hmod
    · subst hmod; simp [rawDstRegIdx, opTag, opReg]
    · subst hmod; simp [rawDstRegIdx, opTag, opReg]
  · cases hop : (M.arrows[j.1]).op with
    | inc r' =>
      have hne : r'.1 ≠ r.1 := fun h => hmod (by simp [RegOp.modReg, hop, Fin.ext h])
      simp [rawDstRegIdx, opTag, opReg, hne, srcRegIdx]
    | dec r' =>
      have hne : r'.1 ≠ r.1 := fun h => hmod (by simp [RegOp.modReg, hop, Fin.ext h])
      simp [rawDstRegIdx, opTag, opReg, hne, srcRegIdx]
    | isZero r' => simp [rawDstRegIdx, opTag, opReg, srcRegIdx]
    | noop => simp [rawDstRegIdx, opTag, opReg, srcRegIdx]

private lemma rawTimeRegIdx_rawOfCounterMachine (M : CounterMachine) (j : Fin M.arrows.length)
    (b : Bool) (r : Fin M.numRegs) :
    rawTimeRegIdx M.numRegs (getRawArrow (rawOfCounterMachine M).2.2 j.1) (if b then 1 else 0) r.1 =
      (timeRegIdx M j b r).1 := by
  cases b
  · simp [rawTimeRegIdx, timeRegIdx, srcRegIdx]
  · simp [rawTimeRegIdx, timeRegIdx, rawDstRegIdx_rawOfCounterMachine]

private lemma rawSucc_iff_succIndices (M : CounterMachine) (j : Fin M.arrows.length)
    (r : Fin M.numRegs) :
    let a := getRawArrow (rawOfCounterMachine M).2.2 j.1
    (((a.2.2.1 == 0 || a.2.2.1 == 1) && (a.2.2.2 == r.1)) = true ↔
      ∃ s t, succIndices M j r = some (s, t)) ∧
    (∀ s t, succIndices M j r = some (s, t) →
      s.1 = (if a.2.2.1 == 0 then 2 + r.1 else M.numRegs + 2) ∧
      t.1 = (if a.2.2.1 == 0 then M.numRegs + 2 else 2 + r.1)) := by
  dsimp only
  rw [getRawArrow_rawOfCounterMachine]
  unfold succIndices
  cases hop : (M.arrows[j.1]).op with
  | inc r' =>
    constructor
    · simp only [opTag, opReg, beq_self_eq_true, Bool.true_or, Bool.true_and, beq_iff_eq]
      constructor
      · intro hr
        have hr' : r' = r := Fin.ext hr
        subst hr'
        exact ⟨srcRegIdx M j r', dstRegIdx M j r', by simp⟩
      · rintro ⟨s, t, hst⟩
        by_cases hr : r' = r
        · exact congrArg Fin.val hr
        · simp [hr] at hst
    · intro s t hst
      by_cases hr : r' = r
      · subst hr
        simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hst
        rcases hst with ⟨rfl, rfl⟩
        simp [opTag, srcRegIdx, dstRegIdx, RegOp.modReg, hop]
      · simp [hr] at hst
  | dec r' =>
    constructor
    · simp only [opTag, opReg, beq_self_eq_true, Bool.or_true, Bool.true_and, beq_iff_eq]
      constructor
      · intro hr
        have hr' : r' = r := Fin.ext hr
        subst hr'
        exact ⟨dstRegIdx M j r', srcRegIdx M j r', by simp⟩
      · rintro ⟨s, t, hst⟩
        by_cases hr : r' = r
        · exact congrArg Fin.val hr
        · simp [hr] at hst
    · intro s t hst
      by_cases hr : r' = r
      · subst hr
        simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hst
        rcases hst with ⟨rfl, rfl⟩
        simp [opTag, srcRegIdx, dstRegIdx, RegOp.modReg, hop]
      · simp [hr] at hst
  | isZero r' =>
    simp [opTag]
  | noop =>
    simp [opTag]

private lemma rawZero_iff_zeroIndex (M : CounterMachine) (j : Fin M.arrows.length)
    (r : Fin M.numRegs) :
    let a := getRawArrow (rawOfCounterMachine M).2.2 j.1
    (((a.2.2.1 == 2) && (a.2.2.2 == r.1)) = true ↔
      ∃ z, zeroIndex M j r = some z) ∧
    (∀ z, zeroIndex M j r = some z → z.1 = 2 + r.1) := by
  dsimp only
  rw [getRawArrow_rawOfCounterMachine]
  unfold zeroIndex
  cases hop : (M.arrows[j.1]).op with
  | inc r' => simp [opTag]
  | dec r' => simp [opTag]
  | isZero r' =>
    constructor
    · simp only [opTag, opReg, beq_self_eq_true, Bool.true_and, beq_iff_eq]
      constructor
      · intro hr
        have hr' : r' = r := Fin.ext hr
        subst hr'
        exact ⟨srcRegIdx M j r', by simp⟩
      · rintro ⟨z, hz⟩
        by_cases hr : r' = r
        · exact congrArg Fin.val hr
        · simp [hr] at hz
    · intro z hz
      by_cases hr : r' = r
      · simp only [hr, ↓reduceIte, Option.some.injEq] at hz
        subst hz; rfl
      · simp [hr] at hz
  | noop => simp [opTag]

/-! #### Realization Equivalences for Rules 1–4 Diagrams -/

private lemma realized_rawDiag1a_iff {V : Type*} (G : SimpleGraph V) {m : ℕ} (hm : 2 ≤ m)
    (hval : PosDiagram.RawValid (rawDiag1a m)) :
    (PosDiagram.ofRaw (rawDiag1a m) hval).Realized G ↔
      ∃ C₁ C₂ : Finset V, G.IsNClique m C₁ ∧ G.IsNClique m C₂ ∧ C₁ ≠ C₂ ∧ ¬ Disjoint C₁ C₂ := by
  classical
  have hnv : (PosDiagram.ofRaw (rawDiag1a m) hval).nv = 2 * m - 1 := rfl
  constructor
  · rintro ⟨φ, hedges, hneqs⟩
    have hE : ∀ a b : Fin (PosDiagram.ofRaw (rawDiag1a m) hval).nv,
        (a.1, b.1) ∈ (rawDiag1a m).2.1 → G.Adj (φ a) (φ b) := fun a b h =>
      hedges (a, b) ((PosDiagram.mem_edges_ofRaw hval a b).mpr h)
    have hN : ∀ a b : Fin (PosDiagram.ofRaw (rawDiag1a m) hval).nv,
        (a.1, b.1) ∈ (rawDiag1a m).2.2 → φ a ≠ φ b := fun a b h =>
      hneqs (a, b) ((PosDiagram.mem_neqs_ofRaw hval a b).mpr h)
    have hC1 := isNClique_of_cliqueEdges (nv := (PosDiagram.ofRaw (rawDiag1a m) hval).nv)
      (start := 0) (len := m) (by omega) φ (fun i j hi hj hlt => by
        apply hE
        simp only [rawDiag1a, List.mem_append]
        left; exact mem_rawCliqueEdges.mpr ⟨i, j, hi, hj, hlt, rfl⟩)
    let f₂ : Fin m → V := fun i =>
      if h : i.1 = 0 then φ ⟨0, by omega⟩ else φ ⟨m + (i.1 - 1), by omega⟩
    have hf₂_adj : ∀ a b : Fin m, a < b → G.Adj (f₂ a) (f₂ b) := by
      intro a b hab
      by_cases ha0 : a.1 = 0
      · have hb0 : b.1 ≠ 0 := by omega
        simp only [f₂, ha0, hb0, ↓reduceDIte]
        apply hE
        simp only [rawDiag1a, List.mem_append, List.mem_map, List.mem_range]
        right; left
        exact ⟨b.1 - 1, by omega, rfl⟩
      · have hb0 : b.1 ≠ 0 := by omega
        simp only [f₂, ha0, hb0, ↓reduceDIte]
        apply hE
        simp only [rawDiag1a, List.mem_append]
        right; right
        exact mem_rawCliqueEdges.mpr ⟨a.1 - 1, b.1 - 1, by omega, by omega, by omega, rfl⟩
    have hf₂_inj : Function.Injective f₂ := by
      intro a b hab
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact G.loopless.irrefl _ (hab ▸ hf₂_adj a b hlt)
      · exact G.loopless.irrefl _ (hab ▸ hf₂_adj b a hgt)
    let C₁ := Finset.univ.image (fun i : Fin m => φ ⟨0 + i.1, by omega⟩)
    let C₂ := Finset.univ.image f₂
    have hC2 : G.IsNClique m C₂ := by
      refine ⟨?_, ?_⟩
      · intro x hx y hy hxy
        rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
        rcases Finset.mem_image.mp hy with ⟨b, _, rfl⟩
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne (fun h => hxy (congrArg f₂ h))) with hlt | hgt
        · exact hf₂_adj a b hlt
        · exact (hf₂_adj b a hgt).symm
      · rw [Finset.card_image_of_injective _ hf₂_inj, Finset.card_univ, Fintype.card_fin]
    refine ⟨C₁, C₂, hC1.2, hC2, ?_, ?_⟩
    · intro hEq
      have h1mem : φ ⟨1, by omega⟩ ∈ C₁ :=
        Finset.mem_image.mpr ⟨⟨1, by omega⟩, Finset.mem_univ _, by simp⟩
      rw [hEq] at h1mem
      rcases Finset.mem_image.mp h1mem with ⟨i, _, hi⟩
      by_cases hi0 : i.1 = 0
      · simp only [f₂, hi0, ↓reduceDIte] at hi
        have hadj01 : G.Adj (φ ⟨0, by omega⟩) (φ ⟨1, by omega⟩) := by
          apply hE
          simp only [rawDiag1a, List.mem_append]
          left; exact mem_rawCliqueEdges.mpr ⟨0, 1, by omega, by omega, by omega, rfl⟩
        exact G.loopless.irrefl _ (hi ▸ hadj01)
      · simp only [f₂, hi0, ↓reduceDIte] at hi
        have hne1 : φ ⟨1, by omega⟩ ≠ φ ⟨m + (i.1 - 1), by omega⟩ := by
          apply hN
          simp only [rawDiag1a, List.mem_map, List.mem_range]
          exact ⟨i.1 - 1, by omega, rfl⟩
        exact hne1 hi.symm
    · rw [Finset.not_disjoint_iff]
      exact ⟨φ ⟨0, by omega⟩,
        Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, by simp⟩,
        Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, by simp [f₂]⟩⟩
  · rintro ⟨C₁, C₂, hC1, hC2, hne, hnd⟩
    rw [Finset.not_disjoint_iff] at hnd
    rcases hnd with ⟨x, hx1, hx2⟩
    have hnotSub : ¬ C₁ ⊆ C₂ := fun hsub =>
      hne (Finset.eq_of_subset_of_card_le hsub (by rw [hC1.card_eq, hC2.card_eq]))
    rcases Finset.not_subset.mp hnotSub with ⟨y, hy1, hy2⟩
    have hxy : x ≠ y := fun h => hy2 (h ▸ hx2)
    rcases exists_equiv_fin_of_two_mem hm hC1.card_eq hx1 hy1 hxy with ⟨f₁, hf1_0, hf1_1⟩
    have hC2e : (C₂.erase x).card = m - 1 := by
      rw [Finset.card_erase_of_mem hx2, hC2.card_eq]
    let f₂ : Fin (m - 1) ≃ (C₂.erase x : Finset V) :=
      Fintype.equivOfCardEq (by simp [hC2e])
    let φ : Fin (PosDiagram.ofRaw (rawDiag1a m) hval).nv → V := fun u =>
      if h : u.1 < m then (f₁ ⟨u.1, h⟩).1 else (f₂ ⟨u.1 - m, by omega⟩).1
    refine ⟨φ, ?_, ?_⟩
    · intro e he
      have hmem := (PosDiagram.mem_edges_ofRaw hval e.1 e.2).mp he
      simp only [rawDiag1a, List.mem_append, List.mem_map, List.mem_range] at hmem
      rcases hmem with h | ⟨i, hi, heq⟩ | h
      · rcases mem_rawCliqueEdges.mp h with ⟨i, j, hi, hj, hlt, heq⟩
        have he1 : e.1.1 = i := by have := congrArg Prod.fst heq; dsimp at this; omega
        have he2 : e.2.1 = j := by have := congrArg Prod.snd heq; dsimp at this; omega
        have hlt1 : e.1.1 < m := by omega
        have hlt2 : e.2.1 < m := by omega
        simp only [φ, hlt1, hlt2, ↓reduceDIte]
        apply hC1.1 (f₁ _).2 (f₁ _).2
        intro hEq
        have := congrArg Fin.val (f₁.injective (Subtype.ext hEq))
        dsimp at this; omega
      · rcases Prod.mk.injEq .. |>.mp heq with ⟨he1, he2⟩
        have hlt1 : e.1.1 < m := by omega
        have hlt2 : ¬ e.2.1 < m := by omega
        simp only [φ, hlt1, hlt2, ↓reduceDIte]
        have hf1_eq : (f₁ ⟨e.1.1, hlt1⟩).1 = x := by
          have : (⟨e.1.1, hlt1⟩ : Fin m) = ⟨0, by omega⟩ := Fin.ext he1.symm
          rw [this, hf1_0]
        rw [hf1_eq]
        have hmem2 := Finset.mem_erase.mp (f₂ ⟨e.2.1 - m, by omega⟩).2
        exact hC2.1 hx2 hmem2.2 hmem2.1.symm
      · rcases mem_rawCliqueEdges.mp h with ⟨i, j, hi, hj, hlt, heq⟩
        have he1 : e.1.1 = m + i := congrArg Prod.fst heq
        have he2 : e.2.1 = m + j := congrArg Prod.snd heq
        have hlt1 : ¬ e.1.1 < m := by omega
        have hlt2 : ¬ e.2.1 < m := by omega
        simp only [φ, hlt1, hlt2, ↓reduceDIte]
        apply hC2.1 (Finset.mem_erase.mp (f₂ _).2).2 (Finset.mem_erase.mp (f₂ _).2).2
        intro hEq
        have := congrArg Fin.val (f₂.injective (Subtype.ext hEq))
        dsimp at this; omega
    · intro p hp
      have hmem := (PosDiagram.mem_neqs_ofRaw hval p.1 p.2).mp hp
      simp only [rawDiag1a, List.mem_map, List.mem_range] at hmem
      rcases hmem with ⟨i, hi, heq⟩
      rcases Prod.mk.injEq .. |>.mp heq with ⟨hp1, hp2⟩
      have hlt1 : p.1.1 < m := by omega
      have hlt2 : ¬ p.2.1 < m := by omega
      simp only [φ, hlt1, hlt2, ↓reduceDIte]
      have hf1_eq : (f₁ ⟨p.1.1, hlt1⟩).1 = y := by
        have : (⟨p.1.1, hlt1⟩ : Fin m) = ⟨1, by omega⟩ := Fin.ext hp1.symm
        rw [this, hf1_1]
      rw [hf1_eq]
      intro hEq
      exact hy2 (hEq ▸ (Finset.mem_erase.mp (f₂ _).2).2)

private lemma realized_rawDiag1b_iff {V : Type*} (G : SimpleGraph V) {m : ℕ} (hm : 2 ≤ m)
    (hval : PosDiagram.RawValid (rawDiag1b m)) :
    (PosDiagram.ofRaw (rawDiag1b m) hval).Realized G ↔
      ∃ C₁ C₂ : Finset V, G.IsNClique m C₁ ∧ G.IsNClique m C₂ ∧ Disjoint C₁ C₂ ∧
        ∃ x ∈ C₁, ∃ y ∈ C₂, G.Adj x y := by
  classical
  have hnv : (PosDiagram.ofRaw (rawDiag1b m) hval).nv = 2 * m := rfl
  constructor
  · rintro ⟨φ, hedges, hneqs⟩
    have hE : ∀ a b : Fin (PosDiagram.ofRaw (rawDiag1b m) hval).nv,
        (a.1, b.1) ∈ (rawDiag1b m).2.1 → G.Adj (φ a) (φ b) := fun a b h =>
      hedges (a, b) ((PosDiagram.mem_edges_ofRaw hval a b).mpr h)
    have hN : ∀ a b : Fin (PosDiagram.ofRaw (rawDiag1b m) hval).nv,
        (a.1, b.1) ∈ (rawDiag1b m).2.2 → φ a ≠ φ b := fun a b h =>
      hneqs (a, b) ((PosDiagram.mem_neqs_ofRaw hval a b).mpr h)
    have hC1 := isNClique_of_cliqueEdges (nv := (PosDiagram.ofRaw (rawDiag1b m) hval).nv)
      (start := 0) (len := m) (by omega) φ (fun i j hi hj hlt => by
        apply hE; simp only [rawDiag1b, List.mem_append]
        left; left; exact mem_rawCliqueEdges.mpr ⟨i, j, hi, hj, hlt, rfl⟩)
    have hC2 := isNClique_of_cliqueEdges (nv := (PosDiagram.ofRaw (rawDiag1b m) hval).nv)
      (start := m) (len := m) (by omega) φ (fun i j hi hj hlt => by
        apply hE; simp only [rawDiag1b, List.mem_append]
        left; right; exact mem_rawCliqueEdges.mpr ⟨i, j, hi, hj, hlt, rfl⟩)
    refine ⟨_, _, hC1.2, hC2.2, ?_, φ ⟨0, by omega⟩, ?_, φ ⟨m, by omega⟩, ?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro v hv1 hv2
      rcases Finset.mem_image.mp hv1 with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hv2 with ⟨j, _, hj⟩
      exact hN ⟨0 + i.1, by omega⟩ ⟨m + j.1, by omega⟩
        (mem_rawCrossPairs.mpr ⟨i.1, j.1, i.2, j.2, rfl⟩) hj.symm
    · exact Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, by simp⟩
    · exact Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, by simp⟩
    · apply hE; simp [rawDiag1b]
  · rintro ⟨C₁, C₂, hC1, hC2, hdisj, x, hx, y, hy, hadj⟩
    rcases exists_equiv_fin_of_mem (by omega) hC1.card_eq hx with ⟨f₁, hf1⟩
    rcases exists_equiv_fin_of_mem (by omega) hC2.card_eq hy with ⟨f₂, hf2⟩
    let φ : Fin (PosDiagram.ofRaw (rawDiag1b m) hval).nv → V := fun u =>
      if h : u.1 < m then (f₁ ⟨u.1, h⟩).1 else (f₂ ⟨u.1 - m, by omega⟩).1
    refine ⟨φ, ?_, ?_⟩
    · intro e he
      have hmem := (PosDiagram.mem_edges_ofRaw hval e.1 e.2).mp he
      simp only [rawDiag1b, List.mem_append, List.mem_singleton] at hmem
      rcases hmem with (h | h) | heq
      · rcases mem_rawCliqueEdges.mp h with ⟨i, j, hi, hj, hlt, heq⟩
        have he1 : e.1.1 = i := by have := congrArg Prod.fst heq; dsimp at this; omega
        have he2 : e.2.1 = j := by have := congrArg Prod.snd heq; dsimp at this; omega
        have hlt1 : e.1.1 < m := by omega
        have hlt2 : e.2.1 < m := by omega
        simp only [φ, hlt1, hlt2, ↓reduceDIte]
        apply hC1.1 (f₁ _).2 (f₁ _).2
        intro hEq
        have := congrArg Fin.val (f₁.injective (Subtype.ext hEq)); dsimp at this; omega
      · rcases mem_rawCliqueEdges.mp h with ⟨i, j, hi, hj, hlt, heq⟩
        have he1 : e.1.1 = m + i := congrArg Prod.fst heq
        have he2 : e.2.1 = m + j := congrArg Prod.snd heq
        have hlt1 : ¬ e.1.1 < m := by omega
        have hlt2 : ¬ e.2.1 < m := by omega
        simp only [φ, hlt1, hlt2, ↓reduceDIte]
        apply hC2.1 (f₂ _).2 (f₂ _).2
        intro hEq
        have := congrArg Fin.val (f₂.injective (Subtype.ext hEq)); dsimp at this; omega
      · have he1 : e.1.1 = 0 := congrArg Prod.fst heq
        have he2 : e.2.1 = m := congrArg Prod.snd heq
        have hlt1 : e.1.1 < m := by omega
        have hlt2 : ¬ e.2.1 < m := by omega
        simp only [φ, hlt1, hlt2, ↓reduceDIte]
        have h1 : (⟨e.1.1, hlt1⟩ : Fin m) = ⟨0, by omega⟩ := Fin.ext he1
        have h2 : (⟨e.2.1 - m, by omega⟩ : Fin m) = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [h1, h2, hf1, hf2]; exact hadj
    · intro p hp
      have hmem := (PosDiagram.mem_neqs_ofRaw hval p.1 p.2).mp hp
      rcases mem_rawCrossPairs.mp hmem with ⟨i, j, hi, hj, heq⟩
      have hp1 : p.1.1 = i := by have := congrArg Prod.fst heq; dsimp at this; omega
      have hp2 : p.2.1 = m + j := congrArg Prod.snd heq
      have hlt1 : p.1.1 < m := by omega
      have hlt2 : ¬ p.2.1 < m := by omega
      simp only [φ, hlt1, hlt2, ↓reduceDIte]
      intro hEq
      exact Finset.disjoint_left.mp hdisj (f₁ _).2 (hEq ▸ (f₂ _).2)

private lemma realized_rawDiag2a_iff {V : Type*} (G : SimpleGraph V) {m : ℕ} (hm : 2 ≤ m)
    (hval : PosDiagram.RawValid (rawDiag2a m)) :
    (PosDiagram.ofRaw (rawDiag2a m) hval).Realized G ↔
      ∃ C : Finset V, G.IsNClique m C ∧ ∃ c ∈ C, ∃ z₁ z₂,
        z₁ ∉ C ∧ z₂ ∉ C ∧ G.Adj c z₁ ∧ G.Adj c z₂ ∧ z₁ ≠ z₂ := by
  classical
  have hnv : (PosDiagram.ofRaw (rawDiag2a m) hval).nv = m + 2 := rfl
  constructor
  · rintro ⟨φ, hedges, hneqs⟩
    have hE : ∀ a b : Fin (PosDiagram.ofRaw (rawDiag2a m) hval).nv,
        (a.1, b.1) ∈ (rawDiag2a m).2.1 → G.Adj (φ a) (φ b) := fun a b h =>
      hedges (a, b) ((PosDiagram.mem_edges_ofRaw hval a b).mpr h)
    have hN : ∀ a b : Fin (PosDiagram.ofRaw (rawDiag2a m) hval).nv,
        (a.1, b.1) ∈ (rawDiag2a m).2.2 → φ a ≠ φ b := fun a b h =>
      hneqs (a, b) ((PosDiagram.mem_neqs_ofRaw hval a b).mpr h)
    have hC := isNClique_of_cliqueEdges (nv := (PosDiagram.ofRaw (rawDiag2a m) hval).nv)
      (start := 0) (len := m) (by omega) φ (fun i j hi hj hlt => by
        apply hE; simp only [rawDiag2a, List.mem_append]
        left; exact mem_rawCliqueEdges.mpr ⟨i, j, hi, hj, hlt, rfl⟩)
    refine ⟨_, hC.2, φ ⟨0, by omega⟩,
      Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, by simp⟩,
      φ ⟨m, by omega⟩, φ ⟨m + 1, by omega⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro hmem
      rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
      exact hN ⟨m, by omega⟩ ⟨0 + i.1, by omega⟩ (by
        simp only [rawDiag2a, List.mem_append, List.mem_map, List.mem_range]
        left; left; exact ⟨i.1, i.2, by simp⟩) hi.symm
    · intro hmem
      rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
      exact hN ⟨m + 1, by omega⟩ ⟨0 + i.1, by omega⟩ (by
        simp only [rawDiag2a, List.mem_append, List.mem_map, List.mem_range]
        left; right; exact ⟨i.1, i.2, by simp⟩) hi.symm
    · apply hE; simp [rawDiag2a]
    · apply hE; simp [rawDiag2a]
    · apply hN; simp [rawDiag2a]
  · rintro ⟨C, hC, c, hc, z₁, z₂, hz1, hz2, ha1, ha2, hne⟩
    rcases exists_equiv_fin_of_mem (by omega) hC.card_eq hc with ⟨f, hf⟩
    let φ : Fin (PosDiagram.ofRaw (rawDiag2a m) hval).nv → V := fun u =>
      if h : u.1 < m then (f ⟨u.1, h⟩).1 else if u.1 = m then z₁ else z₂
    refine ⟨φ, ?_, ?_⟩
    · intro e he
      have hmem := (PosDiagram.mem_edges_ofRaw hval e.1 e.2).mp he
      simp only [rawDiag2a, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h | heq | heq
      · rcases mem_rawCliqueEdges.mp h with ⟨i, j, hi, hj, hlt, heq⟩
        have he1 : e.1.1 = i := by have := congrArg Prod.fst heq; dsimp at this; omega
        have he2 : e.2.1 = j := by have := congrArg Prod.snd heq; dsimp at this; omega
        have hlt1 : e.1.1 < m := by omega
        have hlt2 : e.2.1 < m := by omega
        simp only [φ, hlt1, hlt2, ↓reduceDIte]
        apply hC.1 (f _).2 (f _).2
        intro hEq
        have := congrArg Fin.val (f.injective (Subtype.ext hEq)); dsimp at this; omega
      · have he1 : e.1.1 = 0 := congrArg Prod.fst heq
        have he2 : e.2.1 = m := congrArg Prod.snd heq
        have hlt1 : e.1.1 < m := by omega
        have hlt2 : ¬ e.2.1 < m := by omega
        simp only [φ, hlt1, hlt2, ↓reduceDIte]
        simp only [he2, ↓reduceIte]
        have h0 : (⟨e.1.1, hlt1⟩ : Fin m) = ⟨0, by omega⟩ := Fin.ext he1
        rw [h0, hf]; exact ha1
      · have he1 : e.1.1 = 0 := congrArg Prod.fst heq
        have he2 : e.2.1 = m + 1 := congrArg Prod.snd heq
        have hlt1 : e.1.1 < m := by omega
        have hlt2 : ¬ e.2.1 < m := by omega
        have hne2 : e.2.1 ≠ m := by omega
        simp only [φ, hlt1, hlt2, ↓reduceDIte]
        simp only [hne2, ↓reduceIte]
        have h0 : (⟨e.1.1, hlt1⟩ : Fin m) = ⟨0, by omega⟩ := Fin.ext he1
        rw [h0, hf]; exact ha2
    · intro p hp
      have hmem := (PosDiagram.mem_neqs_ofRaw hval p.1 p.2).mp hp
      simp only [rawDiag2a, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hmem
      rcases hmem with (⟨k, hk, heq⟩ | ⟨k, hk, heq⟩) | heq
      · rcases Prod.mk.injEq .. |>.mp heq with ⟨hp1, hp2⟩
        have hlt1 : ¬ p.1.1 < m := by omega
        have hlt2 : p.2.1 < m := by omega
        simp only [φ, hlt1, hlt2, ↓reduceDIte]
        simp only [hp1.symm, ↓reduceIte]
        intro hEq; exact hz1 (hEq ▸ (f _).2)
      · rcases Prod.mk.injEq .. |>.mp heq with ⟨hp1, hp2⟩
        have hlt1 : ¬ p.1.1 < m := by omega
        have hlt2 : p.2.1 < m := by omega
        have hne1 : p.1.1 ≠ m := by omega
        simp only [φ, hlt1, hlt2, ↓reduceDIte]
        simp only [hne1, ↓reduceIte]
        intro hEq; exact hz2 (hEq ▸ (f _).2)
      · have hp1 : p.1.1 = m := congrArg Prod.fst heq
        have hp2 : p.2.1 = m + 1 := congrArg Prod.snd heq
        have hlt1 : ¬ p.1.1 < m := by omega
        have hlt2 : ¬ p.2.1 < m := by omega
        have hne2 : p.2.1 ≠ m := by omega
        simp only [φ, hlt1, hlt2, ↓reduceDIte]
        simp only [hp1, hne2, ↓reduceIte]
        exact hne

private lemma realized_rawDiag2b_iff {V : Type*} (G : SimpleGraph V) {m N : ℕ}
    (hm : N + 2 = m) (hval : PosDiagram.RawValid (rawDiag2b m N)) :
    (PosDiagram.ofRaw (rawDiag2b m N) hval).Realized G ↔
      ∃ C : Finset V, G.IsNClique m C ∧
        ∃ S : Finset V, S ⊆ C ∧ (∀ c ∈ S, ∃ z ∉ C, G.Adj c z) ∧ N < S.card := by
  classical
  have hnv : (PosDiagram.ofRaw (rawDiag2b m N) hval).nv = m + (N + 1) := rfl
  constructor
  · rintro ⟨φ, hedges, hneqs⟩
    have hE : ∀ a b : Fin (PosDiagram.ofRaw (rawDiag2b m N) hval).nv,
        (a.1, b.1) ∈ (rawDiag2b m N).2.1 → G.Adj (φ a) (φ b) := fun a b h =>
      hedges (a, b) ((PosDiagram.mem_edges_ofRaw hval a b).mpr h)
    have hN : ∀ a b : Fin (PosDiagram.ofRaw (rawDiag2b m N) hval).nv,
        (a.1, b.1) ∈ (rawDiag2b m N).2.2 → φ a ≠ φ b := fun a b h =>
      hneqs (a, b) ((PosDiagram.mem_neqs_ofRaw hval a b).mpr h)
    have hC := isNClique_of_cliqueEdges (nv := (PosDiagram.ofRaw (rawDiag2b m N) hval).nv)
      (start := 0) (len := m) (by omega) φ (fun i j hi hj hlt => by
        apply hE; simp only [rawDiag2b, List.mem_append]
        left; exact mem_rawCliqueEdges.mpr ⟨i, j, hi, hj, hlt, rfl⟩)
    let C := Finset.univ.image (fun i : Fin m => φ ⟨0 + i.1, by omega⟩)
    let S := Finset.univ.image (fun i : Fin (N + 1) => φ ⟨i.1, by omega⟩)
    have hSinj : Function.Injective (fun i : Fin (N + 1) => φ ⟨i.1, by omega⟩) := by
      intro a b hab
      have h1 : (⟨a.1, by omega⟩ : Fin m) = ⟨b.1, by omega⟩ :=
        hC.1 (by simpa using hab)
      have h2 := congrArg Fin.val h1
      dsimp only at h2
      exact Fin.ext h2
    refine ⟨C, hC.2, S, ?_, ?_, ?_⟩
    · intro v hv
      rcases Finset.mem_image.mp hv with ⟨i, _, rfl⟩
      exact Finset.mem_image.mpr ⟨⟨i.1, by omega⟩, Finset.mem_univ _, by simp⟩
    · intro c hc
      rcases Finset.mem_image.mp hc with ⟨i, _, rfl⟩
      refine ⟨φ ⟨m + i.1, by omega⟩, ?_, ?_⟩
      · intro hmem
        rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
        exact hN ⟨m + i.1, by omega⟩ ⟨0 + j.1, by omega⟩
          (mem_rawCrossPairs.mpr ⟨i.1, j.1, i.2, j.2, rfl⟩) hj.symm
      · apply hE
        simp only [rawDiag2b, List.mem_append, List.mem_map, List.mem_range]
        right; exact ⟨i.1, i.2, rfl⟩
    · rw [Finset.card_image_of_injective _ hSinj, Finset.card_univ, Fintype.card_fin]
      omega
  · rintro ⟨C, hC, S, hSC, hSext, hScard⟩
    rcases Finset.exists_subset_card_eq (Nat.succ_le_of_lt hScard) with ⟨T, hTS, hTcard⟩
    let eT : Fin (N + 1) ≃ T := Fintype.equivOfCardEq (by simp [hTcard])
    let emb : Fin (N + 1) ↪ V := eT.toEmbedding.trans (Function.Embedding.subtype _)
    have hemb : ∀ t, emb t ∈ C := fun t => hSC (hTS (eT t).2)
    rcases exists_equiv_fin_extend_emb hC.card_eq (by omega) emb hemb with ⟨f, hf⟩
    have hex : ∀ t : Fin (N + 1), ∃ z ∉ C, G.Adj (emb t) z := fun t => hSext (emb t) (hTS (eT t).2)
    choose zfn hz_nmem hz_adj using hex
    let φ : Fin (PosDiagram.ofRaw (rawDiag2b m N) hval).nv → V := fun u =>
      if h : u.1 < m then (f ⟨u.1, h⟩).1 else zfn ⟨u.1 - m, by omega⟩
    refine ⟨φ, ?_, ?_⟩
    · intro e he
      have hmem := (PosDiagram.mem_edges_ofRaw hval e.1 e.2).mp he
      simp only [rawDiag2b, List.mem_append, List.mem_map, List.mem_range] at hmem
      rcases hmem with h | ⟨i, hi, heq⟩
      · rcases mem_rawCliqueEdges.mp h with ⟨i, j, hi, hj, hlt, heq⟩
        have he1 : e.1.1 = i := by have := congrArg Prod.fst heq; dsimp at this; omega
        have he2 : e.2.1 = j := by have := congrArg Prod.snd heq; dsimp at this; omega
        have hlt1 : e.1.1 < m := by omega
        have hlt2 : e.2.1 < m := by omega
        simp only [φ, hlt1, hlt2, ↓reduceDIte]
        apply hC.1 (f _).2 (f _).2
        intro hEq
        have := congrArg Fin.val (f.injective (Subtype.ext hEq)); dsimp at this; omega
      · rcases Prod.mk.injEq .. |>.mp heq with ⟨he1, he2⟩
        have hlt1 : e.1.1 < m := by omega
        have hlt2 : ¬ e.2.1 < m := by omega
        simp only [φ, hlt1, hlt2, ↓reduceDIte]
        have hfi : (f ⟨e.1.1, hlt1⟩).1 = emb ⟨i, hi⟩ := by
          have : (⟨e.1.1, hlt1⟩ : Fin m) = ⟨(⟨i, hi⟩ : Fin (N + 1)).1, by omega⟩ := Fin.ext he1.symm
          rw [this, hf]
        have hzi : (⟨e.2.1 - m, by omega⟩ : Fin (N + 1)) = ⟨i, hi⟩ := Fin.ext (by dsimp; omega)
        rw [hfi, hzi]
        exact hz_adj ⟨i, hi⟩
    · intro p hp
      have hmem := (PosDiagram.mem_neqs_ofRaw hval p.1 p.2).mp hp
      rcases mem_rawCrossPairs.mp hmem with ⟨i, j, hi, hj, heq⟩
      have hp1 : p.1.1 = m + i := congrArg Prod.fst heq
      have hp2 : p.2.1 = j := by have := congrArg Prod.snd heq; dsimp at this; omega
      have hlt1 : ¬ p.1.1 < m := by omega
      have hlt2 : p.2.1 < m := by omega
      simp only [φ, hlt1, hlt2, ↓reduceDIte]
      intro hEq
      exact hz_nmem ⟨p.1.1 - m, by omega⟩ (hEq ▸ (f _).2)

private lemma realized_rawDiag3a_iff (M : CounterMachine) {V : Type*} (G : SimpleGraph V)
    (hval : PosDiagram.RawValid (rawDiag3a (cliqueSize M))) :
    (PosDiagram.ofRaw (rawDiag3a (cliqueSize M)) hval).Realized G ↔
      ∃ z₁ z₂, IsEndpoint M G z₁ ∧ IsEndpoint M G z₂ ∧ G.Adj z₁ z₂ := by
  classical
  have hm : 2 ≤ cliqueSize M := by have := cliqueSize_ge M; omega
  have hnv : (PosDiagram.ofRaw (rawDiag3a (cliqueSize M)) hval).nv = 2 * cliqueSize M + 2 := rfl
  constructor
  · rintro ⟨φ, hedges, hneqs⟩
    have hE : ∀ a b : Fin (PosDiagram.ofRaw (rawDiag3a (cliqueSize M)) hval).nv,
        (a.1, b.1) ∈ (rawDiag3a (cliqueSize M)).2.1 → G.Adj (φ a) (φ b) := fun a b h =>
      hedges (a, b) ((PosDiagram.mem_edges_ofRaw hval a b).mpr h)
    have hN : ∀ a b : Fin (PosDiagram.ofRaw (rawDiag3a (cliqueSize M)) hval).nv,
        (a.1, b.1) ∈ (rawDiag3a (cliqueSize M)).2.2 → φ a ≠ φ b := fun a b h =>
      hneqs (a, b) ((PosDiagram.mem_neqs_ofRaw hval a b).mpr h)
    have hC1 := isNClique_of_cliqueEdges (nv := (PosDiagram.ofRaw (rawDiag3a (cliqueSize M)) hval).nv)
      (start := 0) (len := cliqueSize M) (by omega) φ (fun i j hi hj hlt => by
        apply hE; simp only [rawDiag3a, List.mem_append]
        left; left; exact mem_rawCliqueEdges.mpr ⟨i, j, hi, hj, hlt, rfl⟩)
    have hC2 := isNClique_of_cliqueEdges (nv := (PosDiagram.ofRaw (rawDiag3a (cliqueSize M)) hval).nv)
      (start := cliqueSize M) (len := cliqueSize M) (by omega) φ (fun i j hi hj hlt => by
        apply hE; simp only [rawDiag3a, List.mem_append]
        left; right; exact mem_rawCliqueEdges.mpr ⟨i, j, hi, hj, hlt, rfl⟩)
    refine ⟨φ ⟨2 * cliqueSize M, by omega⟩, φ ⟨2 * cliqueSize M + 1, by omega⟩, ?_, ?_, ?_⟩
    · refine ⟨_, hC1.2, ?_, φ ⟨0, by omega⟩,
        Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, by simp⟩,
        hE _ _ (by simp [rawDiag3a])⟩
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
      exact hN ⟨2 * cliqueSize M, by omega⟩ ⟨0 + i.1, by omega⟩ (by
        simp only [rawDiag3a, List.mem_append, List.mem_map, List.mem_range]
        left; left; exact ⟨i.1, i.2, by simp⟩) hi.symm
    · refine ⟨_, hC2.2, ?_, φ ⟨cliqueSize M, by omega⟩,
        Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, by simp⟩,
        hE _ _ (by simp [rawDiag3a])⟩
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
      exact hN ⟨2 * cliqueSize M + 1, by omega⟩ ⟨cliqueSize M + i.1, by omega⟩ (by
        simp only [rawDiag3a, List.mem_append, List.mem_map, List.mem_range]
        left; right; exact ⟨i.1, i.2, rfl⟩) hi.symm
    · exact hE _ _ (by simp [rawDiag3a])
  · rintro ⟨z₁, z₂, ⟨C₁, hC1, hz1, c₁, hc1, ha1⟩, ⟨C₂, hC2, hz2, c₂, hc2, ha2⟩, hadj⟩
    rcases exists_equiv_fin_of_mem (by omega) hC1.card_eq hc1 with ⟨f₁, hf1⟩
    rcases exists_equiv_fin_of_mem (by omega) hC2.card_eq hc2 with ⟨f₂, hf2⟩
    let φ : Fin (PosDiagram.ofRaw (rawDiag3a (cliqueSize M)) hval).nv → V := fun u =>
      if h1 : u.1 < cliqueSize M then (f₁ ⟨u.1, h1⟩).1
      else if h2 : u.1 < 2 * cliqueSize M then (f₂ ⟨u.1 - cliqueSize M, by omega⟩).1
      else if u.1 = 2 * cliqueSize M then z₁ else z₂
    refine ⟨φ, ?_, ?_⟩
    · intro e he
      have hmem := (PosDiagram.mem_edges_ofRaw hval e.1 e.2).mp he
      simp only [rawDiag3a, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with (h | h) | heq | heq | heq
      · rcases mem_rawCliqueEdges.mp h with ⟨i, j, hi, hj, hlt, heq⟩
        have he1 : e.1.1 = i := by have := congrArg Prod.fst heq; dsimp at this; omega
        have he2 : e.2.1 = j := by have := congrArg Prod.snd heq; dsimp at this; omega
        have hlt1 : e.1.1 < cliqueSize M := by omega
        have hlt2 : e.2.1 < cliqueSize M := by omega
        simp only [φ, hlt1, hlt2, ↓reduceDIte]
        apply hC1.1 (f₁ _).2 (f₁ _).2
        intro hEq
        have := congrArg Fin.val (f₁.injective (Subtype.ext hEq)); dsimp at this; omega
      · rcases mem_rawCliqueEdges.mp h with ⟨i, j, hi, hj, hlt, heq⟩
        have he1 : e.1.1 = cliqueSize M + i := congrArg Prod.fst heq
        have he2 : e.2.1 = cliqueSize M + j := congrArg Prod.snd heq
        have hlt1a : ¬ e.1.1 < cliqueSize M := by omega
        have hlt1b : e.1.1 < 2 * cliqueSize M := by omega
        have hlt2a : ¬ e.2.1 < cliqueSize M := by omega
        have hlt2b : e.2.1 < 2 * cliqueSize M := by omega
        simp only [φ, hlt1a, hlt1b, hlt2a, hlt2b, ↓reduceDIte]
        apply hC2.1 (f₂ _).2 (f₂ _).2
        intro hEq
        have := congrArg Fin.val (f₂.injective (Subtype.ext hEq)); dsimp at this; omega
      · have he1 : e.1.1 = 0 := congrArg Prod.fst heq
        have he2 : e.2.1 = 2 * cliqueSize M := congrArg Prod.snd heq
        have hlt1 : e.1.1 < cliqueSize M := by omega
        have hlt2a : ¬ e.2.1 < cliqueSize M := by omega
        have hlt2b : ¬ e.2.1 < 2 * cliqueSize M := by omega
        simp only [φ, hlt1, hlt2a, hlt2b, ↓reduceDIte]
        simp only [he2, ↓reduceIte]
        have h0 : (⟨e.1.1, hlt1⟩ : Fin (cliqueSize M)) = ⟨0, by omega⟩ := Fin.ext he1
        rw [h0, hf1]; exact ha1
      · have he1 : e.1.1 = cliqueSize M := congrArg Prod.fst heq
        have he2 : e.2.1 = 2 * cliqueSize M + 1 := congrArg Prod.snd heq
        have hlt1a : ¬ e.1.1 < cliqueSize M := by omega
        have hlt1b : e.1.1 < 2 * cliqueSize M := by omega
        have hlt2a : ¬ e.2.1 < cliqueSize M := by omega
        have hlt2b : ¬ e.2.1 < 2 * cliqueSize M := by omega
        have hne2 : e.2.1 ≠ 2 * cliqueSize M := by omega
        simp only [φ, hlt1a, hlt1b, hlt2a, hlt2b, ↓reduceDIte]
        simp only [hne2, ↓reduceIte]
        have h0 : (⟨e.1.1 - cliqueSize M, by omega⟩ : Fin (cliqueSize M)) = ⟨0, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [h0, hf2]; exact ha2
      · have he1 : e.1.1 = 2 * cliqueSize M := congrArg Prod.fst heq
        have he2 : e.2.1 = 2 * cliqueSize M + 1 := congrArg Prod.snd heq
        have h1a : ¬ e.1.1 < cliqueSize M := by omega
        have h1b : ¬ e.1.1 < 2 * cliqueSize M := by omega
        have h2a : ¬ e.2.1 < cliqueSize M := by omega
        have h2b : ¬ e.2.1 < 2 * cliqueSize M := by omega
        have h2c : e.2.1 ≠ 2 * cliqueSize M := by omega
        simp only [φ, h1a, h1b, h2a, h2b, ↓reduceDIte]
        simp only [he1, h2c, ↓reduceIte]
        exact hadj
    · intro p hp
      have hmem := (PosDiagram.mem_neqs_ofRaw hval p.1 p.2).mp hp
      simp only [rawDiag3a, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hmem
      rcases hmem with (⟨k, hk, heq⟩ | ⟨k, hk, heq⟩) | heq
      · rcases Prod.mk.injEq .. |>.mp heq with ⟨hp1, hp2⟩
        have h1a : ¬ p.1.1 < cliqueSize M := by omega
        have h1b : ¬ p.1.1 < 2 * cliqueSize M := by omega
        have h2a : p.2.1 < cliqueSize M := by omega
        simp only [φ, h1a, h1b, h2a, ↓reduceDIte]
        simp only [hp1.symm, ↓reduceIte]
        intro hEq; exact hz1 (hEq ▸ (f₁ _).2)
      · rcases Prod.mk.injEq .. |>.mp heq with ⟨hp1, hp2⟩
        have h1a : ¬ p.1.1 < cliqueSize M := by omega
        have h1b : ¬ p.1.1 < 2 * cliqueSize M := by omega
        have h1c : p.1.1 ≠ 2 * cliqueSize M := by omega
        have h2a : ¬ p.2.1 < cliqueSize M := by omega
        have h2b : p.2.1 < 2 * cliqueSize M := by omega
        simp only [φ, h1a, h1b, h2a, h2b, ↓reduceDIte]
        simp only [h1c, ↓reduceIte]
        intro hEq; exact hz2 (hEq ▸ (f₂ _).2)
      · have hp1 : p.1.1 = 2 * cliqueSize M := congrArg Prod.fst heq
        have hp2 : p.2.1 = 2 * cliqueSize M + 1 := congrArg Prod.snd heq
        have h1a : ¬ p.1.1 < cliqueSize M := by omega
        have h1b : ¬ p.1.1 < 2 * cliqueSize M := by omega
        have h2a : ¬ p.2.1 < cliqueSize M := by omega
        have h2b : ¬ p.2.1 < 2 * cliqueSize M := by omega
        have h2c : p.2.1 ≠ 2 * cliqueSize M := by omega
        simp only [φ, h1a, h1b, h2a, h2b, ↓reduceDIte]
        simp only [hp1, h2c, ↓reduceIte]
        exact hadj.ne

private lemma realized_rawDiag3b_iff (M : CounterMachine) {V : Type*} (G : SimpleGraph V)
    (hval : PosDiagram.RawValid (rawDiag3b (cliqueSize M))) :
    (PosDiagram.ofRaw (rawDiag3b (cliqueSize M)) hval).Realized G ↔
      ∃ w z₁ z₂, IsEndpoint M G z₁ ∧ IsEndpoint M G z₂ ∧ G.Adj w z₁ ∧ G.Adj w z₂ ∧ z₁ ≠ z₂ := by
  classical
  have hm : 2 ≤ cliqueSize M := by have := cliqueSize_ge M; omega
  have hnv : (PosDiagram.ofRaw (rawDiag3b (cliqueSize M)) hval).nv = 2 * cliqueSize M + 3 := rfl
  constructor
  · rintro ⟨φ, hedges, hneqs⟩
    have hE : ∀ a b : Fin (PosDiagram.ofRaw (rawDiag3b (cliqueSize M)) hval).nv,
        (a.1, b.1) ∈ (rawDiag3b (cliqueSize M)).2.1 → G.Adj (φ a) (φ b) := fun a b h =>
      hedges (a, b) ((PosDiagram.mem_edges_ofRaw hval a b).mpr h)
    have hN : ∀ a b : Fin (PosDiagram.ofRaw (rawDiag3b (cliqueSize M)) hval).nv,
        (a.1, b.1) ∈ (rawDiag3b (cliqueSize M)).2.2 → φ a ≠ φ b := fun a b h =>
      hneqs (a, b) ((PosDiagram.mem_neqs_ofRaw hval a b).mpr h)
    have hC1 := isNClique_of_cliqueEdges (nv := (PosDiagram.ofRaw (rawDiag3b (cliqueSize M)) hval).nv)
      (start := 0) (len := cliqueSize M) (by omega) φ (fun i j hi hj hlt => by
        apply hE; simp only [rawDiag3b, List.mem_append]
        left; left; exact mem_rawCliqueEdges.mpr ⟨i, j, hi, hj, hlt, rfl⟩)
    have hC2 := isNClique_of_cliqueEdges (nv := (PosDiagram.ofRaw (rawDiag3b (cliqueSize M)) hval).nv)
      (start := cliqueSize M) (len := cliqueSize M) (by omega) φ (fun i j hi hj hlt => by
        apply hE; simp only [rawDiag3b, List.mem_append]
        left; right; exact mem_rawCliqueEdges.mpr ⟨i, j, hi, hj, hlt, rfl⟩)
    refine ⟨φ ⟨2 * cliqueSize M + 2, by omega⟩, φ ⟨2 * cliqueSize M, by omega⟩,
      φ ⟨2 * cliqueSize M + 1, by omega⟩,
      ?_, ?_, hE _ _ (by simp [rawDiag3b]), hE _ _ (by simp [rawDiag3b]), hN _ _ (by simp [rawDiag3b])⟩
    · refine ⟨_, hC1.2, ?_, φ ⟨0, by omega⟩,
        Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, by simp⟩,
        hE _ _ (by simp [rawDiag3b])⟩
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
      exact hN ⟨2 * cliqueSize M, by omega⟩ ⟨0 + i.1, by omega⟩ (by
        simp only [rawDiag3b, List.mem_append, List.mem_map, List.mem_range]
        left; left; exact ⟨i.1, i.2, by simp⟩) hi.symm
    · refine ⟨_, hC2.2, ?_, φ ⟨cliqueSize M, by omega⟩,
        Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, by simp⟩,
        hE _ _ (by simp [rawDiag3b])⟩
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
      exact hN ⟨2 * cliqueSize M + 1, by omega⟩ ⟨cliqueSize M + i.1, by omega⟩ (by
        simp only [rawDiag3b, List.mem_append, List.mem_map, List.mem_range]
        left; right; exact ⟨i.1, i.2, rfl⟩) hi.symm
  · rintro ⟨w, z₁, z₂, ⟨C₁, hC1, hz1, c₁, hc1, ha1⟩, ⟨C₂, hC2, hz2, c₂, hc2, ha2⟩, hw1, hw2, hne⟩
    rcases exists_equiv_fin_of_mem (by omega) hC1.card_eq hc1 with ⟨f₁, hf1⟩
    rcases exists_equiv_fin_of_mem (by omega) hC2.card_eq hc2 with ⟨f₂, hf2⟩
    let φ : Fin (PosDiagram.ofRaw (rawDiag3b (cliqueSize M)) hval).nv → V := fun u =>
      if h1 : u.1 < cliqueSize M then (f₁ ⟨u.1, h1⟩).1
      else if h2 : u.1 < 2 * cliqueSize M then (f₂ ⟨u.1 - cliqueSize M, by omega⟩).1
      else if u.1 = 2 * cliqueSize M then z₁
      else if u.1 = 2 * cliqueSize M + 1 then z₂ else w
    refine ⟨φ, ?_, ?_⟩
    · intro e he
      have hmem := (PosDiagram.mem_edges_ofRaw hval e.1 e.2).mp he
      simp only [rawDiag3b, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with (h | h) | heq | heq | heq | heq
      · rcases mem_rawCliqueEdges.mp h with ⟨i, j, hi, hj, hlt, heq⟩
        have he1 : e.1.1 = i := by have := congrArg Prod.fst heq; dsimp at this; omega
        have he2 : e.2.1 = j := by have := congrArg Prod.snd heq; dsimp at this; omega
        have hlt1 : e.1.1 < cliqueSize M := by omega
        have hlt2 : e.2.1 < cliqueSize M := by omega
        simp only [φ, hlt1, hlt2, ↓reduceDIte]
        apply hC1.1 (f₁ _).2 (f₁ _).2
        intro hEq
        have := congrArg Fin.val (f₁.injective (Subtype.ext hEq)); dsimp at this; omega
      · rcases mem_rawCliqueEdges.mp h with ⟨i, j, hi, hj, hlt, heq⟩
        have he1 : e.1.1 = cliqueSize M + i := congrArg Prod.fst heq
        have he2 : e.2.1 = cliqueSize M + j := congrArg Prod.snd heq
        have h1a : ¬ e.1.1 < cliqueSize M := by omega
        have h1b : e.1.1 < 2 * cliqueSize M := by omega
        have h2a : ¬ e.2.1 < cliqueSize M := by omega
        have h2b : e.2.1 < 2 * cliqueSize M := by omega
        simp only [φ, h1a, h1b, h2a, h2b, ↓reduceDIte]
        apply hC2.1 (f₂ _).2 (f₂ _).2
        intro hEq
        have := congrArg Fin.val (f₂.injective (Subtype.ext hEq)); dsimp at this; omega
      · have he1 : e.1.1 = 0 := congrArg Prod.fst heq
        have he2 : e.2.1 = 2 * cliqueSize M := congrArg Prod.snd heq
        have h1 : e.1.1 < cliqueSize M := by omega
        have h2a : ¬ e.2.1 < cliqueSize M := by omega
        have h2b : ¬ e.2.1 < 2 * cliqueSize M := by omega
        simp only [φ, h1, h2a, h2b, ↓reduceDIte]
        simp only [he2, ↓reduceIte]
        have h0 : (⟨e.1.1, h1⟩ : Fin (cliqueSize M)) = ⟨0, by omega⟩ := Fin.ext he1
        rw [h0, hf1]; exact ha1
      · have he1 : e.1.1 = cliqueSize M := congrArg Prod.fst heq
        have he2 : e.2.1 = 2 * cliqueSize M + 1 := congrArg Prod.snd heq
        have h1a : ¬ e.1.1 < cliqueSize M := by omega
        have h1b : e.1.1 < 2 * cliqueSize M := by omega
        have h2a : ¬ e.2.1 < cliqueSize M := by omega
        have h2b : ¬ e.2.1 < 2 * cliqueSize M := by omega
        have h2c : e.2.1 ≠ 2 * cliqueSize M := by omega
        simp only [φ, h1a, h1b, h2a, h2b, ↓reduceDIte]
        simp only [h2c, ↓reduceIte]
        simp only [he2, ↓reduceIte]
        have h0 : (⟨e.1.1 - cliqueSize M, by omega⟩ : Fin (cliqueSize M)) = ⟨0, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [h0, hf2]; exact ha2
      · have he1 : e.1.1 = 2 * cliqueSize M + 2 := congrArg Prod.fst heq
        have he2 : e.2.1 = 2 * cliqueSize M := congrArg Prod.snd heq
        have h1a : ¬ e.1.1 < cliqueSize M := by omega
        have h1b : ¬ e.1.1 < 2 * cliqueSize M := by omega
        have h1c : e.1.1 ≠ 2 * cliqueSize M := by omega
        have h1d : e.1.1 ≠ 2 * cliqueSize M + 1 := by omega
        have h2a : ¬ e.2.1 < cliqueSize M := by omega
        have h2b : ¬ e.2.1 < 2 * cliqueSize M := by omega
        simp only [φ, h1a, h1b, h2a, h2b, ↓reduceDIte]
        simp only [h1c, h1d, he2, ↓reduceIte]
        exact hw1
      · have he1 : e.1.1 = 2 * cliqueSize M + 2 := congrArg Prod.fst heq
        have he2 : e.2.1 = 2 * cliqueSize M + 1 := congrArg Prod.snd heq
        have h1a : ¬ e.1.1 < cliqueSize M := by omega
        have h1b : ¬ e.1.1 < 2 * cliqueSize M := by omega
        have h1c : e.1.1 ≠ 2 * cliqueSize M := by omega
        have h1d : e.1.1 ≠ 2 * cliqueSize M + 1 := by omega
        have h2a : ¬ e.2.1 < cliqueSize M := by omega
        have h2b : ¬ e.2.1 < 2 * cliqueSize M := by omega
        have h2c : e.2.1 ≠ 2 * cliqueSize M := by omega
        simp only [φ, h1a, h1b, h2a, h2b, ↓reduceDIte]
        simp only [h1c, h1d, h2c, ↓reduceIte]
        simp only [he2, ↓reduceIte]
        exact hw2
    · intro p hp
      have hmem := (PosDiagram.mem_neqs_ofRaw hval p.1 p.2).mp hp
      simp only [rawDiag3b, List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hmem
      rcases hmem with (⟨k, hk, heq⟩ | ⟨k, hk, heq⟩) | heq
      · rcases Prod.mk.injEq .. |>.mp heq with ⟨hp1, hp2⟩
        have h1a : ¬ p.1.1 < cliqueSize M := by omega
        have h1b : ¬ p.1.1 < 2 * cliqueSize M := by omega
        have h2 : p.2.1 < cliqueSize M := by omega
        simp only [φ, h1a, h1b, h2, ↓reduceDIte]
        simp only [hp1.symm, ↓reduceIte]
        intro hEq; exact hz1 (hEq ▸ (f₁ _).2)
      · rcases Prod.mk.injEq .. |>.mp heq with ⟨hp1, hp2⟩
        have h1a : ¬ p.1.1 < cliqueSize M := by omega
        have h1b : ¬ p.1.1 < 2 * cliqueSize M := by omega
        have h1c : p.1.1 ≠ 2 * cliqueSize M := by omega
        have h2a : ¬ p.2.1 < cliqueSize M := by omega
        have h2b : p.2.1 < 2 * cliqueSize M := by omega
        simp only [φ, h1a, h1b, h2a, h2b, ↓reduceDIte]
        simp only [h1c, ↓reduceIte]
        simp only [hp1.symm, ↓reduceIte]
        intro hEq; exact hz2 (hEq ▸ (f₂ _).2)
      · have hp1 : p.1.1 = 2 * cliqueSize M := congrArg Prod.fst heq
        have hp2 : p.2.1 = 2 * cliqueSize M + 1 := congrArg Prod.snd heq
        have h1a : ¬ p.1.1 < cliqueSize M := by omega
        have h1b : ¬ p.1.1 < 2 * cliqueSize M := by omega
        have h2a : ¬ p.2.1 < cliqueSize M := by omega
        have h2b : ¬ p.2.1 < 2 * cliqueSize M := by omega
        have h2c : p.2.1 ≠ 2 * cliqueSize M := by omega
        simp only [φ, h1a, h1b, h2a, h2b, ↓reduceDIte]
        simp only [hp1, h2c, ↓reduceIte]
        simp only [hp2, ↓reduceIte]
        exact hne

private lemma realized_rawPairRecordDiag_iff (M : CounterMachine) {V : Type*} (G : SimpleGraph V)
    (j₁ j₂ : Fin M.arrows.length)
    (a₁ : Fin (recArity M j₁)) (a₂ : Fin (recArity M j₂))
    (hasNeq : Bool) (b₁ b₂ : ℕ)
    (hb : hasNeq = true → b₁ < recArity M j₁ ∧ b₂ < recArity M j₂)
    (hval : PosDiagram.RawValid
      (rawPairRecordDiag M.numRegs M.arrows.length j₁.1 (recArity M j₁) j₂.1 (recArity M j₂)
        a₁.1 a₂.1 hasNeq b₁ b₂)) :
    (PosDiagram.ofRaw
      (rawPairRecordDiag M.numRegs M.arrows.length j₁.1 (recArity M j₁) j₂.1 (recArity M j₂)
        a₁.1 a₂.1 hasNeq b₁ b₂) hval).Realized G ↔
      ∃ (C₁ C₂ : Finset V) (tup₁ : Fin (recArity M j₁) → V) (tup₂ : Fin (recArity M j₂) → V),
        CliqueReads M G C₁ j₁ tup₁ ∧ CliqueReads M G C₂ j₂ tup₂ ∧
        tup₁ a₁ = tup₂ a₂ ∧
        (∀ h : hasNeq = true, tup₁ ⟨b₁, (hb h).1⟩ ≠ tup₂ ⟨b₂, (hb h).2⟩) := by
  classical
  have hm : cliqueSize M = outEdgeBound M + 2 := rfl
  have hm_raw : rawCliqueSize M.numRegs M.arrows.length = cliqueSize M := rawCliqueSize_eq M
  have hN_raw : rawOutEdgeBound M.numRegs M.arrows.length = outEdgeBound M := rawOutEdgeBound_eq M
  have hr1_2 : 2 ≤ recArity M j₁ := two_le_recArity M j₁
  have hr2_2 : 2 ≤ recArity M j₂ := two_le_recArity M j₂
  have hnv : (PosDiagram.ofRaw
      (rawPairRecordDiag M.numRegs M.arrows.length j₁.1 (recArity M j₁) j₂.1 (recArity M j₂)
        a₁.1 a₂.1 hasNeq b₁ b₂) hval).nv =
      2 * cliqueSize M + recArity M j₁ + recArity M j₂ - 1 := by
    change 2 * rawCliqueSize M.numRegs M.arrows.length + recArity M j₁ + recArity M j₂ - 1 = _
    rw [hm_raw]
  have hpref_le : ∀ (j : Fin M.arrows.length) (k : ℕ), k ≤ recArity M j →
      rawWeightPrefix M.numRegs M.arrows.length (recArity M j) j.1 k ≤ outEdgeBound M := by
    intro j k hk
    have hstep : ∀ x, x < recArity M j →
        rawWeightPrefix M.numRegs M.arrows.length (recArity M j) j.1 x ≤
          rawWeightPrefix M.numRegs M.arrows.length (recArity M j) j.1 (x + 1) := by
      intro x hx
      rw [rawWeightPrefix_succ M.numRegs M.arrows.length (recArity M j) j.1 x
        (two_le_recArity M j) (recArity_le M j) j.2 hx]
      omega
    have hmono : ∀ d, k + d ≤ recArity M j →
        rawWeightPrefix M.numRegs M.arrows.length (recArity M j) j.1 k ≤
          rawWeightPrefix M.numRegs M.arrows.length (recArity M j) j.1 (k + d) := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        exact (ih (by omega)).trans (by rw [← Nat.add_assoc]; exact hstep (k + d) (by omega))
    calc rawWeightPrefix M.numRegs M.arrows.length (recArity M j) j.1 k
        ≤ rawWeightPrefix M.numRegs M.arrows.length (recArity M j) j.1 (k + (recArity M j - k)) :=
          hmono _ (by omega)
      _ = rawWeightPrefix M.numRegs M.arrows.length (recArity M j) j.1 (recArity M j) := by congr 1; omega
      _ = outEdgeBound M := by
          rw [rawWeightPrefix_full M.numRegs M.arrows.length (recArity M j) j.1 (two_le_recArity M j), hN_raw]
  constructor
  · rintro ⟨φ, hedges, hneqs⟩
    have hE : ∀ u v : Fin (PosDiagram.ofRaw
        (rawPairRecordDiag M.numRegs M.arrows.length j₁.1 (recArity M j₁) j₂.1 (recArity M j₂)
          a₁.1 a₂.1 hasNeq b₁ b₂) hval).nv,
        (u.1, v.1) ∈ (rawPairRecordDiag M.numRegs M.arrows.length j₁.1 (recArity M j₁)
          j₂.1 (recArity M j₂) a₁.1 a₂.1 hasNeq b₁ b₂).2.1 → G.Adj (φ u) (φ v) :=
      fun u v h => hedges (u, v) ((PosDiagram.mem_edges_ofRaw hval u v).mpr h)
    have hN : ∀ u v : Fin (PosDiagram.ofRaw
        (rawPairRecordDiag M.numRegs M.arrows.length j₁.1 (recArity M j₁) j₂.1 (recArity M j₂)
          a₁.1 a₂.1 hasNeq b₁ b₂) hval).nv,
        (u.1, v.1) ∈ (rawPairRecordDiag M.numRegs M.arrows.length j₁.1 (recArity M j₁)
          j₂.1 (recArity M j₂) a₁.1 a₂.1 hasNeq b₁ b₂).2.2 → φ u ≠ φ v :=
      fun u v h => hneqs (u, v) ((PosDiagram.mem_neqs_ofRaw hval u v).mpr h)
    have hC1 := isNClique_of_cliqueEdges (nv := (PosDiagram.ofRaw _ hval).nv)
      (start := 0) (len := cliqueSize M) (by omega) φ (fun i j hi hj hlt => by
        apply hE; simp only [rawPairRecordDiag, hm_raw, List.mem_append]
        left; left; exact mem_rawCliqueEdges.mpr ⟨i, j, hi, hj, hlt, rfl⟩)
    have hC2 := isNClique_of_cliqueEdges (nv := (PosDiagram.ofRaw _ hval).nv)
      (start := cliqueSize M + recArity M j₁) (len := cliqueSize M) (by omega) φ (fun i j hi hj hlt => by
        apply hE; simp only [rawPairRecordDiag, hm_raw, List.mem_append]
        right; left; exact mem_rawCliqueEdges.mpr ⟨i, j, hi, hj, hlt, rfl⟩)
    let C₁ := Finset.univ.image (fun i : Fin (cliqueSize M) => φ ⟨0 + i.1, by omega⟩)
    let C₂ := Finset.univ.image (fun i : Fin (cliqueSize M) => φ ⟨cliqueSize M + recArity M j₁ + i.1, by omega⟩)
    let tup₁ : Fin (recArity M j₁) → V := fun k => φ ⟨cliqueSize M + k.1, by omega⟩
    let tup₂ : Fin (recArity M j₂) → V := fun k =>
      φ ⟨pairExt2 (cliqueSize M) (recArity M j₁) a₁.1 a₂.1 k.1,
        by have := pairExt2_lt (m := cliqueSize M) a₁.2 a₂.2 k.2; omega⟩
    have htup1_inj : Function.Injective tup₁ := by
      intro x y hxy
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact hN ⟨cliqueSize M + x.1, by omega⟩ ⟨cliqueSize M + y.1, by omega⟩ (by
          simp only [rawPairRecordDiag, hm_raw, List.mem_append]
          left; left; right; exact mem_rawCliqueEdges.mpr ⟨x.1, y.1, x.2, y.2, hlt, rfl⟩) hxy
      · exact hN ⟨cliqueSize M + y.1, by omega⟩ ⟨cliqueSize M + x.1, by omega⟩ (by
          simp only [rawPairRecordDiag, hm_raw, List.mem_append]
          left; left; right; exact mem_rawCliqueEdges.mpr ⟨y.1, x.1, y.2, x.2, hgt, rfl⟩) hxy.symm
    have htup2_inj : Function.Injective tup₂ := by
      intro x y hxy
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact hN ⟨pairExt2 (cliqueSize M) (recArity M j₁) a₁.1 a₂.1 x.1,
            by have := pairExt2_lt (m := cliqueSize M) a₁.2 a₂.2 x.2; omega⟩
          ⟨pairExt2 (cliqueSize M) (recArity M j₁) a₁.1 a₂.1 y.1,
            by have := pairExt2_lt (m := cliqueSize M) a₁.2 a₂.2 y.2; omega⟩ (by
          simp only [rawPairRecordDiag, hm_raw, List.mem_append, List.mem_flatMap, List.mem_range,
            mem_cond_nil, List.mem_singleton]
          left; right; right
          exact ⟨x.1, x.2, y.1, y.2, by simpa using hlt, rfl⟩) hxy
      · exact hN ⟨pairExt2 (cliqueSize M) (recArity M j₁) a₁.1 a₂.1 y.1,
            by have := pairExt2_lt (m := cliqueSize M) a₁.2 a₂.2 y.2; omega⟩
          ⟨pairExt2 (cliqueSize M) (recArity M j₁) a₁.1 a₂.1 x.1,
            by have := pairExt2_lt (m := cliqueSize M) a₁.2 a₂.2 x.2; omega⟩ (by
          simp only [rawPairRecordDiag, hm_raw, List.mem_append, List.mem_flatMap, List.mem_range,
            mem_cond_nil, List.mem_singleton]
          left; right; right
          exact ⟨y.1, y.2, x.1, x.2, by simpa using hgt, rfl⟩) hxy.symm
    have hread1 : CliqueReads M G C₁ j₁ tup₁ := by
      refine ⟨hC1.2, htup1_inj, ?_, ?_⟩
      · intro k hmem
        rcases Finset.mem_image.mp hmem with ⟨c, _, hc⟩
        exact hN ⟨cliqueSize M + k.1, by omega⟩ ⟨0 + c.1, by omega⟩ (by
          simp only [rawPairRecordDiag, hm_raw, List.mem_append]
          left; left; left; exact mem_rawCrossPairs.mpr ⟨k.1, c.1, k.2, c.2, rfl⟩) hc.symm
      · let emb₁ : Fin (outEdgeBound M) ↪ V :=
          ⟨fun t => φ ⟨0 + t.1, by omega⟩, fun t₁ t₂ h => by
            have := @hC1.1 ⟨t₁.1, by omega⟩ ⟨t₂.1, by omega⟩ h
            have h2 := congrArg Fin.val this
            dsimp only at h2
            exact Fin.ext h2⟩
        refine ⟨emb₁, fun t => Finset.mem_image.mpr ⟨⟨t.1, by omega⟩, Finset.mem_univ _, rfl⟩, ?_⟩
        intro k t hlo hhi
        apply hE
        simp only [rawPairRecordDiag, hm_raw, List.mem_append]
        left; right
        unfold rawRecOutEdges
        simp only [List.mem_flatMap, List.mem_map, List.mem_range]
        refine ⟨k.1, k.2, t.1 - rawWeightPrefix M.numRegs M.arrows.length (recArity M j₁) j₁.1 k.1,
          by omega, ?_⟩
        exact Prod.ext (by omega) rfl
    have hread2 : CliqueReads M G C₂ j₂ tup₂ := by
      refine ⟨hC2.2, htup2_inj, ?_, ?_⟩
      · intro k hmem
        rcases Finset.mem_image.mp hmem with ⟨c, _, hc⟩
        exact hN ⟨pairExt2 (cliqueSize M) (recArity M j₁) a₁.1 a₂.1 k.1,
            by have := pairExt2_lt (m := cliqueSize M) a₁.2 a₂.2 k.2; omega⟩
          ⟨cliqueSize M + recArity M j₁ + c.1, by omega⟩ (by
          simp only [rawPairRecordDiag, hm_raw, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
          left; right; left
          exact ⟨k.1, k.2, c.1, c.2, rfl⟩) hc.symm
      · let emb₂ : Fin (outEdgeBound M) ↪ V :=
          ⟨fun t => φ ⟨cliqueSize M + recArity M j₁ + t.1, by omega⟩, fun t₁ t₂ h => by
            have := @hC2.1 ⟨t₁.1, by omega⟩ ⟨t₂.1, by omega⟩ h
            have h2 := congrArg Fin.val this
            dsimp only at h2
            exact Fin.ext h2⟩
        refine ⟨emb₂, fun t => Finset.mem_image.mpr ⟨⟨t.1, by omega⟩, Finset.mem_univ _, rfl⟩, ?_⟩
        intro k t hlo hhi
        apply hE
        simp only [rawPairRecordDiag, hm_raw, List.mem_append]
        right; right
        unfold rawRecOutEdges
        simp only [List.mem_flatMap, List.mem_map, List.mem_range]
        refine ⟨k.1, k.2, t.1 - rawWeightPrefix M.numRegs M.arrows.length (recArity M j₂) j₂.1 k.1,
          by omega, ?_⟩
        exact Prod.ext (by omega) rfl
    refine ⟨C₁, C₂, tup₁, tup₂, hread1, hread2, ?_, ?_⟩
    · dsimp only [tup₁, tup₂]
      congr 1; apply Fin.ext; simp [pairExt2]
    · intro hne
      apply hN
      simp only [rawPairRecordDiag, hm_raw, List.mem_append, mem_cond_nil, List.mem_singleton]
      right; exact ⟨hne, trivial⟩
  · rintro ⟨C₁, C₂, tup₁, tup₂, ⟨hC1, ht1_inj, ht1_out, emb₁, hemb1_mem, hemb1_adj⟩,
      ⟨hC2, ht2_inj, ht2_out, emb₂, hemb2_mem, hemb2_adj⟩, ha_eq, hb_ne⟩
    rcases exists_equiv_fin_extend_emb hC1.card_eq (by omega) emb₁ hemb1_mem with ⟨f₁, hf1⟩
    rcases exists_equiv_fin_extend_emb hC2.card_eq (by omega) emb₂ hemb2_mem with ⟨f₂, hf2⟩
    let φ : Fin (PosDiagram.ofRaw
        (rawPairRecordDiag M.numRegs M.arrows.length j₁.1 (recArity M j₁) j₂.1 (recArity M j₂)
          a₁.1 a₂.1 hasNeq b₁ b₂) hval).nv → V := fun u =>
      if h1 : u.1 < cliqueSize M then (f₁ ⟨u.1, h1⟩).1
      else if h2 : u.1 < cliqueSize M + recArity M j₁ then tup₁ ⟨u.1 - cliqueSize M, by omega⟩
      else if h3 : u.1 < 2 * cliqueSize M + recArity M j₁ then
        (f₂ ⟨u.1 - (cliqueSize M + recArity M j₁), by omega⟩).1
      else
        let d := u.1 - (2 * cliqueSize M + recArity M j₁)
        if hd : d < a₂.1 then tup₂ ⟨d, by omega⟩
        else tup₂ ⟨d + 1, by omega⟩
    have hφ_c1 : ∀ (i : ℕ) (hi : i < cliqueSize M), φ ⟨i, by omega⟩ = (f₁ ⟨i, hi⟩).1 := by
      intro i hi; simp [φ, hi]
    have hφ_t1 : ∀ (k : ℕ) (hk : k < recArity M j₁), φ ⟨cliqueSize M + k, by omega⟩ = tup₁ ⟨k, hk⟩ := by
      intro k hk
      have h1 : ¬ cliqueSize M + k < cliqueSize M := by omega
      have h2 : cliqueSize M + k < cliqueSize M + recArity M j₁ := by omega
      simp only [φ, h1, h2, ↓reduceDIte]
      congr 1; exact Fin.ext (by dsimp; omega)
    have hφ_c2 : ∀ (i : ℕ) (hi : i < cliqueSize M),
        φ ⟨cliqueSize M + recArity M j₁ + i, by omega⟩ = (f₂ ⟨i, hi⟩).1 := by
      intro i hi
      have h1 : ¬ cliqueSize M + recArity M j₁ + i < cliqueSize M := by omega
      have h2 : ¬ cliqueSize M + recArity M j₁ + i < cliqueSize M + recArity M j₁ := by omega
      have h3 : cliqueSize M + recArity M j₁ + i < 2 * cliqueSize M + recArity M j₁ := by omega
      simp only [φ, h1, h2, h3, ↓reduceDIte]
      congr 2; exact Fin.ext (by dsimp; omega)
    have hφ_t2 : ∀ (k : ℕ) (hk : k < recArity M j₂),
        φ ⟨pairExt2 (cliqueSize M) (recArity M j₁) a₁.1 a₂.1 k,
          by have := pairExt2_lt (m := cliqueSize M) a₁.2 a₂.2 hk; omega⟩ = tup₂ ⟨k, hk⟩ := by
      intro k hk
      unfold pairExt2
      by_cases hke : k = a₂.1
      · simp only [hke, ↓reduceIte]
        rw [hφ_t1 a₁.1 a₁.2, ha_eq]
      · by_cases hkl : k < a₂.1
        · simp only [hke, hkl, ↓reduceIte]
          have h1 : ¬ 2 * cliqueSize M + recArity M j₁ + k < cliqueSize M := by omega
          have h2 : ¬ 2 * cliqueSize M + recArity M j₁ + k < cliqueSize M + recArity M j₁ := by omega
          have h3 : ¬ 2 * cliqueSize M + recArity M j₁ + k < 2 * cliqueSize M + recArity M j₁ := by omega
          have hd : 2 * cliqueSize M + recArity M j₁ + k - (2 * cliqueSize M + recArity M j₁) < a₂.1 := by omega
          simp only [φ, h1, h2, h3, hd, ↓reduceDIte]
          congr 1; exact Fin.ext (by dsimp; omega)
        · simp only [hke, hkl, ↓reduceIte]
          have h1 : ¬ 2 * cliqueSize M + recArity M j₁ + k - 1 < cliqueSize M := by omega
          have h2 : ¬ 2 * cliqueSize M + recArity M j₁ + k - 1 < cliqueSize M + recArity M j₁ := by omega
          have h3 : ¬ 2 * cliqueSize M + recArity M j₁ + k - 1 < 2 * cliqueSize M + recArity M j₁ := by omega
          have hd : ¬ 2 * cliqueSize M + recArity M j₁ + k - 1 - (2 * cliqueSize M + recArity M j₁) < a₂.1 := by omega
          simp only [φ, h1, h2, h3, hd, ↓reduceDIte]
          congr 1; exact Fin.ext (by dsimp; omega)
    refine ⟨φ, ?_, ?_⟩
    · intro e he
      have hmem := (PosDiagram.mem_edges_ofRaw hval e.1 e.2).mp he
      simp only [rawPairRecordDiag, hm_raw, List.mem_append] at hmem
      rcases hmem with (h | h) | (h | h)
      · rcases mem_rawCliqueEdges.mp h with ⟨i, j, hi, hj, hlt, heq⟩
        have he1 : e.1 = ⟨i, by omega⟩ := Fin.ext (by dsimp; have := congrArg Prod.fst heq; dsimp at this; omega)
        have he2 : e.2 = ⟨j, by omega⟩ := Fin.ext (by dsimp; have := congrArg Prod.snd heq; dsimp at this; omega)
        rw [he1, he2, hφ_c1 i hi, hφ_c1 j hj]
        apply hC1.1 (f₁ _).2 (f₁ _).2
        intro hEq; have := congrArg Fin.val (f₁.injective (Subtype.ext hEq)); dsimp at this; omega
      · unfold rawRecOutEdges at h
        simp only [List.mem_flatMap, List.mem_map, List.mem_range] at h
        rcases h with ⟨k, hk, d, hd, heq⟩
        have hhi_le : rawWeightPrefix M.numRegs M.arrows.length (recArity M j₁) j₁.1 (k + 1) ≤
            outEdgeBound M := hpref_le j₁ (k + 1) (by omega)
        have hlo_d_lt : rawWeightPrefix M.numRegs M.arrows.length (recArity M j₁) j₁.1 k + d <
            outEdgeBound M := by omega
        have he1 : e.1 = ⟨rawWeightPrefix M.numRegs M.arrows.length (recArity M j₁) j₁.1 k + d,
            by omega⟩ :=
          Fin.ext (by dsimp; have := congrArg Prod.fst heq; dsimp at this; omega)
        have he2 : e.2 = ⟨cliqueSize M + k, by omega⟩ :=
          Fin.ext (by dsimp; exact (congrArg Prod.snd heq).symm)
        rw [he1, he2, hφ_c1 _ (by omega), hφ_t1 k hk]
        have hf1_eq := hf1 ⟨rawWeightPrefix M.numRegs M.arrows.length (recArity M j₁) j₁.1 k + d, hlo_d_lt⟩
        rw [hf1_eq]
        exact hemb1_adj ⟨k, hk⟩
          ⟨rawWeightPrefix M.numRegs M.arrows.length (recArity M j₁) j₁.1 k + d, hlo_d_lt⟩
          (by dsimp; omega) (by dsimp; omega)
      · rcases mem_rawCliqueEdges.mp h with ⟨i, j, hi, hj, hlt, heq⟩
        have he1 : e.1 = ⟨cliqueSize M + recArity M j₁ + i, by omega⟩ := Fin.ext (congrArg Prod.fst heq)
        have he2 : e.2 = ⟨cliqueSize M + recArity M j₁ + j, by omega⟩ := Fin.ext (congrArg Prod.snd heq)
        rw [he1, he2, hφ_c2 i hi, hφ_c2 j hj]
        apply hC2.1 (f₂ _).2 (f₂ _).2
        intro hEq; have := congrArg Fin.val (f₂.injective (Subtype.ext hEq)); dsimp at this; omega
      · unfold rawRecOutEdges at h
        simp only [List.mem_flatMap, List.mem_map, List.mem_range] at h
        rcases h with ⟨k, hk, d, hd, heq⟩
        have hhi_le : rawWeightPrefix M.numRegs M.arrows.length (recArity M j₂) j₂.1 (k + 1) ≤
            outEdgeBound M := hpref_le j₂ (k + 1) (by omega)
        have hlo_d_lt : rawWeightPrefix M.numRegs M.arrows.length (recArity M j₂) j₂.1 k + d <
            outEdgeBound M := by omega
        have he1 : e.1 = ⟨cliqueSize M + recArity M j₁ +
            (rawWeightPrefix M.numRegs M.arrows.length (recArity M j₂) j₂.1 k + d), by omega⟩ :=
          Fin.ext (by dsimp; have := congrArg Prod.fst heq; dsimp at this; omega)
        have he2 : e.2 = ⟨pairExt2 (cliqueSize M) (recArity M j₁) a₁.1 a₂.1 k,
            by have := pairExt2_lt (m := cliqueSize M) a₁.2 a₂.2 hk; omega⟩ :=
          Fin.ext (by dsimp; exact (congrArg Prod.snd heq).symm)
        rw [he1, he2, hφ_c2 _ (by omega), hφ_t2 k hk]
        have hf2_eq := hf2 ⟨rawWeightPrefix M.numRegs M.arrows.length (recArity M j₂) j₂.1 k + d, hlo_d_lt⟩
        rw [hf2_eq]
        exact hemb2_adj ⟨k, hk⟩
          ⟨rawWeightPrefix M.numRegs M.arrows.length (recArity M j₂) j₂.1 k + d, hlo_d_lt⟩
          (by dsimp; omega) (by dsimp; omega)
    · intro p hp
      have hmem := (PosDiagram.mem_neqs_ofRaw hval p.1 p.2).mp hp
      simp only [rawPairRecordDiag, hm_raw, List.mem_append] at hmem
      rcases hmem with ((h | h) | (h | h)) | h
      · rcases mem_rawCrossPairs.mp h with ⟨k, c, hk, hc, heq⟩
        have hp1 : p.1 = ⟨cliqueSize M + k, by omega⟩ := Fin.ext (congrArg Prod.fst heq)
        have hp2 : p.2 = ⟨c, by omega⟩ := Fin.ext (by dsimp; have := congrArg Prod.snd heq; dsimp at this; omega)
        rw [hp1, hp2, hφ_t1 k hk, hφ_c1 c hc]
        intro hEq; exact ht1_out ⟨k, hk⟩ (hEq ▸ (f₁ _).2)
      · rcases mem_rawCliqueEdges.mp h with ⟨k₁, k₂, hk1, hk2, hlt, heq⟩
        have hp1 : p.1 = ⟨cliqueSize M + k₁, by omega⟩ := Fin.ext (congrArg Prod.fst heq)
        have hp2 : p.2 = ⟨cliqueSize M + k₂, by omega⟩ := Fin.ext (congrArg Prod.snd heq)
        rw [hp1, hp2, hφ_t1 k₁ hk1, hφ_t1 k₂ hk2]
        intro hEq; have := congrArg Fin.val (ht1_inj hEq); dsimp at this; omega
      · simp only [List.mem_flatMap, List.mem_map, List.mem_range] at h
        rcases h with ⟨k, hk, c, hc, heq⟩
        have hp1 : p.1 = ⟨pairExt2 (cliqueSize M) (recArity M j₁) a₁.1 a₂.1 k,
            by have := pairExt2_lt (m := cliqueSize M) a₁.2 a₂.2 hk; omega⟩ :=
          Fin.ext (by dsimp; exact (congrArg Prod.fst heq).symm)
        have hp2 : p.2 = ⟨cliqueSize M + recArity M j₁ + c, by omega⟩ :=
          Fin.ext (by dsimp; exact (congrArg Prod.snd heq).symm)
        rw [hp1, hp2, hφ_t2 k hk, hφ_c2 c hc]
        intro hEq; exact ht2_out ⟨k, hk⟩ (hEq ▸ (f₂ _).2)
      · simp only [List.mem_flatMap, List.mem_range, mem_cond_nil, List.mem_singleton] at h
        rcases h with ⟨k₁, hk1, k₂, hk2, hlt, heq⟩
        have hlt' : k₁ < k₂ := by simpa using hlt
        have hp1 : p.1 = ⟨pairExt2 (cliqueSize M) (recArity M j₁) a₁.1 a₂.1 k₁,
            by have := pairExt2_lt (m := cliqueSize M) a₁.2 a₂.2 hk1; omega⟩ :=
          Fin.ext (congrArg Prod.fst heq)
        have hp2 : p.2 = ⟨pairExt2 (cliqueSize M) (recArity M j₁) a₁.1 a₂.1 k₂,
            by have := pairExt2_lt (m := cliqueSize M) a₁.2 a₂.2 hk2; omega⟩ :=
          Fin.ext (congrArg Prod.snd heq)
        rw [hp1, hp2, hφ_t2 k₁ hk1, hφ_t2 k₂ hk2]
        intro hEq; have := congrArg Fin.val (ht2_inj hEq); dsimp at this; omega
      · rw [mem_cond_nil, List.mem_singleton] at h
        rcases h with ⟨hne, heq⟩
        have hb' := hb hne
        have hp1 : p.1 = ⟨cliqueSize M + b₁, by omega⟩ := Fin.ext (congrArg Prod.fst heq)
        have hp2 : p.2 = ⟨pairExt2 (cliqueSize M) (recArity M j₁) a₁.1 a₂.1 b₂,
            by have := pairExt2_lt (m := cliqueSize M) a₁.2 a₂.2 hb'.2; omega⟩ :=
          Fin.ext (congrArg Prod.snd heq)
        rw [hp1, hp2, hφ_t1 b₁ hb'.1, hφ_t2 b₂ hb'.2]
        exact hb_ne hne

/-! #### Main Characterization: Lemma 5.1 -/

private lemma avoidsFin_encodeMachine_iff_not_realized (M : CounterMachine) {V : Type*}
    (G : SimpleGraph V) :
    AvoidsFin (encodeMachine M) G ↔
      ∀ D ∈ rawMachineDiagrams (rawOfCounterMachine M),
        ∀ hval : PosDiagram.RawValid D, ¬ (PosDiagram.ofRaw D hval).Realized G := by
  unfold AvoidsFin encodeMachine encodeRawMachine
  constructor
  · intro h D hD hval
    rw [← PosDiagram.avoidsFin_toFinGraphs_iff]
    intro F hF
    apply h F
    rw [List.mem_flatMap]
    refine ⟨D, hD, ?_⟩
    unfold PosDiagram.toFinGraphs at hF
    rwa [PosDiagram.toRaw_ofRaw D hval] at hF
  · intro h F hF
    rcases List.mem_flatMap.mp hF with ⟨D, hD, hFD⟩
    rcases rawMachineDiagrams_valid_connected M D hD with ⟨hval, _, _⟩
    have hnot := h D hD hval
    rw [← PosDiagram.avoidsFin_toFinGraphs_iff] at hnot
    apply hnot F
    unfold PosDiagram.toFinGraphs
    rwa [PosDiagram.toRaw_ofRaw D hval]

private lemma realized_rawPairRecordDiag_nat_iff (M : CounterMachine) {V : Type*} (G : SimpleGraph V)
    (j₁ j₂ : Fin M.arrows.length) (a₁ a₂ : ℕ) (ha1 : a₁ < recArity M j₁) (ha2 : a₂ < recArity M j₂)
    (hasNeq : Bool) (b₁ b₂ : ℕ)
    (hb : hasNeq = true → b₁ < recArity M j₁ ∧ b₂ < recArity M j₂)
    (hval : PosDiagram.RawValid
      (rawPairRecordDiag M.numRegs M.arrows.length j₁.1 (recArity M j₁) j₂.1 (recArity M j₂)
        a₁ a₂ hasNeq b₁ b₂)) :
    (PosDiagram.ofRaw
      (rawPairRecordDiag M.numRegs M.arrows.length j₁.1 (recArity M j₁) j₂.1 (recArity M j₂)
        a₁ a₂ hasNeq b₁ b₂) hval).Realized G ↔
      ∃ (C₁ C₂ : Finset V) (tup₁ : Fin (recArity M j₁) → V) (tup₂ : Fin (recArity M j₂) → V),
        CliqueReads M G C₁ j₁ tup₁ ∧ CliqueReads M G C₂ j₂ tup₂ ∧
        tup₁ ⟨a₁, ha1⟩ = tup₂ ⟨a₂, ha2⟩ ∧
        (∀ h : hasNeq = true, tup₁ ⟨b₁, (hb h).1⟩ ≠ tup₂ ⟨b₂, (hb h).2⟩) :=
  realized_rawPairRecordDiag_iff M G j₁ j₂ ⟨a₁, ha1⟩ ⟨a₂, ha2⟩ hasNeq b₁ b₂ hb hval

/-- Helper: avoiding all Rule 4 diagrams is equivalent to `Compatible M (readRecordSystem M G)`. -/
private lemma avoidsRule4_iff_compatible (M : CounterMachine) {V : Type*} (G : SimpleGraph V) :
    (∀ D ∈ rawRule4Diagrams (rawOfCounterMachine M),
      ∀ hval : PosDiagram.RawValid D, ¬ (PosDiagram.ofRaw D hval).Realized G) ↔
      Compatible M (readRecordSystem M G) := by
  have hR : (rawOfCounterMachine M).2.1 = M.numRegs := rfl
  have hlen : (rawOfCounterMachine M).2.2.length = M.arrows.length := by simp [rawOfCounterMachine]
  have hmem4 : ∀ (D : RawDiagram),
      D ∈ rawRule4Diagrams (rawOfCounterMachine M) ↔
        ∃ (j₁ j₂ : Fin M.arrows.length),
          let c : ArrowPairCtx :=
            ((M.numRegs, M.arrows.length), (j₁.1, getRawArrow (rawOfCounterMachine M).2.2 j₁.1),
              (j₂.1, getRawArrow (rawOfCounterMachine M).2.2 j₂.1))
          D ∈ rawRule4_d41 c ∨ D ∈ rawRule4_d42aS c ∨ D ∈ rawRule4_d42aR c ∨
          D ∈ rawRule4_d42bL c ∨ D ∈ rawRule4_d42bT c ∨ D ∈ rawRule4_d43 c := by
    intro D
    unfold rawRule4Diagrams
    simp only [hR, hlen, List.mem_flatMap, List.mem_range, List.mem_append]
    constructor
    · rintro ⟨j₁, hj₁, j₂, hj₂, h⟩
      refine ⟨⟨j₁, hj₁⟩, ⟨j₂, hj₂⟩, ?_⟩
      tauto
    · rintro ⟨j₁, j₂, h⟩
      refine ⟨j₁.1, j₁.2, j₂.1, j₂.2, ?_⟩
      tauto
  have hmem_rawPair : ∀ (j₁ j₂ : Fin M.arrows.length) (a₁ : Fin (recArity M j₁)) (a₂ : Fin (recArity M j₂))
      (hasNeq : Bool) (b₁ b₂ : ℕ) (hb : hasNeq = true → b₁ < recArity M j₁ ∧ b₂ < recArity M j₂),
      PosDiagram.RawValid (rawPairRecordDiag M.numRegs M.arrows.length j₁.1 (recArity M j₁)
        j₂.1 (recArity M j₂) a₁.1 a₂.1 hasNeq b₁ b₂) := fun j₁ j₂ a₁ a₂ hasNeq b₁ b₂ hb =>
    (rawPairRecordDiag_valid_connected (two_le_recArity M j₁) (recArity_le M j₁) j₁.2
      (two_le_recArity M j₂) (recArity_le M j₂) j₂.2 a₁.2 a₂.2 hb).choose
  constructor
  · intro hA
    have hnoPair : ∀ (j₁ j₂ : Fin M.arrows.length) (a₁ : Fin (recArity M j₁)) (a₂ : Fin (recArity M j₂))
        (hasNeq : Bool) (b₁ b₂ : ℕ) (hb : hasNeq = true → b₁ < recArity M j₁ ∧ b₂ < recArity M j₂),
        rawPairRecordDiag M.numRegs M.arrows.length j₁.1 (recArity M j₁) j₂.1 (recArity M j₂)
          a₁.1 a₂.1 hasNeq b₁ b₂ ∈ rawRule4Diagrams (rawOfCounterMachine M) →
        ∀ (tup₁ : Fin (recArity M j₁) → V) (tup₂ : Fin (recArity M j₂) → V),
          (readRecordSystem M G).hasRec j₁ tup₁ →
          (readRecordSystem M G).hasRec j₂ tup₂ →
          tup₁ a₁ = tup₂ a₂ →
          ¬ (∀ h : hasNeq = true, tup₁ ⟨b₁, (hb h).1⟩ ≠ tup₂ ⟨b₂, (hb h).2⟩) := by
      intro j₁ j₂ a₁ a₂ hasNeq b₁ b₂ hb hD tup₁ tup₂ ⟨C₁, hr1⟩ ⟨C₂, hr2⟩ ha hne
      have hval := hmem_rawPair j₁ j₂ a₁ a₂ hasNeq b₁ b₂ hb
      exact hA _ hD hval ((realized_rawPairRecordDiag_iff M G j₁ j₂ a₁ a₂ hasNeq b₁ b₂ hb hval).mpr
        ⟨C₁, C₂, tup₁, tup₂, hr1, hr2, ha, hne⟩)
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- Condition 1
      intro j₁ j₂ tup₁ tup₂ k₁ k₂ h1 h2 heq
      by_contra hfk
      have hcode : rawFieldKindCode M.numRegs (getRawArrow (rawOfCounterMachine M).2.2 j₁.1) k₁.1 ≠
          rawFieldKindCode M.numRegs (getRawArrow (rawOfCounterMachine M).2.2 j₂.1) k₂.1 := by
        intro hc; exact hfk ((rawFieldKindCode_eq_iff M j₁ j₂ k₁ k₂).mp hc)
      have hD : rawPairRecordDiag M.numRegs M.arrows.length j₁.1 (recArity M j₁) j₂.1 (recArity M j₂)
          k₁.1 k₂.1 false 0 0 ∈ rawRule4Diagrams (rawOfCounterMachine M) := by
        rw [hmem4]
        refine ⟨j₁, j₂, Or.inl ?_⟩
        unfold rawRule4_d41 rawPairRecordDiagPack
        simp only [rawArrowArity_rawOfCounterMachine, List.mem_flatMap, List.mem_range,
          mem_cond_nil, List.mem_singleton]
        refine ⟨k₁.1, k₁.2, k₂.1, k₂.2, ?_, rfl⟩
        simp [hcode]
      exact hnoPair j₁ j₂ k₁ k₂ false 0 0 (by simp) hD tup₁ tup₂ h1 h2 heq (by simp)
    · -- Condition 2a
      intro j₁ j₂ tup₁ tup₂ b₁ b₂ h1 h2 heq
      let bi₁ : ℕ := if b₁ then 1 else 0
      let bi₂ : ℕ := if b₂ then 1 else 0
      have hbi1_eq : (timeIdx M j₁ b₁).1 = bi₁ := by cases b₁ <;> rfl
      have hbi2_eq : (timeIdx M j₂ b₂).1 = bi₂ := by cases b₂ <;> rfl
      constructor
      · by_contra hst
        have hst' : rawTimeState (getRawArrow (rawOfCounterMachine M).2.2 j₁.1) bi₁ ≠
            rawTimeState (getRawArrow (rawOfCounterMachine M).2.2 j₂.1) bi₂ := by
          rw [rawTimeState_rawOfCounterMachine, rawTimeState_rawOfCounterMachine]
          exact Fin.val_ne_of_ne hst
        have hD : rawPairRecordDiag M.numRegs M.arrows.length j₁.1 (recArity M j₁) j₂.1 (recArity M j₂)
            (timeIdx M j₁ b₁).1 (timeIdx M j₂ b₂).1 false 0 0 ∈
            rawRule4Diagrams (rawOfCounterMachine M) := by
          rw [hmem4]
          refine ⟨j₁, j₂, Or.inr (Or.inl ?_)⟩
          unfold rawRule4_d42aS rawPairRecordDiagPack
          simp only [rawArrowArity_rawOfCounterMachine, List.mem_flatMap, List.mem_range,
            mem_cond_nil, List.mem_singleton]
          refine ⟨bi₁, by cases b₁ <;> simp [bi₁], bi₂, by cases b₂ <;> simp [bi₂], ?_, ?_⟩
          · simp [hst']
          · rw [hbi1_eq, hbi2_eq]
        exact hnoPair j₁ j₂ (timeIdx M j₁ b₁) (timeIdx M j₂ b₂) false 0 0 (by simp) hD tup₁ tup₂ h1 h2 heq (by simp)
      · intro r
        by_contra hreg
        have hD : rawPairRecordDiag M.numRegs M.arrows.length j₁.1 (recArity M j₁) j₂.1 (recArity M j₂)
            (timeIdx M j₁ b₁).1 (timeIdx M j₂ b₂).1 true
            (timeRegIdx M j₁ b₁ r).1 (timeRegIdx M j₂ b₂ r).1 ∈
            rawRule4Diagrams (rawOfCounterMachine M) := by
          rw [hmem4]
          refine ⟨j₁, j₂, Or.inr (Or.inr (Or.inl ?_))⟩
          unfold rawRule4_d42aR rawPairRecordDiagPack
          simp only [rawArrowArity_rawOfCounterMachine, List.mem_flatMap, List.mem_map, List.mem_range]
          refine ⟨bi₁, by cases b₁ <;> simp [bi₁], bi₂, by cases b₂ <;> simp [bi₂], r.1, r.2, ?_⟩
          rw [hbi1_eq, hbi2_eq, rawTimeRegIdx_rawOfCounterMachine, rawTimeRegIdx_rawOfCounterMachine]
        exact hnoPair j₁ j₂ (timeIdx M j₁ b₁) (timeIdx M j₂ b₂) true
          (timeRegIdx M j₁ b₁ r).1 (timeRegIdx M j₂ b₂ r).1
          (fun _ => ⟨(timeRegIdx M j₁ b₁ r).2, (timeRegIdx M j₂ b₂ r).2⟩) hD tup₁ tup₂ h1 h2 heq
          (fun _ => by simpa using hreg)
    · -- Condition 2b
      intro j₁ j₂ tup₁ tup₂ h1 h2 heq
      have hj : j₁ = j₂ := by
        by_contra hne
        have hne' : j₁.1 ≠ j₂.1 := Fin.val_ne_of_ne hne
        have hD : rawPairRecordDiag M.numRegs M.arrows.length j₁.1 (recArity M j₁) j₂.1 (recArity M j₂)
            (srcTimeIdx M j₁).1 (srcTimeIdx M j₂).1 false 0 0 ∈
            rawRule4Diagrams (rawOfCounterMachine M) := by
          rw [hmem4]
          refine ⟨j₁, j₂, Or.inr (Or.inr (Or.inr (Or.inl ?_)))⟩
          unfold rawRule4_d42bL rawPairRecordDiagPack
          simp [rawArrowArity_rawOfCounterMachine, hne', srcTimeIdx]
        exact hnoPair j₁ j₂ (srcTimeIdx M j₁) (srcTimeIdx M j₂) false 0 0 (by simp) hD tup₁ tup₂ h1 h2 heq (by simp)
      subst hj
      refine ⟨rfl, fun k => ?_⟩
      by_cases hk0 : k.1 = 0
      · have hk_eq : k = srcTimeIdx M j₁ := Fin.ext hk0
        rw [hk_eq]; exact heq
      · by_contra hne
        have hD : rawPairRecordDiag M.numRegs M.arrows.length j₁.1 (recArity M j₁) j₁.1 (recArity M j₁)
            (srcTimeIdx M j₁).1 (srcTimeIdx M j₁).1 true k.1 k.1 ∈
            rawRule4Diagrams (rawOfCounterMachine M) := by
          rw [hmem4]
          refine ⟨j₁, j₁, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))⟩
          unfold rawRule4_d42bT rawPairRecordDiagPack
          simp only [rawArrowArity_rawOfCounterMachine, beq_self_eq_true, Bool.cond_true,
            List.mem_flatMap, List.mem_range, mem_cond_nil, List.mem_singleton]
          exact ⟨k.1, k.2, by simp [hk0], rfl⟩
        exact hnoPair j₁ j₁ (srcTimeIdx M j₁) (srcTimeIdx M j₁) true k.1 k.1
          (fun _ => ⟨k.2, k.2⟩) hD tup₁ tup₂ h1 h2 heq (fun _ => by simpa using hne)
    · -- Condition 3
      intro r
      refine ⟨?_, ?_, ?_⟩
      · rintro x y₁ y₂ ⟨j₁, tup₁, s₁, t₁, h1, hs1, rfl, rfl⟩ ⟨j₂, tup₂, s₂, t₂, h2, hs2, hxeq, rfl⟩
        by_contra hyne
        have hraw1 := rawSucc_iff_succIndices M j₁ r
        have hraw2 := rawSucc_iff_succIndices M j₂ r
        have his1 := hraw1.1.mpr ⟨s₁, t₁, hs1⟩
        have his2 := hraw2.1.mpr ⟨s₂, t₂, hs2⟩
        rcases hraw1.2 s₁ t₁ hs1 with ⟨hs1_val, ht1_val⟩
        rcases hraw2.2 s₂ t₂ hs2 with ⟨hs2_val, ht2_val⟩
        have hD : rawPairRecordDiag M.numRegs M.arrows.length j₁.1 (recArity M j₁) j₂.1 (recArity M j₂)
            s₁.1 s₂.1 true t₁.1 t₂.1 ∈ rawRule4Diagrams (rawOfCounterMachine M) := by
          rw [hmem4]
          refine ⟨j₁, j₂, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_))))⟩
          unfold rawRule4_d43 rawPairRecordDiagPack
          simp only [rawArrowArity_rawOfCounterMachine, List.mem_flatMap, List.mem_range,
            List.mem_append, mem_cond_nil, List.mem_cons, List.not_mem_nil, or_false]
          refine ⟨r.1, r.2, Or.inl ⟨by simp [his1, his2], Or.inl ?_⟩⟩
          rw [hs1_val, hs2_val, ht1_val, ht2_val]
        exact hnoPair j₁ j₂ s₁ s₂ true t₁.1 t₂.1 (fun _ => ⟨t₁.2, t₂.2⟩) hD tup₁ tup₂ h1 h2 hxeq.symm
          (fun _ => by simpa using hyne)
      · rintro x₁ x₂ y ⟨j₁, tup₁, s₁, t₁, h1, hs1, rfl, rfl⟩ ⟨j₂, tup₂, s₂, t₂, h2, hs2, rfl, hyeq⟩
        by_contra hxne
        have hraw1 := rawSucc_iff_succIndices M j₁ r
        have hraw2 := rawSucc_iff_succIndices M j₂ r
        have his1 := hraw1.1.mpr ⟨s₁, t₁, hs1⟩
        have his2 := hraw2.1.mpr ⟨s₂, t₂, hs2⟩
        rcases hraw1.2 s₁ t₁ hs1 with ⟨hs1_val, ht1_val⟩
        rcases hraw2.2 s₂ t₂ hs2 with ⟨hs2_val, ht2_val⟩
        have hD : rawPairRecordDiag M.numRegs M.arrows.length j₁.1 (recArity M j₁) j₂.1 (recArity M j₂)
            t₁.1 t₂.1 true s₁.1 s₂.1 ∈ rawRule4Diagrams (rawOfCounterMachine M) := by
          rw [hmem4]
          refine ⟨j₁, j₂, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_))))⟩
          unfold rawRule4_d43 rawPairRecordDiagPack
          simp only [rawArrowArity_rawOfCounterMachine, List.mem_flatMap, List.mem_range,
            List.mem_append, mem_cond_nil, List.mem_cons, List.not_mem_nil, or_false]
          refine ⟨r.1, r.2, Or.inl ⟨by simp [his1, his2], Or.inr ?_⟩⟩
          rw [hs1_val, hs2_val, ht1_val, ht2_val]
        exact hnoPair j₁ j₂ t₁ t₂ true s₁.1 s₂.1 (fun _ => ⟨s₁.2, s₂.2⟩) hD tup₁ tup₂ h1 h2 hyeq.symm
          (fun _ => by simpa using hxne)
      · rintro x y ⟨j₁, tup₁, z₁, h1, hz1, rfl⟩ ⟨j₂, tup₂, s₂, t₂, h2, hs2, rfl, hyeq⟩
        have hraw1 := rawZero_iff_zeroIndex M j₁ r
        have hraw2 := rawSucc_iff_succIndices M j₂ r
        have his1 := hraw1.1.mpr ⟨z₁, hz1⟩
        have his2 := hraw2.1.mpr ⟨s₂, t₂, hs2⟩
        have hz1_val := hraw1.2 z₁ hz1
        rcases hraw2.2 s₂ t₂ hs2 with ⟨_, ht2_val⟩
        have hD : rawPairRecordDiag M.numRegs M.arrows.length j₁.1 (recArity M j₁) j₂.1 (recArity M j₂)
            z₁.1 t₂.1 false 0 0 ∈ rawRule4Diagrams (rawOfCounterMachine M) := by
          rw [hmem4]
          refine ⟨j₁, j₂, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_))))⟩
          unfold rawRule4_d43 rawPairRecordDiagPack
          simp only [rawArrowArity_rawOfCounterMachine, List.mem_flatMap, List.mem_range,
            List.mem_append, mem_cond_nil, List.mem_singleton]
          refine ⟨r.1, r.2, Or.inr ⟨by simp [his1, his2], ?_⟩⟩
          rw [hz1_val, ht2_val]
        exact hnoPair j₁ j₂ z₁ t₂ false 0 0 (by simp) hD tup₁ tup₂ h1 h2 hyeq.symm (by simp)
  · rintro ⟨hc1, hc2a, hc2b, hc3⟩ D hD hval hreal
    rw [hmem4] at hD
    rcases hD with ⟨j₁, j₂, hmem⟩
    rcases hmem with h41 | h42aS | h42aR | h42bL | h42bT | h43
    · unfold rawRule4_d41 rawPairRecordDiagPack at h41
      simp only [rawArrowArity_rawOfCounterMachine, List.mem_flatMap, List.mem_range,
        mem_cond_nil, List.mem_singleton] at h41
      rcases h41 with ⟨k₁, hk₁, k₂, hk₂, hne, rfl⟩
      rcases (realized_rawPairRecordDiag_nat_iff M G j₁ j₂ k₁ k₂ hk₁ hk₂ false 0 0 (by simp) hval).mp hreal with
        ⟨C₁, C₂, tup₁, tup₂, hr1, hr2, heq, _⟩
      have hfk := hc1 j₁ j₂ tup₁ tup₂ ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ ⟨C₁, hr1⟩ ⟨C₂, hr2⟩ heq
      have hcode := (rawFieldKindCode_eq_iff M j₁ j₂ ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩).mpr hfk
      simp [hcode] at hne
    · unfold rawRule4_d42aS rawPairRecordDiagPack at h42aS
      simp only [rawArrowArity_rawOfCounterMachine, List.mem_flatMap, List.mem_range,
        mem_cond_nil, List.mem_singleton] at h42aS
      rcases h42aS with ⟨bi₁, hbi₁, bi₂, hbi₂, hne, rfl⟩
      let b₁ : Bool := decide (bi₁ = 1)
      let b₂ : Bool := decide (bi₂ = 1)
      have hbi1_lt : bi₁ < recArity M j₁ := by have := two_le_recArity M j₁; omega
      have hbi2_lt : bi₂ < recArity M j₂ := by have := two_le_recArity M j₂; omega
      have hb1 : (⟨bi₁, hbi1_lt⟩ : Fin (recArity M j₁)) = timeIdx M j₁ b₁ := by
        have : bi₁ = 0 ∨ bi₁ = 1 := by omega
        rcases this with rfl | rfl <;> apply Fin.ext <;> simp [b₁, timeIdx, srcTimeIdx, dstTimeIdx]
      have hb2 : (⟨bi₂, hbi2_lt⟩ : Fin (recArity M j₂)) = timeIdx M j₂ b₂ := by
        have : bi₂ = 0 ∨ bi₂ = 1 := by omega
        rcases this with rfl | rfl <;> apply Fin.ext <;> simp [b₂, timeIdx, srcTimeIdx, dstTimeIdx]
      have hbi1_eq : (if b₁ then 1 else 0) = bi₁ := by
        have : bi₁ = 0 ∨ bi₁ = 1 := by omega
        rcases this with rfl | rfl <;> simp [b₁]
      have hbi2_eq : (if b₂ then 1 else 0) = bi₂ := by
        have : bi₂ = 0 ∨ bi₂ = 1 := by omega
        rcases this with rfl | rfl <;> simp [b₂]
      rcases (realized_rawPairRecordDiag_nat_iff M G j₁ j₂ bi₁ bi₂ hbi1_lt hbi2_lt
        false 0 0 (by simp) hval).mp hreal with ⟨C₁, C₂, tup₁, tup₂, hr1, hr2, heq, _⟩
      rw [hb1, hb2] at heq
      have hst := (hc2a j₁ j₂ tup₁ tup₂ b₁ b₂ ⟨C₁, hr1⟩ ⟨C₂, hr2⟩ heq).1
      rw [← hbi1_eq, ← hbi2_eq, rawTimeState_rawOfCounterMachine, rawTimeState_rawOfCounterMachine] at hne
      simp [hst] at hne
    · unfold rawRule4_d42aR rawPairRecordDiagPack at h42aR
      simp only [rawArrowArity_rawOfCounterMachine, List.mem_flatMap, List.mem_map, List.mem_range] at h42aR
      rcases h42aR with ⟨bi₁, hbi₁, bi₂, hbi₂, r, hr, rfl⟩
      let b₁ : Bool := decide (bi₁ = 1)
      let b₂ : Bool := decide (bi₂ = 1)
      have hbi1_lt : bi₁ < recArity M j₁ := by have := two_le_recArity M j₁; omega
      have hbi2_lt : bi₂ < recArity M j₂ := by have := two_le_recArity M j₂; omega
      have hb1 : (⟨bi₁, hbi1_lt⟩ : Fin (recArity M j₁)) = timeIdx M j₁ b₁ := by
        have : bi₁ = 0 ∨ bi₁ = 1 := by omega
        rcases this with rfl | rfl <;> apply Fin.ext <;> simp [b₁, timeIdx, srcTimeIdx, dstTimeIdx]
      have hb2 : (⟨bi₂, hbi2_lt⟩ : Fin (recArity M j₂)) = timeIdx M j₂ b₂ := by
        have : bi₂ = 0 ∨ bi₂ = 1 := by omega
        rcases this with rfl | rfl <;> apply Fin.ext <;> simp [b₂, timeIdx, srcTimeIdx, dstTimeIdx]
      have hbi1_eq : (if b₁ then 1 else 0) = bi₁ := by
        have : bi₁ = 0 ∨ bi₁ = 1 := by omega
        rcases this with rfl | rfl <;> simp [b₁]
      have hbi2_eq : (if b₂ then 1 else 0) = bi₂ := by
        have : bi₂ = 0 ∨ bi₂ = 1 := by omega
        rcases this with rfl | rfl <;> simp [b₂]
      have hr1_eq : rawTimeRegIdx M.numRegs (getRawArrow (rawOfCounterMachine M).2.2 j₁.1) bi₁ r =
          (timeRegIdx M j₁ b₁ ⟨r, hr⟩).1 := by
        rw [← hbi1_eq]; exact rawTimeRegIdx_rawOfCounterMachine M j₁ b₁ ⟨r, hr⟩
      have hr2_eq : rawTimeRegIdx M.numRegs (getRawArrow (rawOfCounterMachine M).2.2 j₂.1) bi₂ r =
          (timeRegIdx M j₂ b₂ ⟨r, hr⟩).1 := by
        rw [← hbi2_eq]; exact rawTimeRegIdx_rawOfCounterMachine M j₂ b₂ ⟨r, hr⟩
      have hr1_lt : rawTimeRegIdx M.numRegs (getRawArrow (rawOfCounterMachine M).2.2 j₁.1) bi₁ r <
          recArity M j₁ := hr1_eq ▸ (timeRegIdx M j₁ b₁ ⟨r, hr⟩).2
      have hr2_lt : rawTimeRegIdx M.numRegs (getRawArrow (rawOfCounterMachine M).2.2 j₂.1) bi₂ r <
          recArity M j₂ := hr2_eq ▸ (timeRegIdx M j₂ b₂ ⟨r, hr⟩).2
      rcases (realized_rawPairRecordDiag_nat_iff M G j₁ j₂ bi₁ bi₂ hbi1_lt hbi2_lt
        true _ _ (fun _ => ⟨hr1_lt, hr2_lt⟩) hval).mp hreal with
        ⟨C₁, C₂, tup₁, tup₂, hr1, hr2, heq, hne⟩
      rw [hb1, hb2] at heq
      have hreq := (hc2a j₁ j₂ tup₁ tup₂ b₁ b₂ ⟨C₁, hr1⟩ ⟨C₂, hr2⟩ heq).2 ⟨r, hr⟩
      have h1f : (⟨rawTimeRegIdx M.numRegs (getRawArrow (rawOfCounterMachine M).2.2 j₁.1) bi₁ r, hr1_lt⟩ :
          Fin (recArity M j₁)) = timeRegIdx M j₁ b₁ ⟨r, hr⟩ := Fin.ext hr1_eq
      have h2f : (⟨rawTimeRegIdx M.numRegs (getRawArrow (rawOfCounterMachine M).2.2 j₂.1) bi₂ r, hr2_lt⟩ :
          Fin (recArity M j₂)) = timeRegIdx M j₂ b₂ ⟨r, hr⟩ := Fin.ext hr2_eq
      have hne' := hne rfl
      rw [h1f, h2f] at hne'
      exact hne' hreq
    · unfold rawRule4_d42bL rawPairRecordDiagPack at h42bL
      simp only [rawArrowArity_rawOfCounterMachine, mem_cond_nil, List.mem_singleton] at h42bL
      rcases h42bL with ⟨hne, rfl⟩
      have h01 : 0 < recArity M j₁ := by have := two_le_recArity M j₁; omega
      have h02 : 0 < recArity M j₂ := by have := two_le_recArity M j₂; omega
      rcases (realized_rawPairRecordDiag_nat_iff M G j₁ j₂ 0 0 h01 h02
        false 0 0 (by simp) hval).mp hreal with ⟨C₁, C₂, tup₁, tup₂, hr1, hr2, heq, _⟩
      rcases hc2b j₁ j₂ tup₁ tup₂ ⟨C₁, hr1⟩ ⟨C₂, hr2⟩ heq with ⟨hj, _⟩
      simp [hj] at hne
    · unfold rawRule4_d42bT rawPairRecordDiagPack at h42bT
      simp only [rawArrowArity_rawOfCounterMachine, mem_cond_nil, List.mem_flatMap, List.mem_range,
        List.mem_singleton] at h42bT
      rcases h42bT with ⟨hj_eq, k, hk, _, rfl⟩
      have hj : j₁ = j₂ := Fin.ext (by simpa using hj_eq)
      subst hj
      have h01 : 0 < recArity M j₁ := by have := two_le_recArity M j₁; omega
      rcases (realized_rawPairRecordDiag_nat_iff M G j₁ j₁ 0 0 h01 h01
        true k k (fun _ => ⟨hk, hk⟩) hval).mp hreal with ⟨C₁, C₂, tup₁, tup₂, hr1, hr2, heq, hne⟩
      rcases hc2b j₁ j₁ tup₁ tup₂ ⟨C₁, hr1⟩ ⟨C₂, hr2⟩ heq with ⟨_, hall⟩
      exact hne rfl (by simpa using hall ⟨k, hk⟩)
    · unfold rawRule4_d43 rawPairRecordDiagPack at h43
      simp only [rawArrowArity_rawOfCounterMachine, List.mem_flatMap, List.mem_range,
        List.mem_append, mem_cond_nil, List.mem_cons, List.not_mem_nil, or_false] at h43
      rcases h43 with ⟨r, hr, h3ab | h3c⟩
      · rcases h3ab with ⟨hc, rfl | rfl⟩
        · simp only [Bool.and_eq_true] at hc
          have hraw1 := rawSucc_iff_succIndices M j₁ ⟨r, hr⟩
          have hraw2 := rawSucc_iff_succIndices M j₂ ⟨r, hr⟩
          rcases hraw1.1.mp (by simp [hc.1]) with ⟨s₁, t₁, hs1⟩
          rcases hraw2.1.mp (by simp [hc.2]) with ⟨s₂, t₂, hs2⟩
          rcases hraw1.2 s₁ t₁ hs1 with ⟨hs1_val, ht1_val⟩
          rcases hraw2.2 s₂ t₂ hs2 with ⟨hs2_val, ht2_val⟩
          have hs1_lt : (if (getRawArrow (rawOfCounterMachine M).2.2 j₁.1).2.2.1 == 0 then 2 + r else M.numRegs + 2) <
              recArity M j₁ := hs1_val ▸ s₁.2
          have hs2_lt : (if (getRawArrow (rawOfCounterMachine M).2.2 j₂.1).2.2.1 == 0 then 2 + r else M.numRegs + 2) <
              recArity M j₂ := hs2_val ▸ s₂.2
          have ht1_lt : (if (getRawArrow (rawOfCounterMachine M).2.2 j₁.1).2.2.1 == 0 then M.numRegs + 2 else 2 + r) <
              recArity M j₁ := ht1_val ▸ t₁.2
          have ht2_lt : (if (getRawArrow (rawOfCounterMachine M).2.2 j₂.1).2.2.1 == 0 then M.numRegs + 2 else 2 + r) <
              recArity M j₂ := ht2_val ▸ t₂.2
          rcases (realized_rawPairRecordDiag_nat_iff M G j₁ j₂ _ _ hs1_lt hs2_lt true _ _
            (fun _ => ⟨ht1_lt, ht2_lt⟩) hval).mp hreal with ⟨C₁, C₂, tup₁, tup₂, hr1, hr2, heq, hne⟩
          have hs1f : (⟨_, hs1_lt⟩ : Fin (recArity M j₁)) = s₁ := Fin.ext hs1_val.symm
          have hs2f : (⟨_, hs2_lt⟩ : Fin (recArity M j₂)) = s₂ := Fin.ext hs2_val.symm
          have ht1f : (⟨_, ht1_lt⟩ : Fin (recArity M j₁)) = t₁ := Fin.ext ht1_val.symm
          have ht2f : (⟨_, ht2_lt⟩ : Fin (recArity M j₂)) = t₂ := Fin.ext ht2_val.symm
          rw [hs1f, hs2f] at heq
          have hy := (hc3 ⟨r, hr⟩).1 (tup₁ s₁) (tup₁ t₁) (tup₂ t₂)
            ⟨j₁, tup₁, s₁, t₁, ⟨C₁, hr1⟩, hs1, rfl, rfl⟩
            ⟨j₂, tup₂, s₂, t₂, ⟨C₂, hr2⟩, hs2, heq.symm, rfl⟩
          have hne' := hne rfl
          rw [ht1f, ht2f] at hne'
          exact hne' hy
        · simp only [Bool.and_eq_true] at hc
          have hraw1 := rawSucc_iff_succIndices M j₁ ⟨r, hr⟩
          have hraw2 := rawSucc_iff_succIndices M j₂ ⟨r, hr⟩
          rcases hraw1.1.mp (by simp [hc.1]) with ⟨s₁, t₁, hs1⟩
          rcases hraw2.1.mp (by simp [hc.2]) with ⟨s₂, t₂, hs2⟩
          rcases hraw1.2 s₁ t₁ hs1 with ⟨hs1_val, ht1_val⟩
          rcases hraw2.2 s₂ t₂ hs2 with ⟨hs2_val, ht2_val⟩
          have hs1_lt : (if (getRawArrow (rawOfCounterMachine M).2.2 j₁.1).2.2.1 == 0 then 2 + r else M.numRegs + 2) <
              recArity M j₁ := hs1_val ▸ s₁.2
          have hs2_lt : (if (getRawArrow (rawOfCounterMachine M).2.2 j₂.1).2.2.1 == 0 then 2 + r else M.numRegs + 2) <
              recArity M j₂ := hs2_val ▸ s₂.2
          have ht1_lt : (if (getRawArrow (rawOfCounterMachine M).2.2 j₁.1).2.2.1 == 0 then M.numRegs + 2 else 2 + r) <
              recArity M j₁ := ht1_val ▸ t₁.2
          have ht2_lt : (if (getRawArrow (rawOfCounterMachine M).2.2 j₂.1).2.2.1 == 0 then M.numRegs + 2 else 2 + r) <
              recArity M j₂ := ht2_val ▸ t₂.2
          rcases (realized_rawPairRecordDiag_nat_iff M G j₁ j₂ _ _ ht1_lt ht2_lt true _ _
            (fun _ => ⟨hs1_lt, hs2_lt⟩) hval).mp hreal with ⟨C₁, C₂, tup₁, tup₂, hr1, hr2, heq, hne⟩
          have hs1f : (⟨_, hs1_lt⟩ : Fin (recArity M j₁)) = s₁ := Fin.ext hs1_val.symm
          have hs2f : (⟨_, hs2_lt⟩ : Fin (recArity M j₂)) = s₂ := Fin.ext hs2_val.symm
          have ht1f : (⟨_, ht1_lt⟩ : Fin (recArity M j₁)) = t₁ := Fin.ext ht1_val.symm
          have ht2f : (⟨_, ht2_lt⟩ : Fin (recArity M j₂)) = t₂ := Fin.ext ht2_val.symm
          rw [ht1f, ht2f] at heq
          have hx := (hc3 ⟨r, hr⟩).2.1 (tup₁ s₁) (tup₂ s₂) (tup₁ t₁)
            ⟨j₁, tup₁, s₁, t₁, ⟨C₁, hr1⟩, hs1, rfl, rfl⟩
            ⟨j₂, tup₂, s₂, t₂, ⟨C₂, hr2⟩, hs2, rfl, heq.symm⟩
          have hne' := hne rfl
          rw [hs1f, hs2f] at hne'
          exact hne' hx
      · rcases h3c with ⟨hc, rfl⟩
        simp only [Bool.and_eq_true] at hc
        have hraw1 := rawZero_iff_zeroIndex M j₁ ⟨r, hr⟩
        have hraw2 := rawSucc_iff_succIndices M j₂ ⟨r, hr⟩
        rcases hraw1.1.mp (by simp [hc.1]) with ⟨z₁, hz1⟩
        rcases hraw2.1.mp (by simp [hc.2]) with ⟨s₂, t₂, hs2⟩
        have hz1_val := hraw1.2 z₁ hz1
        rcases hraw2.2 s₂ t₂ hs2 with ⟨_, ht2_val⟩
        have hz1_lt : 2 + r < recArity M j₁ := hz1_val ▸ z₁.2
        have ht2_lt : (if (getRawArrow (rawOfCounterMachine M).2.2 j₂.1).2.2.1 == 0 then M.numRegs + 2 else 2 + r) <
            recArity M j₂ := ht2_val ▸ t₂.2
        rcases (realized_rawPairRecordDiag_nat_iff M G j₁ j₂ _ _ hz1_lt ht2_lt false 0 0 (by simp) hval).mp hreal with
          ⟨C₁, C₂, tup₁, tup₂, hr1, hr2, heq, _⟩
        have hz1f : (⟨2 + r, hz1_lt⟩ : Fin (recArity M j₁)) = z₁ := Fin.ext hz1_val.symm
        have ht2f : (⟨_, ht2_lt⟩ : Fin (recArity M j₂)) = t₂ := Fin.ext ht2_val.symm
        rw [hz1f, ht2f] at heq
        exact (hc3 ⟨r, hr⟩).2.2 (tup₂ s₂) (tup₁ z₁)
          ⟨j₁, tup₁, z₁, ⟨C₁, hr1⟩, hz1, rfl⟩
          ⟨j₂, tup₂, s₂, t₂, ⟨C₂, hr2⟩, hs2, rfl, heq.symm⟩

/-- **Lemma 5.1 (Part 1)**: A graph `G` avoids the finite connected forbidden set `encodeMachine M`
if and only if `G` satisfies Rules 1–4. -/
theorem avoidsFin_encodeMachine_iff (M : CounterMachine) {V : Type*} (G : SimpleGraph V) :
    AvoidsFin (encodeMachine M) G ↔ SatisfiesRules M G := by
  rw [avoidsFin_encodeMachine_iff_not_realized]
  set N := outEdgeBound M
  set m := cliqueSize M
  have hN : 160 ≤ N := outEdgeBound_ge M
  have hm : N + 2 = m := rfl
  have hR : (rawOfCounterMachine M).2.1 = M.numRegs := rfl
  have hlen : (rawOfCounterMachine M).2.2.length = M.arrows.length := by simp [rawOfCounterMachine]
  have hsplit : (∀ D ∈ rawMachineDiagrams (rawOfCounterMachine M),
        ∀ hval : PosDiagram.RawValid D, ¬ (PosDiagram.ofRaw D hval).Realized G) ↔
      (∀ hval, ¬ (PosDiagram.ofRaw (rawDiag1a m) hval).Realized G) ∧
      (∀ hval, ¬ (PosDiagram.ofRaw (rawDiag1b m) hval).Realized G) ∧
      (∀ hval, ¬ (PosDiagram.ofRaw (rawDiag2a m) hval).Realized G) ∧
      (∀ hval, ¬ (PosDiagram.ofRaw (rawDiag2b m N) hval).Realized G) ∧
      (∀ hval, ¬ (PosDiagram.ofRaw (rawDiag3a m) hval).Realized G) ∧
      (∀ hval, ¬ (PosDiagram.ofRaw (rawDiag3b m) hval).Realized G) ∧
      (∀ D ∈ rawRule4Diagrams (rawOfCounterMachine M),
        ∀ hval : PosDiagram.RawValid D, ¬ (PosDiagram.ofRaw D hval).Realized G) := by
    unfold rawMachineDiagrams
    simp only [hR, hlen, rawOutEdgeBound_eq M, rawCliqueSize_eq M,
      List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · intro h
      refine ⟨fun hval => h _ (Or.inl (Or.inl rfl)) hval,
        fun hval => h _ (Or.inl (Or.inr (Or.inl rfl))) hval,
        fun hval => h _ (Or.inl (Or.inr (Or.inr (Or.inl rfl)))) hval,
        fun hval => h _ (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) hval,
        fun hval => h _ (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) hval,
        fun hval => h _ (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))) hval,
        fun D hD hval => h D (Or.inr hD) hval⟩
    · rintro ⟨h1a, h1b, h2a, h2b, h3a, h3b, h4⟩ D hD hval
      rcases hD with (rfl | rfl | rfl | rfl | rfl | rfl) | hD4
      · exact h1a hval
      · exact h1b hval
      · exact h2a hval
      · exact h2b hval
      · exact h3a hval
      · exact h3b hval
      · exact h4 D hD4 hval
  rw [hsplit, avoidsRule4_iff_compatible]
  unfold SatisfiesRules
  have hv1a := (rawDiag1a_valid_connected (m := m) (by omega)).choose
  have hv1b := (rawDiag1b_valid_connected (m := m) (by omega)).choose
  have hv2a := (rawDiag2a_valid_connected (m := m) (by omega)).choose
  have hv2b := (rawDiag2b_valid_connected (m := m) (N := N) hm (by omega)).choose
  have hv3a := (rawDiag3a_valid_connected (m := m) (by omega)).choose
  have hv3b := (rawDiag3b_valid_connected (m := m) (by omega)).choose
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ Iff.rfl)))))
  · constructor
    · intro h C₁ C₂ hC1 hC2 hne
      by_contra hnd
      exact h hv1a ((realized_rawDiag1a_iff G (by omega) hv1a).mpr ⟨C₁, C₂, hC1, hC2, hne, hnd⟩)
    · intro h hval hreal
      rcases (realized_rawDiag1a_iff G (by omega) hval).mp hreal with ⟨C₁, C₂, hC1, hC2, hne, hnd⟩
      exact hnd (h C₁ C₂ hC1 hC2 hne)
  · constructor
    · intro h C₁ C₂ hC1 hC2 hdisj x hx y hy hadj
      exact h hv1b ((realized_rawDiag1b_iff G (by omega) hv1b).mpr ⟨C₁, C₂, hC1, hC2, hdisj, x, hx, y, hy, hadj⟩)
    · intro h hval hreal
      rcases (realized_rawDiag1b_iff G (by omega) hval).mp hreal with ⟨C₁, C₂, hC1, hC2, hdisj, x, hx, y, hy, hadj⟩
      exact h C₁ C₂ hC1 hC2 hdisj x hx y hy hadj
  · constructor
    · intro h C hC c hc z₁ z₂ hz1 hz2 ha1 ha2
      by_contra hne
      exact h hv2a ((realized_rawDiag2a_iff G (by omega) hv2a).mpr ⟨C, hC, c, hc, z₁, z₂, hz1, hz2, ha1, ha2, hne⟩)
    · intro h hval hreal
      rcases (realized_rawDiag2a_iff G (by omega) hval).mp hreal with ⟨C, hC, c, hc, z₁, z₂, hz1, hz2, ha1, ha2, hne⟩
      exact hne (h C hC c hc z₁ z₂ hz1 hz2 ha1 ha2)
  · constructor
    · intro h C hC S hSC hSext
      by_contra hgt
      exact h hv2b ((realized_rawDiag2b_iff G hm hv2b).mpr ⟨C, hC, S, hSC, hSext, Nat.lt_of_not_ge hgt⟩)
    · intro h hval hreal
      rcases (realized_rawDiag2b_iff G hm hval).mp hreal with ⟨C, hC, S, hSC, hSext, hgt⟩
      exact absurd (h C hC S hSC hSext) (not_le_of_gt hgt)
  · constructor
    · intro h z₁ z₂ hz1 hz2 hadj
      exact h hv3a ((realized_rawDiag3a_iff M G hv3a).mpr ⟨z₁, z₂, hz1, hz2, hadj⟩)
    · intro h hval hreal
      rcases (realized_rawDiag3a_iff M G hval).mp hreal with ⟨z₁, z₂, hz1, hz2, hadj⟩
      exact h z₁ z₂ hz1 hz2 hadj
  · constructor
    · intro h w z₁ z₂ hz1 hz2 hw1 hw2
      by_contra hne
      exact h hv3b ((realized_rawDiag3b_iff M G hv3b).mpr ⟨w, z₁, z₂, hz1, hz2, hw1, hw2, hne⟩)
    · intro h hval hreal
      rcases (realized_rawDiag3b_iff M G hval).mp hreal with ⟨w, z₁, z₂, hz1, hz2, hw1, hw2, hne⟩
      exact hne (h w z₁ z₂ hz1 hz2 hw1 hw2)

/-- **Lemma 5.1 (Part 2)**: Whenever `G` satisfies Rules 1–4, its read-out record system is
compatible with `M`. -/
theorem compatible_readRecordSystem (M : CounterMachine) {V : Type*} {G : SimpleGraph V}
    (h : SatisfiesRules M G) : Compatible M (readRecordSystem M G) :=
  h.2.2.2.2.2.2

/-- **Lemma 5.1 (Part 3)**: Any injective graph homomorphism (`SimpleGraph.Copy G H`) induces a
record-preserving injection between the read-out record systems. -/
def recordEmbOfCopy (M : CounterMachine) {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G.Copy H) : RecordEmb M (readRecordSystem M G) (readRecordSystem M H) where
  toEmbedding := ⟨f.toHom, f.injective'⟩
  map_rec := by
    rintro j tup ⟨C, hC, ht_inj, ht_out, emb, hemb_mem, hemb_adj⟩
    let fEmb : V ↪ W := ⟨f.toHom, f.injective'⟩
    refine ⟨C.map fEmb, ?_, f.injective'.comp ht_inj, ?_, emb.trans fEmb, ?_, ?_⟩
    · refine ⟨?_, by rw [Finset.card_map, hC.card_eq]⟩
      intro x hx y hy hxy
      rcases Finset.mem_map.mp hx with ⟨u, hu, rfl⟩
      rcases Finset.mem_map.mp hy with ⟨v, hv, rfl⟩
      exact f.toHom.map_rel' (hC.1 hu hv fun h => hxy (congrArg fEmb h))
    · intro k hmem
      rcases Finset.mem_map.mp hmem with ⟨c, hc, hce⟩
      exact ht_out k (f.injective' hce ▸ hc)
    · intro t
      exact Finset.mem_map.mpr ⟨emb t, hemb_mem t, rfl⟩
    · intro k t hlo hhi
      exact f.toHom.map_rel' (hemb_adj k t hlo hhi)

/-- Under Rules 1a and 1b, no endpoint vertex lies in any `m`-clique. -/
lemma isEndpoint_not_mem_clique {M : CounterMachine} {V : Type*} {G : SimpleGraph V}
    (h : SatisfiesRules M G) {C : Finset V} (hC : G.IsNClique (cliqueSize M) C)
    {z : V} (hz : IsEndpoint M G z) : z ∉ C := by
  intro hzC
  rcases hz with ⟨C', hC', hzC', c', hc', hadj⟩
  have hne : C ≠ C' := fun heq => hzC' (heq ▸ hzC)
  have hdisj : Disjoint C C' := h.1 C C' hC hC' hne
  exact h.2.1 C C' hC hC' hdisj z hzC c' hc' hadj.symm

/-- Constructive criterion for `CliqueReads`: under Rule 2a, if `C` is an `m`-clique and an
injective tuple `tup` outside `C` has at least `weight M j k` neighbors in `C` at each position `k`,
then `CliqueReads M G C j tup`. -/
lemma cliqueReads_of_card {M : CounterMachine} {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {C : Finset V}
    (h2a : ∀ c ∈ C, ∀ z₁ z₂, z₁ ∉ C → z₂ ∉ C → G.Adj c z₁ → G.Adj c z₂ → z₁ = z₂)
    (hC : G.IsNClique (cliqueSize M) C)
    (j : Fin M.arrows.length) (tup : Fin (recArity M j) → V)
    (ht_inj : Function.Injective tup) (ht_out : ∀ k, tup k ∉ C)
    (hcard : ∀ k : Fin (recArity M j),
      ∃ S : Finset V, S ⊆ C ∧ S.card = weight M j k ∧ ∀ c ∈ S, G.Adj c (tup k)) :
    CliqueReads M G C j tup := by
  choose S hSC hScard hSadj using hcard
  have hSdisj : ∀ k₁ k₂ : Fin (recArity M j), k₁ ≠ k₂ → Disjoint (S k₁) (S k₂) := by
    intro k₁ k₂ hne
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    have heq := h2a c (hSC k₁ hc1) (tup k₁) (tup k₂) (ht_out k₁) (ht_out k₂) (hSadj k₁ c hc1) (hSadj k₂ c hc2)
    exact hne (ht_inj heq)
  let eqS : ∀ k : Fin (recArity M j), Fin (weight M j k) ≃ S k :=
    fun k => Fintype.equivOfCardEq (by simp [hScard k])
  have hpref_succ : ∀ k : Fin (recArity M j),
      rawWeightPrefix M.numRegs M.arrows.length (recArity M j) j.1 (k.1 + 1) =
        rawWeightPrefix M.numRegs M.arrows.length (recArity M j) j.1 k.1 + weight M j k :=
    fun k => rawWeightPrefix_succ M.numRegs M.arrows.length (recArity M j) j.1 k.1
      (two_le_recArity M j) (recArity_le M j) j.2 k.2
  have hpref_mono : ∀ a b : ℕ, a ≤ b → b ≤ recArity M j →
      rawWeightPrefix M.numRegs M.arrows.length (recArity M j) j.1 a ≤
        rawWeightPrefix M.numRegs M.arrows.length (recArity M j) j.1 b := by
    intro a b hab hb
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction d with
    | zero => simp
    | succ d ih =>
      have h1 := ih (by omega) (by omega)
      have h2 := rawWeightPrefix_succ M.numRegs M.arrows.length (recArity M j) j.1 (a + d)
        (two_le_recArity M j) (recArity_le M j) j.2 (by omega)
      rw [← Nat.add_assoc]
      omega
  have hex_k : ∀ t : Fin (outEdgeBound M),
      ∃ k : Fin (recArity M j),
        rawWeightPrefix M.numRegs M.arrows.length (recArity M j) j.1 k.1 ≤ t.1 ∧
        t.1 < rawWeightPrefix M.numRegs M.arrows.length (recArity M j) j.1 (k.1 + 1) := by
    intro t
    have ht_lt : t.1 < rawWeightPrefix M.numRegs M.arrows.length (recArity M j) j.1 (recArity M j) := by
      rw [rawWeightPrefix_full M.numRegs M.arrows.length (recArity M j) j.1 (two_le_recArity M j),
        rawOutEdgeBound_eq M]
      exact t.2
    have h0 : rawWeightPrefix M.numRegs M.arrows.length (recArity M j) j.1 0 = 0 := by
      unfold rawWeightPrefix
      have := two_le_recArity M j
      simp
    have hfind : ∀ n ≤ recArity M j,
        t.1 < rawWeightPrefix M.numRegs M.arrows.length (recArity M j) j.1 n →
        ∃ k : Fin (recArity M j), k.1 < n ∧
          rawWeightPrefix M.numRegs M.arrows.length (recArity M j) j.1 k.1 ≤ t.1 ∧
          t.1 < rawWeightPrefix M.numRegs M.arrows.length (recArity M j) j.1 (k.1 + 1) := by
      intro n
      induction n with
      | zero => intro _ ht0; omega
      | succ n ih =>
        intro hle ht1
        by_cases hlt : t.1 < rawWeightPrefix M.numRegs M.arrows.length (recArity M j) j.1 n
        · rcases ih (by omega) hlt with ⟨k, hk1, hk2, hk3⟩
          exact ⟨k, by omega, hk2, hk3⟩
        · exact ⟨⟨n, by omega⟩, by dsimp; omega, Nat.le_of_not_lt hlt, ht1⟩
    rcases hfind (recArity M j) le_rfl ht_lt with ⟨k, _, hk1, hk2⟩
    exact ⟨k, hk1, hk2⟩
  choose kOf hk_lo hk_hi using hex_k
  have hkOf_eq : ∀ (k : Fin (recArity M j)) (t : Fin (outEdgeBound M)),
      rawWeightPrefix M.numRegs M.arrows.length (recArity M j) j.1 k.1 ≤ t.1 →
      t.1 < rawWeightPrefix M.numRegs M.arrows.length (recArity M j) j.1 (k.1 + 1) →
      kOf t = k := by
    intro k t hlo hhi
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have := hpref_mono ((kOf t).1 + 1) k.1 (by omega) (le_of_lt k.2)
      have := hk_hi t; omega
    · have := hpref_mono (k.1 + 1) (kOf t).1 (by omega) (le_of_lt (kOf t).2)
      have := hk_lo t; omega
  let embFun : Fin (outEdgeBound M) → V := fun t =>
    (eqS (kOf t) ⟨t.1 - rawWeightPrefix M.numRegs M.arrows.length (recArity M j) j.1 (kOf t).1,
      by have := hk_lo t; have := hk_hi t; have := hpref_succ (kOf t); omega⟩).1
  have hemb_inj : Function.Injective embFun := by
    intro t₁ t₂ heq
    have hk_eq : kOf t₁ = kOf t₂ := by
      by_contra hne
      have h1 : embFun t₁ ∈ S (kOf t₁) := (eqS (kOf t₁) _).2
      have h2 : embFun t₂ ∈ S (kOf t₂) := (eqS (kOf t₂) _).2
      exact Finset.disjoint_left.mp (hSdisj _ _ hne) h1 (heq ▸ h2)
    have hidx : t₁.1 - rawWeightPrefix M.numRegs M.arrows.length (recArity M j) j.1 (kOf t₁).1 =
        t₂.1 - rawWeightPrefix M.numRegs M.arrows.length (recArity M j) j.1 (kOf t₂).1 := by
      dsimp only [embFun] at heq
      generalize_proofs hp1 hp2 at heq
      have hcast : ∀ (k₁ k₂ : Fin (recArity M j)) (hk : k₁ = k₂)
          (i₁ : Fin (weight M j k₁)) (i₂ : Fin (weight M j k₂)),
          (eqS k₁ i₁).1 = (eqS k₂ i₂).1 → i₁.1 = i₂.1 := by
        rintro k₁ _ rfl i₁ i₂ h
        exact congrArg Fin.val ((eqS k₁).injective (Subtype.ext h))
      exact hcast (kOf t₁) (kOf t₂) hk_eq _ _ heq
    have hlo1 := hk_lo t₁
    have hlo2 := hk_lo t₂
    rw [hk_eq] at hlo1 hidx
    exact Fin.ext (by omega)
  refine ⟨hC, ht_inj, ht_out, ⟨embFun, hemb_inj⟩, ?_, ?_⟩
  · intro t
    exact hSC (kOf t) (eqS (kOf t) _).2
  · intro k t hlo hhi
    have hk := hkOf_eq k t hlo hhi
    have hmem : embFun t ∈ S (kOf t) := (eqS (kOf t) _).2
    rw [hk] at hmem
    exact hSadj k (embFun t) hmem

end Lemma51

/-! ### Section 5.2.1: Universal Colored Graph `W` (No `K_m`, No Monochromatic `some z` `K_{m-1}`) -/

section UniversalColoredW

/-- Stratified pool of all `W`-vertices of stage `< n`, defined by plain structural recursion. -/
def WPool (Z : Type) : ℕ → Type
  | 0 => PEmpty
  | n + 1 => WPool Z n ⊕ (List (WPool Z n) × Option Z)

/-- Raw vertices of `W`, stratified by natural-number stage `n` with neighbors in `WPool Z n`. -/
abbrev RawW (Z : Type) : Type := Σ n : ℕ, List (WPool Z n) × Option Z

private lemma countable_WPool (Z : Type) [Countable Z] : ∀ n : ℕ, Countable (WPool Z n) := by
  intro n
  induction n with
  | zero =>
    change Countable PEmpty
    infer_instance
  | succ n ih =>
    change Countable (WPool Z n ⊕ (List (WPool Z n) × Option Z))
    infer_instance

instance instCountableRawW (Z : Type) [Countable Z] : Countable (RawW Z) := by
  have : ∀ n : ℕ, Countable (WPool Z n) := countable_WPool Z
  infer_instance

/-- Forget the stage bound on a pooled vertex to recover its `RawW Z` representation. -/
def WPool.toRaw {Z : Type} : ∀ {n : ℕ}, WPool Z n → RawW Z
  | 0, e => PEmpty.elim e
  | _ + 1, Sum.inl p => p.toRaw
  | n + 1, Sum.inr v => ⟨n, v⟩

private lemma WPool.toRaw_stage_lt {Z : Type} : ∀ {n : ℕ} (p : WPool Z n), p.toRaw.1 < n
  | 0, e => PEmpty.elim e
  | _ + 1, Sum.inl p => Nat.lt_succ_of_lt p.toRaw_stage_lt
  | n + 1, Sum.inr _ => Nat.lt_succ_self n

/-- Embed any `RawW Z` vertex of stage `< m` into `WPool Z m`. -/
def RawW.toPool {Z : Type} (x : RawW Z) : ∀ (m : ℕ), x.1 < m → WPool Z m
  | 0, h => absurd h (Nat.not_lt_zero _)
  | m + 1, h =>
    if heq : x.1 = m then Sum.inr (heq ▸ x.2)
    else Sum.inl (x.toPool m (by omega))

private lemma RawW.toRaw_toPool {Z : Type} (x : RawW Z) :
    ∀ (m : ℕ) (h : x.1 < m), (x.toPool m h).toRaw = x
  | 0, h => absurd h (Nat.not_lt_zero _)
  | m + 1, h => by
    by_cases heq : x.1 = m
    · simp only [RawW.toPool, heq, ↓reduceDIte]
      rcases x with ⟨k, v⟩
      dsimp only at heq
      subst heq
      rfl
    · simp only [RawW.toPool, heq, ↓reduceDIte]
      exact x.toRaw_toPool m (by omega)

/-- Lower-stage neighbors stored in a raw `W`-vertex. -/
def RawW.adjList {Z : Type} (x : RawW Z) : List (RawW Z) :=
  x.2.1.map WPool.toRaw

/-- Color `Option Z` of a raw `W`-vertex. -/
def RawW.col {Z : Type} (x : RawW Z) : Option Z :=
  x.2.2

/-- Symmetric loopless graph on `RawW Z`: two vertices are adjacent iff the smaller-stage one
appears in the larger-stage one's neighbor list. -/
def rawWGraph (Z : Type) : SimpleGraph (RawW Z) where
  Adj u v := (u.1 < v.1 ∧ u ∈ v.adjList) ∨ (v.1 < u.1 ∧ v ∈ u.adjList)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact Nat.lt_irrefl _ h⟩

/-- Local validity condition on a raw `W`-vertex: its lower-stage neighborhood contains neither a
`K_{m-1}` nor (when colored `some z`) a monochromatic `some z` `K_{m-2}`. -/
def rawWGood (m : ℕ) {Z : Type} (x : RawW Z) : Prop :=
  (¬ ∃ K : Finset (RawW Z), (∀ u ∈ K, u ∈ x.adjList) ∧ (rawWGraph Z).IsNClique (m - 1) K) ∧
  (∀ z : Z, x.col = some z →
    ¬ ∃ K : Finset (RawW Z), (∀ u ∈ K, u ∈ x.adjList) ∧
      (rawWGraph Z).IsNClique (m - 2) K ∧ ∀ u ∈ K, u.col = some z)

/-- Vertex type of the universal colored graph `W(m, Z)`. -/
abbrev WVert (m : ℕ) (Z : Type) : Type := { x : RawW Z // rawWGood m x }

/-- The universal colored graph `W(m, Z)`. -/
def WGraph (m : ℕ) (Z : Type) : SimpleGraph (WVert m Z) :=
  (rawWGraph Z).induce { x : RawW Z | rawWGood m x }

/-- Color `Option Z` of a vertex of `W(m, Z)`. -/
def WCol {m : ℕ} {Z : Type} (x : WVert m Z) : Option Z := x.1.col

/-- `W(m, Z)` has no `m`-clique (for `m ≥ 3`). -/
lemma WGraph_no_clique {m : ℕ} (hm : 3 ≤ m) (Z : Type) (K : Finset (WVert m Z)) :
    ¬ (WGraph m Z).IsNClique m K := by
  classical
  intro hK
  have hne : K.Nonempty := Finset.card_pos.mp (by rw [hK.card_eq]; omega)
  obtain ⟨xmax, hxmax_mem, hxmax_max⟩ := K.exists_max_image (fun x : WVert m Z => x.1.1) hne
  let K' : Finset (RawW Z) := (K.erase xmax).map (Function.Embedding.subtype _)
  have hK'card : K'.card = m - 1 := by
    dsimp only [K']
    rw [Finset.card_map, Finset.card_erase_of_mem hxmax_mem, hK.card_eq]
  have hK'adj : ∀ u ∈ K', u ∈ xmax.1.adjList := by
    intro u hu
    rcases Finset.mem_map.mp hu with ⟨x, hx, rfl⟩
    rcases Finset.mem_erase.mp hx with ⟨hxne, hxK⟩
    have hadj : (rawWGraph Z).Adj x.1 xmax.1 := hK.1 hxK hxmax_mem hxne
    have hle : x.1.1 ≤ xmax.1.1 := hxmax_max x hxK
    rcases hadj with ⟨_, hmem⟩ | ⟨hlt, _⟩
    · exact hmem
    · omega
  have hK'clq : (rawWGraph Z).IsNClique (m - 1) K' := by
    refine ⟨?_, hK'card⟩
    intro u hu v hv huv
    rcases Finset.mem_map.mp hu with ⟨x, hx, rfl⟩
    rcases Finset.mem_map.mp hv with ⟨y, hy, rfl⟩
    exact hK.1 (Finset.mem_of_mem_erase hx) (Finset.mem_of_mem_erase hy) (fun h => huv (congrArg Subtype.val h))
  exact xmax.2.1 ⟨K', hK'adj, hK'clq⟩

/-- `W(m, Z)` has no monochromatic `some z` `(m - 1)`-clique (for `m ≥ 3`). -/
lemma WGraph_no_mono_clique {m : ℕ} (hm : 3 ≤ m) (Z : Type) (z : Z)
    (K : Finset (WVert m Z)) (hK : (WGraph m Z).IsNClique (m - 1) K) :
    ¬ (∀ x ∈ K, WCol x = some z) := by
  classical
  intro hcol
  have hne : K.Nonempty := Finset.card_pos.mp (by rw [hK.card_eq]; omega)
  obtain ⟨xmax, hxmax_mem, hxmax_max⟩ := K.exists_max_image (fun x : WVert m Z => x.1.1) hne
  let K' : Finset (RawW Z) := (K.erase xmax).map (Function.Embedding.subtype _)
  have hK'card : K'.card = m - 2 := by
    dsimp only [K']
    rw [Finset.card_map, Finset.card_erase_of_mem hxmax_mem, hK.card_eq]
    omega
  have hK'adj : ∀ u ∈ K', u ∈ xmax.1.adjList := by
    intro u hu
    rcases Finset.mem_map.mp hu with ⟨x, hx, rfl⟩
    rcases Finset.mem_erase.mp hx with ⟨hxne, hxK⟩
    have hadj : (rawWGraph Z).Adj x.1 xmax.1 := hK.1 hxK hxmax_mem hxne
    have hle : x.1.1 ≤ xmax.1.1 := hxmax_max x hxK
    rcases hadj with ⟨_, hmem⟩ | ⟨hlt, _⟩
    · exact hmem
    · omega
  have hK'clq : (rawWGraph Z).IsNClique (m - 2) K' := by
    refine ⟨?_, hK'card⟩
    intro u hu v hv huv
    rcases Finset.mem_map.mp hu with ⟨x, hx, rfl⟩
    rcases Finset.mem_map.mp hv with ⟨y, hy, rfl⟩
    exact hK.1 (Finset.mem_of_mem_erase hx) (Finset.mem_of_mem_erase hy) (fun h => huv (congrArg Subtype.val h))
  have hK'col : ∀ u ∈ K', u.col = some z := by
    intro u hu
    rcases Finset.mem_map.mp hu with ⟨x, hx, rfl⟩
    exact hcol x (Finset.mem_of_mem_erase hx)
  exact xmax.2.2 z (hcol xmax hxmax_mem) ⟨K', hK'adj, hK'clq, hK'col⟩

/-- One-point extension property of `W(m, Z)`: given any finite `S` and `A ⊆ S` with color `c`
whose neighborhood avoids `K_{m-1}` (and monochromatic `some z` `K_{m-2}` when `c = some z`),
there is a fresh vertex `w ∉ S` of color `c` adjacent to `S` precisely on `A`. -/
private lemma WGraph_one_point_ext {m : ℕ} (Z : Type)
    (S A : Finset (WVert m Z)) (hAS : A ⊆ S) (c : Option Z)
    (hno1 : ¬ ∃ K : Finset (WVert m Z), K ⊆ A ∧ (WGraph m Z).IsNClique (m - 1) K)
    (hno2 : ∀ z : Z, c = some z →
      ¬ ∃ K : Finset (WVert m Z), K ⊆ A ∧ (WGraph m Z).IsNClique (m - 2) K ∧
        ∀ x ∈ K, WCol x = some z) :
    ∃ w : WVert m Z, w ∉ S ∧ WCol w = c ∧
      ∀ x ∈ S, (WGraph m Z).Adj x w ↔ x ∈ A := by
  classical
  let s₀ : ℕ := S.sup (fun x : WVert m Z => x.1.1)
  have hltS : ∀ x ∈ S, x.1.1 < s₀ + 1 := fun x hx =>
    Nat.lt_succ_of_le (Finset.le_sup (f := fun y : WVert m Z => y.1.1) hx)
  let adjRaw : List (WPool Z (s₀ + 1)) :=
    A.attach.toList.map fun ⟨x, hx⟩ => x.1.toPool (s₀ + 1) (hltS x (hAS hx))
  let wRaw : RawW Z := ⟨s₀ + 1, (adjRaw, c)⟩
  have hmem_adj : ∀ u : RawW Z, u ∈ wRaw.adjList ↔ ∃ x ∈ A, x.1 = u := by
    intro u
    simp only [wRaw, RawW.adjList, adjRaw, List.mem_map, Finset.mem_toList, Finset.mem_attach,
      true_and]
    constructor
    · rintro ⟨_, ⟨⟨x, hx⟩, rfl⟩, rfl⟩
      exact ⟨x, hx, (x.1.toRaw_toPool (s₀ + 1) (hltS x (hAS hx))).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.1.toPool (s₀ + 1) (hltS x (hAS hx)), ⟨⟨x, hx⟩, rfl⟩,
        x.1.toRaw_toPool (s₀ + 1) (hltS x (hAS hx))⟩
  have hgood : rawWGood m wRaw := by
    refine ⟨?_, ?_⟩
    · rintro ⟨K₀, hK0_adj, hK0_clq⟩
      have hlift : ∀ u : K₀, ∃ x ∈ A, x.1 = u.1 := fun u => (hmem_adj u.1).mp (hK0_adj u.1 u.2)
      choose f hfA hfeq using hlift
      let K : Finset (WVert m Z) := K₀.attach.image f
      have hfinj : Function.Injective f := by
        intro a b hab
        apply Subtype.ext
        rw [← hfeq a, ← hfeq b, hab]
      have hKA : K ⊆ A := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
        exact hfA u
      have hKclq : (WGraph m Z).IsNClique (m - 1) K := by
        refine ⟨?_, ?_⟩
        · intro x hx y hy hxy
          rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
          rcases Finset.mem_image.mp hy with ⟨v, _, rfl⟩
          have huv : u.1 ≠ v.1 := fun h => hxy (congrArg f (Subtype.ext h))
          change (rawWGraph Z).Adj (f u).1 (f v).1
          rw [hfeq u, hfeq v]
          exact hK0_clq.1 u.2 v.2 huv
        · rw [Finset.card_image_of_injective _ hfinj, Finset.card_attach, hK0_clq.card_eq]
      exact hno1 ⟨K, hKA, hKclq⟩
    · intro z hcz ⟨K₀, hK0_adj, hK0_clq, hK0_col⟩
      have hcz' : c = some z := hcz
      have hlift : ∀ u : K₀, ∃ x ∈ A, x.1 = u.1 := fun u => (hmem_adj u.1).mp (hK0_adj u.1 u.2)
      choose f hfA hfeq using hlift
      let K : Finset (WVert m Z) := K₀.attach.image f
      have hfinj : Function.Injective f := by
        intro a b hab
        apply Subtype.ext
        rw [← hfeq a, ← hfeq b, hab]
      have hKA : K ⊆ A := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
        exact hfA u
      have hKclq : (WGraph m Z).IsNClique (m - 2) K := by
        refine ⟨?_, ?_⟩
        · intro x hx y hy hxy
          rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
          rcases Finset.mem_image.mp hy with ⟨v, _, rfl⟩
          have huv : u.1 ≠ v.1 := fun h => hxy (congrArg f (Subtype.ext h))
          change (rawWGraph Z).Adj (f u).1 (f v).1
          rw [hfeq u, hfeq v]
          exact hK0_clq.1 u.2 v.2 huv
        · rw [Finset.card_image_of_injective _ hfinj, Finset.card_attach, hK0_clq.card_eq]
      have hKcol : ∀ x ∈ K, WCol x = some z := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨u, _, rfl⟩
        change (f u).1.col = some z
        rw [hfeq u]
        exact hK0_col u.1 u.2
      exact hno2 z hcz' ⟨K, hKA, hKclq, hKcol⟩
  refine ⟨⟨wRaw, hgood⟩, ?_, rfl, ?_⟩
  · intro hwS
    have hlt := hltS ⟨wRaw, hgood⟩ hwS
    exact Nat.lt_irrefl _ hlt
  · intro x hxS
    have hlt : x.1.1 < wRaw.1 := hltS x hxS
    change ((x.1.1 < wRaw.1 ∧ x.1 ∈ wRaw.adjList) ∨ (wRaw.1 < x.1.1 ∧ wRaw ∈ x.1.adjList)) ↔ x ∈ A
    constructor
    · rintro (⟨_, hm⟩ | ⟨hgt, _⟩)
      · rcases (hmem_adj x.1).mp hm with ⟨y, hyA, hyx⟩
        have : y = x := Subtype.ext hyx
        rwa [← this]
      · omega
    · intro hxA
      exact Or.inl ⟨hlt, (hmem_adj x.1).mpr ⟨x, hxA, rfl⟩⟩

/-- Default stage-0 vertex of `W(m, Z)` (when `3 ≤ m`). -/
private def defaultWVert {m : ℕ} (hm : 3 ≤ m) (Z : Type) : WVert m Z :=
  ⟨⟨0, ([], none)⟩, by
    refine ⟨?_, ?_⟩
    · rintro ⟨K, hKadj, hKclq⟩
      have hne : K.Nonempty := Finset.card_pos.mp (by rw [hKclq.card_eq]; omega)
      rcases hne with ⟨u, hu⟩
      have := hKadj u hu
      simp [RawW.adjList] at this
    · intro z hz
      simp [RawW.col] at hz⟩

/-- Every countable colored graph `(H, col)` avoiding `K_m` and monochromatic `some z` `K_{m-1}`
admits a color-preserving induced embedding into `W(m, Z)`. -/
lemma embed_validColored_into_W {m : ℕ} (hm : 3 ≤ m) {Z V : Type} [Countable V]
    (H : SimpleGraph V) (col : V → Option Z)
    (hnoK : ∀ K : Finset V, ¬ H.IsNClique m K)
    (hnoM : ∀ (z : Z) (K : Finset V), H.IsNClique (m - 1) K → ¬ (∀ v ∈ K, col v = some z)) :
    ∃ f : H ↪g WGraph m Z, ∀ v : V, WCol (f v) = col v := by
  classical
  obtain ⟨e, he⟩ := Countable.exists_injective_nat V
  let inv : ℕ → Option V := fun n =>
    if h : ∃ v : V, e v = n then some (Classical.choose h) else none
  have hinv_e : ∀ v : V, inv (e v) = some v := by
    intro v
    have hex : ∃ u : V, e u = e v := ⟨v, rfl⟩
    simp only [inv, hex, ↓reduceDIte, Option.some.injEq]
    exact he (Classical.choose_spec hex)
  have hinv_some : ∀ n v, inv n = some v → e v = n := by
    intro n v hv
    by_cases hex : ∃ u : V, e u = n
    · simp only [inv, hex, ↓reduceDIte, Option.some.injEq] at hv
      rw [← hv]
      exact Classical.choose_spec hex
    · simp [inv, hex] at hv
  let GoodPrefix (n : ℕ) (f : Fin n → WVert m Z) : Prop :=
    (∀ i j : Fin n, ∀ u v : V, inv i.1 = some u → inv j.1 = some v →
      (f i = f j ↔ u = v) ∧ ((WGraph m Z).Adj (f i) (f j) ↔ H.Adj u v)) ∧
    (∀ i : Fin n, ∀ u : V, inv i.1 = some u → WCol (f i) = col u)
  have hstep : ∀ (n : ℕ) (f : Fin n → WVert m Z), GoodPrefix n f →
      ∃ w : WVert m Z, GoodPrefix (n + 1) (fun i : Fin (n + 1) =>
        if h : i.1 < n then f ⟨i.1, h⟩ else w) := by
    intro n f ⟨hf_rel, hf_col⟩
    cases hinv : inv n with
    | none =>
      refine ⟨defaultWVert hm Z, ?_, ?_⟩
      · intro i j u v hi hj
        have hil : i.1 < n := by
          by_contra hge
          have : i.1 = n := by omega
          rw [this, hinv] at hi; simp at hi
        have hjl : j.1 < n := by
          by_contra hge
          have : j.1 = n := by omega
          rw [this, hinv] at hj; simp at hj
        simp only [hil, hjl, ↓reduceDIte]
        exact hf_rel ⟨i.1, hil⟩ ⟨j.1, hjl⟩ u v hi hj
      · intro i u hi
        have hil : i.1 < n := by
          by_contra hge
          have : i.1 = n := by omega
          rw [this, hinv] at hi; simp at hi
        simp only [hil, ↓reduceDIte]
        exact hf_col ⟨i.1, hil⟩ u hi
    | some v₀ =>
      let S : Finset (WVert m Z) :=
        ((Finset.univ : Finset (Fin n)).filter fun i => (inv i.1).isSome).image f
      let A : Finset (WVert m Z) :=
        ((Finset.univ : Finset (Fin n)).filter fun i => ∃ u, inv i.1 = some u ∧ H.Adj u v₀).image f
      have hAS : A ⊆ S := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
        rcases Finset.mem_filter.mp hi with ⟨_, u, hu, _⟩
        exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hu]⟩, rfl⟩
      have hA_pre : ∀ x ∈ A, ∃ i : Fin n, ∃ u : V, inv i.1 = some u ∧ H.Adj u v₀ ∧ f i = x := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
        rcases Finset.mem_filter.mp hi with ⟨_, u, hu, hadj⟩
        exact ⟨i, u, hu, hadj, rfl⟩
      have hno1 : ¬ ∃ K : Finset (WVert m Z), K ⊆ A ∧ (WGraph m Z).IsNClique (m - 1) K := by
        rintro ⟨K, hKA, hKclq⟩
        have hpre : ∀ x : K, ∃ i : Fin n, ∃ u : V, inv i.1 = some u ∧ H.Adj u v₀ ∧ f i = x.1 :=
          fun x => hA_pre x.1 (hKA x.2)
        choose idx ufn hinv_u hadj_u hfeq using hpre
        have hu_inj : Function.Injective ufn := by
          intro x y hxy
          apply Subtype.ext
          rw [← hfeq x, ← hfeq y]
          exact (hf_rel (idx x) (idx y) (ufn x) (ufn y) (hinv_u x) (hinv_u y)).1.mpr hxy
        let KH : Finset V := K.attach.image ufn
        have hv0_nmem : v₀ ∉ KH := by
          intro hmem
          rcases Finset.mem_image.mp hmem with ⟨x, _, hx⟩
          exact H.loopless.irrefl _ (hx ▸ hadj_u x)
        have hKbig : H.IsNClique m (insert v₀ KH) := by
          refine ⟨?_, ?_⟩
          · intro a ha b hb hab
            rcases Finset.mem_insert.mp ha with rfl | ha'
            · rcases Finset.mem_insert.mp hb with rfl | hb'
              · exact absurd rfl hab
              · rcases Finset.mem_image.mp hb' with ⟨y, _, rfl⟩
                exact (hadj_u y).symm
            · rcases Finset.mem_image.mp ha' with ⟨x, _, rfl⟩
              rcases Finset.mem_insert.mp hb with rfl | hb'
              · exact hadj_u x
              · rcases Finset.mem_image.mp hb' with ⟨y, _, rfl⟩
                have hxy : x.1 ≠ y.1 := fun h => hab (congrArg ufn (Subtype.ext h))
                have hadjW : (WGraph m Z).Adj (f (idx x)) (f (idx y)) := by
                  rw [hfeq x, hfeq y]; exact hKclq.1 x.2 y.2 hxy
                exact (hf_rel (idx x) (idx y) (ufn x) (ufn y) (hinv_u x) (hinv_u y)).2.mp hadjW
          · rw [Finset.card_insert_of_notMem hv0_nmem,
              Finset.card_image_of_injective _ hu_inj, Finset.card_attach, hKclq.card_eq]
            omega
        exact hnoK (insert v₀ KH) hKbig
      have hno2 : ∀ z : Z, col v₀ = some z →
          ¬ ∃ K : Finset (WVert m Z), K ⊆ A ∧ (WGraph m Z).IsNClique (m - 2) K ∧
            ∀ x ∈ K, WCol x = some z := by
        intro z hcz ⟨K, hKA, hKclq, hKcol⟩
        have hpre : ∀ x : K, ∃ i : Fin n, ∃ u : V, inv i.1 = some u ∧ H.Adj u v₀ ∧ f i = x.1 :=
          fun x => hA_pre x.1 (hKA x.2)
        choose idx ufn hinv_u hadj_u hfeq using hpre
        have hu_inj : Function.Injective ufn := by
          intro x y hxy
          apply Subtype.ext
          rw [← hfeq x, ← hfeq y]
          exact (hf_rel (idx x) (idx y) (ufn x) (ufn y) (hinv_u x) (hinv_u y)).1.mpr hxy
        let KH : Finset V := K.attach.image ufn
        have hv0_nmem : v₀ ∉ KH := by
          intro hmem
          rcases Finset.mem_image.mp hmem with ⟨x, _, hx⟩
          exact H.loopless.irrefl _ (hx ▸ hadj_u x)
        have hKbig : H.IsNClique (m - 1) (insert v₀ KH) := by
          refine ⟨?_, ?_⟩
          · intro a ha b hb hab
            rcases Finset.mem_insert.mp ha with rfl | ha'
            · rcases Finset.mem_insert.mp hb with rfl | hb'
              · exact absurd rfl hab
              · rcases Finset.mem_image.mp hb' with ⟨y, _, rfl⟩
                exact (hadj_u y).symm
            · rcases Finset.mem_image.mp ha' with ⟨x, _, rfl⟩
              rcases Finset.mem_insert.mp hb with rfl | hb'
              · exact hadj_u x
              · rcases Finset.mem_image.mp hb' with ⟨y, _, rfl⟩
                have hxy : x.1 ≠ y.1 := fun h => hab (congrArg ufn (Subtype.ext h))
                have hadjW : (WGraph m Z).Adj (f (idx x)) (f (idx y)) := by
                  rw [hfeq x, hfeq y]; exact hKclq.1 x.2 y.2 hxy
                exact (hf_rel (idx x) (idx y) (ufn x) (ufn y) (hinv_u x) (hinv_u y)).2.mp hadjW
          · rw [Finset.card_insert_of_notMem hv0_nmem,
              Finset.card_image_of_injective _ hu_inj, Finset.card_attach, hKclq.card_eq]
            omega
        have hKbig_col : ∀ v ∈ insert v₀ KH, col v = some z := by
          intro v hv
          rcases Finset.mem_insert.mp hv with rfl | hv'
          · exact hcz
          · rcases Finset.mem_image.mp hv' with ⟨x, _, rfl⟩
            rw [← hf_col (idx x) (ufn x) (hinv_u x), hfeq x]
            exact hKcol x.1 x.2
        exact hnoM z (insert v₀ KH) hKbig hKbig_col
      obtain ⟨w, hwS, hwcol, hwadj⟩ := WGraph_one_point_ext Z S A hAS (col v₀) hno1 hno2
      refine ⟨w, ?_, ?_⟩
      · intro i j u v hi hj
        by_cases hil : i.1 < n
        · by_cases hjl : j.1 < n
          · simp only [hil, hjl, ↓reduceDIte]
            exact hf_rel ⟨i.1, hil⟩ ⟨j.1, hjl⟩ u v hi hj
          · have hjn : j.1 = n := by omega
            have hv0 : v = v₀ := Option.some.inj (by rw [← hj, hjn, hinv])
            subst hv0
            simp only [hil, hjl, ↓reduceDIte]
            have hfiS : f ⟨i.1, hil⟩ ∈ S :=
              Finset.mem_image.mpr ⟨⟨i.1, hil⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hi]⟩, rfl⟩
            have huv : u ≠ v := by
              intro hEq; subst hEq
              have := hinv_some i.1 u hi
              have := hinv_some n u hinv
              omega
            constructor
            · exact ⟨fun h => absurd (h ▸ hfiS) hwS, fun h => absurd h huv⟩
            · rw [hwadj (f ⟨i.1, hil⟩) hfiS]
              constructor
              · intro hmemA
                rcases hA_pre (f ⟨i.1, hil⟩) hmemA with ⟨i', u', hi', hadj', hfeq'⟩
                have huu' : u' = u := (hf_rel i' ⟨i.1, hil⟩ u' u hi' hi).1.mp hfeq'
                rwa [← huu']
              · intro hadj
                exact Finset.mem_image.mpr ⟨⟨i.1, hil⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨u, hi, hadj⟩⟩, rfl⟩
        · have hin : i.1 = n := by omega
          have hu0 : u = v₀ := Option.some.inj (by rw [← hi, hin, hinv])
          subst hu0
          by_cases hjl : j.1 < n
          · simp only [hil, hjl, ↓reduceDIte]
            have hfjS : f ⟨j.1, hjl⟩ ∈ S :=
              Finset.mem_image.mpr ⟨⟨j.1, hjl⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hj]⟩, rfl⟩
            have huv : u ≠ v := by
              intro hEq; subst hEq
              have := hinv_some j.1 u hj
              have := hinv_some n u hinv
              omega
            constructor
            · exact ⟨fun h => absurd (h.symm ▸ hfjS) hwS, fun h => absurd h huv⟩
            · rw [SimpleGraph.adj_comm, hwadj (f ⟨j.1, hjl⟩) hfjS, SimpleGraph.adj_comm]
              constructor
              · intro hmemA
                rcases hA_pre (f ⟨j.1, hjl⟩) hmemA with ⟨j', v', hj', hadj', hfeq'⟩
                have hvv' : v' = v := (hf_rel j' ⟨j.1, hjl⟩ v' v hj' hj).1.mp hfeq'
                rwa [← hvv']
              · intro hadj
                exact Finset.mem_image.mpr ⟨⟨j.1, hjl⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨v, hj, hadj⟩⟩, rfl⟩
          · have hjn : j.1 = n := by omega
            have hv0 : v = u := Option.some.inj (by rw [← hj, hjn, hinv])
            subst hv0
            simp only [hil, hjl, ↓reduceDIte]
            exact ⟨by simp, by simp⟩
      · intro i u hi
        by_cases hil : i.1 < n
        · simp only [hil, ↓reduceDIte]
          exact hf_col ⟨i.1, hil⟩ u hi
        · have hin : i.1 = n := by omega
          have hu0 : u = v₀ := Option.some.inj (by rw [← hi, hin, hinv])
          subst hu0
          simp only [hil, ↓reduceDIte]
          exact hwcol
  let chain : ∀ n : ℕ, { f : Fin n → WVert m Z // GoodPrefix n f } := fun n =>
    Nat.rec
      ⟨fun i => Fin.elim0 i, ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩⟩
      (fun k prev =>
        ⟨fun i => if h : i.1 < k then prev.1 ⟨i.1, h⟩ else Classical.choose (hstep k prev.1 prev.2),
         Classical.choose_spec (hstep k prev.1 prev.2)⟩)
      n
  have hcompat : ∀ (n₁ n₂ : ℕ) (hle : n₁ ≤ n₂) (i : Fin n₁),
      (chain n₂).1 ⟨i.1, by omega⟩ = (chain n₁).1 i := by
    intro n₁ n₂ hle i
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    induction d with
    | zero => rfl
    | succ d ih =>
      have hlt : i.1 < n₁ + d := by omega
      change (if h : i.1 < n₁ + d then (chain (n₁ + d)).1 ⟨i.1, h⟩ else _) = (chain n₁).1 i
      simp only [hlt, ↓reduceDIte]
      exact ih (by omega)
  let embFun : V → WVert m Z := fun v => (chain (e v + 1)).1 ⟨e v, Nat.lt_succ_self _⟩
  have hrel : ∀ u v : V,
      (embFun u = embFun v ↔ u = v) ∧ ((WGraph m Z).Adj (embFun u) (embFun v) ↔ H.Adj u v) := by
    intro u v
    let N := max (e u) (e v) + 1
    have huN : e u + 1 ≤ N := by omega
    have hvN : e v + 1 ≤ N := by omega
    have hu_eq : embFun u = (chain N).1 ⟨e u, by omega⟩ :=
      (hcompat (e u + 1) N huN ⟨e u, Nat.lt_succ_self _⟩).symm
    have hv_eq : embFun v = (chain N).1 ⟨e v, by omega⟩ :=
      (hcompat (e v + 1) N hvN ⟨e v, Nat.lt_succ_self _⟩).symm
    rw [hu_eq, hv_eq]
    exact (chain N).2.1 ⟨e u, by omega⟩ ⟨e v, by omega⟩ u v (hinv_e u) (hinv_e v)
  refine ⟨⟨⟨embFun, fun u v h => (hrel u v).1.mp h⟩, fun {u v} => (hrel u v).2⟩, fun v => ?_⟩
  exact (chain (e v + 1)).2.2 ⟨e v, Nat.lt_succ_self _⟩ v (hinv_e v)

end UniversalColoredW

/-! ### Section 5.2.2: Universal Graph `J`, `minEncodeGraph`, and Main Theorems -/

section UniversalGraphJ

/-- A list of endpoints `ds : List Z` is an available out-edge distribution for record system `S`
if `ds.length ≤ N` and every record `(j, tup)` whose weights are dominated by multiplicities in `ds`
belongs to `S`. -/
def AvailDist (M : CounterMachine) {Z : Type*} [DecidableEq Z]
    (S : RecordSystem M Z) (ds : List Z) : Prop :=
  ds.length ≤ outEdgeBound M ∧
  ∀ (j : Fin M.arrows.length) (tup : Fin (recArity M j) → Z),
    Function.Injective tup →
    (∀ k : Fin (recArity M j), weight M j k ≤ ds.count (tup k)) →
    S.hasRec j tup

lemma availDist_singleton (M : CounterMachine) {Z : Type*} [DecidableEq Z]
    (S : RecordSystem M Z) (z : Z) : AvailDist M S [z] := by
  refine ⟨by have := outEdgeBound_ge M; simp; omega, ?_⟩
  intro j tup hinj hcnt
  have h2 := two_le_recArity M j
  have h0 : 1 ≤ [z].count (tup ⟨0, by omega⟩) :=
    (Nat.succ_le_of_lt (weight_pos M j ⟨0, by omega⟩)).trans (hcnt ⟨0, by omega⟩)
  have h1 : 1 ≤ [z].count (tup ⟨1, by omega⟩) :=
    (Nat.succ_le_of_lt (weight_pos M j ⟨1, by omega⟩)).trans (hcnt ⟨1, by omega⟩)
  have heq0 : tup ⟨0, by omega⟩ = z := by
    by_contra hne
    simp [Ne.symm hne] at h0
  have heq1 : tup ⟨1, by omega⟩ = z := by
    by_contra hne
    simp [Ne.symm hne] at h1
  have := hinj (heq0.trans heq1.symm)
  simp [Fin.ext_iff] at this

/-- Vertices of the graph `J(M, S)`: independent endpoint set `Z`, countably infinitely many copies
of `K_m` for each available distribution `ds`, and the universal colored graph `W(m, Z)`. -/
inductive JV (M : CounterMachine) {Z : Type} [DecidableEq Z] (S : RecordSystem M Z) : Type where
  | pt (z : Z)
  | clq (ds : { ds : List Z // AvailDist M S ds }) (copy : ℕ) (idx : Fin (cliqueSize M))
  | w (x : WVert (cliqueSize M) Z)

instance instCountableJV (M : CounterMachine) {Z : Type} [Countable Z] [DecidableEq Z]
    (S : RecordSystem M Z) : Countable (JV M S) := by
  let f : JV M S →
      Z ⊕ ({ ds : List Z // AvailDist M S ds } × ℕ × Fin (cliqueSize M)) ⊕ WVert (cliqueSize M) Z
    | .pt z => Sum.inl z
    | .clq d n i => Sum.inr (Sum.inl (d, n, i))
    | .w x => Sum.inr (Sum.inr x)
  have hf : Function.Injective f := by
    intro a b hab
    cases a <;> cases b <;> simp [f] at hab
    · exact congrArg JV.pt hab
    · rcases hab with ⟨rfl, rfl, rfl⟩; rfl
    · exact congrArg JV.w hab
  exact Function.Injective.countable hf

/-- Adjacency relation of `J(M, S)`. -/
def JAdj (M : CounterMachine) {Z : Type} [DecidableEq Z] (S : RecordSystem M Z) :
    JV M S → JV M S → Prop
  | .clq d₁ n₁ i₁, .clq d₂ n₂ i₂ => d₁ = d₂ ∧ n₁ = n₂ ∧ i₁ ≠ i₂
  | .clq d _ i, .pt z => ∃ h : i.1 < d.1.length, d.1[i.1]'h = z
  | .pt z, .clq d _ i => ∃ h : i.1 < d.1.length, d.1[i.1]'h = z
  | .w x, .pt z => WCol x = some z
  | .pt z, .w x => WCol x = some z
  | .w x, .w y => (WGraph (cliqueSize M) Z).Adj x y
  | _, _ => False

/-- The graph `J(M, S)` of Section 5.2. -/
def JGraph (M : CounterMachine) {Z : Type} [DecidableEq Z] (S : RecordSystem M Z) :
    SimpleGraph (JV M S) where
  Adj := JAdj M S
  symm := ⟨by
    intro u v h
    cases u <;> cases v <;> simp only [JAdj] at h ⊢
    · exact h
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩
    · exact h
    · exact h.symm⟩
  loopless := ⟨by
    intro u h
    cases u <;> simp only [JAdj] at h
    · exact h.2.2 rfl
    · exact (WGraph (cliqueSize M) Z).loopless.irrefl _ h⟩

/-- The explicit `m`-clique in `J(M, S)` indexed by distribution `d` and copy number `n`. -/
def clqSet (M : CounterMachine) {Z : Type} [DecidableEq Z] (S : RecordSystem M Z)
    (d : { ds : List Z // AvailDist M S ds }) (n : ℕ) : Finset (JV M S) :=
  Finset.univ.map ⟨JV.clq d n, fun _ _ h => (JV.clq.inj h).2.2⟩

@[simp] private lemma mem_clqSet {M : CounterMachine} {Z : Type} [DecidableEq Z]
    {S : RecordSystem M Z} {d : { ds : List Z // AvailDist M S ds }} {n : ℕ} {v : JV M S} :
    v ∈ clqSet M S d n ↔ ∃ i : Fin (cliqueSize M), JV.clq d n i = v := by
  simp [clqSet]; rfl

private lemma JGraph_isNClique_clqSet (M : CounterMachine) {Z : Type} [DecidableEq Z]
    (S : RecordSystem M Z) (d : { ds : List Z // AvailDist M S ds }) (n : ℕ) :
    (JGraph M S).IsNClique (cliqueSize M) (clqSet M S d n) := by
  refine ⟨?_, ?_⟩
  · intro u hu v hv huv
    rcases mem_clqSet.mp hu with ⟨i, rfl⟩
    rcases mem_clqSet.mp hv with ⟨j, rfl⟩
    exact ⟨rfl, rfl, fun h => huv (congrArg (JV.clq d n) h)⟩
  · simp [clqSet]

/-- Characterization of `m`-cliques in `J(M, S)`: every `m`-clique is an explicit `clqSet d n`. -/
lemma JGraph_isNClique_iff (M : CounterMachine) {Z : Type} [DecidableEq Z]
    (S : RecordSystem M Z) (C : Finset (JV M S)) :
    (JGraph M S).IsNClique (cliqueSize M) C ↔ ∃ d n, C = clqSet M S d n := by
  classical
  have hm : 3 ≤ cliqueSize M := by have := cliqueSize_ge M; omega
  constructor
  · intro hC
    by_cases hclq : ∃ d n i, JV.clq d n i ∈ C
    · rcases hclq with ⟨d, n, i₀, hi₀⟩
      have hnoPt : ∀ z : Z, JV.pt z ∉ C := by
        intro z hzC
        let C' := C.erase (JV.pt z)
        have hC'card : C'.card = outEdgeBound M + 1 := by
          rw [Finset.card_erase_of_mem hzC, hC.card_eq]; unfold cliqueSize; omega
        have hC'sub : C' ⊆ (Finset.univ : Finset (Fin d.1.length)).image
            (fun k => JV.clq d n ⟨k.1, by have := d.2.1; unfold cliqueSize; omega⟩) := by
          intro v hv
          rcases Finset.mem_erase.mp hv with ⟨hvne, hvC⟩
          have hadjZ : (JGraph M S).Adj v (JV.pt z) := hC.1 hvC hzC hvne
          have hclq_v : ∃ i : Fin (cliqueSize M), v = JV.clq d n i := by
            by_cases hvi : v = JV.clq d n i₀
            · exact ⟨i₀, hvi⟩
            · have hadjI : (JGraph M S).Adj (JV.clq d n i₀) v := hC.1 hi₀ hvC (Ne.symm hvi)
              cases v with
              | pt z' => exact absurd hadjZ (by simp [JGraph, JAdj])
              | clq d' n' i' =>
                simp only [JGraph, JAdj] at hadjI
                rcases hadjI with ⟨rfl, rfl, _⟩
                exact ⟨i', rfl⟩
              | w x => exact absurd hadjI (by simp [JGraph, JAdj])
          rcases hclq_v with ⟨i, rfl⟩
          rcases hadjZ with ⟨hi_lt, _⟩
          exact Finset.mem_image.mpr ⟨⟨i.1, hi_lt⟩, Finset.mem_univ _, by simp⟩
        have hle := Finset.card_le_card hC'sub
        have himg : ((Finset.univ : Finset (Fin d.1.length)).image
            (fun k => JV.clq d n ⟨k.1, by have := d.2.1; unfold cliqueSize; omega⟩)).card ≤
            d.1.length := by
          calc _ ≤ (Finset.univ : Finset (Fin d.1.length)).card := Finset.card_image_le
            _ = d.1.length := by simp
        have hdle := d.2.1
        omega
      have hCsub : C ⊆ clqSet M S d n := by
        intro v hv
        by_cases hvi : v = JV.clq d n i₀
        · rw [hvi]; exact mem_clqSet.mpr ⟨i₀, rfl⟩
        · have hadjI : (JGraph M S).Adj (JV.clq d n i₀) v := hC.1 hi₀ hv (Ne.symm hvi)
          cases v with
          | pt z => exact absurd hv (hnoPt z)
          | clq d' n' i' =>
            simp only [JGraph, JAdj] at hadjI
            rcases hadjI with ⟨rfl, rfl, _⟩
            exact mem_clqSet.mpr ⟨i', rfl⟩
          | w x => exact absurd hadjI (by simp [JGraph, JAdj])
      refine ⟨d, n, Finset.eq_of_subset_of_card_le hCsub ?_⟩
      rw [(JGraph_isNClique_clqSet M S d n).card_eq, hC.card_eq]
    · push Not at hclq
      by_cases hpt : ∃ z : Z, JV.pt z ∈ C
      · rcases hpt with ⟨z, hzC⟩
        let C' := C.erase (JV.pt z)
        have hC'w : ∀ v : C', ∃ x : WVert (cliqueSize M) Z, v.1 = JV.w x ∧ WCol x = some z := by
          intro v
          rcases Finset.mem_erase.mp v.2 with ⟨hvne, hvC⟩
          have hadjZ : (JGraph M S).Adj v.1 (JV.pt z) := hC.1 hvC hzC hvne
          cases hv1 : v.1 with
          | pt z' => rw [hv1] at hadjZ; exact absurd hadjZ (by simp [JGraph, JAdj])
          | clq d n i => exact absurd (hv1 ▸ hvC) (hclq d n i)
          | w x => rw [hv1] at hadjZ; exact ⟨x, rfl, hadjZ⟩
        choose xfn hxeq hxcol using hC'w
        have hxinj : Function.Injective xfn := by
          intro a b hab
          apply Subtype.ext
          rw [hxeq a, hxeq b, hab]
        let KW : Finset (WVert (cliqueSize M) Z) := C'.attach.image xfn
        have hKW : (WGraph (cliqueSize M) Z).IsNClique (cliqueSize M - 1) KW := by
          refine ⟨?_, ?_⟩
          · intro x hx y hy hxy
            rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
            rcases Finset.mem_image.mp hy with ⟨b, _, rfl⟩
            have hab : a.1 ≠ b.1 := fun h => hxy (congrArg xfn (Subtype.ext h))
            have hadj := hC.1 (Finset.mem_of_mem_erase a.2) (Finset.mem_of_mem_erase b.2) hab
            rw [hxeq a, hxeq b] at hadj
            exact hadj
          · rw [Finset.card_image_of_injective _ hxinj, Finset.card_attach,
              Finset.card_erase_of_mem hzC, hC.card_eq]
        exfalso
        refine WGraph_no_mono_clique hm Z z KW hKW ?_
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
        exact hxcol a
      · push Not at hpt
        have hCw : ∀ v : C, ∃ x : WVert (cliqueSize M) Z, v.1 = JV.w x := by
          intro v
          cases hv1 : v.1 with
          | pt z => exact absurd (hv1 ▸ v.2) (hpt z)
          | clq d n i => exact absurd (hv1 ▸ v.2) (hclq d n i)
          | w x => exact ⟨x, rfl⟩
        choose xfn hxeq using hCw
        have hxinj : Function.Injective xfn := by
          intro a b hab
          apply Subtype.ext
          rw [hxeq a, hxeq b, hab]
        let KW : Finset (WVert (cliqueSize M) Z) := C.attach.image xfn
        have hKW : (WGraph (cliqueSize M) Z).IsNClique (cliqueSize M) KW := by
          refine ⟨?_, ?_⟩
          · intro x hx y hy hxy
            rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
            rcases Finset.mem_image.mp hy with ⟨b, _, rfl⟩
            have hab : a.1 ≠ b.1 := fun h => hxy (congrArg xfn (Subtype.ext h))
            have hadj := hC.1 a.2 b.2 hab
            rw [hxeq a, hxeq b] at hadj
            exact hadj
          · rw [Finset.card_image_of_injective _ hxinj, Finset.card_attach, hC.card_eq]
        exact absurd hKW (WGraph_no_clique hm Z KW)
  · rintro ⟨d, n, rfl⟩
    exact JGraph_isNClique_clqSet M S d n

private lemma JGraph_isEndpoint_iff (M : CounterMachine) {Z : Type} [DecidableEq Z]
    (S : RecordSystem M Z) (v : JV M S) :
    IsEndpoint M (JGraph M S) v ↔ ∃ z : Z, v = JV.pt z := by
  constructor
  · rintro ⟨C, hC, hvC, c, hcC, hadj⟩
    rcases (JGraph_isNClique_iff M S C).mp hC with ⟨d, n, rfl⟩
    rcases mem_clqSet.mp hcC with ⟨i, rfl⟩
    cases v with
    | pt z => exact ⟨z, rfl⟩
    | clq d' n' i' =>
      simp only [JGraph, JAdj] at hadj
      rcases hadj with ⟨rfl, rfl, _⟩
      exact absurd (mem_clqSet.mpr ⟨i', rfl⟩) hvC
    | w x => exact absurd hadj (by simp [JGraph, JAdj])
  · rintro ⟨z, rfl⟩
    let d₀ : { ds : List Z // AvailDist M S ds } := ⟨[z], availDist_singleton M S z⟩
    have hm : 0 < cliqueSize M := by have := cliqueSize_ge M; omega
    refine ⟨clqSet M S d₀ 0, JGraph_isNClique_clqSet M S d₀ 0, ?_, JV.clq d₀ 0 ⟨0, hm⟩,
      mem_clqSet.mpr ⟨⟨0, hm⟩, rfl⟩, ⟨by simp [d₀], by simp [d₀]⟩⟩
    intro hmem
    rcases mem_clqSet.mp hmem with ⟨i, hi⟩
    cases hi

private lemma card_filter_fin_eq_count {α : Type*} [DecidableEq α] (l : List α) (a : α) :
    ((Finset.univ : Finset (Fin l.length)).filter (fun i => l[i.1]'i.2 = a)).card = l.count a := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hcard := Fin.card_filter_univ_succ
      (p := fun i : Fin (xs.length + 1) => (x :: xs)[i.1]'i.2 = a)
    simp only [List.length_cons, List.getElem_cons_zero, List.getElem_cons_succ,
      Fin.val_zero, Fin.val_succ] at hcard ⊢
    rw [hcard, ih, List.count_cons]
    by_cases hxa : x = a
    · simp [hxa]
    · simp [hxa]

private lemma list_count_ge_of_finset_idx {α : Type*} [DecidableEq α] (l : List α) (a : α)
    (T : Finset (Fin l.length)) (hT : ∀ i ∈ T, l[i.1]'i.2 = a) : T.card ≤ l.count a := by
  have hsub : T ⊆ (Finset.univ : Finset (Fin l.length)).filter (fun i => l[i.1]'i.2 = a) := by
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT i hi⟩
  rw [← card_filter_fin_eq_count l a]
  exact Finset.card_le_card hsub

/-- Every record read from a clique of `J(M, S)` comes from a record of `S` on `Z` via `JV.pt`. -/
private lemma JGraph_cliqueReads_imp (M : CounterMachine) {Z : Type} [DecidableEq Z]
    (S : RecordSystem M Z) {C : Finset (JV M S)} {j : Fin M.arrows.length}
    {tup : Fin (recArity M j) → JV M S} (hr : CliqueReads M (JGraph M S) C j tup) :
    ∃ ztup : Fin (recArity M j) → Z, tup = JV.pt ∘ ztup ∧ S.hasRec j ztup := by
  classical
  rcases hr with ⟨hC, ht_inj, ht_out, emb, hemb_mem, hemb_adj⟩
  rcases (JGraph_isNClique_iff M S C).mp hC with ⟨d, n, rfl⟩
  have hpref_succ : ∀ k : Fin (recArity M j),
      rawWeightPrefix M.numRegs M.arrows.length (recArity M j) j.1 (k.1 + 1) =
        rawWeightPrefix M.numRegs M.arrows.length (recArity M j) j.1 k.1 + weight M j k :=
    fun k => rawWeightPrefix_succ M.numRegs M.arrows.length (recArity M j) j.1 k.1
      (two_le_recArity M j) (recArity_le M j) j.2 k.2
  have hpref_le : ∀ k : ℕ, k ≤ recArity M j →
      rawWeightPrefix M.numRegs M.arrows.length (recArity M j) j.1 k ≤ outEdgeBound M := by
    intro k hk
    obtain ⟨d', hd'⟩ := Nat.exists_eq_add_of_le hk
    have hmono : ∀ u, k + u ≤ recArity M j →
        rawWeightPrefix M.numRegs M.arrows.length (recArity M j) j.1 k ≤
          rawWeightPrefix M.numRegs M.arrows.length (recArity M j) j.1 (k + u) := by
      intro u
      induction u with
      | zero => intro _; simp
      | succ u ih =>
        intro hu
        have := rawWeightPrefix_succ M.numRegs M.arrows.length (recArity M j) j.1 (k + u)
          (two_le_recArity M j) (recArity_le M j) j.2 (by omega)
        have := ih (by omega)
        rw [← Nat.add_assoc]
        omega
    calc rawWeightPrefix M.numRegs M.arrows.length (recArity M j) j.1 k
        ≤ rawWeightPrefix M.numRegs M.arrows.length (recArity M j) j.1 (k + d') := hmono d' (by omega)
      _ = rawWeightPrefix M.numRegs M.arrows.length (recArity M j) j.1 (recArity M j) := by rw [← hd']
      _ = outEdgeBound M := by rw [rawWeightPrefix_full _ _ _ _ (two_le_recArity M j), rawOutEdgeBound_eq M]
  have hpt_ex : ∀ k : Fin (recArity M j), ∃ z : Z, tup k = JV.pt z := by
    intro k
    have hpos := weight_pos M j k
    have hlo_lt : rawWeightPrefix M.numRegs M.arrows.length (recArity M j) j.1 k.1 < outEdgeBound M := by
      have := hpref_succ k
      have := hpref_le (k.1 + 1) (by omega)
      omega
    let t0 : Fin (outEdgeBound M) := ⟨rawWeightPrefix M.numRegs M.arrows.length (recArity M j) j.1 k.1, hlo_lt⟩
    have hadj := hemb_adj k t0 le_rfl (by dsimp [t0]; rw [hpref_succ k]; omega)
    rcases mem_clqSet.mp (hemb_mem t0) with ⟨i, hi⟩
    rw [← hi] at hadj
    cases htk : tup k with
    | pt z => exact ⟨z, rfl⟩
    | clq d' n' i' =>
      rw [htk] at hadj
      simp only [JGraph, JAdj] at hadj
      rcases hadj with ⟨rfl, rfl, _⟩
      exact absurd (htk ▸ mem_clqSet.mpr ⟨i', rfl⟩) (ht_out k)
    | w x => rw [htk] at hadj; exact absurd hadj (by simp [JGraph, JAdj])
  choose ztup hztup using hpt_ex
  have hztup_eq : tup = JV.pt ∘ ztup := funext hztup
  have hztup_inj : Function.Injective ztup := by
    intro a b hab
    exact ht_inj (by rw [hztup a, hztup b, hab])
  have hcnt : ∀ k : Fin (recArity M j), weight M j k ≤ d.1.count (ztup k) := by
    intro k
    let lo := rawWeightPrefix M.numRegs M.arrows.length (recArity M j) j.1 k.1
    have hhi_le : lo + weight M j k ≤ outEdgeBound M := by
      rw [← hpref_succ k]; exact hpref_le (k.1 + 1) (by omega)
    have hidx_ex : ∀ u : Fin (weight M j k),
        ∃ i : Fin d.1.length,
          emb ⟨lo + u.1, by omega⟩ = JV.clq d n ⟨i.1, by have := d.2.1; unfold cliqueSize; omega⟩ ∧
          d.1[i.1]'i.2 = ztup k := by
      intro u
      have hadj := hemb_adj k ⟨lo + u.1, by omega⟩ (by dsimp; omega)
        (by dsimp; rw [hpref_succ k]; omega)
      rcases mem_clqSet.mp (hemb_mem ⟨lo + u.1, by omega⟩) with ⟨i, hi⟩
      rw [← hi, hztup k] at hadj
      rcases hadj with ⟨hi_lt, hi_eq⟩
      exact ⟨⟨i.1, hi_lt⟩, hi.symm, hi_eq⟩
    choose idx hidx_eq hidx_val using hidx_ex
    have hidx_inj : Function.Injective idx := by
      intro u₁ u₂ hu
      have hemb_eq : emb ⟨lo + u₁.1, by omega⟩ = emb ⟨lo + u₂.1, by omega⟩ := by
        rw [hidx_eq u₁, hidx_eq u₂, hu]
      have := congrArg Fin.val (emb.injective hemb_eq)
      dsimp at this
      exact Fin.ext (by omega)
    let T : Finset (Fin d.1.length) := Finset.univ.image idx
    have hTcard : T.card = weight M j k := by
      rw [Finset.card_image_of_injective _ hidx_inj, Finset.card_univ, Fintype.card_fin]
    rw [← hTcard]
    refine list_count_ge_of_finset_idx d.1 (ztup k) T ?_
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨u, _, rfl⟩
    exact hidx_val u
  exact ⟨ztup, hztup_eq, d.2.2 j ztup hztup_inj hcnt⟩

/-- `J(M, S)` satisfies Rules 1–4 whenever `S` is a compatible record system. -/
lemma JGraph_satisfiesRules (M : CounterMachine) {Z : Type} [DecidableEq Z]
    (S : RecordSystem M Z) (hS : Compatible M S) :
    SatisfiesRules M (JGraph M S) := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Rule 1a
    intro C₁ C₂ hC1 hC2 hne
    rcases (JGraph_isNClique_iff M S C₁).mp hC1 with ⟨d₁, n₁, rfl⟩
    rcases (JGraph_isNClique_iff M S C₂).mp hC2 with ⟨d₂, n₂, rfl⟩
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rcases mem_clqSet.mp hv1 with ⟨i₁, rfl⟩
    rcases mem_clqSet.mp hv2 with ⟨i₂, hi2⟩
    rcases JV.clq.inj hi2 with ⟨rfl, rfl, _⟩
    exact hne rfl
  · -- Rule 1b
    intro C₁ C₂ hC1 hC2 hdisj x hx y hy hadj
    rcases (JGraph_isNClique_iff M S C₁).mp hC1 with ⟨d₁, n₁, rfl⟩
    rcases (JGraph_isNClique_iff M S C₂).mp hC2 with ⟨d₂, n₂, rfl⟩
    rcases mem_clqSet.mp hx with ⟨i₁, rfl⟩
    rcases mem_clqSet.mp hy with ⟨i₂, rfl⟩
    rcases hadj with ⟨rfl, rfl, _⟩
    exact Finset.disjoint_left.mp hdisj
      (mem_clqSet.mpr ⟨i₁, rfl⟩)
      (mem_clqSet.mpr ⟨i₁, rfl⟩)
  · -- Rule 2a
    intro C hC c hc z₁ z₂ hz1 hz2 ha1 ha2
    rcases (JGraph_isNClique_iff M S C).mp hC with ⟨d, n, rfl⟩
    rcases mem_clqSet.mp hc with ⟨i, rfl⟩
    cases z₁ with
    | pt w₁ =>
      cases z₂ with
      | pt w₂ =>
        rcases ha1 with ⟨h1, rfl⟩
        rcases ha2 with ⟨h2, rfl⟩
        rfl
      | clq d₂ n₂ i₂ =>
        rcases ha2 with ⟨rfl, rfl, _⟩
        exact absurd (mem_clqSet.mpr ⟨i₂, rfl⟩) hz2
      | w x => exact absurd ha2 (by simp [JGraph, JAdj])
    | clq d₁ n₁ i₁ =>
      rcases ha1 with ⟨rfl, rfl, _⟩
      exact absurd (mem_clqSet.mpr ⟨i₁, rfl⟩) hz1
    | w x => exact absurd ha1 (by simp [JGraph, JAdj])
  · -- Rule 2b
    intro C hC T hTC hText
    rcases (JGraph_isNClique_iff M S C).mp hC with ⟨d, n, rfl⟩
    have hTsub : T ⊆ (Finset.univ : Finset (Fin d.1.length)).image
        (fun k => JV.clq d n ⟨k.1, by have := d.2.1; unfold cliqueSize; omega⟩) := by
      intro v hv
      rcases mem_clqSet.mp (hTC hv) with ⟨i, rfl⟩
      rcases hText _ hv with ⟨z, hzC, hadj⟩
      cases z with
      | pt w =>
        rcases hadj with ⟨hi_lt, _⟩
        exact Finset.mem_image.mpr ⟨⟨i.1, hi_lt⟩, Finset.mem_univ _, by simp⟩
      | clq d' n' i' =>
        rcases hadj with ⟨rfl, rfl, _⟩
        exact absurd (mem_clqSet.mpr ⟨i', rfl⟩) hzC
      | w x => exact absurd hadj (by simp [JGraph, JAdj])
    calc T.card
        ≤ ((Finset.univ : Finset (Fin d.1.length)).image
            (fun k => JV.clq d n ⟨k.1, by have := d.2.1; unfold cliqueSize; omega⟩)).card :=
          Finset.card_le_card hTsub
      _ ≤ (Finset.univ : Finset (Fin d.1.length)).card := Finset.card_image_le
      _ = d.1.length := by simp
      _ ≤ outEdgeBound M := d.2.1
  · -- Rule 3a
    intro z₁ z₂ hz1 hz2 hadj
    rcases (JGraph_isEndpoint_iff M S z₁).mp hz1 with ⟨w₁, rfl⟩
    rcases (JGraph_isEndpoint_iff M S z₂).mp hz2 with ⟨w₂, rfl⟩
    exact hadj
  · -- Rule 3b
    intro w z₁ z₂ hz1 hz2 hw1 hw2
    rcases (JGraph_isEndpoint_iff M S z₁).mp hz1 with ⟨u₁, rfl⟩
    rcases (JGraph_isEndpoint_iff M S z₂).mp hz2 with ⟨u₂, rfl⟩
    cases w with
    | pt _ => exact absurd hw1 (by simp [JGraph, JAdj])
    | clq d n i =>
      rcases hw1 with ⟨h1, rfl⟩
      rcases hw2 with ⟨h2, rfl⟩
      rfl
    | w x =>
      have hw1' : WCol x = some u₁ := hw1
      have hw2' : WCol x = some u₂ := hw2
      exact congrArg JV.pt (Option.some.inj (hw1'.symm.trans hw2'))
  · -- Rule 4
    rcases hS with ⟨hc1, hc2a, hc2b, hc3⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro j₁ j₂ tup₁ tup₂ k₁ k₂ ⟨C₁, hr1⟩ ⟨C₂, hr2⟩ heq
      rcases JGraph_cliqueReads_imp M S hr1 with ⟨z₁, rfl, hs1⟩
      rcases JGraph_cliqueReads_imp M S hr2 with ⟨z₂, rfl, hs2⟩
      exact hc1 j₁ j₂ z₁ z₂ k₁ k₂ hs1 hs2 (JV.pt.inj heq)
    · intro j₁ j₂ tup₁ tup₂ b₁ b₂ ⟨C₁, hr1⟩ ⟨C₂, hr2⟩ heq
      rcases JGraph_cliqueReads_imp M S hr1 with ⟨z₁, rfl, hs1⟩
      rcases JGraph_cliqueReads_imp M S hr2 with ⟨z₂, rfl, hs2⟩
      rcases hc2a j₁ j₂ z₁ z₂ b₁ b₂ hs1 hs2 (JV.pt.inj heq) with ⟨hst, hreg⟩
      exact ⟨hst, fun r => congrArg JV.pt (hreg r)⟩
    · intro j₁ j₂ tup₁ tup₂ ⟨C₁, hr1⟩ ⟨C₂, hr2⟩ heq
      rcases JGraph_cliqueReads_imp M S hr1 with ⟨z₁, rfl, hs1⟩
      rcases JGraph_cliqueReads_imp M S hr2 with ⟨z₂, rfl, hs2⟩
      rcases hc2b j₁ j₂ z₁ z₂ hs1 hs2 (JV.pt.inj heq) with ⟨hj, hall⟩
      exact ⟨hj, fun k => congrArg JV.pt (hall k)⟩
    · intro r
      have hsucc : ∀ x y, (readRecordSystem M (JGraph M S)).RegSucc r x y →
          ∃ x' y', x = JV.pt x' ∧ y = JV.pt y' ∧ S.RegSucc r x' y' := by
        rintro x y ⟨j, tup, a, b, ⟨C, hr⟩, hidx, rfl, rfl⟩
        rcases JGraph_cliqueReads_imp M S hr with ⟨ztup, rfl, hs⟩
        exact ⟨ztup a, ztup b, rfl, rfl, j, ztup, a, b, hs, hidx, rfl, rfl⟩
      have hzero : ∀ y, (readRecordSystem M (JGraph M S)).RegZero r y →
          ∃ y', y = JV.pt y' ∧ S.RegZero r y' := by
        rintro y ⟨j, tup, a, ⟨C, hr⟩, hidx, rfl⟩
        rcases JGraph_cliqueReads_imp M S hr with ⟨ztup, rfl, hs⟩
        exact ⟨ztup a, rfl, j, ztup, a, hs, hidx, rfl⟩
      refine ⟨?_, ?_, ?_⟩
      · intro x y₁ y₂ h1 h2
        rcases hsucc x y₁ h1 with ⟨x₁', y₁', rfl, rfl, hs1⟩
        rcases hsucc _ y₂ h2 with ⟨x₂', y₂', hx, rfl, hs2⟩
        rcases JV.pt.inj hx with rfl
        exact congrArg JV.pt ((hc3 r).1 x₁' y₁' y₂' hs1 hs2)
      · intro x₁ x₂ y h1 h2
        rcases hsucc x₁ y h1 with ⟨x₁', y₁', rfl, rfl, hs1⟩
        rcases hsucc x₂ _ h2 with ⟨x₂', y₂', rfl, hy, hs2⟩
        rcases JV.pt.inj hy with rfl
        exact congrArg JV.pt ((hc3 r).2.1 x₁' x₂' y₁' hs1 hs2)
      · intro x y hz hs
        rcases hzero y hz with ⟨y₁', rfl, hz'⟩
        rcases hsucc x _ hs with ⟨x', y₂', rfl, hy, hs'⟩
        rcases JV.pt.inj hy with rfl
        exact (hc3 r).2.2 x' y₁' hz' hs'

/-- `J(M, S)` avoids `encodeMachine M` whenever `S` is compatible with `M`. -/
lemma JGraph_avoidsFin (M : CounterMachine) {Z : Type} [DecidableEq Z]
    (S : RecordSystem M Z) (hS : Compatible M S) :
    AvoidsFin (encodeMachine M) (JGraph M S) :=
  (avoidsFin_encodeMachine_iff M (JGraph M S)).mpr (JGraph_satisfiesRules M S hS)

private lemma countable_finset_of_countable {V : Type} [Countable V] : Countable (Finset V) := by
  classical
  obtain ⟨e, he⟩ := Countable.exists_injective_nat V
  let f : Finset V → List ℕ := fun S => (S.image e).sort (· ≤ ·)
  have hf : Function.Injective f := by
    intro S₁ S₂ h
    have hsort : (S₁.image e).sort (· ≤ ·) = (S₂.image e).sort (· ≤ ·) := h
    have hto : (S₁.image e : Finset ℕ) = S₂.image e := by
      ext n
      rw [← Finset.mem_sort (r := (· ≤ ·)), ← Finset.mem_sort (r := (· ≤ ·)), hsort]
    ext v
    have : e v ∈ S₁.image e ↔ e v ∈ S₂.image e := hto ▸ Iff.rfl
    simpa [Finset.mem_image, he.eq_iff] using this
  exact Function.Injective.countable hf

private lemma count_map_toList_eq_card_filter {α β : Type*} [DecidableEq β]
    (S : Finset α) (f : α → β) (b : β) :
    (S.toList.map f).count b = (S.filter (fun a => f a = b)).card := by
  classical
  rw [List.count_eq_length_filter, List.filter_map, List.length_map]
  have hnd : (S.toList.filter ((fun x => x == b) ∘ f)).Nodup :=
    S.nodup_toList.filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext a
  simp

/-- Any countable graph `G` avoiding `encodeMachine M` embeds as an induced subgraph into `J(M, U)`
whenever `U` embeds `readRecordSystem M G`. -/
lemma embed_into_JGraph (M : CounterMachine) {Z V : Type} [Countable V] [DecidableEq Z]
    (U : RecordSystem M Z) (G : SimpleGraph V) (hR : SatisfiesRules M G)
    (eV : RecordEmb M (readRecordSystem M G) U) :
    Nonempty (G ↪g JGraph M U) := by
  classical
  have hm : 3 ≤ cliqueSize M := by have := cliqueSize_ge M; omega
  have : Countable (Finset V) := countable_finset_of_countable
  obtain ⟨copyOf, hcopy_inj⟩ := Countable.exists_injective_nat (Finset V)
  -- For each `m`-clique `C`, extract its available distribution `ds C` and vertex ordering `fC C`.
  have hClqData : ∀ C : Finset V, G.IsNClique (cliqueSize M) C →
      ∃ (d : { ds : List Z // AvailDist M U ds }) (fC : Fin (cliqueSize M) ≃ C),
        ∀ (i : Fin (cliqueSize M)) (z : V), z ∉ C →
          (G.Adj (fC i).1 z ↔ ∃ h : i.1 < d.1.length, d.1[i.1]'h = eV z) := by
    intro C hC
    let Sout : Finset V := C.filter (fun c => ∃ z ∉ C, G.Adj c z)
    have hSout_sub : Sout ⊆ C := Finset.filter_subset _ _
    have hSout_card : Sout.card ≤ outEdgeBound M :=
      hR.2.2.2.1 C hC Sout hSout_sub (fun c hc => (Finset.mem_filter.mp hc).2)
    let zOf : V → V := fun c =>
      if h : ∃ z ∉ C, G.Adj c z then Classical.choose h else c
    have hzOf_spec : ∀ c ∈ Sout, zOf c ∉ C ∧ G.Adj c (zOf c) := by
      intro c hc
      have hex : ∃ z ∉ C, G.Adj c z := (Finset.mem_filter.mp hc).2
      simpa [zOf, hex] using Classical.choose_spec hex
    have hzOf_eq : ∀ c ∈ Sout, ∀ z ∉ C, G.Adj c z → zOf c = z := by
      intro c hc z hz hadj
      exact hR.2.2.1 C hC c (hSout_sub hc) (zOf c) z (hzOf_spec c hc).1 hz (hzOf_spec c hc).2 hadj
    let ds : List Z := Sout.toList.map (fun c => eV (zOf c))
    have hds_len : ds.length = Sout.card := by simp [ds]
    have hds_avail : AvailDist M U ds := by
      refine ⟨by rw [hds_len]; exact hSout_card, ?_⟩
      intro j tup htup_inj hcnt
      have hex_v : ∀ k : Fin (recArity M j), ∃ v ∉ C, eV v = tup k := by
        intro k
        have hpos : 0 < ds.count (tup k) := Nat.lt_of_lt_of_le (weight_pos M j k) (hcnt k)
        have hmem : tup k ∈ ds := List.count_pos_iff.mp hpos
        rcases List.mem_map.mp hmem with ⟨c, hcL, hce⟩
        have hcS : c ∈ Sout := Finset.mem_toList.mp hcL
        exact ⟨zOf c, (hzOf_spec c hcS).1, hce⟩
      choose vfn hv_out hv_eq using hex_v
      have hv_inj : Function.Injective vfn := by
        intro a b hab
        exact htup_inj (by rw [← hv_eq a, ← hv_eq b, hab])
      have hcard : ∀ k : Fin (recArity M j),
          ∃ T : Finset V, T ⊆ C ∧ T.card = weight M j k ∧ ∀ c ∈ T, G.Adj c (vfn k) := by
        intro k
        let Tk : Finset V := Sout.filter (fun c => eV (zOf c) = tup k)
        have hTk_card : weight M j k ≤ Tk.card := by
          rw [← count_map_toList_eq_card_filter Sout (fun c => eV (zOf c)) (tup k)]
          exact hcnt k
        rcases Finset.exists_subset_card_eq hTk_card with ⟨T, hTTk, hTcard⟩
        refine ⟨T, hTTk.trans ((Finset.filter_subset _ _).trans hSout_sub), hTcard, ?_⟩
        intro c hcT
        have hcTk := hTTk hcT
        rcases Finset.mem_filter.mp hcTk with ⟨hcS, hce⟩
        have hzeq : zOf c = vfn k := eV.toEmbedding.injective (hce.trans (hv_eq k).symm)
        rw [← hzeq]
        exact (hzOf_spec c hcS).2
      have hreads : CliqueReads M G C j vfn :=
        cliqueReads_of_card (hR.2.2.1 C hC) hC j vfn hv_inj hv_out hcard
      have hUrec := eV.map_rec j vfn ⟨C, hreads⟩
      have hcomp : eV.toEmbedding ∘ vfn = tup := funext hv_eq
      rwa [hcomp] at hUrec
    let embOut : Fin ds.length ↪ V :=
      ⟨fun i => Sout.toList[i.1]'(by simpa [ds] using i.2), fun a b hab => by
        have hnd := Sout.nodup_toList
        have := (List.Nodup.getElem_inj_iff hnd).mp hab
        exact Fin.ext this⟩
    have hembOut_mem : ∀ i : Fin ds.length, embOut i ∈ C := fun i =>
      hSout_sub (Finset.mem_toList.mp (List.getElem_mem _))
    have hds_le_m : ds.length ≤ cliqueSize M := by
      have := hds_avail.1; unfold cliqueSize; omega
    obtain ⟨fC, hfC⟩ := exists_equiv_fin_extend_emb hC.card_eq hds_le_m embOut hembOut_mem
    refine ⟨⟨ds, hds_avail⟩, fC, ?_⟩
    intro i z hzC
    constructor
    · intro hadj
      have hmemS : (fC i).1 ∈ Sout := Finset.mem_filter.mpr ⟨(fC i).2, z, hzC, hadj⟩
      have hmemL : (fC i).1 ∈ Sout.toList := Finset.mem_toList.mpr hmemS
      rcases List.getElem_of_mem hmemL with ⟨idx, hidx_lt, hidx_eq⟩
      have hidx_ds : idx < ds.length := by simpa [ds] using hidx_lt
      have hi_eq : i = ⟨idx, by omega⟩ := by
        apply fC.injective
        apply Subtype.ext
        rw [hfC ⟨idx, hidx_ds⟩]
        exact hidx_eq.symm
      have hi_lt : i.1 < ds.length := by rw [hi_eq]; exact hidx_ds
      refine ⟨hi_lt, ?_⟩
      simp only [ds, List.getElem_map]
      have hget : Sout.toList[i.1]'(by simpa [ds] using hi_lt) = (fC i).1 := by
        have := hfC ⟨i.1, hi_lt⟩
        exact this.symm
      rw [hget, hzOf_eq (fC i).1 hmemS z hzC hadj]
    · rintro ⟨hi_lt, hget_eq⟩
      have hfi_eq : (fC i).1 = Sout.toList[i.1]'(by simpa [ds] using hi_lt) :=
        hfC ⟨i.1, hi_lt⟩
      have hmemS : (fC i).1 ∈ Sout := by
        rw [hfi_eq]; exact Finset.mem_toList.mp (List.getElem_mem _)
      simp only [ds, List.getElem_map] at hget_eq
      rw [← hfi_eq] at hget_eq
      have hzeq : zOf (fC i).1 = z := eV.toEmbedding.injective hget_eq
      rw [← hzeq]
      exact (hzOf_spec (fC i).1 hmemS).2
  -- Partition `V` into endpoints, clique vertices, and `Rest`.
  let RestPred : V → Prop := fun v =>
    ¬ IsEndpoint M G v ∧ ¬ ∃ C : Finset V, G.IsNClique (cliqueSize M) C ∧ v ∈ C
  let Rest : Type := { v : V // RestPred v }
  let GRest : SimpleGraph Rest := G.induce RestPred
  let colRest : Rest → Option Z := fun x =>
    if h : ∃ z : V, IsEndpoint M G z ∧ G.Adj x.1 z then some (eV (Classical.choose h)) else none
  have hnoK_Rest : ∀ K : Finset Rest, ¬ GRest.IsNClique (cliqueSize M) K := by
    intro K hK
    have hne : K.Nonempty := Finset.card_pos.mp (by rw [hK.card_eq]; omega)
    rcases hne with ⟨x, hxK⟩
    let C : Finset V := K.map (Function.Embedding.subtype _)
    have hC : G.IsNClique (cliqueSize M) C := by
      refine ⟨?_, by rw [Finset.card_map, hK.card_eq]⟩
      intro a ha b hb hab
      rcases Finset.mem_map.mp ha with ⟨u, hu, rfl⟩
      rcases Finset.mem_map.mp hb with ⟨v, hv, rfl⟩
      exact hK.1 hu hv (fun h => hab (congrArg Subtype.val h))
    exact x.2.2 ⟨C, hC, Finset.mem_map.mpr ⟨x, hxK, rfl⟩⟩
  have hnoM_Rest : ∀ (z0 : Z) (K : Finset Rest), GRest.IsNClique (cliqueSize M - 1) K →
      ¬ (∀ x ∈ K, colRest x = some z0) := by
    intro z0 K hK hcol
    have hne : K.Nonempty := Finset.card_pos.mp (by rw [hK.card_eq]; omega)
    rcases hne with ⟨x0, hx0K⟩
    have hx0_col := hcol x0 hx0K
    dsimp only [colRest] at hx0_col
    by_cases hex0 : ∃ z : V, IsEndpoint M G z ∧ G.Adj x0.1 z
    · simp only [hex0, ↓reduceDIte] at hx0_col
      let z := Classical.choose hex0
      have hz_spec : IsEndpoint M G z ∧ G.Adj x0.1 z := Classical.choose_spec hex0
      have hz_ev : eV z = z0 := Option.some.inj hx0_col
      have hadj_all : ∀ x ∈ K, G.Adj x.1 z := by
        intro x hxK
        have hxc := hcol x hxK
        dsimp only [colRest] at hxc
        by_cases hex : ∃ z' : V, IsEndpoint M G z' ∧ G.Adj x.1 z'
        · simp only [hex, ↓reduceDIte] at hxc
          have heq : Classical.choose hex = z :=
            eV.toEmbedding.injective ((Option.some.inj hxc).trans hz_ev.symm)
          rw [← heq]
          exact (Classical.choose_spec hex).2
        · simp [hex] at hxc
      let C : Finset V := insert z (K.map (Function.Embedding.subtype _))
      have hz_nmem : z ∉ K.map (Function.Embedding.subtype _) := by
        intro hmem
        rcases Finset.mem_map.mp hmem with ⟨x, _, hxz⟩
        dsimp only [Function.Embedding.coe_subtype] at hxz
        exact x.2.1 (hxz ▸ hz_spec.1)
      have hC : G.IsNClique (cliqueSize M) C := by
        refine ⟨?_, ?_⟩
        · intro a ha b hb hab
          rcases Finset.mem_insert.mp ha with rfl | ha'
          · rcases Finset.mem_insert.mp hb with rfl | hb'
            · exact absurd rfl hab
            · rcases Finset.mem_map.mp hb' with ⟨y, hy, rfl⟩
              exact (hadj_all y hy).symm
          · rcases Finset.mem_map.mp ha' with ⟨x, hx, rfl⟩
            rcases Finset.mem_insert.mp hb with rfl | hb'
            · exact hadj_all x hx
            · rcases Finset.mem_map.mp hb' with ⟨y, hy, rfl⟩
              exact hK.1 hx hy (fun h => hab (congrArg Subtype.val h))
        · rw [Finset.card_insert_of_notMem hz_nmem, Finset.card_map, hK.card_eq]; omega
      exact isEndpoint_not_mem_clique hR hC hz_spec.1 (Finset.mem_insert_self _ _)
    · simp [hex0] at hx0_col
  obtain ⟨fW, hfW_col⟩ := embed_validColored_into_W hm GRest colRest hnoK_Rest hnoM_Rest
  -- Extract canonical clique data for every `m`-clique via choice.
  let dOf : ∀ C : Finset V, G.IsNClique (cliqueSize M) C → { ds : List Z // AvailDist M U ds } :=
    fun C hC => Classical.choose (hClqData C hC)
  let fOf : ∀ C : Finset V, (hC : G.IsNClique (cliqueSize M) C) → Fin (cliqueSize M) ≃ C :=
    fun C hC => Classical.choose (Classical.choose_spec (hClqData C hC))
  have hfOf_spec : ∀ C (hC : G.IsNClique (cliqueSize M) C) (i : Fin (cliqueSize M)) (z : V), z ∉ C →
      (G.Adj (fOf C hC i).1 z ↔ ∃ h : i.1 < (dOf C hC).1.length, (dOf C hC).1[i.1]'h = eV z) :=
    fun C hC => Classical.choose_spec (Classical.choose_spec (hClqData C hC))
  -- Define the embedding `φ : V → JV M U`.
  let φ : V → JV M U := fun v =>
    if h1 : IsEndpoint M G v then JV.pt (eV v)
    else if h2 : ∃ C : Finset V, G.IsNClique (cliqueSize M) C ∧ v ∈ C then
      let C := Classical.choose h2
      let hC := (Classical.choose_spec h2).1
      let hvC := (Classical.choose_spec h2).2
      JV.clq (dOf C hC) (copyOf C) ((fOf C hC).symm ⟨v, hvC⟩)
    else JV.w (fW ⟨v, ⟨h1, h2⟩⟩)
  have hφ_end : ∀ {v}, IsEndpoint M G v → φ v = JV.pt (eV v) := fun h => by simp [φ, h]
  have hφ_clq : ∀ {v C} (hC : G.IsNClique (cliqueSize M) C) (hvC : v ∈ C),
      φ v = JV.clq (dOf C hC) (copyOf C) ((fOf C hC).symm ⟨v, hvC⟩) := by
    intro v C hC hvC
    have h1 : ¬ IsEndpoint M G v := fun he => isEndpoint_not_mem_clique hR hC he hvC
    have h2 : ∃ C' : Finset V, G.IsNClique (cliqueSize M) C' ∧ v ∈ C' := ⟨C, hC, hvC⟩
    simp only [φ, h1, h2, ↓reduceDIte]
    have hCeq : Classical.choose h2 = C := by
      by_contra hne
      exact Finset.disjoint_left.mp (hR.1 _ C (Classical.choose_spec h2).1 hC hne)
        (Classical.choose_spec h2).2 hvC
    generalize_proofs hp1 hp2
    revert hp1 hp2
    rw [hCeq]
    intro hp1 hp2
    rfl
  have hφ_rest : ∀ {v} (hv : RestPred v), φ v = JV.w (fW ⟨v, hv⟩) := fun hv => by
    simp [φ, hv.1, hv.2]
  have hφ_inj : Function.Injective φ := by
    intro u v huv
    by_cases hu1 : IsEndpoint M G u
    · rw [hφ_end hu1] at huv
      by_cases hv1 : IsEndpoint M G v
      · rw [hφ_end hv1] at huv
        exact eV.toEmbedding.injective (JV.pt.inj huv)
      · by_cases hv2 : ∃ C, G.IsNClique (cliqueSize M) C ∧ v ∈ C
        · rcases hv2 with ⟨C, hC, hvC⟩; rw [hφ_clq hC hvC] at huv; cases huv
        · rw [hφ_rest ⟨hv1, hv2⟩] at huv; cases huv
    · by_cases hu2 : ∃ C, G.IsNClique (cliqueSize M) C ∧ u ∈ C
      · rcases hu2 with ⟨C₁, hC1, huC1⟩
        rw [hφ_clq hC1 huC1] at huv
        by_cases hv1 : IsEndpoint M G v
        · rw [hφ_end hv1] at huv; cases huv
        · by_cases hv2 : ∃ C, G.IsNClique (cliqueSize M) C ∧ v ∈ C
          · rcases hv2 with ⟨C₂, hC2, hvC2⟩
            rw [hφ_clq hC2 hvC2] at huv
            have hcopy : copyOf C₁ = copyOf C₂ := (JV.clq.inj huv).2.1
            have hCeq : C₁ = C₂ := hcopy_inj hcopy
            subst hCeq
            have hi : (fOf C₁ hC1).symm ⟨u, huC1⟩ = (fOf C₁ hC1).symm ⟨v, hvC2⟩ :=
              (JV.clq.inj huv).2.2
            exact congrArg Subtype.val ((fOf C₁ hC1).symm.injective hi)
          · rw [hφ_rest ⟨hv1, hv2⟩] at huv; cases huv
      · rw [hφ_rest ⟨hu1, hu2⟩] at huv
        by_cases hv1 : IsEndpoint M G v
        · rw [hφ_end hv1] at huv; cases huv
        · by_cases hv2 : ∃ C, G.IsNClique (cliqueSize M) C ∧ v ∈ C
          · rcases hv2 with ⟨C, hC, hvC⟩; rw [hφ_clq hC hvC] at huv; cases huv
          · rw [hφ_rest ⟨hv1, hv2⟩] at huv
            exact congrArg Subtype.val (fW.injective (JV.w.inj huv))
  have hφ_adj : ∀ u v : V, (JGraph M U).Adj (φ u) (φ v) ↔ G.Adj u v := by
    have hsym : ∀ u v : V,
        (IsEndpoint M G u → ¬ IsEndpoint M G v →
          ((JGraph M U).Adj (φ u) (φ v) ↔ G.Adj u v)) := by
      intro u v hu1 hv1
      rw [hφ_end hu1]
      by_cases hv2 : ∃ C, G.IsNClique (cliqueSize M) C ∧ v ∈ C
      · rcases hv2 with ⟨C, hC, hvC⟩
        rw [hφ_clq hC hvC]
        have hu_out : u ∉ C := isEndpoint_not_mem_clique hR hC hu1
        change (∃ h : ((fOf C hC).symm ⟨v, hvC⟩).1 < (dOf C hC).1.length,
          (dOf C hC).1[((fOf C hC).symm ⟨v, hvC⟩).1]'h = eV u) ↔ G.Adj u v
        rw [← hfOf_spec C hC ((fOf C hC).symm ⟨v, hvC⟩) u hu_out]
        simp [SimpleGraph.adj_comm]
      · rw [hφ_rest ⟨hv1, hv2⟩]
        change WCol (fW ⟨v, ⟨hv1, hv2⟩⟩) = some (eV u) ↔ G.Adj u v
        rw [hfW_col ⟨v, ⟨hv1, hv2⟩⟩]
        dsimp only [colRest]
        split_ifs with hex
        · constructor
          · intro hEq
            have heq : Classical.choose hex = u := eV.toEmbedding.injective (Option.some.inj hEq)
            exact (heq ▸ (Classical.choose_spec hex).2).symm
          · intro hadj
            have hspec := Classical.choose_spec hex
            have heq : Classical.choose hex = u :=
              hR.2.2.2.2.2.1 v (Classical.choose hex) u hspec.1 hu1 hspec.2 hadj.symm
            rw [heq]
        · constructor
          · intro h; simp at h
          · intro hadj; exact absurd ⟨u, hu1, hadj.symm⟩ hex
    intro u v
    by_cases hu1 : IsEndpoint M G u
    · by_cases hv1 : IsEndpoint M G v
      · rw [hφ_end hu1, hφ_end hv1]
        exact ⟨fun h => absurd h (by simp [JGraph, JAdj]), fun h => absurd h (hR.2.2.2.2.1 u v hu1 hv1)⟩
      · exact hsym u v hu1 hv1
    · by_cases hv1 : IsEndpoint M G v
      · rw [SimpleGraph.adj_comm, SimpleGraph.adj_comm (G := G)]
        exact hsym v u hv1 hu1
      · by_cases hu2 : ∃ C, G.IsNClique (cliqueSize M) C ∧ u ∈ C
        · rcases hu2 with ⟨C₁, hC1, huC1⟩
          rw [hφ_clq hC1 huC1]
          by_cases hv2 : ∃ C, G.IsNClique (cliqueSize M) C ∧ v ∈ C
          · rcases hv2 with ⟨C₂, hC2, hvC2⟩
            rw [hφ_clq hC2 hvC2]
            by_cases hCeq : C₁ = C₂
            · subst hCeq
              change (dOf C₁ hC1 = dOf C₁ hC1 ∧ copyOf C₁ = copyOf C₁ ∧
                (fOf C₁ hC1).symm ⟨u, huC1⟩ ≠ (fOf C₁ hC1).symm ⟨v, hvC2⟩) ↔ G.Adj u v
              simp only [true_and, ne_eq, EmbeddingLike.apply_eq_iff_eq, Subtype.mk.injEq]
              exact ⟨fun hne => hC1.1 huC1 hvC2 hne, fun hadj => hadj.ne⟩
            · have hdisj : Disjoint C₁ C₂ := hR.1 C₁ C₂ hC1 hC2 hCeq
              have hne_copy : copyOf C₁ ≠ copyOf C₂ := fun h => hCeq (hcopy_inj h)
              exact ⟨fun h => absurd h.2.1 hne_copy, fun hadj => absurd hadj (hR.2.1 C₁ C₂ hC1 hC2 hdisj u huC1 v hvC2)⟩
          · rw [hφ_rest ⟨hv1, hv2⟩]
            have hv_out : v ∉ C₁ := fun hvC1 => hv2 ⟨C₁, hC1, hvC1⟩
            exact ⟨fun h => absurd h (by simp [JGraph, JAdj]),
              fun hadj => absurd ⟨C₁, hC1, hv_out, u, huC1, hadj⟩ hv1⟩
        · rw [hφ_rest ⟨hu1, hu2⟩]
          by_cases hv2 : ∃ C, G.IsNClique (cliqueSize M) C ∧ v ∈ C
          · rcases hv2 with ⟨C₂, hC2, hvC2⟩
            rw [hφ_clq hC2 hvC2]
            have hu_out : u ∉ C₂ := fun huC2 => hu2 ⟨C₂, hC2, huC2⟩
            exact ⟨fun h => absurd h (by simp [JGraph, JAdj]),
              fun hadj => absurd ⟨C₂, hC2, hu_out, v, hvC2, hadj.symm⟩ hu1⟩
          · rw [hφ_rest ⟨hv1, hv2⟩]
            exact fW.map_rel_iff
  exact ⟨⟨⟨φ, hφ_inj⟩, fun {u v} => hφ_adj u v⟩⟩

/-- **Section 5.2 (Main Theorem, Positive Direction)**: If `InfRun M` is countable, then the finite
connected forbidden set `encodeMachine M` admits a countable strong universal graph. -/
theorem hasStrongUniversal_encodeMachine (M : CounterMachine)
    (hCnt : Countable (InfRun M)) :
    HasStrongUniversal (encodeMachine M) := by
  classical
  obtain ⟨U_V, hUcnt, U, hUcomp, hUuniv⟩ := exists_universal_recordSystem M hCnt
  refine ⟨JV M U, JGraph M U, inferInstance, JGraph_avoidsFin M U hUcomp, ?_⟩
  intro V _ G hG
  have hR : SatisfiesRules M G := (avoidsFin_encodeMachine_iff M G).mp hG
  obtain ⟨eV⟩ := hUuniv V (readRecordSystem M G) (compatible_readRecordSystem M hR)
  exact embed_into_JGraph M U G hR eV

/-! #### Minimal Encoding Graph `minEncodeGraph` and Obstruction -/

/-- Out-edge distribution list for a single record `(j, tup)`: repeats `tup k` exactly `weight M j k`
times for each field `k`. -/
def recDist (M : CounterMachine) {Z : Type} (j : Fin M.arrows.length)
    (tup : Fin (recArity M j) → Z) : List Z :=
  (List.finRange (recArity M j)).flatMap fun k => List.replicate (weight M j k) (tup k)

private lemma recDist_length (M : CounterMachine) {Z : Type} (j : Fin M.arrows.length)
    (tup : Fin (recArity M j) → Z) :
    (recDist M j tup).length = outEdgeBound M := by
  unfold recDist
  rw [List.length_flatMap]
  have hmap : ((List.finRange (recArity M j)).map (fun k => (List.replicate (weight M j k) (tup k)).length)) =
      (List.finRange (recArity M j)).map (weight M j) := by
    apply List.map_congr_left
    intro k _; simp
  rw [hmap]
  have hsum : ((List.finRange (recArity M j)).map (weight M j)).sum =
      ∑ k : Fin (recArity M j), weight M j k := by
    have : (Finset.univ : Finset (Fin (recArity M j))).val = (List.finRange (recArity M j) : Multiset _) := by
      ext k
      simp [List.count_finRange]
    rw [Finset.sum, this, Multiset.map_coe, Multiset.sum_coe]
  rw [hsum]
  exact sum_weight M j

private lemma recDist_count (M : CounterMachine) {Z : Type} [DecidableEq Z]
    (j : Fin M.arrows.length) (tup : Fin (recArity M j) → Z) (hinj : Function.Injective tup)
    (z : Z) :
    (recDist M j tup).count z =
      if h : ∃ k : Fin (recArity M j), tup k = z then weight M j (Classical.choose h) else 0 := by
  classical
  have hflat : ∀ (l : List (Fin (recArity M j))),
      (l.flatMap fun k => List.replicate (weight M j k) (tup k)).count z =
        (l.map fun k => if tup k = z then weight M j k else 0).sum := by
    intro l
    induction l with
    | nil => simp
    | cons k ks ih =>
      simp only [List.flatMap_cons, List.count_append, List.map_cons, List.sum_cons, ih]
      congr 1
      by_cases hk : tup k = z
      · simp [hk]
      · simp [hk, List.count_replicate]
  unfold recDist
  rw [hflat]
  have hsum : ((List.finRange (recArity M j)).map (fun k => if tup k = z then weight M j k else 0)).sum =
      ∑ k : Fin (recArity M j), (if tup k = z then weight M j k else 0) := by
    have : (Finset.univ : Finset (Fin (recArity M j))).val = (List.finRange (recArity M j) : Multiset _) := by
      ext k; simp [List.count_finRange]
    rw [Finset.sum, this, Multiset.map_coe, Multiset.sum_coe]
  rw [hsum]
  by_cases hex : ∃ k : Fin (recArity M j), tup k = z
  · simp only [hex, ↓reduceDIte]
    let k₀ := Classical.choose hex
    have hk₀ : tup k₀ = z := Classical.choose_spec hex
    rw [Finset.sum_eq_single k₀]
    · simp [k₀, hk₀]
    · intro k _ hne
      have : tup k ≠ z := fun h => hne (hinj (h.trans hk₀.symm))
      simp [this]
    · intro h; exact absurd (Finset.mem_univ k₀) h
  · simp only [hex, ↓reduceDIte]
    apply Finset.sum_eq_zero
    intro k _
    have : tup k ≠ z := fun h => hex ⟨k, h⟩
    simp [this]

private lemma recDist_unique (M : CounterMachine) {Z : Type} [DecidableEq Z]
    {j₁ j₂ : Fin M.arrows.length} {tup₁ : Fin (recArity M j₁) → Z} {tup₂ : Fin (recArity M j₂) → Z}
    (hinj₁ : Function.Injective tup₁) (hinj₂ : Function.Injective tup₂)
    (hcnt : ∀ k₂ : Fin (recArity M j₂), weight M j₂ k₂ ≤ (recDist M j₁ tup₁).count (tup₂ k₂)) :
    ∃ h : j₂ = j₁, ∀ k₂ : Fin (recArity M j₂), tup₂ k₂ = tup₁ (k₂.cast (congrArg (recArity M) h)) := by
  classical
  have hex : ∀ k₂ : Fin (recArity M j₂), ∃ k₁ : Fin (recArity M j₁), tup₁ k₁ = tup₂ k₂ := by
    intro k₂
    have hpos := Nat.lt_of_lt_of_le (weight_pos M j₂ k₂) (hcnt k₂)
    rw [recDist_count M j₁ tup₁ hinj₁ (tup₂ k₂)] at hpos
    by_contra hnone
    simp [hnone] at hpos
  choose eFun heFun using hex
  have he_inj : Function.Injective eFun := by
    intro a b hab
    exact hinj₂ ((heFun a).symm.trans (by rw [hab]; exact heFun b))
  have hle_w : ∀ k₂ : Fin (recArity M j₂), weight M j₂ k₂ ≤ weight M j₁ (eFun k₂) := by
    intro k₂
    have h := hcnt k₂
    rw [recDist_count M j₁ tup₁ hinj₁ (tup₂ k₂)] at h
    have hexk : ∃ k₁, tup₁ k₁ = tup₂ k₂ := ⟨eFun k₂, heFun k₂⟩
    simp only [hexk, ↓reduceDIte] at h
    have hch : Classical.choose hexk = eFun k₂ :=
      hinj₁ ((Classical.choose_spec hexk).trans (heFun k₂).symm)
    rwa [← hch]
  have hsum_eq : ∑ k₂ : Fin (recArity M j₂), weight M j₁ (eFun k₂) = outEdgeBound M := by
    apply le_antisymm
    · calc ∑ k₂ : Fin (recArity M j₂), weight M j₁ (eFun k₂)
          = ∑ k₁ ∈ Finset.univ.image eFun, weight M j₁ k₁ :=
            (Finset.sum_image (fun a _ b _ h => he_inj h)).symm
        _ ≤ ∑ k₁ : Fin (recArity M j₁), weight M j₁ k₁ :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
        _ = outEdgeBound M := sum_weight M j₁
    · calc outEdgeBound M
          = ∑ k₂ : Fin (recArity M j₂), weight M j₂ k₂ := (sum_weight M j₂).symm
        _ ≤ ∑ k₂ : Fin (recArity M j₂), weight M j₁ (eFun k₂) :=
            Finset.sum_le_sum (fun k₂ _ => hle_w k₂)
  have he_surj : Function.Surjective eFun := by
    intro k₁
    by_contra hnot
    have hnot_mem : k₁ ∉ Finset.univ.image eFun := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨k₂, _, hk⟩
      exact hnot ⟨k₂, hk⟩
    have hsub : Finset.univ.image eFun ⊆ Finset.univ.erase k₁ :=
      Finset.subset_iff.mpr (fun x hx => Finset.mem_erase.mpr ⟨fun h => hnot_mem (h ▸ hx), Finset.mem_univ _⟩)
    have hlt : ∑ x ∈ Finset.univ.image eFun, weight M j₁ x < outEdgeBound M := by
      calc ∑ x ∈ Finset.univ.image eFun, weight M j₁ x
          ≤ ∑ x ∈ Finset.univ.erase k₁, weight M j₁ x :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
        _ < ∑ x ∈ Finset.univ.erase k₁, weight M j₁ x + weight M j₁ k₁ :=
            Nat.lt_add_of_pos_right (weight_pos M j₁ k₁)
        _ = ∑ x : Fin (recArity M j₁), weight M j₁ x :=
            Finset.sum_erase_add _ _ (Finset.mem_univ k₁)
        _ = outEdgeBound M := sum_weight M j₁
    have heq : ∑ x ∈ Finset.univ.image eFun, weight M j₁ x = outEdgeBound M := by
      rw [Finset.sum_image (fun a _ b _ h => he_inj h)]
      exact hsum_eq
    omega
  have hw_eq : ∀ k₂ : Fin (recArity M j₂), weight M j₂ k₂ = weight M j₁ (eFun k₂) := by
    intro k₂
    by_contra hne
    have hlt_k : weight M j₂ k₂ < weight M j₁ (eFun k₂) := lt_of_le_of_ne (hle_w k₂) hne
    have hlt_sum : ∑ x : Fin (recArity M j₂), weight M j₂ x <
        ∑ x : Fin (recArity M j₂), weight M j₁ (eFun x) :=
      Finset.sum_lt_sum (fun x _ => hle_w x) ⟨k₂, Finset.mem_univ _, hlt_k⟩
    rw [sum_weight M j₂, hsum_eq] at hlt_sum
    exact Nat.lt_irrefl _ hlt_sum
  rcases weight_equiv_unique (Equiv.ofBijective eFun ⟨he_inj, he_surj⟩) hw_eq with ⟨hj, hid⟩
  subst hj
  refine ⟨rfl, fun k₂ => ?_⟩
  have hkeq : eFun k₂ = k₂ := Fin.ext (hid k₂)
  rw [← heFun k₂, hkeq]
  rfl

lemma availDist_recDist (M : CounterMachine) {Z : Type} [DecidableEq Z]
    (S : RecordSystem M Z) {j : Fin M.arrows.length} {tup : Fin (recArity M j) → Z}
    (hrec : S.hasRec j tup) : AvailDist M S (recDist M j tup) := by
  refine ⟨by rw [recDist_length], ?_⟩
  intro j' tup' hinj' hcnt
  rcases recDist_unique M (S.inj j tup hrec) hinj' hcnt with ⟨hj, hall⟩
  subst hj
  have htup : tup' = tup := funext (fun k => by simpa using hall k)
  rwa [htup]

/-- Vertex set of `minEncodeGraph M S`: the independent set `Z` together with one `K_m` clique per
record in `S`. -/
abbrev MinV (M : CounterMachine) {Z : Type} (S : RecordSystem M Z) : Type :=
  Z ⊕ ({ p : Σ j : Fin M.arrows.length, Fin (recArity M j) → Z // S.hasRec p.1 p.2 } ×
    Fin (cliqueSize M))

/-- Adjacency of `minEncodeGraph M S`: each record clique is a `K_m` whose first `N` vertices
connect to the record's fields with multiplicities `weight M j k`. -/
def minEncodeAdj (M : CounterMachine) {Z : Type} (S : RecordSystem M Z) :
    MinV M S → MinV M S → Prop
  | .inr (p₁, i₁), .inr (p₂, i₂) => p₁ = p₂ ∧ i₁ ≠ i₂
  | .inr (p, i), .inl z => ∃ h : i.1 < (recDist M p.1.1 p.1.2).length, (recDist M p.1.1 p.1.2)[i.1]'h = z
  | .inl z, .inr (p, i) => ∃ h : i.1 < (recDist M p.1.1 p.1.2).length, (recDist M p.1.1 p.1.2)[i.1]'h = z
  | .inl _, .inl _ => False

/-- Minimal encoding graph for a record system `S`: `Z` plus one `K_m` clique per record of `S`. -/
def minEncodeGraph (M : CounterMachine) {Z : Type} (S : RecordSystem M Z) :
    SimpleGraph (MinV M S) where
  Adj := minEncodeAdj M S
  symm := ⟨by
    intro u v h
    cases u <;> cases v <;> simp only [minEncodeAdj] at h ⊢
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by
    intro u h
    cases u <;> simp only [minEncodeAdj] at h
    exact h.2 rfl⟩

/-- `minEncodeGraph M S` embeds as an induced subgraph into `JGraph M S`. -/
private def minEncodeGraph_embed_JGraph (M : CounterMachine) {Z : Type} [DecidableEq Z]
    (S : RecordSystem M Z) : minEncodeGraph M S ↪g JGraph M S where
  toFun
    | .inl z => JV.pt z
    | .inr (p, i) => JV.clq ⟨recDist M p.1.1 p.1.2, availDist_recDist M S p.2⟩ 0 i
  inj' := by
    intro a b hab
    cases a with
    | inl z₁ =>
      cases b with
      | inl z₂ => exact congrArg Sum.inl (JV.pt.inj hab)
      | inr q => cases hab
    | inr p₁ =>
      cases b with
      | inl z₂ => cases hab
      | inr p₂ =>
        rcases p₁ with ⟨⟨⟨j₁, tup₁⟩, h1⟩, i₁⟩
        rcases p₂ with ⟨⟨⟨j₂, tup₂⟩, h2⟩, i₂⟩
        rcases JV.clq.inj hab with ⟨hd, _, hi⟩
        have hdist : recDist M j₁ tup₁ = recDist M j₂ tup₂ := congrArg Subtype.val hd
        have hcnt : ∀ k₂ : Fin (recArity M j₂), weight M j₂ k₂ ≤ (recDist M j₁ tup₁).count (tup₂ k₂) := by
          intro k₂
          rw [hdist, recDist_count M j₂ tup₂ (S.inj j₂ tup₂ h2) (tup₂ k₂)]
          have hex : ∃ k, tup₂ k = tup₂ k₂ := ⟨k₂, rfl⟩
          simp only [hex, ↓reduceDIte]
          have hch : Classical.choose hex = k₂ := (S.inj j₂ tup₂ h2) (Classical.choose_spec hex)
          rw [hch]
        rcases recDist_unique M (S.inj j₁ tup₁ h1) (S.inj j₂ tup₂ h2) hcnt with ⟨hj, hall⟩
        subst hj
        have htup : tup₂ = tup₁ := funext (fun k => by simpa using hall k)
        subst htup
        subst hi
        rfl
  map_rel_iff' := by
    intro a b
    cases a with
    | inl z₁ =>
      cases b with
      | inl z₂ => simp [minEncodeGraph, minEncodeAdj, JGraph, JAdj]
      | inr p₂ =>
        rcases p₂ with ⟨p₂, i₂⟩
        rfl
    | inr p₁ =>
      cases b with
      | inl z₂ =>
        rcases p₁ with ⟨p₁, i₁⟩
        rfl
      | inr p₂ =>
        rcases p₁ with ⟨⟨⟨j₁, tup₁⟩, h1⟩, i₁⟩
        rcases p₂ with ⟨⟨⟨j₂, tup₂⟩, h2⟩, i₂⟩
        let RecSub := { p : Σ j : Fin M.arrows.length, Fin (recArity M j) → Z // S.hasRec p.1 p.2 }
        change (⟨recDist M j₁ tup₁, availDist_recDist M S h1⟩ =
            (⟨recDist M j₂ tup₂, availDist_recDist M S h2⟩ : { ds : List Z // AvailDist M S ds }) ∧
            (0 : ℕ) = 0 ∧ i₁ ≠ i₂) ↔
            ((⟨⟨j₁, tup₁⟩, h1⟩ : RecSub) = (⟨⟨j₂, tup₂⟩, h2⟩ : RecSub) ∧ i₁ ≠ i₂)
        constructor
        · rintro ⟨hd, _, hi⟩
          have hdist : recDist M j₁ tup₁ = recDist M j₂ tup₂ := congrArg Subtype.val hd
          have hcnt : ∀ k₂ : Fin (recArity M j₂), weight M j₂ k₂ ≤ (recDist M j₁ tup₁).count (tup₂ k₂) := by
            intro k₂
            rw [hdist, recDist_count M j₂ tup₂ (S.inj j₂ tup₂ h2) (tup₂ k₂)]
            have hex : ∃ k, tup₂ k = tup₂ k₂ := ⟨k₂, rfl⟩
            simp only [hex, ↓reduceDIte]
            have hch : Classical.choose hex = k₂ := (S.inj j₂ tup₂ h2) (Classical.choose_spec hex)
            rw [hch]
          rcases recDist_unique M (S.inj j₁ tup₁ h1) (S.inj j₂ tup₂ h2) hcnt with ⟨hj, hall⟩
          subst hj
          have htup : tup₂ = tup₁ := funext (fun k => by simpa using hall k)
          subst htup
          exact ⟨rfl, hi⟩
        · rintro ⟨hp, hi⟩
          cases hp
          exact ⟨rfl, rfl, hi⟩

/-- `minEncodeGraph M S` avoids `encodeMachine M` whenever `S` is compatible with `M`. -/
lemma minEncodeGraph_avoidsFin (M : CounterMachine) {Z : Type} (S : RecordSystem M Z)
    (hS : Compatible M S) :
    AvoidsFin (encodeMachine M) (minEncodeGraph M S) := by
  classical
  exact avoidsFin_of_embedding (minEncodeGraph_embed_JGraph M S) (JGraph_avoidsFin M S hS)

/-- Every record of `S` is read back in `readRecordSystem M (minEncodeGraph M S)` via `Sum.inl`. -/
def minEncodeGraph_recordEmb (M : CounterMachine) {Z : Type} (S : RecordSystem M Z) :
    RecordEmb M S (readRecordSystem M (minEncodeGraph M S)) where
  toEmbedding := ⟨Sum.inl, Sum.inl_injective⟩
  map_rec := by
    classical
    intro j tup hrec
    let p : { p : Σ j : Fin M.arrows.length, Fin (recArity M j) → Z // S.hasRec p.1 p.2 } :=
      ⟨⟨j, tup⟩, hrec⟩
    let C : Finset (MinV M S) := Finset.univ.image (fun i : Fin (cliqueSize M) => Sum.inr (p, i))
    have hC : (minEncodeGraph M S).IsNClique (cliqueSize M) C := by
      refine ⟨?_, ?_⟩
      · intro a ha b hb hab
        rcases Finset.mem_image.mp ha with ⟨i₁, _, rfl⟩
        rcases Finset.mem_image.mp hb with ⟨i₂, _, rfl⟩
        exact ⟨rfl, fun h => hab (congrArg (fun i => Sum.inr (p, i)) h)⟩
      · rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj (Sum.inr.inj h)).2),
          Finset.card_univ, Fintype.card_fin]
    have h2a : ∀ c ∈ C, ∀ z₁ z₂, z₁ ∉ C → z₂ ∉ C →
        (minEncodeGraph M S).Adj c z₁ → (minEncodeGraph M S).Adj c z₂ → z₁ = z₂ := by
      intro c hc z₁ z₂ hz1 hz2 ha1 ha2
      rcases Finset.mem_image.mp hc with ⟨i, _, rfl⟩
      cases z₁ with
      | inl w₁ =>
        cases z₂ with
        | inl w₂ =>
          rcases ha1 with ⟨h1, rfl⟩
          rcases ha2 with ⟨h2, rfl⟩
          rfl
        | inr q₂ =>
          rcases q₂ with ⟨q₂, j₂⟩
          rcases ha2 with ⟨hp, _⟩
          exact absurd (Finset.mem_image.mpr ⟨j₂, Finset.mem_univ _, by rw [hp]⟩) hz2
      | inr q₁ =>
        rcases q₁ with ⟨q₁, j₁⟩
        rcases ha1 with ⟨hp, _⟩
        exact absurd (Finset.mem_image.mpr ⟨j₁, Finset.mem_univ _, by rw [hp]⟩) hz1
    have hout : ∀ k : Fin (recArity M j), (Sum.inl (tup k) : MinV M S) ∉ C := by
      intro k hmem
      rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
      cases hi
    have hcard : ∀ k : Fin (recArity M j),
        ∃ T : Finset (MinV M S), T ⊆ C ∧ T.card = weight M j k ∧
          ∀ c ∈ T, (minEncodeGraph M S).Adj c (Sum.inl (tup k)) := by
      intro k
      let ds := recDist M j tup
      have hds_len : ds.length = outEdgeBound M := recDist_length M j tup
      let I : Finset (Fin ds.length) :=
        (Finset.univ : Finset (Fin ds.length)).filter (fun i => ds[i.1]'i.2 = tup k)
      have hIcard : I.card = weight M j k := by
        rw [card_filter_fin_eq_count ds (tup k), recDist_count M j tup (S.inj j tup hrec) (tup k)]
        have hex : ∃ k', tup k' = tup k := ⟨k, rfl⟩
        simp only [hex, ↓reduceDIte]
        have hch : Classical.choose hex = k := (S.inj j tup hrec) (Classical.choose_spec hex)
        rw [hch]
      let g : Fin ds.length → MinV M S := fun i =>
        Sum.inr (p, ⟨i.1, by unfold cliqueSize; omega⟩)
      have hginj : Function.Injective g := by
        intro a b hab
        have := congrArg Fin.val (Prod.mk.inj (Sum.inr.inj hab)).2
        exact Fin.ext this
      refine ⟨I.image g, ?_, ?_, ?_⟩
      · intro c hc
        rcases Finset.mem_image.mp hc with ⟨i, _, rfl⟩
        exact Finset.mem_image.mpr ⟨⟨i.1, by unfold cliqueSize; omega⟩, Finset.mem_univ _, rfl⟩
      · rw [Finset.card_image_of_injective _ hginj, hIcard]
      · intro c hc
        rcases Finset.mem_image.mp hc with ⟨i, hi, rfl⟩
        exact ⟨i.2, (Finset.mem_filter.mp hi).2⟩
    exact ⟨C, cliqueReads_of_card h2a hC j (Sum.inl ∘ tup)
      (Sum.inl_injective.comp (S.inj j tup hrec)) hout hcard⟩

/-- **Section 5.2 (Main Theorem, Negative Direction)**: If `M` admits `2^{ℵ₀}` infinite runs with
pairwise distinct arrow streams, then `encodeMachine M` does not even admit a countable weak
universal graph. -/
theorem not_hasWeakUniversal_encodeMachine (M : CounterMachine)
    (runs : (ℕ → Bool) → InfRun M)
    (hinj : Function.Injective (fun β => (runs β).arr)) :
    ¬ HasWeakUniversal (encodeMachine M) := by
  rintro ⟨U_V, U_G, hUcnt, hUav, hUuniv⟩
  have hUcomp : Compatible M (readRecordSystem M U_G) :=
    compatible_readRecordSystem M ((avoidsFin_encodeMachine_iff M U_G).mp hUav)
  refine no_universal_recordSystem_of_runs M runs hinj ⟨U_V, hUcnt, readRecordSystem M U_G, hUcomp, ?_⟩
  intro β
  let S := infRunRecordSystem M (runs β)
  have hScomp : Compatible M S := compatible_infRunRecordSystem M (runs β)
  have : Countable (MinV M S) := inferInstance
  obtain ⟨fCopy⟩ := hUuniv (MinV M S) (minEncodeGraph M S) (minEncodeGraph_avoidsFin M S hScomp)
  exact ⟨(recordEmbOfCopy M fCopy).comp (minEncodeGraph_recordEmb M S)⟩

end UniversalGraphJ

end CFree
