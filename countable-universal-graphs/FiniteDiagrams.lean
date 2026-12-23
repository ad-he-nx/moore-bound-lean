module

public import Init

@[expose] public section


/-!
# On the Existence of Countable Universal Graphs

Lean 4.35.0-rc4. No external packages are required.
Run `lean FiniteDiagrams.lean` in the directory containing this file.

The main entry points are `FiniteDiagrams.solution` for the two conditions of Theorem 1
and `FiniteDiagrams.Abstract.wellOrder_criterion` for the well-order criterion in Section 2.2.
The optimal-family results are `theorem5`, `root_countable` and `continuum_case`.
This file covers the criterion and the construction of the hosts in Sections 1–3.
-/

set_option autoImplicit false

namespace FiniteDiagrams

/-! ## Graphs, induced embeddings and finite labelled diagrams -/

section
open Classical
noncomputable section

/-! A pairing with a lower bound, used for coding and fair scheduling. -/
def pair (x y : Nat) : Nat := (x+y)*(x+y) + x
theorem pair_left (x y : Nat) : x ≤ pair x y := by unfold pair; omega

theorem pair_lt {x y a b : Nat} (h : x+y < a+b) : pair x y < pair a b := by
  have hh := Nat.mul_le_mul h h
  change (x+y+1)*(x+y+1) ≤ (a+b)*(a+b) at hh
  rw [Nat.mul_succ, Nat.succ_mul] at hh
  unfold pair
  omega

theorem pair_inj {x y a b : Nat} (h : pair x y = pair a b) : x = a ∧ y = b := by
  have h₁ : ¬ x+y < a+b := fun l => (Nat.ne_of_lt (pair_lt l)) h
  have h₂ : ¬ a+b < x+y := fun l => (Nat.ne_of_lt (pair_lt l)) h.symm
  have e : x+y = a+b := by omega
  unfold pair at h
  rw [e] at h
  omega

def word : List Nat → Nat
  | [] => 0
  | x :: xs => pair x (word xs) + 1

theorem word_inj {s t : List Nat} (h : word s = word t) : s = t := by
  induction s generalizing t with
  | nil => cases t <;> simp_all [word]
  | cons a s ih =>
    cases t with
    | nil => simp [word] at h
    | cons b t =>
      obtain ⟨rfl, e⟩ := pair_inj (Nat.succ.inj h)
      rw [ih e]

/-- Every coded object is scheduled arbitrarily late. -/
theorem schedule {α : Type} (code : α → Nat)
    (inj : ∀ {a b}, code a = code b → a = b) :
    ∃ run : Nat → Option α, ∀ a n, ∃ k, n ≤ k ∧ run k = some a := by
  let R (k : Nat) (a : α) := ∃ n, pair n (code a) = k
  let run (k : Nat) := if h : ∃ a, R k a then some (choose h) else none
  refine ⟨run, fun a n => ⟨pair n (code a), pair_left _ _, ?_⟩⟩
  have h : ∃ b, R (pair n (code a)) b := ⟨a, n, rfl⟩
  dsimp [run]
  rw [dite_eq_left h]
  obtain ⟨_, e⟩ := choose_spec h
  rw [inj (pair_inj e).2]

theorem boundList {α : Type} (l : List α) (P : Nat → α → Prop)
    (mono : ∀ {n m x}, n ≤ m → P n x → P m x)
    (h : ∀ x, x ∈ l → ∃ n, P n x) : ∃ n, ∀ x, x ∈ l → P n x := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons a l ih =>
    obtain ⟨k, hk⟩ := h a (by simp)
    obtain ⟨m, hm⟩ := ih (fun x hx => h x (by simp [hx]))
    refine ⟨max k m, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with e | e
    · subst x; exact mono (Nat.le_max_left _ _) hk
    · exact mono (Nat.le_max_right _ _) (hm x e)

theorem map_fixed {l : List Nat} {f : Nat → Nat}
    (h : ∀ x, x ∈ l → f x = x) : l.map f = l := by
  exact (List.map_congr_left (g := id) h).trans (List.map_id _)

structure Graph where
  V : Nat → Prop
  E : Nat → Nat → Prop
  ends : ∀ {x y}, E x y → V x ∧ V y
  sym : ∀ {x y}, E x y → E y x
  loop : ∀ x, ¬ E x x

def Finite (G : Graph) := ∃ l : List Nat, ∀ x, G.V x ↔ x ∈ l
structure FinGraph where
  g : Graph
  fin : Finite g

abbrev Constraints := List FinGraph

/-- Ordinary subgraph map. No condition is imposed on nonedges. -/
structure Weak (G H : Graph) (f : Nat → Nat) : Prop where
  vert : ∀ {x}, G.V x → H.V (f x)
  inj : ∀ {x y}, G.V x → G.V y → f x = f y → x = y
  edges : ∀ {x y}, G.E x y → H.E (f x) (f y)

/-- Induced embedding. Values of f off the domain of the graph are immaterial. -/
structure Emb (G H : Graph) (f : Nat → Nat) : Prop extends Weak G H f where
  reflect : ∀ {x y}, G.V x → G.V y → H.E (f x) (f y) → G.E x y

def Free (C : Constraints) (G : Graph) := ∀ F, F ∈ C → ∀ f, ¬ Weak F.g G f
def Universal (C : Constraints) (U : Graph) :=
  Free C U ∧ ∀ G, Free C G → ∃ f, Emb G U f
def HasUniversal (C : Constraints) := ∃ U, Universal C U

variable {C : Constraints} {G H K : Graph} {f g : Nat → Nat}

theorem Weak.thenMap (h : Weak G H f) (j : Weak H K g) : Weak G K (g ∘ f) where
  vert := fun v => j.vert (h.vert v)
  inj := fun x y e => h.inj x y (j.inj (h.vert x) (h.vert y) e)
  edges := fun e => j.edges (h.edges e)

theorem Emb.thenMap (h : Emb G H f) (j : Emb H K g) : Emb G K (g ∘ f) where
  toWeak := h.toWeak.thenMap j.toWeak
  reflect := fun x y e => h.reflect x y (j.reflect (h.vert x) (h.vert y) e)

theorem Emb.refl (G : Graph) : Emb G G id where
  vert := fun x => x
  inj := fun _ _ e => e
  edges := fun e => e
  reflect := fun _ _ e => e

theorem Emb.iff_edge (h : Emb G H f) {x y} (hx : G.V x) (hy : G.V y) :
    H.E (f x) (f y) ↔ G.E x y := ⟨h.reflect hx hy, h.edges⟩

theorem Free.ofWeak (h : Free C H) (j : Weak G H f) : Free C G :=
  fun F m _ w => h F m _ (w.thenMap j)

theorem Emb.nodup (h : Emb G H f) {l : List Nat}
    (live : ∀ x, x ∈ l → G.V x) (u : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp u
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih (fun x hx => live x (by simp [hx])) hl⟩
    intro m
    obtain ⟨x, hx, e⟩ := List.mem_map.mp m
    have := h.inj (live x (by simp [hx])) (live a (by simp)) e
    exact ha (this ▸ hx)

def empty : Graph where
  V := fun _ => False
  E := fun _ _ => False
  ends := fun e => e.elim
  sym := fun e => e.elim
  loop := fun _ e => e

theorem empty_emb (G : Graph) : Emb empty G id where
  vert := fun x => x.elim
  inj := fun _ _ e => e
  edges := fun x => x.elim
  reflect := fun x => x.elim

def Graph.cut (G : Graph) (l : List Nat) : Graph where
  V x := G.V x ∧ x ∈ l
  E x y := G.E x y ∧ x ∈ l ∧ y ∈ l
  ends := fun e => ⟨⟨(G.ends e.1).1, e.2.1⟩, ⟨(G.ends e.1).2, e.2.2⟩⟩
  sym := fun e => ⟨G.sym e.1, e.2.2, e.2.1⟩
  loop := fun x e => G.loop x e.1

theorem Graph.cut_fin (G : Graph) (l : List Nat) : Finite (G.cut l) := by
  refine ⟨l.filter (fun x => decide (G.V x)), fun x => ?_⟩
  simp [Graph.cut, and_comm]

theorem Graph.cut_emb (G : Graph) (l : List Nat) : Emb (G.cut l) G id where
  vert := fun x => x.1
  inj := fun _ _ e => e
  edges := fun e => e.1
  reflect := fun x y e => ⟨e, x.2, y.2⟩

theorem Emb.intoCut (h : Emb G H f) {l : List Nat}
    (m : ∀ x, G.V x → f x ∈ l) : Emb G (H.cut l) f where
  vert := fun {x} v => ⟨h.vert v, m x v⟩
  inj := h.inj
  edges := fun {x y} e => ⟨h.edges e, m x (G.ends e).1, m y (G.ends e).2⟩
  reflect := fun x y e => h.reflect x y e.1

/-- A graph with an ordered list of distinct designated vertices. -/
structure Point (C : Constraints) where
  g : Graph
  free : Free C g
  a : List Nat
  live : ∀ x, x ∈ a → g.V x
  unique : a.Nodup

structure Diagram (C : Constraints) extends Point C where
  fin : Finite g

def Point.bare (G : Graph) (ok : Free C G) : Point C :=
  ⟨G, ok, [], fun _ h => False.elim (List.not_mem_nil h), List.nodup_nil⟩

def Over (P Q : Point C) := ∃ f, Emb P.g Q.g f ∧ P.a.map f = Q.a
def Joint (P Q : Point C) := ∃ R, Over P R ∧ Over Q R
def Mark (D B : Diagram C) :=
  ¬ ∃ A : Diagram C, Over D.toPoint A.toPoint ∧ Over B.toPoint A.toPoint

variable {P Q R : Point C} {D B : Diagram C}

theorem Over.refl (P : Point C) : Over P P := ⟨id, Emb.refl _, List.map_id _⟩

theorem Over.trans (h : Over P Q) (j : Over Q R) : Over P R := by
  obtain ⟨f, hf, he⟩ := h
  obtain ⟨g, hg, ge⟩ := j
  exact ⟨_, hf.thenMap hg, by rw [← List.map_map, he, ge]⟩

theorem Joint.symm (h : Joint P Q) : Joint Q P := by
  obtain ⟨R, hp, hq⟩ := h
  exact ⟨R, hq, hp⟩

theorem Joint.down (h : Joint P Q) (e : Over R P) : Joint R Q := by
  obtain ⟨A, hp, hq⟩ := h
  exact ⟨A, e.trans hp, hq⟩

def Point.piece (P : Point C) (l : List Nat) : Diagram C where
  g := P.g.cut (P.a ++ l)
  free := P.free.ofWeak (P.g.cut_emb _).toWeak
  a := P.a
  live := fun x hx => ⟨P.live x hx, List.mem_append.mpr (.inl hx)⟩
  unique := P.unique
  fin := P.g.cut_fin _

theorem Point.piece_over (P : Point C) (l : List Nat) : Over (P.piece l).toPoint P :=
  ⟨id, P.g.cut_emb _, List.map_id _⟩

theorem Over.intoPiece (h : Over D.toPoint P) :
    ∃ l : List Nat, ∀ s : List Nat, (∀ x, x ∈ l → x ∈ s) →
      Over D.toPoint (P.piece s).toPoint := by
  obtain ⟨f, hf, he⟩ := h
  obtain ⟨t, ht⟩ := D.fin
  refine ⟨t.map f, fun s hs => ⟨f, hf.intoCut ?_, he⟩⟩
  exact fun x hx => List.mem_append.mpr (.inr (hs _ (List.mem_map.mpr ⟨x, (ht x).mp hx, rfl⟩)))

theorem Over.combine (h : Over D.toPoint P) (j : Over B.toPoint P) :
    ∃ A : Diagram C, Over A.toPoint P ∧ Over D.toPoint A.toPoint ∧ Over B.toPoint A.toPoint := by
  obtain ⟨l, hl⟩ := h.intoPiece
  obtain ⟨m, hm⟩ := j.intoPiece
  exact ⟨P.piece (l ++ m), P.piece_over _,
    hl _ (fun x hx => List.mem_append.mpr (.inl hx)),
    hm _ (fun x hx => List.mem_append.mpr (.inr hx))⟩

theorem mark_iff : Mark D B ↔ ¬ Joint D.toPoint B.toPoint := by
  constructor
  · intro hm hj
    obtain ⟨R, h, k⟩ := hj
    obtain ⟨A, _, a, b⟩ := h.combine k
    exact hm ⟨A, a, b⟩
  · rintro hn ⟨A, h, k⟩
    exact hn ⟨A.toPoint, h, k⟩

/-- Test (i). -/
def JointEmbedding (C : Constraints) :=
  ∀ D B : Diagram C, D.a = [] → B.a = [] → ¬ Mark D B

/-- Words are stored with the most recent bit first. Embeddings preserve all
labels. Thus the root determines one common induced base for the entire tree. -/
def Split (C : Constraints) :=
  ∃ T : List Bool → Diagram C, ∀ w,
    (∀ b, Over (T w).toPoint (T (b :: w)).toPoint) ∧ Mark (T (false :: w)) (T (true :: w))

def AgeLE (P Q : Point C) :=
  ∀ D : Diagram C, Over D.toPoint P → Over D.toPoint Q

theorem AgeLE.refl (P : Point C) : AgeLE P P := fun _ h => h
theorem AgeLE.trans (h : AgeLE P Q) (j : AgeLE Q R) : AgeLE P R :=
  fun D a => j D (h D a)
theorem Over.age (h : Over P Q) : AgeLE P Q := fun _ a => a.trans h

def Diagram.verts (D : Diagram C) : List Nat := choose D.fin
theorem Diagram.mem (D : Diagram C) (x : Nat) : D.g.V x ↔ x ∈ D.verts := choose_spec D.fin x

def Diagram.arcs (D : Diagram C) : List Nat :=
  D.verts.flatMap fun x => (D.verts.filter (fun y => decide (D.g.E x y))).map (pair x)

theorem Diagram.mem_arcs (D : Diagram C) (x y : Nat) : D.g.E x y ↔ pair x y ∈ D.arcs := by
  constructor
  · intro h
    obtain ⟨hx, hy⟩ := D.g.ends h
    exact List.mem_flatMap.mpr ⟨x, (D.mem x).mp hx, List.mem_map.mpr
      ⟨y, List.mem_filter.mpr ⟨(D.mem y).mp hy, decide_eq_true h⟩, rfl⟩⟩
  · intro h
    obtain ⟨a, _, b⟩ := List.mem_flatMap.mp h
    obtain ⟨c, hc, e⟩ := List.mem_map.mp b
    obtain ⟨rfl, rfl⟩ := pair_inj e
    exact of_decide_eq_true (List.mem_filter.mp hc).2

def Diagram.code (D : Diagram C) : Nat := pair (word D.a) (pair (word D.verts) (word D.arcs))

theorem Graph.ext (v : ∀ x, G.V x ↔ H.V x) (e : ∀ x y, G.E x y ↔ H.E x y) : G = H := by
  have a : G.V = H.V := funext fun x => propext (v x)
  have b : G.E = H.E := funext fun x => funext fun y => propext (e x y)
  cases G; cases H; cases a; cases b; rfl

theorem Point.ext (g : P.g = Q.g) (a : P.a = Q.a) : P = Q := by
  cases P; cases Q; cases g; cases a; rfl

theorem Diagram.code_inj (h : D.code = B.code) : D = B := by
  obtain ⟨a, b⟩ := pair_inj h
  obtain ⟨v, e⟩ := pair_inj b
  have hv := word_inj v
  have he := word_inj e
  have hg : D.g = B.g := Graph.ext (fun x => by rw [D.mem, B.mem, hv])
    (fun x y => by rw [D.mem_arcs, B.mem_arcs, he])
  have hr : D.toPoint = B.toPoint := Point.ext hg (word_inj a)
  cases D; cases B; cases hr; rfl

def Point.add (P : Point C) (x : Nat) (hx : P.g.V x) (fresh : x ∉ P.a) : Point C :=
  ⟨P.g, P.free, x :: P.a, fun y hy => by
    rcases List.mem_cons.mp hy with rfl | m
    · exact hx
    · exact P.live y m, List.nodup_cons.mpr ⟨fresh, P.unique⟩⟩

def Point.tail (P : Point C) : Point C where
  g := P.g
  free := P.free
  a := P.a.tail
  live := by
    intro x h
    apply P.live
    generalize P.a = l at *
    cases l with
    | nil => simp at h
    | cons a t => exact List.mem_cons.mpr (.inr h)
  unique := by
    have hu := P.unique
    generalize P.a = l at *
    cases l with
    | nil => simp
    | cons a t => exact (List.nodup_cons.mp hu).2

theorem Over.tail (h : Over P Q) : Over P.tail Q.tail := by
  obtain ⟨f, hf, he⟩ := h
  refine ⟨f, hf, ?_⟩
  change P.a.tail.map f = Q.a.tail
  rw [← he]
  cases P.a <;> rfl

theorem AgeLE.tail (h : AgeLE P Q) : AgeLE P.tail Q.tail := by
  intro D hd
  obtain ⟨l, hl⟩ := hd.intoPiece
  have a : Over D.toPoint (P.piece l).toPoint.tail := by
    obtain ⟨k, hk, ke⟩ := hl l (fun _ m => m)
    have sub : ∀ x, x ∈ P.a.tail → x ∈ P.a := by
      generalize P.a = s
      cases s with
      | nil => simp
      | cons a s => exact fun _ m => List.mem_cons.mpr (.inr m)
    have e : Emb (P.tail.piece l).g (P.piece l).g id :=
      (P.g.cut_emb (P.a.tail ++ l)).intoCut (by
        intro x hx
        rcases List.mem_append.mp hx.2 with m | m
        · exact List.mem_append.mpr (.inl (sub x m))
        · exact List.mem_append.mpr (.inr m))
    exact ⟨_, hk.thenMap e, ke⟩
  exact a.trans (h _ (P.piece_over l)).tail

end
end

/-! ## Countable compactness over a tuple -/

section
open Classical
noncomputable section

/-! A diagonal compactness argument for countably many observations. -/
def Unbounded (p : Nat → Prop) := ∀ n, ∃ k, n ≤ k ∧ p k

structure Large where
  mem : (Nat → Prop) → Prop
  tail : ∀ n, mem (fun k => n ≤ k)
  up : ∀ {p q}, mem p → (∀ k, p k → q k) → mem q
  meet : ∀ {p q}, mem p → mem q → mem (fun k => p k ∧ q k)
  witness : ∀ {p}, mem p → ∃ k, p k

namespace Large
variable (L : Large)

theorem all {p : Nat → Prop} (h : ∀ k, p k) : L.mem p :=
  L.up (L.tail 0) (fun k _ => h k)

theorem collect {α : Type} (l : List α) (p : Nat → α → Prop)
    (h : ∀ x, x ∈ l → L.mem (fun k => p k x)) :
    L.mem (fun k => ∀ x, x ∈ l → p k x) := by
  induction l with
  | nil => exact L.all (by simp)
  | cons a t ih =>
    apply L.up (L.meet (h a (by simp)) (ih (fun x hx => h x (by simp [hx]))))
    intro k hk x hx
    rcases List.mem_cons.mp hx with rfl | m
    · exact hk.1
    · exact hk.2 x m

theorem overVertices (F : FinGraph) (p : Nat → Nat → Prop)
    (h : ∀ x, F.g.V x → L.mem (fun k => p k x)) :
    L.mem (fun k => ∀ x, F.g.V x → p k x) := by
  obtain ⟨l, hl⟩ := F.fin
  exact L.up (L.collect l p (fun x m => h x ((hl x).mpr m)))
    (fun _ f x hx => f x ((hl x).mp hx))

def Decides (p : Nat → Prop) := L.mem p ∨ L.mem (fun k => ¬ p k)

theorem dichotomy {p : Nat → Prop} (h : L.Decides p) :
    L.mem (fun k => p k ↔ L.mem p) := by
  rcases h with a | b
  · exact L.up a (fun _ e => ⟨fun _ => a, fun _ => e⟩)
  · refine L.up b (fun _ e => ⟨fun m => (e m).elim, fun a => ?_⟩)
    obtain ⟨_, u, v⟩ := L.witness (L.meet a b)
    exact (v u).elim

theorem refineUnbounded {p : Nat → Prop} (h : Unbounded p) (q : Nat → Prop) :
    ∃ r : Nat → Prop, Unbounded r ∧ (∀ k, r k → p k) ∧
      ((∀ k, r k → q k) ∨ (∀ k, r k → ¬ q k)) := by
  by_cases a : Unbounded (fun k => p k ∧ q k)
  · exact ⟨_, a, fun _ e => e.1, .inl (fun _ e => e.2)⟩
  unfold Unbounded at a
  obtain ⟨n, hn⟩ := Classical.not_forall.mp a
  refine ⟨fun k => p k ∧ ¬ q k, ?_, fun _ e => e.1, .inr (fun _ e => e.2)⟩
  intro m
  obtain ⟨k, hk, hp⟩ := h (max m n)
  exact ⟨k, Nat.le_trans (Nat.le_max_left _ _) hk, hp,
    fun u => hn ⟨k, Nat.le_trans (Nat.le_max_right _ _) hk, hp, u⟩⟩

theorem build (test : Nat → Nat → Prop) :
    ∃ L : Large, ∀ n, L.Decides (test n) := by
  let S := {p : Nat → Prop // Unbounded p}
  let step (n : Nat) (s : S) : S :=
    ⟨choose (refineUnbounded s.property (test n)),
      (choose_spec (refineUnbounded s.property (test n))).1⟩
  let a : Nat → S := Nat.rec (motive := fun _ => S)
    ⟨fun _ => True, fun n => ⟨n, Nat.le_refl _, trivial⟩⟩ step
  have nxt (n : Nat) : (a (n+1)).val = choose (refineUnbounded (a n).property (test n)) := by
    unfold a step; simp only
  have sub : ∀ {m n}, m ≤ n → ∀ k, (a n).val k → (a m).val k := by
    intro m n e
    induction e with
    | refl => exact fun _ h => h
    | @step n _ ih =>
      have t := (choose_spec (refineUnbounded (a n).property (test n))).2.1
      intro k h; rw [nxt] at h; exact ih k (t k h)
  let big (p : Nat → Prop) := ∃ n, ∀ k, n ≤ k → (a n).val k → p k
  let F : Large := {
    mem := big
    tail := fun n => ⟨n, fun _ h _ => h⟩
    up := by
      rintro p q ⟨n, hn⟩ h
      exact ⟨n, fun k l t => h k (hn k l t)⟩
    meet := by
      rintro p q ⟨n, hn⟩ ⟨m, hm⟩
      refine ⟨max n m, fun k h s => ?_⟩
      exact ⟨hn k (Nat.le_trans (Nat.le_max_left _ _) h) (sub (Nat.le_max_left _ _) k s),
        hm k (Nat.le_trans (Nat.le_max_right _ _) h) (sub (Nat.le_max_right _ _) k s)⟩
    witness := by
      rintro p ⟨n, hn⟩
      obtain ⟨k, hk, t⟩ := (a n).property n
      exact ⟨k, hn k hk t⟩
  }
  refine ⟨F, fun n => ?_⟩
  rcases (choose_spec (refineUnbounded (a n).property (test n))).2.2 with u | v
  · exact .inl ⟨n+1, fun k _ h => u k (by rw [← nxt]; exact h)⟩
  · exact .inr ⟨n+1, fun k _ h => v k (by rw [← nxt]; exact h)⟩

end Large

def invOn (p : Nat → Prop) (f : Nat → Nat) (z : Nat) : Nat :=
  epsilon (fun x => p x ∧ f x = z)

theorem invOn_spec {p : Nat → Prop} {f : Nat → Nat} {z : Nat}
    (h : ∃ x, p x ∧ f x = z) : p (invOn p f z) ∧ f (invOn p f z) = z :=
  epsilon_spec h

theorem invOn_left {p : Nat → Prop} {f : Nat → Nat}
    (inj : ∀ {x y}, p x → p y → f x = f y → x = y) {x : Nat} (hx : p x) :
    invOn p f (f x) = x := by
  have h := invOn_spec (p := p) (f := f) (z := f x) ⟨x, hx, rfl⟩
  exact inj h.1 hx h.2

theorem binaryLimit (p q : Nat → Nat → Nat → Prop) :
    ∃ L : Large, (∀ x y, L.Decides (p x y)) ∧ (∀ x y, L.Decides (q x y)) := by
  let obs (i : Nat) (k : Nat) :=
    ∃ (b x y : Nat), pair b (pair x y) = i ∧ (if b = 0 then p x y k else q x y k)
  have read (b x y : Nat) :
      obs (pair b (pair x y)) = (fun k => if b = 0 then p x y k else q x y k) := by
    funext k
    apply propext
    constructor
    · rintro ⟨c, u, v, e, h⟩
      obtain ⟨rfl, e'⟩ := pair_inj e
      obtain ⟨rfl, rfl⟩ := pair_inj e'
      exact h
    · exact fun h => ⟨b, x, y, rfl, h⟩
  obtain ⟨L, h⟩ := Large.build obs
  refine ⟨L, fun x y => ?_, fun x y => ?_⟩
  · simpa only [read, ite_true] using h (pair 0 (pair x y))
  · simpa only [read, Nat.one_ne_zero, ite_false] using h (pair 1 (pair x y))

variable {C : Constraints}

/-- A forbidden copy in a limit would be present at some ordinary index. -/
theorem Large.free (L : Large) (G : Nat → Graph) (ok : ∀ k, Free C (G k))
    (v : Nat → Nat → Nat) (U : Graph)
    (live : ∀ x, U.V x → L.mem (fun k => (G k).V (v k x)))
    (apart : ∀ x y, U.V x → U.V y → x ≠ y → L.mem (fun k => v k x ≠ v k y))
    (adj : ∀ x y, U.E x y → L.mem (fun k => (G k).E (v k x) (v k y))) :
    Free C U := by
  intro F hf f e
  have a := L.overVertices F (fun k x => (G k).V (v k (f x)))
    (fun x hx => live _ (e.vert hx))
  let p (k x y : Nat) :=
    (v k (f x) = v k (f y) → x = y) ∧ (F.g.E x y → (G k).E (v k (f x)) (v k (f y)))
  have b : L.mem (fun k => ∀ x, F.g.V x → ∀ y, F.g.V y → p k x y) := by
    apply L.overVertices F
    intro x hx
    apply L.overVertices F
    intro y hy
    apply L.meet
    · by_cases eq : x = y
      · exact L.all (fun _ _ => eq)
      · have d : f x ≠ f y := fun h => eq (e.inj hx hy h)
        exact L.up (apart _ _ (e.vert hx) (e.vert hy) d) (fun _ ne h => (ne h).elim)
    · by_cases he : F.g.E x y
      · exact L.up (adj _ _ (e.edges he)) (fun _ h _ => h)
      · exact L.all (fun _ h => (he h).elim)
  obtain ⟨k, hk, h⟩ := L.witness (L.meet a b)
  exact ok k F hf (v k ∘ f) {
    vert := fun {x} => hk x
    inj := fun {x y} hx hy => (h x hx y hy).1
    edges := fun {x y} d => (h x (F.g.ends d).1 y (F.g.ends d).2).2 d
  }

/-- Equal names in the limit are identified by choosing one natural representative. -/
theorem limitGraph (G : Nat → Graph) (ok : ∀ k, Free C (G k))
    (v : Nat → Nat → Nat) :
    ∃ (L : Large) (U : Graph) (r : Nat → Nat), Free C U ∧
      (∀ x, U.V (r x) ↔ L.mem (fun k => (G k).V (v k x))) ∧
      (∀ x y, r x = r y ↔ L.mem (fun k => v k x = v k y)) ∧
      (∀ x y, U.E (r x) (r y) ↔ L.mem (fun k => (G k).E (v k x) (v k y))) ∧
      (∀ x y, L.mem (fun k => v k x = v k y ↔ r x = r y)) ∧
      (∀ x y, L.mem (fun k => (G k).E (v k x) (v k y) ↔ U.E (r x) (r y))) := by
  obtain ⟨L, deq, dedge⟩ := binaryLimit (fun x y k => v k x = v k y)
    (fun x y k => (G k).E (v k x) (v k y))
  let same (x y : Nat) := L.mem (fun k => v k x = v k y)
  have sr (x) : same x x := L.all (fun _ => rfl)
  have ss {x y} (e : same x y) : same y x := L.up e (fun _ a => a.symm)
  have st {x y z} (e : same x y) (d : same y z) : same x z :=
    L.up (L.meet e d) (fun _ a => a.1.trans a.2)
  let r (x) := epsilon (same x)
  have rr (x) : same x (r x) := epsilon_spec (show ∃ y, same x y from ⟨x, sr x⟩)
  have re (x y) : r x = r y ↔ same x y := by
    constructor
    · intro e
      have u := rr x
      rw [e] at u
      exact st u (ss (rr y))
    · intro h
      have w : same x = same y :=
        funext fun _ => propext ⟨st (ss h), st h⟩
      exact congrArg (fun p : Nat → Prop => epsilon p) w
  let V (x) := r x = x ∧ L.mem (fun k => (G k).V (v k x))
  let U : Graph := {
    V := V
    E := fun x y => V x ∧ V y ∧ L.mem (fun k => (G k).E (v k x) (v k y))
    ends := fun e => ⟨e.1, e.2.1⟩
    sym := fun e => ⟨e.2.1, e.1, L.up e.2.2 (fun k d => (G k).sym d)⟩
    loop := by
      intro x h
      obtain ⟨k, e⟩ := L.witness h.2.2
      exact (G k).loop _ e
  }
  have uv (x) : U.V (r x) ↔ L.mem (fun k => (G k).V (v k x)) := by
    constructor
    · intro u; exact L.up (L.meet (rr x) u.2) (fun _ h => h.1.symm ▸ h.2)
    · intro u
      exact ⟨(re _ _).mpr (ss (rr x)), L.up (L.meet (rr x) u) (fun _ h => h.1 ▸ h.2)⟩
  have ue (x y) : U.E (r x) (r y) ↔ L.mem (fun k => (G k).E (v k x) (v k y)) := by
    constructor
    · intro u
      refine L.up (L.meet (L.meet (rr x) (rr y)) u.2.2) ?_
      intro k h
      rw [h.1.1, h.1.2]
      exact h.2
    · intro u
      refine ⟨(uv x).mpr (L.up u (fun k h => ((G k).ends h).1)),
        (uv y).mpr (L.up u (fun k h => ((G k).ends h).2)), ?_⟩
      refine L.up (L.meet (L.meet (rr x) (rr y)) u) ?_
      intro k h
      rw [← h.1.1, ← h.1.2]
      exact h.2
  refine ⟨L, U, r, ?_, uv, re, ue, ?_, ?_⟩
  · apply L.free G ok v U (fun _ h => h.2) _ (fun _ _ h => h.2.2)
    intro x y hx hy ne
    rcases deq x y with h | h
    · exact (ne (hx.1.symm.trans (((re x y).mpr h).trans hy.1))).elim
    · exact h
  · intro x y
    rw [re]
    exact L.dichotomy (deq x y)
  · intro x y
    rw [ue]
    exact L.dichotomy (dedge x y)

theorem Large.limMap (L : Large) (a b : List Nat) (f g : Nat → Nat → Nat) (u v : Nat → Nat)
    (eq : ∀ x y, L.mem (fun k => f k x = g k y) → u x = v y)
    (h : L.mem (fun k => a.map (f k) = b.map (g k))) : a.map u = b.map v := by
  induction a generalizing b with
  | nil =>
    obtain ⟨k, hk⟩ := L.witness h
    cases b <;> simp_all
  | cons x a ih =>
    cases b with
    | nil =>
      obtain ⟨k, hk⟩ := L.witness h
      simp at hk
    | cons y b =>
      have m := L.up h (q := fun k => f k x = g k y ∧ a.map (f k) = b.map (g k))
        (fun _ e => List.cons.inj e)
      rw [List.map_cons, List.map_cons, eq x y (L.up m (fun _ t => t.1)),
        ih b (L.up m (fun _ t => t.2))]

theorem compact (P : Nat → Point C)
    (h : ∀ k, ∃ R : Point C, ∀ i, i ≤ k →
      Over ((P i).piece (List.range k)).toPoint R) :
    ∃ R : Point C, ∀ i, Over (P i) R := by
  obtain ⟨A, ha⟩ := Classical.skolem.mp h
  have maps : ∀ k i, ∃ f, i ≤ k →
      Emb ((P i).piece (List.range k)).g (A k).g f ∧ (P i).a.map f = (A k).a := by
    intro k i
    by_cases b : i ≤ k
    · obtain ⟨f, hf⟩ := ha k i b
      exact ⟨f, fun _ => hf⟩
    · exact ⟨id, fun m => (b m).elim⟩
  let f (k i) := choose (maps k i)
  have hf (k i) (h : i ≤ k) := choose_spec (maps k i) h
  let v (k z) := epsilon (fun t => ∃ i x, pair i x = z ∧ f k i x = t)
  have read (k i x) : v k (pair i x) = f k i x := by
    have e : ∃ t, ∃ j y, pair j y = pair i x ∧ f k j y = t := ⟨_, i, x, rfl, rfl⟩
    obtain ⟨j, y, he, ey⟩ := epsilon_spec e
    obtain ⟨rfl, rfl⟩ := pair_inj he
    exact ey.symm
  obtain ⟨L, U, r, ok, uv, ur, ue, _, _⟩ :=
    limitGraph (fun k => (A k).g) (fun k => (A k).free) v
  let w (i x) := r (pair i x)
  have onv (i x : Nat) (hx : (P i).g.V x) {k : Nat} (l : x+1 ≤ k) :
      ((P i).piece (List.range k)).g.V x :=
    ⟨hx, List.mem_append.mpr (.inr (List.mem_range.mpr l))⟩
  have emb (i : Nat) : Emb (P i).g U (w i) := by
    constructor
    · constructor
      · intro x hx
        apply (uv _).mpr
        refine L.up (L.meet (L.tail i) (L.tail (x+1))) ?_
        intro k hk
        rw [read]
        exact (hf k i hk.1).1.vert (onv i x hx hk.2)
      · intro x y hx hy e
        have a := (ur _ _).mp e
        obtain ⟨k, eq, ik, xk, yk⟩ :=
          L.witness (L.meet a (L.meet (L.tail i) (L.meet (L.tail (x+1)) (L.tail (y+1)))))
        rw [read, read] at eq
        exact (hf k i ik).1.inj (onv i x hx xk) (onv i y hy yk) eq
      · intro x y e
        apply (ue _ _).mpr
        refine L.up (L.meet (L.tail i) (L.meet (L.tail (x+1)) (L.tail (y+1)))) ?_
        intro k m
        rw [read, read]
        exact (hf k i m.1).1.edges
          ⟨e, (onv i x ((P i).g.ends e).1 m.2.1).2, (onv i y ((P i).g.ends e).2 m.2.2).2⟩
    · intro x y hx hy e
      have a := (ue _ _).mp e
      obtain ⟨k, eq, ik, xk, yk⟩ :=
        L.witness (L.meet a (L.meet (L.tail i) (L.meet (L.tail (x+1)) (L.tail (y+1)))))
      rw [read, read] at eq
      exact ((hf k i ik).1.reflect (onv i x hx xk) (onv i y hy yk) eq).1
  let R : Point C := {
    g := U, free := ok, a := (P 0).a.map (w 0)
    live := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact (emb 0).vert ((P 0).live _ hy)
    unique := (emb 0).nodup (P 0).live (P 0).unique
  }
  refine ⟨R, fun i => ⟨w i, emb i, ?_⟩⟩
  apply L.limMap (P i).a (P 0).a (fun k => f k i) (fun k => f k 0) (w i) (w 0)
  · intro x y e
    exact (ur _ _).mpr (L.up e (by intro k t; rw [read, read]; exact t))
  · exact L.up (L.tail i) (fun k l => (hf k i l).2.trans (hf k 0 (Nat.zero_le _)).2.symm)

variable {P Q : Point C}

theorem joint_of_finite (h : ∀ D B : Diagram C,
    Over D.toPoint P → Over B.toPoint Q → ¬ Mark D B) : Joint P Q := by
  let p : Nat → Point C := fun i => if i = 0 then P else Q
  have t : ∀ k, ∃ R : Point C, ∀ i, i ≤ k →
      Over ((p i).piece (List.range k)).toPoint R := by
    intro k
    have j := h _ _ (P.piece_over (List.range k)) (Q.piece_over (List.range k))
    obtain ⟨R, hr, hs⟩ := Classical.byContradiction j
    refine ⟨R.toPoint, fun i _ => ?_⟩
    by_cases e : i = 0
    · simpa only [p, e, ite_true] using hr
    · simpa only [p, e, ite_false] using hs
  obtain ⟨R, hr⟩ := compact p t
  exact ⟨R, hr 0, hr 1⟩

theorem AgeLE.joint (h : AgeLE P Q) : Joint P Q := by
  apply joint_of_finite
  intro D B d b m
  exact mark_iff.mp m ⟨Q, h D d, b⟩

theorem JointEmbedding.all (h : JointEmbedding C) (a : P.a = []) (b : Q.a = []) :
    Joint P Q := by
  apply joint_of_finite
  rintro D B ⟨f, _, e⟩ ⟨g, _, k⟩
  apply h D B
  · simpa using e.trans a
  · simpa using k.trans b

theorem chain_upper (p : Nat → Point C) (h : ∀ n, Over (p n) (p (n+1))) :
    ∃ R, ∀ i, Over (p i) R := by
  apply compact
  intro k
  refine ⟨p k, fun i l => ((p i).piece_over _).trans ?_⟩
  induction l with
  | refl => exact Over.refl _
  | @step n _ ih => exact ih.trans (h n)

end
end

/-! ## Increasing unions and saturation of a countable request family -/

section
open Classical
noncomputable section

/-! A fair schedule of requests. Each extension is renumbered to preserve
the names of every old vertex. Stages can be countably infinite. -/
variable {C : Constraints} {G H : Graph} {f : Nat → Nat}

def OneToOne (G : Graph) (f : Nat → Nat) :=
  ∀ {x y}, G.V x → G.V y → f x = f y → x = y

def Graph.image (G : Graph) (f : Nat → Nat) (i : OneToOne G f) : Graph where
  V x := ∃ y, G.V y ∧ f y = x
  E x y := ∃ a b, G.E a b ∧ f a = x ∧ f b = y
  ends := by
    rintro x y ⟨a, b, e, rfl, rfl⟩
    exact ⟨⟨a, (G.ends e).1, rfl⟩, ⟨b, (G.ends e).2, rfl⟩⟩
  sym := by
    rintro x y ⟨a, b, e, rfl, rfl⟩
    exact ⟨b, a, G.sym e, rfl, rfl⟩
  loop := by
    rintro x ⟨a, b, e, rfl, eq⟩
    have := i (G.ends e).2 (G.ends e).1 eq
    subst b
    exact G.loop _ e

theorem Graph.toImage (i : OneToOne G f) : Emb G (G.image f i) f where
  vert := fun {x} v => ⟨x, v, rfl⟩
  inj := i
  edges := fun {x y} e => ⟨x, y, e, rfl, rfl⟩
  reflect := by
    rintro x y hx hy ⟨a, b, e, ha, hb⟩
    obtain rfl := i (G.ends e).1 hx ha
    obtain rfl := i (G.ends e).2 hy hb
    exact e

theorem Graph.fromImage (i : OneToOne G f) : Emb (G.image f i) G (invOn G.V f) where
  vert := fun v => (invOn_spec v).1
  inj := by
    intro x y hx hy h
    exact (invOn_spec hx).2.symm.trans ((congrArg f h).trans (invOn_spec hy).2)
  edges := by
    rintro x y ⟨a, b, e, rfl, rfl⟩
    rw [invOn_left i (G.ends e).1, invOn_left i (G.ends e).2]
    exact e
  reflect := by
    intro x y hx hy e
    exact ⟨_, _, e, (invOn_spec hx).2, (invOn_spec hy).2⟩

theorem Free.image (ok : Free C G) (i : OneToOne G f) : Free C (G.image f i) :=
  ok.ofWeak (Graph.fromImage i).toWeak

theorem Emb.rename (e : Emb G H f) {g : Nat → Nat} (a : ∀ x, G.V x → f x = g x) :
    Emb G H g where
  vert := by intro x hx; rw [← a x hx]; exact e.vert hx
  inj := by
    intro x y hx hy eq
    rw [← a x hx, ← a y hy] at eq
    exact e.inj hx hy eq
  edges := by
    intro x y h
    rw [← a x (G.ends h).1, ← a y (G.ends h).2]
    exact e.edges h
  reflect := by
    intro x y hx hy h
    rw [← a x hx, ← a y hy] at h
    exact e.reflect hx hy h

structure Stage (C : Constraints) (n : Nat) where
  g : Graph
  ok : Free C g
  room : ∀ x, g.V x → ∀ i j, x = pair i j → i ≤ n

namespace Stage
variable {n : Nat} (S : Stage C n)

theorem start (ok : Free C G) : ∃ S : Stage C 0, ∃ f, Emb G S.g f := by
  have i : OneToOne G (pair 0) := fun _ _ e => (pair_inj e).2
  refine ⟨⟨_, ok.image i, ?_⟩, _, Graph.toImage i⟩
  rintro x ⟨y, _, rfl⟩ a b e
  exact Nat.le_of_eq (pair_inj e).1.symm

def liftName (f : Nat → Nat) (x : Nat) : Nat :=
  if h : ∃ y, S.g.V y ∧ f y = x then choose h else pair (n+1) x

theorem liftOld (e : Emb S.g H f) (y : Nat) (v : S.g.V y) : S.liftName f (f y) = y := by
  have h : ∃ z, S.g.V z ∧ f z = f y := ⟨y, v, rfl⟩
  rw [liftName, dite_eq_left h]
  exact e.inj (choose_spec h).1 v (choose_spec h).2

theorem liftSpec (f : Nat → Nat) (x : Nat) :
    (S.g.V (S.liftName f x) ∧ f (S.liftName f x) = x) ∨ S.liftName f x = pair (n+1) x := by
  unfold liftName
  split
  · next h => exact .inl (choose_spec h)
  · exact .inr rfl

theorem liftInj (f : Nat → Nat) (H : Graph) : OneToOne H (S.liftName f) := by
  intro x y _ _ h
  rcases S.liftSpec f x with a | a <;> rcases S.liftSpec f y with b | b
  · exact a.2.symm.trans ((congrArg f h).trans b.2)
  · exact (Nat.not_succ_le_self n (S.room _ a.1 _ _ (h.trans b))).elim
  · exact (Nat.not_succ_le_self n (S.room _ b.1 _ _ (h.symm.trans a))).elim
  · exact (pair_inj (a.symm.trans (h.trans b))).2

theorem extend (ok : Free C H) (e : Emb S.g H f) :
    ∃ (T : Stage C (n+1)) (g : Nat → Nat),
      Emb S.g T.g id ∧ Emb H T.g g ∧ ∀ x, S.g.V x → g (f x) = x := by
  have i : OneToOne H (S.liftName f) := S.liftInj f H
  refine ⟨⟨_, ok.image i, ?_⟩, S.liftName f,
    (e.thenMap (Graph.toImage i)).rename (S.liftOld e), Graph.toImage i, S.liftOld e⟩
  rintro x ⟨y, _, rfl⟩ a b eq
  rcases S.liftSpec f y with t | t
  · exact Nat.le.step (S.room _ t.1 _ _ eq)
  · exact Nat.le_of_eq (pair_inj (eq.symm.trans t)).1

def stay : Stage C (n+1) := ⟨S.g, S.ok, fun x h i j e => Nat.le.step (S.room x h i j e)⟩
end Stage

def Fits (Q : Point C) (G : Graph) (a : List Nat) := ∃ f, Emb Q.g G f ∧ Q.a.map f = a

def Possible (Q : Point C) (G : Graph) (a : List Nat) :=
  (∀ x, x ∈ a → G.V x) ∧
  ∃ (H : Graph) (f : Nat → Nat), Free C H ∧ Emb G H f ∧ Fits Q H (a.map f)

theorem Stage.serve {n : Nat} (S : Stage C n) (Q : Point C) (a : List Nat) :
    ∃ T : Stage C (n+1), Emb S.g T.g id ∧ (Possible Q S.g a → Fits Q T.g a) := by
  by_cases h : Possible Q S.g a
  · obtain ⟨ha, H, f, ok, e, g, j, m⟩ := h
    obtain ⟨T, w, sub, emb, fixed⟩ := S.extend ok e
    refine ⟨T, sub, fun _ => ⟨_, j.thenMap emb, ?_⟩⟩
    rw [← List.map_map, m, List.map_map]
    exact map_fixed (fun x hx => fixed x (ha x hx))
  · exact ⟨S.stay, Emb.refl _, fun p => (h p).elim⟩

variable (s : (n : Nat) → Stage C n)

def unionGraph : Graph where
  V x := ∃ n, (s n).g.V x
  E x y := ∃ n, (s n).g.E x y
  ends := by
    rintro x y ⟨n, e⟩
    exact ⟨⟨n, ((s n).g.ends e).1⟩, ⟨n, ((s n).g.ends e).2⟩⟩
  sym := by rintro x y ⟨n, e⟩; exact ⟨n, (s n).g.sym e⟩
  loop := by rintro x ⟨n, e⟩; exact (s n).g.loop x e

variable (inc : ∀ n, Emb (s n).g (s (n+1)).g id)

include inc in
theorem stage_mono {n m : Nat} (l : n ≤ m) : Emb (s n).g (s m).g id := by
  induction l with
  | refl => exact Emb.refl _
  | @step i _ ih => exact ih.thenMap (inc i)

include inc in
theorem toUnion (n : Nat) : Emb (s n).g (unionGraph s) id where
  vert := fun v => ⟨n, v⟩
  inj := fun _ _ e => e
  edges := fun e => ⟨n, e⟩
  reflect := by
    rintro x y hx hy ⟨k, e⟩
    exact (stage_mono s inc (Nat.le_max_left n k)).reflect hx hy
      ((stage_mono s inc (Nat.le_max_right n k)).edges e)

include inc in
theorem inStage (a : List Nat) (live : ∀ x, x ∈ a → (unionGraph s).V x) :
    ∃ n, ∀ k, n ≤ k → ∀ x, x ∈ a → (s k).g.V x := by
  obtain ⟨n, hn⟩ := boundList a (fun n x => (s n).g.V x)
    (fun l h => (stage_mono s inc l).vert h) live
  exact ⟨n, fun _ l x hx => (stage_mono s inc l).vert (hn x hx)⟩

include inc in
theorem unionFree : Free C (unionGraph s) := by
  intro F hf f j
  obtain ⟨a, ha⟩ := F.fin
  have t : ∀ x, x ∈ a.map f → (unionGraph s).V x := by
    intro x h
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
    exact j.vert ((ha y).mpr hy)
  obtain ⟨n, hn⟩ := inStage s inc _ t
  have v (x) (hx : F.g.V x) : (s n).g.V (f x) :=
    hn n (Nat.le_refl _) _ (List.mem_map.mpr ⟨x, (ha x).mp hx, rfl⟩)
  exact (s n).ok F hf f {
    vert := fun {x} h => v x h
    inj := j.inj
    edges := fun {x y} e => (toUnion s inc n).reflect
      (v x (F.g.ends e).1) (v y (F.g.ends e).2) (j.edges e)
  }

def Small {α : Type} (p : α → Prop) :=
  ∃ c : α → Nat, ∀ x y, p x → p y → c x = c y → x = y

def Saturates (U : Graph) (p : Point C → Prop) :=
  ∀ Q, p Q → ∀ P : Point C, P.g = U → Joint P Q → Over Q P

/-- Serve every request compatible with the final host. -/
theorem saturate (ok : Free C G) {p : Point C → Prop} (hp : Small p) :
    ∃ U, Free C U ∧ (∃ f, Emb G U f) ∧ Saturates U p := by
  obtain ⟨code, inj⟩ := hp
  let Job := {Q : Point C // p Q} × List Nat
  let enc (j : Job) := pair (code j.1.val) (word j.2)
  have one : ∀ {i j : Job}, enc i = enc j → i = j := by
    rintro ⟨⟨x, hx⟩, a⟩ ⟨⟨y, hy⟩, b⟩ he
    obtain ⟨m, n⟩ := pair_inj he
    obtain rfl := inj x y hx hy m
    obtain rfl := word_inj n
    rfl
  obtain ⟨run, fair⟩ := schedule enc one
  let Served (n : Nat) (S : Stage C n) (T : Stage C (n+1)) :=
    Emb S.g T.g id ∧ ∀ j : Job, run n = some j →
      Possible j.1.val S.g j.2 → Fits j.1.val T.g j.2
  have next (n : Nat) (S : Stage C n) : ∃ T, Served n S T := by
    cases e : run n with
    | none => exact ⟨S.stay, Emb.refl _, by simp [e]⟩
    | some j =>
      obtain ⟨T, t, f⟩ := S.serve j.1.val j.2
      refine ⟨T, t, fun i h => ?_⟩
      obtain rfl := Option.some.inj (h.symm.trans e)
      exact f
  obtain ⟨S, f, hf⟩ := Stage.start ok
  let step (n : Nat) (T : Stage C n) := choose (next n T)
  let a := Nat.rec (motive := fun n => Stage C n) S step
  have served (n : Nat) : Served n (a n) (a (n+1)) := by
    have e : a (n+1) = step n (a n) := by unfold a; simp only
    rw [e]
    exact choose_spec (next n (a n))
  have inc (n : Nat) := (served n).1
  refine ⟨unionGraph a, unionFree a inc, ⟨_, hf.thenMap (toUnion a inc 0)⟩, ?_⟩
  intro Q hQ P pe hj
  obtain ⟨n, hn⟩ := inStage a inc P.a (by rw [← pe]; exact P.live)
  let j : Job := (⟨Q, hQ⟩, P.a)
  obtain ⟨k, l, e⟩ := fair j n
  obtain ⟨R, ⟨g, hg, mg⟩, h⟩ := hj
  have sub : Emb (a k).g P.g id := by rw [pe]; exact toUnion a inc k
  have poss : Possible Q (a k).g P.a :=
    ⟨hn k l, R.g, g, R.free, sub.thenMap hg, by rw [mg]; exact h⟩
  obtain ⟨b, hb, mb⟩ := (served k).2 j e poss
  have toP : Emb (a (k+1)).g P.g id := by rw [pe]; exact toUnion a inc _
  exact ⟨_, hb.thenMap toP, mb⟩

end
end

/-! ## Maximal profiles and the countability argument -/

section
open Classical
noncomputable section

variable {α β : Type} {p q : α → Prop}

theorem Small.sub (h : Small q) (e : ∀ a, p a → q a) : Small p := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, fun x y a b => hc x y (e x a) (e y b)⟩

theorem Small.join (h : Small p) (j : Small q) : Small (fun a => p a ∨ q a) := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨d, hd⟩ := j
  refine ⟨fun x => if p x then pair 0 (c x) else pair 1 (d x), ?_⟩
  intro x y a b e
  dsimp only at e
  split at e <;> split at e
  · next hx hy => exact hc _ _ hx hy (pair_inj e).2
  · exact (Nat.zero_ne_one (pair_inj e).1).elim
  · exact (Nat.one_ne_zero (pair_inj e).1).elim
  · next hx hy => exact hd _ _ (a.resolve_left hx) (b.resolve_left hy) (pair_inj e).2

theorem Small.image (h : Small p) (f : α → β) :
    Small (fun b => ∃ a, p a ∧ f a = b) := by
  obtain ⟨c, hc⟩ := h
  let R (b : β) (a : α) := p a ∧ f a = b
  refine ⟨fun b => if u : ∃ a, R b a then c (choose u) else 0, ?_⟩
  intro x y a b e
  dsimp only [R] at e
  rw [dite_eq_left a, dite_eq_left b] at e
  have t := hc _ _ (choose_spec a).1 (choose_spec b).1 e
  exact (choose_spec a).2.symm.trans ((congrArg f t).trans (choose_spec b).2)

theorem Small.cover (code : β → Nat) (inj : ∀ {i j}, code i = code j → i = j)
    (sets : β → α → Prop) (h : ∀ i, Small (sets i))
    (cover : ∀ x, p x → ∃ i, sets i x) : Small p := by
  obtain ⟨f, hf⟩ := Classical.skolem.mp h
  let idx (x : α) (hx : p x) := choose (cover x hx)
  let c (x : α) := if hx : p x then pair (code (idx x hx)) (f (idx x hx) x) else 0
  refine ⟨c, fun x y a b e => ?_⟩
  unfold c at e
  rw [dite_eq_left a, dite_eq_left b] at e
  obtain ⟨i, k⟩ := pair_inj e
  have eq := inj i
  have t : sets (idx y b) x := eq ▸ choose_spec (cover x a)
  rw [eq] at k
  exact hf _ _ _ t (choose_spec (cover y b)) k

variable {C : Constraints} {P Q R : Point C} {D B : Diagram C}

def Closed (P : Point C) := ∀ D : Diagram C, Joint D.toPoint P → Over D.toPoint P
def age (P : Point C) (D : Diagram C) := Over D.toPoint P
def MaxProfile (p : Diagram C → Prop) := ∃ P : Point C, Closed P ∧ age P = p

theorem Closed.absorb (h : Closed P) (j : Joint P Q) : AgeLE Q P :=
  fun _ d => h _ (j.symm.down d)

theorem Closed.same (h : Closed P) (k : Closed Q) (j : Joint P Q) : age P = age Q :=
  funext fun D => propext ⟨k.absorb j.symm D, h.absorb j D⟩

theorem closed_iff_maximal :
    Closed P ↔ ∀ Q, AgeLE P Q → AgeLE Q P := by
  constructor
  · exact fun h Q e => h.absorb e.joint
  · rintro h D ⟨R, d, p⟩
    exact h R p.age D d

theorem Diagram.small (C : Constraints) : Small (fun _ : Diagram C => True) :=
  ⟨Diagram.code, fun _ _ _ _ e => Diagram.code_inj e⟩

theorem closed_extension (P : Point C) : ∃ Q : Point C, Over P Q ∧ Closed Q := by
  obtain ⟨U, ok, ⟨f, hf⟩, sat⟩ := saturate P.free ((Diagram.small C).image Diagram.toPoint)
  let Q : Point C := {
    g := U, free := ok, a := P.a.map f
    live := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact hf.vert (P.live _ hy)
    unique := hf.nodup P.live P.unique
  }
  exact ⟨Q, ⟨f, hf, rfl⟩, fun D j => sat _ ⟨D, trivial, rfl⟩ Q rfl j.symm⟩

def Cell (D : Diagram C) (p : Diagram C → Prop) := MaxProfile p ∧ p D
def Abundant (D : Diagram C) := ¬ Small (Cell D)
def Exceptional (p : Diagram C → Prop) := ∃ D : Diagram C, Small (Cell D) ∧ Cell D p

theorem exceptional_small (C : Constraints) : Small (Exceptional (C := C)) := by
  apply Small.cover Diagram.code Diagram.code_inj
    (fun D : Diagram C => fun p => Small (Cell D) ∧ Cell D p) _ (fun _ a => a)
  intro D
  by_cases h : Small (Cell D)
  · exact h.sub (fun _ a => a.2)
  · exact ⟨fun _ => 0, fun _ _ a => (h a.1).elim⟩

theorem abundant_root (large : ¬ Small (MaxProfile (C := C))) :
    ∃ D : Diagram C, Abundant D := by
  apply Classical.byContradiction
  intro hn
  apply large
  apply Small.cover Diagram.code Diagram.code_inj Cell
  · intro D
    exact Classical.byContradiction (fun h => hn ⟨D, h⟩)
  · rintro _ ⟨P, c, rfl⟩
    exact ⟨P.piece [], ⟨P, c, rfl⟩, P.piece_over []⟩

theorem two_clean (h : Abundant D) :
    ∃ P Q : Point C, Closed P ∧ Closed Q ∧ Over D.toPoint P ∧ Over D.toPoint Q ∧
      ¬ Exceptional (age P) ∧ ¬ Exceptional (age Q) ∧ age P ≠ age Q := by
  let clean (p : Diagram C → Prop) := Cell D p ∧ ¬ Exceptional p
  have big : ¬ Small clean := by
    intro w
    apply h
    apply (w.join (exceptional_small C)).sub
    intro p hp
    by_cases u : Exceptional p
    · exact .inr u
    · exact .inl ⟨hp, u⟩
  have diff : ∃ p q, clean p ∧ clean q ∧ p ≠ q := by
    apply Classical.byContradiction
    intro k
    exact big ⟨fun _ => 0, fun p q a b _ => Classical.byContradiction
      (fun z => k ⟨p, q, a, b, z⟩)⟩
  obtain ⟨_, _, ⟨⟨⟨P, cp, rfl⟩, hp⟩, up⟩, ⟨⟨⟨Q, cq, rfl⟩, hq⟩, uq⟩, d⟩ := diff
  exact ⟨P, Q, cp, cq, hp, hq, up, uq, d⟩

theorem abundant_children (h : Abundant D) :
    ∃ A B : Diagram C, Abundant A ∧ Abundant B ∧ Over D.toPoint A.toPoint ∧
      Over D.toPoint B.toPoint ∧ Mark A B := by
  obtain ⟨P, Q, cp, cq, p, q, up, uq, d⟩ := two_clean h
  have sep : ∃ a b : Diagram C, Over a.toPoint P ∧ Over b.toPoint Q ∧ Mark a b := by
    apply Classical.byContradiction
    intro m
    exact d (cp.same cq (joint_of_finite (fun a b u v w => m ⟨a, b, u, v, w⟩)))
  obtain ⟨a, b, u, v, w⟩ := sep
  obtain ⟨A, ha, da, aa⟩ := p.combine u
  obtain ⟨B, hb, db, bb⟩ := q.combine v
  refine ⟨A, B, fun sm => up ⟨A, sm, ⟨P, cp, rfl⟩, ha⟩,
    fun sm => uq ⟨B, sm, ⟨Q, cq, rfl⟩, hb⟩, da, db, ?_⟩
  rintro ⟨R, r, s⟩
  exact w ⟨R, aa.trans r, bb.trans s⟩

def grow (start : α) (children : α → Bool → α) : List Bool → α
  | [] => start
  | b :: w => children (grow start children w) b

theorem countable_profiles (nosplit : ¬ Split C) : Small (MaxProfile (C := C)) := by
  apply Classical.byContradiction
  intro big
  obtain ⟨D, hd⟩ := abundant_root big
  let A := {d : Diagram C // Abundant d}
  have step (x : A) : ∃ c : Bool → A, (∀ b, Over x.val.toPoint (c b).val.toPoint) ∧
      Mark (c false).val (c true).val := by
    obtain ⟨a, b, ha, hb, da, db, m⟩ := abundant_children x.property
    refine ⟨fun i => if i then ⟨b, hb⟩ else ⟨a, ha⟩, ?_, m⟩
    intro i
    cases i
    · exact da
    · exact db
  obtain ⟨c, hc⟩ := Classical.skolem.mp step
  let t := grow (α := A) ⟨D, hd⟩ c
  apply nosplit
  exact ⟨fun w => (t w).val, fun w => hc (t w)⟩

theorem representatives (h : ¬ Split C) :
    ∃ p : Point C → Prop, Small p ∧ ∀ P, ∃ Q, p Q ∧ AgeLE P Q := by
  let rep (a : {a : Diagram C → Prop // MaxProfile a}) := choose a.property
  have one : Small (fun _ : {a : Diagram C → Prop // MaxProfile a} => True) := by
    obtain ⟨c, hc⟩ := countable_profiles h
    exact ⟨fun a => c a.val, fun x y _ _ e =>
      Subtype.ext (hc _ _ x.property y.property e)⟩
  refine ⟨_, one.image rep, fun P => ?_⟩
  obtain ⟨Q, j, k⟩ := closed_extension P
  let a : {a : Diagram C → Prop // MaxProfile a} := ⟨age Q, Q, k, rfl⟩
  have eq : age (rep a) = age Q := (choose_spec a.property).2
  refine ⟨rep a, ⟨a, trivial, rfl⟩, fun D d => ?_⟩
  change age (rep a) D
  rw [eq]
  exact d.trans j

end
end

/-! ## Extending an assignment to an induced embedding -/

section
open Classical
noncomputable section

/-! The embedding construction. A finite partial assignment is maintained
by a joint embedding, which may change at each step. -/
variable {C : Constraints} {P Q : Point C} {G U : Graph}

def Strong (C : Constraints) (U : Graph) :=
  ∀ P Q : Point C, Q.g = U → Joint P Q → Over P Q

theorem point_step {p : Point C → Prop}
    (cofinal : ∀ X, ∃ Y, p Y ∧ AgeLE X Y)
    (sat : Saturates U (fun T => ∃ R, p R ∧ R.tail = T))
    (eq : Q.g = U) (joint : Joint P Q)
    (x : Nat) (hx : P.g.V x) (fresh : x ∉ P.a) :
    ∃ (T : Point C) (y : Nat), T.g = U ∧ T.a = y :: Q.a ∧ Joint (P.add x hx fresh) T := by
  obtain ⟨J, ⟨i, e, m⟩, j⟩ := joint
  have new : i x ∉ J.a := by
    rw [← m]
    intro t
    obtain ⟨z, hz, h⟩ := List.mem_map.mp t
    exact fresh ((e.inj (P.live z hz) hx h) ▸ hz)
  let K := J.add (i x) (e.vert hx) new
  obtain ⟨R, pr, dom⟩ := cofinal K
  have tj : K.tail = J := Point.ext rfl rfl
  have a : AgeLE J R.tail := by rw [← tj]; exact dom.tail
  have mate := (j.age.trans a).joint
  obtain ⟨f, ef, mf⟩ := sat R.tail ⟨R, pr, rfl⟩ Q eq mate
  let T : Point C := {
    g := Q.g, free := Q.free, a := R.a.map f
    live := by
      intro z h
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp h
      exact ef.vert (R.live w hw)
    unique := ef.nodup R.live R.unique
  }
  have pt : Over R T := ⟨f, ef, rfl⟩
  have pk : Over (P.add x hx fresh) K :=
    ⟨i, e, by change (x :: P.a).map i = i x :: J.a; rw [List.map_cons, m]⟩
  obtain ⟨g, _, h⟩ := dom _ (K.piece_over [])
  change (i x :: J.a).map g = R.a at h
  change R.a.tail.map f = Q.a at mf
  refine ⟨T, f (g (i x)), eq, ?_, ((pk.age.trans dom).trans pt.age).joint⟩
  change R.a.map f = _
  rw [← h] at mf ⊢
  simp only [List.map_cons, List.tail_cons] at mf ⊢
  rw [mf]

theorem Joint.data (j : Joint P Q) :
    ∃ f, P.a.map f = Q.a ∧
      (∀ x, x ∈ P.a → Q.g.V (f x)) ∧
      (∀ x y, x ∈ P.a → y ∈ P.a → f x = f y → x = y) ∧
      (∀ x y, x ∈ P.a → y ∈ P.a → (Q.g.E (f x) (f y) ↔ P.g.E x y)) := by
  obtain ⟨R, ⟨i, hi, mi⟩, ⟨k, hk, mk⟩⟩ := j
  let f := invOn Q.g.V k ∘ i
  have m : P.a.map f = Q.a := by
    unfold f
    rw [← List.map_map, mi, ← mk, List.map_map]
    exact map_fixed (fun x hx => invOn_left hk.inj (Q.live x hx))
  have v (x) (hx : x ∈ P.a) : Q.g.V (f x) := by
    apply Q.live
    rw [← m]
    exact List.mem_map.mpr ⟨x, hx, rfl⟩
  have h (x) (hx : x ∈ P.a) : k (f x) = i x := by
    have e : P.a.map (k ∘ f) = P.a.map i := by rw [← List.map_map, m, mk, mi]
    exact List.map_inj_left.mp e x hx
  refine ⟨f, m, v, ?_, ?_⟩
  · intro x y hx hy e
    apply hi.inj (P.live x hx) (P.live y hy)
    rw [← h x hx, ← h y hy, e]
  · intro x y hx hy
    rw [← hk.iff_edge (v x hx) (v y hy), h x hx, h y hy,
      hi.iff_edge (P.live x hx) (P.live y hy)]

structure Position (C : Constraints) (G U : Graph) where
  src : Point C
  dst : Point C
  left : src.g = G
  right : dst.g = U
  joint : Joint src dst

namespace Position
variable (s : Position C G U)

def f : Nat → Nat := choose s.joint.data
theorem maps : s.src.a.map s.f = s.dst.a := (choose_spec s.joint.data).1

theorem vert (x) (hx : x ∈ s.src.a) : U.V (s.f x) := by
  rw [← congrArg Graph.V s.right]
  exact (choose_spec s.joint.data).2.1 x hx

theorem inj (x y) (hx : x ∈ s.src.a) (hy : y ∈ s.src.a) :
    s.f x = s.f y → x = y := (choose_spec s.joint.data).2.2.1 x y hx hy

theorem edge (x y) (hx : x ∈ s.src.a) (hy : y ∈ s.src.a) :
    U.E (s.f x) (s.f y) ↔ G.E x y := by
  rw [← congrArg Graph.E s.left, ← congrArg Graph.E s.right]
  exact (choose_spec s.joint.data).2.2.2 x y hx hy

def Extends (t : Position C G U) :=
  ∀ x, x ∈ s.src.a → x ∈ t.src.a ∧ s.f x = t.f x

theorem advance {p : Point C → Prop} (cofinal : ∀ X, ∃ Y, p Y ∧ AgeLE X Y)
    (sat : Saturates U (fun T => ∃ R, p R ∧ R.tail = T)) (x : Nat) :
    ∃ t : Position C G U, s.Extends t ∧ (G.V x → x ∈ t.src.a) := by
  by_cases hx : G.V x
  · by_cases old : x ∈ s.src.a
    · exact ⟨s, fun _ h => ⟨h, rfl⟩, fun _ => old⟩
    have live : s.src.g.V x := by rw [s.left]; exact hx
    obtain ⟨T, y, e, m, j⟩ := point_step cofinal sat s.right s.joint x live old
    let t : Position C G U := ⟨s.src.add x live old, T, s.left, e, j⟩
    have h : (x :: s.src.a).map t.f = y :: s.dst.a := t.maps.trans m
    have a : s.src.a.map s.f = s.src.a.map t.f := s.maps.trans (List.cons.inj h).2.symm
    exact ⟨t, fun z hz => ⟨List.mem_cons.mpr (.inr hz), List.map_inj_left.mp a z hz⟩,
      fun _ => List.mem_cons.mpr (.inl rfl)⟩
  · exact ⟨s, fun _ h => ⟨h, rfl⟩, fun h => (hx h).elim⟩
end Position

theorem strong_of_saturated {p : Point C → Prop}
    (cofinal : ∀ X, ∃ Y, p Y ∧ AgeLE X Y)
    (sat : Saturates U (fun T => ∃ R, p R ∧ R.tail = T)) : Strong C U := by
  intro P Q e j
  let S := Position C P.g U
  let start : S := ⟨P, Q, rfl, e, j⟩
  let step (n : Nat) (s : S) := choose (s.advance cofinal sat n)
  let a := Nat.rec (motive := fun _ => S) start step
  have b (n : Nat) : (a n).Extends (a (n+1)) ∧ (P.g.V n → n ∈ (a (n+1)).src.a) := by
    have eq : a (n+1) = step n (a n) := by unfold a; simp only
    rw [eq]
    exact choose_spec ((a n).advance cofinal sat n)
  have ex {n k : Nat} (l : n ≤ k) : (a n).Extends (a k) := by
    induction l with
    | refl => exact fun _ h => ⟨h, rfl⟩
    | @step i _ ih =>
      intro x hx
      obtain ⟨m, t⟩ := ih x hx
      obtain ⟨d, r⟩ := (b i).1 x m
      exact ⟨d, t.trans r⟩
  let f (x : Nat) := (a (x+1)).f x
  have stable (x) (hx : P.g.V x) {n : Nat} (l : x+1 ≤ n) :
      x ∈ (a n).src.a ∧ f x = (a n).f x := ex l x ((b x).2 hx)
  have emb : Emb P.g U f := by
    have adj (x y) (hx : P.g.V x) (hy : P.g.V y) : U.E (f x) (f y) ↔ P.g.E x y := by
      obtain ⟨mx, fx⟩ := stable x hx (Nat.le_max_left (x+1) (y+1))
      obtain ⟨my, fy⟩ := stable y hy (Nat.le_max_right (x+1) (y+1))
      rw [fx, fy]
      exact (a _).edge x y mx my
    refine ⟨⟨fun {x} hx => (a (x+1)).vert x ((b x).2 hx), ?_,
      fun {x y} h => (adj x y (P.g.ends h).1 (P.g.ends h).2).mpr h⟩,
      fun {x y} hx hy => (adj x y hx hy).mp⟩
    intro x y hx hy he
    obtain ⟨mx, fx⟩ := stable x hx (Nat.le_max_left (x+1) (y+1))
    obtain ⟨my, fy⟩ := stable y hy (Nat.le_max_right (x+1) (y+1))
    exact (a _).inj x y mx my (fx.symm.trans (he.trans fy))
  refine ⟨f, by rw [e]; exact emb, ?_⟩
  have ez : a 0 = start := by rfl
  have init : P.a.map start.f = Q.a := start.maps
  refine Eq.trans (List.map_congr_left ?_) init
  intro x hx
  have b := ex (Nat.zero_le (x+1))
  rw [ez] at b
  exact (b x hx).2.symm

theorem strong_extension (nosplit : ¬ Split C) (ok : Free C G) :
    ∃ U, Free C U ∧ (∃ f, Emb G U f) ∧ Strong C U := by
  obtain ⟨p, hp, cofinal⟩ := representatives nosplit
  obtain ⟨U, free, e, sat⟩ := saturate ok (hp.image Point.tail)
  exact ⟨U, free, e, strong_of_saturated cofinal sat⟩

theorem Strong.finite_test (h : Strong C U) (eq : Q.g = U) :
    Over P Q ↔ AgeLE P Q := ⟨Over.age, fun j => h P Q eq j.joint⟩

theorem sufficient (ok : Free C empty) (je : JointEmbedding C) (no : ¬ Split C) :
    ∃ U, Universal C U ∧ Strong C U := by
  obtain ⟨U, hu, _, st⟩ := strong_extension no ok
  refine ⟨U, ⟨hu, ?_⟩, st⟩
  intro G hg
  have j : Joint (Point.bare G hg) (Point.bare U hu) := je.all rfl rfl
  obtain ⟨f, e, _⟩ := st _ _ rfl j
  exact ⟨f, e⟩

end
end

/-! ## Binary splitting, the obstruction and Theorem 1 -/

section
open Classical
noncomputable section

variable {C : Constraints} {U : Graph} {α : Type}

def Covers (C : Constraints) (F : α → Graph) :=
  (∀ i, Free C (F i)) ∧ ∀ G, Free C G → ∃ i f, Emb G (F i) f

def Injective {X Y : Type} (f : X → Y) := ∀ ⦃x y⦄, f x = f y → x = y
abbrev Bits := Nat → Bool

def path (s : Bits) : Nat → List Bool
  | 0 => []
  | n+1 => s n :: path s n

theorem joint_at {P Q : Point C} {f g : Nat → Nat} (ok : Free C U)
    (e : Emb P.g U f) (j : Emb Q.g U g) (a : P.a.map f = Q.a.map g) : Joint P Q := by
  let R : Point C := {
    g := U, free := ok, a := P.a.map f
    live := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact e.vert (P.live _ hy)
    unique := e.nodup P.live P.unique
  }
  exact ⟨R, ⟨f, e, rfl⟩, ⟨g, j, a.symm⟩⟩

theorem obstruction (split : Split C) {F : α → Graph} (h : Covers C F) :
    ∃ c : Bits → α × Nat, Injective c := by
  obtain ⟨T, t⟩ := split
  have branch (s : Bits) : ∃ P : Point C, ∀ n, Over (T (path s n)).toPoint P := by
    apply chain_upper (fun n => (T (path s n)).toPoint)
    exact fun n => (t _).1 _
  obtain ⟨P, hp⟩ := Classical.skolem.mp branch
  have use (s : Bits) : ∃ i, ∃ f, Emb (P s).g (F i) f := h.2 _ (P s).free
  obtain ⟨idx, hi⟩ := Classical.skolem.mp use
  obtain ⟨f, hf⟩ := Classical.skolem.mp hi
  refine ⟨fun s => (idx s, word ((P s).a.map (f s))), ?_⟩
  intro s q eq
  have ie : idx s = idx q := congrArg Prod.fst eq
  have me : (P s).a.map (f s) = (P q).a.map (f q) := word_inj (congrArg Prod.snd eq)
  have j := joint_at (P := P s) (Q := P q) (h.1 (idx s)) (hf s) (by rw [ie]; exact hf q) me
  have agree (n) (e : path s n = path q n) : s n = q n := by
    have d := (j.down (hp s (n+1))).symm.down (hp q (n+1))
    rw [path, path, e] at d
    have mark := mark_iff.mp (t (path q n)).2
    cases a : s n <;> cases b : q n <;> try rfl
    · rw [a, b] at d
      exact (mark d.symm).elim
    · rw [a, b] at d
      exact (mark d).elim
  have same (n) : path s n = path q n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [path, path, agree n ih, ih]
  exact funext fun n => agree n (same n)

theorem cantor (c : Bits → Nat) (one : Injective c) : False := by
  let r (n : Nat) : Bits := epsilon (fun s => c s = n)
  have left (s : Bits) : r (c s) = s :=
    one (epsilon_spec (show ∃ t, c t = c s from ⟨s, rfl⟩))
  let d : Bits := fun n => !(r n n)
  have h : (!(r (c d) (c d))) = d (c d) := rfl
  rw [left] at h
  cases t : d (c d) <;> simp [t] at h

theorem no_small_cover (split : Split C) {F : α → Graph} (h : Covers C F)
    (code : α → Nat) (one : Injective code) : False := by
  obtain ⟨c, inj⟩ := obstruction split h
  apply cantor (fun s => pair (code (c s).1) (c s).2)
  intro x y he
  obtain ⟨i, m⟩ := pair_inj he
  exact inj (Prod.ext (one i) m)

theorem Universal.no_split (h : Universal C U) : ¬ Split C := by
  intro split
  have cov : Covers C (fun _ : Unit => U) := ⟨fun _ => h.1, fun G ok => ⟨(), h.2 G ok⟩⟩
  exact no_small_cover split cov (fun _ => 0) (by intro x y _; cases x; cases y; rfl)

theorem Universal.joint_embedding (h : Universal C U) : JointEmbedding C := by
  intro D B d b marked
  obtain ⟨f, hf⟩ := h.2 _ D.free
  obtain ⟨g, hg⟩ := h.2 _ B.free
  exact mark_iff.mp marked (joint_at h.1 hf hg (by rw [d, b]; rfl))

theorem universal_iff (C : Constraints) :
    HasUniversal C ↔ Free C empty ∧ JointEmbedding C ∧ ¬ Split C := by
  constructor
  · rintro ⟨U, h⟩
    exact ⟨h.1.ofWeak (empty_emb _).toWeak, h.joint_embedding, h.no_split⟩
  · rintro ⟨ok, je, ns⟩
    obtain ⟨U, u, _⟩ := sufficient ok je ns
    exact ⟨U, u⟩

/-- The two tests under the standing assumption that the empty graph is allowed. -/
theorem theorem1 (ok : Free C empty) :
    HasUniversal C ↔ JointEmbedding C ∧ ¬ Split C := by
  rw [universal_iff]
  exact ⟨And.right, fun h => ⟨ok, h⟩⟩

end
end

/-! ## Finite algorithms and their specifications -/

section

/-! Executable finite comparisons. The same record, with labels filled in,
represents an individual table entry. -/
structure Raw where
  vs : List Nat
  arcs : List (Nat × Nat)
  labels : List Nat := []
  deriving Repr, DecidableEq

namespace Raw
variable {A B : Raw} {f : Nat → Nat} {C : List Raw}

def edge (A : Raw) (x y : Nat) : Bool :=
  decide (x ∈ A.vs ∧ y ∈ A.vs ∧ x ≠ y ∧ ((x,y) ∈ A.arcs ∨ (y,x) ∈ A.arcs))

def graph (A : Raw) : Graph where
  V x := x ∈ A.vs
  E x y := A.edge x y = true
  ends := by
    intro x y e
    simp only [edge, decide_eq_true_eq] at e
    exact ⟨e.1, e.2.1⟩
  sym := by
    intro x y e
    simp only [edge, decide_eq_true_eq] at e ⊢
    exact ⟨e.2.1, e.1, Ne.symm e.2.2.1, e.2.2.2.symm⟩
  loop := by simp [edge]

theorem edges {x y : Nat} :
    A.graph.E x y ↔ x ∈ A.vs ∧ y ∈ A.vs ∧ x ≠ y ∧ ((x,y) ∈ A.arcs ∨ (y,x) ∈ A.arcs) :=
  decide_eq_true_iff

def finite (A : Raw) : FinGraph := ⟨A.graph, A.vs, fun _ => Iff.rfl⟩
def constraints (C : List Raw) : Constraints := C.map finite

def assignments (values : Nat → List Nat) : List Nat → List (Nat → Nat)
  | [] => [id]
  | x :: xs => (values x).flatMap fun y =>
    (assignments values xs).map fun g z => if z = x then y else g z

theorem assignments_complete (values : Nat → List Nat) (xs : List Nat) (f : Nat → Nat)
    (h : ∀ x, x ∈ xs → f x ∈ values x) :
    ∃ g, g ∈ assignments values xs ∧ ∀ x, x ∈ xs → f x = g x := by
  induction xs with
  | nil => exact ⟨id, by simp [assignments], by simp⟩
  | cons x xs ih =>
    obtain ⟨g, hg, agree⟩ := ih (fun z hz => h z (List.mem_cons.mpr (.inr hz)))
    refine ⟨fun z => if z = x then f x else g z, ?_, ?_⟩
    · exact List.mem_flatMap.mpr ⟨f x, h x (by simp), List.mem_map.mpr ⟨g, hg, rfl⟩⟩
    · intro z hz
      dsimp only
      split
      · next e => rw [e]
      · next e => exact agree z ((List.mem_cons.mp hz).resolve_left e)

def weakTest (A B : Raw) (f : Nat → Nat) : Bool :=
  A.vs.all fun x => decide (f x ∈ B.vs) &&
    A.vs.all fun y => decide ((f x = f y → x = y) ∧ (A.edge x y = true → B.edge (f x) (f y) = true))

theorem weak_spec : weakTest A B f = true ↔ Weak A.graph B.graph f := by
  simp only [weakTest, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro h
    exact {
      vert := fun {x} hx => (h x hx).1
      inj := fun {x y} hx hy => ((h x hx).2 y hy).1
      edges := fun {x y} e => ((h x (A.graph.ends e).1).2 y (A.graph.ends e).2).2 e
    }
  · intro h x hx
    exact ⟨h.vert hx, fun y hy => ⟨h.inj hx hy, fun e => h.edges (x := x) (y := y) e⟩⟩

def inducedTest (A B : Raw) (f : Nat → Nat) : Bool :=
  weakTest A B f && A.vs.all fun x =>
    A.vs.all fun y => decide (B.edge (f x) (f y) = true → A.edge x y = true)

theorem induced_spec : inducedTest A B f = true ↔ Emb A.graph B.graph f := by
  simp only [inducedTest, Bool.and_eq_true, weak_spec, List.all_eq_true, decide_eq_true_eq]
  exact ⟨fun h => ⟨h.1, fun {x y} hx hy => h.2 x hx y hy⟩,
    fun h => ⟨h.toWeak, fun _ x _ y => h.reflect x y⟩⟩

def occurs (A B : Raw) : Bool :=
  (assignments (fun _ => B.vs) A.vs).any (weakTest A B)

theorem occurs_spec : occurs A B = true ↔ ∃ f, Weak A.graph B.graph f := by
  simp only [occurs, List.any_eq_true, weak_spec]
  constructor
  · rintro ⟨f, _, h⟩; exact ⟨f, h⟩
  · rintro ⟨f, e⟩
    obtain ⟨g, hg, a⟩ := assignments_complete (fun _ => B.vs) A.vs f
      (fun x hx => e.vert hx)
    refine ⟨g, hg, ?_⟩
    constructor
    · intro x hx; rw [← a x hx]; exact e.vert hx
    · intro x y hx hy he
      rw [← a x hx, ← a y hy] at he
      exact e.inj hx hy he
    · intro x y h
      rw [← a x (A.graph.ends h).1, ← a y (A.graph.ends h).2]
      exact e.edges h

def allowed (C : List Raw) (B : Raw) : Bool := !(C.any (fun A => occurs A B))

theorem allowed_spec : allowed C B = true ↔ Free (constraints C) B.graph := by
  simp only [allowed, Bool.not_eq_true', ← Bool.not_eq_true, List.any_eq_true, occurs_spec]
  constructor
  · intro h F m f e
    obtain ⟨A, ha, rfl⟩ := List.mem_map.mp m
    exact h ⟨A, ha, f, e⟩
  · rintro h ⟨A, ha, f, e⟩
    exact h A.finite (List.mem_map.mpr ⟨A, ha, rfl⟩) f e

def valid (C : List Raw) (A : Raw) : Bool :=
  allowed C A && decide A.labels.Nodup && A.labels.all (fun x => decide (x ∈ A.vs))

theorem valid_spec : valid C A = true ↔
    (Free (constraints C) A.graph ∧ A.labels.Nodup) ∧ ∀ x, x ∈ A.labels → A.graph.V x := by
  simp only [valid, Bool.and_eq_true, allowed_spec, decide_eq_true_eq, List.all_eq_true]
  rfl

def read (A : Raw) (h : valid C A = true) : Diagram (constraints C) where
  g := A.graph
  free := (valid_spec.mp h).1.1
  a := A.labels
  live := (valid_spec.mp h).2
  unique := (valid_spec.mp h).1.2
  fin := A.finite.fin

def overTest (A B : Raw) : Bool :=
  (assignments (fun _ => B.vs) A.vs).any fun f =>
    inducedTest A B f && decide (A.labels.map f = B.labels)

theorem over_spec (a : valid C A = true) (b : valid C B = true) :
    overTest A B = true ↔ Over (A.read a).toPoint (B.read b).toPoint := by
  simp only [overTest, List.any_eq_true, Bool.and_eq_true, induced_spec, decide_eq_true_eq]
  constructor
  · rintro ⟨f, _, e, h⟩; exact ⟨f, e, h⟩
  · rintro ⟨f, e, h⟩
    obtain ⟨g, hg, t⟩ := assignments_complete (fun _ => B.vs) A.vs f
      (fun x hx => e.vert hx)
    have m : A.labels.map f = A.labels.map g :=
      List.map_congr_left (fun x hx => t x ((A.read a).live x hx))
    exact ⟨g, hg, e.rename t, m.symm.trans h⟩

theorem present (D : FinGraph) (a : List Nat) : ∃ A : Raw, A.graph = D.g ∧ A.labels = a := by
  classical
  obtain ⟨l, hl⟩ := D.fin
  let es := l.flatMap fun x => (l.filter (fun y => decide (D.g.E x y))).map (fun y => (x,y))
  have em (x y) : (x,y) ∈ es ↔ D.g.E x y := by
    constructor
    · intro h
      obtain ⟨u, _, t⟩ := List.mem_flatMap.mp h
      obtain ⟨v, hv, e⟩ := List.mem_map.mp t
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact of_decide_eq_true (List.mem_filter.mp hv).2
    · intro e
      exact List.mem_flatMap.mpr ⟨x, (hl _).mp (D.g.ends e).1, List.mem_map.mpr
        ⟨y, List.mem_filter.mpr ⟨(hl _).mp (D.g.ends e).2, decide_eq_true e⟩, rfl⟩⟩
  refine ⟨⟨l, es, a⟩, Graph.ext (fun x => (hl x).symm) ?_, rfl⟩
  intro x y
  rw [edges]
  constructor
  · intro h
    rcases h.2.2.2 with m | m
    · exact (em _ _).mp m
    · exact D.g.sym ((em _ _).mp m)
  · intro h
    exact ⟨(hl _).mp (D.g.ends h).1, (hl _).mp (D.g.ends h).2,
      fun e => D.g.loop x (e.symm ▸ h), .inl ((em _ _).mpr h)⟩

theorem presentList (F : Constraints) : ∃ C : List Raw, constraints C = F := by
  induction F with
  | nil => exact ⟨[], rfl⟩
  | cons D l ih =>
    obtain ⟨C, rfl⟩ := ih
    obtain ⟨A, e, _⟩ := present D []
    have eq : A.finite = D := by cases D; unfold finite; cases e; rfl
    exact ⟨A :: C, congrArg (fun x => x :: constraints C) eq⟩

theorem presentDiagram (D : Diagram (constraints C)) :
    ∃ (A : Raw) (h : valid C A = true), A.read h = D := by
  obtain ⟨A, e, a⟩ := present ⟨D.g, D.fin⟩ D.a
  change A.graph = D.g at e
  have v : valid C A = true := by
    rw [valid_spec, e, a]
    exact ⟨⟨D.free, D.unique⟩, D.live⟩
  have m : (A.read v).toPoint = D.toPoint := Point.ext e a
  have ext : ∀ X Y : Diagram (constraints C), X.toPoint = Y.toPoint → X = Y := by
    intro X Y k; cases X; cases Y; cases k; rfl
  exact ⟨A, v, ext _ _ m⟩

def actualEdges (A : Raw) : List (Nat × Nat) :=
  A.vs.flatMap fun x => (A.vs.filter (A.edge x)).map fun y => (x,y)

theorem actual_spec {x y : Nat} : (x,y) ∈ A.actualEdges ↔ A.graph.E x y := by
  constructor
  · intro h
    obtain ⟨u, _, t⟩ := List.mem_flatMap.mp h
    obtain ⟨v, hv, e⟩ := List.mem_map.mp t
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact (List.mem_filter.mp hv).2
  · intro e
    exact List.mem_flatMap.mpr ⟨x, (A.graph.ends e).1, List.mem_map.mpr
      ⟨y, List.mem_filter.mpr ⟨(A.graph.ends e).2, e⟩, rfl⟩⟩

def merge (A B : Raw) (f : Nat → Nat) : Raw :=
  ⟨A.vs ++ B.vs.map f,
   A.actualEdges ++ B.actualEdges.map (fun p => (f p.1, f p.2)), A.labels⟩

theorem mergedV {x : Nat} :
    (merge A B f).graph.V x ↔ A.graph.V x ∨ ∃ y, B.graph.V y ∧ f y = x := by
  simp only [graph, merge, List.mem_append, List.mem_map]

theorem mergedE {x y : Nat} (e : (merge A B f).graph.E x y) :
    A.graph.E x y ∨ ∃ u v, B.graph.E u v ∧ f u = x ∧ f v = y := by
  rcases (edges.mp e).2.2.2 with t | t
  · rcases List.mem_append.mp t with m | m
    · exact .inl (actual_spec.mp m)
    · obtain ⟨⟨u,v⟩, a, b⟩ := List.mem_map.mp m
      exact .inr ⟨u, v, actual_spec.mp a, Prod.mk.inj b⟩
  · rcases List.mem_append.mp t with m | m
    · exact .inl (A.graph.sym (actual_spec.mp m))
    · obtain ⟨⟨u,v⟩, a, b⟩ := List.mem_map.mp m
      obtain ⟨i,j⟩ := Prod.mk.inj b
      exact .inr ⟨v, u, B.graph.sym (actual_spec.mp a), j, i⟩

theorem leftEdges {x y : Nat} (e : A.graph.E x y) : (merge A B f).graph.E x y := by
  have a := edges.mp e
  exact edges.mpr ⟨List.mem_append.mpr (.inl a.1), List.mem_append.mpr (.inl a.2.1),
    a.2.2.1, .inl (List.mem_append.mpr (.inl (actual_spec.mpr e)))⟩

theorem rightEdges {x y : Nat} (e : B.graph.E x y) (ne : f x ≠ f y) :
    (merge A B f).graph.E (f x) (f y) := by
  have a := edges.mp e
  exact edges.mpr ⟨List.mem_append.mpr (.inr (List.mem_map.mpr ⟨x, a.1, rfl⟩)),
    List.mem_append.mpr (.inr (List.mem_map.mpr ⟨y, a.2.1, rfl⟩)),
    ne, .inl (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨(x,y), actual_spec.mpr e, rfl⟩)))⟩

def freshName (A : Raw) (y : Nat) := A.vs.sum + 1 + y

theorem unused (A : Raw) (y : Nat) : freshName A y ∉ A.vs := by
  have b (x) (l : List Nat) (m : x ∈ l) : x ≤ l.sum := by
    induction l with
    | nil => simp at m
    | cons a t ih =>
      rw [List.sum_cons]
      rcases List.mem_cons.mp m with rfl | h
      · omega
      · have := ih h; omega
  intro m
  have := b _ _ m
  unfold freshName at this
  omega

def identifications (A B : Raw) : List (Nat → Nat) :=
  assignments (fun y => A.freshName y :: A.vs) B.vs

variable {H : Graph} {i j : Nat → Nat}

theorem identify (e : Emb A.graph H i) (j : Nat → Nat) (B : Raw) :
    ∃ f, f ∈ identifications A B ∧ ∃ w : Nat → Nat,
      (∀ x, A.graph.V x → w x = i x) ∧
      (∀ y, B.graph.V y → w (f y) = j y) ∧
      (∀ x y, A.graph.V x → B.graph.V y → i x = j y → x = f y) := by
  classical
  let old (y x) := A.graph.V x ∧ i x = j y
  let g (y) := if h : ∃ x, old y x then Classical.choose h else A.freshName y
  have alt (y) : old y (g y) ∨ (g y = A.freshName y ∧ ¬ ∃ x, old y x) := by
    unfold g
    split
    · next h => exact .inl (Classical.choose_spec h)
    · next h => exact .inr ⟨rfl, h⟩
  have mem (y) (_ : y ∈ B.vs) : g y ∈ A.freshName y :: A.vs := by
    rcases alt y with h | h
    · exact List.mem_cons.mpr (.inr h.1)
    · exact List.mem_cons.mpr (.inl h.1)
  obtain ⟨f, hf, agr⟩ := assignments_complete (fun y => A.freshName y :: A.vs) B.vs g mem
  let w (z : Nat) := if z ∈ A.vs then i z else j (z - (A.vs.sum + 1))
  have left (x) (hx : A.graph.V x) : w x = i x := ite_eq_left hx
  refine ⟨f, hf, w, left, ?_, ?_⟩
  · intro y hy
    rw [← agr y hy]
    rcases alt y with h | h
    · exact (left _ h.1).trans h.2
    · rw [h.1]
      unfold w
      rw [ite_eq_right (unused A y)]
      unfold freshName
      rw [Nat.add_sub_cancel_left]
  · intro x y hx hy eq
    rw [← agr y hy]
    rcases alt y with h | h
    · exact e.inj hx h.1 (eq.trans h.2.symm)
    · exact (h.2 ⟨x, hx, eq⟩).elim

theorem liftMerge (e : Emb A.graph H i) (d : Emb B.graph H j) {w : Nat → Nat}
    (l : ∀ x, A.graph.V x → w x = i x) (r : ∀ y, B.graph.V y → w (f y) = j y)
    (matchEq : ∀ x y, A.graph.V x → B.graph.V y → i x = j y → x = f y) :
    Weak (merge A B f).graph H w := by
  have cross (x y) (hx : A.graph.V x) (hy : B.graph.V y) (eq : w x = w (f y)) :
      x = f y := matchEq _ _ hx hy ((l x hx).symm.trans (eq.trans (r y hy)))
  constructor
  · intro x hx
    rcases mergedV.mp hx with a | ⟨y, b, rfl⟩
    · rw [l _ a]; exact e.vert a
    · rw [r _ b]; exact d.vert b
  · intro x y hx hy h
    rcases mergedV.mp hx with a | ⟨u, a, rfl⟩ <;>
      rcases mergedV.mp hy with b | ⟨v, b, rfl⟩
    · rw [l _ a, l _ b] at h; exact e.inj a b h
    · exact cross _ _ a b h
    · exact (cross _ _ b a h.symm).symm
    · rw [r _ a, r _ b] at h; exact congrArg f (d.inj a b h)
  · intro x y h
    rcases mergedE h with a | ⟨u, v, b, rfl, rfl⟩
    · rw [l _ (A.graph.ends a).1, l _ (A.graph.ends a).2]; exact e.edges a
    · rw [r _ (B.graph.ends b).1, r _ (B.graph.ends b).2]; exact d.edges b

theorem mergeEmbeddings (e : Emb A.graph H i) (d : Emb B.graph H j) {w : Nat → Nat}
    (l : ∀ x, A.graph.V x → w x = i x) (r : ∀ y, B.graph.V y → w (f y) = j y)
    (lift : Weak (merge A B f).graph H w) :
    Emb A.graph (merge A B f).graph id ∧ Emb B.graph (merge A B f).graph f := by
  have inj : OneToOne B.graph f := by
    intro x y hx hy eq
    apply d.inj hx hy
    rw [← r _ hx, ← r _ hy, eq]
  constructor
  · refine ⟨⟨fun v => mergedV.mpr (.inl v), fun _ _ h => h, fun h => leftEdges h⟩, ?_⟩
    intro x y hx hy h
    apply e.reflect hx hy
    rw [← l _ hx, ← l _ hy]
    exact lift.edges h
  · refine ⟨⟨fun {x} v => mergedV.mpr (.inr ⟨x, v, rfl⟩), inj, ?_⟩, ?_⟩
    · intro x y h
      apply rightEdges h
      intro eq
      exact (edges.mp h).2.2.1 (inj (B.graph.ends h).1 (B.graph.ends h).2 eq)
    · intro x y hx hy h
      apply d.reflect hx hy
      rw [← r _ hx, ← r _ hy]
      exact lift.edges h

/-- A finite search over partial identifications. -/
def jointTest (C : List Raw) (A B : Raw) : Bool :=
  (identifications A B).any fun f =>
    let M := merge A B f
    decide (B.labels.map f = A.labels) && inducedTest A M id &&
      inducedTest B M f && allowed C M

theorem joint_spec (a : valid C A = true) (b : valid C B = true) :
    jointTest C A B = true ↔ Joint (A.read a).toPoint (B.read b).toPoint := by
  simp only [jointTest, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    induced_spec, allowed_spec]
  constructor
  · rintro ⟨f, _, ⟨⟨m, e⟩, d⟩, ok⟩
    let T : Point (constraints C) := {
      g := (merge A B f).graph, free := ok, a := A.labels
      live := fun x hx => e.vert ((A.read a).live x hx)
      unique := (A.read a).unique
    }
    exact ⟨T, ⟨id, e, List.map_id _⟩, ⟨f, d, m⟩⟩
  · rintro ⟨R, ⟨i, e, mi⟩, ⟨j, d, mj⟩⟩
    change Emb A.graph R.g i at e
    change Emb B.graph R.g j at d
    obtain ⟨f, hf, w, l, r, cross⟩ := identify e j B
    have lift := liftMerge e d l r cross
    obtain ⟨ea, eb⟩ := mergeEmbeddings e d l r lift
    refine ⟨f, hf, ⟨⟨?_, ea⟩, eb⟩, R.free.ofWeak lift⟩
    have me : B.labels.map j = A.labels.map i := mj.trans mi.symm
    have sub : ∀ x, x ∈ B.labels → j x ∈ A.labels.map i := by
      intro x hx
      rw [← me]
      exact List.mem_map.mpr ⟨x, hx, rfl⟩
    have m : (B.labels.map j).map (invOn A.graph.V i) = A.labels := by
      rw [me, List.map_map]
      exact map_fixed fun x hx => invOn_left e.inj ((A.read a).live x hx)
    rw [List.map_map] at m
    refine Eq.trans (List.map_congr_left ?_) m
    intro x hx
    obtain ⟨z, hz, eq⟩ := List.mem_map.mp (sub x hx)
    have v := (A.read a).live z hz
    exact (cross _ _ v ((B.read b).live x hx) eq).symm.trans
      (by change z = invOn A.graph.V i (j x); rw [← eq, invOn_left e.inj v])

def marked (C : List Raw) (A B : Raw) : Bool := !(jointTest C A B)

theorem marked_spec (a : valid C A = true) (b : valid C B = true) :
    marked C A B = true ↔ Mark (A.read a) (B.read b) := by
  rw [marked, Bool.not_eq_true', ← Bool.not_eq_true, joint_spec a b, mark_iff]

end Raw

end

/-! ## Frontiers and infinite runs -/

section

variable {α : Type} {r : α → α → Prop}

theorem noDescent (wf : WellFounded r) (s : Nat → α) (h : ∀ n, r (s (n+1)) (s n)) :
    False := by
  have a : ∀ x, ∀ n, s n = x → False := by
    intro x
    induction x using wf.induction with
    | h x ih =>
      intro n e
      subst x
      exact ih _ (h n) (n+1) rfl
  exact a _ 0 rfl

theorem wf_of_noDescent (h : ∀ s : Nat → α, (∀ n, r (s (n+1)) (s n)) → False) :
    WellFounded r := by
  classical
  refine ⟨fun x => ?_⟩
  apply Classical.byContradiction
  intro hn
  let A := {a : α // ¬ Acc r a}
  have next (a : A) : ∃ b : A, r b.val a.val := by
    apply Classical.byContradiction
    intro m
    apply a.property
    exact Acc.intro _ (fun b e => Classical.byContradiction (fun u => m ⟨⟨b, u⟩, e⟩))
  obtain ⟨f, hf⟩ := Classical.skolem.mp next
  let s := Nat.rec (motive := fun _ => A) ⟨x, hn⟩ (fun _ => f)
  apply h (fun n => (s n).val)
  intro n
  have t : s (n+1) = f (s n) := by unfold s; simp only
  rw [t]
  exact hf _

namespace TestTree
open Raw
variable {C : List Raw}

def nilGraph : Raw := ⟨[], [], []⟩

theorem nilGraph_eq : nilGraph.graph = empty := by
  apply Graph.ext
  · simp [nilGraph, Raw.graph, empty]
  · simp [nilGraph, Raw.graph, empty, edge]

def clash (C : List Raw) (A B : Raw) : Bool :=
  ((valid C A && valid C B) && (A.labels.isEmpty && B.labels.isEmpty)) && marked C A B

theorem clash_iff : (∃ A B, clash C A B = true) ↔ ¬ JointEmbedding (constraints C) := by
  classical
  simp only [clash, Bool.and_eq_true, List.isEmpty_iff]
  constructor
  · rintro ⟨A, B, ⟨⟨a, b⟩, x, y⟩, m⟩ h
    exact h (A.read a) (B.read b) x y ((marked_spec a b).mp m)
  · intro hn
    apply Classical.byContradiction
    intro h
    apply hn
    intro D B d b m
    obtain ⟨X, x, rfl⟩ := presentDiagram D
    obtain ⟨Y, y, rfl⟩ := presentDiagram B
    exact h ⟨X, Y, ⟨⟨x, y⟩, d, b⟩, (marked_spec x y).mpr m⟩

def kids (C : List Raw) (A B D : Raw) : Bool :=
  (valid C B && valid C D) && (overTest A B && overTest A D) && marked C B D

def expand (C : List Raw) (xs ys : List Raw) : Bool :=
  (!xs.isEmpty) && xs.all (fun A =>
    valid C A && ys.any (fun B => ys.any (fun D => kids C A B D)))

theorem expand_spec {xs ys : List Raw} : expand C xs ys = true ↔
    xs ≠ [] ∧ ∀ A, A ∈ xs → valid C A = true ∧ ∃ B, B ∈ ys ∧ ∃ D, D ∈ ys ∧
      ((valid C B = true ∧ valid C D = true) ∧
      (overTest A B = true ∧ overTest A D = true)) ∧ marked C B D = true := by
  simp only [expand, kids, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
    List.isEmpty_iff, List.all_eq_true, List.any_eq_true]

def words : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (words n).flatMap (fun w => [false :: w, true :: w])

theorem words_nonempty (n : Nat) : ∃ w, w ∈ words n := by
  induction n with
  | zero => exact ⟨[], by simp [words]⟩
  | succ n ih =>
    obtain ⟨w, h⟩ := ih
    exact ⟨false :: w, List.mem_flatMap.mpr ⟨w, h, by simp⟩⟩

theorem split_expands (sp : Split (constraints C)) :
    ∃ seq : Nat → List Raw, ∀ n, expand C (seq n) (seq (n+1)) = true := by
  obtain ⟨T, t⟩ := sp
  obtain ⟨F, hf⟩ := Classical.skolem.mp (fun w => presentDiagram (T w))
  have ok (w) := (hf w).choose
  have eq (w) : (F w).read (ok w) = T w := (hf w).choose_spec
  refine ⟨fun n => (words n).map F, fun n => expand_spec.mpr ⟨?_, ?_⟩⟩
  · obtain ⟨w, hw⟩ := words_nonempty n
    intro h
    have m : F w ∈ (words n).map F := List.mem_map.mpr ⟨w, hw, rfl⟩
    dsimp only at h
    rw [h] at m
    exact List.not_mem_nil m
  · intro A ha
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ha
    have mem (b : Bool) : F (b :: w) ∈ (words (n+1)).map F := by
      exact List.mem_map.mpr ⟨_, List.mem_flatMap.mpr ⟨w, hw, by cases b <;> simp⟩, rfl⟩
    have emb (b : Bool) : overTest (F w) (F (b :: w)) = true := by
      rw [over_spec (ok w) (ok _), eq, eq]
      exact (t w).1 b
    refine ⟨ok _, _, mem false, _, mem true, ⟨⟨ok _, ok _⟩, emb _, emb _⟩, ?_⟩
    rw [marked_spec (ok _) (ok _), eq, eq]
    exact (t w).2

theorem expands_split (seq : Nat → List Raw)
    (step : ∀ n, expand C (seq n) (seq (n+1)) = true) : Split (constraints C) := by
  let S := {v : Nat × Raw // v.2 ∈ seq v.1}
  have val (s : S) : valid C s.val.2 = true :=
    ((expand_spec.mp (step _)).2 _ s.property).1
  let D (s : S) := s.val.2.read (val s)
  have next (s : S) : ∃ f : Bool → S, (∀ b, Over (D s).toPoint (D (f b)).toPoint) ∧
      Mark (D (f false)) (D (f true)) := by
    obtain ⟨_, B, hb, A, ha, ⟨⟨b,a⟩, e,d⟩, m⟩ :=
      (expand_spec.mp (step s.val.1)).2 _ s.property
    let x : S := ⟨(s.val.1+1,B), hb⟩
    let y : S := ⟨(s.val.1+1,A), ha⟩
    refine ⟨fun i => if i then y else x, ?_, (marked_spec b a).mp m⟩
    intro i
    cases i
    · exact (over_spec (val s) b).mp e
    · exact (over_spec (val s) a).mp d
  obtain ⟨f, hf⟩ := Classical.skolem.mp next
  have ex : ∃ A, A ∈ seq 0 := by
    have h := (expand_spec.mp (step 0)).1
    cases e : seq 0 with
    | nil => exact (h e).elim
    | cons a t => exact ⟨a, by simp⟩
  obtain ⟨A, hA⟩ := ex
  let w := grow (α := S) ⟨(0,A), hA⟩ f
  exact ⟨fun t => D (w t), fun t => hf (w t)⟩

inductive Move where
  | void
  | pairObstruction (A B : Raw)
  | level (xs : List Raw)
  deriving DecidableEq, Repr

def step (C : List Raw) : Move → Move → Bool
  | .void, .void => !(allowed C nilGraph)
  | .pairObstruction A B, .pairObstruction D E =>
      decide (A = D ∧ B = E) && clash C D E
  | .level ys, .level xs => expand C xs ys
  | _, _ => false

def Below (C : List Raw) (b a : Move) := step C b a = true

theorem universal_iff_wf (C : List Raw) :
    HasUniversal (constraints C) ↔ WellFounded (Below C) := by
  classical
  rw [universal_iff]
  constructor
  · rintro ⟨ok, je, ns⟩
    have e : allowed C nilGraph = true := by rw [allowed_spec, nilGraph_eq]; exact ok
    have no (A B) : clash C A B ≠ true := fun h => clash_iff.mp ⟨A, B, h⟩ je
    let row : Move → List Raw
      | .level xs => xs
      | _ => []
    have toRow {a b} (h : Below C b a) : expand C (row a) (row b) = true := by
      cases a <;> cases b <;> simp only [Below, step, e, Bool.not_true, Bool.and_eq_true] at h
      all_goals try contradiction
      · exact (no _ _ h.2).elim
      · exact h
    apply wf_of_noDescent
    exact fun s h => ns (expands_split (fun n => row (s n)) (fun n => toRow (h n)))
  · intro wf
    have noLoop (x : Move) : ¬ Below C x x := fun h => noDescent wf (fun _ => x) (fun _ => h)
    refine ⟨?_, ?_, ?_⟩
    · have h := noLoop .void
      simpa only [Below, step, Bool.not_eq_true', Bool.not_eq_false, allowed_spec,
        nilGraph_eq] using h
    · apply Classical.byContradiction
      intro h
      obtain ⟨A, B, c⟩ := clash_iff.mpr h
      exact noLoop (.pairObstruction A B) (by simp [Below, step, c])
    · intro sp
      obtain ⟨s, hs⟩ := split_expands sp
      exact noDescent wf (fun n => .level (s n)) hs

end TestTree

end

/-! ## The linear well-order test -/

section

/-! The Kleene–Brouwer order on finite paths. -/
namespace KB
variable {α : Type}

def lt (c : α → Nat) : List α → List α → Bool
  | [], _ => false
  | _ :: _, [] => true
  | x :: u, y :: v => if c x = c y then lt c u v else decide (c x < c y)

variable {c : α → Nat} {s : α → α → Bool}

theorem cons_lt {x y : α} {u v : List α} :
    lt c (x::u) (y::v) = true ↔ c x < c y ∨ (c x = c y ∧ lt c u v = true) := by
  by_cases e : c x = c y
  · simp [lt, e]
  · simp [lt, e]

theorem irrefl (c : α → Nat) (x : List α) : lt c x x ≠ true := by
  induction x with
  | nil => simp [lt]
  | cons a t ih => simpa only [lt, ite_true] using ih

theorem trans {x y z : List α} (e : lt c x y = true) (d : lt c y z = true) :
    lt c x z = true := by
  induction x generalizing y z with
  | nil => simp [lt] at e
  | cons a t ih =>
    cases y with
    | nil => simp [lt] at d
    | cons b u =>
      cases z with
      | nil => rfl
      | cons f v =>
        apply cons_lt.mpr
        rcases cons_lt.mp e with l | ⟨l, h⟩ <;> rcases cons_lt.mp d with m | ⟨m, j⟩
        · exact .inl (Nat.lt_trans l m)
        · exact .inl (by omega)
        · exact .inl (by omega)
        · exact .inr ⟨l.trans m, ih h j⟩

theorem total (inj : Injective c) (x y : List α) :
    lt c x y = true ∨ x = y ∨ lt c y x = true := by
  induction x generalizing y with
  | nil => cases y <;> simp [lt]
  | cons a t ih =>
    cases y with
    | nil => exact .inl rfl
    | cons b u =>
      by_cases e : c a = c b
      · obtain rfl := inj e
        simpa [lt] using ih u
      · by_cases d : c a < c b
        · exact .inl (cons_lt.mpr (.inl d))
        · exact .inr (.inr (cons_lt.mpr (.inl (by omega))))

def legal (s : α → α → Bool) : Option α → α → Bool
  | none, _ => true
  | some a, b => s b a

def follows (s : α → α → Bool) (start : Option α) : List α → Bool
  | [] => true
  | x :: t => legal s start x && follows s (some x) t

abbrev Node (s : α → α → Bool) := {l : List α // follows s none l = true}

def Before (s : α → α → Bool) (c : α → Nat) (x y : Node s) := lt c x.val y.val = true

def Minimal (c : α → Nat) (s : α → α → Bool) (a : Option α) :=
  ∀ p : List α → Prop, (∃ l, follows s a l = true ∧ p l) →
    ∃ l, follows s a l = true ∧ p l ∧
      ∀ m, follows s a m = true → p m → lt c m l ≠ true

theorem minCode (c : α → Nat) (p : α → Prop) (h : ∃ a, p a) :
    ∃ a, p a ∧ ∀ b, p b → ¬ c b < c a := by
  classical
  have t (n : Nat) (e : ∃ a, p a ∧ c a = n) : ∃ a, p a ∧ ∀ b, p b → ¬ c b < c a := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      obtain ⟨a, ha, rfl⟩ := e
      by_cases u : ∃ b, p b ∧ c b < c a
      · obtain ⟨b, hb, l⟩ := u
        exact ih _ l ⟨b, hb, rfl⟩
      · exact ⟨a, ha, fun b hb m => u ⟨b, hb, m⟩⟩
  obtain ⟨a, pa⟩ := h
  exact t _ ⟨a, pa, rfl⟩

theorem minStep (inj : Injective c) (a : Option α)
    (ih : ∀ b, legal s a b = true → Minimal c s (some b)) : Minimal c s a := by
  classical
  intro p h
  let good (b : α) := legal s a b = true ∧ ∃ t, follows s (some b) t = true ∧ p (b :: t)
  by_cases has : ∃ b, good b
  · obtain ⟨b, ⟨hb, ex⟩, small⟩ := minCode c good has
    obtain ⟨t, ht, m, least⟩ := ih b hb (fun t => p (b :: t)) ex
    refine ⟨b::t, by simp only [follows, hb, ht, Bool.and_self], m, ?_⟩
    intro l hl pl e
    cases l with
    | nil => simp [lt] at e
    | cons x u =>
      obtain ⟨hx, hu⟩ := Bool.and_eq_true _ _ |>.mp hl
      rcases cons_lt.mp e with d | ⟨d,k⟩
      · exact small x ⟨hx, u, hu, pl⟩ d
      · obtain rfl := inj d
        exact least u hu pl k
  · have eq (l : List α) (hl : follows s a l = true) (m : p l) : l = [] := by
      cases l with
      | nil => rfl
      | cons x u =>
        obtain ⟨hx, hu⟩ := Bool.and_eq_true _ _ |>.mp hl
        exact (has ⟨x, hx, u, hu, m⟩).elim
    obtain ⟨l, hl, pl⟩ := h
    obtain rfl := eq l hl pl
    exact ⟨[], hl, pl, fun m a b => by rw [eq m a b]; exact irrefl c []⟩

theorem ordered (inj : Injective c) (wf : WellFounded (fun b a => s b a = true)) :
    WellFounded (Before s c) := by
  classical
  have sub (a : α) : Minimal c s (some a) := by
    induction a using wf.induction with
    | h a ih => exact minStep inj (some a) ih
  have root := minStep (s := s) inj none (fun a _ => sub a)
  refine ⟨fun x => ?_⟩
  apply Classical.byContradiction
  intro nx
  let bad (l : List α) := ∃ h : follows s none l = true, ¬ Acc (Before s c) ⟨l, h⟩
  obtain ⟨l, hl, ⟨_, n⟩, m⟩ := root bad ⟨x.val, x.property, x.property, nx⟩
  apply n
  exact Acc.intro _ (fun y e => Classical.byContradiction
    (fun z => m y.val y.property ⟨y.property, z⟩ e))

theorem append_lt (c : α → Nat) (l : List α) (x : α) : lt c (l ++ [x]) l = true := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [lt, ih]

def pref (f : Nat → α) : Nat → List α
  | 0 => []
  | n+1 => pref f n ++ [f n]

theorem pref_follow (f : Nat → α) (e : ∀ n, s (f (n+1)) (f n) = true) (n) :
    ∀ t, follows s none (pref f (n+1) ++ t) = follows s (some (f n)) t := by
  induction n with
  | zero => intro t; simp [pref, follows, legal]
  | succ n ih =>
    intro t
    rw [pref, List.append_assoc, ih]
    simp [follows, legal, e]

theorem ordered_iff (s : α → α → Bool) (inj : Injective c) :
    WellFounded (Before s c) ↔ WellFounded (fun b a => s b a = true) := by
  refine ⟨fun wf => wf_of_noDescent ?_, ordered inj⟩
  intro f e
  have h (n) : follows s none (pref f n) = true := by
    cases n with
    | zero => rfl
    | succ n => simpa [follows] using pref_follow f e n []
  exact noDescent wf (fun n => ⟨pref f n, h n⟩) (fun n => append_lt c (pref f n) (f n))

end KB

namespace TestTree

def rawCode (A : Raw) : Nat :=
  pair (word A.vs) (pair (word (A.arcs.map (fun p => pair p.1 p.2))) (word A.labels))

theorem rawCode_inj : Injective rawCode := by
  rintro ⟨v,e,a⟩ ⟨w,f,b⟩ eq
  obtain ⟨ve, rest⟩ := pair_inj eq
  obtain ⟨ee, ae⟩ := pair_inj rest
  obtain rfl := word_inj ve
  obtain rfl := word_inj ae
  have i : ∀ x y : Nat × Nat, pair x.1 x.2 = pair y.1 y.2 → x = y :=
    fun x y h => Prod.ext (pair_inj h).1 (pair_inj h).2
  have m : e = f := (List.map_inj_right (f := fun p : Nat × Nat => pair p.1 p.2) i).mp (word_inj ee)
  rw [m]

def code : Move → Nat
  | .void => pair 0 0
  | .pairObstruction a b => pair 1 (pair (rawCode a) (rawCode b))
  | .level xs => pair 2 (word (xs.map rawCode))

theorem code_inj : Injective code := by
  intro x y he
  cases x <;> cases y <;> unfold code at he
  all_goals obtain ⟨t, h⟩ := pair_inj he
  all_goals try contradiction
  · rfl
  · obtain ⟨a, b⟩ := pair_inj h
    rw [rawCode_inj a, rawCode_inj b]
  · rw [(List.map_inj_right (fun x y => @rawCode_inj x y)).mp (word_inj h)]

abbrev Node (C : List Raw) := KB.Node (step C)
def Before (C : List Raw) := KB.Before (step C) code

theorem linear (C : List Raw) :
    (∀ x, ¬ Before C x x) ∧
    (∀ x y z, Before C x y → Before C y z → Before C x z) ∧
    (∀ x y, Before C x y ∨ x = y ∨ Before C y x) := by
  refine ⟨fun x => KB.irrefl _ _, fun _ _ _ a b => KB.trans a b, fun x y => ?_⟩
  rcases KB.total code_inj x.val y.val with e | e | e
  · exact .inl e
  · exact .inr (.inl (Subtype.ext e))
  · exact .inr (.inr e)

theorem universal_iff_wellOrder (C : List Raw) :
    HasUniversal (Raw.constraints C) ↔ WellFounded (Before C) :=
  (universal_iff_wf C).trans (KB.ordered_iff (step C) code_inj).symm

end TestTree

end

/-! ## Restriction to countably infinite graphs -/

section
open Classical
noncomputable section

variable {C : Constraints} {G H : Graph}

def Infinite (G : Graph) := ∀ l : List Nat, ∃ x, G.V x ∧ x ∉ l
def HasInfiniteUniversal (C : Constraints) :=
  ∃ U, Infinite U ∧ Free C U ∧ ∀ G, Infinite G → Free C G → ∃ f, Emb G U f

theorem infinite_iff : Infinite G ↔ ¬ Finite G := by
  constructor
  · rintro inf ⟨l, hl⟩
    obtain ⟨x, hx, ne⟩ := inf l
    exact ne ((hl x).mp hx)
  · intro hn l
    apply Classical.byContradiction
    intro h
    apply hn
    refine ⟨l.filter (fun x => decide (G.V x)), fun x => ?_⟩
    rw [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun v => ⟨Classical.byContradiction (fun n => h ⟨x, v, n⟩), v⟩, And.right⟩

def Graph.strip (G : Graph) : Graph where
  V x := ∃ y, G.E x y
  E := G.E
  ends := fun e => ⟨⟨_, e⟩, ⟨_, G.sym e⟩⟩
  sym := G.sym
  loop := G.loop

theorem Graph.strip_sub (G : Graph) : Emb G.strip G id where
  vert := by rintro x ⟨y,h⟩; exact (G.ends h).1
  inj := fun _ _ h => h
  edges := fun h => h
  reflect := fun _ _ h => h

def FinGraph.strip (F : FinGraph) : FinGraph where
  g := F.g.strip
  fin := by
    obtain ⟨l, hl⟩ := F.fin
    refine ⟨l.filter (fun x => decide (F.g.strip.V x)), fun x => ?_⟩
    rw [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun v => ⟨(hl x).mp (F.g.strip_sub.vert v), v⟩, And.right⟩

def stripList (C : Constraints) := C.map FinGraph.strip

theorem extend_injection (hi : Infinite H) {p : Nat → Prop} {f : Nat → Nat}
    (l : List Nat) (sub : ∀ x, p x → x ∈ l)
    (live : ∀ x, p x → H.V (f x))
    (inj : ∀ x y, p x → p y → f x = f y → x = y) (t : List Nat) :
    ∃ g : Nat → Nat, (∀ x, p x → g x = f x) ∧
      (∀ x, p x ∨ x ∈ t → H.V (g x)) ∧
      (∀ x y, p x ∨ x ∈ t → p y ∨ y ∈ t → g x = g y → x = y) := by
  induction t with
  | nil => exact ⟨f, fun _ _ => rfl, by simpa using live, by simpa using inj⟩
  | cons a t ih =>
    obtain ⟨g, agree, v, i⟩ := ih
    by_cases old : p a ∨ a ∈ t
    · have red (x) (hx : p x ∨ x ∈ a :: t) : p x ∨ x ∈ t := by
        rcases hx with h | h
        · exact .inl h
        rcases List.mem_cons.mp h with rfl | m
        · exact old
        · exact .inr m
      exact ⟨g, agree, fun x h => v x (red x h), fun x y h k => i x y (red x h) (red y k)⟩
    obtain ⟨b, vb, fresh⟩ := hi ((l ++ t).map g)
    have red (x) (hx : p x ∨ x ∈ a :: t) (ne : x ≠ a) : p x ∨ x ∈ t :=
      hx.imp_right (fun m => (List.mem_cons.mp m).resolve_left ne)
    have notb (x) (hx : p x ∨ x ∈ t) : g x ≠ b :=
      fun e => fresh (List.mem_map.mpr ⟨x, List.mem_append.mpr (hx.imp_left (sub x)), e⟩)
    let w (x) := if x = a then b else g x
    refine ⟨w, ?_, ?_, ?_⟩
    · intro x hx
      have ne : x ≠ a := fun e => old (.inl (e ▸ hx))
      rw [show w x = g x from ite_eq_right ne, agree x hx]
    · intro x hx
      unfold w
      split
      · exact vb
      · next ne => exact v x (red x hx ne)
    · intro x y hx hy e
      unfold w at e
      split at e <;> split at e
      · next ex ey => exact ex.trans ey.symm
      · next _ ny => exact (notb _ (red _ hy ny) e.symm).elim
      · next nx _ => exact (notb _ (red _ hx nx) e).elim
      · next nx ny => exact i _ _ (red _ hx nx) (red _ hy ny) e

theorem restore_isolates (hi : Infinite H) (F : FinGraph) {f : Nat → Nat}
    (w : Weak F.g.strip H f) : ∃ g, Weak F.g H g := by
  obtain ⟨l, hl⟩ := F.fin
  obtain ⟨g, agree, v, i⟩ := extend_injection (p := F.g.strip.V) (f := f) hi l
    (fun x hx => (hl x).mp (F.g.strip_sub.vert hx)) (fun _ hx => w.vert hx)
    (fun _ _ => w.inj) l
  refine ⟨g, ⟨fun {x} hx => v x (.inr ((hl x).mp hx)),
    fun {x y} hx hy => i x y (.inr ((hl x).mp hx)) (.inr ((hl y).mp hy)), ?_⟩⟩
  intro x y e
  rw [agree _ ⟨y, e⟩, agree _ ⟨x, F.g.sym e⟩]
  exact w.edges e

theorem Free.strip_of_infinite (ok : Free C H) (hi : Infinite H) : Free (stripList C) H := by
  intro F hf f e
  obtain ⟨A, ha, rfl⟩ := List.mem_map.mp hf
  obtain ⟨g, w⟩ := restore_isolates hi A e
  exact ok A ha g w

def Graph.pad (G : Graph) : Graph where
  V _ := True
  E := G.E
  ends := fun _ => ⟨trivial, trivial⟩
  sym := G.sym
  loop := G.loop

theorem Graph.pad_infinite (G : Graph) : Infinite G.pad :=
  fun l => ⟨_, trivial, Raw.unused ⟨l, [], []⟩ 0⟩

theorem Graph.pad_emb (G : Graph) : Emb G G.pad id where
  vert := fun _ => trivial
  inj := fun _ _ h => h
  edges := fun e => e
  reflect := fun _ _ e => e

theorem pad_free (h : Free (stripList C) G) : Free C G.pad := by
  intro F hf f e
  apply h F.strip (List.mem_map.mpr ⟨F, hf, rfl⟩) f
  constructor
  · rintro x ⟨y, a⟩
    exact (G.ends (e.edges a)).1
  · exact fun a b => e.inj (F.g.strip_sub.vert a) (F.g.strip_sub.vert b)
  · exact fun a => e.edges a

theorem infinite_reduction (C : Constraints) :
    HasInfiniteUniversal C ↔ HasUniversal (stripList C) := by
  constructor
  · rintro ⟨U, hi, ok, h⟩
    refine ⟨U, ok.strip_of_infinite hi, fun G hg => ?_⟩
    obtain ⟨f, e⟩ := h _ G.pad_infinite (pad_free hg)
    exact ⟨_, G.pad_emb.thenMap e⟩
  · rintro ⟨U, ok, h⟩
    refine ⟨U.pad, U.pad_infinite, pad_free ok, fun G hi hg => ?_⟩
    obtain ⟨f, e⟩ := h G (hg.strip_of_infinite hi)
    exact ⟨_, e.thenMap U.pad_emb⟩

theorem infinite_criterion (C : Constraints) :
    HasInfiniteUniversal C ↔ Free (stripList C) empty ∧ JointEmbedding (stripList C) ∧
      ¬ Split (stripList C) :=
  (infinite_reduction C).trans (universal_iff _)

end

def Raw.strip (A : Raw) : Raw :=
  ⟨A.vs.filter (fun x => A.vs.any (A.edge x)), A.arcs, []⟩

theorem Raw.strip_correct (A : Raw) : A.strip.finite = A.finite.strip := by
  have v (x) : A.strip.graph.V x ↔ A.graph.strip.V x := by
    change x ∈ A.strip.vs ↔ ∃ y, A.graph.E x y
    rw [Raw.strip, List.mem_filter, List.any_eq_true]
    constructor
    · rintro ⟨_, y, _, h⟩; exact ⟨y,h⟩
    · rintro ⟨y, h⟩
      exact ⟨(A.graph.ends h).1, y, (A.graph.ends h).2, h⟩
  have e (x y) : A.strip.graph.E x y ↔ A.graph.strip.E x y := by
    change A.strip.graph.E x y ↔ A.graph.E x y
    constructor
    · intro h
      obtain ⟨hx, hy, n, t⟩ := Raw.edges.mp h
      exact Raw.edges.mpr ⟨(List.mem_filter.mp hx).1, (List.mem_filter.mp hy).1, n, t⟩
    · intro h
      exact Raw.edges.mpr ⟨(v _).mpr ⟨_, h⟩, (v _).mpr ⟨_, A.graph.sym h⟩, (Raw.edges.mp h).2.2⟩
  have ext : ∀ F G : FinGraph, F.g = G.g → F = G := by
    intro F G m; cases F; cases G; cases m; rfl
  exact ext _ _ (Graph.ext v e)

theorem infinite_wellOrder (C : List Raw) :
    HasInfiniteUniversal (Raw.constraints C) ↔ WellFounded (TestTree.Before (C.map Raw.strip)) := by
  have correct : stripList (Raw.constraints C) = Raw.constraints (C.map Raw.strip) := by
    simp only [stripList, Raw.constraints, List.map_map]
    exact List.map_congr_left (fun x _ => (Raw.strip_correct x).symm)
  rw [infinite_reduction, correct, TestTree.universal_iff_wellOrder]

end

/-! ## Realizations, Lemma 2 and Theorem 5 -/

section
open Classical
noncomputable section

variable {C : Constraints} {P Q : Point C} {I J : Diagram C → Prop}

structure Ideal (I : Diagram C → Prop) : Prop where
  inhabited : ∃ D, I D
  lower : ∀ D B, I D → Over B.toPoint D.toPoint → I B
  directed : ∀ D B, I D → I B →
    ∃ A, I A ∧ Over D.toPoint A.toPoint ∧ Over B.toPoint A.toPoint

def MaxIdeal (I : Diagram C → Prop) :=
  Ideal I ∧ ∀ J, Ideal J → (∀ D, I D → J D) → ∀ D, J D → I D

theorem age_ideal (P : Point C) : Ideal (age P) where
  inhabited := ⟨P.piece [], P.piece_over []⟩
  lower := fun _ _ h e => e.trans h
  directed := fun _ _ a b => Over.combine a b

theorem Ideal.cofinal (h : Ideal I) :
    ∃ d : Nat → Diagram C, (∀ n, I (d n)) ∧ (∀ n, Over (d n).toPoint (d (n+1)).toPoint) ∧
      ∀ D, I D → ∃ n, Over D.toPoint (d n).toPoint := by
  obtain ⟨run, fair⟩ := schedule (Diagram.code (C := C)) Diagram.code_inj
  let L := {D : Diagram C // I D}
  have next (n : Nat) (d : L) : ∃ e : L, Over d.val.toPoint e.val.toPoint ∧
      ∀ D, run n = some D → I D → Over D.toPoint e.val.toPoint := by
    by_cases v : ∃ D, run n = some D ∧ I D
    · obtain ⟨D, m, k⟩ := v
      obtain ⟨A, a, b, c⟩ := h.directed _ _ d.property k
      refine ⟨⟨A,a⟩, b, fun B u _ => ?_⟩
      obtain rfl := Option.some.inj (m.symm.trans u)
      exact c
    · exact ⟨d, Over.refl _, fun D m k => (v ⟨D, m, k⟩).elim⟩
  obtain ⟨B,hb⟩ := h.inhabited
  let step (n) (d : L) := choose (next n d)
  let d := Nat.rec (motive := fun _ => L) ⟨B,hb⟩ step
  have e (n) : d (n+1) = step n (d n) := by unfold d; simp only
  refine ⟨fun n => (d n).val, fun n => (d n).property, ?_, ?_⟩
  · intro n
    dsimp only
    rw [e]
    exact (choose_spec (next n (d n))).1
  · intro D hd
    obtain ⟨n, _, hn⟩ := fair D 0
    refine ⟨n+1, ?_⟩
    dsimp only
    rw [e]
    exact (choose_spec (next n (d n))).2 D hn hd

/-- Renumber a chain without adding vertices, so its increasing union
realizes exactly the diagrams present at some stage. -/
structure CopyStage (P : Point C) (n : Nat) where
  base : Stage C n
  addr : Nat → Nat
  emb : Emb P.g base.g addr
  onto : ∀ x, base.g.V x → ∃ y, P.g.V y ∧ addr y = x

namespace CopyStage
variable {n : Nat} (S : CopyStage P n)

def labels := P.a.map S.addr

def init (P : Point C) : CopyStage P 0 :=
  let i : OneToOne P.g (pair 0) := fun _ _ e => (pair_inj e).2
  { base := {
      g := P.g.image (pair 0) i, ok := P.free.image i
      room := by
        rintro x ⟨y, _, rfl⟩ a b e
        exact Nat.le_of_eq (pair_inj e).1.symm
    }
    addr := pair 0
    emb := Graph.toImage i
    onto := fun _ h => h }

theorem next (h : Over P Q) :
    ∃ T : CopyStage Q (n+1), Emb S.base.g T.base.g id ∧ S.labels = T.labels := by
  obtain ⟨f, ef, m⟩ := h
  let v := invOn P.g.V S.addr
  have left (x) (hx : P.g.V x) : v (S.addr x) = x := invOn_left S.emb.inj hx
  have back : Emb S.base.g P.g v := by
    have right (x) (hx : S.base.g.V x) := invOn_spec (S.onto x hx)
    constructor
    · constructor
      · exact fun {x} hx => (right x hx).1
      · intro x y hx hy e
        exact (right x hx).2.symm.trans ((congrArg S.addr e).trans (right y hy).2)
      · intro x y e
        obtain ⟨a, ha, rfl⟩ := S.onto _ (S.base.g.ends e).1
        obtain ⟨b, hb, rfl⟩ := S.onto _ (S.base.g.ends e).2
        rw [left _ ha, left _ hb]
        exact S.emb.reflect ha hb e
    · intro x y hx hy e
      obtain ⟨a, ha, rfl⟩ := S.onto _ hx
      obtain ⟨b, hb, rfl⟩ := S.onto _ hy
      rw [left _ ha, left _ hb] at e
      exact S.emb.edges e
  let w := S.base.liftName (f ∘ v)
  have i : OneToOne Q.g w := S.base.liftInj _ _
  let T : CopyStage Q (n+1) := {
    base := {
      g := Q.g.image w i, ok := Q.free.image i
      room := by
        rintro x ⟨y, _, rfl⟩ a b eq
        rcases S.base.liftSpec (f ∘ v) y with t | t
        · exact Nat.le.step (S.base.room _ t.1 _ _ eq)
        · exact Nat.le_of_eq (pair_inj (eq.symm.trans t)).1
    }
    addr := w
    emb := Graph.toImage i
    onto := fun _ t => t
  }
  have old (x) (hx : S.base.g.V x) : w (f (v x)) = x :=
    S.base.liftOld (back.thenMap ef) x hx
  refine ⟨T, ((back.thenMap ef).thenMap T.emb).rename old, ?_⟩
  change P.a.map S.addr = Q.a.map w
  rw [← m, List.map_map]
  apply List.map_congr_left
  intro x hx
  have eq := old _ (S.emb.vert (P.live x hx))
  rw [left _ (P.live x hx)] at eq
  exact eq.symm

theorem orig {D : Diagram C} (h : Over D.toPoint P) :
    Fits D.toPoint S.base.g S.labels := by
  obtain ⟨f,e,m⟩ := h
  exact ⟨_, e.thenMap S.emb, by rw [← List.map_map, m]; rfl⟩

theorem pull {D : Diagram C} (h : Fits D.toPoint S.base.g S.labels) :
    Over D.toPoint P := by
  obtain ⟨f,hf,m⟩ := h
  let v := invOn P.g.V S.addr ∘ f
  have r (x) (hx : D.g.V x) : P.g.V (v x) ∧ S.addr (v x) = f x :=
    invOn_spec (S.onto _ (hf.vert hx))
  have edge (x y) (hx : D.g.V x) (hy : D.g.V y) : P.g.E (v x) (v y) ↔ D.g.E x y := by
    rw [← S.emb.iff_edge (r _ hx).1 (r _ hy).1, (r x hx).2, (r y hy).2, hf.iff_edge hx hy]
  refine ⟨v, ⟨⟨fun {x} hx => (r x hx).1, ?_, ?_⟩, fun {x y} hx hy => (edge x y hx hy).mp⟩, ?_⟩
  · intro x y hx hy e
    apply hf.inj hx hy
    rw [← (r _ hx).2, ← (r _ hy).2, e]
  · intro x y h
    exact (edge x y (D.g.ends h).1 (D.g.ends h).2).mpr h
  · unfold v
    rw [← List.map_map, m, labels, List.map_map]
    exact map_fixed fun x hx => invOn_left S.emb.inj (P.live x hx)
end CopyStage

theorem Ideal.realize (h : Ideal I) : ∃ P : Point C, age P = I := by
  obtain ⟨d, hi, inc, co⟩ := h.cofinal
  let S (n) := CopyStage (d n).toPoint n
  let next (n) (s : S n) := choose (s.next (inc n))
  let t := Nat.rec (motive := S) (CopyStage.init _) next
  let s (n) := (t n).base
  have up (n) : Emb (s n).g (s (n+1)).g id ∧ (t n).labels = (t (n+1)).labels := by
    have e : t (n+1) = next n (t n) := by unfold t; simp only
    unfold s
    rw [e]
    exact choose_spec ((t n).next (inc n))
  have sub (n) := (up n).1
  have lab (n) : (t n).labels = (t 0).labels := by
    induction n with
    | zero => rfl
    | succ n ih => exact (up n).2.symm.trans ih
  let P : Point C := {
    g := unionGraph s, free := unionFree s sub, a := (t 0).labels
    live := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact ⟨0, (t 0).emb.vert ((d 0).live _ hy)⟩
    unique := (t 0).emb.nodup (d 0).live (d 0).unique
  }
  refine ⟨P, funext fun D => propext ⟨?_, ?_⟩⟩
  · rintro ⟨f, hf, m⟩
    obtain ⟨l, hl⟩ := D.fin
    have live : ∀ x, x ∈ l.map f → (unionGraph s).V x := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact hf.vert ((hl y).mpr hy)
    obtain ⟨n, hn⟩ := inStage s sub _ live
    have v (x) (hx : D.g.V x) : (s n).g.V (f x) :=
      hn n (Nat.le_refl _) _ (List.mem_map.mpr ⟨x, (hl x).mp hx, rfl⟩)
    have e : Emb D.g (s n).g f := {
      vert := fun {x} hx => v x hx
      inj := hf.inj
      edges := fun {x y} he => (toUnion s sub n).reflect
        (v x (D.g.ends he).1) (v y (D.g.ends he).2) (hf.edges he)
      reflect := fun a b he => hf.reflect a b ((toUnion s sub n).edges he)
    }
    exact h.lower _ _ (hi n) ((t n).pull ⟨f,e,m.trans (lab n).symm⟩)
  · intro j
    obtain ⟨n, hn⟩ := co D j
    obtain ⟨f, e, m⟩ := (t n).orig hn
    exact ⟨_, e.thenMap (toUnion s sub n), m.trans (lab n)⟩

theorem maximal_iff_profile : MaxIdeal I ↔ MaxProfile I := by
  constructor
  · rintro ⟨h, m⟩
    obtain ⟨P, rfl⟩ := h.realize
    exact ⟨P, closed_iff_maximal.mpr (fun Q => m _ (age_ideal Q)), rfl⟩
  · rintro ⟨P, h, rfl⟩
    refine ⟨age_ideal P, fun J j => ?_⟩
    obtain ⟨Q, rfl⟩ := j.realize
    exact closed_iff_maximal.mp h Q

theorem lemma2 (h : Ideal I) :
    MaxIdeal I ↔ ∀ B, ¬ I B → ∃ D, I D ∧ Mark B D := by
  constructor
  · intro m
    obtain ⟨P, cp, rfl⟩ := maximal_iff_profile.mp m
    intro B nb
    apply Classical.byContradiction
    intro hn
    apply nb
    apply cp
    apply joint_of_finite
    intro D A d a bad
    exact hn ⟨A, a, mark_iff.mpr (fun j => mark_iff.mp bad (j.down d))⟩
  · intro hm
    refine ⟨h, fun J j sub B hb => ?_⟩
    apply Classical.byContradiction
    intro nb
    obtain ⟨D, hd, m⟩ := hm B nb
    obtain ⟨A, _, a, b⟩ := j.directed B D hb (sub D hd)
    exact m ⟨A, a, b⟩

def RootIdeal (C : Constraints) :=
  {I : Diagram C → Prop // MaxIdeal I ∧ ∀ D, I D → D.a = []}

theorem RootIdeal.witness (a : RootIdeal C) :
    ∃ P : Point C, Closed P ∧ P.a = [] ∧ age P = a.val := by
  obtain ⟨P, hp, t⟩ := maximal_iff_profile.mp a.property.1
  have m : a.val (P.piece []) := by rw [← t]; exact P.piece_over []
  exact ⟨P, hp, a.property.2 _ m, t⟩

theorem root_countable (no : ¬ Split C) : ∃ c : RootIdeal C → Nat, Injective c := by
  obtain ⟨c, hc⟩ := countable_profiles no
  exact ⟨fun x => c x.val, fun x y h => Subtype.ext (hc _ _
    (maximal_iff_profile.mp x.property.1) (maximal_iff_profile.mp y.property.1) h)⟩

theorem root_lower {α : Type} {F : α → Graph} (h : Covers C F) :
    ∃ f : RootIdeal C → α, Injective f := by
  obtain ⟨P, hp⟩ := Classical.skolem.mp (RootIdeal.witness (C := C))
  have use (a : RootIdeal C) := h.2 _ (P a).free
  obtain ⟨idx, hi⟩ := Classical.skolem.mp use
  refine ⟨idx, ?_⟩
  intro a b eq
  obtain ⟨f, hf⟩ := hi a
  obtain ⟨g, hg⟩ := hi b
  rw [← eq] at hg
  have j := joint_at (P := P a) (Q := P b) (h.1 _) hf hg
    (by rw [(hp a).2.1, (hp b).2.1]; rfl)
  exact Subtype.ext ((hp a).2.2.symm.trans (((hp a).1.same (hp b).1 j).trans (hp b).2.2))

/-- It suffices to test induced pieces of the source containing the labels. -/
theorem Strong.pieces_iff {U : Graph} (h : Strong C U) (eq : Q.g = U) :
    Over P Q ↔ ∀ l, Over (P.piece l).toPoint Q := by
  rw [h.finite_test eq]
  constructor
  · exact fun a l => a _ (P.piece_over l)
  · intro test D hd
    obtain ⟨l,hl⟩ := hd.intoPiece
    exact (hl l (fun _ m => m)).trans (test l)

/-- This host realizes the assigned unlabelled ideal and extends every
finite assignment that passes the finite-piece test. -/
def HostFor (a : RootIdeal C) (U : Graph) :=
  (∃ h : Free C U, age (Point.bare U h) = a.val) ∧ Strong C U

theorem root_upper (no : ¬ Split C) :
    ∃ U : RootIdeal C → Graph, Covers C U ∧ ∀ a, HostFor a (U a) := by
  obtain ⟨P, hp⟩ := Classical.skolem.mp (RootIdeal.witness (C := C))
  obtain ⟨U, hu⟩ := Classical.skolem.mp (fun a => strong_extension no (P a).free)
  have assigned (a : RootIdeal C) : HostFor a (U a) := by
    let Y := Point.bare (U a) (hu a).1
    obtain ⟨f, hf⟩ := (hu a).2.1
    have e : Over (P a) Y := ⟨f, hf, by rw [(hp a).2.1]; rfl⟩
    have back := closed_iff_maximal.mp (hp a).1 Y e.age
    refine ⟨⟨(hu a).1, ?_⟩, (hu a).2.2⟩
    exact Eq.trans (show age Y = age (P a) from
      funext fun D => propext ⟨back D, e.age D⟩) (hp a).2.2
  refine ⟨U, ⟨fun a => (hu a).1, ?_⟩, assigned⟩
  intro G ok
  let X := Point.bare G ok
  obtain ⟨Q, emb, c⟩ := closed_extension X
  have t : Q.a = [] := by obtain ⟨_, _, m⟩ := emb; exact m.symm
  have z : ∀ D, age Q D → D.a = [] := by
    rintro D ⟨_, _, m⟩
    simpa using m.trans t
  let a : RootIdeal C := ⟨age Q, maximal_iff_profile.mpr ⟨Q, c, rfl⟩, z⟩
  obtain ⟨⟨okU, eq⟩, strong⟩ := assigned a
  let Y := Point.bare (U a) okU
  have v : AgeLE Q Y := by
    intro D d
    change age (Point.bare (U a) okU) D
    rw [eq]
    exact d
  obtain ⟨g, hg, _⟩ := strong X Y rfl (emb.age.trans v).joint
  exact ⟨a, g, hg⟩

/-- Cardinal comparisons are expressed by injections. -/
theorem theorem5 (no : ¬ Split C) :
    (∃ U : RootIdeal C → Graph, Covers C U ∧ ∀ a, HostFor a (U a)) ∧
    (∀ (α : Type) (F : α → Graph), Covers C F → ∃ f : RootIdeal C → α, Injective f) :=
  ⟨root_upper no, fun _ _ h => root_lower h⟩

theorem countable_cover_iff (C : Constraints) :
    (∃ (α : Type) (F : α → Graph) (c : α → Nat), Covers C F ∧ Injective c) ↔ ¬ Split C := by
  constructor
  · rintro ⟨_, _, c, h, i⟩ sp
    exact no_small_cover sp h c i
  · intro no
    obtain ⟨F, h, _⟩ := root_upper no
    obtain ⟨c, i⟩ := root_countable no
    exact ⟨_, F, c, h, i⟩

theorem Ideal.maximal_extension (h : Ideal I) :
    ∃ J, MaxIdeal J ∧ ∀ D, I D → J D := by
  obtain ⟨P,rfl⟩ := h.realize
  obtain ⟨Q,e,c⟩ := closed_extension P
  exact ⟨age Q, maximal_iff_profile.mpr ⟨Q,c,rfl⟩, e.age⟩

/-- Under joint embedding the sole maximal unlabelled ideal is the full
empty-base table. Conversely a unique such ideal forces joint embedding. -/
theorem unique_root (ok : Free C empty) :
    JointEmbedding C ↔ ∃ a : RootIdeal C, ∀ b : RootIdeal C, b = a := by
  have ext (P : Point C) (m : P.a = []) :
      ∃ a : RootIdeal C, ∀ D, age P D → a.val D := by
    obtain ⟨Q,e,c⟩ := closed_extension P
    have z : Q.a = [] := by obtain ⟨_,_,u⟩ := e; rw [← u,m]; rfl
    have t : ∀ D, age Q D → D.a = [] := by
      rintro D ⟨_,_,k⟩
      simpa using k.trans z
    exact ⟨⟨age Q, maximal_iff_profile.mpr ⟨Q,c,rfl⟩, t⟩, e.age⟩
  constructor
  · intro j
    obtain ⟨a,_⟩ := ext (Point.bare empty ok) rfl
    refine ⟨a, fun b => ?_⟩
    obtain ⟨P,p,u,h⟩ := a.witness
    obtain ⟨Q,q,v,k⟩ := b.witness
    exact Subtype.ext (k.symm.trans ((q.same p (j.all v u)).trans h))
  · rintro ⟨a,only⟩ D B d b
    obtain ⟨i,x⟩ := ext D.toPoint d
    obtain ⟨j,y⟩ := ext B.toPoint b
    rw [only i] at x
    rw [only j] at y
    obtain ⟨R,_,u,v⟩ := a.property.1.1.directed D B (x D (Over.refl _)) (y B (Over.refl _))
    exact fun m => m ⟨R,u,v⟩

end
end

/-! ## Exact size of a universal family in the splitting case -/

section
open Classical
noncomputable section

/-! A choice argument for removing the countable factor from the lower
bound. First build a chain by iterating an inflationary map and taking unions. -/
namespace Tower
variable {α : Type}

def Sub (p q : α → Prop) := ∀ x, p x → q x
def sup (T : (α → Prop) → Prop) (x : α) := ∃ p, T p ∧ p x
theorem Sub.refl (p : α → Prop) : Sub p p := fun _ h => h
theorem Sub.trans {p q r : α → Prop} (a : Sub p q) (b : Sub q r) : Sub p r :=
  fun x h => b x (a x h)
theorem Sub.anti {p q : α → Prop} (a : Sub p q) (b : Sub q p) : p = q :=
  funext fun x => propext ⟨a x,b x⟩

inductive Built (f : (α → Prop) → (α → Prop)) : (α → Prop) → Prop
 | step {p} : Built f p → Built f (f p)
 | join (T : (α → Prop) → Prop) : (∀ p, T p → Built f p) → Built f (sup T)

variable {f : (α → Prop) → (α → Prop)} {p q : α → Prop}
def Cut (f : (α → Prop) → (α → Prop)) (p : α → Prop) :=
  ∀ q, Built f q → Sub q p ∨ Sub (f p) q

theorem cut_of_smaller (hp : Built f p) (h : ∀ q, Built f q → Sub q p → ¬ Sub p q → Cut f q)
    (up : ∀ q, Sub q (f q)) : Cut f p := by
  intro q hq
  induction hq with
  | @step q hq ih =>
    rcases ih with a | b
    · by_cases s : Sub p q
      · rw [s.anti a]
        exact .inr (.refl _)
      · exact .inl ((h q hq a s p hp).resolve_left s)
    · exact .inr (b.trans (up _))
  | join T _ ih =>
    by_cases b : Sub (f p) (sup T)
    · exact .inr b
    · left
      rintro x ⟨r, hr, v⟩
      have sub : Sub r (sup T) := fun y m => ⟨r,hr,m⟩
      exact ((ih r hr).resolve_right (fun k => b (k.trans sub))) x v

theorem cuts (up : ∀ q, Sub q (f q)) (hp : Built f p) :
    ∀ q, Built f q → Sub q p → Cut f q := by
  induction hp with
  | @step p hp ih =>
    have cp := ih p hp (.refl _)
    have smaller (q) (hq : Built f q) (_ : Sub q (f p)) (n : ¬ Sub (f p) q) :=
      ih q hq ((cp q hq).resolve_right n)
    intro q hq sq
    by_cases d : Sub (f p) q
    · obtain rfl := d.anti sq
      exact cut_of_smaller hq smaller up
    · exact smaller q hq sq d
  | join T b ih =>
    have smaller (q) (hq : Built f q) (_ : Sub q (sup T)) (n : ¬ Sub (sup T) q) :
        Cut f q := by
      apply Classical.byContradiction
      intro c
      apply n
      rintro x ⟨t, ht, m⟩
      rcases ih t ht t (b t ht) (.refl _) q hq with i | i
      · exact (c (ih t ht q hq i)).elim
      · exact i x (up t x m)
    intro q hq sq
    by_cases d : Sub (sup T) q
    · obtain rfl := d.anti sq
      exact cut_of_smaller hq smaller up
    · exact smaller q hq sq d

theorem comparable (up : ∀ q, Sub q (f q)) (hp : Built f p) (hq : Built f q) :
    Sub q p ∨ Sub p q := (cuts up hp p hp (.refl _) q hq).imp_right ((up p).trans)
end Tower

namespace Blocks
open Tower
variable {α : Type}
theorem finiteSmall (l : List α) : Small (fun a => a ∈ l) := by
  induction l with
  | nil => exact ⟨fun _ => 0, by simp⟩
  | cons a t ih =>
    have h : Small (fun x => x = a) := ⟨fun _ => 0, fun x y l r _ => l.trans r.symm⟩
    exact (h.join ih).sub (fun _ m => List.mem_cons.mp m)

abbrev Block (α : Type) := {f : Nat → α // Injective f}
theorem contains_block {p : α → Prop} (big : ¬ Small p) :
    ∃ b : Block α, ∀ n, p (b.val n) := by
  have fresh (l : List α) : ∃ a, p a ∧ a ∉ l := by
    apply Classical.byContradiction
    intro h
    exact big ((finiteSmall l).sub (fun a m => Classical.byContradiction (fun u => h ⟨a,m,u⟩)))
  let f (l : List α) := choose (fresh l)
  let t := Nat.rec (motive := fun _ => List α) [] (fun _ l => f l :: l)
  have succ (n) : t (n+1) = f (t n) :: t n := by unfold t; simp only
  let g (n) := f (t n)
  have prev {n m : Nat} (h : n < m) : g n ∈ t m := by
    change n+1 ≤ m at h
    induction h with
    | refl => rw [succ]; exact List.mem_cons_self
    | step _ ih => rw [succ]; exact List.mem_cons.mpr (.inr ih)
  refine ⟨⟨g, ?_⟩, fun n => (choose_spec (fresh (t n))).1⟩
  intro n m e
  rcases Nat.lt_trichotomy n m with a | a | a
  · have hm := prev a; rw [e] at hm; exact ((choose_spec (fresh (t m))).2 hm).elim
  · exact a
  · have hn := prev a; rw [← e] at hn; exact ((choose_spec (fresh (t n))).2 hn).elim

def Disjoint (p : Block α → Prop) :=
  ∀ a b, p a → p b → ∀ i j, a.val i = b.val j → a = b
def Miss (p : Block α → Prop) (x : α) := ¬ ∃ b, p b ∧ ∃ n, b.val n = x

theorem partition (α : Type) : ∃ p : Block α → Prop, Disjoint p ∧ Small (Miss p) := by
  let can (p : Block α → Prop) (a : Block α) := ∀ n, Miss p (a.val n)
  let add (p : Block α → Prop) (a : Block α) := p a ∨ ∃ h : ∃ b, can p b, choose h = a
  have up (p) : Sub p (add p) := fun _ m => .inl m
  have dis (p) (hp : Built add p) : Disjoint p := by
    induction hp with
    | @step p _ ih =>
      intro a b ha hb i j e
      rcases ha with x | ⟨x, rfl⟩ <;> rcases hb with y | ⟨y, rfl⟩
      · exact ih a b x y i j e
      · exact ((choose_spec y j) ⟨a, x, i, e⟩).elim
      · exact ((choose_spec x i) ⟨b, y, j, e.symm⟩).elim
      · rfl
    | join T k ih =>
      rintro a b ⟨p,hp,x⟩ ⟨q,hq,y⟩ i j e
      rcases comparable up (k p hp) (k q hq) with u | u
      · exact ih p hp a b x (u _ y) i j e
      · exact ih q hq a b (u _ x) y i j e
  let p := sup (Built add)
  have b : Built add p := .join _ (fun _ h => h)
  refine ⟨p, dis p b, ?_⟩
  apply Classical.byContradiction
  intro big
  have h : ∃ a, can p a := contains_block big
  have mem : p (choose h) := ⟨_, .step b, .inr ⟨h, rfl⟩⟩
  exact choose_spec h 0 ⟨_, mem, 0, rfl⟩

/-- Pair the position inside a block with the extra natural number.
The leftover points use a separate tag in one fixed block. -/
theorem absorb (big : ¬ Small (fun _ : α => True)) :
    ∃ f : α × Nat → α, Injective f := by
  obtain ⟨p, dis, c, hc⟩ := partition α
  have ex : ∃ a, p a := by
    apply Classical.byContradiction
    intro h
    apply big
    refine ⟨c, fun x y _ _ => hc x y ?_ ?_⟩ <;> rintro ⟨b, hb, _⟩ <;> exact h ⟨b,hb⟩
  obtain ⟨a, ha⟩ := ex
  have addr (x : α) : ∃ b : Block α, p b ∧ ∃ n : Nat,
      (b.val n = x ∧ ¬ Miss p x) ∨ (n = c x ∧ Miss p x) := by
    by_cases h : Miss p x
    · exact ⟨a, ha, c x, .inr ⟨rfl, h⟩⟩
    · obtain ⟨b,hb,k,e⟩ := Classical.byContradiction h
      exact ⟨b,hb,k,.inl ⟨e, h⟩⟩
  obtain ⟨b, hb⟩ := Classical.skolem.mp addr
  obtain ⟨n, hn⟩ := Classical.skolem.mp (fun x => (hb x).2)
  let tag (x) := if Miss p x then 1 else 0
  let f (z : α × Nat) := (b z.1).val (pair (tag z.1) (pair (n z.1) z.2))
  refine ⟨f, ?_⟩
  rintro ⟨x,i⟩ ⟨y,j⟩ e
  change (b x).val (pair (tag x) (pair (n x) i)) =
    (b y).val (pair (tag y) (pair (n y) j)) at e
  have be := dis _ _ (hb x).1 (hb y).1 _ _ e
  rw [be] at e
  obtain ⟨t, u⟩ := pair_inj ((b y).property e)
  obtain ⟨ne, rfl⟩ := pair_inj u
  refine Prod.ext ?_ rfl
  change x = y
  rcases hn x with ⟨vx,hx⟩ | ⟨vx,hx⟩ <;> rcases hn y with ⟨vy,hy⟩ | ⟨vy,hy⟩
  · rw [be, ne] at vx; exact vx.symm.trans vy
  · simp [tag,hx,hy] at t
  · simp [tag,hx,hy] at t
  · exact hc _ _ hx hy (vx.symm.trans (ne.trans vy))
end Blocks

def graphBits (G : Graph) (n : Nat) : Bool :=
  decide ((∃ x, pair 0 x = n ∧ G.V x) ∨ (∃ x y, pair 1 (pair x y) = n ∧ G.E x y))

theorem graphBits_one : Injective graphBits := by
  have v (G : Graph) (x : Nat) : graphBits G (pair 0 x) = true ↔ G.V x := by
    rw [graphBits, decide_eq_true_eq]
    constructor
    · rintro (⟨a, e, m⟩ | ⟨a,b,e,_⟩)
      · rw [← (pair_inj e).2]; exact m
      · exact absurd (pair_inj e).1 (by decide)
    · exact fun h => .inl ⟨x, rfl, h⟩
  have e (G : Graph) (x y : Nat) : graphBits G (pair 1 (pair x y)) = true ↔ G.E x y := by
    rw [graphBits, decide_eq_true_eq]
    constructor
    · rintro (⟨a, t, _⟩ | ⟨a,b,t,m⟩)
      · exact absurd (pair_inj t).1 (by decide)
      · obtain ⟨rfl,rfl⟩ := pair_inj (pair_inj t).2
        exact m
    · exact fun h => .inr ⟨x, y, rfl, h⟩
  intro G H h
  exact Graph.ext (fun x => by rw [← v, ← v H, h]) (fun x y => by rw [← e, ← e H, h])

variable {C : Constraints}

theorem continuum_upper (ok : Free C empty) : ∃ U : Bits → Graph, Covers C U := by
  let R (s : Bits) (G : Graph) := Free C G ∧ graphBits G = s
  let U (s : Bits) := if h : ∃ G, R s G then choose h else empty
  refine ⟨U, ?_, ?_⟩
  · intro s
    unfold U
    split
    · next h => exact (choose_spec h).1
    · exact ok
  · intro G hg
    have h : ∃ H, R (graphBits G) H := ⟨G, hg, rfl⟩
    refine ⟨graphBits G, id, ?_⟩
    unfold U
    rw [dite_eq_left h, graphBits_one (choose_spec h).2]
    exact Emb.refl _

/-- In the splitting case a cover of size continuum exists and every
index set of a cover contains an injective image of all binary sequences. -/
theorem continuum_case (sp : Split C) :
    (∃ U : Bits → Graph, Covers C U) ∧
    ∀ (α : Type) (F : α → Graph), Covers C F → ∃ f : Bits → α, Injective f := by
  constructor
  · obtain ⟨T, _⟩ := sp
    exact continuum_upper ((T []).free.ofWeak (empty_emb _).toWeak)
  · intro α F h
    have big : ¬ Small (fun _ : α => True) := by
      rintro ⟨c,hc⟩
      exact no_small_cover sp h c (fun _ _ => hc _ _ trivial trivial)
    obtain ⟨f, hf⟩ := obstruction sp h
    obtain ⟨g, hg⟩ := Blocks.absorb big
    exact ⟨g ∘ f, fun _ _ e => hf (hg e)⟩

end
end

/-! ## Transfinite deletion and Lemma 3 -/

section
open Classical
noncomputable section

/-! Recovering maximal ideals by transfinite deletion along the
Kleene–Brouwer order of the frontier tree. -/
namespace Rank
open Raw TestTree
variable {C : List Raw}

def nextLevel (C : List Raw) (ys xs : List Raw) := expand C xs ys
def levelCode (xs : List Raw) := word (xs.map rawCode)
theorem levelCode_one : Injective levelCode := fun _ _ e =>
  (List.map_inj_right (fun x y => @rawCode_inj x y)).mp (word_inj e)

abbrev Index (C : List Raw) := KB.Node (nextLevel C)
def Earlier (C : List Raw) := KB.Before (nextLevel C) levelCode

theorem order (ns : ¬ Split (constraints C)) : WellFounded (Earlier C) :=
  KB.ordered levelCode_one (wf_of_noDescent (fun seq h => ns (expands_split seq h)))

theorem index_total (x y : Index C) : Earlier C x y ∨ x = y ∨ Earlier C y x := by
  rcases KB.total levelCode_one x.val y.val with e | e | e
  · exact .inl e
  · exact .inr (.inl (Subtype.ext e))
  · exact .inr (.inr e)

abbrev Entry (C : List Raw) := Diagram (constraints C)
def Fork (d a b : Entry C) := Over d.toPoint a.toPoint ∧ Over d.toPoint b.toPoint ∧ Mark a b

variable (ns : ¬ Split (constraints C))
/-- Gone at or before i. The two children are tested against strictly earlier stages. -/
def Gone : Index C → Entry C → Prop :=
  (order ns).fix (C := fun _ => Entry C → Prop) fun i earlier d =>
    ∀ a b, Fork d a b → (∃ j, ∃ h : Earlier C j i, earlier j h a) ∨
      (∃ j, ∃ h : Earlier C j i, earlier j h b)

def Live (i : Index C) (d : Entry C) := ∀ j, Earlier C j i → ¬ Gone ns j d

theorem rule (i : Index C) (d : Entry C) :
    ¬ Gone ns i d ↔ ∃ a b, Fork d a b ∧ Live ns i a ∧ Live ns i b := by
  have eq : Gone ns i d ↔ ∀ a b, Fork d a b →
      (∃ j, Earlier C j i ∧ Gone ns j a) ∨ (∃ j, Earlier C j i ∧ Gone ns j b) := by
    unfold Gone
    rw [WellFounded.fix_eq]
    simp only [exists_prop]
  rw [eq]
  constructor
  · intro hn
    obtain ⟨a, k⟩ := Classical.not_forall.mp hn
    obtain ⟨b, u⟩ := Classical.not_forall.mp k
    obtain ⟨f, n⟩ := Decidable.not_imp_iff_and_not.mp u
    exact ⟨a, b, f, fun j e g => n (.inl ⟨j,e,g⟩), fun j e g => n (.inr ⟨j,e,g⟩)⟩
  · rintro ⟨a, b, f, x, y⟩ h
    rcases h a b f with ⟨j,e,g⟩ | ⟨j,e,g⟩
    · exact x j e g
    · exact y j e g

theorem gone_extends {a d : Entry C} {i : Index C} (h : Gone ns i d)
    (e : Over d.toPoint a.toPoint) : Gone ns i a := by
  apply Classical.byContradiction
  intro u
  obtain ⟨x, y, ⟨l, r, m⟩, s, t⟩ := (rule ns i a).mp u
  exact (rule ns i d).mpr ⟨x, y, ⟨e.trans l, e.trans r, m⟩, s, t⟩ h

def Ends (i : Index C) (xs : List Raw) :=
  ∀ t, KB.follows (nextLevel C) none (i.val ++ t) = KB.follows (nextLevel C) (some xs) t

theorem child {i : Index C} {xs ys} (last : Ends i xs) (move : expand C xs ys = true) :
    ∃ j, Earlier C j i ∧ Ends j ys := by
  have e : nextLevel C ys xs = true := move
  have h : KB.follows (nextLevel C) none (i.val ++ [ys]) = true := by
    rw [last]
    simp [KB.follows, KB.legal, e]
  refine ⟨⟨_,h⟩, KB.append_lt levelCode i.val ys, ?_⟩
  intro t
  dsimp only
  rw [List.append_assoc, last]
  simp [KB.follows, KB.legal, e]

theorem finite_choices {α : Type} (r : α → α → α → Prop) (q : α → Prop) (xs : List α)
    (h : ∀ x, x ∈ xs → ∃ y z, q y ∧ q z ∧ r x y z) :
    ∃ ys : List α, (∀ y, y ∈ ys → q y) ∧
      ∀ x, x ∈ xs → ∃ y, y ∈ ys ∧ ∃ z, z ∈ ys ∧ r x y z := by
  induction xs with
  | nil => exact ⟨[], by simp⟩
  | cons a xs ih =>
    obtain ⟨b,c,hb,hc,e⟩ := h a (by simp)
    obtain ⟨ys,ok,k⟩ := ih (fun x m => h _ (List.mem_cons.mpr (.inr m)))
    refine ⟨b :: c :: ys, ?_, ?_⟩
    · intro y hy
      simp only [List.mem_cons] at hy
      rcases hy with rfl | rfl | m
      · exact hb
      · exact hc
      · exact ok y m
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | m
      · exact ⟨b, by simp, c, by simp, e⟩
      · obtain ⟨y,hy,z,hz,t⟩ := k x m
        exact ⟨y,by simp [hy],z,by simp [hz],t⟩

theorem frontier_bound (i : Index C) (xs : List Raw) (last : Ends i xs)
    (ne : xs ≠ []) (ok : ∀ A, A ∈ xs → valid C A = true) :
    ∃ A, ∃ h : A ∈ xs, Gone ns i (A.read (ok A h)) := by
  induction i using (order ns).induction generalizing xs with
  | h i ih =>
    apply Classical.byContradiction
    intro hn
    let r (A B D : Raw) := (overTest A B = true ∧ overTest A D = true) ∧ marked C B D = true
    let q (A : Raw) := ∃ h : valid C A = true, Live ns i (A.read h)
    have h (A) (m : A ∈ xs) : ∃ B D, q B ∧ q D ∧ r A B D := by
      have u : ¬ Gone ns i (A.read (ok A m)) := fun e => hn ⟨A,m,e⟩
      obtain ⟨b, d, ⟨ab,ad,t⟩, lb, ld⟩ := (rule ns i _).mp u
      obtain ⟨B,hb,rfl⟩ := presentDiagram b
      obtain ⟨D,hd,rfl⟩ := presentDiagram d
      exact ⟨B,D,⟨hb,lb⟩,⟨hd,ld⟩,⟨(over_spec (ok A m) hb).mpr ab,
        (over_spec (ok A m) hd).mpr ad⟩,(marked_spec hb hd).mpr t⟩
    obtain ⟨ys, alive, choices⟩ := finite_choices r q xs h
    have vy (y) (m : y ∈ ys) : valid C y = true := (alive y m).choose
    have move : expand C xs ys = true := by
      refine expand_spec.mpr ⟨ne, fun x m => ?_⟩
      obtain ⟨y,hy,z,hz,t,w⟩ := choices _ m
      exact ⟨ok _ m, y,hy,z,hz,⟨⟨vy _ hy,vy _ hz⟩,t⟩,w⟩
    have nys : ys ≠ [] := by
      intro e
      cases a : xs with
      | nil => exact ne a
      | cons x t =>
        obtain ⟨y,hy,_⟩ := choices x (by rw [a]; simp)
        rw [e] at hy
        exact List.not_mem_nil hy
    obtain ⟨j,l,u⟩ := child last move
    obtain ⟨y,hy,g⟩ := ih j l ys u nys vy
    exact (alive y hy).choose_spec j l g

theorem exhausted (d : Entry C) : ∃ i, Gone ns i d := by
  obtain ⟨A,h,rfl⟩ := presentDiagram d
  let i : Index C := ⟨[[A]], rfl⟩
  have t : Ends i [A] := by intro l; simp [i, KB.follows, KB.legal]
  have ok : ∀ B, B ∈ [A] → valid C B = true := by simp [h]
  obtain ⟨B,m,u⟩ := frontier_bound ns i [A] t (by simp) ok
  have := List.mem_singleton.mp m
  subst B
  exact ⟨i,u⟩

theorem least {α : Type} {r : α → α → Prop} (wf : WellFounded r) (p : α → Prop)
    (h : ∃ x, p x) : ∃ x, p x ∧ ∀ y, r y x → ¬ p y := by
  obtain ⟨x, hx⟩ := h
  induction x using wf.induction with
  | h x ih =>
    by_cases v : ∃ y, r y x ∧ p y
    · obtain ⟨y,e,m⟩ := v
      exact ih y e m
    · exact ⟨x,hx,fun y e m => v ⟨y,e,m⟩⟩

def rank (d : Entry C) := choose (least (order ns) (fun i => Gone ns i d) (exhausted ns d))

theorem rank_spec (d : Entry C) : Gone ns (rank ns d) d ∧ Live ns (rank ns d) d :=
  choose_spec (least (order ns) (fun i => Gone ns i d) (exhausted ns d))

theorem decreases {d e : Entry C} (h : Over d.toPoint e.toPoint) :
    ¬ Earlier C (rank ns d) (rank ns e) :=
  fun l => (rank_spec ns e).2 _ l (gone_extends ns (rank_spec ns d).1 h)

/-- The row of a diagram consists of everything below a same-rank extension. -/
def row (d a : Entry C) :=
  ∃ e : Entry C, Over d.toPoint e.toPoint ∧ Over a.toPoint e.toPoint ∧ rank ns e = rank ns d

theorem recover {I : Entry C → Prop} (hm : MaxIdeal I) : ∃ d, row ns d = I := by
  obtain ⟨a, ha⟩ := hm.1.inhabited
  obtain ⟨i,⟨d,hd,rfl⟩,minimal⟩ := least (order ns)
    (fun i => ∃ d, I d ∧ rank ns d = i) ⟨_, a, ha, rfl⟩
  have preserve (e : Entry C) (he : I e) (h : Over d.toPoint e.toPoint) :
      rank ns e = rank ns d := by
    rcases index_total (rank ns e) (rank ns d) with t | t | t
    · exact (minimal _ t ⟨e,he,rfl⟩).elim
    · exact t
    · exact (decreases ns h t).elim
  refine ⟨d, funext fun x => propext ⟨?_, ?_⟩⟩
  · rintro ⟨e, de, xe, eq⟩
    apply Classical.byContradiction
    intro hx
    obtain ⟨b, hb, mark⟩ := (lemma2 hm.1).mp hm x hx
    obtain ⟨f, hf, df, bf⟩ := hm.1.directed d b hd hb
    have m : Mark e f := by
      rintro ⟨z, ez, fz⟩
      exact mark ⟨z, xe.trans ez, bf.trans fz⟩
    have l := (rank_spec ns e).2
    have k := (rank_spec ns f).2
    rw [eq] at l
    rw [preserve f hf df] at k
    exact (rule ns _ _).mpr ⟨e,f,⟨de,df,m⟩,l,k⟩ (rank_spec ns d).1
  · intro hx
    obtain ⟨e,he,de,xe⟩ := hm.1.directed d x hd hx
    exact ⟨e,de,xe,preserve e he de⟩

theorem lemma3 (I : Entry C → Prop) :
    MaxIdeal I ↔ ∃ d, row ns d = I ∧ Ideal (row ns d) ∧
      ∀ B, ¬ row ns d B → ∃ D, row ns d D ∧ Mark B D := by
  constructor
  · intro h
    obtain ⟨d,e⟩ := recover ns h
    exact ⟨d,e,by rw [e]; exact ⟨h.1, (lemma2 h.1).mp h⟩⟩
  · rintro ⟨d, rfl, h, m⟩
    exact (lemma2 h).mpr m
end Rank

end
end

/-! ## Restriction of profiles and Lemma 4 -/

section
open Classical
noncomputable section

/-! Restricting and joining maximal labelled profiles. -/
variable {C : Constraints} {P Q S T : Point C} {H : Graph} {f : Nat → Nat}

def Point.push (P : Point C) (ok : Free C H) (e : Emb P.g H f) : Point C where
  g := H
  free := ok
  a := P.a.map f
  live := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact e.vert (P.live _ hy)
  unique := e.nodup P.live P.unique

theorem Closed.push (c : Closed P) (ok : Free C H) (e : Emb P.g H f) :
    age (P.push ok e) = age P := by
  have v : Over P (P.push ok e) := ⟨f,e,rfl⟩
  have h := closed_iff_maximal.mp c _ v.age
  exact funext fun D => propext ⟨h D, v.age D⟩

theorem Closed.restrict (c : Closed P) (same : S.g = P.g)
    (sub : ∀ x, x ∈ S.a → x ∈ P.a) : Closed S := by
  rintro D ⟨R,⟨f,hf,m⟩,⟨g,hg,k⟩⟩
  have gp : Emb P.g R.g g := by rw [← same]; exact hg
  let W := P.push R.free gp
  let B := W.piece (D.verts.map f)
  have u : Emb D.g B.g f := hf.intoCut (fun x hx =>
    List.mem_append.mpr (.inr (List.mem_map.mpr ⟨x,(D.mem x).mp hx,rfl⟩)))
  obtain ⟨v,hv,labels⟩ := c B ⟨W,W.piece_over _,⟨g,gp,rfl⟩⟩
  change (P.a.map g).map v = P.a at labels
  have fix : ∀ x, x ∈ P.a → v (g x) = x := by
    rw [List.map_map] at labels
    exact List.map_inj_left.mp (labels.trans (List.map_id P.a).symm)
  refine ⟨v ∘ f, by rw [same]; exact u.thenMap hv, ?_⟩
  rw [← List.map_map,m,← k,List.map_map]
  exact map_fixed fun x h => fix x (sub x h)

theorem union_labels (l : List Nat) : ∃ a : List Nat, a.Nodup ∧ ∀ x, x ∈ a ↔ x ∈ l := by
  induction l with
  | nil => exact ⟨[], by simp⟩
  | cons x l ih =>
    obtain ⟨a,u,m⟩ := ih
    by_cases h : x ∈ a
    · refine ⟨a,u,fun y => ?_⟩
      rw [List.mem_cons,← m]
      exact ⟨Or.inr, fun t => t.elim (fun e => e.symm ▸ h) id⟩
    · exact ⟨x :: a, List.nodup_cons.mpr ⟨h,u⟩, by simp only [List.mem_cons,m, implies_true]⟩

/-- Compatibility over the shared labels allows further coincidences
between the two lists. The final tuple enumerates their union once. -/
theorem lemma4 (cp : Closed P) (cq : Closed Q) (ps : S.g = P.g) (qt : T.g = Q.g)
    (common : age S = age T) :
    ∃ (R : Point C) (f g : Nat → Nat) (i : Emb P.g R.g f) (j : Emb Q.g R.g g),
      Closed R ∧ S.a.map f = T.a.map g ∧
      age (P.push R.free i) = age P ∧ age (Q.push R.free j) = age Q ∧
      ∀ x, x ∈ R.a ↔ x ∈ P.a.map f ∨ x ∈ Q.a.map g := by
  have h : AgeLE S T := by
    intro D d
    change age T D
    rw [← common]
    exact d
  obtain ⟨W,⟨f,hf,ef⟩,⟨g,hg,eg⟩⟩ := h.joint
  have i : Emb P.g W.g f := by rw [← ps]; exact hf
  have j : Emb Q.g W.g g := by rw [← qt]; exact hg
  obtain ⟨l,u,mem⟩ := union_labels (P.a.map f ++ Q.a.map g)
  have live (x) (hx : x ∈ l) : W.g.V x := by
    rcases List.mem_append.mp ((mem x).mp hx) with a | b
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp a
      exact i.vert (P.live y hy)
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp b
      exact j.vert (Q.live y hy)
  let A : Point C := ⟨W.g,W.free,l,live,u⟩
  obtain ⟨R,⟨w,hw,mr⟩,cr⟩ := closed_extension A
  refine ⟨R,w ∘ f,w ∘ g,i.thenMap hw,j.thenMap hw,cr,?_,
    cp.push R.free _,cq.push R.free _,?_⟩
  · rw [← List.map_map,← List.map_map,ef,eg]
  · intro x
    change l.map w = R.a at mr
    rw [← mr,← List.map_map,← List.map_map,← List.mem_append,← List.map_append]
    simp only [List.mem_map,mem]

/-- Select a subtuple by its positions. Out-of-range positions are skipped. -/
def selectLabels (idx a : List Nat) := idx.filterMap (fun i => a[i]?)

theorem selectLabels_map (idx a : List Nat) (f : Nat → Nat) :
    selectLabels idx (a.map f) = (selectLabels idx a).map f := by
  simp only [selectLabels,List.map_filterMap,List.getElem?_map]

/-- Restriction is an operation on the profile alone. Forget the other
labels of each diagram and close the resulting set downwards. -/
def projected (idx : List Nat) (I : Diagram C → Prop) (D : Diagram C) :=
  ∃ B, I B ∧ ∃ f, Emb D.g B.g f ∧ D.a.map f = selectLabels idx B.a

theorem age_restrict (idx : List Nat) (same : S.g = P.g)
    (labels : S.a = selectLabels idx P.a) : age S = projected idx (age P) := by
  refine funext fun D => propext ⟨?_,?_⟩
  · rintro ⟨f,hf,m⟩
    rw [same] at hf
    let B := P.piece (D.verts.map f)
    have e : Emb D.g B.g f := hf.intoCut (fun x hx =>
      List.mem_append.mpr (.inr (List.mem_map.mpr ⟨x,(D.mem x).mp hx,rfl⟩)))
    exact ⟨B,P.piece_over _,f,e,m.trans labels⟩
  · rintro ⟨B,⟨g,hg,k⟩,f,hf,m⟩
    refine ⟨g ∘ f, by rw [same]; exact hf.thenMap hg,?_⟩
    rw [← List.map_map,m,← selectLabels_map,k,labels]

theorem projected_maximal (idx : List Nat) (c : Closed P) (same : S.g = P.g)
    (labels : S.a = selectLabels idx P.a) : MaxIdeal (projected idx (age P)) := by
  have sub (x) (hx : x ∈ S.a) : x ∈ P.a := by
    rw [labels] at hx
    obtain ⟨_,_,e⟩ := List.mem_filterMap.mp hx
    exact List.mem_of_getElem? e
  exact maximal_iff_profile.mpr ⟨S, c.restrict same sub, age_restrict idx same labels⟩

end
end

/-! ## Size of a joint witness and a common base for a splitting system -/

section
open Classical
noncomputable section

/-! The finite size bound and the single-table form of the criterion. -/
variable {C : Constraints} {D B : Diagram C} {G : Graph}

def Size (G : Graph) (n : Nat) :=
  ∃ l : List Nat, (∀ x, G.V x ↔ x ∈ l) ∧ l.Nodup ∧ l.length = n

theorem Finite.hasSize (h : Finite G) : ∃ n, Size G n := by
  obtain ⟨l,m⟩ := h
  obtain ⟨a,u,v⟩ := union_labels l
  exact ⟨a.length, a, fun x => (m x).trans (v x).symm, u, rfl⟩

theorem drop_common (l a : List Nat) (u : a.Nodup) (sub : ∀ x, x ∈ a → x ∈ l) :
    ∃ t : List Nat, t.length + a.length = l.length ∧ ∀ x, x ∈ l → x ∈ a ∨ x ∈ t := by
  induction a generalizing l with
  | nil => exact ⟨l, by simp⟩
  | cons b a ih =>
    obtain ⟨fresh,uniq⟩ := List.nodup_cons.mp u
    have m := sub b (by simp)
    have sm (x) (hx : x ∈ a) : x ∈ l.erase b := by
      have n : x ≠ b := by intro e; subst x; exact fresh hx
      exact (List.mem_erase_of_ne n).mpr (sub x (by simp [hx]))
    obtain ⟨t,len,keep⟩ := ih _ uniq sm
    refine ⟨t, ?_, ?_⟩
    · have h := List.length_pos_of_mem m
      rw [List.length_erase_of_mem m] at len
      rw [List.length_cons]
      omega
    · intro x hx
      by_cases e : x = b
      · exact .inl (by simp [e])
      · exact (keep x ((List.mem_erase_of_ne e).mpr hx)).imp_left
          (fun k => List.mem_cons.mpr (.inr k))

theorem Size.bound {n} (h : Size G n) (l : List Nat) (sub : ∀ x, G.V x → x ∈ l) :
    n ≤ l.length := by
  obtain ⟨a,m,u,rfl⟩ := h
  obtain ⟨t,e,_⟩ := drop_common l a u (fun x hx => sub x ((m x).mpr hx))
  omega

/-- Only the union of the two images is needed. The labels occur on both sides. -/
theorem bounded_joint {m n} (hd : Size D.g m) (hb : Size B.g n) :
    ¬ Mark D B ↔ ∃ (R : Diagram C) (k : Nat), Size R.g k ∧ k + D.a.length ≤ m + n ∧
      Over D.toPoint R.toPoint ∧ Over B.toPoint R.toPoint := by
  constructor
  · intro hm
    obtain ⟨Z,⟨f,hf,ef⟩,⟨g,hg,eg⟩⟩ := Classical.byContradiction hm
    obtain ⟨d,md,_,rfl⟩ := hd
    obtain ⟨b,mb,_,rfl⟩ := hb
    have subD (x) (hx : x ∈ Z.a) : x ∈ d.map f := by
      rw [← ef] at hx
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      exact List.mem_map.mpr ⟨y,(md y).mp (D.live y hy),rfl⟩
    have subB (x) (hx : x ∈ Z.a) : x ∈ b.map g := by
      rw [← eg] at hx
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      exact List.mem_map.mpr ⟨y,(mb y).mp (B.live y hy),rfl⟩
    obtain ⟨t,len,keep⟩ := drop_common (b.map g) Z.a Z.unique subB
    let l := d.map f ++ t
    let R : Diagram C := {
      g := Z.g.cut l
      free := Z.free.ofWeak (Z.g.cut_emb l).toWeak
      a := Z.a
      live := fun x hx => ⟨Z.live x hx,List.mem_append.mpr (.inl (subD x hx))⟩
      unique := Z.unique
      fin := Z.g.cut_fin l
    }
    obtain ⟨k,hk⟩ := R.fin.hasSize
    refine ⟨R,k,hk,?_,⟨f,hf.intoCut ?_,ef⟩,⟨g,hg.intoCut ?_,eg⟩⟩
    · have le := hk.bound l (fun _ hx => hx.2)
      have eq : D.a.length = Z.a.length := by rw [← ef, List.length_map]
      rw [List.length_map] at len
      simp only [l,List.length_append,List.length_map] at le
      omega
    · intro x hx
      exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨x,(md x).mp hx,rfl⟩))
    · intro x hx
      have mem : g x ∈ b.map g := List.mem_map.mpr ⟨x,(mb x).mp hx,rfl⟩
      exact List.mem_append.mpr ((keep _ mem).imp_left (subD _))
  · rintro ⟨R,_,_,_,a,b⟩ h
    exact h ⟨R,a,b⟩

def Base (A : Diagram C) := ∀ x, A.g.V x → x ∈ A.a
def InTable (A D : Diagram C) := Over A.toPoint D.toPoint

def TableSplit (C : Constraints) :=
  ∃ A : Diagram C, Base A ∧ ∃ T : List Bool → Diagram C,
    (∀ s, InTable A (T s)) ∧ ∀ s,
      (∀ b, Over (T s).toPoint (T (b :: s)).toPoint) ∧ Mark (T (false :: s)) (T (true :: s))

theorem split_iff_table (C : Constraints) : Split C ↔ TableSplit C := by
  constructor
  · rintro ⟨T, h⟩
    let A := (T []).toPoint.piece []
    refine ⟨A, ?_, T, ?_, h⟩
    · intro x m
      change x ∈ (T []).a
      simpa using m.2
    · intro s
      induction s with
      | nil => exact (T []).toPoint.piece_over []
      | cons b s ih => exact Over.trans ih ((h s).1 b)
  · rintro ⟨_,_,T,_,h⟩
    exact ⟨T,h⟩

theorem universal_tables (C : Constraints) :
    HasUniversal C ↔ Free C empty ∧ JointEmbedding C ∧ ¬ TableSplit C := by
  rw [universal_iff, split_iff_table]

end
end

/-! ## Main theorem on arbitrary countable graphs -/

section
open Classical
noncomputable section

/-! The statement on arbitrary countable vertex types. -/
namespace Abstract
variable {α β γ : Type} {G H : Graph} {C : Constraints}

def Countable (α : Type) := ∃ c : α → Nat, Injective c

structure Simple (α : Type) where
  Adj : α → α → Prop
  sym : ∀ {x y}, Adj x y → Adj y x
  loop : ∀ x, ¬ Adj x x

def Ordinary (A : Simple α) (B : Simple β) :=
  ∃ f : α → β, Injective f ∧ ∀ x y, A.Adj x y → B.Adj (f x) (f y)

def Induced (A : Simple α) (B : Simple β) :=
  ∃ f : α → β, Injective f ∧ ∀ x y, A.Adj x y ↔ B.Adj (f x) (f y)

def view (G : Graph) : Simple {x : Nat // G.V x} where
  Adj x y := G.E x.val y.val
  sym := G.sym
  loop := fun x => G.loop x.val

def Avoids (C : Constraints) (A : Simple α) :=
  ∀ F, F ∈ C → ¬ Ordinary (view F.g) A

/-- A countable forbidden-subgraph-free host for induced copies of all
countable forbidden-subgraph-free graphs, including finite graphs. -/
def ExistsHost (C : Constraints) :=
  ∃ (α : Type) (U : Simple α), Countable α ∧ Avoids C U ∧
    ∀ (β : Type) (X : Simple β), Countable β → Avoids C X → Induced X U

variable {A : Simple α} {B : Simple β} {D : Simple γ}

theorem Induced.trans (a : Induced A B) (b : Induced B D) : Induced A D := by
  obtain ⟨f, hf, p⟩ := a
  obtain ⟨g, hg, q⟩ := b
  exact ⟨g ∘ f, fun _ _ e => hf (hg e), fun x y => (p x y).trans (q _ _)⟩

theorem Avoids.down (h : Avoids C B) (e : Induced A B) : Avoids C A := by
  obtain ⟨g,hg,q⟩ := e
  rintro F m ⟨f,hf,p⟩
  exact h F m ⟨g ∘ f, fun _ _ t => hf (hg t), fun x y a => (q _ _).mp (p x y a)⟩

theorem countable_view (G : Graph) : Countable {x : Nat // G.V x} :=
  ⟨Subtype.val, fun _ _ e => Subtype.ext e⟩

def expand (f : {x : Nat // G.V x} → {y : Nat // H.V y}) (x : Nat) :=
  if h : G.V x then (f ⟨x,h⟩).val else 0

theorem expand_live (f : {x : Nat // G.V x} → {y : Nat // H.V y}) {x} (h : G.V x) :
    expand f x = (f ⟨x,h⟩).val := dite_eq_left h

theorem expand_weak {f : {x : Nat // G.V x} → {y : Nat // H.V y}} (one : Injective f)
    (e : ∀ x y, (view G).Adj x y → (view H).Adj (f x) (f y)) :
    Weak G H (expand f) where
  vert := by
    intro x h
    rw [expand_live f h]
    exact (f ⟨x,h⟩).property
  inj := by
    intro x y hx hy eq
    rw [expand_live f hx, expand_live f hy] at eq
    exact congrArg Subtype.val (one (Subtype.ext eq))
  edges := by
    intro x y h
    obtain ⟨hx,hy⟩ := G.ends h
    rw [expand_live f hx, expand_live f hy]
    exact e ⟨x,hx⟩ ⟨y,hy⟩ h

theorem ordinary_iff : Ordinary (view G) (view H) ↔ ∃ f, Weak G H f := by
  constructor
  · rintro ⟨f,hf,e⟩
    exact ⟨_,expand_weak hf e⟩
  · rintro ⟨f,hf⟩
    refine ⟨fun x => ⟨f x.val,hf.vert x.property⟩,?_,fun _ _ h => hf.edges h⟩
    exact fun x y h => Subtype.ext (hf.inj x.property y.property (congrArg Subtype.val h))

theorem induced_iff : Induced (view G) (view H) ↔ ∃ f, Emb G H f := by
  constructor
  · rintro ⟨f,hf,e⟩
    refine ⟨_,expand_weak hf (fun x y => (e x y).mp),?_⟩
    intro x y hx hy h
    rw [expand_live f hx, expand_live f hy] at h
    exact (e ⟨x,hx⟩ ⟨y,hy⟩).mpr h
  · rintro ⟨f,hf⟩
    refine ⟨fun x => ⟨f x.val,hf.vert x.property⟩,?_,
      fun x y => (hf.iff_edge x.property y.property).symm⟩
    exact fun x y h => Subtype.ext (hf.inj x.property y.property (congrArg Subtype.val h))

theorem avoids_iff : Avoids C (view G) ↔ Free C G := by
  simp only [Avoids, ordinary_iff, Free, not_exists]

theorem represent (A : Simple α) (h : Countable α) :
    ∃ G : Graph, Induced A (view G) ∧ Induced (view G) A := by
  obtain ⟨c,one⟩ := h
  let G : Graph := {
    V := fun i => ∃ x, c x = i
    E := fun i j => ∃ x y, c x = i ∧ c y = j ∧ A.Adj x y
    ends := by rintro _ _ ⟨x,y,rfl,rfl,_⟩; exact ⟨⟨x,rfl⟩,⟨y,rfl⟩⟩
    sym := by rintro _ _ ⟨x,y,rfl,rfl,e⟩; exact ⟨y,x,rfl,rfl,A.sym e⟩
    loop := by
      rintro _ ⟨x,y,rfl,eq,e⟩
      obtain rfl := one eq
      exact A.loop _ e
  }
  have edge (x y) : A.Adj x y ↔ G.E (c x) (c y) := by
    constructor
    · exact fun e => ⟨_,_,rfl,rfl,e⟩
    · rintro ⟨a,b,i,j,e⟩
      obtain rfl := one i
      obtain rfl := one j
      exact e
  let r (i : {n : Nat // G.V n}) := choose (show ∃ x, c x = i.val from i.property)
  have inverse (i : {n : Nat // G.V n}) : c (r i) = i.val := choose_spec i.property
  refine ⟨G, ⟨fun x => ⟨c x, x, rfl⟩,fun _ _ eq => one (congrArg Subtype.val eq),edge⟩,
    r,?_,?_⟩
  · intro i j e
    exact Subtype.ext ((inverse i).symm.trans ((congrArg c e).trans (inverse j)))
  · intro i j
    rw [edge,inverse,inverse]
    rfl

theorem existsHost_iff (C : Constraints) : ExistsHost C ↔ HasUniversal C := by
  constructor
  · rintro ⟨α,U,small,ok,univ⟩
    obtain ⟨G,i,j⟩ := represent U small
    refine ⟨G, avoids_iff.mp (ok.down j), fun H h => ?_⟩
    exact induced_iff.mp ((univ _ _ (countable_view H) (avoids_iff.mpr h)).trans i)
  · rintro ⟨G,ok,univ⟩
    refine ⟨_,view G,countable_view G,avoids_iff.mpr ok,?_⟩
    intro β X small free
    obtain ⟨H,i,j⟩ := represent X small
    exact i.trans (induced_iff.mpr (univ H (avoids_iff.mp (free.down j))))

theorem criterion (C : Constraints) :
    ExistsHost C ↔ Free C empty ∧ JointEmbedding C ∧ ¬ Split C :=
  (existsHost_iff C).trans (universal_iff C)

theorem wellOrder_criterion (C : List Raw) :
    ExistsHost (Raw.constraints C) ↔ WellFounded (TestTree.Before C) :=
  (existsHost_iff _).trans (TestTree.universal_iff_wellOrder C)
end Abstract

theorem empty_iff {C : Constraints} : Free C empty ↔ ∀ F, F ∈ C → ∃ x, F.g.V x := by
  constructor
  · intro h F m
    apply Classical.byContradiction
    intro hn
    exact h F m id {
      vert := fun {x} hx => (hn ⟨x,hx⟩).elim
      inj := fun _ _ e => e
      edges := fun e => (hn ⟨_,(F.g.ends e).1⟩).elim
    }
  · intro h F m f e
    obtain ⟨x,hx⟩ := h F m
    exact e.vert hx

/-- The criterion with the empty constraint case included. The host and the
inputs can have arbitrary countable vertex types. All tests use finite diagrams. -/
theorem solution (C : Constraints) :
    Abstract.ExistsHost C ↔
      (∀ F, F ∈ C → ∃ x, F.g.V x) ∧
      (∀ D B : Diagram C, D.a = [] → B.a = [] → ¬ Mark D B) ∧
      ¬ (∃ A : Diagram C, Base A ∧ ∃ T : List Bool → Diagram C,
        (∀ s, InTable A (T s)) ∧ ∀ s,
          (∀ b, Over (T s).toPoint (T (b :: s)).toPoint) ∧
            Mark (T (false :: s)) (T (true :: s))) := by
  rw [Abstract.existsHost_iff, universal_tables, empty_iff]
  rfl

/-- Every finite list has a finite presentation on which the uniform
well-order criterion applies. -/
theorem solution_order (C : Constraints) :
    ∃ L : List Raw, Raw.constraints L = C ∧
      (Abstract.ExistsHost C ↔ WellFounded (TestTree.Before L)) := by
  obtain ⟨L, rfl⟩ := Raw.presentList C
  exact ⟨L, rfl, Abstract.wellOrder_criterion L⟩

end
end

/-! ## Examples -/

section

/-! Small kernel-checked examples of the finite tests. -/
namespace Examples
open Raw TestTree

def vertex : Raw := ⟨[0],[],[0]⟩
def edge2 : Raw := ⟨[0,1],[(0,1)],[0]⟩
def two : Raw := ⟨[0,1],[],[0]⟩
def three : Raw := ⟨[0,1,2],[],[]⟩
def path3 : Raw := ⟨[0,1,2],[(0,1),(1,2)],[0]⟩
def triangle : Raw := ⟨[0,1,2],[(0,1),(1,2),(2,0)],[0]⟩

-- The extra edge of a triangle prevents an induced copy of the path.
example : occurs path3 triangle = true := by decide
example : overTest path3 triangle = false := by decide

example : allowed [nilGraph] nilGraph = false := by decide
example : allowed [vertex] nilGraph = true := by decide

-- When a three-vertex path is forbidden, the two neighbours must coincide.
example : jointTest [path3] edge2 edge2 = true := by decide

-- Forbidding three isolated vertices as an ordinary subgraph caps the
-- host at two vertices. The two possible rooted extensions conflict.
example : valid [three] edge2 = true := by decide
example : valid [three] two = true := by decide
example : marked [three] edge2 two = true := by decide
example : expand [three] [vertex] [edge2,two] = true := by decide

example : ¬ Abstract.ExistsHost (constraints [nilGraph]) := by
  intro h
  have ok := ((Abstract.criterion _).mp h).1
  rw [← nilGraph_eq] at ok
  have no : allowed [nilGraph] nilGraph = false := by decide
  exact Bool.false_ne_true (no.symm.trans (allowed_spec.mpr ok))

/-- With only finite members the diagrams themselves give a countable cover. -/
theorem finite_only {C : Constraints} (fin : ∀ G, Free C G → Finite G) : ¬ Split C := by
  let F (d : Diagram C) := d.g
  have cov : Covers C F := by
    refine ⟨fun d => d.free, ?_⟩
    intro G ok
    exact ⟨⟨Point.bare G ok, fin G ok⟩, id, Emb.refl G⟩
  exact fun h => no_small_cover h cov Diagram.code (fun _ _ => Diagram.code_inj)

/-- The single fork above cannot be continued indefinitely. There is also
an unlabelled conflict, so test (i) fails while test (ii) passes. -/
theorem one_fork :
    expand [three] [vertex] [edge2,two] = true ∧
    ¬ Split (constraints [three]) ∧ ¬ JointEmbedding (constraints [three]) ∧
    ¬ Abstract.ExistsHost (constraints [three]) := by
  have clash : ¬ JointEmbedding (constraints [three]) :=
    clash_iff.mp ⟨{edge2 with labels := []}, {two with labels := []}, by decide⟩
  refine ⟨by decide, finite_only ?_, clash,
    fun h => clash ((Abstract.criterion _).mp h).2.1⟩
  intro G ok
  apply Classical.byContradiction
  intro inf
  have bad := ok.strip_of_infinite (infinite_iff.mpr inf)
  have e : three.finite.strip.g = empty := by
    rw [← Raw.strip_correct]
    exact nilGraph_eq
  exact bad three.finite.strip (by simp [stripList,constraints]) id
    (by rw [e]; exact (empty_emb G).toWeak)
end Examples

end

end FiniteDiagrams

#print axioms FiniteDiagrams.solution
#print axioms FiniteDiagrams.solution_order
#print axioms FiniteDiagrams.theorem1
#print axioms FiniteDiagrams.lemma2
#print axioms FiniteDiagrams.Rank.lemma3
#print axioms FiniteDiagrams.lemma4
#print axioms FiniteDiagrams.theorem5
#print axioms FiniteDiagrams.Strong.pieces_iff
#print axioms FiniteDiagrams.projected_maximal
#print axioms FiniteDiagrams.continuum_case
#print axioms FiniteDiagrams.countable_cover_iff
#print axioms FiniteDiagrams.TestTree.universal_iff_wellOrder
#print axioms FiniteDiagrams.infinite_wellOrder
#print axioms FiniteDiagrams.Examples.one_fork
