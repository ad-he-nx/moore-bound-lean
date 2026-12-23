module
-- Adapted from Qiyuan (Alex) Gu’s CFree for Lean 4.35.0. See NOTICE.md and licenses/Apache-2.0.txt.

public import CFree.Theorem2.CliqueEncoding

@[expose] public section


/-!
# Geometry of positive diagrams in the counter-machine reduction

Every diagram starts with a clique and admits a hub at distance at most
three from every vertex. These are positive witnesses, so they descend
along every quotient used by the encoding.

The estimates on weights and the case split on the machine rules are
adapted from Q. Gu's CFree/Theorem2/CliqueEncoding.lean (Apache-2.0).
The conclusion here records a uniform length bound and the full clique.
-/

namespace UP0533.Geometry
open CFree

abbrev Edges := List (ℕ × ℕ)

def Near (E : Edges) (x y : ℕ) := x = y ∨ (x,y) ∈ E ∨ (y,x) ∈ E

def WithinThree (E : Edges) (c x : ℕ) : Prop :=
  ∃ i j, Near E c i ∧ Near E i j ∧ Near E j x

def Block (E : Edges) (a m : ℕ) := ∀ e ∈ rawCliqueEdges a m, e ∈ E

def Shape (D : RawDiagram) (m : ℕ) : Prop :=
  Block D.2.1 0 m ∧ ∃ c, ∀ x < D.1, WithinThree D.2.1 c x

variable {E : Edges} {u v w a m : ℕ}

theorem Near.refl (x : ℕ) : Near E x x := .inl rfl
theorem Near.symm (h : Near E u v) : Near E v u := h.imp Eq.symm Or.symm
theorem Near.edge (h : (u,v) ∈ E) : Near E u v := .inr (.inl h)
theorem Near.one (h : Near E u v) : WithinThree E u v :=
  ⟨u,u,.refl _,.refl _,h⟩
theorem Near.two (h : Near E u v) (g : Near E v w) : WithinThree E u w :=
  ⟨u,v,.refl _,h,g⟩

theorem Block.step (h : Block E a m) (hu : a ≤ u) (hu' : u < a + m)
    (hv : a ≤ v) (hv' : v < a + m) : Near E u v := by
  rcases lt_trichotomy u v with l | e | l
  · exact .edge (h _ (mem_rawCliqueEdges.mpr
      ⟨u-a,v-a,by omega,by omega,by omega,by simp [Nat.add_sub_of_le hu,Nat.add_sub_of_le hv]⟩))
  · exact .inl e
  · exact Near.symm (.edge (h _ (mem_rawCliqueEdges.mpr
      ⟨v-a,u-a,by omega,by omega,by omega,by simp [Nat.add_sub_of_le hv,Nat.add_sub_of_le hu]⟩)))

theorem shape1a (hm : 2 ≤ m) : Shape (rawDiag1a m) m := by
  let E := (rawDiag1a m).2.1
  have b : Block E 0 m := fun _ h => List.mem_append_left _ h
  refine ⟨b, 0, fun x hx => ?_⟩
  change x < 2*m-1 at hx
  by_cases h : x < m
  · exact (b.step (by omega) (by omega) (by omega) (by omega)).one
  · apply Near.one
    apply Near.edge
    exact List.mem_append_right _ (List.mem_append_left _
      (List.mem_map.mpr ⟨x-m, List.mem_range.mpr (by omega),
        Prod.ext rfl (Nat.add_sub_of_le (by omega))⟩))

theorem shape1b (hm : 2 ≤ m) : Shape (rawDiag1b m) m := by
  let E := (rawDiag1b m).2.1
  have b : Block E 0 m := fun _ h => List.mem_append_left _ (List.mem_append_left _ h)
  have d : Block E m m := fun _ h => List.mem_append_left _ (List.mem_append_right _ h)
  have e : Near E 0 m := .edge (List.mem_append_right _ (by simp))
  refine ⟨b, 0, fun x hx => ?_⟩
  change x < 2*m at hx
  by_cases h : x < m
  · exact (b.step (by omega) (by omega) (by omega) (by omega)).one
  · exact e.two (d.step (by omega) (by omega) (by omega) (by omega))

theorem shape2a (hm : 2 ≤ m) : Shape (rawDiag2a m) m := by
  let E := (rawDiag2a m).2.1
  have b : Block E 0 m := fun _ h => List.mem_append_left _ h
  refine ⟨b, 0, fun x hx => ?_⟩
  change x < m + 2 at hx
  by_cases h : x < m
  · exact (b.step (by omega) (by omega) (by omega) (by omega)).one
  · exact Near.one (.edge (List.mem_append_right _ (by simp; omega)))

theorem shape2b {N : ℕ} (hm : N + 2 = m) : Shape (rawDiag2b m N) m := by
  let E := (rawDiag2b m N).2.1
  have b : Block E 0 m := fun _ h => List.mem_append_left _ h
  refine ⟨b, 0, fun x hx => ?_⟩
  change x < m + (N+1) at hx
  by_cases h : x < m
  · exact (b.step (by omega) (by omega) (by omega) (by omega)).one
  · have e : Near E (x-m) x := .edge (List.mem_append_right _
      (List.mem_map.mpr ⟨x-m, List.mem_range.mpr (by omega),
        Prod.ext rfl (Nat.add_sub_of_le (by omega))⟩))
    exact Near.two (b.step (by omega) (by omega) (by omega) (by omega)) e

/-- Two cliques with external endpoints and a common centre. -/
theorem two_blocks {c : ℕ} (hm : 2 ≤ m) (b : Block E 0 m) (d : Block E m m)
    (a₀ : Near E (2*m) 0) (a₁ : Near E (2*m+1) m)
    (p : Near E c (2*m)) (q : Near E c (2*m+1)) (x : ℕ) (hx : x < 2*m+2) :
    WithinThree E c x := by
  by_cases h : x < m
  · exact ⟨2*m,0,p,a₀,b.step (by omega) (by omega) (by omega) (by omega)⟩
  by_cases j : x < 2*m
  · exact ⟨2*m+1,m,q,a₁,d.step (by omega) (by omega) (by omega) (by omega)⟩
  rcases (show x = 2*m ∨ x = 2*m+1 by omega) with rfl | rfl
  · exact p.one
  · exact q.one

theorem shape3a (hm : 2 ≤ m) : Shape (rawDiag3a m) m := by
  let E := (rawDiag3a m).2.1
  have b : Block E 0 m := fun _ h => List.mem_append_left _ (List.mem_append_left _ h)
  have d : Block E m m := fun _ h => List.mem_append_left _ (List.mem_append_right _ h)
  refine ⟨b, 2*m, two_blocks hm b d ?_ ?_ (.refl _) ?_⟩
  · exact Near.symm (.edge (List.mem_append_right _ (by simp)))
  · exact Near.symm (.edge (List.mem_append_right _ (by simp)))
  · exact .edge (List.mem_append_right _ (by simp))

theorem shape3b (hm : 2 ≤ m) : Shape (rawDiag3b m) m := by
  let E := (rawDiag3b m).2.1
  have b : Block E 0 m := fun _ h => List.mem_append_left _ (List.mem_append_left _ h)
  have d : Block E m m := fun _ h => List.mem_append_left _ (List.mem_append_right _ h)
  refine ⟨b, 2*m+2, fun x hx => ?_⟩
  change x < 2*m+3 at hx
  by_cases he : x = 2*m+2
  · subst x
    exact Near.one (.refl _)
  refine two_blocks hm b d ?_ ?_ ?_ ?_ x (by omega)
  · exact Near.symm (.edge (List.mem_append_right _ (by simp)))
  · exact Near.symm (.edge (List.mem_append_right _ (by simp)))
  · exact .edge (List.mem_append_right _ (by simp))
  · exact .edge (List.mem_append_right _ (by simp))

private lemma prefix_lt_outEdgeBound (R L r jv : ℕ) (hr : r ≤ R + 3) (hj : jv < L) :
    (r - 2) * (r - 1) / 2 + (r + jv) + (r + jv) < rawOutEdgeBound R L := by
  unfold rawOutEdgeBound
  have h1 : (r - 2) * (r - 1) / 2 ≤ (R + 3) * (R + 3) := by
    calc (r - 2) * (r - 1) / 2 ≤ (r - 2) * (r - 1) := Nat.div_le_self _ _
      _ ≤ (R + 3) * (R + 3) := Nat.mul_le_mul (by omega) (by omega)
  have h2 : r + jv ≤ R + 3 + L := by omega
  nlinarith

/-- Each field touches at least one vertex of its coding clique. -/
theorem attachment {R L r j : ℕ} (hr : 2 ≤ r) (hr' : r ≤ R + 3) (hj : j < L)
    (start : ℕ) (f : ℕ → ℕ) (k : ℕ) (hk : k < r) :
    ∃ z, start ≤ z ∧ z < start + rawCliqueSize R L ∧
      (z,f k) ∈ rawRecOutEdges R L r j start f := by
  have pos : 0 < rawWeight R L r j k := by
    have := prefix_lt_outEdgeBound R L r j hr' hj
    unfold rawWeight
    split_ifs <;> omega
  have succ := rawWeightPrefix_succ R L r j k hr hr' hj hk
  have mono : ∀ b, k+1 ≤ b → b ≤ r →
      rawWeightPrefix R L r j (k+1) ≤ rawWeightPrefix R L r j b := by
    intro b
    induction b with
    | zero => omega
    | succ b ih =>
      intro hb hb'
      by_cases e : k+1 = b+1
      · rw [e]
      have := ih (by omega) (by omega)
      rw [rawWeightPrefix_succ R L r j b hr hr' hj (by omega)]
      omega
  have last := mono r hk le_rfl
  rw [rawWeightPrefix_full R L r j hr] at last
  refine ⟨start + rawWeightPrefix R L r j k, by omega, by unfold rawCliqueSize; omega, ?_⟩
  simp only [rawRecOutEdges, List.mem_flatMap, List.mem_range, List.mem_map]
  exact ⟨k,hk,0,by omega,rfl⟩

/-- The shared argument is a hub for each record. -/
theorem record_hub {R L r j a start : ℕ} {f : ℕ → ℕ}
    (hr : 2 ≤ r) (hr' : r ≤ R + 3) (hj : j < L) (ha : a < r)
    (b : Block E start (rawCliqueSize R L))
    (ports : ∀ e ∈ rawRecOutEdges R L r j start f, e ∈ E) :
    (∀ x, start ≤ x → x < start + rawCliqueSize R L → WithinThree E (f a) x) ∧
    (∀ k < r, WithinThree E (f a) (f k)) := by
  obtain ⟨z,hz,hz',ez⟩ := attachment hr hr' hj start f a ha
  have e : Near E (f a) z := Near.symm (.edge (ports _ ez))
  refine ⟨fun _ h h' => e.two (b.step hz hz' h h'), ?_⟩
  intro k hk
  obtain ⟨w,hw,hw',ew⟩ := attachment hr hr' hj start f k hk
  exact ⟨z,w,e,b.step hz hz' hw hw',.edge (ports _ ew)⟩

theorem shapePair {R L j₁ r₁ j₂ r₂ a₁ a₂ b₁ b₂ : ℕ} {hasNeq : Bool}
    (hr1_2 : 2 ≤ r₁) (hr1_le : r₁ ≤ R + 3) (hj1 : j₁ < L)
    (hr2_2 : 2 ≤ r₂) (hr2_le : r₂ ≤ R + 3) (hj2 : j₂ < L)
    (ha1 : a₁ < r₁) (ha2 : a₂ < r₂) :
    Shape (rawPairRecordDiag R L j₁ r₁ j₂ r₂ a₁ a₂ hasNeq b₁ b₂) (rawCliqueSize R L) := by
  let m := rawCliqueSize R L
  let E := (rawPairRecordDiag R L j₁ r₁ j₂ r₂ a₁ a₂ hasNeq b₁ b₂).2.1
  have b : Block E 0 m := fun _ h => List.mem_append_left _ (List.mem_append_left _ h)
  have d : Block E (m+r₁) m := fun _ h => List.mem_append_right _ (List.mem_append_left _ h)
  have p := record_hub (f := fun k => m+k) hr1_2 hr1_le hj1 ha1 b
    (fun _ h => List.mem_append_left _ (List.mem_append_right _ h))
  have q := record_hub (f := pairExt2 m r₁ a₁ a₂) hr2_2 hr2_le hj2 ha2 d
    (fun _ h => List.mem_append_right _ (List.mem_append_right _ h))
  have e : pairExt2 m r₁ a₁ a₂ a₂ = m+a₁ := by simp [pairExt2]
  rw [e] at q
  refine ⟨b, m+a₁, fun x hx => ?_⟩
  change x < 2*m+r₁+r₂-1 at hx
  by_cases h : x < m
  · exact p.1 x (by omega) (by change x < 0+m; omega)
  by_cases h' : x < m+r₁
  · have u := p.2 (x-m) (by omega)
    rw [Nat.add_sub_of_le (by omega : m ≤ x)] at u
    exact u
  by_cases h'' : x < 2*m+r₁
  · exact q.1 x (by omega) (by change x < m+r₁+m; omega)
  let t := x - (2*m+r₁)
  have ht : t + 1 < r₂ := by unfold t; omega
  by_cases lt : t < a₂
  · have u := q.2 t (by omega)
    have he : pairExt2 m r₁ a₁ a₂ t = x := by unfold pairExt2 t; unfold t at lt; split_ifs <;> omega
    rwa [he] at u
  · have u := q.2 (t+1) ht
    have he : pairExt2 m r₁ a₁ a₂ (t+1) = x := by unfold pairExt2 t; unfold t at lt; split_ifs <;> omega
    rwa [he] at u

private lemma mem_cond_nil {α : Type*} {c : Bool} {l : List α} {x : α} :
    x ∈ (bif c then l else []) ↔ c = true ∧ x ∈ l := by
  cases c <;> simp

/-- The rule-by-rule verification of the radius and clique promises. -/
theorem machine_shape (M : CounterMachine) :
    ∀ D ∈ rawMachineDiagrams (rawOfCounterMachine M), Shape D (cliqueSize M) := by
  rw [← rawCliqueSize_eq]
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
  · exact shape1a (by omega)
  · exact shape1b (by omega)
  · exact shape2a (by omega)
  · exact shape2b (by omega)
  · exact shape3a (by omega)
  · exact shape3b (by omega)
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
    simp only [List.mem_append, rawRule4_d41, rawRule4_d42aS, rawRule4_d42aR,
      rawRule4_d42bL, rawRule4_d42bT, rawRule4_d43, rawPairRecordDiagPack] at hmem
    rcases hmem with ((((h41 | h42aS) | h42aR) | h42bL) | h42bT) | h43
    · simp only [List.mem_flatMap, List.mem_range, mem_cond_nil, List.mem_singleton] at h41
      rcases h41 with ⟨k₁, hk₁, k₂, hk₂, _, rfl⟩
      exact shapePair hr1_2 hr1_le hj₁ hr2_2 hr2_le hj₂ hk₁ hk₂
    · simp only [List.mem_flatMap, List.mem_range, mem_cond_nil, List.mem_singleton] at h42aS
      rcases h42aS with ⟨b₁, hb₁, b₂, hb₂, _, rfl⟩
      exact shapePair hr1_2 hr1_le hj₁ hr2_2 hr2_le hj₂ (by omega) (by omega)
    · simp only [List.mem_flatMap, List.mem_map, List.mem_range] at h42aR
      rcases h42aR with ⟨b₁, hb₁, b₂, hb₂, r, hr, rfl⟩
      exact shapePair hr1_2 hr1_le hj₁ hr2_2 hr2_le hj₂ (by omega) (by omega)
    · simp only [mem_cond_nil, List.mem_singleton] at h42bL
      rcases h42bL with ⟨_, rfl⟩
      exact shapePair hr1_2 hr1_le hj₁ hr2_2 hr2_le hj₂ (by omega) (by omega)
    · simp only [mem_cond_nil, List.mem_flatMap, List.mem_range, List.mem_singleton] at h42bT
      rcases h42bT with ⟨hj_eq, k, hk, _, rfl⟩
      exact shapePair hr1_2 hr1_le hj₁ hr2_2 hr2_le hj₂ (by omega) (by omega)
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
          exact shapePair hr1_2 hr1_le hj₁ hr2_2 hr2_le hj₂
            (by split_ifs <;> omega) (by split_ifs <;> omega)
        · have hr1_eq : r₁ = R + 3 := by
            simp only [Bool.and_eq_true] at hc
            simp [r₁, rawArrowArity, hc.1.1]
          have hr2_eq : r₂ = R + 3 := by
            simp only [Bool.and_eq_true] at hc
            simp [r₂, rawArrowArity, hc.2.1]
          exact shapePair hr1_2 hr1_le hj₁ hr2_2 hr2_le hj₂
            (by split_ifs <;> omega) (by split_ifs <;> omega)
      · rcases h3c with ⟨hc, rfl⟩
        have hr1_ge : R + 2 ≤ r₁ := by dsimp [r₁, rawArrowArity]; split_ifs <;> omega
        have hr2_eq : r₂ = R + 3 := by
          simp only [Bool.and_eq_true] at hc
          simp [r₂, rawArrowArity, hc.2.1]
        exact shapePair hr1_2 hr1_le hj₁ hr2_2 hr2_le hj₂
          (by omega) (by split_ifs <;> omega)


end UP0533.Geometry
