module

public import HalvingLinesLocalHalvings

@[expose] public section


namespace HalvingLines

set_option maxRecDepth 5000

def stripLowPair30 (layout : Fin 4) (a b : ℕ) : Bool :=
  match layout.val with
  | 0 => (a == 1 && b == 0) || (a == 2 && b == 0) || (a == 3 && b == 0) || (a == 3 && b == 2) || (a == 4 && b == 0) || (a == 4 && b == 2) || (a == 7 && b == 8) || (a == 7 && b == 9) || (a == 7 && b == 10) || (a == 9 && b == 10)
  | 1 => (a == 1 && b == 0) || (a == 2 && b == 0) || (a == 3 && b == 0) || (a == 4 && b == 0) || (a == 4 && b == 3) || (a == 7 && b == 8) || (a == 7 && b == 9) || (a == 7 && b == 10) || (a == 8 && b == 9) || (a == 8 && b == 10)
  | 2 => (a == 2 && b == 1) || (a == 3 && b == 1) || (a == 4 && b == 1) || (a == 4 && b == 3) || (a == 6 && b == 7) || (a == 6 && b == 8) || (a == 6 && b == 9) || (a == 6 && b == 10) || (a == 8 && b == 9) || (a == 8 && b == 10)
  | 3 => (a == 2 && b == 1) || (a == 3 && b == 1) || (a == 3 && b == 2) || (a == 4 && b == 1) || (a == 4 && b == 2) || (a == 6 && b == 7) || (a == 6 && b == 8) || (a == 6 && b == 9) || (a == 6 && b == 10) || (a == 9 && b == 10)
  | _ => false

def stripHighPair30 (layout : Fin 4) (a b : ℕ) : Bool :=
  match layout.val with
  | 0 => (a == 5 && b == 0) || (a == 5 && b == 2) || (a == 5 && b == 4) || (a == 7 && b == 11) || (a == 9 && b == 11)
  | 1 => (a == 5 && b == 0) || (a == 5 && b == 3) || (a == 5 && b == 4) || (a == 7 && b == 11) || (a == 8 && b == 11)
  | 2 => (a == 5 && b == 1) || (a == 5 && b == 3) || (a == 6 && b == 11) || (a == 8 && b == 11) || (a == 10 && b == 11)
  | 3 => (a == 5 && b == 1) || (a == 5 && b == 2) || (a == 6 && b == 11) || (a == 9 && b == 11) || (a == 10 && b == 11)
  | _ => false

def stripForeignPair30 (a b : ℕ) : Bool := a < 6 && 6 ≤ b && b < 12

def stripLegalSwap30 (layout : Fin 4) (a b p : ℕ) : Bool :=
  p < 9 && ((stripLowPair30 layout a b && 3 ≤ p && p ≤ 5) ||
    stripHighPair30 layout a b || stripForeignPair30 a b)

def stripSwapReward30 (layout : Fin 4) (a b p : ℕ) : ℕ :=
  if p = 4 ∧ stripLowPair30 layout a b = true then 1 else 0

/-- Packed ten-position strip state: ten base-twelve symbols and a
base-eleven count of incoming labels. -/
def stripWord30 (code : ℕ) : ℕ := code / 11
def stripPhase30 (code : ℕ) : ℕ := code % 11
def stripDigit30 (code p : ℕ) : ℕ := (stripWord30 code / 12 ^ p) % 12

/-- All possible predecessors: nine internal swaps and one boundary
replacement. Rewards count low-rank same-color halvings. -/
def stripPredecessor30 (layout : Fin 4) (code op : ℕ) : Option (ℕ × ℕ) :=
  let word := stripWord30 code
  let k := stripPhase30 code
  if op < 9 then
    let b := (word / 12 ^ op) % 12
    let a := (word / 12 ^ (op + 1)) % 12
    if stripLegalSwap30 layout a b op then
      let old := word - (b * 12 ^ op + a * 12 ^ (op + 1)) +
        a * 12 ^ op + b * 12 ^ (op + 1)
      some (11 * old + k, stripSwapReward30 layout a b op)
    else none
  else if op = 9 ∧ 0 < k then
    let oldK := k - 1
    let incoming := if oldK < 5 then 6 + oldK else 11
    let outgoing := if oldK < 5 then 5 else 9 - oldK
    if (word / 12 ^ 9) % 12 = incoming then
      some (11 * (word % 12 ^ 9 + outgoing * 12 ^ 9) + oldK, 0)
    else none
  else none

/-- A finite path of strip transitions, carrying its total low-rank reward. -/
inductive StripPath30 (layout : Fin 4) : ℕ → ℕ → ℕ → Prop
  | refl (code : ℕ) : StripPath30 layout code code 0
  | step {before after finish reward rest : ℕ} (op : Fin 10)
      (transition : stripPredecessor30 layout after op.val = some (before, reward))
      (tail : StripPath30 layout after finish rest) :
      StripPath30 layout before finish (reward + rest)

/-- State, potential, and ten predecessor indices share one natural.
The potential is its lowest three bits. Zero predecessor indices mean
that no legal predecessor exists at that operation. -/
def stripNodeCode30 (node : ℕ) : ℕ := node % 2^44 / 8
def stripNodeValue30 (node : ℕ) : ℕ := node % 8
def stripNodeLink30 (node op : ℕ) : ℕ := node / (2^44 * (2^17)^op) % 2^17

structure StripCertificate30 where
  size : ℕ
  node : ℕ → ℕ

def stripNodeAt30 (cert : StripCertificate30) (i : ℕ) : ℕ := cert.node i

def stripEdgeCheck30 (layout : Fin 4) (cert : StripCertificate30) (node op : ℕ) : Bool :=
  match stripPredecessor30 layout (stripNodeCode30 node) op with
  | none => true
  | some (before, reward) =>
    let link := stripNodeLink30 node op
    let pred := stripNodeAt30 cert (link - 1)
    decide (0 < link) && decide (link - 1 < cert.size) &&
      decide (stripNodeCode30 pred = before) &&
      decide (stripNodeValue30 node + reward ≤ stripNodeValue30 pred)

def stripCertificateCheck30 (layout : Fin 4) (cert : StripCertificate30) : Bool :=
  (List.range cert.size).all (fun i => (List.range 10).all (fun op => stripEdgeCheck30 layout cert (cert.node i) op))

private theorem strip_check_predecessor30 (layout : Fin 4) (cert : StripCertificate30)
    (checked : stripCertificateCheck30 layout cert = true) (i : Fin cert.size)
    (op : Fin 10) (before reward : ℕ)
    (transition : stripPredecessor30 layout (stripNodeCode30 (cert.node i.val)) op.val = some (before, reward)) :
    ∃ j : Fin cert.size, stripNodeCode30 (cert.node j.val) = before ∧
      stripNodeValue30 (cert.node i.val) + reward ≤ stripNodeValue30 (cert.node j.val) := by
  have all := (List.all_eq_true.mp checked) i.val (List.mem_range.mpr i.isLt)
  have edge := (List.all_eq_true.mp all) op.val (List.mem_range.mpr op.isLt)
  unfold stripEdgeCheck30 at edge
  rw [transition] at edge
  simp only [Bool.and_eq_true, decide_eq_true_eq] at edge
  rcases edge with ⟨⟨⟨positive, inside⟩, code⟩, bound⟩
  refine ⟨⟨stripNodeLink30 (cert.node i.val) op.val - 1, inside⟩, ?_, ?_⟩
  · simpa [stripNodeAt30, inside] using code
  · simpa [stripNodeAt30, inside] using bound

/-- Every path ending at a certified state has reward at most seven.
This theorem checks the finite certificate through ordinary kernel reduction. -/
theorem strip_certificate_bounds_path30 (layout : Fin 4) (cert : StripCertificate30)
    (checked : stripCertificateCheck30 layout cert = true)
    (last : Fin cert.size) (finish : ℕ) (lastCode : stripNodeCode30 (cert.node last.val) = finish)
    (start reward : ℕ) (path : StripPath30 layout start finish reward) : reward ≤ 7 := by
  have lift : ∀ {s e n : ℕ}, StripPath30 layout s e n →
      ∀ last : Fin cert.size, stripNodeCode30 (cert.node last.val) = e →
        ∃ first : Fin cert.size, stripNodeCode30 (cert.node first.val) = s ∧
          n + stripNodeValue30 (cert.node last.val) ≤ stripNodeValue30 (cert.node first.val) := by
    intro s e n h
    induction h with
    | refl code =>
      intro last eq
      exact ⟨last, eq, by omega⟩
    | @step before after finish reward rest op transition tail ih =>
      intro last eq
      obtain ⟨next, nextCode, nextBound⟩ := ih last eq
      have trans' : stripPredecessor30 layout (stripNodeCode30 (cert.node next.val)) op.val = some (before, reward) := by
        rw [nextCode]
        exact transition
      obtain ⟨first, firstCode, firstBound⟩ := strip_check_predecessor30 layout cert checked next op before reward trans'
      exact ⟨first, firstCode, by omega⟩
  obtain ⟨first, firstCode, bound⟩ := lift path last lastCode
  have cap : stripNodeValue30 (cert.node first.val) < 8 := Nat.mod_lt _ (by decide)
  omega

/-- A bounded piece of the same certificate check, used to keep kernel
normalization memory bounded. -/
def stripCertificateChunkCheck30 (layout : Fin 4) (cert : StripCertificate30) (start : ℕ) : Bool :=
  (List.range 256).all fun off =>
    if start + off < cert.size then
      (List.range 10).all fun op => stripEdgeCheck30 layout cert (cert.node (start + off)) op
    else true

theorem strip_certificate_chunks_cover30 (layout : Fin 4) (cert : StripCertificate30) (blocks : ℕ)
    (cover : cert.size ≤ blocks * 256)
    (checked : ∀ b : Fin blocks, stripCertificateChunkCheck30 layout cert (b.val * 256) = true) :
    stripCertificateCheck30 layout cert = true := by
  apply List.all_eq_true.mpr
  intro i member
  have hi : i < cert.size := List.mem_range.mp member
  let b : Fin blocks := ⟨i / 256, by omega⟩
  have h := checked b
  have atOffset := (List.all_eq_true.mp h) (i % 256) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have eq : b.val * 256 + i % 256 = i := by dsimp only [b]; omega
  rw [eq, ite_eq_left hi] at atOffset
  exact atOffset

end HalvingLines
