module

public import UP0533

/-! # Countable universal graphs and the size of universal families

The two complexity statements exhibit the graph coding used by the
reduction. Its encoder and decoder are specified by the adjacency matrix. -/

@[expose] public section

namespace UP0533

open SimpleGraph CFree FiniteDiagrams

namespace Matrix

/-- The code is the order followed by the flattened Boolean adjacency matrix.
Decoding is specified on all natural numbers, including invalid codes. -/
def MatrixCode (c : Primcodable CFree.FinGraph) : Prop :=
  (∀ G, c.toEncodable.encode G = Encodable.encode G.toRaw) ∧
  ∀ n, (c.toEncodable.decode n).map CFree.FinGraph.toRaw =
    (Encodable.decode n : Option {p : ℕ × List Bool // CFree.FinGraph.validRaw p = true}).map Subtype.val

def Index [Primcodable CFree.FinGraph] (n : ℕ) : Prop :=
  ∃ C : Family, Encodable.decode n = some C ∧ Passes C

private theorem matrixCode_spec : MatrixCode (inferInstance : Primcodable CFree.FinGraph) := by
  refine ⟨fun _ => rfl, fun n => ?_⟩
  let R := {p : ℕ × List Bool // CFree.FinGraph.validRaw p = true}
  let e := CFree.FinGraph.rawEquiv
  change (@Encodable.decode _ (Encodable.ofEquiv R e) n).map CFree.FinGraph.toRaw =
    (Encodable.decode n : Option R).map Subtype.val
  rw [Encodable.decode_ofEquiv]
  cases (Encodable.decode n : Option R) with
  | none => rfl
  | some p =>
    exact congrArg (fun x : R => some x.val) (e.apply_symm_apply p)

theorem pi11_complete (s : ℕ) :
    ∃ c : Primcodable CFree.FinGraph, MatrixCode c ∧
      (letI := c
       IsPi11 Index ∧
       ∀ A : ℕ → Prop, IsPi11 A →
         ∃ f : ℕ → Family, Primrec f ∧ (∀ n, Promise s (f n)) ∧
           (∀ n, A n ↔ Index (Encodable.encode (f n))) ∧
           (∀ n, ¬ A n ↔ NeedsContinuum (f n)) ∧
           ManyOneReducible A Index) :=
  ⟨inferInstance, matrixCode_spec, UP0533.pi11_complete s⟩

theorem undecidable_restricted (s : ℕ) :
    ∃ c : Primcodable CFree.FinGraph, MatrixCode c ∧
      (letI := c
       ¬ ∃ d : Family → Bool, Computable d ∧
         ∀ C, Promise s C → (d C = true ↔ HasStrongUniversal C)) :=
  ⟨inferInstance, matrixCode_spec, UP0533.undecidable_restricted s⟩

end Matrix
end UP0533

#print axioms FiniteDiagrams.universal_iff
#print axioms FiniteDiagrams.theorem5
#print axioms FiniteDiagrams.continuum_case
#print axioms FiniteDiagrams.Thresholds.threshold
#print axioms FiniteDiagrams.Thresholds.finite_exact
#print axioms FiniteDiagrams.Thresholds.infinite_exact
#print axioms UP0533.criterion_iff
#print axioms UP0533.Matrix.pi11_complete
#print axioms UP0533.Matrix.undecidable_restricted
