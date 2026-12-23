# On the Existence of Countable Universal Graphs

Adam Henriksson

[Preprint](paper.pdf) · [Statements](Challenge.lean) · [Proofs](Solution.lean) · [Formalization metadata](formalization.yaml)

Fix a finite family of finite forbidden subgraphs. A criterion in terms of finite diagrams determines whether a countable graph avoiding these subgraphs contains every countable graph in the class as an induced subgraph. If countably many hosts suffice, the least number is the supremum of the finite packing sizes of pairwise incompatible graphs. Otherwise continuum many hosts are necessary and sufficient. The single-host problem is Π¹₁-complete even under simultaneous connectivity, radius and clique restrictions.

Forbidden copies preserve edges. Embeddings into a host must also preserve nonedges. A finite diagram records a finite graph together with an ordered list of distinct labels. Two diagrams are incompatible if no common extension identifies the corresponding labels and preserves both as induced subgraphs.

The single-host criterion requires the empty graph to be allowed, joint embedding for unlabelled diagrams, and the absence of a binary tree of extensions whose two children are incompatible over their labels. The last condition alone distinguishes the countably covered case from the continuum case. In the complexity result every forbidden graph is connected, has an edge, has radius at most three and diameter at most six, and contains a clique of a prescribed order.

## Formal results

The finite-diagram and threshold results use `FiniteDiagrams`. The matrix formulation and decision problem use `UP0533`. The proofs of [completeness](UP0533/Completeness.lean) and [undecidability](UP0533/Reduction.lean) use the CFree instance. The two results in `UP0533.Matrix` specify the code for each finite graph by its order and its adjacency matrix in row order. [Solution.lean](Solution.lean) checks both encoding and decoding.

| Declaration | Statement |
| --- | --- |
| [`FiniteDiagrams.universal_iff`](FiniteDiagrams.lean) | Theorem 1, single-host criterion |
| [`FiniteDiagrams.theorem5`](FiniteDiagrams.lean) | Theorem 5, optimal hosts indexed by maximal ideals |
| [`FiniteDiagrams.continuum_case`](FiniteDiagrams.lean) | Theorem 5, continuum case |
| [`FiniteDiagrams.Thresholds.threshold`](Thresholds.lean) | Theorem 9, at most n hosts |
| [`FiniteDiagrams.Thresholds.finite_exact`](Thresholds.lean) | Theorem 9, exact finite size |
| [`FiniteDiagrams.Thresholds.infinite_exact`](Thresholds.lean) | Theorem 9, countably infinite optimum |
| [`UP0533.criterion_iff`](UP0533/Translation.lean) | Theorem 1, Boolean adjacency matrices |
| [`UP0533.Matrix.pi11_complete`](Solution.lean) | Theorem 11A, completeness and uniform reduction |
| [`UP0533.Matrix.undecidable_restricted`](Solution.lean) | Theorem 11A, restricted undecidability |

The comparison covers Theorems 1, 5, 9 and 11A. It excludes the selector results and the further constructions in Sections 4–6.

## Reading the proof

[Finite diagrams](FiniteDiagrams.lean) gives the criterion and the size of an optimal family. [Thresholds](Thresholds.lean) treats finite and countably infinite families separately. The [translation](UP0533/Translation.lean) connects this formulation to adjacency matrices. The complexity proof uses [Qiyuan Gu’s work](https://doi.org/10.5281/zenodo.25230309) and the [CFree library](CFree).

## Verification

The development uses Lean 4.35.0 and [Mathlib at the pinned revision](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679). With Elan, Git and Python 3.11 or later installed, run the following commands from the repository root.

```sh
python3 scripts/check.py
lake exe cache get
lake build Challenge Solution
python3 scripts/audit.py
```

[Challenge.lean](Challenge.lean) imports only Mathlib. Each `sorry` marks a statement for Comparator. [Solution.lean](Solution.lean) imports the proofs independently. The [axiom audit](scripts/audit.py) checks every selected declaration against `propext`, `Classical.choice` and `Quot.sound`.

On Linux with Bubblewrap available, run `bash scripts/verify-comparator.sh` for a local comparison. The [GitHub workflow](.github/workflows/preflight.yml) calls Palomar’s full preflight for the selected commit. [Comparator configuration](comparator.json) · [Sources and attribution](NOTICE.md)

#### Preprint versions

[First preprint · 11 December 2026](https://zenodo.org/records/25098781) · [Finite diagrams and Lean sources · 12 December 2026](https://zenodo.org/records/25132678) · [Revised preprint · 18 December 2026](https://zenodo.org/records/25368537)
