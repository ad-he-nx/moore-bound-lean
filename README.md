# A counterexample to Cook’s conjecture under rigid motions

Adam Henriksson

[Preprint](paper.pdf) · [Statements](cook-borromean/Challenge.lean) · [Proofs](cook-borromean/Solution.lean) · [Formalization metadata](cook-borromean/formalization.yaml)

There exists a tame unknot of positive three-dimensional Lebesgue measure for which every finite family of pairwise disjoint isometric copies is link-homotopic to an unlink. In particular, three such copies cannot form the Borromean rings. For any two prescribed embedded circles there is a nonplanar tame unknot that precludes a Borromean placement with those two companions. The allowed motions include reflections and exclude rescaling.

Cook asked whether the obstruction for three round circles extends to other triples of unknotted curves. Theorem 1 treats congruent copies of one curve. The construction deforms a polygonal unknot in successively smaller regions. For copies that stay disjoint in the limit, the stage homotopies give a link homotopy to round circles in disjoint balls.

Corollary 3 allows the first two curves to be fixed in advance, including a pair of unit circles. The third curve can depend on that pair. The formal obstruction uses a model of three cyclically arranged ellipses, with permutation and reparametrization of components.

## Formal results

The declarations are in the namespace `CookBorromean`.

| Declaration | Statement |
| --- | --- |
| [`theorem1Geometric`](cook-borromean/CookBorromean/Round5.lean) | Theorem 1, finite families of congruent copies |
| [`Borromean.rigid_counterexample`](cook-borromean/CookBorromean/TripleModelObstruction.lean) | Theorem 1, obstruction for the three-ellipse model |
| [`corollary3_prescribed_counterexample`](cook-borromean/CookBorromean/CompanionCounterexample.lean) | Corollary 3, two arbitrary prescribed companions |

The comparison covers Theorem 1 and the prescribed-pair conclusion of Corollary 3. Theorem 2 and the radius-band estimate of Proposition 6 are separate results.

## Reading the proof

The [stage invariant](cook-borromean/CookBorromean/StageInvariant.lean) controls the successive modifications of the curve. The [detour construction](cook-borromean/CookBorromean/DetourAssembly.lean) supplies the local homotopies. The [Borromean model](cook-borromean/CookBorromean/BorromeanModel.lean) specifies the link used in the obstruction.

## Verification

The development uses Lean 4.35.0 and [Mathlib at the pinned revision](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679). With Elan, Git and Python 3.11 or later installed, run the following commands from the repository root.

```sh
cd cook-borromean
python3 scripts/check.py
lake exe cache get
lake build Challenge Solution
python3 scripts/audit.py
```

[Challenge.lean](cook-borromean/Challenge.lean) imports only Mathlib. Each `sorry` marks a statement for Comparator. [Solution.lean](cook-borromean/Solution.lean) imports the proofs independently. The [axiom audit](cook-borromean/scripts/audit.py) checks every selected declaration against `propext`, `Classical.choice` and `Quot.sound`.

From the same directory on Linux with Bubblewrap available, run `bash scripts/verify-comparator.sh` for a local comparison. The [GitHub workflow](.github/workflows/preflight.yml) calls Palomar’s full preflight for the selected commit. [Comparator configuration](cook-borromean/comparator.json) · [Sources and attribution](NOTICE.md)

#### Preprint versions

[First preprint · 10 November 2026](https://zenodo.org/records/24120296) · [Revised preprint · 12 November 2026](https://zenodo.org/records/24175702)
