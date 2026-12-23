# Enumeration of nilpotent loops of order 24

Adam Henriksson

[Preprint](paper.pdf) · [Statements](nilpotent-loops/Challenge.lean) · [Proofs](nilpotent-loops/Solution.lean) · [Formalization metadata](nilpotent-loops/formalization.yaml)

There are exactly 3,403,607,706,035,071,755,872,769,704,415,660,764,414 isomorphism classes of centrally nilpotent loops of order 24, including groups. The proof counts loops with a specified central involution and removes the mark by an alternating count of flags of central subgroups. The formal count is the cardinality of a quotient of identity-normalized loop laws by isomorphism.

Fix the identity at zero on a set of 24 elements. Multiplication has a two-sided identity, and left and right translations are bijections. The upper central series starts at equality and takes the preimage of the centre of the quotient at each step. Central nilpotence means this series reaches the universal relation.

The calculation uses the cocycle approach of Daly and Vojtěchovský and the affine orbit method of Iftikhar and Nagy. Counting a specified central involution permits a second extension step over order-six quotients. The final flag identity removes the choice of involution without assuming that all involutions in a loop are equivalent.

## Formal results

The declaration `NilpotentLoops.order24` counts isomorphism classes without a distinguished involution.

| Declaration | Statement |
| --- | --- |
| [`NilpotentLoops.order24`](nilpotent-loops/NilpotentLoops/RoundSix.lean) | Theorem 1.1, number of isomorphism classes at order 24 |

The count includes groups. Isomorphic multiplication tables contribute a single class.

## Reading the proof

The [marked count](nilpotent-loops/NilpotentLoops/MarkedInvolutionCensus.lean) is combined with the [pure](nilpotent-loops/NilpotentLoops/PureFlagCensus.lean) and [mixed](nilpotent-loops/NilpotentLoops/MixedFlagCensus.lean) flag counts. [RoundSix](nilpotent-loops/NilpotentLoops/RoundSix.lean) removes the mark and gives the final integer. The audit follows the dependencies of this conclusion. Some auxiliary computations elsewhere in the library use native evaluation.

## Verification

The development uses Lean 4.35.0 and [Mathlib at the pinned revision](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679). With Elan, Git and Python 3.11 or later installed, run the following commands from the repository root.

```sh
cd nilpotent-loops
python3 scripts/check.py
lake exe cache get
lake build Challenge Solution
python3 scripts/audit.py
```

[Challenge.lean](nilpotent-loops/Challenge.lean) imports only Mathlib. Each `sorry` marks a statement for Comparator. [Solution.lean](nilpotent-loops/Solution.lean) imports the proofs independently. The [axiom audit](nilpotent-loops/scripts/audit.py) checks every selected declaration against `propext`, `Classical.choice` and `Quot.sound`.

From the same directory on Linux with Bubblewrap available, run `bash scripts/verify-comparator.sh` for a local comparison. The [GitHub workflow](.github/workflows/preflight.yml) calls Palomar’s full preflight for the selected commit. [Comparator configuration](nilpotent-loops/comparator.json) · [Sources and attribution](NOTICE.md)

#### Preprint versions

[First preprint · 4 November 2026](https://zenodo.org/records/23933677) · [Revised preprint · 16 November 2026](https://zenodo.org/records/24269404)
