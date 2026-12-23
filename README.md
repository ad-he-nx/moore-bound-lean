# A Counterexample to the Halving-Line Conjecture for Straight-Line Crossing Minimizers

Adam Henriksson

[Preprint](paper.pdf) · [Statements](halving-lines/Challenge.lean) · [Proofs](halving-lines/Solution.lean) · [Formalization metadata](halving-lines/formalization.yaml)

For 30 points in the plane in general position, the minimum rectilinear crossing count is 9,726. Every configuration attaining this minimum has exactly 69 halving lines. A second configuration with integer coordinates has 70 halving lines. Consequently no set of 30 points simultaneously minimizes crossings and maximizes halving lines. The maximum number of halving lines lies between 70 and 72.

A halving line through two of the points leaves 14 points on each side. The two configurations in Appendix A separate the optimization problems.

| Configuration | Crossings | Halving lines |
| --- | ---: | ---: |
| P | 9,726 | 69 |
| Q | 9,865 | 70 |

The coordinates in the statement are integers, interpreted in the real plane. The lower bound applies to arbitrary real configurations in general position. The proof uses the structure of crossing minimizers studied by Cetina, Hernández-Vélez, Leaños and Villalobos. A projection sweep reduces the last counting argument to four finite certificates.

## Formal results

The declarations are in the namespace `HalvingLines`.

| Declaration | Statement |
| --- | --- |
| [`no_simultaneous_optimizer30`](halving-lines/HalvingLinesMain.lean) | Theorem 1, incompatibility of the two extrema |
| [`crossing_minimizer_halving_eq_69`](halving-lines/HalvingLinesMain.lean) | Theorem 1, 69 halving lines for every minimizer |
| [`halving_bounds30`](halving-lines/HalvingLinesMain.lean) | Bounds of 70 and 72 on the maximum |
| [`crossing_lower_bound_9726`](halving-lines/HalvingLinesRound4Complete.lean) | Lower bound of 9,726 crossings |
| [`witnessP_generalPosition`](halving-lines/HalvingLinesRound1.lean) | Appendix A, P, general position |
| [`witnessP_crossingCount`](halving-lines/HalvingLinesRound2.lean) | Appendix A, P, crossing count |
| [`witnessP_halvingCount`](halving-lines/HalvingLinesRound2.lean) | Appendix A, P, halving count |
| [`witnessQ_generalPosition`](halving-lines/HalvingLinesRound1.lean) | Appendix A, Q, general position |
| [`witnessQ_crossingCount`](halving-lines/HalvingLinesRound2.lean) | Appendix A, Q, crossing count |
| [`witnessQ_halvingCount`](halving-lines/HalvingLinesRound2.lean) | Appendix A, Q, halving count |

The bounds leave open whether the maximum number of halving lines is 70, 71 or 72.

## Reading the proof

The [projection sweep](halving-lines/HalvingLinesRound3Sweep.lean) translates the geometry into a sequence of swaps. The [rank estimates](halving-lines/HalvingLinesRound4Ranks.lean) and the [strip model](halving-lines/HalvingLinesStripModel.lean) bound the contributions of different types of swaps. The [strip total](halving-lines/HalvingLinesStripTotal.lean) combines the bounds. Replaying all four certificates can take substantially longer than checking the coordinate tables.

## Verification

The development uses Lean 4.35.0 and [Mathlib at the pinned revision](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679). With Elan, Git and Python 3.11 or later installed, run the following commands from the repository root.

```sh
cd halving-lines
python3 scripts/check.py
lake exe cache get
lake build Challenge Solution
python3 scripts/audit.py
```

[Challenge.lean](halving-lines/Challenge.lean) imports only Mathlib. Each `sorry` marks a statement for Comparator. [Solution.lean](halving-lines/Solution.lean) imports the proofs independently. The [axiom audit](halving-lines/scripts/audit.py) checks every selected declaration against `propext`, `Classical.choice` and `Quot.sound`.

From the same directory on Linux with Bubblewrap available, run `bash scripts/verify-comparator.sh` for a local comparison. The [GitHub workflow](.github/workflows/preflight.yml) calls Palomar’s full preflight for the selected commit. [Comparator configuration](halving-lines/comparator.json) · [Sources and attribution](NOTICE.md)

#### Preprint versions

[First preprint · 10 November 2026](https://zenodo.org/records/24097715) · [Revised preprint · 12 November 2026](https://zenodo.org/records/24151619)
