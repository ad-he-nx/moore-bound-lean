# Lowering the Moore bound for diameter three by order √d

Adam Henriksson

[Preprint](paper.pdf) · [Statements](moore-bound/Challenge.lean) · [Proofs](moore-bound/Solution.lean) · [Formalization metadata](moore-bound/formalization.yaml)

Let $n(d,3)$ be the largest order of a finite simple graph of maximum degree at most $d$ and diameter at most three. The additive deficit in the Moore bound is unbounded even at this fixed diameter.

Write $M(d,3)=1+d(1+(d-1)+(d-1)^2)$. Theorem 1 gives

$$
\liminf_{d\to\infty}\frac{M(d,3)-n(d,3)}{\sqrt{d-1}}\geq\frac{1}{2\sqrt{2}}.
$$

For every $d \ge 1025$, the deficit $M(d,3)-n(d,3)$ is strictly greater than $\sqrt{d-1}/8$.

The proof counts nonbacktracking walks of length at most three. When the deficit is small, regularity forces the nontrivial adjacency eigenvalues into narrow intervals. The integer $\det(I+2A)$ is odd, so its absolute value is at least one. Bounding the same determinant from above through those eigenvalues gives the lower bound on the deficit.

## Formal results

The declarations are in the namespace `Moore`.

| Declaration | Statement |
| --- | --- |
| [`theorem_one`](moore-bound/Moore/Theorem.lean) | Theorem 1, normalized lower bound and unbounded deficit |
| [`extremal_cutoff_bound`](moore-bound/Moore/Cutoff.lean) | Section 3, explicit bound for the extremal order |
| [`cutoff_bound`](moore-bound/Moore/Cutoff.lean) | Section 3, graph-by-graph cutoff |
| [`eventual_bound`](moore-bound/Moore/Asymptotic.lean) | Section 2, eventual bound for every smaller positive coefficient |

The explicit cutoff holds for each graph of maximum degree at most $d$. The unboundedness statement also takes a supremum over degree and diameter caps.

## Reading the proof

The [walk count](moore-bound/Moore/Counting.lean) and [spectral estimates](moore-bound/Moore/Spectrum.lean) control the nontrivial eigenvalues. The [determinant bound](moore-bound/Moore/DeterminantBound.lean) gives the arithmetic obstruction. The [extremal argument](moore-bound/Moore/Extremal.lean) passes from individual graphs to the maximum feasible order.

## Verification

The development uses Lean 4.35.0 and [Mathlib at the pinned revision](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679). With Elan, Git and Python 3.11 or later installed, run the following commands from the repository root.

```sh
cd moore-bound
python3 scripts/check.py
lake exe cache get
lake build Challenge Solution
python3 scripts/audit.py
```

[Challenge.lean](moore-bound/Challenge.lean) imports only Mathlib. Each `sorry` marks a statement for Comparator. [Solution.lean](moore-bound/Solution.lean) imports the proofs independently. The [axiom audit](moore-bound/scripts/audit.py) checks every selected declaration against `propext`, `Classical.choice` and `Quot.sound`.

From the same directory on Linux with Bubblewrap available, run `bash scripts/verify-comparator.sh` for a local comparison. The [GitHub workflow](.github/workflows/preflight.yml) calls Palomar’s full preflight for the selected commit. [Comparator configuration](moore-bound/comparator.json) · [Sources and attribution](NOTICE.md)

#### Preprint versions

[First preprint · 13 November 2026](https://zenodo.org/records/24190386) · [Revised preprint · 15 November 2026](https://zenodo.org/records/24235473)
