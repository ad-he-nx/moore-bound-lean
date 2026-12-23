# An Explicit Improvement on the Graybill–Deal Estimator for All Sample Sizes

Adam Henriksson

[Preprint](paper.pdf) · [Statements](graybill-deal/Challenge.lean) · [Proofs](graybill-deal/Solution.lean) · [Formalization metadata](graybill-deal/formalization.yaml)

For two independent normal samples with a common mean and unknown positive variances, an explicit unbiased estimator has strictly smaller squared-error risk than the Graybill–Deal estimator at every parameter value. The construction works for every pair of sample sizes at least two. The estimator is a convex combination of the sample means with a weight that also depends on their squared difference.

Write $X$ and $Y$ for the sample means and put $a=s_X^2/m$ and $b=s_Y^2/n$. The usual Graybill–Deal estimate is $X+(Y-X)a/(a+b)$ when the denominator is positive. The new weight uses the three coordinates $a$, $b$ and $(Y-X)^2$.

The proof first computes the linear and quadratic terms of the risk change. A negative linear term permits a common step size for all variance ratios. The case of a sample of size two requires a separate correction near the endpoints. Both branches of the estimator depend only on the data and the two sample sizes.

## Formal results

The declarations are in the namespace `GraybillPalomar`. The comparison proofs apply the [two results in `GraybillDeal`](graybill-deal/GraybillDeal/Domination.lean) to the definitions displayed in the challenge.

| Declaration | Statement |
| --- | --- |
| [`graybillDeal_inadmissible`](graybill-deal/Solution.lean) | Theorem 1, existence for every design with m,n ≥ 2 |
| [`improvedEstimator_dominates`](graybill-deal/Solution.lean) | Theorem 1, strict domination by the specified estimator |

The comparison takes place in the original normal experiment. Strict improvement holds for every real mean and every pair of positive variances.

## Reading the proof

The [normal model](graybill-deal/GraybillDeal/Model.lean) specifies the experiment and the risk. The [first variation](graybill-deal/GraybillDeal/FirstVariation.lean) leads to [a uniform improvement](graybill-deal/GraybillDeal/UniformDomination.lean) when both sample sizes exceed two. The [endpoint argument](graybill-deal/GraybillDeal/SizeTwoDomination.lean) treats the remaining designs.

## Verification

The development uses Lean 4.35.0 and [Mathlib at the pinned revision](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679). With Elan, Git and Python 3.11 or later installed, run the following commands from the repository root.

```sh
cd graybill-deal
python3 scripts/check.py
lake exe cache get
lake build Challenge Solution
python3 scripts/audit.py
```

[Challenge.lean](graybill-deal/Challenge.lean) imports only Mathlib. Each `sorry` marks a statement for Comparator. [Solution.lean](graybill-deal/Solution.lean) imports the proofs independently. The [axiom audit](graybill-deal/scripts/audit.py) checks every selected declaration against `propext`, `Classical.choice` and `Quot.sound`.

From the same directory on Linux with Bubblewrap available, run `bash scripts/verify-comparator.sh` for a local comparison. The [GitHub workflow](.github/workflows/preflight.yml) calls Palomar’s full preflight for the selected commit. [Comparator configuration](graybill-deal/comparator.json) · [Sources and attribution](NOTICE.md)

#### Preprint versions

[First preprint · 10 November 2026](https://zenodo.org/records/24095762) · [Revised preprint · 14 November 2026](https://zenodo.org/records/24232282)
