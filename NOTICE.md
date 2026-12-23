# Sources and attribution

Adam Henriksson, [An Explicit Improvement on the Graybill–Deal Estimator for All Sample Sizes](https://zenodo.org/records/24232282), 14 November 2026. [DOI 10.5281/zenodo.24232282](https://doi.org/10.5281/zenodo.24232282). The paper and the original contributions are available under [CC BY 4.0](LICENSE).

The [preprint](paper.pdf) is a byte-for-byte copy of the deposited PDF. The proof sources are adapted from [Graybill_Deal_Lean_Complete_v2.zip](https://zenodo.org/records/24232282/files/Graybill_Deal_Lean_Complete_v2.zip?download=1). The [inventory](graybill-deal/provenance/sources.tsv) records the source path and SHA-256 digest before and after the port. Paths in the archive are relative to its Lean project root.

| Deposit | SHA-256 |
| --- | --- |
| Graybill_Deal_preprint_v2.pdf | `081ca2ef085010d92961b915f0d9d6287a9a6546f2617d1845954808799df19b` |
| Graybill_Deal_Lean_Complete_v2.zip | `927868f31b7948c35e507115ca9087b97e63ee1c85ee68e64f5fa00bc2334e11` |

## Changes

The original toolchain was Lean 4.28.0. The port uses Lean 4.35.0 with explicit module headers and public imports. The port adapts the normal-law, derivative, product-measure and integration lemmas. The two branches of improvedEstimator remain explicit. The comparison namespace restates the definitions and applies the original theorems by definitional equality.

The comparison files, metadata, source inventory and checks accompany this edition. The acknowledgements in the preprint describe the original use of AI. The [automation record](graybill-deal/formalization.yaml) distinguishes that work from the preparation of this repository.
