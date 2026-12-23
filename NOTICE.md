# Sources and attribution

Adam Henriksson, [On the Existence of Countable Universal Graphs](https://zenodo.org/records/25368537), 18 December 2026. [DOI 10.5281/zenodo.25368537](https://doi.org/10.5281/zenodo.25368537). The paper and the original contributions are available under [CC BY 4.0](LICENSE).

The [preprint](paper.pdf) is a byte-for-byte copy of the deposited PDF. The proof sources are adapted from [On-the-Existence-of-Countable-Universal-Graphs-Lean.zip](https://zenodo.org/records/25368537/files/On-the-Existence-of-Countable-Universal-Graphs-Lean.zip?download=1). The [inventory](countable-universal-graphs/provenance/sources.tsv) records the source path and SHA-256 digest before and after the port. Paths in the archive are relative to its Lean project root.

| Deposit | SHA-256 |
| --- | --- |
| On-the-Existence-of-Countable-Universal-Graphs.pdf | `55d4e5df8979f17aacdd72f1f612f337c95aa106671f6566fea0bbed9a081a0a` |
| On-the-Existence-of-Countable-Universal-Graphs-Lean.zip | `ab607b6fd4c3c7710fc25388d687af0e12b40d8e5e74e8445597c3106a3b4030` |

## Changes

The original toolchain was Lean 4.35.0-rc4. The port uses Lean 4.35.0 with explicit module headers and public imports. The proof combines the finite diagrams, threshold arguments and computability reduction on Lean 4.35.0. The archive uses 4.35.0-rc4. The comparison for Theorem 11A exhibits the primitive recursive coding with both the encoding and decoding equations for the order and flattened Boolean adjacency matrix. The witnesses come from the original CFree instance.

The comparison files, metadata, source inventory and checks accompany this edition. The acknowledgements in the preprint describe the original use of AI. The [automation record](countable-universal-graphs/formalization.yaml) distinguishes that work from the preparation of this repository.

## Third-party sources

Qiyuan (Alex) Gu, [CFree](https://github.com/fireflySentinel-experiments/wp-open-math-problem-llm-experiment/tree/f12e980c1fd85628549db6f8c2ff60e0f7a36424/cfree-universality/lean). The 20 CFree modules and parts of five UP0533 files use the Apache-2.0 development identified in [the archived notice](countable-universal-graphs/provenance/CFree-notice.txt). The notice describes the Zenodo release. This port adds module headers, changes visibility and updates Lean syntax and interfaces. These sources retain the [Apache License 2.0](licenses/Apache-2.0.txt).
