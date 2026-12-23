# Sources and attribution

Adam Henriksson, [A Counterexample to the Halving-Line Conjecture for Straight-Line Crossing Minimizers](https://zenodo.org/records/24151619), 12 November 2026. [DOI 10.5281/zenodo.24151619](https://doi.org/10.5281/zenodo.24151619). The paper and the original contributions are available under [CC BY 4.0](LICENSE).

The [preprint](paper.pdf) is a byte-for-byte copy of the deposited PDF. The proof sources are adapted from [halving_lines_lean_v2.zip](https://zenodo.org/records/24151619/files/halving_lines_lean_v2.zip?download=1). The [inventory](halving-lines/provenance/sources.tsv) records the source path and SHA-256 digest before and after the port. Paths in the archive are relative to its Lean project root.

| Deposit | SHA-256 |
| --- | --- |
| halving_lines_v2.pdf | `8ca5cf3a2e3b6ae4ad8b3f5b1f893bfbc7bd2af3cc765aa83511b37aa1700b0f` |
| halving_lines_lean_v2.zip | `7bd06e45ab25eba3525481b9deebce4206d234a7a52c96c391c24c13e54200a8` |

## Changes

The original toolchain was Lean 4.34.1. The port uses Lean 4.35.0 with explicit module headers and public imports. The two coordinate tables, four strip certificates and their kernel checks are included. The proof modules expose the definitions needed by the sweep and rank arguments.

The comparison files, metadata, source inventory and checks accompany this edition. The acknowledgements in the preprint describe the original use of AI. The [automation record](halving-lines/formalization.yaml) distinguishes that work from the preparation of this repository.
