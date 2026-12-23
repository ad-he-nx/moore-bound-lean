# Sources and attribution

Adam Henriksson, [Enumeration of nilpotent loops of order 24](https://zenodo.org/records/24269404), 16 November 2026. [DOI 10.5281/zenodo.24269404](https://doi.org/10.5281/zenodo.24269404). The paper and the original contributions are available under [CC BY 4.0](LICENSE).

The [preprint](paper.pdf) is a byte-for-byte copy of the deposited PDF. The proof sources are adapted from [nilpotent-loops-order-24-lean.zip](https://zenodo.org/records/24269404/files/nilpotent-loops-order-24-lean.zip?download=1). The [inventory](nilpotent-loops/provenance/sources.tsv) records the source path and SHA-256 digest before and after the port. Paths in the archive are relative to its Lean project root.

| Deposit | SHA-256 |
| --- | --- |
| nilpotent-loops-order-24-2.pdf | `beaef7ef84fb6b7b8a22850debe4177df77553b858b44ac1a5ff98eacda88a14` |
| nilpotent-loops-order-24-lean.zip | `9f3f5cfbc034b9337d4ee157e974482492c8c2cd244763738eff3cb2b5fc67b3` |

## Changes

The original toolchain was Lean 4.35.0. The port uses Lean 4.35.0 with explicit module headers and public imports. The target imports RoundSix and its dependency closure. Auxiliary native evaluations occur in the library. The selected proof uses separate kernel certificates for the numerical steps. The audit checks the transitive dependencies of order24.

The comparison files, metadata, source inventory and checks accompany this edition. The acknowledgements in the preprint describe the original use of AI. The [automation record](nilpotent-loops/formalization.yaml) distinguishes that work from the preparation of this repository.
