# Sources and attribution

Adam Henriksson, [A counterexample to Cook’s conjecture under rigid motions](https://zenodo.org/records/24175702), 12 November 2026. [DOI 10.5281/zenodo.24175702](https://doi.org/10.5281/zenodo.24175702). The paper and the original contributions are available under [CC BY 4.0](LICENSE).

The [preprint](paper.pdf) is a byte-for-byte copy of the deposited PDF. The proof sources are adapted from [lean_cook-borromean-v2.zip](https://zenodo.org/records/24175702/files/lean_cook-borromean-v2.zip?download=1). The [inventory](cook-borromean/provenance/sources.tsv) records the source path and SHA-256 digest before and after the port. Paths in the archive are relative to its Lean project root.

| Deposit | SHA-256 |
| --- | --- |
| cook_borromean_preprint_v2.pdf | `7db6f1b1400a28c33af2b12faf2996cc7bb90491964aba0b767d43af4bb77c36` |
| lean_cook-borromean-v2.zip | `fac6d862f7e264e186b96be26d82e84f2bdc415f0f6fe03be089edfba1a72aa2` |

## Changes

The original toolchain was Lean 4.24.0. The port uses Lean 4.35.0 with explicit module headers and public imports. The changes include noncomputable continuous maps, Euclidean coordinates, the extended metric diameter and the smoothness API.

The comparison files, metadata, source inventory and checks accompany this edition. The acknowledgements in the preprint describe the original use of AI. The [automation record](cook-borromean/formalization.yaml) distinguishes that work from the preparation of this repository.
