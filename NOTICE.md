# Sources and attribution

Adam Henriksson, [Lowering the Moore bound for diameter three by order √d](https://zenodo.org/records/24235473), 15 November 2026. [DOI 10.5281/zenodo.24235473](https://doi.org/10.5281/zenodo.24235473). The paper and the original contributions are available under [CC BY 4.0](LICENSE).

The [preprint](paper.pdf) is a byte-for-byte copy of the deposited PDF. The proof sources are adapted from [moore-lean-complete.zip](https://zenodo.org/records/24235473/files/moore-lean-complete.zip?download=1). The [inventory](moore-bound/provenance/sources.tsv) records the source path and SHA-256 digest before and after the port. Paths in the archive are relative to its Lean project root.

| Deposit | SHA-256 |
| --- | --- |
| moore_preprint-2.pdf | `dafb0a89fc61ad18039691a03806e180b1726a08b2342e9a94c29f989390be52` |
| moore-lean-complete.zip | `14df13a482a6b48c49fc901fed60e1723053165a36ce7e9511b3ab09e775b6fa` |

## Changes

The original toolchain was Lean 4.19.0. The port uses Lean 4.35.0 with explicit module headers and public imports. The port updates graph walks, matrix spectrum imports, the lattice on natural numbers, and real logarithm and order lemmas.

The comparison files, metadata, source inventory and checks accompany this edition. The acknowledgements in the preprint describe the original use of AI. The [automation record](moore-bound/formalization.yaml) distinguishes that work from the preparation of this repository.
