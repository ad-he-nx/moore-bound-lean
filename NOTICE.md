# Sources and attribution

Adam Henriksson, [A finite verification of Pollock’s conjecture on octahedral numbers](https://zenodo.org/records/25505898), 21 December 2026. [DOI 10.5281/zenodo.25505898](https://doi.org/10.5281/zenodo.25505898). The paper and the original contributions are available under [CC BY 4.0](LICENSE).

The [preprint](paper.pdf) is a byte-for-byte copy of the deposited PDF. The proof sources are adapted from [Pollock.zip](https://zenodo.org/records/25505898/files/Pollock.zip?download=1). The [inventory](pollock-octahedral/provenance/sources.tsv) records the source path and SHA-256 digest before and after the port. Paths in the archive are relative to its Lean project root.

| Deposit | SHA-256 |
| --- | --- |
| Pollock.pdf | `8e08bc817a2cb6c99b9e3d3b1c33980043eb7e80b7557fb1219c642621487f2c` |
| Pollock.zip | `08ce40c5e29622777436adab9fd7d45be71a3247554f9268df1826195a026c31` |

## Changes

The original toolchain was Lean 4.36.0. The port uses Lean 4.35.0 with explicit module headers and public imports. The original PollockPositive.lean is split into PollockTiles, PollockFirst and PollockPositive. These retain the tiles and all 498 blocks for the finite theorem. Later conditional arguments are available in the linked archive. The bitset elaborator proposes a balanced expression of shifts and bitwise ORs on bounded numerals. This bounds the decimal literal size on export. Lean checks the defining equalities of every tile.

The comparison files, metadata, source inventory and checks accompany this edition. The acknowledgements in the preprint describe the original use of AI. The [automation record](pollock-octahedral/formalization.yaml) distinguishes that work from the preparation of this repository.

## Third-party sources

Chen Yanxi, [Pollock octahedral conjecture, Lean v1.1.0](https://github.com/yxchen-leo/pollock-octahedral-conjecture/tree/v1.1.0/lean). The six files under PreprintProofs/Chen adapt the Apache-2.0 sources. They retain the finite lemmas and use qualified imports. The calculation uses the bitset method and the interval extension lemma. Module headers and visibility have been updated. These sources retain the [Apache License 2.0](licenses/Apache-2.0.txt).
