# Sources and attribution

Adam Henriksson, [Feedback Increases the Capacity of a FIFO Queue Unless Service Is Memoryless up to a Shift](https://zenodo.org/records/24238217), 15 November 2026. [DOI 10.5281/zenodo.24238217](https://doi.org/10.5281/zenodo.24238217). The paper and the original contributions are available under [CC BY 4.0](LICENSE).

The [preprint](paper.pdf) is a byte-for-byte copy of the deposited PDF. The proof sources are adapted from [fifo-feedback-lean-2.zip](https://zenodo.org/records/24238217/files/fifo-feedback-lean-2.zip?download=1). The [inventory](fifo-feedback/provenance/sources.tsv) records the source path and SHA-256 digest before and after the port. Paths in the archive are relative to its Lean project root.

| Deposit | SHA-256 |
| --- | --- |
| fifo_feedback_classification_preprint-2.pdf | `cf38b77108b640a4d640477b37dc53986b1b3f031a21e2d3c9fdfacbf77c5dc3` |
| fifo-feedback-lean-2.zip | `56daed45c83b9b634da6522c948520533f9b8f2a1ab22f8eff6d7ac79bab048b` |

## Changes

The original toolchain was Lean 4.33.1. The port uses Lean 4.35.0 with explicit module headers and public imports. The finite uniform message law is written explicitly as a probability mass function. The pushforward lemma uses the current probability measure interface. The statement file keeps the auxiliary matchers for continuous blocks separate from those of the encoder, as in the proof modules.

The comparison files, metadata, source inventory and checks accompany this edition. The acknowledgements in the preprint describe the original use of AI. The [automation record](fifo-feedback/formalization.yaml) distinguishes that work from the preparation of this repository.
