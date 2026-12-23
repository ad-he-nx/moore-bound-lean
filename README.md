# Lean formalizations

Adam Henriksson

Each project has its own branch, with a preprint, the Lean statements and proofs, and the formalization metadata. The links below point to fixed revisions.

| Project | Statements | Proofs | Comparator |
| --- | --- | --- | --- |
| [Lowering the Moore bound for diameter three by order √d](https://github.com/ad-he-nx/palomar/blob/fa07334822696282285f016b03ac063c1478fd45/README.md) | [Challenge](https://github.com/ad-he-nx/palomar/blob/fa07334822696282285f016b03ac063c1478fd45/moore-bound/Challenge.lean) | [Solution](https://github.com/ad-he-nx/palomar/blob/fa07334822696282285f016b03ac063c1478fd45/moore-bound/Solution.lean) | [`moore-bound/comparator.json`](https://github.com/ad-he-nx/palomar/blob/fa07334822696282285f016b03ac063c1478fd45/moore-bound/comparator.json) |
| [An Explicit Improvement on the Graybill–Deal Estimator for All Sample Sizes](https://github.com/ad-he-nx/palomar/blob/7ee0c959ec2061b345df83ce0b993673899a7de1/README.md) | [Challenge](https://github.com/ad-he-nx/palomar/blob/7ee0c959ec2061b345df83ce0b993673899a7de1/graybill-deal/Challenge.lean) | [Solution](https://github.com/ad-he-nx/palomar/blob/7ee0c959ec2061b345df83ce0b993673899a7de1/graybill-deal/Solution.lean) | [`graybill-deal/comparator.json`](https://github.com/ad-he-nx/palomar/blob/7ee0c959ec2061b345df83ce0b993673899a7de1/graybill-deal/comparator.json) |
| [A counterexample to Cook’s conjecture under rigid motions](https://github.com/ad-he-nx/palomar/blob/3016285bec706f2ebd752f96700874121569d0d3/README.md) | [Challenge](https://github.com/ad-he-nx/palomar/blob/3016285bec706f2ebd752f96700874121569d0d3/cook-borromean/Challenge.lean) | [Solution](https://github.com/ad-he-nx/palomar/blob/3016285bec706f2ebd752f96700874121569d0d3/cook-borromean/Solution.lean) | [`cook-borromean/comparator.json`](https://github.com/ad-he-nx/palomar/blob/3016285bec706f2ebd752f96700874121569d0d3/cook-borromean/comparator.json) |
| [On the Existence of Countable Universal Graphs](https://github.com/ad-he-nx/palomar/blob/289dc7952a75f53c737ddfd10d36897a5a4e36ee/README.md) | [Challenge](https://github.com/ad-he-nx/palomar/blob/289dc7952a75f53c737ddfd10d36897a5a4e36ee/countable-universal-graphs/Challenge.lean) | [Solution](https://github.com/ad-he-nx/palomar/blob/289dc7952a75f53c737ddfd10d36897a5a4e36ee/countable-universal-graphs/Solution.lean) | [`countable-universal-graphs/comparator.json`](https://github.com/ad-he-nx/palomar/blob/289dc7952a75f53c737ddfd10d36897a5a4e36ee/countable-universal-graphs/comparator.json) |
| [A characterisation of word-representable near-triangulations containing K₄](https://github.com/ad-he-nx/palomar/blob/7669e83175e59ea2393383beddf8b1d879bd43f7/README.md) | [Challenge](https://github.com/ad-he-nx/palomar/blob/7669e83175e59ea2393383beddf8b1d879bd43f7/word-representable-near-triangulations/Challenge.lean) | [Solution](https://github.com/ad-he-nx/palomar/blob/7669e83175e59ea2393383beddf8b1d879bd43f7/word-representable-near-triangulations/Solution.lean) | [`word-representable-near-triangulations/comparator.json`](https://github.com/ad-he-nx/palomar/blob/7669e83175e59ea2393383beddf8b1d879bd43f7/word-representable-near-triangulations/comparator.json) |
| [Feedback Increases the Capacity of a FIFO Queue Unless Service Is Memoryless up to a Shift](https://github.com/ad-he-nx/palomar/blob/07f4d11de41898fb409bb7d8aa33d1ebb3396d9d/README.md) | [Challenge](https://github.com/ad-he-nx/palomar/blob/07f4d11de41898fb409bb7d8aa33d1ebb3396d9d/fifo-feedback/Challenge.lean) | [Solution](https://github.com/ad-he-nx/palomar/blob/07f4d11de41898fb409bb7d8aa33d1ebb3396d9d/fifo-feedback/Solution.lean) | [`fifo-feedback/comparator.json`](https://github.com/ad-he-nx/palomar/blob/07f4d11de41898fb409bb7d8aa33d1ebb3396d9d/fifo-feedback/comparator.json) |

## Verification

The projects use Lean 4.35.0. In a checkout of the chosen revision, run the following commands in the directory containing `comparator.json`.

```sh
python3 scripts/check.py
lake exe cache get
lake build Challenge Solution
python3 scripts/audit.py
```

The README for each project gives the precise scope of the comparison, references and links to the preprint versions.
