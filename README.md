# Lean formalizations

Adam Henriksson

Each project has its own branch, with a preprint, the Lean statements and proofs, and the formalization metadata. The links below point to fixed revisions.

| Project | Statements | Proofs |
| --- | --- | --- |
| [Lowering the Moore bound for diameter three by order √d](https://github.com/ad-he-nx/palomar/blob/953a68db6baccaec905e71c2b22ddbc008453e00/README.md) | [Challenge](https://github.com/ad-he-nx/palomar/blob/953a68db6baccaec905e71c2b22ddbc008453e00/Challenge.lean) | [Solution](https://github.com/ad-he-nx/palomar/blob/953a68db6baccaec905e71c2b22ddbc008453e00/Solution.lean) |
| [An Explicit Improvement on the Graybill–Deal Estimator for All Sample Sizes](https://github.com/ad-he-nx/palomar/blob/b1f438eba7b230ff9e2a5c2c081dfc7ef3052a35/README.md) | [Challenge](https://github.com/ad-he-nx/palomar/blob/b1f438eba7b230ff9e2a5c2c081dfc7ef3052a35/Challenge.lean) | [Solution](https://github.com/ad-he-nx/palomar/blob/b1f438eba7b230ff9e2a5c2c081dfc7ef3052a35/Solution.lean) |
| [A counterexample to Cook’s conjecture under rigid motions](https://github.com/ad-he-nx/palomar/blob/b9609d6d61e0c890a52d4b1bf74abd041fd0913a/README.md) | [Challenge](https://github.com/ad-he-nx/palomar/blob/b9609d6d61e0c890a52d4b1bf74abd041fd0913a/Challenge.lean) | [Solution](https://github.com/ad-he-nx/palomar/blob/b9609d6d61e0c890a52d4b1bf74abd041fd0913a/Solution.lean) |
| [On the Existence of Countable Universal Graphs](https://github.com/ad-he-nx/palomar/blob/73a69a06d7c2cd0d39348ea0cc595ef515003912/README.md) | [Challenge](https://github.com/ad-he-nx/palomar/blob/73a69a06d7c2cd0d39348ea0cc595ef515003912/Challenge.lean) | [Solution](https://github.com/ad-he-nx/palomar/blob/73a69a06d7c2cd0d39348ea0cc595ef515003912/Solution.lean) |
| [A characterisation of word-representable near-triangulations containing K₄](https://github.com/ad-he-nx/palomar/blob/400f9e68ce8bf30f736f5208c6ef0368ead9b765/README.md) | [Challenge](https://github.com/ad-he-nx/palomar/blob/400f9e68ce8bf30f736f5208c6ef0368ead9b765/Challenge.lean) | [Solution](https://github.com/ad-he-nx/palomar/blob/400f9e68ce8bf30f736f5208c6ef0368ead9b765/Solution.lean) |
| [Feedback Increases the Capacity of a FIFO Queue Unless Service Is Memoryless up to a Shift](https://github.com/ad-he-nx/palomar/blob/2d806e9a6c3432fc8d10980ab5e9bee2cc3b040b/README.md) | [Challenge](https://github.com/ad-he-nx/palomar/blob/2d806e9a6c3432fc8d10980ab5e9bee2cc3b040b/Challenge.lean) | [Solution](https://github.com/ad-he-nx/palomar/blob/2d806e9a6c3432fc8d10980ab5e9bee2cc3b040b/Solution.lean) |

## Verification

The projects use Lean 4.35.0. In a checkout of the chosen revision, run the following commands.

```sh
python3 scripts/check.py
lake exe cache get
lake build Challenge Solution
python3 scripts/audit.py
```

The README for each project gives the precise scope of the comparison, references and links to the preprint versions.
