# A finite verification of Pollock’s conjecture on octahedral numbers

Adam Henriksson

[Preprint](paper.pdf) · [Statements](pollock-octahedral/Challenge.lean) · [Proofs](pollock-octahedral/Solution.lean) · [Formalization metadata](pollock-octahedral/formalization.yaml)

Every integer from 0 through 93,209,219,297,258,917,314,350,907,124 is a sum of seven octahedral numbers with zero allowed. Requiring all seven terms to be positive leaves exactly 85 exceptions among the positive integers in this range, the largest being 250. The proof extends a certified interval of sums of four positive terms from 70,000,000 through 2,999,999,999.

The octahedral numbers are $O(j)=(2j^3+j)/3$ for $j=0,1,\ldots$. Since $O(0)=0$, a sum of seven terms with zero allowed is equivalent to a sum of at most seven positive terms.

The calculation uses Chen Yanxi’s bitset and interval lemmas. Each of 498 blocks certifies representations by four positive terms. Three applications of the interval extension lemma then give the seven-term bound. The formal statement includes the complete list of 85 exceptions.

## Formal results

The declarations are in the namespace `Pollock.PositiveDraft`.

| Declaration | Statement |
| --- | --- |
| [`Tiles.Checked.four`](pollock-octahedral/PollockPositive.lean) | Theorem 1, four positive terms from 70,000,000 to 2,999,999,999 |
| [`Tiles.Checked.positive`](pollock-octahedral/PollockPositive.lean) | Theorem 1, seven positive terms from 251 to the upper endpoint |
| [`Tiles.Checked.nonnegative`](pollock-octahedral/PollockPositive.lean) | Theorem 1, seven nonnegative terms including zero |
| [`Tiles.Checked.classified`](pollock-octahedral/PollockPositive.lean) | Theorem 1, exact positive exceptions through the upper endpoint |
| [`exceptions_card`](pollock-octahedral/PreprintProofs/Positive/Finite.lean) | Theorem 1, cardinality of the exception set |

The finite bound is unconditional. Theorem 2 treats larger integers under additional hypotheses and lies outside this comparison.

## Reading the proof

The [tile data](pollock-octahedral/PollockTiles.lean) feed into the [first group of blocks](pollock-octahedral/PollockFirst.lean) and the [remaining blocks](pollock-octahedral/PollockPositive.lean). The [finite argument](pollock-octahedral/PreprintProofs/Positive/Finite.lean) passes from the four-term interval to the seven-term conclusions. Verifying the bitsets accounts for most of the computation.

## Verification

The development uses Lean 4.35.0 and [Mathlib at the pinned revision](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679). With Elan, Git and Python 3.11 or later installed, run the following commands from the repository root.

```sh
cd pollock-octahedral
python3 scripts/check.py
lake exe cache get
lake build Challenge Solution
python3 scripts/audit.py
```

[Challenge.lean](pollock-octahedral/Challenge.lean) imports only Mathlib. Each `sorry` marks a statement for Comparator. [Solution.lean](pollock-octahedral/Solution.lean) imports the proofs independently. The [axiom audit](pollock-octahedral/scripts/audit.py) checks every selected declaration against `propext`, `Classical.choice` and `Quot.sound`.

From the same directory on Linux with Bubblewrap available, run `bash scripts/verify-comparator.sh` for a local comparison. The [GitHub workflow](.github/workflows/preflight.yml) calls Palomar’s full preflight for the selected commit. [Comparator configuration](pollock-octahedral/comparator.json) · [Sources and attribution](NOTICE.md)

#### Preprint versions

[First preprint · 16 December 2026](https://zenodo.org/records/25296850) · [Revised preprint · 21 December 2026](https://zenodo.org/records/25505898)
