# Feedback Increases the Capacity of a FIFO Queue Unless Service Is Memoryless up to a Shift

Adam Henriksson

[Preprint](paper.pdf) · [Statements](fifo-feedback/Challenge.lean) · [Proofs](fifo-feedback/Solution.lean) · [Formalization metadata](fifo-feedback/formalization.yaml)

Consider an initially empty FIFO queue with independent, identically distributed service times of positive finite mean. In continuous time, for service laws of finite differential entropy, full departure feedback leaves capacity unchanged exactly for shifted exponential laws. A singular component or differential entropy of minus infinity gives infinite capacity in both models. In slots, the equality cases are deterministic and shifted geometric service. These conclusions hold at every interior packet rate and after optimization.

The encoder observes the exact departure times of earlier packets in the full-feedback model. Without feedback its input cannot depend on those departures. Continuous arrivals are nondecreasing. In slots the arrivals are strictly increasing and the service times are positive integers. The unit of information is the nat.

For finite entropy, equality forces a schedule without feedback whose departure gaps have the optimal independent law. Recovering the schedule from that law and shifting past the first departure determines the possible service distributions. The optimized statements use expected completion-time budgets.

## Formal results

The declarations are in the namespace `FifoFeedback`.

| Declaration | Statement |
| --- | --- |
| [`slottedFixedRateClassification`](fifo-feedback/FifoFeedback/Classification.lean) | Theorem 1.1, slotted service at a fixed interior rate |
| [`slottedOptimizedClassification`](fifo-feedback/FifoFeedback/Classification.lean) | Theorem 1.1, optimized slotted capacity |
| [`continuousFixedRateClassification`](fifo-feedback/FifoFeedback/ContinuousClassification.lean) | Theorem 1.1, continuous service at a fixed interior rate |
| [`continuousOptimizedClassification`](fifo-feedback/FifoFeedback/ContinuousClassification.lean) | Theorem 1.1, optimized continuous capacity |

The comparison covers the four cases of Theorem 1.1. The weak-feedback variants and the separate appendix estimates are outside its scope.

## Reading the proof

The [converse](fifo-feedback/FifoFeedback/Converse.lean) bounds the achievable rate. The [invariant schedule](fifo-feedback/FifoFeedback/InvariantSchedule.lean) and [continuous entropy argument](fifo-feedback/FifoFeedback/ContinuousEntropyRigidity.lean) enter the characterization of equality. The statements distinguish a fixed arrival rate from optimization over rates.

## Verification

The development uses Lean 4.35.0 and [Mathlib at the pinned revision](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679). With Elan, Git and Python 3.11 or later installed, run the following commands from the repository root.

```sh
cd fifo-feedback
python3 scripts/check.py
lake exe cache get
lake build Challenge Solution
python3 scripts/audit.py
```

[Challenge.lean](fifo-feedback/Challenge.lean) imports only Mathlib. Each `sorry` marks a statement for Comparator. [Solution.lean](fifo-feedback/Solution.lean) imports the proofs independently. The [axiom audit](fifo-feedback/scripts/audit.py) checks every selected declaration against `propext`, `Classical.choice` and `Quot.sound`.

From the same directory on Linux with Bubblewrap available, run `bash scripts/verify-comparator.sh` for a local comparison. The [GitHub workflow](.github/workflows/preflight.yml) calls Palomar’s full preflight for the selected commit. [Comparator configuration](fifo-feedback/comparator.json) · [Sources and attribution](NOTICE.md)

#### Preprint versions

[First preprint · 10 November 2026](https://zenodo.org/records/24095574) · [Revised preprint · 15 November 2026](https://zenodo.org/records/24238217)
