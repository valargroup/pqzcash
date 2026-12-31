# Reading the Hinoki ZK notes

Start with the [model and theorem guide](../PLAN.md) for [#100](https://github.com/zcash/pqzcash/pull/100).
The [prover handoff](../PROVER-REFINEMENT.md) explains what the
[trace checker in #140](https://github.com/zcash/pqzcash/pull/140) establishes.
The [premise ledger](../../TraceRefinement/STATUS.md) tracks what remains
before the model results could apply to the Rust prover.

## Which layout does a note describe?

The [fixed-placement note](fixed-placement.md) describes the five profile
theorems. For the key switch, the proof uses a 59-block floor. The
[recorder](https://github.com/zakura-core/common/pull/1483) uses the 53 blocks
required by the data. Both layouts follow the same rule for copying pads.
Changing the number of occupied blocks changes the opening queries and the
premises of the retry theorem.

The [3,072-pad study](s-3072.md) and the [zero-suffix design](s-trailing-zero.md)
explain the earlier choices that led to this layout. The [profile measurements](key-profiles-3072.md)
give the source revisions and distinguish measured values from calculations.
For the two pinned capture recipes, use the [checked geometry](../../TraceRefinement/STATUS.md#identities-and-geometry).

## How to read the earlier work

The [simulator tutorial](../simulator.typ) motivates the two calls to the opening
on an earlier geometry. The [assembly note](assembly.md) connects the stages,
and the [first-tree note](drop-salts-lean.md) explains the move to unsalted
leaves at level zero. The [review of the game definitions](review15.md) records
the assumptions a reviewer should check when moving to a new implementation.

These are historical design and review records. Branch names, source lines,
measurements and open questions refer to the snapshots each note identifies.
In particular, `fv-zk` was the local development branch. The current PR branch
is `fv-hinoki-zk`, based on `hinoki-refinement`. Earlier numerical examples and
experiments are evidence for their own configurations only. The Lean statements
and the linked ledger define the current scope.
