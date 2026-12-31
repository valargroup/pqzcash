# Hinoki prover refinement handoff

The trace checker covers successful serial runs of the stock Ironwood 2×2 JoinSplit
Recovery prover (`js2`) and key switch authorization prover (`ks-auth`). The
checker and specifications live on `hinoki-refinement` in [pqzcash #140](https://github.com/zcash/pqzcash/pull/140).
[PR #100](https://github.com/zcash/pqzcash/pull/100) adds the [ZK model](PLAN.md) and
its connections to the checker on `fv-hinoki-zk`, based on `hinoki-refinement`.

## What acceptance establishes

For any decoded key and run accepted by `checkCapture`, Lean derives the pinned
key from the supplied compiled sections and expansion and checks the structural
comparison with the assembly record. The supplied slot program, selected advice,
binary inputs and public instance determine a checked witness grid. That same
grid satisfies the checked constraints and supplies the honest prover equations.
The checker reconstructs the commitments, reductions, work and transcript and
checks that the published bytes encode the normalized observation. The public
statement lists each premise and conclusion. [Release theorem](../TraceRefinement/Release.lean)

File loading, native evaluation, recorder fidelity and the reported production
verifier outcome remain trusted. The reader’s guide gives the checker commands
for a concrete capture and the Lean commands for inspecting the general theorem.
[Reproduction and theorem inspection](../TraceRefinement/README.md#reproduce)

## Pinned implementation and model geometry

The recorder is pinned to `04d93c1a0998392818404368bb2aea0975f9e973` on
[common #1483](https://github.com/zakura-core/common/pull/1483), based on
`c30370ef207b6ea90dc28b92373c050d792b5705` on [common #1431](https://github.com/zakura-core/common/pull/1431).
Both profiles use fixed placement. A change to the pin requires checking the
transcript labels, wire format, key identity and measured geometry again.

| Profile | Active words | Occupied blocks of 128 words | Queries by level |
| --- | ---: | ---: | ---: |
| JS2 at the recorder pin | 30,916 | 266 | 32 / 25 |
| Key switch at the recorder pin | 3,692 | 53 | 54 / 32 |
| Key switch in the 59-block model | 3,692 | 59 | 56 / 33 |

Use the measured 53-block placement for key switch captures. The 59-block floor
changes the occupied prefix, live pads and query counts. The completeness and
retry results for that model therefore do not apply to the pinned key. The
per-circuit ledger records the proved placement and packing results and the
remaining model premises. [Geometry and premise ledger](../TraceRefinement/STATUS.md)

## Remaining obligations

* **Compiler and circuit.** Preprocessing starts from a supplied compiled
  relation. Proving the compiler boundary requires validating the lowering
  steps and assignment maps from assembly to those sections. Correspondence to
  Orchard transaction semantics is a further obligation.
* **Control flow.** The checker covers one successful attempt. Failed witness
  construction, fatal errors, caller exhaustion and scripted failure captures
  remain open. The pinned production recipes run a single attempt.
* **Model connection.** Applying the fixed-effects observation result requires
  model inputs, a proof of the model steps and aligned public message grouping.
  Universal table facts, agreement at arbitrary challenges, joint oracle and
  randomness laws, and the games’ good events and caps remain open.
* **Rust execution.** Transferring a model ZK bound to the implementation
  requires a separate Rust refinement and distributional argument.

For changes to the checker or recorder, regenerate both circuits with synthetic
inputs, compare runs with the sink enabled and disabled, and run the variation
and mutation checks. Keep synthetic secrets out of published artifacts.
[Two-circuit test driver](../../../scripts/check_hinoki_traces.py)
