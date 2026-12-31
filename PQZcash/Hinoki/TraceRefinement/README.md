# Checking a Hinoki success capture

[CaptureRefinement and its proof](Release.lean) cover the serial JS2 Recovery and
key switch authorization provers. The [composition proof](Internal/Bundle.lean)
also proves acceptance in the reverse direction for canonical records satisfying
these same equations.

For JS2, [preprocessing](../Spec/Keygen/Measure.lean) reads the supplied relation,
checks its expansion and dimensions, and derives the pinned key with 30,916 active
words. The [assignment](../Spec/Prover/Program.lean) starts at selected advice,
binary inputs, the public instance and the supplied slot program. Lean checks
[every constraint](../Spec/Prover/Execution.lean) and uses the same packed grid
for [the successful run](../Spec/Prover/HonestRun.lean). It reconstructs the
commitments, reduction tables, work, transcript and [published bytes](../Spec/Prover/Public.lean).
For KS authorization the checker derives 3,692 active words and 53 occupied
blocks from the supplied key inputs.

The theorem starts at decoded records. File I/O, recorder fidelity, native Lean
execution and the reported production verifier outcome remain trusted. Lean
implements the underlying hashes and arithmetic. Acceptance gives no compiler
equivalence, failure or distributional guarantee. See [coverage and limits](STATUS.md) for the
measured key geometry and the checks performed at each stage.

## Reproduce

In a checkout of `zakura-core/common` at `04d93c1a0998392818404368bb2aea0975f9e973`,
run `cargo build --locked --release -p hinoki-trace --features capture`. From the pqzcash root,
set `COMMON` to that checkout and run the following.

```sh
lake build PQZcash.Hinoki.TraceRefinement.Release hinoki-check
d=$(mktemp -d)
"$COMMON/target/release/hinoki-trace" bundle --circuit js2 --case synthetic-01 --tape 1 --compare-sink --out "$d/js2"
.lake/build/bin/hinoki-check bundle --key "$d/js2" --run "$d/js2"
```

An accepted partial capture reports 34,048 occupied words and 2,082 live pads.
Keep the synthetic secrets private. For both keys, pinned variations and mutations,
run `python3 scripts/check_hinoki_traces.py "$COMMON/target/release/hinoki-trace"`
with Python 3.11 or newer. Add `--fresh` to randomize the alternate case and tape.
To inspect the general theorem independently of any
generator, use this Lean buffer.

```lean
import PQZcash.Hinoki.TraceRefinement.Release
#print PQZcash.Hinoki.TraceRefinement.CaptureRefinement
#print axioms PQZcash.Hinoki.TraceRefinement.capture_refines
```
