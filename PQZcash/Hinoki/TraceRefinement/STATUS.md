# Hinoki trace coverage and theorem premises

The release quantifies over accepted decoded records. A successful native run
is an evaluation of that predicate. It does not create a kernel theorem about
the contents of a directory. The recorder is a separate Rust program with its
own provenance and synthetic inputs.

## Identities and geometry

The upstream PR head was resolved to `c30370ef207b6ea90dc28b92373c050d792b5705`.
The signed adapter ends at `04d93c1a0998392818404368bb2aea0975f9e973`.
[PR #100](https://github.com/zcash/pqzcash/pull/100) adds the [model](../ZK/PLAN.md)
and the results connecting it to [the checker in #140](https://github.com/zcash/pqzcash/pull/140).
See the [prover handoff](../ZK/PROVER-REFINEMENT.md) for the outstanding assumptions.
The earlier verifier reader at `7dc1a629` uses different hashing. The new
[section derivation](../Spec/Keygen/Preprocess.lean) reconstructs the personalized
64 KiB chunks, section order, placement, instance shape, relation digest,
key digest and independent Orchard pin. It checks the six-byte frame separately.

| Quantity | JS2 | KS authorization |
| --- | ---: | ---: |
| Field bits | 3,792,238 | 357,139 |
| Rows log, grid log, binary start | 16, 22, 2,168,353 | 14, 20, 189,084 |
| Equation log, degree, gate rounds | 15, 5, 15 | 11, 2, 11 |
| Pallas factor groups | 2, 3, 4, 5, 3 | 2 |
| Column bits, folds, fold bits | 58, 74, 80 | 55, 32, 78 |
| Binary gate log, product log, temporary layers | 21, 21, 0 | 18, 17, 0 |
| Witness words, binary masks including trace packing | 30,047 + 869 | 2,941 + 751 |
| Active, commitment size, occupied | 30,916 / 65,536 / 34,048 | 3,692 / 8,192 / 6,784 |
| Occupied blocks of 128, payload start | 266 / 3,132 | 53 / 3,092 |
| Live draws, copy groups | 2,082 / 690 | 1,624 / 232 |
| Frame in decimal | 240 18 4 118 3 56 | 237 13 4 84 3 55 |
| Positions, queries, binding samples at level 0 | 262,144 / 32 / 2 | 8,192 / 54 / 2 |
| Positions, queries, binding samples at level 1 | 131,072 / 25 / 2 | 8,192 / 32 / 2 |
| DEEP counts by fold | 6 6 6 5 / 5 5 5 | 5 5 5 5 / 5 5 5 |
| Fold, batch, query bits | 18 13 18 / 17 9 18 | 13 10 13 / 13 9 13 |
| Disclosed words | 1,047 | 1,229 |

[accepted_profile and accepted_policy](Internal/ZK.lean) connect preprocessing
acceptance to the existing profiles, pad offsets, logical lengths and opening
comparison. The parameter for unused committed random bits remains free.
[Placement](../Spec/Keygen/FixedMask.lean) constructs every copy triple and
live source index, with no public seed. The model's 59-block KS floor gives
7,552 occupied words, offset 3,860, 1,672 live pads, queries 56/33 and 1,274
disclosures. [Measured](Internal/Measured.lean) uses a separate 53-block
instance of the same placement family. Its geometry and data embedding are
proved for the measured key. [Accepted words](Internal/Packed.lean) relates the actual word emitters to
the model over F128. It proves that XOR in each mask and weight group
implements field addition before little-endian serialization.
The 59-block completeness and retry results
cannot be applied to this pin. Changing production to 59 would change the
committed policy.

## Premise ledger

“Proved” means a general Lean statement. “Checked” means a concrete equation
evaluated by the checker on a supplied execution. An open premise cannot be
discharged by collecting more successful traces.

| Premise | JS2 | KS authorization |
| --- | --- | --- |
| Supplied compiled relation and key | Proved from checked sections, expansion and explicit profile | Proved at the same boundary |
| Compiler | Structural HAS1 comparison checked, lowering open | Structural HAS1 comparison checked, lowering open |
| Cm and data embedding | [Packed words](Internal/Packed.lean), [pad law](Internal/PadLaw.lean) and [dual extension](Internal/WeightLaw.lean) proved at the measured geometry | Same proofs at 53 blocks. Embedding differs from the 59-block model |
| M₀ | Concrete table and transition checks. Universal model instantiation open | Same, with one unbatched product |
| Src and compiled functions | Derived Pallas and binary projections, GKR factors, trace basis and ring weights checked. Agreement with arbitrary model challenges open | Same, with listed binary gates |
| Sat | Satisfying witness from input program checked. Orchard synthesis assumed | Same boundary |
| TableFacts | Open for all satisfying assignments | Open for all satisfying assignments |
| Profile and ordered sites | All profile fields and BEEP work widths proved. Concrete order checked | Same. Opening geometry divergent |
| Header and serializers | Concrete initialization and wire checked. [Normalized observation](Internal/Public.lean) proved. Model message grouping open | Same, with full-width reduction nonces |
| Oracle and randomness | Concrete BLAKE2s, seed expansion and successful searches checked. Uniform raw-tape restriction proved. Joint laws open | Same restriction proved at 53 blocks. Joint laws open |
| Good events and caps | No proof of the games' good events or caps. Recovery completeness transfer open | Same. KS success, degree and retry bounds remain separate |
| Rust execution | Trusted recorder, native input and verifier report. Rust refinement open | Same |

## Exact limits

* [Assembly](../Spec/Keygen/Assembly.lean) checks HAS1 syntax, dimensions, fixed
  dictionaries, lookups, permutations, delegated cells and binding candidates.
  Row specialization, alias resolution, advice elimination and reverse maps,
  inlining, product factoring, lookup conversion, assignment program generation,
  slot allocation, gate generation, separated placement synthesis and fallback
  recompilation have no compiler proof. Placement and expanded gates are
  validated as supplied inputs. [The allocation check](../Spec/Keygen/Intervals.lean)
  derives the union of the field views, the bound region, the word-addition extent,
  row rounding and the binary-only suffix. It reconciles the wire intervals in
  both binding lists. No high-level transaction semantics are claimed.
* The success predicate checks one attempt. It rejects malformed records and
  unsupported paths. It does not classify failed witness construction, fatal
  errors or exhausted callers. The production recipes do not retry. [Capacity](Internal/Policy.lean)
  reserves 16 words at key construction. This check is distinct from the initial zero fold
  rejection. Later BEEP folds have no such guard. Circuit work uses u64 nonces.
  Only JS2 encodes the BitZ and ring-switch work nonces in two bytes. Concrete prime
  rejection and fp64 rejection sampling are checked. Controlled tests exercise
  coordinate redraws, exhaustion, the zero guard, omitted lanes and the first
  valid nonce rule. Scripted failure captures are open.
* [Fixed effects](Internal/Fixed.lean) proves ordered queries and the three
  stages of one `honestTry₃` for `plainLayoutProver` under one set of oracle
  functions. It characterizes success in both directions. [Attempts](Internal/Attempts.lean)
  proves that `honestLoop₃` keeps the first successful result and all queries
  through that attempt. It exhausts exactly when every model attempt fails.
  [Seeded](Internal/Seeded.lean) shows the salt queries in order and specializes
  the fixed execution to the `workProver₃` of `keyPlainRealGame` with its decoder,
  column code, stop rules and default shadow tapes. The observer before the
  attempt and the observer of its public bytes use the same oracle tables.
  Applying `key_observation` still requires the model inputs, a proof of
  `Steps` and an `Aligned` public grouping. The normalized proof carries the
  derived omitted lane in message metadata and the original rows. The encoder
  removes that metadata and lane for the wire. Grouping cannot replace roots,
  rows, siblings or salts. No equality with the model's raw search messages
  is asserted. [RecoverySites](../ZK/RecoverySites.lean) documents differences
  in work ordering, context squeezes, caps, headers and rejections. The model
  also treats cell-binding weights and salt generation differently.
* No command establishes recorder completeness, the relation-to-Orchard
  correspondence, a joint implementation and model oracle law, uniformity
  of a seeded stream or an implementation ZK bound. The theorem uses the Lean
  primitive implementations. Native evaluations also trust code generation,
  the runtime and directory loader. Transport hashes support reproducibility only.
