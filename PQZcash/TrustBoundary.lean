module

public import PQZcash.Hinoki.TraceRefinement.Release
public import PQZcash.Hinoki.TraceRefinement.Internal.Policy
public import CompElliptic.Fields.Pasta
public import PQZcash.Fields.Binary128
public import PQZcash.Fields.Fp64
public import PQZcash.Hinoki.Merkle
public import PQZcash.Hinoki.Transcript
public import PQZcash.Hinoki.ZK.Compose
public import PQZcash.Hinoki.ZK.JointView
public import PQZcash.Hinoki.ZK.Mask
public import PQZcash.Hinoki.ZK.Novel
public import PQZcash.Hinoki.ZK.NovelRows
public import PQZcash.Hinoki.ZK.Prefix
public import PQZcash.Hinoki.ZK.RecoveryS
public import PQZcash.Hinoki.ZK.Sampling
public import PQZcash.Hinoki.ZK.Stage
public import PQZcash.Hinoki.ZK.Trace
public import PQZcash.Hinoki.ZK.TraceBasis
public import PQZcash.Hinoki.ZK.Xor
public import PQZcash.Meta.AxiomCheck
public import PQZcash.Polynomial.SchwartzZippel
public import PQZcash.Ledger.Model
public import PQZcash.Ledger.Effects
public import PQZcash.Ledger.Balance
public import PQZcash.Ledger.BalanceSubset
public import PQZcash.Ledger.IronwoodJoinSplit
public import PQZcash.Ledger.IronwoodBalance
public import PQZcash.Ledger.IronwoodPool
public import PQZcash.Ledger.Merkle
public import PQZcash.Security.KeyBinding.Basic
-- The module that owns the one `native_decide` certificate named below: `+native` checks where
-- its auxiliary axiom was emitted, which needs that module's private declaration ranges.
import all CompElliptic.Fields.Pasta

/-!
# Trust boundary, build-checked

The library-wide census that makes the trust claims build-time checks rather than prose: a change
that widens a declaration's trusted base — a `sorry` reached through some dependency, an unexpected
axiom, or `native_decide` where none was permitted — fails this file rather than passing silently.

Two commands from `PQZcash.Meta.AxiomCheck`, per the breaks-as-computed-data discipline:

* **Computed break reductions** get `assert_computable`: the declaration is a plain `def` — not a
  theorem, marked neither `unsafe`/`partial` nor `noncomputable` — with axioms bounded by
  `propext` / `Quot.sound`. `+choice` additionally permits `Classical.choice`; with the
  plain-`def` check this asserts choice enters only through erased `Prop` certificate fields, so
  the break data cannot have been conjured from mere propositional existence.
* **Theorems** get `assert_axioms`, an upper bound at the standard tier
  (`propext` / `Classical.choice` / `Quot.sound`). Both commands reject `sorryAx`.

Axioms bound what the *kernel* was asked to believe; they say nothing about what compiled code runs,
and a `+native` entry is a `native_decide` proof that runs it. Both commands therefore also bound
the compiled surface: outside the ambient roots (`PQZcash.Meta.ambientPackageRoots`, the Lean
toolchain and the pinned mathlib stack), nothing may substitute a compiled body
(`@[implemented_by]`, `@[extern]`) and no `partial` declaration may appear in what a
`native_decide` certificate evaluated. There is no disclosure list for the first — a substitution
in a declaration this repository owns is rejected outright — and `@[csimp]` is not an alternative:
the library does not use it, because the equality proof it requires does not address the expansion
of the trusted base. Should one appear, it needs an `assert_axioms` entry of its own, which
`scripts/check_csimp_census.sh` enforces: the compiler applies the replacement in all downstream
compiled code, but the axioms of the lemma's proof are not propagated into downstream
`native_decide` axiom tracking (lean4#7463).

That bound reaches as far as the census entries do, which is not the same as every module built. The
compiled-body sweep is stated over an entry's whole import closure rather than its dependency cone,
so one entry covers far more than it depends on — but it still runs *from* entries, and a module that
neither holds one nor is imported by one is outside every closure the sweep is stated over.

Both commands are built on `Lean.collectAxioms`, which walks a declaration's transitive
*dependencies*. Coverage therefore flows downwards only: a declaration that nothing censused
depends on is checked by nothing, however prominent it is. Deliverable endpoints are exactly the
top-level leaves, so they must be pinned *directly* — never left to inherit coverage from some
dependent, which would vanish the moment that dependent is refactored.
`scripts/check_endpoint_census.sh` enforces this in CI, and `PQZcash/CensusCheck.lean` enforces it a
second time from the elaborated environment. A public endpoint must carry one of the semantic
markers `_error_bound`, `_finite_security`, `_prob_le` (or its other spellings `_measure_le` and
`_probability_bound`), or `_capstone`. A marker counts in any position, so qualifying a claim —
`_prob_le_of_<premise>`, `_prob_le_at_<instance>`, `_measure_le_for` — never retires its pin.

Entries are grouped under a heading for the layer they belong to as that layer lands.

Entries with no flag rest on Lean's three standard axioms alone. An entry with
`+native(pallasBase)` also trusts one compiled check, about the order of the root of unity
that the Pallas base field's square roots use. It enters through the definition of the
simplified SWU map's parameters. It also enters through one of CompElliptic's lemmas about
that map, `sqrtRatio_true_iff`: the map's test for a square accepts every square. The proof
that the map's other candidate is off the curve uses that lemma.
-/

/-! ## Hinoki successful prover traces -/

assert_axioms PQZcash.Hinoki.TraceRefinement.capture_refines
assert_axioms PQZcash.Hinoki.TraceRefinement.Internal.canonical_iff
assert_axioms PQZcash.Hinoki.TraceRefinement.Internal.key_trace_refines
assert_axioms PQZcash.Hinoki.TraceRefinement.Internal.witness_trace_refines
assert_axioms PQZcash.Hinoki.TraceRefinement.Internal.prover_trace_refines
assert_axioms PQZcash.Hinoki.TraceRefinement.Internal.accepted_capacity

/-! ## Fields (`PQZcash/Fields/`) -/

assert_axioms PQZcash.Fields.Fp64.modulus_prime
assert_axioms PQZcash.Fields.Fp64.two_not_isSquare
assert_axioms PQZcash.Fields.Fp64.extensionParams_poly_irreducible
assert_axioms PQZcash.Fields.Fp64.card_Fq2
assert_axioms PQZcash.Fields.Fp64.ofCoordinates_mul

assert_axioms PQZcash.Fields.F128.reduction
assert_axioms PQZcash.Fields.F128.card
-- CompPoly's field laws for `F128`, which rest on its certificate that the polynomial is
-- irreducible. Pinned here so that a change of the CompPoly revision cannot weaken them.
assert_axioms BF128Ghash.instFieldConcreteBF128Ghash
assert_axioms BF128Ghash.toQuot_injective
assert_axioms BF128Ghash.toQuot_add
assert_axioms BF128Ghash.toQuot_mul

-- The Pallas base field is CompElliptic's `PallasBaseField`, the integers modulo this prime.
assert_axioms CompElliptic.Fields.Pasta.PALLAS_BASE_is_prime

/-! ## Multilinear extensions (`PQZcash/Polynomial/`) -/

assert_axioms PQZcash.Polynomial.degreeOf_extension_le
assert_axioms PQZcash.Polynomial.eval_extension
assert_axioms PQZcash.Polynomial.eval_vertex
assert_axioms PQZcash.Polynomial.multilinear_vanishing_prob_le
assert_axioms PQZcash.Polynomial.extension_agreement_prob_le

/-! ## Random oracles (`PQZcash/Oracle/`) -/

assert_axioms PQZcash.Oracle.MultiOracleComp.QueryBound.mono
assert_axioms PQZcash.Oracle.MultiOracleComp.QueryBound.bind
assert_axioms PQZcash.Oracle.MultiOracleComp.runTables_of_mem_support
assert_axioms PQZcash.Oracle.MultiOracleComp.exists_tables_of_mem_support
assert_axioms PQZcash.Oracle.MultiOracleComp.hits_prob_le
assert_axioms PQZcash.Oracle.MultiOracleComp.collision_prob_le
assert_axioms PQZcash.Oracle.MultiOracleComp.event_prob_le_of_collision
assert_axioms PQZcash.Oracle.MultiOracleComp.event_prob_le_of_hit
assert_axioms PQZcash.Oracle.MultiOracleComp.projCollision_prob_le
assert_axioms PQZcash.Oracle.MultiOracleComp.event_prob_le_of_projCollision
assert_computable PQZcash.Oracle.ProjCollision.mono
assert_computable PQZcash.Oracle.Collision.mono

/-! ## Hinoki's transcripts and Merkle trees (`PQZcash/Hinoki/`) -/

assert_axioms PQZcash.Hinoki.blake3Input_injective
assert_axioms PQZcash.Hinoki.getElem_bindingWeightBytes
assert_axioms PQZcash.Hinoki.Transcript.Valid.absorb
assert_axioms PQZcash.Hinoki.Transcript.Valid.sample
assert_axioms PQZcash.Hinoki.Transcript.digestQuery_inj
assert_axioms PQZcash.Hinoki.Transcript.sampleQuery_inj
assert_axioms PQZcash.Hinoki.Transcript.digestQuery_ne_sampleQuery
assert_axioms PQZcash.Hinoki.Transcript.workQuery_inj
assert_axioms PQZcash.Hinoki.Transcript.circuitWorkQuery_inj
assert_axioms PQZcash.Hinoki.Transcript.of_checkWork
assert_axioms PQZcash.Hinoki.Transcript.of_checkCircuitWork
assert_axioms PQZcash.Hinoki.Transcript.leadingZeros_prob
assert_axioms PQZcash.Hinoki.Transcript.work_prob_le
assert_axioms PQZcash.Hinoki.Transcript.checkWork_prob_le
assert_axioms PQZcash.Hinoki.Transcript.checkCircuitWork_prob_le
assert_computable PQZcash.Hinoki.Transcript.collisionOfContexts +choice
assert_axioms PQZcash.Hinoki.Transcript.ncard_half_fibre
assert_axioms PQZcash.Hinoki.Transcript.runTables_chainGame
assert_axioms PQZcash.Hinoki.Transcript.chain_prob_le
assert_computable PQZcash.Hinoki.Merkle.collisionOfClimbs +choice
assert_computable PQZcash.Hinoki.Merkle.collisionOfOpenings +choice
assert_axioms PQZcash.Hinoki.Merkle.binding_prob_le

/-! ## Zero knowledge for Hinoki (`PQZcash/Hinoki/ZK/`)

Generic statements, with instances at `F128`, at the random-oracle model of BLAKE2s and at the
Recovery step list. The Recovery prover is modelled by tables with free parameters
(`Recovery.tableModel`), and the opening by the placement S (`CompactS.layout`) with the pruned
public check `Prune.goodCheckPruned`. These results concern the designed prover. The pinned
recorder uses fixed placement but omits the model's public check and retry policy.
The trace results above do not transfer the model's privacy bound to Rust.

The generic theorems take the simulator as a parameter, so they do not show that it is an
algorithm. `assert_computable` pins cover pieces of the simulators. The simulators of the
random-oracle endpoints (`simAttempt`, `sqSimView₃`, `workSimView₃`, `fsOpenSimProg`) are pinned
computable relative to their parameters; the simulated game itself is a law. -/

assert_axioms PQZcash.Hinoki.ZK.map_uniform_of_card_fibres
assert_axioms PQZcash.Hinoki.ZK.map_uniform_equiv
assert_axioms PQZcash.Hinoki.ZK.map_uniform_addMonoidHom
assert_axioms PQZcash.Hinoki.ZK.bind_uniform_add_left_hidden
assert_axioms PQZcash.Hinoki.ZK.piLaw_uniform
assert_axioms PQZcash.Hinoki.ZK.EventClose.trans
assert_axioms PQZcash.Hinoki.ZK.StageHVZK.comp
assert_axioms PQZcash.Hinoki.ZK.stage_comp_hvzk_capstone
assert_computable PQZcash.Hinoki.ZK.SimStage.comp
assert_axioms PQZcash.Hinoki.ZK.covers_iff_dual
assert_axioms PQZcash.Hinoki.ZK.pins_pad_disintegration
assert_computable PQZcash.Hinoki.ZK.correct
assert_computable PQZcash.Hinoki.ZK.pinnedWord
assert_computable PQZcash.Hinoki.ZK.simOpening

-- The ideal-opening game and the compact interactive game, generic (`Ideal.lean`,
-- `Interactive.lean`).
assert_axioms PQZcash.Hinoki.ZK.PrefixGame.Simulated.pinsPrefixLaw_eq
assert_axioms PQZcash.Hinoki.ZK.prodLaw_interchange
assert_axioms PQZcash.Hinoki.ZK.CoinStage.law_compTapes
assert_axioms PQZcash.Hinoki.ZK.StageHVZK.compTapes
assert_axioms PQZcash.Hinoki.ZK.eventClose_bind
assert_axioms PQZcash.Hinoki.ZK.two_call_map_error_bound_of_reachable
assert_axioms PQZcash.Hinoki.ZK.interactive_checked_hvzk_error_bound_of_reachable
assert_axioms PQZcash.Hinoki.ZK.interactive_late_checked_hvzk_error_bound
assert_axioms PQZcash.Hinoki.ZK.interactive_late_checked_hvzk_capstone
assert_computable PQZcash.Hinoki.ZK.PrefixGame.simPublic
assert_computable PQZcash.Hinoki.ZK.PrefixGame.ofStage
assert_computable PQZcash.Hinoki.ZK.CoinStage.compTapes
assert_computable PQZcash.Hinoki.ZK.Interactive.realRun
assert_computable PQZcash.Hinoki.ZK.Interactive.realRunChecked
assert_computable PQZcash.Hinoki.ZK.Interactive.simFinish
assert_computable PQZcash.Hinoki.ZK.Interactive.simRun
assert_computable PQZcash.Hinoki.ZK.Interactive.lateCheck

-- Masked products with a sacrificed triple (`Triple.lean`).
assert_axioms PQZcash.Hinoki.ZK.Triple.real_eq_bind_recover
assert_axioms PQZcash.Hinoki.ZK.Triple.triple_hvzk_capstone
assert_axioms PQZcash.Hinoki.ZK.Triple.stage_hvzk
assert_axioms PQZcash.Hinoki.ZK.Triple.triple_stage_hvzk_capstone
assert_axioms PQZcash.Hinoki.ZK.Triple.checks_of_honest
assert_axioms PQZcash.Hinoki.ZK.Triple.sacrificeCheck_eq
assert_computable PQZcash.Hinoki.ZK.Triple.reply
assert_computable PQZcash.Hinoki.ZK.Triple.recover
assert_computable PQZcash.Hinoki.ZK.Triple.simulate
assert_computable PQZcash.Hinoki.ZK.Triple.advance
assert_computable PQZcash.Hinoki.ZK.Triple.simStage

-- Bounded integers masked by XOR (`Xor.lean`).
assert_axioms PQZcash.Hinoki.ZK.Xor.stage_hvzk
assert_axioms PQZcash.Hinoki.ZK.Xor.stage_eq_recover
assert_axioms PQZcash.Hinoki.ZK.Xor.stage_view_eq
assert_axioms PQZcash.Hinoki.ZK.Xor.cast_clear_eq
assert_axioms PQZcash.Hinoki.ZK.Xor.cast_toNat_xor
assert_axioms PQZcash.Hinoki.ZK.Xor.sum_bit_xor
assert_axioms PQZcash.Hinoki.ZK.Xor.cast_toNat_eq_sum
assert_axioms PQZcash.Hinoki.ZK.Xor.bit_xor
assert_axioms PQZcash.Hinoki.ZK.Xor.simStage_law
assert_computable PQZcash.Hinoki.ZK.Xor.simStage
assert_computable PQZcash.Hinoki.ZK.Xor.advance
assert_computable PQZcash.Hinoki.ZK.Xor.maskAll
assert_computable PQZcash.Hinoki.ZK.Xor.encode
assert_computable PQZcash.Hinoki.ZK.Xor.coeff

-- Additively masked messages and sumcheck rounds of any degree (`Mask.lean`).
assert_axioms PQZcash.Hinoki.ZK.Mask.mask_hvzk_capstone
assert_axioms PQZcash.Hinoki.ZK.Mask.stage_hvzk
assert_axioms PQZcash.Hinoki.ZK.Mask.mask_stage_hvzk_capstone
assert_axioms PQZcash.Hinoki.ZK.Mask.gateUpdate_eq_eval
assert_axioms PQZcash.Hinoki.ZK.Mask.gkrUpdate_eq_eval
assert_axioms PQZcash.Hinoki.ZK.Mask.product_checks_charTwo
assert_computable PQZcash.Hinoki.ZK.Mask.simulate
assert_computable PQZcash.Hinoki.ZK.Mask.simStage
assert_computable PQZcash.Hinoki.ZK.Mask.coinStage
assert_computable PQZcash.Hinoki.ZK.Mask.gateReplay
assert_computable PQZcash.Hinoki.ZK.Mask.binaryUpdate
assert_computable PQZcash.Hinoki.ZK.Mask.maskWeights
assert_computable PQZcash.Hinoki.ZK.Mask.gkrUpdate +choice

-- Trace packing: trace-zero words masked by `s ↦ s² + s` (`Trace.lean`).
assert_axioms PQZcash.Hinoki.ZK.Trace.hilbert_eq_zero_iff
assert_axioms PQZcash.Hinoki.ZK.Trace.tr_hilbert
assert_axioms PQZcash.Hinoki.ZK.Trace.exists_hilbert_eq
assert_axioms PQZcash.Hinoki.ZK.Trace.bind_uniform_converse_add
assert_axioms PQZcash.Hinoki.ZK.Trace.trace_view_hvzk_capstone
assert_axioms PQZcash.Hinoki.ZK.Trace.stage_hvzk
assert_axioms PQZcash.Hinoki.ZK.Trace.simLaw_publicCoin
assert_axioms PQZcash.Hinoki.ZK.Trace.packedTarget_honest
assert_axioms PQZcash.Hinoki.ZK.Trace.Opened.packedTarget_eq
assert_axioms PQZcash.Hinoki.ZK.Trace.sum_mul_witnessPart
assert_axioms PQZcash.Hinoki.ZK.Trace.reduce_packed_capstone
assert_computable PQZcash.Hinoki.ZK.Trace.hilbert
assert_computable PQZcash.Hinoki.ZK.Trace.announce
assert_computable PQZcash.Hinoki.ZK.Trace.close
assert_computable PQZcash.Hinoki.ZK.Trace.settle
assert_computable PQZcash.Hinoki.ZK.Trace.simulate
assert_computable PQZcash.Hinoki.ZK.Trace.advance
assert_computable PQZcash.Hinoki.ZK.Trace.simStage
assert_computable PQZcash.Hinoki.ZK.Trace.padWeights
assert_computable PQZcash.Hinoki.ZK.Trace.tr +choice
assert_computable PQZcash.Hinoki.ZK.Trace.respond +choice
assert_computable PQZcash.Hinoki.ZK.Trace.packedTarget +choice
assert_computable PQZcash.Hinoki.ZK.Trace.reduceTarget +choice
assert_computable PQZcash.Hinoki.ZK.Trace.reduceWeights +choice

-- Chaining stages of different kinds into one run (`Compose.lean`).
assert_axioms PQZcash.Hinoki.ZK.StageHVZK.mapAbort
assert_axioms PQZcash.Hinoki.ZK.StageHVZK.of_done
assert_axioms PQZcash.Hinoki.ZK.CoinStage.law_mapAbort
assert_axioms PQZcash.Hinoki.ZK.Mask.coinStage_hvzk_capstone
assert_axioms PQZcash.Hinoki.ZK.Triple.coinStage_law
assert_axioms PQZcash.Hinoki.ZK.Triple.coinStage_hvzk_capstone
assert_axioms PQZcash.Hinoki.ZK.Xor.coinStage_law
assert_axioms PQZcash.Hinoki.ZK.Xor.coinStage_hvzk_capstone
assert_axioms PQZcash.Hinoki.ZK.Trace.coinStage_law
assert_axioms PQZcash.Hinoki.ZK.Trace.coinStage_hvzk_capstone
assert_computable PQZcash.Hinoki.ZK.SimStage.mapAbort
assert_computable PQZcash.Hinoki.ZK.CoinStage.mapAbort
assert_computable PQZcash.Hinoki.ZK.Triple.coinStage
assert_computable PQZcash.Hinoki.ZK.Xor.coinStage
assert_computable PQZcash.Hinoki.ZK.Trace.coinStage +choice

-- A capped number of attempts in the interactive game (`Retry.lean`). Each attempt has fresh coins.
-- Nothing here covers a random oracle whose cache outlives an attempt. For that, see the
-- `FiatShamirTry` and `FiatShamirForget` sections below.
assert_axioms PQZcash.Hinoki.ZK.Retry.eventClose_bind_kernel
assert_axioms PQZcash.Hinoki.ZK.Retry.eventClose_piLaw
assert_computable PQZcash.Hinoki.ZK.Retry.run
assert_computable PQZcash.Hinoki.ZK.Retry.runOn

-- The Recovery schedule as one prefix game (`Schedule.lean`, `Prefix.lean`). The simulation of a
-- prefix is conditional on `Honest`, which no model of the real prover discharges.
assert_axioms PQZcash.Hinoki.ZK.Schedule.Kind.real_done
assert_axioms PQZcash.Hinoki.ZK.Schedule.Kind.real_hvzk
assert_axioms PQZcash.Hinoki.ZK.Schedule.step_done
assert_axioms PQZcash.Hinoki.ZK.Schedule.run_done
assert_axioms PQZcash.Hinoki.ZK.Schedule.step_hvzk
assert_axioms PQZcash.Hinoki.ZK.Schedule.run_hvzk
assert_axioms PQZcash.Hinoki.ZK.Schedule.simulated
assert_axioms PQZcash.Hinoki.ZK.Recovery.Obligations.honest
assert_computable PQZcash.Hinoki.ZK.Schedule.Kind.real +choice
assert_computable PQZcash.Hinoki.ZK.Schedule.Kind.sim
assert_computable PQZcash.Hinoki.ZK.Schedule.simStep
assert_computable PQZcash.Hinoki.ZK.Schedule.simulate
assert_computable PQZcash.Hinoki.ZK.Schedule.step +choice
assert_computable PQZcash.Hinoki.ZK.Schedule.run +choice
assert_computable PQZcash.Hinoki.ZK.Schedule.game +choice
assert_computable PQZcash.Hinoki.ZK.Schedule.padsOf
assert_computable PQZcash.Hinoki.ZK.Recovery.kind
assert_computable PQZcash.Hinoki.ZK.Recovery.schedule
assert_axioms PQZcash.Hinoki.ZK.Schedule.map_expose
assert_axioms PQZcash.Hinoki.ZK.Schedule.prefix_eq
assert_axioms PQZcash.Hinoki.ZK.Schedule.claim_eq
assert_computable PQZcash.Hinoki.ZK.Recovery.sorts +choice

-- The cost of pads that are reduced bytes and not exactly uniform (`Sampling.lean`). The output
-- of the keyed stream is taken as uniform bytes.
assert_axioms PQZcash.Hinoki.ZK.Sampling.reduceLaw_error_bound
assert_axioms PQZcash.Hinoki.ZK.Sampling.castLaw_error_bound
assert_axioms PQZcash.Hinoki.ZK.Sampling.pallasPadLaw_error_bound
assert_axioms PQZcash.Hinoki.ZK.Sampling.map_uniform_error_bound_of_fibres
assert_axioms PQZcash.Hinoki.ZK.Sampling.recovery_sampling_prob_le
assert_axioms PQZcash.Hinoki.ZK.Sampling.sampledPadLaw_error_bound
assert_axioms PQZcash.Hinoki.ZK.Sampling.sampledProverLaw_error_bound
assert_computable PQZcash.Hinoki.ZK.Sampling.pallasPadCount

-- A public replay for the Recovery step list and the final claim (`Checks.lean`, `Replay.lean`,
-- `Claim.lean`, `TraceBasis.lean`). `LocalFacts` has no instance for the real prover.
assert_axioms PQZcash.Hinoki.ZK.Checks.eval_productChecks
assert_axioms PQZcash.Hinoki.ZK.Checks.runOpening_masked
assert_axioms PQZcash.Hinoki.ZK.Checks.tr_clearWord
assert_axioms PQZcash.Hinoki.ZK.Checks.tr_clearWord_eq_zero
assert_axioms PQZcash.Hinoki.ZK.Checks.Affine.eval_eq_dense
assert_axioms PQZcash.Hinoki.ZK.Checks.eval_finishAffine
assert_axioms PQZcash.Hinoki.ZK.Checks.exists_dualBasis
assert_axioms PQZcash.Hinoki.ZK.Checks.tr_eq_algebraMap_trace
assert_axioms PQZcash.Hinoki.ZK.Checks.below_productChecks
assert_axioms PQZcash.Hinoki.ZK.Checks.below_finishAffine

-- The novel polynomial basis of the code and the independence of its evaluation functionals
-- (`Novel.lean`). The coverage argument for the compact mask (`CoversS.lean`, `GoodS.lean`,
-- `PruneGood.lean`) is on abstract tensor points and does not yet use this basis.
assert_axioms PQZcash.Hinoki.ZK.Novel.S_eq_prod
assert_axioms PQZcash.Hinoki.ZK.Novel.normalizer_ne_zero
assert_axioms PQZcash.Hinoki.ZK.Novel.natDegree_Xpoly
assert_axioms PQZcash.Hinoki.ZK.Novel.eval_Xpoly_of_mem
assert_axioms PQZcash.Hinoki.ZK.Novel.eval_Xpoly_two_pow_mul
assert_axioms PQZcash.Hinoki.ZK.Novel.linearIndependent_beta128

-- Folding, one peeling step, and the abstract peeling theorem that concludes `Covers` (`Fold.lean`,
-- `Peel.lean`). The placement of pads is in `LayoutS.lean`.
assert_axioms PQZcash.Hinoki.ZK.Fold.sum_eqTable
assert_axioms PQZcash.Hinoki.ZK.Peel.peel_step
assert_axioms PQZcash.Hinoki.ZK.Peel.peel_fold
assert_axioms PQZcash.Hinoki.ZK.Peel.peeling
assert_axioms PQZcash.Hinoki.ZK.Peel.covers_of_peeling_capstone

-- The rows of the compact opening and the structured placement S (`Level.lean`, `Disclosures.lean`,
-- `LayoutS.lean`, `CoversS.lean`, `RecoveryS.lean`). `Level0Forced`, the step of the coverage
-- argument at level 0, is a definition here; `GoodS.lean` derives it from public predicates, and
-- `Prune.coversSPruned` (`PruneGood.lean`) is the coverage statement. The evaluation vectors are
-- abstract tensor points, not yet the novel basis of `Novel.lean`.
assert_axioms PQZcash.Hinoki.ZK.Level.length_foldRows
assert_axioms PQZcash.Hinoki.ZK.Level.round_peel
assert_axioms PQZcash.Hinoki.ZK.Level.level_peel
assert_axioms PQZcash.Hinoki.ZK.Disclosures.length_laterRows
assert_axioms PQZcash.Hinoki.ZK.Disclosures.eqTable_omitted_ne_zero
assert_axioms PQZcash.Hinoki.ZK.LayoutS.DataLayout.extend_comp_E
assert_axioms PQZcash.Hinoki.ZK.LayoutS.DataLayout.extend_comp_P
assert_axioms PQZcash.Hinoki.ZK.LayoutS.DataLayout.extend_apply_of_mem_cubeWords
assert_axioms PQZcash.Hinoki.ZK.LayoutS.cubeWords_le_range_P
assert_axioms PQZcash.Hinoki.ZK.LayoutS.exists_pads_foldN
assert_axioms PQZcash.Hinoki.ZK.LayoutS.cube_lowFinal_le_map_range_P
assert_axioms PQZcash.Hinoki.ZK.LayoutS.map_fold_range_P
assert_axioms PQZcash.Hinoki.ZK.LayoutS.final_step

-- The compact game for placement S (`CompactS.lean`, `NovelRows.lean`). Conditional on a simulated
-- prefix and on the late check implying coverage. The model draws every opening coin before any
-- later row. Hinoki's prover sends rows between coins, so a failed attempt of the real prover is
-- covered only by the success-only statement. The check is not shown to hold at any real geometry.
assert_axioms PQZcash.Hinoki.ZK.NovelRows.tens_apply
assert_axioms PQZcash.Hinoki.ZK.NovelRows.laneWeight_pow
assert_axioms PQZcash.Hinoki.ZK.NovelRows.Xpoly_add_two_pow_mul

-- The simulator as a function of explicit randomness, with exactly the simulated law
-- (`SimRun.lean`). The entries below include the definitions the simulator's value depends on.
-- Where an entry has `+choice`, choice enters through proofs and instances, not data. The simulated
-- game itself is a law and has no computability entry: the uniform draw of the randomness is not
-- compiled. No running time is bounded.
assert_computable PQZcash.Hinoki.ZK.Checks.Affine.addScaled
assert_computable PQZcash.Hinoki.ZK.Checks.Affine.const
assert_computable PQZcash.Hinoki.ZK.Checks.Affine.dense
assert_computable PQZcash.Hinoki.ZK.Checks.Affine.read
assert_computable PQZcash.Hinoki.ZK.Checks.Affine.scale
assert_computable PQZcash.Hinoki.ZK.Checks.Affine.weight
assert_computable PQZcash.Hinoki.ZK.Checks.eqTable
assert_computable PQZcash.Hinoki.ZK.Checks.finishAffine
assert_computable PQZcash.Hinoki.ZK.Checks.gateRoundAffine
assert_computable PQZcash.Hinoki.ZK.Checks.gkrRoundAffine +choice
assert_computable PQZcash.Hinoki.ZK.Checks.joinAffine
assert_computable PQZcash.Hinoki.ZK.Checks.openingWeights
assert_computable PQZcash.Hinoki.ZK.Checks.productChecks
assert_computable PQZcash.Hinoki.ZK.Disclosures.Final
assert_computable PQZcash.Hinoki.ZK.Disclosures.Geometry.laterCount +choice
assert_computable PQZcash.Hinoki.ZK.Disclosures.Mid
assert_computable PQZcash.Hinoki.ZK.Disclosures.Words
assert_computable PQZcash.Hinoki.ZK.Disclosures.finalRows +choice
assert_computable PQZcash.Hinoki.ZK.Disclosures.fold₀ +choice
assert_computable PQZcash.Hinoki.ZK.Disclosures.fold₁ +choice
assert_computable PQZcash.Hinoki.ZK.Disclosures.level₀
assert_computable PQZcash.Hinoki.ZK.Disclosures.pinRow
assert_computable PQZcash.Hinoki.ZK.Disclosures.switchRows +choice
assert_computable PQZcash.Hinoki.ZK.Disclosures.weight₀ +choice
assert_computable PQZcash.Hinoki.ZK.Disclosures.weight₁ +choice
assert_computable PQZcash.Hinoki.ZK.Fold.coeffTwo
assert_computable PQZcash.Hinoki.ZK.Fold.coeffZero
assert_computable PQZcash.Hinoki.ZK.Fold.delta
assert_computable PQZcash.Hinoki.ZK.Fold.eqBit
assert_computable PQZcash.Hinoki.ZK.Fold.eqTable +choice
assert_computable PQZcash.Hinoki.ZK.Fold.foldN +choice
assert_computable PQZcash.Hinoki.ZK.Fold.foldPair
assert_computable PQZcash.Hinoki.ZK.Fold.halfSum
assert_computable PQZcash.Hinoki.ZK.Fold.pairDual
assert_computable PQZcash.Hinoki.ZK.Fold.skew
assert_computable PQZcash.Hinoki.ZK.Fold.theta
assert_computable PQZcash.Hinoki.ZK.Fold.unconsTable
assert_computable PQZcash.Hinoki.ZK.Interactive.Disclose
assert_computable PQZcash.Hinoki.ZK.Interactive.View
assert_computable PQZcash.Hinoki.ZK.LayoutS.DataLayout.E +choice
assert_computable PQZcash.Hinoki.ZK.LayoutS.DataLayout.extend +choice
assert_computable PQZcash.Hinoki.ZK.LayoutS.Lane₀
assert_computable PQZcash.Hinoki.ZK.LayoutS.Lane₁
assert_computable PQZcash.Hinoki.ZK.LayoutS.P +choice
assert_computable PQZcash.Hinoki.ZK.LayoutS.Placement.Blocks
assert_computable PQZcash.Hinoki.ZK.LayoutS.Placement.HPad
assert_computable PQZcash.Hinoki.ZK.LayoutS.Placement.PadIdx
assert_computable PQZcash.Hinoki.ZK.LayoutS.Placement.homePos
assert_computable PQZcash.Hinoki.ZK.LayoutS.Pos
assert_computable PQZcash.Hinoki.ZK.LayoutS.coord
assert_computable PQZcash.Hinoki.ZK.LayoutS.padFun +choice
assert_computable PQZcash.Hinoki.ZK.LayoutS.top
assert_computable PQZcash.Hinoki.ZK.LayoutS.wordAt
assert_computable PQZcash.Hinoki.ZK.Level.Coins.tail
assert_computable PQZcash.Hinoki.ZK.Level.Point
assert_computable PQZcash.Hinoki.ZK.Level.Tab
assert_computable PQZcash.Hinoki.ZK.Level.coeffRow0 +choice
assert_computable PQZcash.Hinoki.ZK.Level.coeffRow2 +choice
assert_computable PQZcash.Hinoki.ZK.Level.deepPt
assert_computable PQZcash.Hinoki.ZK.Level.deepRow
assert_computable PQZcash.Hinoki.ZK.Level.endWeight +choice
assert_computable PQZcash.Hinoki.ZK.Level.evalPt
assert_computable PQZcash.Hinoki.ZK.Level.fold1
assert_computable PQZcash.Hinoki.ZK.Level.foldRows +choice
assert_computable PQZcash.Hinoki.ZK.Level.halves +choice
assert_computable PQZcash.Hinoki.ZK.Level.openColumn
assert_computable PQZcash.Hinoki.ZK.Level.roundRows +choice
assert_computable PQZcash.Hinoki.ZK.Level.stepWeight +choice
assert_computable PQZcash.Hinoki.ZK.Level.tab0
assert_computable PQZcash.Hinoki.ZK.Level.tailPt
assert_computable PQZcash.Hinoki.ZK.Level.tens
assert_computable PQZcash.Hinoki.ZK.Log.push
assert_computable PQZcash.Hinoki.ZK.Mask.Abort
assert_computable PQZcash.Hinoki.ZK.Mask.advance
assert_computable PQZcash.Hinoki.ZK.Mask.gkrClaimWeight +choice
assert_computable PQZcash.Hinoki.ZK.Mask.gkrWeight +choice
assert_computable PQZcash.Hinoki.ZK.Peel.bracket
assert_computable PQZcash.Hinoki.ZK.Recovery.Profile.batched
assert_computable PQZcash.Hinoki.ZK.Recovery.Profile.products
assert_computable PQZcash.Hinoki.ZK.Recovery.bridgeSteps
assert_computable PQZcash.Hinoki.ZK.Recovery.groupSteps
assert_computable PQZcash.Hinoki.ZK.Recovery.layerSteps
assert_computable PQZcash.Hinoki.ZK.Recovery.pallasSteps
assert_computable PQZcash.Hinoki.ZK.Recovery.reductionSteps
assert_computable PQZcash.Hinoki.ZK.Recovery.ringSwitchSteps
assert_computable PQZcash.Hinoki.ZK.Recovery.terminalSteps
assert_computable PQZcash.Hinoki.ZK.Result.bind
assert_computable PQZcash.Hinoki.ZK.Result.map
assert_computable PQZcash.Hinoki.ZK.Result.mapAbort
assert_computable PQZcash.Hinoki.ZK.Schedule.Ev
assert_computable PQZcash.Hinoki.ZK.Schedule.Halt
assert_computable PQZcash.Hinoki.ZK.Schedule.Kind.Pad
assert_computable PQZcash.Hinoki.ZK.Schedule.Kind.Record
assert_computable PQZcash.Hinoki.ZK.Schedule.Kind.Rule
assert_computable PQZcash.Hinoki.ZK.Schedule.Kind.SimCoin
assert_computable PQZcash.Hinoki.ZK.Schedule.Kind.Stopped
assert_computable PQZcash.Hinoki.ZK.Schedule.Kind.VCoin
assert_computable PQZcash.Hinoki.ZK.Schedule.ProverTape
assert_computable PQZcash.Hinoki.ZK.Schedule.Pub
assert_computable PQZcash.Hinoki.ZK.Schedule.SimTape
assert_computable PQZcash.Hinoki.ZK.Schedule.VerifierTape
assert_computable PQZcash.Hinoki.ZK.Schedule.start
assert_computable PQZcash.Hinoki.ZK.Schedule.verdict
assert_computable PQZcash.Hinoki.ZK.SimStage
assert_computable PQZcash.Hinoki.ZK.Trace.bitLinear +choice
assert_computable PQZcash.Hinoki.ZK.Trace.packedMap +choice
assert_computable PQZcash.Hinoki.ZK.Triple.Abort
assert_computable PQZcash.Hinoki.ZK.Triple.Factors
assert_computable PQZcash.Hinoki.ZK.Xor.Abort
assert_computable PQZcash.Hinoki.ZK.Xor.Words

-- Hinoki ZK, the statement-layer block: the statements generic in the geometry
-- (`notes/generic-geometry.md`).
-- The three kinds of statement stay apart.
-- (3) End-to-end ROM zero knowledge, `KeyOpeningRomPlain.lean`, on the games `keyPlainRealGame` and
-- `keyPlainSimGame` (`KeyPlainRom.lean`), whose first tree has no salts as at zakura-core
-- `18b3a519` (only the salts are of that revision): `key_rom_successOnly_finite_security` for any
-- geometry, placement, data layout, pivots, tree heights, caps and profile; per Recovery key
-- (`joinSplit2_`, `orchardRecovery_`, `saplingRecovery_`, `joinSplit5_`), at its opening with the
-- fixed placement and committed words that fill its blocks (`hblocks`: 242, 270, 406, 542 blocks of
-- 128 words, which fixes the data length to one window of 128 words per key), the closed form
-- `_rom_successOnly_finite_security`, the number `_rom_numeric_successOnly_finite_security_of_le`
-- (`1/2^149`, at most 357/40, 369/41, 370/43, 394/44 searches; at most 286000379, 286917901,
-- 287245597, 473498939 blocks in an attempt) and the number at the sizes of the key,
-- `_rom_numeric_successOnly_finite_security` (`hdata`: 30916, 34525, 51932, 69332 data words); at
-- the key switch `keySwitch_rom_numeric_successOnly_finite_security` (`1/2^152`, at most 4480
-- committed words in its 59 occupied blocks) and `keySwitchKey_`. The closed form
-- `c X (A + 8 Tt) / 2^256` holds under `9 (2^h₁ + 2^h₂) + 21 <= A` (`plain_error_bound_le`), which
-- every `A` of a key meets, so the numbers equal those of the games with two salted trees. "2^64
-- queries to each oracle" counts the leaf queries of both kinds (with and without a salt) together.
-- THE PROFILE IS A PARAMETER: `TF` (the facts on the steps of the clear prover) and `hT` (the sizes
-- of the search sites of the step list) are hypotheses, and a per-key statement fixes the data
-- length and the search counts, not a profile or a circuit. THE HEAD IS A PARAMETER: every
-- statement here, and in the blocks below that point here, holds for every `head` (`hhead`), the
-- items that the witness-binding and opening chains absorb before the first root, so in both orders
-- of the transcript: `[]` is the order of upstream `main` (`rustWorkChains_head_nil`), and the
-- items that the key fixes are the order of the transcripts precomputed at key generation, proposed
-- on a local branch of the Rust (`KeyOpeningRom.lean`, "Both orders of the transcript"). The
-- Pallas-form corollaries at these openings are in `KeyOpeningRomPallas.lean` and the instances in
-- `KeyOpeningInstance.lean` (the circuit-fact block, below); the forms at the measured profile of
-- each production key are in `KeyProfilesRom.lean` (the key-profiles block), at the same openings.
-- The schedule (`keyWorkChains`, `KeyOpeningSites.lean`) is given by sizes; it is NOT a
-- site-by-site reading of the Rust at these sizes. The caps of the searches (128) and of the loops
-- (64; 128 at the key switch) are of the model.
-- (2) Completeness of the retry policy, `KeyOpeningRomComplete.lean`, at the four Recovery keys,
-- for the check of the designed prover (the pruned check AND the zero-coin rule: the terms
-- `81/2^128`, `82/2^128`, `85/2^128`, `84/2^128`): `joinSplit2_rom_exhaustion_tier2_prob_le` and
-- its siblings, `(b/10^6)^c + 1/2^149` with `b` = 101, 115, 160, 30, with no hypothesis on the
-- positions; these are proved upper bounds, not measured rates. The `_indep_prob_le` forms,
-- `(b/10^12)^c + 1/2^149` with `b` = 73, 81, 102, 11, are CONDITIONAL on `CoinFreeIndepPruned` at
-- that key, which is not proved and for which no evidence was collected at these keys. At the
-- key switch completeness is in the degree-count block below: no hypothesis on the positions,
-- with a weak constant.
-- (1) Hiding given the check is in the interactive-layer block; nothing here adds to it.
-- The per-key statements are about the PREFIX MODEL: the disclosures of the Rust's message, read
-- on the model's words extended by zeros, are the model's (`ZeroSuffixRows.lean`), but these
-- statements are NOT restated on the message, and that the Rust's prover commits to that
-- extension is a READING (the interactive-layer block).
-- Revisions: the tree heights, data lengths and search counts of the four Recovery keys are read
-- at zakura-core `9e958c4c`, and those of the key switch at `8fd5d966`. The geometries are those of
-- the fixed placement with 3072 pad words (`notes/fixed-placement.md`): the occupied blocks
-- follow from the data lengths, 59 at the key switch by its floor, and the queries and grinding
-- bits are the policy formulas read at `9e958c4c` (`policyBits_joinSplit2` and its siblings,
-- `policyBits_keySwitch`). The opening sites, the step list and the decoder readings are read at
-- `aebabca8`; the placement, the zero-coin rule and the public check come from the design. No
-- Rust revision on upstream `main` implements the fixed placement.
-- `finalRealGame_eq_keyRealGame` and `finalSimGame_eq_keySimGame` say the games of the `2^15`
-- headline are the generic games with two salted trees (`keyRealGame`, `keySimGame`) at `2^15`;
-- those games, the `2^15` headline and its chain stay because only the revisions with two salted
-- trees have that geometry.
-- BEGIN Hinoki ZK: statements generic in the geometry, statement layer
-- Game.lean
assert_axioms PQZcash.Hinoki.ZK.eventClose_iff_abs

/-! ## The ledger (`Ledger/Model.lean`) -/

assert_axioms PQZcash.Ledger.Model.heightsMonotone_of_heightsStep

/-! ## Effects (`Ledger/Effects.lean`) -/

assert_computable PQZcash.Ledger.Effects.positionedOutputs
assert_computable PQZcash.Ledger.Effects.blocksBefore
assert_computable PQZcash.Ledger.Effects.nonZeroSpends
assert_axioms PQZcash.Ledger.Effects.nodup_positioned
assert_axioms PQZcash.Ledger.Effects.mem_positioned_iff
assert_axioms PQZcash.Ledger.Effects.takeWhile_prefix_takeWhile
assert_axioms PQZcash.Ledger.Effects.blocksBefore_prefix_take

/-! ## Multi-pool balance integrity (`Ledger/Balance.lean`) -/

assert_computable PQZcash.Ledger.Balance.shieldedBalance
assert_computable PQZcash.Ledger.Balance.transparentBalance
assert_computable PQZcash.Ledger.Balance.issuanceTotal
assert_computable PQZcash.Ledger.Balance.removedTotal
assert_axioms PQZcash.Ledger.Balance.sum_creditsFrom_none
assert_computable PQZcash.Ledger.Balance.chainValuePoolBalance
assert_computable PQZcash.Ledger.Balance.blockEnd
assert_axioms PQZcash.Ledger.Balance.take_blockEnd
assert_axioms PQZcash.Ledger.Balance.sum_subsidy_take
assert_axioms PQZcash.Ledger.Balance.blocksBefore_eq_filter
assert_axioms PQZcash.Ledger.Balance.sum_feeDelta_blocksBefore
assert_axioms PQZcash.Ledger.Balance.sum_chainValuePoolBalances_eq_issuance
assert_axioms PQZcash.Ledger.Balance.chainValuePoolBalance_eq_shieldedBalance
assert_axioms PQZcash.Ledger.Balance.shieldedBalance_nonneg
assert_axioms PQZcash.Ledger.Balance.balanceIntegrityBefore_of_balanceSubset

/-! ## Balance-subset, from pinned spends (`Ledger/BalanceSubset.lean`) -/

assert_computable PQZcash.Ledger.BalanceSubset.collect
assert_computable PQZcash.Ledger.BalanceSubset.findRepeat
assert_computable PQZcash.Ledger.BalanceSubset.balanceSubsetOrBreak
assert_axioms PQZcash.Ledger.BalanceSubset.coe_map_le_of_injective
assert_axioms PQZcash.Ledger.BalanceSubset.coe_map_positioned_le
assert_axioms PQZcash.Ledger.BalanceSubset.injective_of_findRepeat_eq_none

/-! ## A path in a rehashed tree (`Ledger/Merkle.lean`) -/

assert_computable PQZcash.Vocabulary.RehashedTree.pathRoot
assert_computable PQZcash.Vocabulary.RehashedTree.treeRoot
assert_computable PQZcash.Ledger.Merkle.leafOrCollision +choice
assert_axioms PQZcash.Ledger.Merkle.nodePos_add
assert_axioms PQZcash.Ledger.Merkle.testBit_add
assert_axioms PQZcash.Ledger.Merkle.leafOrCollision

/-! ## Pinning a spend of the IronwoodJoinSplit (`Ledger/IronwoodJoinSplit.lean`) -/

assert_computable PQZcash.Vocabulary.IronwoodJoinSplit.NoteTuple.note +choice
assert_computable PQZcash.Vocabulary.IronwoodJoinSplit.Creation.note +choice
assert_computable PQZcash.Ledger.IronwoodJoinSplit.spentTuple +choice
assert_computable PQZcash.Ledger.IronwoodJoinSplit.createdTuple +choice
assert_computable PQZcash.Ledger.IronwoodJoinSplit.pinOrBreak +choice
assert_axioms PQZcash.Ledger.IronwoodJoinSplit.spentNote_cmx
assert_axioms PQZcash.Ledger.IronwoodJoinSplit.pinOrBreak
assert_computable PQZcash.Ledger.IronwoodJoinSplit.derivedKeys +choice
assert_computable PQZcash.Ledger.IronwoodJoinSplit.nullifierEqOrBreak +choice
assert_axioms PQZcash.Ledger.IronwoodJoinSplit.commitIvk_rivk
assert_axioms PQZcash.Ledger.IronwoodJoinSplit.nullifierEqOrBreak
assert_computable PQZcash.Ledger.IronwoodJoinSplit.actionNullifierEqOrBreak +choice
assert_axioms PQZcash.Ledger.IronwoodJoinSplit.actionNullifierEqOrBreak

/-! ## Key binding, ported from the Ironwood formalization (`Security/KeyBinding/Basic.lean`)

The entries are the Ironwood formalization's own, for the declarations ported. -/

assert_computable PQZcash.Vocabulary.RandomOracle.CollisionUpToSign.ofOpeningBreak +choice
assert_computable PQZcash.Vocabulary.RandomOracle.CollisionUpToSign.ofBreak +choice
assert_axioms PQZcash.Security.KeyBinding.Extractor.card_ivk_ge
assert_axioms PQZcash.Security.KeyBinding.commit_scalar_pm
assert_axioms PQZcash.Security.KeyBinding.rivk_eq_finalOracle
assert_axioms PQZcash.Security.KeyBinding.sameIvk_finalOracle_pm
assert_axioms PQZcash.Security.KeyBinding.openingBreak_finalOracle_pm
assert_axioms PQZcash.Security.KeyBinding.break_finalOracle_pm
assert_axioms PQZcash.Security.KeyBinding.residual_of_finalQuery_eq
assert_axioms PQZcash.Security.KeyBinding.nk_pinned
assert_axioms PQZcash.Security.KeyBinding.ak_pinned
assert_axioms PQZcash.Security.KeyBinding.qk_or_sk_pinned
assert_axioms PQZcash.Security.KeyBinding.collision_mem_shifted_pm

/-! ## Balance-subset for the Ironwood pool (`Ledger/IronwoodPool.lean`) -/

assert_computable PQZcash.Ledger.IronwoodPool.pinSpend +choice
assert_computable PQZcash.Ledger.IronwoodPool.pinAt +choice
assert_computable PQZcash.Ledger.IronwoodPool.repeatBreak +choice
assert_computable PQZcash.Ledger.IronwoodPool.balanceSubsetOrBreak +choice
assert_axioms PQZcash.Ledger.IronwoodPool.createdBefore_eq_append
assert_axioms PQZcash.Ledger.IronwoodPool.exists_anchor
assert_axioms PQZcash.Ledger.IronwoodPool.nf_ne
assert_axioms PQZcash.Ledger.IronwoodPool.action_positioned_ne
assert_axioms PQZcash.Ledger.IronwoodPool.balanceSubsetOrBreak

/-! ## The Ironwood pool in the model's ledger (`Ledger/IronwoodBalance.lean`) -/

assert_computable PQZcash.Ledger.IronwoodBalance.balanceSubsetOrBreak +choice
assert_computable PQZcash.Ledger.IronwoodBalance.ironwoodJoinSplitBundle +choice
assert_axioms PQZcash.Ledger.IronwoodBalance.Agrees.nonZeroSpends
assert_axioms PQZcash.Ledger.IronwoodBalance.Agrees.positionedOutputs
assert_axioms PQZcash.Ledger.IronwoodBalance.balanceSubsetOrBreak
assert_axioms PQZcash.Ledger.IronwoodBalance.ironwoodJoinSplitBundle_conserves
