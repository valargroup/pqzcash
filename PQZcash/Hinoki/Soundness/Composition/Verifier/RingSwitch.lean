import PQZcash.Hinoki.Soundness.Composition.Verifier
import PQZcash.Hinoki.Soundness.Composition.Verifier.Point
import PQZcash.Hinoki.Soundness.Composition.Verifier.RingSwitch.Claim

/-!
# The ties of the sixth stage, for the verifier

The composition's theorem for `Key.verify` takes the ties of each stage as one structure,
`StageTies`. For the sixth stage it is
`StageTies key A (sixthClasses P.counts) (ringSwitchWrongOf key A P)`: a class for each term of
the stage, the chance of each, and that a challenge of the stage in its set makes the log of the
game bad. This file builds it (`sixthTies`), from the ties of the classes that
`PQZcash/Hinoki/Soundness/Composition/Verifier/RingSwitch/` proves, from the tie of the one
class that it does not, and from one hypothesis that is named.

## The two halves

A challenge of the stage in its set (`Join.Hit`) is one of the binary circuit, or the scalar of
the batch, or one of the opening's sumcheck or of the trace packing.

* `binaryWrongOf`: the first two. Their classes are `BinaryCounts.classes`. `binaryTies` builds
  their ties: the point that batches the gates, the rounds over the products, the sacrifice,
  the join, the block of four and the scalar of the batch, from
  `Verifier/RingSwitch/Binary.lean`, around the tie of the weights of the bound bits
  (`weightsWrongOf`, `weightsClasses`), which it takes.
* `switchWrongOf`: the last. Its classes are `Counts.ringSwitch`. `switchTies` builds their
  ties: the rounds of the opening's sumcheck, the 128 weights of the trace packing and its last
  scalar, from `Verifier/RingSwitch/Switch.lean`.
* `ringSwitchTies`: the ties of the stage from the ties of the two halves.

## The readings

A reading is a computation with the oracles, for the log before a query and a state of the
transcript. The test of a block runs it before it samples the block. The two halves take that
it makes no query of a block (`Apart`), and that it is right where a block is first touched, or
an event happened (`BinaryHypotheses`, `SwitchHypotheses`). The events are the eight of
`pairEvents` and those of a list `extra`, each with the chance of a pair of queries.

* For the blocks of the sumcheck over the products it is the reading of the committed message.
  `sixthTies` takes `messageAt key`, which asks nothing, and for which it is proved
  (`reads_message`).
* For the blocks from the scalar of the batch on it is the reading of the message, of the claim
  of the BitZ reduction and of the weights of the bound bits. `sixthTies` takes `sixthReading`:
  `messageAt key`, the claim that `claimAsk key P` asks the oracles for, and a reading of the
  weights. `reads_sixthReading` proves it right from the three parts.

## What is proved, and what is not

`sixthTies`, `ringSwitchTies`, `binaryTies` and `switchTies` are proved from what they take.
That the state fixes the set of each family, that the stage's start is valid, that the proof of
work of the point that batches the gates has 64 bits at most, and the readings of the message
and of the claim are proved, and are no hypotheses now. The reading of the claim takes no order
of the fifth stage's queries and the sixth's: it asks the fifth stage's queries itself. It adds
one event of two queries, a context that was used before it was sampled
(`BitzTie.ContextGuess`).

`sixthTies` takes two things that are not proved.

* `WeightsRead`: the reading of the weights of the bound bits is right. They are answers of the
  keyed oracle to a seed, and they are in the log before a block only if the game asks for them
  first.
* The tie of the weights of the bound bits, which is not built: the composition has no class
  for them.

For a key without a binary circuit the two are met: `weightsRead_of_no_circuit` and
`weightsTiesOfNoCircuit`.
-/

namespace PQZcash.Hinoki.Composition.RingSwitchTie

open CompPoly CompPoly.Bytes CompPoly.DelimitedCodec
open PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Hinoki.RingSwitch PQZcash.Hinoki.RingSwitch.Join
open PQZcash.Hinoki.RingSwitch.Gates PQZcash.Hinoki.RingSwitch.Packing
open PQZcash.Hinoki.Composition.BitzTie (Runs stepQueries)
open scoped ENNReal NNReal NNRat

variable {O : blake3.Tables}

/-! ## The steps of an accepted stage are its own -/

/-- An accepted first part of the stage has one list of steps, and leaves one state. -/
theorem reduces_unique {setup : Setup} {arithmetic : Bitz.SumClaim}
    {first last last' : Bitz.Exchange} {reduced : Reduced} {binary binary' : Option BinarySteps}
    (h : Reduces O setup arithmetic first last reduced binary)
    (h' : Reduces O setup arithmetic first last' reduced binary') :
    binary = binary' ∧ last = last' := by
  cases binary with
  | none =>
    cases binary' with
    | none => exact ⟨rfl, h.2.1.trans h'.2.1.symm⟩
    | some b' =>
      have hran' : BinaryRan O setup arithmetic first last' reduced b' := h'
      exact absurd (h.1.symm.trans hran'.circuit) (by simp)
  | some b =>
    have hran : BinaryRan O setup arithmetic first last reduced b := h
    cases binary' with
    | none => exact absurd (h'.1.symm.trans hran.circuit) (by simp)
    | some b' =>
      have hran' : BinaryRan O setup arithmetic first last' reduced b' := h'
      obtain ⟨c, m, summed, weights, weighed, beta⟩ := b
      obtain ⟨c', m', summed', weights', weighed', beta'⟩ := b'
      have hc : c = c' := Option.some.inj (hran.circuit.symm.trans hran'.circuit)
      subst hc
      have hsum := hran.sumcheck.symm.trans hran'.sumcheck
      rw [Except.ok.injEq, Prod.mk.injEq] at hsum
      dsimp only at hsum
      obtain ⟨hm, hsummed⟩ := hsum
      subst hm hsummed
      have hbind := hran.bindings.symm.trans hran'.bindings
      rw [Except.ok.injEq, Prod.mk.injEq] at hbind
      dsimp only at hbind
      obtain ⟨hweights, hweighed⟩ := hbind
      subst hweights hweighed
      have hscalar := hran.scalar.symm.trans hran'.scalar
      rw [Except.ok.injEq, Prod.mk.injEq] at hscalar
      dsimp only at hscalar
      obtain ⟨hbeta, hlast⟩ := hscalar
      subst hbeta hlast
      exact ⟨rfl, rfl⟩

/-- **An accepted stage has one list of steps.** -/
theorem steps_eq_of_ran {setup : Setup} {arithmetic : Bitz.SumClaim} {first : Bitz.Exchange}
    {output : Output} {s s' : Steps} (h : Ran O setup arithmetic first output s)
    (h' : Ran O setup arithmetic first output s') : s = s' := by
  obtain ⟨binary, batched, rounds, folded, traced, last⟩ := s
  obtain ⟨binary', batched', rounds', folded', traced', last'⟩ := s'
  obtain ⟨hbinary, hbatched⟩ := reduces_unique h.reduces h'.reduces
  dsimp only at hbinary hbatched
  subst hbinary hbatched
  have hrounds := h.rounds.symm.trans h'.rounds
  rw [Except.ok.injEq, Prod.mk.injEq] at hrounds
  dsimp only at hrounds
  obtain ⟨hr, hfolded⟩ := hrounds
  subst hr hfolded
  have htrace := h.trace.symm.trans h'.trace
  rw [Except.ok.injEq, Prod.mk.injEq] at htrace
  dsimp only at htrace
  obtain ⟨-, htraced⟩ := htrace
  subst htraced
  have hcontext := h.context.symm.trans h'.context
  rw [Except.ok.injEq, Prod.mk.injEq] at hcontext
  dsimp only at hcontext
  obtain ⟨-, hlast⟩ := hcontext
  subst hlast
  rfl

/-- **The steps of an accepted stage for a key ask queries of the stage**, whichever way the
steps are given. -/
theorem asks_of_ran {key : Key} {setup : Setup} (hsetup : key.ringSwitchSetup? = some setup)
    {reduction : Bitz.Reduction} {proof : Proof} {output : Output}
    (h : (key.ringSwitch reduction proof).runTables O = some (.ok output)) {steps : Steps}
    (hran : Ran O setup reduction.claim
      (start reduction.exchange.context proof setup.grid key.frame key.relation.compactWork)
      output steps) :
    Asks O ((key.ringSwitch reduction proof).queries O) setup reduction.claim
      (start reduction.exchange.context proof setup.grid key.frame key.relation.compactWork)
      output steps := by
  obtain ⟨setup', steps', hsetup', hasks⟩ := asks_of_ringSwitch h
  rw [hsetup, Option.some.injEq] at hsetup'
  subst hsetup'
  rw [steps_eq_of_ran hran hasks.ran]
  exact hasks

/-! ## The two halves of the stage -/

variable {key : Key} {A : Adversary}

/-- **A challenge of the binary circuit is in its set, or the scalar of the batch is**, for the
committed message of the run: the first two cases of `Join.Hit`. -/
noncomputable def binaryWrongOf (key : Key) (A : Adversary) (P : KeyParts key)
    (O : blake3.Tables) (s : Stages) : Prop :=
  ∃ steps : Steps,
    Ran O P.setup s.reduction.claim
        (start s.reduction.exchange.context s.proof P.setup.grid key.frame
          key.relation.compactWork)
        s.switched steps
      ∧ ∃ b, steps.binary = some b
        ∧ (Gates.Hit b.circuit
            (bitsOf P.setup.masks.witnessWords (wordOf (messageOfRun key A O)))
            (fun k => masksOf P.setup.masks.witnessWords (wordOf (messageOfRun key A O))
              (P.setup.masks.gkr.words + k))
            b.messages b.weights
          ∨ b.beta ∈ batchSet P.setup s.reduction.claim (b.claim P.setup.masks.gkr.words)
            (bitsOf P.setup.masks.witnessWords (wordOf (messageOfRun key A O)))
            (masksOf P.setup.masks.witnessWords (wordOf (messageOfRun key A O))))

/-- **A challenge of the opening's sumcheck or of the trace packing is in its set**, for the
committed message of the run: the last case of `Join.Hit`. -/
noncomputable def switchWrongOf (key : Key) (A : Adversary) (P : KeyParts key)
    (O : blake3.Tables) (s : Stages) : Prop :=
  ∃ steps : Steps,
    Ran O P.setup s.reduction.claim
        (start s.reduction.exchange.context s.proof P.setup.grid key.frame
          key.relation.compactWork)
        s.switched steps
      ∧ SwitchHit (dualBasis (· * ·)) P.setup s.switched.reduced.batched steps.rounds
        s.switched.trace (messageOfRun key A O)

/-- A run that went wrong for some ways and events went wrong for more. -/
theorem breaks_mono {ways ways' : List Way} {pairs pairs' : List (blake3.Log → Prop)}
    {log : blake3.Log} (h : Breaks ways pairs log) (hways : ∀ w ∈ ways, w ∈ ways')
    (hpairs : ∀ B ∈ pairs, B ∈ pairs') : Breaks ways' pairs' log := by
  rcases h with ⟨w, hw, hbad⟩ | ⟨B, hB, hevent⟩
  · exact Or.inl ⟨w, hways w hw, hbad⟩
  · exact Or.inr ⟨B, hpairs B hB, hevent⟩

/-- **The ties of the sixth stage, from those of its two halves.** The classes of the stage are
those of the binary circuit and then those of the ring switch, and a challenge of the stage in
its set is one of the first half or one of the second. The events of the second half are among
those of the first, so that none is counted twice. -/
noncomputable def ringSwitchTies (P : KeyParts key)
    (binary : StageTies key A ((P.counts.binary.map BinaryCounts.classes).getD [])
      (binaryWrongOf key A P))
    (switch : StageTies key A P.counts.ringSwitch (switchWrongOf key A P))
    (hswitch : ∀ B ∈ switch.extra, B ∈ binary.extra) :
    StageTies key A (sixthClasses P.counts) (ringSwitchWrongOf key A P) where
  ways := binary.ways ++ switch.ways
  terms_eq := by
    rw [List.map_append, binary.terms_eq, switch.terms_eq, sixthClasses, Class.terms_append]
  le := fun w hw {_} hq =>
    (List.mem_append.mp hw).elim (fun h => binary.le w h hq) (fun h => switch.le w h hq)
  extra := binary.extra
  extra_le := binary.extra_le
  bad := by
    rintro O s hrun ⟨steps, hran, hhit⟩
    cases hhit with
    | gates b hb h =>
      exact breaks_mono (binary.bad O s hrun ⟨steps, hran, b, hb, Or.inl h⟩)
        (fun w hw => List.mem_append_left _ hw) fun B hB => hB
    | batch b hb h =>
      exact breaks_mono (binary.bad O s hrun ⟨steps, hran, b, hb, Or.inr h⟩)
        (fun w hw => List.mem_append_left _ hw) fun B hB => hB
    | switch h =>
      refine breaks_mono (switch.bad O s hrun ⟨steps, hran, h⟩)
        (fun w hw => List.mem_append_right _ hw) fun B hB => ?_
      rcases List.mem_append.mp hB with hB | hB
      · exact List.mem_append_left _ hB
      · exact List.mem_append_right _ (hswitch B hB)

/-! ## The ties of the ring switch -/

/-- **What the ties of the ring switch take, and is not proved**, for a reading of what the
transcript does not hold, and a list of events beyond the eight of two queries. -/
structure SwitchHypotheses (key : Key) (A : Adversary) (P : KeyParts key)
    (reading : blake3.Log → Transcript → Blake3Comp Reading)
    (extra : List (blake3.Log → Prop)) : Prop where
  /-- The reading is right where a block after the first part of the stage is first touched, in
  the log of the game that asks for the binding points first: it gives the committed message of
  the run, the claim of the BitZ reduction, and the weights of the bound bits that the stage
  read. Or one of the events happened. -/
  reads : ∀ (O : blake3.Tables) (s : Stages),
    s.Run O key (A.runTables O).1 (A.runTables O).2 → ∀ steps : Steps,
      Ran O P.setup s.reduction.claim
          (start s.reduction.exchange.context s.proof P.setup.grid key.frame
            key.relation.compactWork)
          s.switched steps →
        Reads (pointsFirst key A) O reading steps.batched.transcript
            ⟨messageOfRun key A O, s.reduction.claim, weightsOf steps.binary⟩
          ∨ ∃ B ∈ pairEvents ++ extra, B (logOf key A O)

/-- **The ties of the ring switch**: the classes of the rounds of the opening's sumcheck, of the
128 weights of the trace packing and of its last scalar, with the chance of each, and that a
challenge of the second part of the stage in its set makes the log bad in one of them, or is one
of the events. It takes a reading that makes no query of a block, `SwitchHypotheses`, and the
chance of each event beyond the eight. -/
noncomputable def switchTies (P : KeyParts key)
    (reading : blake3.Log → Transcript → Blake3Comp Reading) (hapart : Apart reading)
    (extra : List (blake3.Log → Prop))
    (hextra : ∀ B ∈ extra, ∀ {q : Blake3Oracle → ℕ}, (pointsFirst key A).QueryBound q →
      ((pointsFirst key A).runRandom []).toOuterMeasure {y | B y.2}
        ≤ bound (pairError (∑ i, q i)))
    (h : SwitchHypotheses key A P reading extra) :
    StageTies key A P.counts.ringSwitch (switchWrongOf key A P) where
  ways := ((List.range P.setup.grid.logBits).map fun j =>
      (roundBlocks P.setup j).workWay reading 1 2)
    ++ [(deltaBlocks P.setup).workWay reading 128 128, (etaBlocks P.setup).workWay reading 1 1]
  terms_eq := by
    have hrounds : ((List.range P.setup.grid.logBits).map fun j =>
        (roundBlocks P.setup j).workWay reading 1 2).map Way.term
        = List.replicate P.setup.grid.logBits (Term.block 1 2) :=
      List.eq_replicate_iff.mpr ⟨by simp, fun t ht => by
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ht
        obtain ⟨j, -, rfl⟩ := List.mem_map.mp hw
        rfl⟩
    rw [List.map_append, hrounds]
    rfl
  le := by
    intro w hw q hq
    rcases List.mem_append.mp hw with hw | hw
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw
      exact roundWay_le (fixed_roundBlocks P.setup j) hapart hq
    · rcases List.mem_cons.mp hw with rfl | hw
      · exact deltaWay_le (fixed_deltaBlocks P.setup) hapart hq
      · rw [List.mem_singleton.mp hw]
        exact etaWay_le (fixed_etaBlocks P.setup) hapart hq
  extra := extra
  extra_le := hextra
  bad := by
    rintro O s hrun ⟨steps, hran, hhit⟩
    have hasks := asks_of_ran P.setup_eq hrun.switched hran
    have hQ : ∀ x ∈ (key.ringSwitch s.reduction s.proof).queries O,
        x ∈ (pointsFirst key A).queries O := by
      intro x hx
      refine mem_queries_pointsFirst key A O (mem_queries_game key A O ?_)
      rw [hrun.queries_verify]
      exact List.mem_append_left _ (List.mem_append_right _ hx)
    have hpairs : ∀ B ∈ pairEvents, B ∈ pairEvents ++ extra :=
      fun B hB => List.mem_append_left _ hB
    rcases h.reads O s hrun steps hran with hreads | hevent
    · have hcontext : (start s.reduction.exchange.context s.proof P.setup.grid key.frame
          key.relation.compactWork).transcript.context ≠ .openingWork := by
        show Context.ringSwitch ≠ Context.openingWork
        decide
      rcases bad_of_switchHit hasks hQ (valid_start_of_run hrun _ _ _ _) hcontext reading hreads
          hhit with
        ⟨j, hj, hbad⟩ | hbad | hbad | hguess | hcollision
      · exact Or.inl ⟨_, List.mem_append_left _
          (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩), hbad⟩
      · exact Or.inl ⟨_, List.mem_append_right _ List.mem_cons_self, hbad⟩
      · exact Or.inl ⟨_, List.mem_append_right _
          (List.mem_cons_of_mem _ List.mem_cons_self), hbad⟩
      · exact Or.inr ⟨WorkGuess, hpairs _ (List.mem_cons_of_mem _ List.mem_cons_self), hguess⟩
      · exact Or.inr ⟨_, hpairs _ List.mem_cons_self, hcollision⟩
    · exact Or.inr hevent

/-! ## The ties of the binary circuit -/

/-- **The weights of the bound bits are in their hyperplane**, for the committed message of the
run: the last case of `Gates.Hit`. -/
noncomputable def weightsWrongOf (key : Key) (A : Adversary) (P : KeyParts key)
    (O : blake3.Tables) (s : Stages) : Prop :=
  ∃ steps : Steps,
    Ran O P.setup s.reduction.claim
        (start s.reduction.exchange.context s.proof P.setup.grid key.frame
          key.relation.compactWork)
        s.switched steps
      ∧ ∃ b, steps.binary = some b
        ∧ (fun t : Fin (boundList b.circuit).length => b.weights.getD t 0)
          ∈ hyperplane
            (differences b.circuit
              (bitsOf P.setup.masks.witnessWords (wordOf (messageOfRun key A O))))
            (joinedGap b.circuit
                (bitsOf P.setup.masks.witnessWords (wordOf (messageOfRun key A O)))
                (binaryMasks P.setup (messageOfRun key A O)) b.messages.point b.messages.linear
                b.messages.layer
              + ∑ i : Fin 4, b.messages.batch.getD i 0
                * checkValues b.messages.linear b.messages.layer
                  (binaryMasks P.setup (messageOfRun key A O)) i)

/-- The class of the weights of the bound bits, for a key: one, with the term of one field
element, for a binary circuit that is placed apart, and none for another key. -/
def weightsClasses (P : KeyParts key) : List Class :=
  (P.setup.circuit.map fun c =>
    [(⟨if c.placement.isSome then 1 else 0, Term.bytes16 1⟩ : Class)]).getD []

/-- **What the ties of the binary circuit take, and is not proved**, for a reading of the
message, a reading of what else the transcript does not hold, and a list of events beyond the
eight of two queries. -/
structure BinaryHypotheses (key : Key) (A : Adversary) (P : KeyParts key)
    (message : blake3.Log → Transcript → Blake3Comp (List F128))
    (reading : blake3.Log → Transcript → Blake3Comp Reading)
    (extra : List (blake3.Log → Prop)) : Prop where
  /-- The reading of the message is right where a block of the stage is first touched, in the
  log of the game that asks for the binding points first, or one of the events happened. -/
  reads : ∀ (O : blake3.Tables) (s : Stages),
    s.Run O key (A.runTables O).1 (A.runTables O).2 →
      Reads (pointsFirst key A) O message
          (start s.reduction.exchange.context s.proof P.setup.grid key.frame
            key.relation.compactWork).transcript (messageOfRun key A O)
        ∨ ∃ B ∈ pairEvents ++ extra, B (logOf key A O)
  /-- The reading is right before the first query of a block after the weights of the bound
  bits: it gives the committed message, the claim of the BitZ reduction and those weights. Or
  one of the events happened. -/
  readsBatch : ∀ (O : blake3.Tables) (s : Stages),
    s.Run O key (A.runTables O).1 (A.runTables O).2 → ∀ steps : Steps,
      Ran O P.setup s.reduction.claim
          (start s.reduction.exchange.context s.proof P.setup.grid key.frame
            key.relation.compactWork)
          s.switched steps →
        ∀ b, steps.binary = some b →
          Reads (pointsFirst key A) O reading b.weighed.transcript
              ⟨messageOfRun key A O, s.reduction.claim, b.weights⟩
            ∨ ∃ B ∈ pairEvents ++ extra, B (logOf key A O)

/-- The ways of the binary circuit's classes, for a circuit, around those of the weights of the
bound bits: the point that batches the gates, if it has a coordinate, the rounds over the
products, the sacrifice, the join, the block of four, the weights, and the scalar of the
batch. -/
noncomputable def binaryWays (setup : Setup) (c : Circuit)
    (message : blake3.Log → Transcript → Blake3Comp (List F128))
    (reading : blake3.Log → Transcript → Blake3Comp Reading) (weights : List Way) : List Way :=
  (if arity c.gates = 0 then []
    else [(gatesBlocks setup c).workWay message (arity c.gates) (arity c.gates)])
    ++ ((List.range (arity c.products)).map fun j => (productBlocks setup c j).workWay message 1 2)
    ++ [(tauBlocks setup c).workWay message 1 1, (joinBlocks setup c).workWay message 1 2,
      (fourBlocks setup c).workWay message 4 1]
    ++ weights ++ [(betaBlocks setup c).plainWay reading 1 1]

/-- **The ties of the binary circuit's classes**, from the tie of the weights of the bound bits:
a class for each term of `BinaryCounts.classes`, the chance of each, and that a challenge of the
sumcheck over the products or the scalar of the batch in its set makes the log bad in one of
them, or is one of the events. It takes two readings that make no query of a block,
`BinaryHypotheses`, the chance of each event beyond the eight, and the ties of the weights of
the bound bits, which are not built. -/
noncomputable def binaryTies (P : KeyParts key)
    (message : blake3.Log → Transcript → Blake3Comp (List F128))
    (reading : blake3.Log → Transcript → Blake3Comp Reading) (hmessage : Apart message)
    (hreading : Apart reading) (extra : List (blake3.Log → Prop))
    (hextra : ∀ B ∈ extra, ∀ {q : Blake3Oracle → ℕ}, (pointsFirst key A).QueryBound q →
      ((pointsFirst key A).runRandom []).toOuterMeasure {y | B y.2}
        ≤ bound (pairError (∑ i, q i)))
    (h : BinaryHypotheses key A P message reading extra)
    (weights : StageTies key A (weightsClasses P) (weightsWrongOf key A P)) :
    StageTies key A ((P.counts.binary.map BinaryCounts.classes).getD [])
      (binaryWrongOf key A P) where
  ways := (P.setup.circuit.map fun c =>
    binaryWays P.setup c message reading weights.ways).getD []
  terms_eq := by
    have hterms := weights.terms_eq
    unfold KeyParts.counts
    cases hc : P.setup.circuit with
    | none => rfl
    | some c =>
      have hclasses : weightsClasses P
          = [(⟨if c.placement.isSome then 1 else 0, Term.bytes16 1⟩ : Class)] := by
        unfold weightsClasses
        rw [hc]
        rfl
      have hweights := hterms.trans (congrArg Class.terms hclasses)
      have hrounds : ((List.range (arity c.products)).map fun j =>
          (productBlocks P.setup c j).workWay message 1 2).map Way.term
          = List.replicate (arity c.products) (Term.block 1 2) :=
        List.eq_replicate_iff.mpr ⟨by simp, fun t ht => by
          obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ht
          obtain ⟨j, -, rfl⟩ := List.mem_map.mp hw
          rfl⟩
      simp only [Option.map_some, Option.getD_some, binaryWays, List.map_append, hrounds,
        hweights]
      by_cases hzero : arity c.gates = 0
      · simp [hzero, Class.terms, BinaryCounts.classes]
        exact ⟨rfl, rfl, rfl, rfl⟩
      · simp [hzero, Class.terms, BinaryCounts.classes]
        exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  le := by
    intro w hw q hq
    cases hc : P.setup.circuit with
    | none =>
      rw [hc] at hw
      cases hw
    | some c =>
      rw [hc] at hw
      simp only [Option.map_some, Option.getD_some, binaryWays, List.mem_append] at hw
      rcases hw with (((hw | hw) | hw) | hw) | hw
      · split at hw
        · cases hw
        · rw [List.mem_singleton.mp hw]
          exact Blocks.workWay_le (fixed_gatesBlocks P.setup c) (dense_gatesBlocks P.setup c)
            (work_of_ringSwitchSetup? P.setup_eq hc) hmessage hq
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw
        exact Blocks.workWay_le (fixed_productBlocks P.setup c j)
          (dense_productBlocks P.setup c j) (by decide) hmessage hq
      · rcases List.mem_cons.mp hw with rfl | hw
        · exact Blocks.workWay_le (fixed_tauBlocks P.setup c) (dense_tauBlocks P.setup c)
            (by decide) hmessage hq
        · rcases List.mem_cons.mp hw with rfl | hw
          · exact Blocks.workWay_le (fixed_joinBlocks P.setup c) (dense_joinBlocks P.setup c)
              (by decide) hmessage hq
          · rw [List.mem_singleton.mp hw]
            exact Blocks.workWay_le (fixed_fourBlocks P.setup c) (dense_fourBlocks P.setup c)
              (by decide) hmessage hq
      · exact weights.le w hw hq
      · rw [List.mem_singleton.mp hw]
        exact Blocks.plainWay_le (fixed_betaBlocks P.setup c) (dense_betaBlocks P.setup c)
          hreading hq
  extra := weights.extra ++ extra
  extra_le := fun B hB {_} hq =>
    (List.mem_append.mp hB).elim (fun hB => weights.extra_le B hB hq) fun hB => hextra B hB hq
  bad := by
    rintro O s hrun ⟨steps, hran, b, hb, hhit⟩
    have hasks := asks_of_ran P.setup_eq hrun.switched hran
    have hc := (hran.binaryRan hb).circuit
    have hQ : ∀ x ∈ (key.ringSwitch s.reduction s.proof).queries O,
        x ∈ (pointsFirst key A).queries O := by
      intro x hx
      refine mem_queries_pointsFirst key A O (mem_queries_game key A O ?_)
      rw [hrun.queries_verify]
      exact List.mem_append_left _ (List.mem_append_right _ hx)
    have hcontext : (start s.reduction.exchange.context s.proof P.setup.grid key.frame
        key.relation.compactWork).transcript.context ≠ .openingWork := by
      show Context.ringSwitch ≠ Context.openingWork
      decide
    have hpairs : ∀ B ∈ pairEvents, B ∈ pairEvents ++ (weights.extra ++ extra) :=
      fun B hB => List.mem_append_left _ hB
    have hmore : ∀ B ∈ pairEvents ++ extra, B ∈ pairEvents ++ (weights.extra ++ extra) :=
      fun B hB => (List.mem_append.mp hB).elim (fun hB => List.mem_append_left _ hB)
        fun hB => List.mem_append_right _ (List.mem_append_right _ hB)
    have hless : ∀ B ∈ pairEvents ++ weights.extra, B ∈ pairEvents ++ (weights.extra ++ extra) :=
      fun B hB => (List.mem_append.mp hB).elim (fun hB => List.mem_append_left _ hB)
        fun hB => List.mem_append_right _ (List.mem_append_left _ hB)
    have hways : ∀ w ∈ binaryWays P.setup b.circuit message reading weights.ways,
        w ∈ (P.setup.circuit.map fun c =>
          binaryWays P.setup c message reading weights.ways).getD [] := by
      intro w hw
      rw [hc]
      exact hw
    rcases hhit with hgates | hbatch
    · rcases h.reads O s hrun with hreads | ⟨B, hB, hevent⟩
      · rcases bad_of_gatesHit hasks hQ (valid_start_of_run hrun _ _ _ _) hcontext message
            hreads hb hgates
          with ⟨hzero, hbad⟩ | ⟨j, hj, hbad⟩ | hbad | hbad | hbad | hbind | hguess | hcollision
        · refine Or.inl ⟨_, hways _ ?_, hbad⟩
          simp [binaryWays, hzero]
        · refine Or.inl ⟨_, hways _ ?_, hbad⟩
          simp only [binaryWays, List.mem_append]
          exact Or.inl (Or.inl (Or.inl (Or.inr
            (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩))))
        · refine Or.inl ⟨_, hways _ ?_, hbad⟩
          simp [binaryWays]
        · refine Or.inl ⟨_, hways _ ?_, hbad⟩
          simp [binaryWays]
        · refine Or.inl ⟨_, hways _ ?_, hbad⟩
          simp [binaryWays]
        · refine breaks_mono (weights.bad O s hrun ⟨steps, hran, b, hb, hbind⟩)
            (fun w hw => hways w ?_) hless
          simp only [binaryWays, List.mem_append]
          exact Or.inl (Or.inr hw)
        · exact Or.inr ⟨WorkGuess, hpairs _ (List.mem_cons_of_mem _ List.mem_cons_self), hguess⟩
        · exact Or.inr ⟨_, hpairs _ List.mem_cons_self, hcollision⟩
      · exact Or.inr ⟨B, hmore B hB, hevent⟩
    · rcases h.readsBatch O s hrun steps hran b hb with hreads | ⟨B, hB, hevent⟩
      · refine Or.inl ⟨_, hways _ ?_,
          bad_of_batchHit hasks hQ (valid_start_of_run hrun _ _ _ _) reading hb hreads hbatch⟩
        simp [binaryWays]
      · exact Or.inr ⟨B, hmore B hB, hevent⟩

/-! ## The reading of the stage -/

/-- **The reading of the sixth stage**, for the log before a query and a state of the ring
switch's transcript: the message that the log gives the state's commitment, the claim of the
BitZ reduction, which the reading asks the oracles for from the start that the state holds
(`claimAsk`), and a reading of the weights of the bound bits. -/
noncomputable def sixthReading (key : Key) (P : KeyParts key)
    (weightsAt : blake3.Log → Transcript → Array F128) (before : blake3.Log)
    (t : Transcript) : Blake3Comp Reading :=
  claimAsk key P before t >>= fun claim =>
    Pure.pure ⟨messageAt key before t, claim, weightsAt before t⟩

/-- The reading of the sixth stage asks for no sample of a block of its state. -/
theorem apart_sixthReading (key : Key) (P : KeyParts key)
    (weightsAt : blake3.Log → Transcript → Array F128) :
    Apart (sixthReading key P weightsAt) := by
  intro count before t x hreach
  rcases reaches_bind hreach with h | ⟨claim, h⟩
  · exact apart_claimAsk key P count before t x h
  · exact absurd h (not_reaches_pure _ _)

/-- **What the ties of the sixth stage take of the weights of the bound bits**: a reading of
them from the log is right where a block after them is first touched, or one of the events
happened. The weights are the keyed oracle's answers for a seed that the transcript samples, so
they are in the log before a block only if the game asks for them first. -/
structure WeightsRead (key : Key) (A : Adversary) (P : KeyParts key)
    (weightsAt : blake3.Log → Transcript → Array F128) (extra : List (blake3.Log → Prop)) :
    Prop where
  /-- The reading gives the weights that the stage read, where the block of the scalar of the
  batch is first touched. -/
  batch : ∀ (O : blake3.Tables) (s : Stages),
    s.Run O key (A.runTables O).1 (A.runTables O).2 → ∀ steps : Steps,
      Ran O P.setup s.reduction.claim
          (start s.reduction.exchange.context s.proof P.setup.grid key.frame
            key.relation.compactWork)
          s.switched steps →
        ∀ b, steps.binary = some b →
          Reads (pointsFirst key A) O
              (fun before t => (Pure.pure (weightsAt before t) : Blake3Comp (Array F128)))
              b.weighed.transcript b.weights
            ∨ ∃ B ∈ pairEvents ++ extra, B (logOf key A O)
  /-- The reading gives the weights that the stage read, where a block after the first part of
  the stage is first touched. -/
  switch : ∀ (O : blake3.Tables) (s : Stages),
    s.Run O key (A.runTables O).1 (A.runTables O).2 → ∀ steps : Steps,
      Ran O P.setup s.reduction.claim
          (start s.reduction.exchange.context s.proof P.setup.grid key.frame
            key.relation.compactWork)
          s.switched steps →
        Reads (pointsFirst key A) O
            (fun before t => (Pure.pure (weightsAt before t) : Blake3Comp (Array F128)))
            steps.batched.transcript (weightsOf steps.binary)
          ∨ ∃ B ∈ pairEvents ++ extra, B (logOf key A O)

/-- The first part of an accepted stage keeps the transcript. -/
theorem kept_batched {setup : Setup} {arithmetic : Bitz.SumClaim} {first : Bitz.Exchange}
    {output : Output} {steps : Steps} (hran : Ran O setup arithmetic first output steps) :
    Kept first steps.batched :=
  keeps_firstLead setup arithmetic O first _ steps.batched (firstLead_of_reduces hran.reduces)

/-- The sumcheck over the products and the weights of the bound bits keep the transcript. -/
theorem kept_weighed {setup : Setup} {arithmetic : Bitz.SumClaim} {first : Bitz.Exchange}
    {output : Output} {steps : Steps} (hran : Ran O setup arithmetic first output steps)
    {b : BinarySteps} (hb : steps.binary = some b) : Kept first b.weighed :=
  (keeps_binaryExchange _ _ O first _ _ (hran.binaryRan hb).sumcheck).trans
    (keeps_bindingStep _ O _ _ _ (hran.binaryRan hb).bindings)

/-- **The reading of the stage is right where a block is first touched**, or one of the events
happened, if the reading of the weights is right. The message is read from the commitment that
the state holds, and the claim is asked for from the start of the fifth stage that it holds.
The events are the eight of two queries, a context that was used before it was sampled, and
those of the reading of the weights. -/
theorem reads_sixthReading (P : KeyParts key) (hdomain : key.header.domain.length < 2 ^ 64)
    {weightsAt : blake3.Log → Transcript → Array F128} {extra : List (blake3.Log → Prop)}
    {s : Stages} (hrun : s.Run O key (A.runTables O).1 (A.runTables O).2) {from' : Transcript}
    (hcontext : from'.context = .ringSwitch)
    (hprefix : (start s.reduction.exchange.context s.proof P.setup.grid key.frame
      key.relation.compactWork).transcript.history <+: from'.history) {weights : Array F128}
    (hweights : Reads (pointsFirst key A) O
        (fun before t => (Pure.pure (weightsAt before t) : Blake3Comp (Array F128))) from'
        weights
      ∨ ∃ B ∈ pairEvents ++ extra, B (logOf key A O)) :
    Reads (pointsFirst key A) O (sixthReading key P weightsAt) from'
        ⟨messageOfRun key A O, s.reduction.claim, weights⟩
      ∨ ∃ B ∈ pairEvents ++ (BitzTie.ContextGuess :: extra), B (logOf key A O) := by
  by_cases hevent : ∃ B ∈ pairEvents ++ (BitzTie.ContextGuess :: extra), B (logOf key A O)
  · exact Or.inr hevent
  have hm := (reads_message (A := A) P.policy_eq hrun.decodes s.reduction.exchange.context
    P.setup.grid key.frame key.relation.compactWork hcontext hprefix).resolve_right
      fun ⟨B, hB, h⟩ => hevent ⟨B, List.mem_append_left _ hB, h⟩
  have hc := (reads_claim P hdomain hrun hcontext hprefix).resolve_right fun ⟨B, hB, h⟩ =>
    hevent ⟨B, (List.mem_append.mp hB).elim (fun hB => List.mem_append_left _ hB)
      fun hB => List.mem_append_right _ (by
        rw [List.mem_singleton.mp hB]
        exact List.mem_cons_self), h⟩
  have hw := hweights.resolve_right fun ⟨B, hB, h⟩ =>
    hevent ⟨B, (List.mem_append.mp hB).elim (fun hB => List.mem_append_left _ hB)
      fun hB => List.mem_append_right _ (List.mem_cons_of_mem _ hB), h⟩
  refine Or.inl ⟨fun t nonce count ht hcx hp after x before hlog htouch => ?_,
    fun u count hu hcx hp after x before hlog hx => ?_⟩
  · have hmessage : messageAt key before (afterWork t nonce) = messageOfRun key A O :=
      (hm.work t nonce count ht hcx hp after x before hlog htouch).1
    have hread : weightsAt before (afterWork t nonce) = weights :=
      (hw.work t nonce count ht hcx hp after x before hlog htouch).1
    refine Answers.bind (hc.work t nonce count ht hcx hp after x before hlog htouch)
      (Answers.pure _ _ ?_)
    rw [hmessage, hread]
  · have hmessage : messageAt key before u = messageOfRun key A O :=
      (hm.plain u count hu hcx hp after x before hlog hx).1
    have hread : weightsAt before u = weights :=
      (hw.plain u count hu hcx hp after x before hlog hx).1
    refine Answers.bind (hc.plain u count hu hcx hp after x before hlog hx)
      (Answers.pure _ _ ?_)
    rw [hmessage, hread]

/-! ## A key without a binary circuit -/

/-- An accepted stage of a key without a binary circuit has no steps for one. -/
theorem binary_eq_none {setup : Setup} {arithmetic : Bitz.SumClaim} {first : Bitz.Exchange}
    {output : Output} {steps : Steps} (hran : Ran O setup arithmetic first output steps)
    (hnone : setup.circuit = none) : steps.binary = none := by
  cases hb : steps.binary with
  | none => rfl
  | some b => exact absurd ((hran.binaryRan hb).circuit.symm.trans hnone) (by simp)

/-- **A key without a binary circuit has no weights of bound bits to read**: `WeightsRead` holds
of the reading that gives none, with no event. So the hypothesis can be met. -/
theorem weightsRead_of_no_circuit (P : KeyParts key) (hnone : P.setup.circuit = none)
    (extra : List (blake3.Log → Prop)) :
    WeightsRead key A P (fun _ _ => weightsOf none) extra where
  batch := fun _ _ _ _ hran _ hb =>
    absurd ((binary_eq_none hran hnone).symm.trans hb) (by simp)
  switch := fun _ _ _ _ hran => Or.inl (by
    rw [binary_eq_none hran hnone]
    exact ⟨fun _ _ _ _ _ _ _ _ _ _ _ => Answers.pure _ _ rfl,
      fun _ _ _ _ _ _ _ _ _ _ => Answers.pure _ _ rfl⟩)

/-- **The tie of the weights of the bound bits, for a key without a binary circuit**: it has no
class, and no run of it reads such weights. -/
noncomputable def weightsTiesOfNoCircuit (P : KeyParts key) (hnone : P.setup.circuit = none) :
    StageTies key A (weightsClasses P) (weightsWrongOf key A P) where
  ways := []
  terms_eq := by
    unfold weightsClasses
    rw [hnone]
    rfl
  le := fun _ hw => by cases hw
  extra := []
  extra_le := fun _ hB => by cases hB
  bad := by
    rintro O s hrun ⟨steps, hran, b, hb, -⟩
    exact absurd ((binary_eq_none hran hnone).symm.trans hb) (by simp)

/-! ## The ties of the stage -/

/-- The events that the sixth stage adds have the chance of two answers that agree: a context
that was used before it was sampled, and those that are given with that chance. -/
theorem contextGuess_cons_le {extra : List (blake3.Log → Prop)}
    (hextra : ∀ B ∈ extra, ∀ {q : Blake3Oracle → ℕ}, (pointsFirst key A).QueryBound q →
      ((pointsFirst key A).runRandom []).toOuterMeasure {y | B y.2}
        ≤ bound (pairError (∑ i, q i))) :
    ∀ B ∈ BitzTie.ContextGuess :: extra, ∀ {q : Blake3Oracle → ℕ},
      (pointsFirst key A).QueryBound q →
      ((pointsFirst key A).runRandom []).toOuterMeasure {y | B y.2}
        ≤ bound (pairError (∑ i, q i)) := by
  intro B hB q hq
  rcases List.mem_cons.mp hB with rfl | hB
  · exact BitzTie.contextGuess_le hq
  · exact hextra B hB hq

/-- **The ties of the sixth stage.** The stage's entry of the verifier's theorem, for a key
whose domain is shorter than `2 ^ 64` bytes: a class for each term of the stage's classes, the
chance of each, and that a challenge of the stage in its set, for the committed message of the
run, makes the log of the game that asks for the binding points first bad in a class, or is one
of the events. It is built from the ties of nine of the stage's ten kinds of class, at the
reading `sixthReading`. It takes the tie of the tenth, the weights of the bound bits, and one
hypothesis: that the reading of the weights is right (`WeightsRead`). The events beyond the
eight are those of the tie of the weights, a context that was used before it was sampled, and
those of `extra`, each with its chance. -/
noncomputable def sixthTies (P : KeyParts key) (hdomain : key.header.domain.length < 2 ^ 64)
    (weightsAt : blake3.Log → Transcript → Array F128) (extra : List (blake3.Log → Prop))
    (hextra : ∀ B ∈ extra, ∀ {q : Blake3Oracle → ℕ}, (pointsFirst key A).QueryBound q →
      ((pointsFirst key A).runRandom []).toOuterMeasure {y | B y.2}
        ≤ bound (pairError (∑ i, q i)))
    (hweights : WeightsRead key A P weightsAt extra)
    (weights : StageTies key A (weightsClasses P) (weightsWrongOf key A P)) :
    StageTies key A (sixthClasses P.counts) (ringSwitchWrongOf key A P) :=
  ringSwitchTies P
    (binaryTies P (fun before t => Pure.pure (messageAt key before t))
      (sixthReading key P weightsAt) (Apart.pure _) (apart_sixthReading key P weightsAt)
      (BitzTie.ContextGuess :: extra) (contextGuess_cons_le hextra)
      ⟨fun _ s hrun =>
          (reads_message (A := A) P.policy_eq hrun.decodes s.reduction.exchange.context
            P.setup.grid key.frame key.relation.compactWork rfl (List.prefix_refl _)).imp_right
              fun ⟨B, hB, h⟩ => ⟨B, List.mem_append_left _ hB, h⟩,
        fun O s hrun steps hran b hb =>
          reads_sixthReading P hdomain hrun (kept_weighed hran hb).context
            (kept_weighed hran hb).history (hweights.batch O s hrun steps hran b hb)⟩
      weights)
    (switchTies P (sixthReading key P weightsAt) (apart_sixthReading key P weightsAt)
      (BitzTie.ContextGuess :: extra) (contextGuess_cons_le hextra)
      ⟨fun O s hrun steps hran =>
        reads_sixthReading P hdomain hrun (kept_batched hran).context
          (kept_batched hran).history (hweights.switch O s hrun steps hran)⟩)
    fun _ hB => List.mem_append_right _ hB

end PQZcash.Hinoki.Composition.RingSwitchTie
