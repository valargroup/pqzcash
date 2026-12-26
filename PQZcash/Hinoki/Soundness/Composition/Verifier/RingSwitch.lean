import PQZcash.Hinoki.Soundness.Composition.Verifier
import PQZcash.Hinoki.Soundness.Composition.Verifier.Point
import PQZcash.Hinoki.Soundness.Composition.Verifier.RingSwitch.Binary

/-!
# The ties of the sixth stage, for the verifier

The composition's theorem for `Key.verify` takes the ties of each stage as one structure,
`StageTies`. For the sixth stage it is
`StageTies key A (sixthClasses P.counts) (ringSwitchWrongOf key A P)`: a class for each term of
the stage, the chance of each, and that a challenge of the stage in its set makes the log of the
game bad. This file builds it (`sixthTies`), from the ties of the classes that
`PQZcash/Hinoki/Soundness/Composition/Verifier/RingSwitch/` proves, from the tie of the one
class that it does not, and from hypotheses that are named.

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

No event of two queries is added to the eight of `pairEvents`, but for those that the tie of
the weights adds.

## What is taken

`BinaryHypotheses` and `SwitchHypotheses` are what the two halves take and do not prove:

* that the state fixes the set, for each family (`Blocks.Fixed`);
* that the transcript which the stage starts with is valid, for an accepted run;
* that the reading is right where a block is first touched, or one of the eight events of two
  queries happened (`Reads`): the reading of the message for the blocks of the sumcheck over
  the products, and the reading of the message, of the claim of the BitZ reduction and of the
  weights of the bound bits for the blocks after those weights;
* that the proof of work of the point that batches the gates has 64 bits at most.

## What is proved, and what is not

`sixthTies`, `ringSwitchTies`, `binaryTies` and `switchTies` are proved from what they take.
The tie of the weights of the bound bits is not built: they are answers of the keyed oracle to
a seed, and the composition has no class for them. The hypotheses are not proved. The readings
ask more than the game that asks for the binding points first gives, for a key whose binary
circuit is placed apart: the weights of the bound bits are in the log before a block only if
the game asks for them first.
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
its set is one of the first half or one of the second. -/
noncomputable def ringSwitchTies (P : KeyParts key)
    (binary : StageTies key A ((P.counts.binary.map BinaryCounts.classes).getD [])
      (binaryWrongOf key A P))
    (switch : StageTies key A P.counts.ringSwitch (switchWrongOf key A P)) :
    StageTies key A (sixthClasses P.counts) (ringSwitchWrongOf key A P) where
  ways := binary.ways ++ switch.ways
  terms_eq := by
    rw [List.map_append, binary.terms_eq, switch.terms_eq, sixthClasses, Class.terms_append]
  le := fun w hw {_} hq =>
    (List.mem_append.mp hw).elim (fun h => binary.le w h hq) (fun h => switch.le w h hq)
  extra := binary.extra ++ switch.extra
  extra_le := fun B hB {_} hq =>
    (List.mem_append.mp hB).elim (fun h => binary.extra_le B h hq)
      (fun h => switch.extra_le B h hq)
  bad := by
    rintro O s hrun ⟨steps, hran, hhit⟩
    cases hhit with
    | gates b hb h =>
      refine breaks_mono (binary.bad O s hrun ⟨steps, hran, b, hb, Or.inl h⟩)
        (fun w hw => List.mem_append_left _ hw) fun B hB => ?_
      rcases List.mem_append.mp hB with hB | hB
      · exact List.mem_append_left _ hB
      · exact List.mem_append_right _ (List.mem_append_left _ hB)
    | batch b hb h =>
      refine breaks_mono (binary.bad O s hrun ⟨steps, hran, b, hb, Or.inr h⟩)
        (fun w hw => List.mem_append_left _ hw) fun B hB => ?_
      rcases List.mem_append.mp hB with hB | hB
      · exact List.mem_append_left _ hB
      · exact List.mem_append_right _ (List.mem_append_left _ hB)
    | switch h =>
      refine breaks_mono (switch.bad O s hrun ⟨steps, hran, h⟩)
        (fun w hw => List.mem_append_right _ hw) fun B hB => ?_
      rcases List.mem_append.mp hB with hB | hB
      · exact List.mem_append_left _ hB
      · exact List.mem_append_right _ (List.mem_append_right _ hB)

/-! ## The ties of the ring switch -/

/-- **What the ties of the ring switch take, and is not proved**, for a reading of what the
transcript does not hold. -/
structure SwitchHypotheses (key : Key) (A : Adversary) (P : KeyParts key)
    (reading : blake3.Log → Transcript → Reading) : Prop where
  /-- The state fixes the set of a round of the opening's sumcheck. -/
  round : ∀ j < P.setup.grid.logBits, (roundBlocks P.setup j).Fixed
  /-- The state fixes the set of the 128 weights of the trace packing. -/
  delta : (deltaBlocks P.setup).Fixed
  /-- The state fixes the set of the last scalar. -/
  eta : (etaBlocks P.setup).Fixed
  /-- The transcript that the stage starts with is valid, for an accepted run. -/
  valid : ∀ (O : blake3.Tables) (s : Stages),
    s.Run O key (A.runTables O).1 (A.runTables O).2 →
      (start s.reduction.exchange.context s.proof P.setup.grid key.frame
        key.relation.compactWork).transcript.Valid
  /-- The reading is right where a block after the first part of the stage is first touched, in
  the log of the game that asks for the binding points first: it gives the committed message of
  the run, the claim of the BitZ reduction, and the weights of the bound bits that the stage
  read. Or one of the eight events of two queries happened. -/
  reads : ∀ (O : blake3.Tables) (s : Stages),
    s.Run O key (A.runTables O).1 (A.runTables O).2 → ∀ steps : Steps,
      Ran O P.setup s.reduction.claim
          (start s.reduction.exchange.context s.proof P.setup.grid key.frame
            key.relation.compactWork)
          s.switched steps →
        Reads (pointsFirst key A) O reading steps.batched.transcript
            ⟨messageOfRun key A O, s.reduction.claim, weightsOf steps.binary⟩
          ∨ ∃ B ∈ pairEvents, B (logOf key A O)

/-- **The ties of the ring switch**: the classes of the rounds of the opening's sumcheck, of the
128 weights of the trace packing and of its last scalar, with the chance of each, and that a
challenge of the second part of the stage in its set makes the log bad in one of them, or is one
of the eight events of two queries. It takes `SwitchHypotheses`. -/
noncomputable def switchTies (P : KeyParts key) (reading : blake3.Log → Transcript → Reading)
    (h : SwitchHypotheses key A P reading) :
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
      exact roundWay_le (h.round j (List.mem_range.mp hj)) reading hq
    · rcases List.mem_cons.mp hw with rfl | hw
      · exact deltaWay_le h.delta reading hq
      · rw [List.mem_singleton.mp hw]
        exact etaWay_le h.eta reading hq
  extra := []
  extra_le := fun B hB => by cases hB
  bad := by
    rintro O s hrun ⟨steps, hran, hhit⟩
    have hasks := asks_of_ran P.setup_eq hrun.switched hran
    have hQ : ∀ x ∈ (key.ringSwitch s.reduction s.proof).queries O,
        x ∈ (pointsFirst key A).queries O := by
      intro x hx
      refine mem_queries_pointsFirst key A O (mem_queries_game key A O ?_)
      rw [hrun.queries_verify]
      exact List.mem_append_left _ (List.mem_append_right _ hx)
    have hpairs : ∀ B ∈ pairEvents, B ∈ pairEvents ++ ([] : List (blake3.Log → Prop)) :=
      fun B hB => List.mem_append_left _ hB
    rcases h.reads O s hrun steps hran with hreads | ⟨B, hB, hevent⟩
    · have hcontext : (start s.reduction.exchange.context s.proof P.setup.grid key.frame
          key.relation.compactWork).transcript.context ≠ .openingWork := by
        show Context.ringSwitch ≠ Context.openingWork
        decide
      rcases bad_of_switchHit hasks hQ (h.valid O s hrun) hcontext reading hreads hhit with
        ⟨j, hj, hbad⟩ | hbad | hbad | hguess | hcollision
      · exact Or.inl ⟨_, List.mem_append_left _
          (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩), hbad⟩
      · exact Or.inl ⟨_, List.mem_append_right _ List.mem_cons_self, hbad⟩
      · exact Or.inl ⟨_, List.mem_append_right _
          (List.mem_cons_of_mem _ List.mem_cons_self), hbad⟩
      · exact Or.inr ⟨WorkGuess, hpairs _ (List.mem_cons_of_mem _ List.mem_cons_self), hguess⟩
      · exact Or.inr ⟨_, hpairs _ List.mem_cons_self, hcollision⟩
    · exact Or.inr ⟨B, hpairs B hB, hevent⟩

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
message and a reading of what else the transcript does not hold. -/
structure BinaryHypotheses (key : Key) (A : Adversary) (P : KeyParts key)
    (message : blake3.Log → Transcript → List F128)
    (reading : blake3.Log → Transcript → Reading) : Prop where
  /-- The state fixes the set of the point that batches the gates. -/
  gates : ∀ c, P.setup.circuit = some c → (gatesBlocks P.setup c).Fixed
  /-- The state fixes the set of a round over the products. -/
  product : ∀ c, P.setup.circuit = some c → ∀ j < arity c.products,
    (productBlocks P.setup c j).Fixed
  /-- The state fixes the set of the sacrifice. -/
  tau : ∀ c, P.setup.circuit = some c → (tauBlocks P.setup c).Fixed
  /-- The state fixes the set of the join. -/
  join : ∀ c, P.setup.circuit = some c → (joinBlocks P.setup c).Fixed
  /-- The state fixes the set of the block of four. -/
  four : ∀ c, P.setup.circuit = some c → (fourBlocks P.setup c).Fixed
  /-- The state fixes the set of the scalar of the batch. -/
  beta : ∀ c, P.setup.circuit = some c → (betaBlocks P.setup c).Fixed
  /-- The proof of work of the point that batches the gates has 64 bits at most. -/
  work : ∀ c, P.setup.circuit = some c → arity (3 * arity c.gates) ≤ 64
  /-- The transcript that the stage starts with is valid, for an accepted run. -/
  valid : ∀ (O : blake3.Tables) (s : Stages),
    s.Run O key (A.runTables O).1 (A.runTables O).2 →
      (start s.reduction.exchange.context s.proof P.setup.grid key.frame
        key.relation.compactWork).transcript.Valid
  /-- The reading of the message is right where a block of the stage is first touched, in the
  log of the game that asks for the binding points first, or one of the eight events of two
  queries happened. -/
  reads : ∀ (O : blake3.Tables) (s : Stages),
    s.Run O key (A.runTables O).1 (A.runTables O).2 →
      Reads (pointsFirst key A) O message
          (start s.reduction.exchange.context s.proof P.setup.grid key.frame
            key.relation.compactWork).transcript (messageOfRun key A O)
        ∨ ∃ B ∈ pairEvents, B (logOf key A O)
  /-- The reading is right before the first query of a block after the weights of the bound
  bits: it gives the committed message, the claim of the BitZ reduction and those weights. Or
  one of the eight events of two queries happened. -/
  readsBatch : ∀ (O : blake3.Tables) (s : Stages),
    s.Run O key (A.runTables O).1 (A.runTables O).2 → ∀ steps : Steps,
      Ran O P.setup s.reduction.claim
          (start s.reduction.exchange.context s.proof P.setup.grid key.frame
            key.relation.compactWork)
          s.switched steps →
        ∀ b, steps.binary = some b →
          Reads (pointsFirst key A) O reading b.weighed.transcript
              ⟨messageOfRun key A O, s.reduction.claim, b.weights⟩
            ∨ ∃ B ∈ pairEvents, B (logOf key A O)

/-- The ways of the binary circuit's classes, for a circuit, around those of the weights of the
bound bits: the point that batches the gates, if it has a coordinate, the rounds over the
products, the sacrifice, the join, the block of four, the weights, and the scalar of the
batch. -/
noncomputable def binaryWays (setup : Setup) (c : Circuit)
    (message : blake3.Log → Transcript → List F128)
    (reading : blake3.Log → Transcript → Reading) (weights : List Way) : List Way :=
  (if arity c.gates = 0 then []
    else [(gatesBlocks setup c).workWay message (arity c.gates) (arity c.gates)])
    ++ ((List.range (arity c.products)).map fun j => (productBlocks setup c j).workWay message 1 2)
    ++ [(tauBlocks setup c).workWay message 1 1, (joinBlocks setup c).workWay message 1 2,
      (fourBlocks setup c).workWay message 4 1]
    ++ weights ++ [(betaBlocks setup c).plainWay reading 1 1]

/-- **The ties of the binary circuit's classes**, from the tie of the weights of the bound bits:
a class for each term of `BinaryCounts.classes`, the chance of each, and that a challenge of the
sumcheck over the products or the scalar of the batch in its set makes the log bad in one of
them, or is an event of two queries. It takes `BinaryHypotheses`, and the ties of the weights of
the bound bits, which are not built. -/
noncomputable def binaryTies (P : KeyParts key) (message : blake3.Log → Transcript → List F128)
    (reading : blake3.Log → Transcript → Reading)
    (h : BinaryHypotheses key A P message reading)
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
          exact Blocks.workWay_le (h.gates c hc) (dense_gatesBlocks P.setup c) (h.work c hc)
            message hq
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw
        exact Blocks.workWay_le (h.product c hc j (List.mem_range.mp hj))
          (dense_productBlocks P.setup c j) (by decide) message hq
      · rcases List.mem_cons.mp hw with rfl | hw
        · exact Blocks.workWay_le (h.tau c hc) (dense_tauBlocks P.setup c) (by decide) message hq
        · rcases List.mem_cons.mp hw with rfl | hw
          · exact Blocks.workWay_le (h.join c hc) (dense_joinBlocks P.setup c) (by decide)
              message hq
          · rw [List.mem_singleton.mp hw]
            exact Blocks.workWay_le (h.four c hc) (dense_fourBlocks P.setup c) (by decide)
              message hq
      · exact weights.le w hw hq
      · rw [List.mem_singleton.mp hw]
        exact Blocks.plainWay_le (h.beta c hc) (dense_betaBlocks P.setup c) reading hq
  extra := weights.extra
  extra_le := weights.extra_le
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
    have hpairs : ∀ B ∈ pairEvents, B ∈ pairEvents ++ weights.extra :=
      fun B hB => List.mem_append_left _ hB
    have hways : ∀ w ∈ binaryWays P.setup b.circuit message reading weights.ways,
        w ∈ (P.setup.circuit.map fun c =>
          binaryWays P.setup c message reading weights.ways).getD [] := by
      intro w hw
      rw [hc]
      exact hw
    rcases hhit with hgates | hbatch
    · rcases h.reads O s hrun with hreads | ⟨B, hB, hevent⟩
      · rcases bad_of_gatesHit hasks hQ (h.valid O s hrun) hcontext message hreads hb hgates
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
            (fun w hw => hways w ?_) fun B hB => hB
          simp only [binaryWays, List.mem_append]
          exact Or.inl (Or.inr hw)
        · exact Or.inr ⟨WorkGuess, hpairs _ (List.mem_cons_of_mem _ List.mem_cons_self), hguess⟩
        · exact Or.inr ⟨_, hpairs _ List.mem_cons_self, hcollision⟩
      · exact Or.inr ⟨B, hpairs B hB, hevent⟩
    · rcases h.readsBatch O s hrun steps hran b hb with hreads | ⟨B, hB, hevent⟩
      · refine Or.inl ⟨_, hways _ ?_,
          bad_of_batchHit hasks hQ (h.valid O s hrun) reading hb hreads hbatch⟩
        simp [binaryWays]
      · exact Or.inr ⟨B, hpairs B hB, hevent⟩

/-! ## The ties of the stage -/

/-- **The ties of the sixth stage.** The stage's entry of the verifier's theorem: a class for
each term of the stage's classes, the chance of each, and that a challenge of the stage in its
set, for the committed message of the run, makes the log of the game that asks for the binding
points first bad in a class, or is an event of two queries. It is built from the ties of nine
of the stage's ten kinds of class. It takes the tie of the tenth, the weights of the bound
bits, and the hypotheses `BinaryHypotheses` and `SwitchHypotheses`. -/
noncomputable def sixthTies (P : KeyParts key) (message : blake3.Log → Transcript → List F128)
    (reading : blake3.Log → Transcript → Reading)
    (hbinary : BinaryHypotheses key A P message reading)
    (hswitch : SwitchHypotheses key A P reading)
    (weights : StageTies key A (weightsClasses P) (weightsWrongOf key A P)) :
    StageTies key A (sixthClasses P.counts) (ringSwitchWrongOf key A P) :=
  ringSwitchTies P (binaryTies P message reading hbinary weights) (switchTies P reading hswitch)

end PQZcash.Hinoki.Composition.RingSwitchTie
