import PQZcash.Hinoki.Soundness.Composition.Verifier.Bitz.Reads
import PQZcash.Hinoki.Soundness.Composition.Verifier.RingSwitch.Message

/-!
# The claim of the BitZ reduction, read from a state of the sixth stage's transcript

The sets of the sixth stage's challenges, from the scalar of the batch on, depend on the claim
that the BitZ reduction left. A tie takes a reading of that claim from the log before a query
and the state of the sixth stage's transcript that the query is asked from. This file gives the
reading, and proves it right under one hypothesis about the order of the log, which is named
and not proved.

## What the sixth stage's transcript holds

The transcript of the ring switch absorbs the header of the reduction's transcript and then
the proof's whole reduction stream (`RingSwitch.start`). The header holds the context that the
*circuit* transcript sampled, after the bit sumcheck. So a state of the sixth stage's
transcript holds all that the fifth stage's exchange starts from (`reductionStart`), and,
through the context, the inputs of the reduction (`BitzTie.inputsAt`).

It holds no challenge of the fifth stage. The challenges are the oracle's answers to the
queries of the reduction's transcript, and the sixth stage's transcript takes no sample from
that transcript: the two are tied only by the header and the stream, which both absorb. The
claim is a function of the messages of the exchange, and those are cut from the stream by
what the challenges are (the primes, and with them the lengths). So the claim is fixed by the
state and by the oracle's answers to the fifth stage's queries, and by no less.

## The reading

`claimAt` runs the fifth stage's exchange again, from the start that the state holds, against
the answers of the log before, and computes the claim from the messages that it reads.
`claimAt_eq`: it is the claim of the run if the log before holds the queries of the run's
reduction, and has no two answers that agree in their first 32 bytes.

## What is proved, and what is not

`reads_claim`: the reading is right wherever a block of the sixth stage is first touched, or
an event happened, under `ReductionFirst`: every query of the run's reduction is in the log
before every query of the sixth stage's transcript. That hypothesis is not proved, and the
game that asks for the binding points first does not give it: an adversary may ask a challenge
of the sixth stage before the challenges of the fifth, for the same proof. A game that also
runs the fifth stage's exchange, for the start that the query holds, before a query of the
ring switch's transcript would give it, with the event of a context that is used before it is
sampled for the one query of the circuit transcript.
-/

namespace PQZcash.Hinoki.Composition.RingSwitchTie

open CompPoly CompPoly.Bytes CompPoly.DelimitedCodec CompElliptic.Fields.Pasta
open PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Hinoki.RingSwitch PQZcash.Hinoki.RingSwitch.Join

variable {key : Key} {A : Adversary}

/-! ## The start of the fifth stage, in a state of the sixth -/

/-- The history of a transcript that extends the start of the sixth stage: the header of the
reduction's transcript, the proof's reduction stream, and what came after. -/
theorem history_of_start {context : Vector UInt8 32} {proof : Proof} {grid : Grid}
    {frame : Vector UInt8 6} {compactWork : Bool} {t : Transcript}
    (hprefix : (start context proof grid frame compactWork).transcript.history <+: t.history) :
    ∃ more : List Transcript.Entry, t.history
      = (Bitz.header context proof grid frame compactWork).map Transcript.Entry.absorbed
        ++ Transcript.Entry.absorbed proof.reduction :: more := by
  obtain ⟨more, hmore⟩ := hprefix
  refine ⟨more, ?_⟩
  rw [← hmore]
  change (([] : List Transcript.Entry)
    ++ (Bitz.header context proof grid frame compactWork).map Transcript.Entry.absorbed)
    ++ [Transcript.Entry.absorbed proof.reduction] ++ more = _
  rw [List.nil_append, List.append_assoc]
  rfl

/-- **The exchange that the fifth stage starts in, read from a state of the sixth stage's
transcript**: the reduction's transcript with the header that the state starts with, on the
stream that the state absorbed after the header. -/
def reductionStart (key : Key) (t : Transcript) : Bitz.Exchange where
  transcript :=
    ⟨.fp64Reduction, t.history.take (BitzTie.headerLength key.relation.compactWork)⟩
  bytes :=
    match t.history.drop (BitzTie.headerLength key.relation.compactWork) with
    | .absorbed stream :: _ => stream
    | _ => []
  compactWork := key.relation.compactWork

/-- **The start that a state of the sixth stage holds is the start of the fifth stage**, for a
state that extends the start of the sixth stage. -/
theorem reductionStart_eq {layout : BitzLayout} {grid : Grid} (hgrid : grid = layout.grid)
    (context : Vector UInt8 32) (proof : Proof) {t : Transcript}
    (hprefix : (start context proof grid key.frame key.relation.compactWork).transcript.history
      <+: t.history) :
    reductionStart key t = BitzTie.startOf key layout proof context := by
  subst hgrid
  obtain ⟨more, hhistory⟩ := history_of_start hprefix
  have hlength : ((Bitz.header context proof layout.grid key.frame
      key.relation.compactWork).map Transcript.Entry.absorbed).length
      = BitzTie.headerLength key.relation.compactWork := by
    rw [List.length_map, BitzTie.length_header]
  unfold reductionStart BitzTie.startOf
  rw [hhistory, List.take_left' hlength, List.drop_left' hlength]
  rfl

/-! ## The reading -/

/-- **The claim of the BitZ reduction, read from the log before a query and a state of the
sixth stage's transcript**: the claim for the messages that the fifth stage's exchange reads
from the start that the state holds, against the answers of the log, and for the inputs that
the log gives the state's context. It is the empty claim if that exchange refuses. -/
noncomputable def claimAt (key : Key) (P : KeyParts key) (before : blake3.Log)
    (t : Transcript) : Bitz.SumClaim :=
  match (Bitz.exchange Bitz.primeAttempts P.layout
      (Bitz.fits P.layout (BitzTie.inputsAt key P.layout before t))).result
      (Beep.Join.answersFrom Beep.Join.zeroTables before) (reductionStart key t) with
  | .ok (messages, _) =>
    Bitz.claim (· * ·) (Bitz.Powers.new (· * ·)) P.layout
      (BitzTie.inputsAt key P.layout before t) messages
  | .error _ => ⟨0, #[], #[]⟩

/-- **The reading of the claim is right**, for the stages of an accepted run and a state that
extends the start of the sixth stage, at a log that holds every query of the run's reduction
with the oracle's answers, and no two answers that agree in their first 32 bytes. The exchange
against the log's answers is the exchange of the run, since a run reads no more of the oracles
than its queries. -/
theorem claimAt_eq (P : KeyParts key) (hdomain : key.header.domain.length < 2 ^ 64)
    {O : blake3.Tables} {publicInputs : List (List Fp)} {bytes : List UInt8} {s : Stages}
    (hrun : s.Run O key publicInputs bytes) {before : blake3.Log}
    (hanswers : ∀ e ∈ before, O e.1.1 e.1.2 = e.2)
    (hfirst : ∀ z ∈ (key.bitzReduction s.pallas.claim s.bits.terminal s.proof
      s.bits.transcript).queries O, z ∈ before.keys)
    (hcollision : ¬before.HasProjCollision .transcript Transcript.half) {t : Transcript}
    (hprefix : (start s.reduction.exchange.context s.proof P.setup.grid key.frame
      key.relation.compactWork).transcript.history <+: t.history) :
    claimAt key P before t = s.reduction.claim := by
  obtain ⟨hvalid, -, -, hleaves⟩ := BitzTie.circuit_of_run hdomain hrun
  obtain ⟨hsampled, hquery⟩ := BitzTie.context_of_bitzReduction P.layout_eq hrun.reduction
  have hgrid : P.setup.grid = P.layout.grid := by
    obtain ⟨layout, hlayout, hgrid, -⟩ := Key.of_ringSwitchSetup? P.setup_eq
    rw [P.layout_eq, Option.some.injEq] at hlayout
    rw [hlayout]
    exact hgrid
  -- The log has the sample of the context, so it gives the inputs of the run.
  obtain ⟨block, hmem⟩ := List.exists_of_mem_keys (hfirst _ hquery)
  have hblock : O .transcript (s.bits.transcript.sampleQuery 32) = block := hanswers _ hmem
  have hholds : BitzTie.contextOf? t = some s.reduction.exchange.context := by
    obtain ⟨more, hhistory⟩ := history_of_start hprefix
    obtain ⟨tail, htail⟩ := BitzTie.header_cons s.reduction.exchange.context s.proof
      P.setup.grid key.frame key.relation.compactWork
      (Transcript.Entry.absorbed s.proof.reduction :: more)
    rw [BitzTie.contextOf?, hhistory, htail]
    exact digest?_toList _
  have hinputs : BitzTie.inputsAt key P.layout before t
      = Bitz.Inputs.of P.layout.grid s.pallas.claim s.bits.terminal s.proof.bits :=
    BitzTie.inputsAt_eq hholds hvalid hmem (by rw [← hblock]; exact hsampled.symm) hcollision
      hleaves
  -- The exchange against the log's answers is that of the run.
  obtain ⟨last, hresult, hqueries⟩ := BitzTie.runs_of_bitzReduction P.layout_eq hrun.reduction
  have hreplay : (Bitz.exchange Bitz.primeAttempts P.layout
      (Bitz.fits P.layout
        (Bitz.Inputs.of P.layout.grid s.pallas.claim s.bits.terminal s.proof.bits))).result
      (Beep.Join.answersFrom Beep.Join.zeroTables before)
      (BitzTie.startOf key P.layout s.proof s.reduction.exchange.context)
      = .ok (s.reduction.exchange.messages, last) :=
    (Beep.Join.runTables_answersFrom _ O _ hanswers fun x hx => hfirst x (hqueries x hx)).trans
      hresult
  unfold claimAt
  rw [hinputs, reductionStart_eq hgrid s.reduction.exchange.context s.proof hprefix, hreplay]
  exact (Bitz.ProductTree.claim_of_bitzReductionWithin P.layout_eq hrun.reduction).symm

/-! ## The order that the reading takes -/

/-- **The reduction is asked before the sixth stage's transcript.** For the stages of an
accepted run of the game, every query of the run's BitZ reduction is in the log of the game
that asks for the binding points first before every query, a digest or a sample, of a state of
the ring switch's transcript that extends the start of the sixth stage. *Or* one of the events
holds of the log: the eight of `pairEvents` and those of `extra`. -/
def ReductionFirst (key : Key) (A : Adversary) (P : KeyParts key)
    (extra : List (blake3.Log → Prop)) : Prop :=
  ∀ (O : blake3.Tables) (s : Stages), s.Run O key (A.runTables O).1 (A.runTables O).2 →
    (∀ (after : blake3.Log) (x : Σ x : blake3.Query, blake3.range x.1) (before : blake3.Log),
        logOf key A O = after ++ x :: before →
        ∀ t : Transcript, t.context = .ringSwitch →
          (start s.reduction.exchange.context s.proof P.setup.grid key.frame
            key.relation.compactWork).transcript.history <+: t.history →
          (x.1 = ⟨.transcript, t.digestQuery⟩ ∨ ∃ n, x.1 = ⟨.transcript, t.sampleQuery n⟩) →
          ∀ z ∈ (key.bitzReduction s.pallas.claim s.bits.terminal s.proof
            s.bits.transcript).queries O, z ∈ before.keys)
      ∨ ∃ B ∈ pairEvents ++ extra, B (logOf key A O)

/-- **The reading of the claim is right where a block of the stage is first touched**, or one
of the events happened, if the reduction is asked before the sixth stage's transcript. Take
the stages of an accepted run, for a key whose domain is shorter than `2 ^ 64` bytes, and a
transcript `from` of the ring switch that extends the start of the sixth stage. Then `claimAt`
gives the claim of the run's reduction for the log before the first touch of a block of any
valid transcript that extends `from`. -/
theorem reads_claim (P : KeyParts key) (hdomain : key.header.domain.length < 2 ^ 64)
    {extra : List (blake3.Log → Prop)} (hfirst : ReductionFirst key A P extra)
    {O : blake3.Tables} {s : Stages} (hrun : s.Run O key (A.runTables O).1 (A.runTables O).2)
    {from' : Transcript} (hcontext : from'.context = .ringSwitch)
    (hprefix : (start s.reduction.exchange.context s.proof P.setup.grid key.frame
      key.relation.compactWork).transcript.history <+: from'.history) :
    Reads (pointsFirst key A) O (claimAt key P) from' s.reduction.claim
      ∨ ∃ B ∈ pairEvents ++ extra, B (logOf key A O) := by
  by_cases hevent : ∃ B ∈ pairEvents ++ extra, B (logOf key A O)
  · exact Or.inr hevent
  have hasked := (hfirst O s hrun).resolve_right hevent
  have hanswers : ∀ e ∈ logOf key A O, O e.1.1 e.1.2 = e.2 :=
    ((pointsFirst key A).logFrom_spec O (log := []) fun _ he => by cases he).2.2
  -- The log before a cut has the oracle's answers, and no two that agree in 32 bytes.
  have hcut : ∀ {after : blake3.Log} {x : Σ x : blake3.Query, blake3.range x.1}
      {before : blake3.Log}, logOf key A O = after ++ x :: before →
      (∀ e ∈ before, O e.1.1 e.1.2 = e.2)
        ∧ ¬before.HasProjCollision .transcript Transcript.half := by
    intro after x before hlog
    refine ⟨fun e he => hanswers e (by
      rw [hlog]
      exact List.mem_append_right _ (List.mem_cons_of_mem _ he)), ?_⟩
    rintro ⟨a, b, r, r', hne, hf, ha, hb⟩
    refine hevent ⟨_, List.mem_append_left _ List.mem_cons_self, a, b, r, r', hne, hf, ?_, ?_⟩
    · rw [hlog]
      exact List.mem_append_right _ (List.mem_cons_of_mem _ ha)
    · rw [hlog]
      exact List.mem_append_right _ (List.mem_cons_of_mem _ hb)
  refine Or.inl ⟨fun t nonce count ht htcontext htprefix after x before hlog htouch => ?_,
    fun u count hu hucontext huprefix after x before hlog hx => ?_⟩
  · obtain ⟨hans, hcollision⟩ := hcut hlog
    refine claimAt_eq P hdomain hrun hans ?_ hcollision
      ((hprefix.trans htprefix).trans (List.prefix_append _ _))
    rcases htouch with ⟨blocks, -, hquery⟩ | ⟨digest, hdigest, hquery⟩
    · -- The block is first touched by one of its samples.
      refine hasked after x before hlog (afterSamples (afterWork t nonce) blocks)
        ((context_afterSamples _ _).trans (htcontext.trans hcontext)) ?_ (Or.inr ⟨16, hquery⟩)
      rw [history_afterSamples]
      exact ((hprefix.trans htprefix).trans (List.prefix_append _ _)).trans
        (List.prefix_append _ _)
    · -- The block is first touched by the work for its digest, which the log has.
      obtain ⟨newer, older, hsplit⟩ := List.append_of_mem hdigest
      have hwhole : logOf key A O = (after ++ x :: newer)
          ++ (⟨⟨.transcript, t.digestQuery⟩, digest⟩ : Σ x : blake3.Query, blake3.range x.1)
            :: older := by
        have h : logOf key A O = after ++ x :: before := hlog
        rw [h, hsplit, List.append_assoc, List.cons_append]
      intro z hz
      have hbefore := hasked _ _ older hwhole t (htcontext.trans hcontext)
        (hprefix.trans htprefix) (Or.inl rfl) z hz
      rw [hsplit, List.keys_append, List.keys_cons]
      exact List.mem_append_right _ (List.mem_cons_of_mem _ hbefore)
  · obtain ⟨blocks, -, hquery⟩ := hx
    obtain ⟨hans, hcollision⟩ := hcut hlog
    refine claimAt_eq P hdomain hrun hans ?_ hcollision (hprefix.trans huprefix)
    refine hasked after x before hlog (afterSamples u blocks)
      ((context_afterSamples _ _).trans (hucontext.trans hcontext)) ?_ (Or.inr ⟨16, hquery⟩)
    rw [history_afterSamples]
    exact (hprefix.trans huprefix).trans (List.prefix_append _ _)

end PQZcash.Hinoki.Composition.RingSwitchTie
