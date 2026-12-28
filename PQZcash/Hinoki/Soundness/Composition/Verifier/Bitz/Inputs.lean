import PQZcash.Hinoki.Soundness.BitSumcheck
import PQZcash.Hinoki.Soundness.Composition.Verifier.BitStates
import PQZcash.Hinoki.Soundness.Composition.Verifier.Commitment
import PQZcash.Hinoki.Soundness.Composition.Verifier.PallasStage
import PQZcash.Hinoki.Soundness.Composition.Verifier.Stages
import PQZcash.Hinoki.Transcript.Decode

/-!
# The inputs of the fifth stage, read from the log

The sets of the BitZ reduction's challenges are for the inputs of the reduction
(`Bitz.Inputs.of`): the claim that the masked Pallas reduction left, the terminal of the bit
sumcheck, and the columns that the proof announces. The reduction's transcript holds them only
through the context that the circuit transcript sampled at its end. This file reads them from a
log and a state of the reduction's transcript.

* `Leaves key c claim terminal bits`: an accepted start, masked Pallas reduction and bit
  sumcheck of the key, against some oracles, left the circuit transcript `c`, with that claim,
  that terminal and those announced columns. `Leaves.unique`: the circuit transcript fixes the
  three, by what the transcript records of the two stages
  (`pallasReduction_recorded`, `same_exchange`).
* `inputsOfCircuit key layout c` is the inputs of the reduction for what `c` leaves, and
  `inputsOfCircuit_eq` says that they are the inputs of any run that left `c`.
* `circuitAt before context` is the valid state that the log has a sample of 32 bytes from
  whose answer starts with the context. `circuitAt_eq`: it is the state of a run whose sample
  is in the log, unless two answers of the log agree in their first 32 bytes.
* `contextOf? s` is the context that a state of the reduction's transcript holds, its first
  message, and `inputsAt key layout before s` is the reading: the inputs for the circuit state
  that the log has the sample of that context from.
* `circuit_of_run`: for the stages of an accepted run, the circuit transcript after the bit
  sumcheck is valid, holds the header of the start, and leaves what the stages left.

Proved: the statements above, for a key whose domain is shorter than `2 ^ 64` bytes. Not proved
here: that the sample of the context is in the log before a query of the reduction, which is
in the file of the reading.
-/

namespace PQZcash.Hinoki.Composition.BitzTie

open CompElliptic.Fields.Pasta
open PQZcash.Fields PQZcash.Fields.Fp64
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

variable {scales : ℕ}

/-! ## What a circuit transcript leaves -/

/-- **The circuit transcript `c` was left with a claim, a terminal and announced columns**: an
accepted start of the verifier, masked Pallas reduction and bit sumcheck of the key, against
some oracles and on some public inputs and proof, left `c`, the claim of the reduction, the
terminal of the sumcheck, and the proof's part for the sumcheck. -/
def Leaves (key : Key) (c : Transcript) (claim : Pallas.Claim)
    (terminal : BitSumcheck.Terminal) (bits : BitSumcheckProof) : Prop :=
  ∃ (O : blake3.Tables) (publicInputs : List (List Fp)) (proof : Proof) (start : Transcript)
    (pallas : Pallas.Output) (out : BitSumcheck.Output),
    (Verifier.start key.header publicInputs proof).runTables O = some start
      ∧ (key.pallasReduction publicInputs proof start).runTables O = .ok pallas
      ∧ (key.bitSumcheck pallas.batch.words proof pallas.transcript).runTables O = .ok out
      ∧ out.transcript = c ∧ pallas.claim = claim ∧ out.terminal = terminal
      ∧ proof.bits = bits

/-- **The circuit transcript fixes what the two stages left.** Two runs that left one circuit
transcript left the same claim, the same terminal and the same announced columns. -/
theorem Leaves.unique {key : Key} {c : Transcript} {claim claim' : Pallas.Claim}
    {terminal terminal' : BitSumcheck.Terminal} {bits bits' : BitSumcheckProof}
    (h : Leaves key c claim terminal bits) (h' : Leaves key c claim' terminal' bits') :
    claim = claim' ∧ terminal = terminal' ∧ bits = bits' := by
  obtain ⟨O, publicInputs, proof, start, pallas, out, hstart, hpallas, hbits, rfl, rfl, rfl,
    rfl⟩ := h
  obtain ⟨O', publicInputs', proof', start', pallas', out', hstart', hpallas', hbits',
    htranscript, rfl, rfl, rfl⟩ := h'
  obtain ⟨ch, hexchange, hterminal⟩ := Key.exchange_of_bitSumcheckWithin hbits
  obtain ⟨ch', hexchange', hterminal'⟩ := Key.exchange_of_bitSumcheckWithin hbits'
  have hgrows := grows_exchange _ _ _ _ O _ _ _ hexchange
  have hgrows' := grows_exchange _ _ _ _ O' _ _ _ hexchange'
  obtain ⟨-, -, hclaim, hbatch, hsame⟩ := pallasReduction_recorded hstart hstart' hpallas
    hpallas' (whole := out.transcript.history) hgrows.2 (htranscript ▸ hgrows'.2)
  obtain ⟨⟨hchallenges, hproof⟩, -⟩ := same_exchange _ _ _ proof.bits proof'.bits O O'
    pallas.transcript pallas'.transcript ch ch' out.transcript out'.transcript hsame hexchange
    hexchange' (Comparable.of_eq (congrArg Transcript.history htranscript.symm))
  refine ⟨hclaim, ?_, hproof⟩
  rw [hterminal, hterminal', hbatch, hproof, hchallenges]

/-- Inputs of no run: every part is empty or zero. -/
def noInputs : Bitz.Inputs where
  rowsConstant := #[]
  rowsRoot := #[]
  columns := #[]
  terminal := ⟨0, 0⟩
  roundWeights := []
  bridgeWeights := []
  announcedColumns := []
  pallasTarget := 0
  pallasWeights := []

open Classical in
/-- **The inputs of the reduction, for a circuit transcript**: those of the claim, the terminal
and the announced columns that the transcript was left with. For a transcript that no run
left, they are `noInputs`. -/
noncomputable def inputsOfCircuit (key : Key) (layout : BitzLayout) (c : Transcript) :
    Bitz.Inputs :=
  if h : ∃ p : Pallas.Claim × BitSumcheck.Terminal × BitSumcheckProof,
      Leaves key c p.1 p.2.1 p.2.2 then
    Bitz.Inputs.of layout.grid h.choose.1 h.choose.2.1 h.choose.2.2
  else noInputs

/-- **The inputs for a circuit transcript are those of any run that left it.** -/
theorem inputsOfCircuit_eq {key : Key} {c : Transcript} {claim : Pallas.Claim}
    {terminal : BitSumcheck.Terminal} {bits : BitSumcheckProof}
    (h : Leaves key c claim terminal bits) (layout : BitzLayout) :
    inputsOfCircuit key layout c = Bitz.Inputs.of layout.grid claim terminal bits := by
  have hex : ∃ p : Pallas.Claim × BitSumcheck.Terminal × BitSumcheckProof,
      Leaves key c p.1 p.2.1 p.2.2 := ⟨(claim, terminal, bits), h⟩
  obtain ⟨hclaim, hterminal, hbits⟩ := hex.choose_spec.unique h
  unfold inputsOfCircuit
  rw [dite_eq_left hex, hclaim, hterminal, hbits]

/-! ## The circuit transcript of a run -/

/-- Samples of 64 bytes keep the context. -/
theorem context_afterChallenges (t : Transcript) (blocks : List Block) :
    (afterChallenges t blocks).context = t.context := by
  induction blocks generalizing t with
  | nil => rfl
  | cons block blocks ih => exact ih (afterChallenge t block)

/-- **The masked Pallas reduction goes on from the start**: the transcript that an accepted
reduction leaves has the context of the transcript that it took, and its history starts with
that transcript's. -/
theorem grows_pallasReduction {key : Key} {O : blake3.Tables} {publicInputs : List (List Fp)}
    {proof : Proof} {start : Transcript} {output : Pallas.Output}
    (h : (key.pallasReduction publicInputs proof start).runTables O = .ok output) :
    output.transcript.context = start.context
      ∧ start.history <+: output.transcript.history := by
  obtain ⟨last, hreduce, -, htranscript⟩ := Pallas.reduce_of_pallasReduction h
  have hgrows := (recorded_pallasReduce _ _).grows O _ _ last hreduce
  rw [transcript_batch] at hgrows
  rw [htranscript]
  refine ⟨hgrows.1.trans (context_afterChallenges start _), ?_⟩
  refine List.IsPrefix.trans ?_ ((List.prefix_append _ _).trans hgrows.2)
  rw [history_afterChallenges]
  exact List.prefix_append _ _

/-- **The circuit transcript after the bit sumcheck, for the stages of an accepted run**, of a
key whose domain is shorter than `2 ^ 64` bytes: it is valid, it is the circuit's, its history
starts with that of the start, and it was left with the claim, the terminal and the announced
columns of the run. -/
theorem circuit_of_run {key : Key} {O : blake3.Tables} {publicInputs : List (List Fp)}
    {bytes : List UInt8} {s : Stages} (hdomain : key.header.domain.length < 2 ^ 64)
    (hrun : s.Run O key scales publicInputs bytes) :
    s.bits.transcript.Valid ∧ s.bits.transcript.context = .circuitProof
      ∧ s.start.history <+: s.bits.transcript.history
      ∧ Leaves key s.bits.transcript s.pallas.claim s.bits.terminal s.proof.bits := by
  obtain ⟨ch, hexchange, -⟩ := Key.exchange_of_bitSumcheckWithin hrun.bits
  have hgrows := grows_exchange _ _ _ _ O _ _ _ hexchange
  have hpallas := grows_pallasReduction hrun.pallas
  obtain ⟨seed, hcontext, -, -⟩ := Verifier.history_of_start hrun.starts
  refine ⟨valid_exchange _ _ _ _ O _ _ _ hexchange
      (valid_of_pallasReduction hdomain hrun.starts hrun.pallas),
    hgrows.1.trans (hpallas.1.trans hcontext), hpallas.2.trans hgrows.2,
    O, publicInputs, s.proof, s.start, s.pallas, s.bits, hrun.starts, hrun.pallas, hrun.bits,
    rfl, rfl, rfl, rfl⟩

/-! ## The circuit state of a context, by a log -/

/-- The circuit state of an entry of a log: the valid state that the entry samples 32 bytes
from, if the entry is a sample of the transcript's oracle whose answer starts with the context. -/
def circuitOfEntry (context : Digest) : (Σ x : blake3.Query, blake3.range x.1) → Option Transcript
  | ⟨⟨.transcript, input⟩, block⟩ =>
    match Transcript.sampledState? input with
    | some (c, len) => if len = 32 ∧ Transcript.half block = context then some c else none
    | none => none
  | _ => none

/-- An entry gives a circuit state exactly when it is the sample of 32 bytes from that valid
state, with an answer that starts with the context. -/
theorem circuitOfEntry_eq_some_iff {context : Digest} {e : Σ x : blake3.Query, blake3.range x.1}
    {c : Transcript} :
    circuitOfEntry context e = some c
      ↔ c.Valid ∧ ∃ block : Block,
        e = (⟨⟨.transcript, c.sampleQuery 32⟩, block⟩ : Σ x : blake3.Query, blake3.range x.1)
          ∧ Transcript.half block = context := by
  obtain ⟨⟨i, input⟩, answer⟩ := e
  cases i
  case transcript =>
    cases hq : Transcript.sampledState? input with
    | none =>
      simp only [circuitOfEntry, hq, reduceCtorEq, false_iff, not_and, not_exists]
      intro hc block heq _
      have hinput : input = c.sampleQuery 32 := by
        injection heq with h1 _
        injection h1
      rw [hinput, Transcript.sampledState?_eq_some_iff.mpr ⟨hc, by norm_num, rfl⟩] at hq
      exact absurd hq (by simp)
    | some p =>
      obtain ⟨c', len⟩ := p
      obtain ⟨hc', hlen, hinput⟩ := Transcript.sampledState?_eq_some_iff.mp hq
      simp only [circuitOfEntry, hq]
      constructor
      · intro h
        split_ifs at h with hcond
        obtain ⟨rfl, hhalf⟩ := hcond
        cases h
        exact ⟨hc', answer, by rw [hinput], hhalf⟩
      · rintro ⟨hc, block, heq, hhalf⟩
        injection heq with hqe hblock
        have hinput' : input = c.sampleQuery 32 := by
          injection hqe
        rw [hinput'] at hinput
        obtain ⟨rfl, rfl⟩ := Transcript.sampleQuery_inj hc' hc hlen (by norm_num) hinput
        subst hblock
        simp only [hhalf, and_self, ↓reduceIte]
  all_goals
    simp only [circuitOfEntry, reduceCtorEq, false_iff, not_and, not_exists]
    intro _ block heq
    injection heq with h1 _
    injection h1 with h3 _
    cases h3

/-- **The circuit state that a log has the sample of a context from**: the valid state of the
first sample of 32 bytes in the log whose answer starts with the context, if there is one. -/
def circuitAt (before : blake3.Log) (context : Digest) : Option Transcript :=
  before.findSome? (circuitOfEntry context)

/-- **The circuit state of a context is the one whose sample the log has**, unless two answers
of the log to different queries agree in their first 32 bytes. -/
theorem circuitAt_eq {before : blake3.Log} {context : Digest} {c : Transcript} (hc : c.Valid)
    {block : Block}
    (hmem : (⟨⟨.transcript, c.sampleQuery 32⟩, block⟩ : Σ x : blake3.Query, blake3.range x.1)
      ∈ before)
    (hhalf : Transcript.half block = context)
    (hcollision : ¬before.HasProjCollision .transcript Transcript.half) :
    circuitAt before context = some c := by
  unfold circuitAt
  cases hfind : before.findSome? (circuitOfEntry context) with
  | none =>
    rw [List.findSome?_eq_none_iff] at hfind
    have := hfind _ hmem
    rw [circuitOfEntry_eq_some_iff.mpr ⟨hc, block, rfl, hhalf⟩] at this
    exact absurd this (by simp)
  | some c' =>
    obtain ⟨e, he, hentry⟩ := List.exists_of_findSome?_eq_some hfind
    obtain ⟨hvalid, block', rfl, hhalf'⟩ := circuitOfEntry_eq_some_iff.mp hentry
    by_contra hne
    refine hcollision ⟨c'.sampleQuery 32, c.sampleQuery 32, block', block, fun hq => ?_,
      hhalf'.trans hhalf.symm, he, hmem⟩
    exact hne (congrArg some (Transcript.sampleQuery_inj hvalid hc (by norm_num) (by norm_num) hq).1)

/-- The context that a state of the reduction's transcript holds: its first message, if it has
32 bytes. -/
def contextOf? (s : Transcript) : Option Digest :=
  match s.history with
  | .absorbed message :: _ => digest? message
  | _ => none

/-- **The inputs of the reduction, read from a log and a state of its transcript**: the inputs
for the circuit state that the log has the sample of the state's context from. They are
`noInputs` if the state holds no context or the log has no such sample. -/
noncomputable def inputsAt (key : Key) (layout : BitzLayout) (before : blake3.Log)
    (s : Transcript) : Bitz.Inputs :=
  match (contextOf? s).bind (circuitAt before) with
  | some c => inputsOfCircuit key layout c
  | none => noInputs

/-- **The reading of the inputs is right**, at a log that has the sample of the state's
context from a valid circuit transcript that a run left, and no two answers that agree in
their first 32 bytes. -/
theorem inputsAt_eq {key : Key} {layout : BitzLayout} {before : blake3.Log} {s c : Transcript}
    {context : Digest} (hcontext : contextOf? s = some context) (hc : c.Valid) {block : Block}
    (hmem : (⟨⟨.transcript, c.sampleQuery 32⟩, block⟩ : Σ x : blake3.Query, blake3.range x.1)
      ∈ before)
    (hhalf : Transcript.half block = context)
    (hcollision : ¬before.HasProjCollision .transcript Transcript.half)
    {claim : Pallas.Claim} {terminal : BitSumcheck.Terminal} {bits : BitSumcheckProof}
    (hleaves : Leaves key c claim terminal bits) :
    inputsAt key layout before s = Bitz.Inputs.of layout.grid claim terminal bits := by
  rw [inputsAt, hcontext, Option.bind_some, circuitAt_eq hc hmem hhalf hcollision]
  exact inputsOfCircuit_eq hleaves layout

end PQZcash.Hinoki.Composition.BitzTie
