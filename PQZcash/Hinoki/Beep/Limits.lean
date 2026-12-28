import PQZcash.Hinoki.Beep.Opening
import PQZcash.Hinoki.Beep.Scales

/-!
# The verifier within limits on its samples

The Rust samples in four places until a sample will do, with no limit: a challenge of the fp64
bit sumcheck (`Fq2::sample`), a prime of the BitZ reduction (`sample` in
`prime_fingerprints.rs`), the positions of a level's queries (`Transcript::positions`), and a
scale of the compact mask (`Layout::visit`). A computation here is finite, so the model puts a
limit on each, and the verifier refuses a proof that meets one. The stages take their limits as
parameters. `Key.verify` fixes them: `BitSumcheck.sampleAttempts`, `Bitz.primeAttempts` and
`Beep.bounds`.

This file has the verifier with the limits as a parameter, so that the model can be compared
with a verifier that gives up later.

* `SamplingLimits` holds the four limits, and `SamplingLimits.verifier` is the model's.
* `Key.verifyWithin limits` is the verifier within the limits: the seven stages as
  `Key.verify` runs them, on the bytes of a proof, where each stage that samples takes its
  limit from `limits`.
* `Key.verify_eq_verifyWithin`: `Key.verify` is the verifier within the model's limits.
* `Key.FindsScalesOf key bytes` names what the limit on a scale rests on, for the bytes of a
  proof: the stream of the verifier's mixer has no scale of the key's mask past the model's
  limit, for the seed of the proof that the bytes decode to
  (`PQZcash/Hinoki/Beep/Scales.lean`).

## What is proved

The equation, by unfolding. That larger limits change no decision but with a small chance is in
`PQZcash/Hinoki/Soundness/Composition/Limits/`.
-/

namespace PQZcash.Hinoki

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

/-- **The limits that the model puts on the verifier's samples**, where the Rust has none. -/
structure SamplingLimits where
  /-- The number of samples that a challenge of the bit sumcheck may take. -/
  challenge : ℕ
  /-- The number of candidates that a prime of the BitZ reduction may take. -/
  prime : ℕ
  /-- The bounds of the opening: the samples that the positions of a level's queries may take,
  and the reads that a scale of the mask may take. -/
  opening : Beep.Bounds

namespace SamplingLimits

/-- **The model's limits**: 3 samples for a challenge, 4,500 candidates for a prime, 2,048
samples for the positions of a level, and 4 reads for a scale. -/
def verifier : SamplingLimits :=
  { challenge := BitSumcheck.sampleAttempts, prime := Bitz.primeAttempts, opening := Beep.bounds }

/-- Limits that are at least other limits, one by one. -/
def Within (few many : SamplingLimits) : Prop :=
  few.challenge ≤ many.challenge ∧ few.prime ≤ many.prime
    ∧ few.opening.samples ≤ many.opening.samples ∧ few.opening.scales ≤ many.opening.scales

end SamplingLimits

/-- **The verifier through the fp64 bit sumcheck, within limits**: as `Key.bitSumcheckOfBytes`,
where a challenge takes `limits.challenge` samples at most. -/
def Key.bitSumcheckOfBytesWithin (key : Key) (limits : SamplingLimits)
    (publicInputs : List (List CompElliptic.Fields.Pasta.Fp)) (bytes : List UInt8) :
    Blake3Comp (Option (Except Pallas.Exchange BitSumcheck.Run)) :=
  key.pallasOfBytes publicInputs bytes >>= fun
    | some (.ok (proof, pallas)) =>
      key.bitSumcheckWithin limits.challenge pallas.batch.words proof pallas.transcript
        >>= fun bits => Pure.pure (some (.ok { proof := proof, pallas := pallas, bits := bits }))
    | some (.error exchange) => Pure.pure (some (.error exchange))
    | none => Pure.pure none

/-- **The verifier through the BitZ reduction, within limits**: as `Key.bitzOfBytes`, where a
prime takes `limits.prime` candidates at most. -/
def Key.bitzOfBytesWithin (key : Key) (limits : SamplingLimits)
    (publicInputs : List (List CompElliptic.Fields.Pasta.Fp)) (bytes : List UInt8) :
    Blake3Comp (Option (Except Pallas.Exchange Bitz.Run)) :=
  key.bitSumcheckOfBytesWithin limits publicInputs bytes >>= fun
    | some (.ok through) =>
      match through.bits with
      | .ok bits =>
        key.bitzReductionUsing Bitz.claimOf limits.prime through.pallas.claim bits.terminal
            through.proof bits.transcript
          >>= fun reduction =>
            Pure.pure (some (.ok { through := through, reduction := reduction }))
      | .error _ => Pure.pure (some (.ok { through := through, reduction := none }))
    | some (.error exchange) => Pure.pure (some (.error exchange))
    | none => Pure.pure none

/-- **The verifier through the ring switch, within limits**: as `Key.ringSwitchOfBytes`, after
the stages within the limits. The ring switch itself has no limit. -/
def Key.ringSwitchOfBytesWithin (key : Key) (limits : SamplingLimits)
    (publicInputs : List (List CompElliptic.Fields.Pasta.Fp)) (bytes : List UInt8) :
    Blake3Comp (Option (Except Pallas.Exchange RingSwitch.Run)) :=
  key.bitzOfBytesWithin limits publicInputs bytes >>= fun
    | some (.ok through) =>
      match through.reduction with
      | some (.ok reduction) =>
        key.ringSwitchUsing RingSwitch.Circuit.answer reduction through.through.proof
          >>= fun switch => Pure.pure (some (.ok { through := through, switch := switch }))
      | _ => Pure.pure (some (.ok { through := through, switch := none }))
    | some (.error exchange) => Pure.pure (some (.error exchange))
    | none => Pure.pure none

/-- **The verifier, on the bytes of a proof, within limits**: as `Key.beepOfBytes`, where the
opening takes the bounds `limits.opening`. -/
def Key.beepOfBytesWithin (key : Key) (limits : SamplingLimits)
    (publicInputs : List (List CompElliptic.Fields.Pasta.Fp)) (bytes : List UInt8) :
    Blake3Comp (Option (Except Pallas.Exchange Beep.Run)) :=
  key.ringSwitchOfBytesWithin limits publicInputs bytes >>= fun
    | some (.ok through) =>
      match through.switch with
      | some (.ok switched) =>
        key.beepOpeningWithin limits.opening switched.packed switched.rest >>= fun opening =>
          Pure.pure (some (.ok { through := through, opening := opening }))
      | _ => Pure.pure (some (.ok { through := through, opening := none }))
    | some (.error exchange) => Pure.pure (some (.error exchange))
    | none => Pure.pure none

/-- **Whether the verifier within limits accepts the bytes of a proof**: the seven stages run
on the bytes, each within its limit, and the last one accepts. With limits that no run meets,
this is the Rust's `verify`. -/
def Key.verifyWithin (key : Key) (limits : SamplingLimits)
    (publicInputs : List (List CompElliptic.Fields.Pasta.Fp)) (bytes : List UInt8) :
    Blake3Comp Bool :=
  key.beepOfBytesWithin limits publicInputs bytes >>= fun result =>
    Pure.pure (Beep.accepted result)

/-- **The verifier is the verifier within the model's limits.** -/
theorem Key.verify_eq_verifyWithin (key : Key)
    (publicInputs : List (List CompElliptic.Fields.Pasta.Fp)) (bytes : List UInt8) :
    key.verify publicInputs bytes
      = key.verifyWithin SamplingLimits.verifier publicInputs bytes := rfl

/-- **That the seed of a proof finds every scale of the key's mask**, within the model's limit
on the reads of a scale: for the proof that the bytes decode to, the stream that the verifier's
mixer derives from the proof's seed never meets the bound on the reads of a scale. The proof
carries the seed, and the prover chose it. Bytes that are no proof have the property, and so
has every proof for a key with no policy.

It is a statement about BLAKE3 at one seed. A seed without it has 64 bytes of zero in a row in
its stream, where the four reads of a scale fall. That BLAKE3 has no such seed is not proved,
and nothing here bounds the chance of a proof with one: the stream is not one of the oracles. -/
def Key.FindsScalesOf (key : Key) (bytes : List UInt8) : Prop :=
  ∀ policy proof, key.policy? = some policy → key.decodeProof? bytes = some proof →
    Beep.Mask.visit policy.maskLayout (Beep.blake3Mixer proof.mixerSeed) Beep.bounds.scales
      ≠ .error .bound

end PQZcash.Hinoki
