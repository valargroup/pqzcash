module

public import PQZcash.Hinoki.Common.Suite
public import PQZcash.Hinoki.Key
public import PQZcash.Hinoki.Beep.Mask

@[expose] public section

/-!
# Hinoki's compact opening with a trailing zero suffix

The frame of this profile starts with three flag bits. Only the occupied
prefix of the message contributes to the dimension at each BEEP level.
See `crates/hinoki/src/pcs/beep/mod.rs` and `compact_mask.rs`.
-/

namespace PQZcash.Hinoki.Common

open Beep CompPoly.Bytes CompPoly.DelimitedCodec

def pads : ℕ := 3072

def lanes (p : Policy) : ℕ := 2 ^ (p.first.lanesLog + p.second.lanesLog)

/-- The pads and complete blocks of masked data precede the zero suffix. -/
def occupied (p : Policy) : ℕ := pads + nextMultiple p.dataWords (lanes p)

def maskLayout (p : Policy) : Mask.Layout :=
  ⟨p.dataWords, occupied p, lanes p, pads⟩

def frame (p : Policy) : Vector UInt8 6 :=
  p.frame.set 0 (p.frame[0] ||| 0x20)

/-- All per-level counts are derived once from the same policy. -/
structure Schedule where
  policy : Policy
  first : Security
  second : Security
  finalWords : ℕ
  deriving DecidableEq

def schedule (p : Policy) : Schedule :=
  let dim := occupied p / 2 ^ p.first.lanesLog
  let finalWords := occupied p / lanes p
  { policy := p
    first := securityAt (p.first.code p.packedLog) dim (p.slackLogs.map (·.first)) p.queryWork
    second := securityAt (p.second.code p.secondLog) finalWords
      (p.slackLogs.map (·.second)) p.queryWork
    finalWords := finalWords }

def Schedule.views (s : Schedule) : ℕ :=
  let p := s.policy
  2 + Policy.foldViews s.first p.packedLog p.first.lanesLog
    + s.first.queries * 2 ^ p.first.lanesLog + s.second.bindingSamples p.secondLog
    + Policy.foldViews s.second p.secondLog p.second.lanesLog
    + s.second.queries * (2 ^ p.second.lanesLog - 1) + s.finalWords

/-- Only the second tree has salts. Include them in the fixed length. -/
def Schedule.lengths (s : Schedule) (before : ℕ) : OpeningLengths :=
  let p := s.policy
  let a := siblingBounds s.first.queries s.first.positions
  let b := siblingBounds s.second.queries s.second.positions
  { fixed := before + (s.views - 2) * 16 + 2 * (p.first.lanesLog + p.second.lanesLog + 2) * 8
      + 32 + s.second.queries * 32
    minHashes := a.least + b.least
    maxHashes := a.greatest + b.greatest }

/-- Recover the policy from the key. Re-encoding also checks every flag,
including the two slack nibbles, and the packed logarithm. -/
def schedule? (logWords dataWords : ℕ) (bytes : Vector UInt8 6) : Option Schedule := do
  let log := max logWords (arity (dataWords + pads))
  let rate := fun (i : Fin 6) => bytes[i].toNat % 16
  let slack := fun (i : Fin 6) => bytes[i].toNat / 16
  let slacks ← if slack 3 = 0 ∧ slack 5 = 0 then pure none else do
    guard (0 < slack 3 ∧ slack 3 ≤ 7 ∧ 0 < slack 5 ∧ slack 5 ≤ 7)
    pure (some (⟨slack 3 + 7, slack 5 + 7⟩ : Slacks))
  let fold := bytes[4].toNat
  let p : Policy := ⟨log, ⟨4, rate 3⟩, ⟨fold, rate 5⟩, bytes[1].toNat, slacks, dataWords⟩
  guard (10 ≤ log ∧ log ≤ 18 ∧ 4 ≤ rate 3 ∧ rate 3 ≤ 7 ∧ 5 ≤ rate 5 ∧ rate 5 ≤ 8)
  guard (3 ≤ fold ∧ fold ≤ 4 ∧ p.queryWork ≤ 24 ∧ frame p = bytes)
  let s := schedule p
  guard (s.first.bindingSamples log ≤ 2 ∧ s.first.queries ≤ s.first.positions
    ∧ s.second.queries ≤ s.second.positions)
  guard (divCeil dataWords (lanes p) ≤ pads - divCeil pads (lanes p)
    ∧ s.views + 2 ^ p.first.lanesLog ≤ pads)
  return s

/-- The policy and proof shape are derived from the same grid and masks. -/
structure Parameters where
  schedule : Schedule
  witnessWords : ℕ
  shape : ProofShape

def parameters? (key : Key) : Option Parameters := do
  let layout ← key.bitz?
  let masks := BinaryMasks.ofLayout layout key.relation.binaryArity
  let s ← schedule? layout.grid.logWords masks.committedWords key.frame
  let lengths := masks.proofLengths layout key.relation.binaryGates key.relation.compactWork
  return { schedule := s, witnessWords := masks.witnessWords
           shape := { rounds := key.logBits, pallas := key.relation.pallasLayout.proofLength
                      reduction := lengths.reduction
                      opening := s.lengths lengths.openingPrefix } }

/-- The v2 key digest, given the compiled circuit digest. The S1 fixture
loader computes the latter with `Common.circuitDigest?`. -/
def keyDigest (key : Key) (p : Policy) : Digest :=
  let slack := p.slackLogs.getD ⟨8, 8⟩
  domain "zcash/halo2-hinoki/key/v2" (encodeU64 key.domain.length ++ key.domain
    ++ key.circuitDigest.toList ++ [key.logRows.toUInt8, key.logBits.toUInt8]
    ++ (frame p).toList ++ encodeU64 p.dataWords ++ encodeU64 128 ++ encodeU64 128
    ++ toListLE 4 8 ++ encodeU64 2 ++ [slack.first.toUInt8, slack.second.toUInt8] ++ toListLE 4 10)

end PQZcash.Hinoki.Common
