module

public import PQZcash.Hinoki.Common.Key
public import PQZcash.Hinoki.Common.Check
public import PQZcash.Hinoki.Common.Verifier
public import PQZcash.Hinoki.Soundness.KeyConditions.Checks
meta import PQZcash.Hinoki.Common.Key
meta import PQZcash.Hinoki.Common.Check
meta import PQZcash.Hinoki.Common.Verifier
meta import PQZcash.Hinoki.Soundness.KeyConditions.Checks

@[expose] public section

/-!
# Comparing Lean with the three keys and two proofs of Hinoki's known-answer tests

`scripts/check-hinoki-common.sh` builds the keys and verifies both proofs in
Rust first. Only the compiled circuit, the two digests, the shape and the
proof bytes cross the boundary. Every challenge and claim is computed in Lean.
-/

open PQZcash.Hinoki PQZcash.Hinoki.Common

namespace CommonCheck

-- Standard BLAKE2s-256 vectors and the 64 bytes across the first two
-- BLAKE2Xs nodes in crates/hinoki/src/suite.rs.
open CompPoly.Bytes PQZcash.Hash.Blake2s

#guard (digest (Vector.replicate 8 0) []).toList ==
  (toListLE 32 0x69217a3079908094e11121d042354a7c1f55b6482ca1a51e1b250dfd1ed0eef9).reverse
#guard (digest (Vector.replicate 8 0) [97, 98, 99]).toList ==
  (toListLE 32 0x508c5e8c327c14e2e1a72ba34eeb452f37458b209ed63a294d999b4c86675982).reverse
#guard (weights (Vector.ofFn fun i => i.val.toUInt8) 0).toList ==
  (toListLE 32 0xd6e538eec69ab4715f111c3fdab718a94fe48dedab3dd8fa339caf66e19530ac).reverse ++
  (toListLE 32 0x7aedf60ba28aeae4151d85ce7eb26a1b9ccd7b0aca2e85405024700e4233c393).reverse

-- The two compact profiles in pcs/beep/mod.rs, including the slack
-- nibbles, sibling bounds and fixed cost of the second tree's salts.
#guard (schedule? 16 33427 #v[0xf0, 18, 4, 6, 4, 7]).any fun s =>
  (s.first.queries, s.second.queries, s.views) == (39, 34, 1383)
#guard (schedule? 15 29076 #v[0xef, 18, 4, 0x76, 3, 0x38]).any fun s =>
  let lens := s.lengths 0
  (s.first.queries, s.second.queries, s.views) == (37, 28, 1132) &&
    (lens.fixed, lens.minHashes, lens.maxHashes) == (19152, 27, 746)
#guard (schedule? 15 29076 #v[0xcf, 18, 4, 0x76, 3, 0x38]).isNone

def load (path : System.FilePath) : IO Key := do
  let bytes ← IO.FS.readBinFile path
  unless bytes.size ≥ 80 do throw <| IO.userError "short key header"
  let start := 80 + 32 * RingSwitch.wordAt bytes 72
  unless bytes.size ≥ start do throw <| IO.userError "short coefficient table"
  let relation ← IO.ofExcept (Relation.parse (bytes.extract start bytes.size))
  let some digest := circuitDigest? relation (bytes.extract 80 start)
    | throw <| IO.userError "unsupported circuit or invalid coefficient table"
  unless digest.toList == (bytes.extract 32 64).toList do
    throw <| IO.userError "circuit digest disagrees with Rust"
  let key : Key :=
    { domain := "known answers".toUTF8.toList
      circuitDigest := digest
      logRows := bytes[64]!.toNat, logBits := bytes[65]!.toNat
      frame := Vector.ofFn fun i => bytes[66 + i.val]!
      relation := relation }
  let some params := parameters? key | throw <| IO.userError "invalid S1 parameters"
  unless key.soundnessConditions do throw <| IO.userError "key fails the reduction hypotheses"
  unless (keyDigest key params.schedule.policy).toList == (bytes.extract 0 32).toList do
    throw <| IO.userError "key digest disagrees with Rust"
  return key

def describe : Failure → String
  | .key => "parameters"
  | .encoding => "encoding"
  | .instance => "instance"
  | .work => "circuit work"
  | .pallas => "Pallas"
  | .bits => "bit sumcheck"
  | .reduction => "BitZ"
  | .ringSwitch => "ring switch"
  | .opening reason remaining =>
    let why := match reason with
      | some .mask => "mask"
      | some .work => "work"
      | some .short => "short stream"
      | some .bound => "sampling limit"
      | some .zeroChallenge => "zero challenge"
      | some .equation => "final equation"
      | some .noLane => "no lane"
      | some .merkle => "Merkle opening"
      | some .leftover => "trailing data"
      | none => "unknown reason"
    s!"BEEP {why} with {remaining} bytes remaining"

def checkedKey (directory : System.FilePath) (name : String) (bits : ℕ) : IO Key := do
  let key ← load (directory / s!"{name}.key")
  unless checkKey key bits do
    throw <| IO.userError s!"{name} failed the soundness check for {bits} bits"
  IO.println s!"{name} soundness bound 2^-{bits} at 2^64 total queries"
  return key

def compare (directory : System.FilePath) (name : String) (bits : ℕ)
    (inputs : List (List CompElliptic.Fields.Pasta.Fp)) : IO Unit := do
  let key ← checkedKey directory name bits
  let proof ← IO.FS.readBinFile (directory / s!"{name}.proof")
  match (Common.run key inputs proof.toList).runTables tables with
  | .ok _ => IO.println s!"{name} accepted ({proof.size} bytes)"
  | .error why => throw <| IO.userError s!"{name} failed at {describe why}"
  let reject := fun input (bytes : ByteArray) expected => do
    let result := (Common.run key input bytes.toList).runTables tables
    match result with
    | .error why =>
      unless why = expected do
        throw <| IO.userError s!"{name} failed at {describe why}, expected {describe expected}"
    | .ok _ => throw <| IO.userError s!"{name} accepted a case rejected by Rust"
  reject inputs (proof.extract 0 (proof.size - 1)) .encoding
  reject inputs (proof.push 0) .encoding
  if name == "binary_circuit" then
    reject [[256]] proof .instance
    let last := proof.size - 1
    reject inputs (proof.set! last (proof[last]! ^^^ 1)) (.opening (some .merkle) 0)
  IO.println s!"{name} rejection cases matched"

end CommonCheck

def main (args : List String) : IO Unit := do
  let [directory] := args | throw <| IO.userError "expected the exported key and proof directory"
  let _ ← CommonCheck.checkedKey directory "product_gate" 48
  IO.println "product_gate digests matched"
  CommonCheck.compare directory "binary_circuit" 51 [[77]]
  CommonCheck.compare directory "indexed_lookup" 48 []
