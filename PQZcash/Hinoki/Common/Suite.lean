module

public import PQZcash.Hash.Blake2s
public import PQZcash.Hinoki.Transcript
import all Init.Data.String.Defs

@[expose] public section

/-!
# The Hinoki S1 suite in zakura-core/common

The verifier's oracle interface is named `blake3` after the earlier implementation.
Here it supplies the same kinds of queries to different concrete functions. A block
of a stream now consists of two consecutive BLAKE2Xs nodes. Digest queries only
read the first 32 bytes. No randomness assumption is needed to execute these tables.
-/

namespace PQZcash.Hinoki.Common

open Hash.Blake2s (digest root output)
open CompPoly.Bytes CompPoly.DelimitedCodec

/-- The last two bytes select the tree or suite personalization. -/
def personal (kind : Char) : Vector UInt8 8 :=
  #v[72, 105, 110, 111, 107, 105, kind.toNat.toUInt8, 49]

def domain (label : String) (input : List UInt8) : Digest :=
  let bytes := label.toUTF8.toList
  digest (personal 'S') (encodeU64 bytes.length ++ bytes ++ input)

def stream (seed : Digest) (i : ℕ) : Block :=
  output seed (UInt32.ofNat (2 * i)) ++ output seed (UInt32.ofNat (2 * i + 1))

def mixer (seed : Digest) : ℕ → Block :=
  stream (root none (domain "Halo2 BEEP compact mixer v1" seed.toList).toList)

def weights (seed : Digest) : ℕ → Block :=
  stream (root (some seed) "Hinoki/S1/binary-weights".toUTF8.toList)

/-- Transcript.sample appends an unfinished frame. Walk the frames to distinguish
it from the digest used for work, even if a message ends in the same nine bytes. -/
def pending : ℕ → List UInt8 → Bool
  | 0, _ | _, [] => false
  | fuel + 1, tag :: rest =>
    let len := ofListLE (rest.take 8)
    let tail := rest.drop 8
    if tail.isEmpty then tag == 1 && len != 0
    else pending fuel (tail.drop len)

def transcript (ctx : Context) (input : List UInt8) : Block :=
  let label := if ctx = .circuitWork then "zcash/halo2-blake2s-bitz/work/v1" else ctx.string
  let hash := domain label input
  match ctx with
  | .circuitWork | .openingWork => hash ++ Vector.replicate 32 (0 : UInt8)
  | _ => if pending input.length input then stream (root none hash.toList) 0
         else hash ++ Vector.replicate 32 (0 : UInt8)

def tables : blake3.Tables := fun i =>
  match i with
  | .transcript => fun (ctx, input) => transcript ctx input
  | .merkleLeaf => digest (personal 'L')
  | .merkleSaltedLeaf => digest (personal 'A')
  | .merkleNode => digest (personal 'N')
  | .bindingWeights => fun (seed, index) => weights seed index

end PQZcash.Hinoki.Common
