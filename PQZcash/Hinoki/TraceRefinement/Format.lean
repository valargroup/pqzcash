module
public import PQZcash.Hinoki.Spec.Prover.HonestRun

@[expose] public section
namespace PQZcash.Hinoki.TraceRefinement
open Spec

structure KeyTrace where
  circuit : Circuit
  assembly : ByteArray
  sections : Sections
  key : KeyImage
  expansion : Expansion
  program : ByteArray

structure Run extends Evidence where
  keyDigest : ByteArray
  x : ByteArray
  inputs : ByteArray
  grid : ByteArray
  values : ByteArray
  advice : ByteArray
  wire : ByteArray
  result : ByteArray
  status : ByteArray

/-- A bounded read for each of seven length-delimited wire parts. -/
def decodeWire (raw : ByteArray) : Except String Proof := do
  let mut offset := 0
  let mut parts := #[]
  for i in [:7] do
    if offset+8 > raw.size then throw s!"wire length {i}"
    let n := readLE raw offset 8
    offset := offset+8
    if n ≥ 2^32 || offset+n > raw.size then throw s!"wire size {i}"
    parts := parts.push (raw.extract offset (offset+n))
    offset := offset+n
  if offset != raw.size then throw "wire trailing bytes"
  return ⟨parts[0]!,parts[1]!,parts[2]!,parts[3]!,parts[4]!,parts[5]!,parts[6]!⟩

end PQZcash.Hinoki.TraceRefinement
