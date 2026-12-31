module
public import PQZcash.Hinoki.Spec.Keygen.Preprocess
public import PQZcash.Hinoki.Spec.Keygen.PallasRelation

@[expose] public section

/-!
# From witness data to the Step 1 message

The packed grid supplies the witness bits. The recorded randomness tape supplies the
round pads and the pads for arithmetic and binary claims. Together they form the
logical data words. Step 1 commits to a larger physical message in which groups of
words share pads at fixed positions. Step 7 assigns each pad home the sum of the
weights on its copies so that the physical inner product equals the logical one.
-/

namespace PQZcash.Hinoki.Spec

/-- Derive draw `i` from the capture driver’s deterministic tape. -/
def seedAt (tape : ByteArray) (i : Nat) :=
  hash ("hinoki-trace/v1".toUTF8 ++ tape ++ le i)

/-- Only a rejected fp64 round pad draws another seed. The count is
provisional until dataWords verifies every rejection and exhaustion. -/
def redraws (seeds : ByteArray) := seeds.size / 32 - 5

/-- Reconstruct the five scheduled seeds and any extra draws for rejected round pads. -/
def seedTape (tape : ByteArray) (extra : Nat) :=
  (List.range (5+extra)).foldl (fun b i => b ++ seedAt tape i) ByteArray.empty

/-- Encode the expected word counts for each mask stream, including single-word redraws. -/
def readCounts (p : Profile) (l : Layout) (extra : Nat) :=
  numbers ([l.witness-l.first] ++ List.replicate extra 1 ++ [4*p.arith,l.active-l.witness-1,3072])

/-- Multiply two packed field elements modulo X¹²⁸ + X⁷ + X² + X + 1. -/
def gfMul (a b : Nat) : Nat := Id.run do
  let mut x := a
  let mut y := b
  let mut acc := 0
  for _ in [:128] do
    if y % 2 == 1 then acc := acc ^^^ x
    x := ((x <<< 1) % (2^128)) ^^^ ((x >>> 127)*135)
    y := y >>> 1
  return acc

/-- Read the little-endian field word at word index `i`. -/
def word128 (b : ByteArray) (i : Nat) := readLE b (16*i) 16

def fieldWords (count : Nat) (f : Nat → Nat) : ByteArray := Id.run do
  let mut b := ByteArray.emptyWithCapacity (16*count)
  for i in [:count] do
    let x := f i
    for j in [:16] do b := b.push (x >>> (8*j)).toUInt8
  return b

def arithmeticPads (p : Profile) (seed : ByteArray) : ByteArray := Id.run do
  let raw := masks seed (64*p.arith)
  let mut out := ByteArray.empty
  let mut x := 0
  let mut y := 0
  for i in [:p.arith] do
    let isProduct := (i ≥ p.messages && i < p.messages + (if p.products < 4 then 6 else 3)*p.products &&
      (i-p.messages)%3 == 2) || (p.products ≥ 4 && i+6 ≥ p.arith && (p.arith-i)%3 == 1)
    let z := (if isProduct then x*y else readLE raw (64*i) 64) % FieldRelation.modulus
    out := out ++ le z 32
    x := y
    y := z
  return out

def binaryPads (p : Profile) (l : Layout) (seed : ByteArray) :=
  let count := l.active - l.witness - 1
  let raw := masks seed (16*count)
  let stop := l.gkrRounds + 6*(p.rowLog+1)
  let circuit := stop + 1 + 2*p.productLog
  let atWord := word128 raw
  fieldWords (count+1) fun i =>
    if i == count then gfMul (atWord (i-1)) (atWord (i-1))
    else if (i ≥ l.gkrRounds && i < stop && (i-l.gkrRounds)%3 == 2) ||
            (i ≥ circuit && i < circuit+6 && (i-circuit)%3 == 2) then
      gfMul (atWord (i-2)) (atWord (i-1))
    else atWord i

def canonicalPair (b : ByteArray) (off : Nat) : Bool :=
  off+16 ≤ b.size && readLE b off 8 < 2^64-59 && readLE b (off+8) 8 < 2^64-59

/-- A rejected coordinate invalidates both components of the pair.
Consume one whole additional stream per replacement, in slot order. -/
def roundPads (raw : ByteArray) (start count extra : Nat) (draw : Nat → ByteArray) :
    Option ByteArray := do
  guard (start+16*count ≤ raw.size)
  let mut out := raw
  let mut used := 0
  for i in [:count] do
    let off := start+16*i
    for _ in [:extra-used] do
      if canonicalPair out off then break
      let b := draw used
      guard (b.size == 16)
      used := used+1
      out := out.extract 0 off ++ b ++ out.extract (off+16) out.size
    guard (canonicalPair out off)
  guard (used == extra)
  return out

/-- Assemble logical witness and pad words, requiring the recorded redraw count to match. -/
def dataWords (p : Profile) (l : Layout) (grid tape : ByteArray) (extra : Nat) : Option ByteArray := do
  guard (grid.size ≤ l.first*16 && tape.size == 8)
  let raw := masks (seedAt tape 0) ((l.witness-l.first)*16)
  let cut := (l.pallasStart-l.first)*16
  let tail ← roundPads raw (cut-32*l.logBits) (2*l.logBits) extra fun i =>
    masks (seedAt tape (1+i)) 16
  return grid ++ ByteArray.mk (Array.replicate (l.first*16-grid.size) 0) ++
    tail.extract 0 cut ++ arithmeticPads p (seedAt tape (1+extra)) ++
    tail.extract (cut+32*p.arith) tail.size ++ binaryPads p l (seedAt tape (2+extra))

/-- Place the logical data and tape-derived pads in the physical BEEP message. -/
def masked (l : Layout) (data tape : ByteArray) (extra : Nat) :=
  let raw := masks (seedAt tape (3+extra)) (3072*16)
  fieldWords (2^l.packed) (maskedWord 0 Nat.xor (word128 raw) (word128 data) l.active 128)

/-- Lift logical weights to the same fixed placement as the masked message. -/
def extended (l : Layout) (weights : ByteArray) :=
  fieldWords (2^l.packed) (physicalWeight 0 Nat.xor (word128 weights) l.active 128)

end PQZcash.Hinoki.Spec
