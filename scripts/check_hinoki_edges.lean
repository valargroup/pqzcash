import PQZcash.Hinoki.TraceRefinement.Release

open PQZcash.Hinoki.Spec
open PQZcash.Hinoki.TraceRefinement

private def frame (tag : Nat) (v : ByteArray) := bytes [tag] ++ le v.size ++ v

-- One DEEP sample and two batch samples suffice to exercise the fold guard.
private def foldEvents (x : Nat) : ByteArray :=
  let field := numbers [0,0]
  let absorb := frame 0 field
  let sample := frame 1 field
  let nonce := frame 0 (le 0)
  sample ++ absorb ++ absorb ++ absorb ++ absorb ++ nonce ++
    frame 1 (numbers [x,0]) ++ nonce ++ sample ++ sample

private def folds (x y : Nat) (first : Bool) : Except String (Nat × Nat) := do
  let raw := foldEvents x ++ foldEvents y
  let frames ← TranscriptReplay.readFrames raw 0 raw.size
  TranscriptReplay.checkFolds raw frames 0 ⟨1,1,#[1,1]⟩ first

private def checkBranches : IO Unit := do
  match folds 0 1 true with
  | .error e => unless e.startsWith "zero initial BEEP fold challenge" do throw (IO.userError e)
  | .ok _ => throw (IO.userError "zero initial fold accepted")
  for (x,y,first,lane) in [(0,1,false,2),(1,0,true,1),(1,1,true,3),(2,2,false,0)] do
    let (omitted,stop) ← IO.ofExcept (folds x y first)
    unless omitted == lane && stop == 20 do throw (IO.userError "fold guards or omitted lane")
  -- At zero work bits every candidate qualifies. Only nonce zero is first.
  let digest := numbers [0,0,0,0]
  IO.ofExcept (OpeningWork.checkNonce digest 0 0 17)
  match OpeningWork.checkNonce digest 1 0 17 with
  | .error e => unless e.endsWith "skipped an earlier valid nonce" do throw (IO.userError e)
  | .ok _ => throw (IO.userError "later nonce accepted")

-- Controlled primitive effects. None of these examples assert that a captured
-- random stream contains a rejected coordinate.
def main : IO Unit := do
  checkBranches
  let q := 2^64 - 59
  let x := numbers [2,3]
  let y := numbers [q-1,4]
  let bad := numbers [1,q]
  let bad' := numbers [q,0]
  let values := #[bad',x,y]
  let draw := fun i => values[i]?.getD .empty
  let raw := x ++ bad ++ bad' ++ y
  unless roundPads raw 16 2 3 draw == some (x ++ x ++ y ++ y) do
    throw (IO.userError "round pad replacement order")
  unless (roundPads raw 16 2 2 draw).isNone && (roundPads raw 16 2 4 draw).isNone &&
      (roundPads raw 16 2 3 (fun _ => .empty)).isNone do
    throw (IO.userError "unsupported entropy read accepted")
  let frames ← IO.ofExcept (TranscriptReplay.readFrames
    (bytes [1] ++ le 16 ++ bad ++ bytes [1] ++ le 16 ++ y) 0 50)
  let stop ← IO.ofExcept (CircuitWire.fp64Sample (bytes [1] ++ le 16 ++ bad ++ bytes [1] ++ le 16 ++ y)
    frames 0)
  unless stop == 2 do throw (IO.userError "fp64 rejection stopped too early")
  let record := (Proof.mk x y x y x y x).record
  let w ← IO.ofExcept (decodeWire record)
  unless w.record == record do throw (IO.userError "wire round trip")
  for invalid in [record.push 0,record.extract 0 (record.size-1),le (2^32) ++ record] do
    if let .ok _ := decodeWire invalid then throw (IO.userError "invalid wire length accepted")
  IO.println "fold guards, omitted lanes, work, fp64, entropy and wire edge cases passed"
