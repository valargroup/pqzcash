module

public import PQZcash.Hinoki.Spec.Keygen.FixedMask

@[expose] public section

/-!
# The two-level BEEP key policy

The audit drivers open the packed message with four folds at the first level and three
at the second. Given the layout and explicit Johnson slacks, reproduce the integer
rounding in `pcs/beep/mod.rs` to derive query counts and serialize the opening schedule.
-/

namespace PQZcash.Hinoki.Spec

namespace KeyPolicy

def ceilDiv (n d : Nat) : Nat := (n + d - 1) / d

def ceilLog (n : Nat) : Nat :=
  if n ≤ 1 then 0 else (n - 1).log2 + 1

def ceilSqrt (n : Nat) : Nat :=
  let root := n.sqrt
  if root * root = n then root else root + 1

/-- The default Johnson parameters enter the fold schedule even with explicit slacks. -/
def defaultJohnson (positions rateLog : Nat) : Nat × Nat :=
  let root := ceilSqrt (positions * positions * 2 ^ (16 - rateLog))
  let bad := (255 * positions - root) / 256
  let list := ceilDiv (ceilSqrt (2 ^ (50 - rateLog)) - 65536) (2 ^ (18 - rateLog) - 1)
  (bad, list)

def johnson (positions dimension slackLog : Nat) : Nat × Nat :=
  let agreement := ceilSqrt (positions * dimension) + ceilDiv positions (2 ^ slackLog)
  let overlap := dimension - 1
  let list := positions * (agreement - overlap) /
    (agreement * agreement - positions * overlap)
  (agreement, list)

/-- Stop at the first accepted 64-bit mantissa bound. Once the agreement set has been
exhausted, the next draw gives the Rust fallback `agreement + 1`. -/
def distinctQueries (positions agreement requiredBits : Nat) : Nat :=
  go agreement 0 (2 ^ 64) 0
where
  go : Nat → Nat → Nat → Nat → Nat
    | 0, i, _, _ => i + 1
    | remaining + 1, i, mantissa, exponent =>
      let rounded := ceilDiv (mantissa * (agreement - i)) (positions - i)
      let shift := 64 - rounded.log2
      let m := rounded * 2 ^ shift
      let e := exponent + shift
      if e > requiredBits ∨ (e = requiredBits ∧ m = 2 ^ 64) then i + 1
      else go remaining (i + 1) m e

structure Level where
  positions : Nat
  queries : Nat
  foldWork : Nat
  batchWork : Nat
  bindingSamples : Nat
  foldSamples : List Nat

/-- Compute the per-level measurements in the explicit-slack policy. `dimension` counts
the occupied prefix of each lane after this level's folds. -/
def level (log foldLog rateLog slackLog dimension queryWork : Nat)
    (foldRaise : Nat := 0) : Level :=
  let positions := 2 ^ (log - foldLog + rateLog)
  let (defaultBad, defaultList) := defaultJohnson positions rateLog
  let (agreement, list) := johnson positions dimension slackLog
  let bad := positions - agreement
  let batchWork := ceilLog list
  let defaultBits := 128 + 3 * (128 + ceilLog defaultList) + 2 * ceilLog (defaultBad + 1)
  let minimumBits := 128 + 3 * (128 + batchWork) - 2 * (bad + 1).log2
  let sampleBits := max defaultBits minimumBits
  let finalAgreement := min (agreement + foldLog * foldRaise) (positions - 1)
  { positions
    queries := distinctQueries positions finalAgreement (129 - queryWork)
    foldWork := ceilLog ((bad + 1) / (foldRaise + 1) + 2 * list)
    batchWork
    bindingSamples := ceilDiv (128 + 2 * batchWork) (128 - log)
    foldSamples := (List.range foldLog).map fun i => ceilDiv sampleBits (128 - (log - (i + 1))) }

def Level.fields (l : Level) : List Nat :=
  [l.positions, l.queries, l.foldWork, l.batchWork, l.bindingSamples] ++ l.foldSamples

/-- A fold discloses two field words for every sample and two additional field words. -/
def Level.foldViews (l : Level) : Nat :=
  (l.foldSamples.map fun n => 2 * n + 2).sum

end KeyPolicy

/-- The 23 little-endian `u64` values of the audit drivers' `key/policy` record,
before serialization. `packedLog` is the selected log in the frame. -/
def policy (active packedLog rate0 rate1 slack0 slack1 queryWork : Nat) : List Nat :=
  let stop := messageEnd active 128
  let l0 := KeyPolicy.level packedLog 4 rate0 slack0 (stop / 16) queryWork
  let l1 := KeyPolicy.level (packedLog - 4) 3 rate1 slack1 (stop / 128) queryWork
  let views := 2 + l0.foldViews + 16 * l0.queries + l1.bindingSamples +
    l1.foldViews + 7 * l1.queries + stop / 128
  [active, 2 ^ packedLog, 128, stop, pads active 128, views] ++ l0.fields ++ l1.fields

theorem policy_length (active packedLog rate0 rate1 slack0 slack1 queryWork : Nat) :
    (policy active packedLog rate0 rate1 slack0 slack1 queryWork).length = 23 := by
  simp [policy, KeyPolicy.Level.fields, KeyPolicy.level]

theorem policy_js2 :
    policy 30916 16 6 8 14 10 18 =
      [30916, 65536, 128, 34048, 2082, 1047, 262144, 32, 18, 13, 2, 6, 6, 6, 5,
        131072, 25, 17, 9, 2, 5, 5, 5] := by decide +kernel

theorem policy_ks_auth :
    policy 3692 13 4 7 12 10 13 =
      [3692, 8192, 128, 6784, 1624, 1229, 8192, 54, 13, 10, 2, 5, 5, 5, 5,
        8192, 32, 13, 9, 2, 5, 5, 5] := by decide +kernel

end PQZcash.Hinoki.Spec
