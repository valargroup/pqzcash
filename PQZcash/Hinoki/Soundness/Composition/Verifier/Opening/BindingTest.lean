import PQZcash.Hinoki.Soundness.Composition.Verifier.Opening.Binding
import PQZcash.Hinoki.Soundness.Beep.Tests

/-!
# The class of the binding points, decided by a function that is computed

`bindingAccept` (`PQZcash/Hinoki/Soundness/Composition/Verifier/Opening/Binding.lean`) decides,
under `open Classical`, whether two points are in the binding set of the state that they are
sampled from. This file gives the same function computed, and the lemma that the two agree.

* `bindingRootSeed? s`: the root and the seed that a state of the binding points absorbed, read
  back from its history (`bindingRootSeed?_bindingState`).
* `bindingAcceptTest p read log s block`: the state is that of the binding points of the root
  and the seed it holds, and the points are in the binding set of the word that the log gives
  the root (`Beep.bindingSetTest`, a search through every message). It is `bindingAccept`
  (`bindingAcceptTest_eq`).
-/

namespace PQZcash.Hinoki.Composition.Opening

open PQZcash.Fields
open Beep (Policy bindingSet policyHeader)
open Beep.Join (seededClaim)

/-- **A digest from its bytes**, if there are 32 of them. -/
def digestOf? (bytes : List UInt8) : Option Digest :=
  if h : bytes.length = 32 then some ⟨bytes.toArray, by simp [h]⟩ else none

/-- The bytes of a digest give the digest back. -/
theorem digestOf?_toList (d : Digest) : digestOf? d.toList = some d := by
  unfold digestOf?
  simp only [Vector.length_toList, ↓reduceDIte, Option.some.injEq]
  exact Vector.ext fun i hi => by simp

/-- **The root and the seed of a state of the binding points**, read back from its history: the
first and the fourth message that it absorbed, if it absorbed four and those have 32 bytes. -/
def bindingRootSeed? (s : Transcript) : Option (Digest × Digest) :=
  match s.history with
  | [.absorbed root, _, _, .absorbed seed] =>
    (digestOf? root).bind fun root => (digestOf? seed).map fun seed => (root, seed)
  | _ => none

/-- The state of the binding points of a root and a seed gives them back. -/
theorem bindingRootSeed?_bindingState (p : Policy) (root seed : Digest) :
    bindingRootSeed? (bindingState p root seed) = some (root, seed) := by
  simp [bindingRootSeed?, bindingState, Transcript.absorbAll, Transcript.new, policyHeader,
    seededClaim, digestOf?_toList]

/-- **Whether two points are in the binding set of the state that they are sampled from**,
computed: the state is that of the binding points of the root and the seed that it holds, and
the points are in the binding set of the word that the log gives the root, by a search through
every message (`Beep.bindingSetTest`). -/
def bindingAcceptTest (p : Policy) (read : Reading p) (log : blake3.Log) (s : Transcript)
    (block : List F128) : Bool :=
  match bindingRootSeed? s with
  | some (root, seed) =>
    decide (s = bindingState p root seed) && Beep.bindingSetTest p (read.first log root) block
  | none => false

/-- **The computed test of the binding points is `bindingAccept`**, at every argument. -/
theorem bindingAcceptTest_eq (p : Policy) (read : Reading p) (log : blake3.Log) (s : Transcript)
    (block : List F128) :
    bindingAcceptTest p read log s block = bindingAccept p read log s block := by
  rw [Bool.eq_iff_iff, bindingAccept_iff]
  constructor
  · unfold bindingAcceptTest
    split
    · rename_i root seed _
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact fun h => ⟨root, seed, h.1, Beep.bindingSetTest_iff.mp h.2⟩
    · exact fun h => absurd h Bool.false_ne_true
  · rintro ⟨root, seed, rfl, hset⟩
    rw [bindingAcceptTest, bindingRootSeed?_bindingState]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨trivial, Beep.bindingSetTest_iff.mpr hset⟩

end PQZcash.Hinoki.Composition.Opening
