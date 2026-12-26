import PQZcash.Hinoki.Soundness.Composition.Verifier.Pairs
import PQZcash.Hinoki.Soundness.Join.Opening.Stable

/-!
# The roots that the opening's transcripts hold

The opening's step ends with an unstable extraction as one of its ways to go wrong
(`Beep.Join.Unstable`): a later query changed the word that a root commits to. The events of
two queries of the composition (`PQZcash/Hinoki/Soundness/Composition/Verifier/Pairs.lean`)
have it for a cut of the log at a sample from a state that holds the proof's commitment
(`events_of_unstable`). The ties of the opening need three more cuts, and this file has them.

## What this adds

* A block behind a proof of work is first touched by a sample of the block, or by the work for
  a digest that the log has. In the second case the log before the cut has the query of the
  digest of the transcript, and maybe no sample from it. So a root has to be read from the
  query of a digest too.
* The opening has a second root, of its second level, which its own transcript absorbs after
  the folds of the first level.
* The block of the binding points is sampled from the transcript of the witness binding.

`headRootOf` and `secondRootOf offset` read a root from the bytes of a query to the transcript
oracle, at a fixed place: after the first 9 bytes for the transcript of the witness binding and
for the opening's, which both absorb the proof's root first, and after `offset` bytes for the
opening's second root. A read of bytes at a fixed place is the same for the query of a sample
and for the query of a digest (`digestAtOffset_sample`, `digestAtOffset_digest`), and gives
one digest for a query.

`DigestGuess headRootOf` and `DigestGuess (secondRootOf offset)` are then two more events of
two queries, with the chance of `digestGuess_prob_le` (`headRoot_prob_le`,
`secondRoot_prob_le`). They are not among the eight of `pairEvents`.

`events_of_unstable_at`: cut a log at a query to the transcript oracle. If that query or a
query before it holds the root, by a reading `targetOf`, an unstable extraction from the log
before the cut is a collision of the salted leaf oracle or of the node oracle, or a
`DigestGuess` for `targetOf`, for the left half or for the right half of a node.

## What is proved, and what is not

Proved: the two bounds, for every computation with a budget, the two lemmas on what a query
holds, and `events_of_unstable_at`, for any reading. Not proved here: the number of bytes of
the opening's messages before its second root, which `secondRootOf` takes as `offset`.
-/

namespace PQZcash.Hinoki.Composition.Opening

open CompPoly CompPoly.Bytes CompPoly.DelimitedCodec
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open Beep (digestOf)
open Beep.Join (Unstable)
open scoped ENNReal

/-! ## A digest at a fixed place of a query -/

/-- **The digest at a fixed place of a query**: the 32 bytes after `offset` in the input of a
query to the transcript oracle from one of the given contexts. Other queries hold none. -/
def digestAtOffset (contexts : Context → Bool) (offset : ℕ) : blake3.Query → Option Digest
  | ⟨.transcript, input⟩ =>
    if contexts input.1 then some (digestOf (input.2.drop offset)) else none
  | _ => none

/-- **The root at the head of a transcript**: the 32 bytes after the first 9, in a query from
the transcript of the witness binding or from the opening's. Both absorb the proof's root
first, and 9 bytes frame a message. -/
def headRootOf : blake3.Query → Option Digest :=
  digestAtOffset (fun context => context == .witnessBinding || context == .opening) 9

/-- **The second root of the opening**: the 32 bytes after `offset`, in a query from the
opening's transcript. -/
def secondRootOf (offset : ℕ) : blake3.Query → Option Digest :=
  digestAtOffset (fun context => context == .opening) offset

/-- The digest that 32 bytes are, with more bytes after them. -/
theorem digestOf_append (root : Digest) (rest : List UInt8) :
    digestOf (root.toList ++ rest) = root := by
  refine Vector.ext fun i hi => ?_
  have hlength : i < root.toList.length := by rw [Vector.length_toList]; exact hi
  rw [digestOf, Vector.getElem_ofFn, List.getD_eq_getElem?_getD,
    List.getElem?_append_left hlength, List.getElem?_eq_getElem hlength, Option.getD_some,
    Vector.getElem_toList]

/-- The bytes of the history of a transcript that absorbed a root after other messages: those
of the messages before, the 9 bytes that frame the root, the root, and what follows. -/
theorem encode_absorbed_root (pre post : List Transcript.Entry) (root : Digest) :
    ∃ frame rest : List UInt8, frame.length = 9
      ∧ Transcript.encode (pre ++ .absorbed root.toList :: post)
        = Transcript.encode pre ++ (frame ++ (root.toList ++ rest)) := by
  refine ⟨0 :: encodeU64 root.toList.length, Transcript.encode post, by simp [length_encodeU64],
    ?_⟩
  simp [Transcript.encode, Transcript.Entry.bytes, Transcript.Entry.tag,
    Transcript.Entry.payload]

/-- The 32 bytes of a root that a transcript absorbed, in the bytes of its history and whatever
follows them: they come after the bytes of the messages before and 9 more. -/
theorem digestOf_drop_encode (pre post : List Transcript.Entry) (root : Digest)
    (tail : List UInt8) :
    digestOf ((Transcript.encode (pre ++ .absorbed root.toList :: post) ++ tail).drop
      ((Transcript.encode pre).length + 9)) = root := by
  obtain ⟨frame, rest, hframe, hencode⟩ := encode_absorbed_root pre post root
  rw [hencode, List.append_assoc, List.append_assoc, List.append_assoc, ← List.append_assoc,
    ← hframe, ← List.length_append, List.drop_left]
  exact digestOf_append root _

/-- **The query of a sample holds the root that its transcript absorbed** after messages of
`offset - 9` bytes. -/
theorem digestAtOffset_sample {contexts : Context → Bool} {s : Transcript}
    (hcontext : contexts s.context = true) {root : Digest} {pre post : List Transcript.Entry}
    (hhistory : s.history = pre ++ .absorbed root.toList :: post) (len : ℕ) :
    digestAtOffset contexts ((Transcript.encode pre).length + 9)
      ⟨.transcript, s.sampleQuery len⟩ = some root := by
  change (if contexts s.context then
    some (digestOf ((Transcript.encode s.history ++ Transcript.samplePrefix len).drop _))
      else none) = _
  simp only [hcontext, ↓reduceIte]
  rw [hhistory]
  exact congrArg some (digestOf_drop_encode pre post root _)

/-- **The query of a digest holds the root that its transcript absorbed** after messages of
`offset - 9` bytes. -/
theorem digestAtOffset_digest {contexts : Context → Bool} {s : Transcript}
    (hcontext : contexts s.context = true) {root : Digest} {pre post : List Transcript.Entry}
    (hhistory : s.history = pre ++ .absorbed root.toList :: post) :
    digestAtOffset contexts ((Transcript.encode pre).length + 9)
      ⟨.transcript, s.digestQuery⟩ = some root := by
  change (if contexts s.context then
    some (digestOf ((Transcript.encode s.history).drop _)) else none) = _
  simp only [hcontext, ↓reduceIte]
  have h := digestOf_drop_encode pre post root []
  rw [List.append_nil] at h
  rw [hhistory]
  exact congrArg some h

/-! ## The two events -/

/-- **A hash that is the root at the head of a transcript.** A computation with `budget`
queries gets a Merkle hash that is the root which an earlier query from the transcript of the
witness binding or from the opening's holds with probability at most
`C(budget, 2) / 2 ^ 256`. -/
theorem headRoot_prob_le {α : Type} {G : Blake3Comp α} {q : Blake3Oracle → ℕ}
    (hq : G.QueryBound q) {budget : ℕ} (hbudget : ∑ i, q i ≤ budget) :
    (G.runRandom []).toOuterMeasure {y | DigestGuess headRootOf y.2}
      ≤ bound (pairError budget) :=
  (digestGuess_prob_le headRootOf hq).trans (choose_div_le_pairError hbudget)

/-- **A hash that is the opening's second root.** The same for the 32 bytes after `offset` of
an earlier query from the opening's transcript. -/
theorem secondRoot_prob_le {α : Type} (offset : ℕ) {G : Blake3Comp α} {q : Blake3Oracle → ℕ}
    (hq : G.QueryBound q) {budget : ℕ} (hbudget : ∑ i, q i ≤ budget) :
    (G.runRandom []).toOuterMeasure {y | DigestGuess (secondRootOf offset) y.2}
      ≤ bound (pairError budget) :=
  (digestGuess_prob_le (secondRootOf offset) hq).trans (choose_div_le_pairError hbudget)

/-! ## An unstable extraction, at a cut where the root is held -/

/-- **An unstable extraction is one of the events**, at a cut where the root is held. Cut a
log, which the oracles answered as it says, at a query to the transcript oracle, and suppose
that this query or one before it holds the root, by the reading `targetOf`. If the Merkle
extraction for the root is unstable from the log before the cut, then the log has a collision
of the salted leaf oracle or of the node oracle, or a Merkle hash in it is the root that an
earlier query holds, or the left or the right half of an earlier query to the node oracle. -/
theorem events_of_unstable_at {O : blake3.Tables} (targetOf : blake3.Query → Option Digest)
    {before after : blake3.Log} {e : Σ x : blake3.Query, blake3.range x.1} {root : Digest}
    (he : e.1.1 = .transcript) (hroot : ∃ entry ∈ e :: before, targetOf entry.1 = some root)
    (hlog : ∀ e' ∈ after ++ e :: before, O e'.1.1 e'.1.2 = e'.2)
    (h : Unstable O before (after ++ [e]) root) :
    (after ++ e :: before).HasCollision .merkleSaltedLeaf
      ∨ (after ++ e :: before).HasCollision .merkleNode
      ∨ DigestGuess targetOf (after ++ e :: before)
      ∨ DigestGuess leftOf (after ++ e :: before)
      ∨ DigestGuess rightOf (after ++ e :: before) := by
  have hkeys : before.keys ++ (after ++ [e]).keys ⊆ (after ++ e :: before).keys := fun x hx => by
    simp only [List.keys_append, List.keys_cons, List.keys_nil, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hx ⊢
    tauto
  obtain ⟨hbreak⟩ := h
  rcases hbreak with collision | collision | hit
  · exact Or.inl (hasCollision_of_collision hlog hkeys collision)
  · exact Or.inr (Or.inl (hasCollision_of_collision hlog hkeys collision))
  · obtain ⟨⟨i, t⟩, hmem, -, hhit⟩ := hit
    -- The query that hit is a Merkle query, so it is not the query of the cut.
    have hlater : (⟨i, t⟩ : blake3.Query) ∈ after.keys := by
      rw [List.keys_append, List.mem_append] at hmem
      rcases hmem with hmem | hmem
      · exact hmem
      · have hquery : (⟨i, t⟩ : blake3.Query) = e.1 := by simpa [List.keys] using hmem
        have hi : i = .transcript := by rw [← he, ← hquery]
        subst hi
        exact absurd hhit (by simp [Beep.digestTargets])
    obtain ⟨r, hr⟩ := List.exists_of_mem_keys hlater
    obtain ⟨first, later, hsplit⟩ := List.append_of_mem hr
    have hanswer : O i t = r := hlog _ (List.mem_append_left _ hr)
    have hwhole : after ++ e :: before
        = first ++ (⟨⟨i, t⟩, r⟩ : Σ x : blake3.Query, blake3.range x.1)
          :: (later ++ e :: before) := by
      rw [hsplit, List.append_assoc]
      rfl
    -- The digest that it hit is the root, or a half of an earlier query to the node oracle.
    have hdigest : ∀ digest : Digest, digest ∈ Beep.fixedDigests before root →
        digest ∈ guessTargets targetOf (later ++ e :: before)
          ∨ digest ∈ guessTargets leftOf (later ++ e :: before)
          ∨ digest ∈ guessTargets rightOf (later ++ e :: before) := by
      intro digest hdigest
      rcases List.mem_cons.mp hdigest with rfl | hdigest
      · obtain ⟨entry, hentry, htarget⟩ := hroot
        exact .inl (List.mem_filterMap.mpr ⟨entry, List.mem_append_right _ hentry, htarget⟩)
      · obtain ⟨⟨bytes, parent⟩, hentry, hhalf⟩ := List.mem_flatMap.mp hdigest
        have hin : (⟨⟨.merkleNode, bytes⟩, parent⟩ : Σ x : blake3.Query, blake3.range x.1)
            ∈ later ++ e :: before :=
          List.mem_append_right _ (List.mem_cons_of_mem _ (Beep.mem_answersOf.mp hentry))
        unfold Beep.halvesList at hhalf
        split at hhalf
        · rename_i children hchildren
          rcases List.mem_cons.mp hhalf with rfl | hhalf
          · exact .inr (.inl (List.mem_filterMap.mpr ⟨_, hin, by
              change (Beep.halves bytes).map (·.1) = _
              rw [hchildren, Option.map_some]⟩))
          · rw [List.mem_singleton] at hhalf
            subst hhalf
            exact .inr (.inr (List.mem_filterMap.mpr ⟨_, hin, by
              change (Beep.halves bytes).map (·.2) = _
              rw [hchildren, Option.map_some]⟩))
        · exact absurd hhalf (by simp)
    rw [hanswer] at hhit
    cases i
    case merkleSaltedLeaf =>
      rcases hdigest r hhit with h | h | h
      · exact .inr (.inr (.inl ⟨first, _, r, _, hwhole, h⟩))
      · exact .inr (.inr (.inr (.inl ⟨first, _, r, _, hwhole, h⟩)))
      · exact .inr (.inr (.inr (.inr ⟨first, _, r, _, hwhole, h⟩)))
    case merkleNode =>
      rcases hdigest r hhit with h | h | h
      · exact .inr (.inr (.inl ⟨first, _, r, _, hwhole, h⟩))
      · exact .inr (.inr (.inr (.inl ⟨first, _, r, _, hwhole, h⟩)))
      · exact .inr (.inr (.inr (.inr ⟨first, _, r, _, hwhole, h⟩)))
    all_goals exact absurd hhit (by simp [Beep.digestTargets])

end PQZcash.Hinoki.Composition.Opening
