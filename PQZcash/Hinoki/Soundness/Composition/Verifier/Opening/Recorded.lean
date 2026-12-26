import PQZcash.Hinoki.Soundness.Composition.Recorded
import PQZcash.Hinoki.Soundness.Composition.Verifier.Opening.Walk

/-!
# The opening's transcript records the steps of its exchange

`Composition.Frame.Recorded` says of a step that the history which it leaves fixes what it
returned and the state that it left, but for what was not read yet
(`PQZcash/Hinoki/Soundness/Composition/Recorded.lean`). This file proves it of the steps of
`Beep.exchange`.

`beepFrame` is the frame of the opening's exchange: two states agree when they have the same
transcript, the same recorded levels and checks, and the same refusal. They may differ in the
bytes of the stream that are left.

## The steps

* `recorded_work`, `recorded_points`, `recorded_fields`, `recorded_hashes`: a proof of work, a
  block of samples and the reading of messages each add a fixed number of entries, and return
  a function of them (`Frame.Recorded.of_appended`). Everything that the exchange reads from
  the stream is absorbed in the step that reads it, so nothing that a step returns is left out
  of the history.
* `recorded_fold` and `recorded_folds`: a fold and the folds of a level, by `>>=`.

## What is proved, and what is not

Proved: the property, for each of these steps. Not here: the queries of a level, whose
positions are sampled until enough are distinct and which return only if the Merkle check
accepts. They are in `PQZcash/Hinoki/Soundness/Composition/Verifier/Opening/Level.lean`.
-/

namespace PQZcash.Hinoki.Composition.Opening

open CompPoly CompPoly.Bytes CompPoly.DelimitedCodec PQZcash.Fields BF128Ghash
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open Beep (Exchange Fold points work pieces fields hashes fold folds result_lift
  result_refuseFor)

/-! ## The frame -/

/-- **The frame of the opening's exchange**: its transcript, and two states agree when they
have the same transcript, the same levels, the same checks and the same refusal. The bytes of
the stream that are left may differ. -/
def beepFrame : Frame Exchange where
  transcript := Exchange.transcript
  Agree s s' := s.transcript = s'.transcript ∧ s.levels = s'.levels ∧ s.checks = s'.checks
    ∧ s.reason = s'.reason
  transcript_eq := fun h => h.1

/-- A step left the levels, the checks and the refusal as they were. -/
def Kept (s s' : Exchange) : Prop :=
  s'.levels = s.levels ∧ s'.checks = s.checks ∧ s'.reason = s.reason

/-- Two steps from states that agree, which left the levels, the checks and the refusal as
they were and left the same transcript, left states that agree. -/
theorem agree_of_kept {s s' last last' : Exchange} (h : beepFrame.Agree s s')
    (hkept : Kept s last) (hkept' : Kept s' last')
    (htranscript : last.transcript = last'.transcript) : beepFrame.Agree last last' :=
  ⟨htranscript, by rw [hkept.1, hkept'.1, h.2.1], by rw [hkept.2.1, hkept'.2.1, h.2.2.1],
    by rw [hkept.2.2, hkept'.2.2, h.2.2.2]⟩

/-- A step that never accepts is recorded: a refusal for a reason. -/
theorem recorded_refuseFor {α : Type} (reason : Beep.Reason) :
    beepFrame.Recorded (Beep.refuseFor reason : Beep.Step α) :=
  Frame.Recorded.of_never fun O s a last h => by
    rw [result_refuseFor] at h
    exact absurd h (by simp)

/-! ## A proof of work -/

/-- A proof of work leaves the levels, the checks and the refusal as they were. -/
theorem kept_work {O : blake3.Tables} {bits : ℕ} {s s' : Exchange} {a : PUnit}
    (h : (work bits).result O s = .ok (a, s')) : Kept s s' := by
  unfold work at h
  obtain ⟨current, state, hget, h⟩ := Step.of_result_bind h
  rw [Step.result_get, Except.ok.injEq, Prod.mk.injEq] at hget
  obtain ⟨rfl, rfl⟩ := hget
  cases hread : readBytes 8 s.bytes with
  | none =>
    rw [hread, result_refuseFor] at h
    exact absurd h (by simp)
  | some pair =>
    obtain ⟨nonce, rest⟩ := pair
    rw [hread] at h
    obtain ⟨checked, state, hcheck, h⟩ := Step.of_result_bind h
    rw [result_lift, Except.ok.injEq, Prod.mk.injEq] at hcheck
    obtain ⟨-, rfl⟩ := hcheck
    cases checked with
    | none => exact absurd h (by simp [Step.result])
    | some checked =>
      rw [result_set, Except.ok.injEq, Prod.mk.injEq] at h
      rw [← h.2]
      exact ⟨rfl, rfl, rfl⟩

/-- **A proof of work is recorded**: it adds its nonce to the history. -/
theorem recorded_work (bits : ℕ) : beepFrame.Recorded (work bits) :=
  Frame.Recorded.of_appended 1 (fun _ => PUnit.unit)
    (fun O s a last h => by
      obtain ⟨nonce, hlast, -⟩ := walk_work (Stepped.of_result h)
      refine ⟨[.absorbed (encodeU64 nonce.toNat)], rfl, ?_, ?_, rfl⟩
      · change last.transcript.context = s.transcript.context
        rw [hlast]
        rfl
      · change last.transcript.history = s.transcript.history ++ _
        rw [hlast]
        rfl)
    fun O O' s s' a a' last last' hagree h h' htranscript =>
      agree_of_kept hagree (kept_work h) (kept_work h') htranscript

/-! ## A block of samples -/

/-- The entries that a block of samples adds, and the block as a function of them. -/
theorem afterBlock_entries (O : blake3.Tables) : ∀ (count : ℕ) (t : Transcript),
    ∃ entries : List Transcript.Entry, entries.length = count
      ∧ afterBlock O t count = ⟨t.context, t.history ++ entries⟩
      ∧ blockOf O t count = entries.map fun e => Bitz.fieldOfBytes e.payload
  | 0, t => ⟨[], rfl, by rw [List.append_nil]; rfl, rfl⟩
  | count + 1, t => by
    obtain ⟨entries, hlength, heq, hblock⟩ :=
      afterBlock_entries O count ((t.sample 16).runTables O).2
    refine ⟨.sampled ((t.sample 16).runTables O).1.toList :: entries, by rw [List.length_cons,
      hlength], ?_, ?_⟩
    · change afterBlock O ((t.sample 16).runTables O).2 count = _
      rw [heq]
      change (⟨t.context, (t.history ++ [_]) ++ entries⟩ : Transcript) = _
      rw [List.append_assoc]
      rfl
    · change _ :: blockOf O ((t.sample 16).runTables O).2 count = _
      rw [hblock]
      rfl

/-- **A block of samples is recorded**: it adds a sample for each element to the history. -/
theorem recorded_points (count : ℕ) : beepFrame.Recorded (points count) :=
  Frame.Recorded.of_appended count
    (fun entries => entries.map fun e => Bitz.fieldOfBytes e.payload)
    (fun O s a last h => by
      rw [result_points, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨entries, hlength, heq, hblock⟩ := afterBlock_entries O count s.transcript
      refine ⟨entries, hlength, ?_, ?_, by rw [← h.1, hblock]⟩
      · change last.transcript.context = s.transcript.context
        rw [← h.2]
        change (afterBlock O s.transcript count).context = _
        rw [heq]
      · change last.transcript.history = s.transcript.history ++ entries
        rw [← h.2]
        change (afterBlock O s.transcript count).history = _
        rw [heq])
    fun O O' s s' a a' last last' hagree h h' htranscript => by
      rw [result_points, Except.ok.injEq, Prod.mk.injEq] at h h'
      exact agree_of_kept hagree (by rw [← h.2]; exact ⟨rfl, rfl, rfl⟩)
        (by rw [← h'.2]; exact ⟨rfl, rfl, rfl⟩) htranscript

/-! ## Messages -/

/-- Reading messages leaves the levels, the checks and the refusal as they were. -/
theorem kept_pieces {O : blake3.Tables} {width count : ℕ} {s s' : Exchange}
    {read : List (List UInt8)} (h : (pieces width count).result O s = .ok (read, s')) :
    Kept s s' := by
  unfold pieces at h
  obtain ⟨current, state, hget, h⟩ := Step.of_result_bind h
  rw [Step.result_get, Except.ok.injEq, Prod.mk.injEq] at hget
  obtain ⟨rfl, rfl⟩ := hget
  cases hread : readBytes (count * width) s.bytes with
  | none =>
    rw [hread, result_refuseFor] at h
    exact absurd h (by simp)
  | some pair =>
    obtain ⟨bytes, rest⟩ := pair
    rw [hread] at h
    obtain ⟨done, state, hset, h⟩ := Step.of_result_bind h
    rw [result_set, Except.ok.injEq, Prod.mk.injEq] at hset
    rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.2, ← hset.2]
    exact ⟨rfl, rfl, rfl⟩

/-- **Reading messages is recorded**: the transcript absorbs each message that is read, and
what the step returns is a function `decode` of each. -/
theorem recorded_pieces {α : Type} (width count : ℕ) (decode : List UInt8 → α) :
    beepFrame.Recorded (pieces width count >>= fun read =>
      (Pure.pure (read.map decode) : Beep.Step (List α))) :=
  Frame.Recorded.of_appended count (fun entries => entries.map fun e => decode e.payload)
    (fun O s a last h => by
      obtain ⟨read, state, hread, h⟩ := Step.of_result_bind h
      rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨hlast, hlength, -⟩ := walk_pieces hread
      refine ⟨read.map .absorbed, by rw [List.length_map, hlength], ?_, ?_, ?_⟩
      · change last.transcript.context = s.transcript.context
        rw [← h.2, hlast]
        rfl
      · change last.transcript.history = s.transcript.history ++ _
        rw [← h.2, hlast]
        rfl
      · rw [← h.1, List.map_map]
        rfl)
    fun O O' s s' a a' last last' hagree h h' htranscript => by
      obtain ⟨read, state, hread, h⟩ := Step.of_result_bind h
      obtain ⟨read', state', hread', h'⟩ := Step.of_result_bind h'
      rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h h'
      exact agree_of_kept hagree (h.2 ▸ kept_pieces hread) (h'.2 ▸ kept_pieces hread')
        htranscript

/-- **Reading field elements is recorded.** -/
theorem recorded_fields (count : ℕ) : beepFrame.Recorded (fields count) :=
  recorded_pieces 16 count Bitz.fieldOfBytes

/-- **Reading hashes is recorded.** -/
theorem recorded_hashes (count : ℕ) : beepFrame.Recorded (hashes count) :=
  recorded_pieces 32 count Beep.digestOf

/-! ## The folds -/

/-- **A fold is recorded.** -/
theorem recorded_fold (foldWork batchWork samples : ℕ) (first : Bool) :
    beepFrame.Recorded (fold foldWork batchWork samples first) := by
  unfold fold
  refine (recorded_points samples).bind fun deep => (recorded_fields _).bind fun evaluations =>
    (recorded_fields 2).bind fun polynomial => (recorded_work foldWork).bind fun _ =>
      (recorded_points 1).bind fun challenge => ?_
  split
  · exact recorded_refuseFor _
  · exact (recorded_work batchWork).bind fun _ => (recorded_points _).bind fun batch =>
      Frame.Recorded.pure _

/-- **The folds of a level are recorded.** -/
theorem recorded_folds (foldWork batchWork : ℕ) : ∀ (samples : List ℕ) (first : Bool),
    beepFrame.Recorded (folds foldWork batchWork samples first)
  | [], _ => by
    rw [folds]
    exact Frame.Recorded.pure _
  | samples :: rest, first => by
    rw [folds]
    exact (recorded_fold foldWork batchWork samples first).bind fun head =>
      (recorded_folds foldWork batchWork rest false).bind fun tail => Frame.Recorded.pure _

end PQZcash.Hinoki.Composition.Opening
