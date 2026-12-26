import PQZcash.Hinoki.Soundness.Composition.Verifier.Opening.Reads

/-!
# The opening's transcript records the queries of a level

The queries of a level (`Beep.queries`) are a proof of work, the positions, the rows, the
siblings and the salts, and the Merkle check. This file proves that two accepted runs of them,
from states that agree and with histories that start one list, return the same opening and
leave states that agree (`same_queries`). The two runs may have different bounds on the samples
of the positions, so this is the property for two steps, `Composition.Frame.Same`, and not for
one.

## The steps

* The positions (`same_positions`). Each sample is an entry of the history, so the two runs
  sampled the same, one after another. A run stops when it has enough positions, which is a
  function of what it sampled, so both stop at the same sample, whatever bound each has. A run
  that meets its bound is refused.
* Recording the level (`recorded_of_move`): it changes what the state has recorded and keeps
  the transcript.
* The rows, the siblings and the salts are read and absorbed. The rows are read by a step that
  is given, which has to be recorded.
* The Merkle check. It asks the Merkle oracles and adds nothing to the transcript. An accepted
  run passed it, so both runs record the same check, of the same opening, as accepted.

## What is proved, and what is not

Proved: `same_queries`, for every reading of the rows that is recorded, and that the queries
only extend the history (`grows_queries`). The reading of the first level's rows is recorded
(`recorded_rows`). The reading of the second level's rows, which reconstructs a lane of each,
is not here: nothing is sampled after it.
-/

namespace PQZcash.Hinoki.Composition.Opening

open CompPoly CompPoly.Bytes CompPoly.DelimitedCodec PQZcash.Fields BF128Ghash
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open Beep (Exchange Security positions insertPosition hashes fields work siblingCount openedRows
  result_lift result_refuseFor)

/-! ## Steps that grow the transcript, and steps that keep it -/

/-- A step whose accepted runs grow the transcript only extends the history. -/
theorem grows_of_grown {α : Type} {step : Beep.Step α}
    (h : ∀ (O : blake3.Tables) (s : Exchange) (a : α) (last : Exchange),
      step.result O s = .ok (a, last) → Grown s last) : beepFrame.Grows step :=
  fun O s a last hrun => ⟨(h O s a last hrun).context, (h O s a last hrun).prefix⟩

/-- **A step that changes what the state has recorded is recorded**: every accepted run of it
returns `result` and leaves `move` of the state, where `move` keeps the transcript and takes
states that agree to states that agree. -/
theorem recorded_of_move {α : Type} {step : Beep.Step α} (result : α)
    (move : Exchange → Exchange) (htranscript : ∀ s, (move s).transcript = s.transcript)
    (hagree : ∀ s s', beepFrame.Agree s s' → beepFrame.Agree (move s) (move s'))
    (hrun : ∀ (O : blake3.Tables) (s : Exchange) (a : α) (last : Exchange),
      step.result O s = .ok (a, last) → a = result ∧ last = move s) :
    beepFrame.Recorded step :=
  Frame.Recorded.of_appended 0 (fun _ => result)
    (fun O s a last h => by
      obtain ⟨rfl, rfl⟩ := hrun O s a last h
      refine ⟨[], rfl, ?_, ?_, rfl⟩
      · change (move s).transcript.context = s.transcript.context
        rw [htranscript]
      · change (move s).transcript.history = s.transcript.history ++ []
        rw [htranscript, List.append_nil])
    fun O O' s s' a a' last last' hstates h h' _ => by
      obtain ⟨-, rfl⟩ := hrun O s a last h
      obtain ⟨-, rfl⟩ := hrun O' s' a' last' h'
      exact hagree s s' hstates

/-! ## The positions -/

/-- With enough positions found, no more are sampled. -/
theorem positions_of_le {modulus count : ℕ} {found : List ℕ} (h : count ≤ found.length) :
    ∀ attempts : ℕ,
      positions modulus count found attempts = (Pure.pure found : Beep.Step (List ℕ))
  | 0 => by simp only [positions, h, ↓reduceIte]
  | attempts + 1 => by simp only [positions, h, ↓reduceIte]

/-- With too few positions found and no sample left, the positions are refused. -/
theorem result_positions_zero {modulus count : ℕ} {found : List ℕ}
    (h : ¬ count ≤ found.length) (O : blake3.Tables) (s : Exchange) (out : List ℕ)
    (last : Exchange) : (positions modulus count found 0).result O s ≠ .ok (out, last) := by
  simp only [positions, h, ↓reduceIte]
  rw [result_refuseFor]
  simp

/-- With too few positions found, one more is sampled, and the positions go on from the state
after the sample. -/
theorem result_positions_succ {modulus count : ℕ} {found : List ℕ}
    (h : ¬ count ≤ found.length) (attempts : ℕ) (O : blake3.Tables) (s : Exchange) :
    (positions modulus count found (attempts + 1)).result O s
      = (positions modulus count
          (insertPosition (ofListLE ((s.transcript.sample 16).runTables O).1.toList % modulus)
            found) attempts).result O
          { s with transcript := ((s.transcript.sample 16).runTables O).2 } := by
  rw [positions]
  simp only [h, ↓reduceIte]
  rfl

/-- The transcript after a sample has the sample as its last entry. -/
theorem sample_snd (O : blake3.Tables) (t : Transcript) :
    ((t.sample 16).runTables O).2
      = ⟨t.context, t.history ++ [.sampled ((t.sample 16).runTables O).1.toList]⟩ := rfl

/-- Two samples from one state whose histories are comparable added the same entry. -/
theorem sample_entry_eq_of_comparable {O O' : blake3.Tables} {t : Transcript}
    (h : Comparable ((t.sample 16).runTables O).2.history
      ((t.sample 16).runTables O').2.history) :
    [Transcript.Entry.sampled ((t.sample 16).runTables O).1.toList]
      = [Transcript.Entry.sampled ((t.sample 16).runTables O').1.toList] := by
  rw [sample_snd O t, sample_snd O' t] at h
  exact Comparable.append_eq (h := t.history) h rfl

/-- Two samples from one state with the same bytes are the same, and leave the same state. -/
theorem sample_eq_of_toList_eq {O O' : blake3.Tables} {t : Transcript}
    (h : ((t.sample 16).runTables O).1.toList = ((t.sample 16).runTables O').1.toList) :
    (t.sample 16).runTables O = (t.sample 16).runTables O' := by
  refine Prod.ext (Vector.toList_inj.mp h) ?_
  rw [sample_snd O t, sample_snd O' t, h]

/-- **Two samples from one state whose histories are comparable are the same.** -/
theorem sample_eq_of_comparable {O O' : blake3.Tables} {t : Transcript}
    (h : Comparable ((t.sample 16).runTables O).2.history
      ((t.sample 16).runTables O').2.history) :
    (t.sample 16).runTables O = (t.sample 16).runTables O' := by
  have hentry := sample_entry_eq_of_comparable h
  injection hentry with hentry
  injection hentry with hentry
  exact sample_eq_of_toList_eq hentry

/-- **The positions of a level's queries are the same in two runs**, whatever bound each has
on its samples: from states that agree, two accepted runs whose histories are comparable
sampled the same, found the same positions, and left states that agree. -/
theorem same_positions (modulus count : ℕ) : ∀ (attempts attempts' : ℕ) (found : List ℕ),
    beepFrame.Same Eq (positions modulus count found attempts)
      (positions modulus count found attempts') := by
  intro attempts
  induction attempts with
  | zero =>
    intro attempts' found
    by_cases hfound : count ≤ found.length
    · rw [positions_of_le hfound, positions_of_le hfound]
      exact Frame.Same.pure rfl
    · exact Frame.Same.of_never (result_positions_zero hfound)
  | succ attempts ih =>
    intro attempts' found
    by_cases hfound : count ≤ found.length
    · rw [positions_of_le hfound, positions_of_le hfound]
      exact Frame.Same.pure rfl
    · cases attempts' with
      | zero =>
        intro O O' s s' a a' last last' _ _ h' _
        exact absurd h' (result_positions_zero hfound O' s' a' last')
      | succ attempts' =>
        intro O O' s s' a a' last last' hagree h h' hc
        rw [result_positions_succ hfound] at h h'
        have htranscript : s'.transcript = s.transcript := hagree.1.symm
        rw [htranscript] at h'
        have hsample : (s.transcript.sample 16).runTables O
            = (s.transcript.sample 16).runTables O' :=
          sample_eq_of_comparable (Comparable.of_prefix (grown_positions h).prefix
            (grown_positions h').prefix hc)
        rw [← hsample] at h'
        exact ih attempts' _ O O'
          { s with transcript := ((s.transcript.sample 16).runTables O).2 }
          { s' with transcript := ((s.transcript.sample 16).runTables O).2 } a a' last last'
          ⟨rfl, hagree.2⟩ h h' hc

/-! ## The queries -/

/-- **The queries of a level after their positions**: the level is recorded, the rows, the
siblings and the salts are read, and the Merkle check is made and recorded. -/
def afterPositions (security : Security) (root : Digest) (foldPoint : List F128) (claim : F128)
    (rows : List ℕ → Beep.Step (List (List F128))) (indices : List ℕ) :
    Beep.Step Merkle.Opening :=
  modify (fun e =>
    { e with levels := e.levels ++ [{ root := root, foldPoint := foldPoint, claim := claim,
                                      positions := indices }] }) >>= fun _ =>
    rows indices >>= fun opened =>
      hashes (siblingCount security.positions.log2 indices) >>= fun siblings =>
        hashes indices.length >>= fun salts =>
          let opening : Merkle.Opening :=
            { rows := openedRows indices opened salts, siblings := siblings }
          (opening.verify root security.positions.log2 : Blake3Comp Bool) >>= fun authentic =>
            modify (fun e =>
              { e with checks := e.checks ++ [{ root := root,
                                                height := security.positions.log2,
                                                opening := opening,
                                                accepted := authentic }] }) >>= fun _ =>
              if authentic then Pure.pure opening else Beep.refuseFor .merkle

/-- The queries of a level are a proof of work, the positions, and what comes after them. -/
theorem queries_eq (attempts queryWork : ℕ) (security : Security) (root : Digest)
    (foldPoint : List F128) (claim : F128) (rows : List ℕ → Beep.Step (List (List F128))) :
    Beep.queries attempts queryWork security root foldPoint claim rows
      = work queryWork >>= fun _ =>
        positions security.positions security.queries [] attempts
          >>= afterPositions security root foldPoint claim rows := rfl

/-- **What comes after the positions is recorded**, if the reading of the rows is. -/
theorem recorded_afterPositions (security : Security) (root : Digest) (foldPoint : List F128)
    (claim : F128) {rows : List ℕ → Beep.Step (List (List F128))}
    (hrows : ∀ indices, beepFrame.Recorded (rows indices)) (indices : List ℕ) :
    beepFrame.Recorded (afterPositions security root foldPoint claim rows indices) := by
  unfold afterPositions
  refine (recorded_of_move PUnit.unit
    (fun e => { e with levels := e.levels ++ [{ root := root, foldPoint := foldPoint,
                                                claim := claim, positions := indices }] })
    (fun _ => rfl) (fun s s' h => ⟨h.1, by
      change s.levels ++ _ = s'.levels ++ _
      rw [h.2.1], h.2.2.1, h.2.2.2⟩) fun O s a last h => by
      rw [result_modify, Except.ok.injEq, Prod.mk.injEq] at h
      exact ⟨rfl, h.2.symm⟩).bind fun _ =>
    (hrows indices).bind fun opened => (recorded_hashes _).bind fun siblings =>
      (recorded_hashes _).bind fun salts => ?_
  -- The Merkle check: an accepted run passed it.
  refine recorded_of_move { rows := openedRows indices opened salts, siblings := siblings }
    (fun e => { e with checks := e.checks ++ [{
      root := root, height := security.positions.log2,
      opening := { rows := openedRows indices opened salts, siblings := siblings },
      accepted := true }] })
    (fun _ => rfl) (fun s s' h => ⟨h.1, h.2.1, by
      change s.checks ++ _ = s'.checks ++ _
      rw [h.2.2.1], h.2.2.2⟩) fun O s a last h => ?_
  obtain ⟨authentic, s₁, h₁, h⟩ := Step.of_result_bind h
  obtain ⟨done, s₂, h₂, h⟩ := Step.of_result_bind h
  rw [result_lift, Except.ok.injEq, Prod.mk.injEq] at h₁
  rw [result_modify, Except.ok.injEq, Prod.mk.injEq] at h₂
  obtain ⟨-, rfl⟩ := h₁
  obtain ⟨-, rfl⟩ := h₂
  cases authentic with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    rw [result_refuseFor] at h
    exact absurd h (by simp)
  | true =>
    simp only [↓reduceIte] at h
    rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
    exact ⟨h.1.symm, h.2.symm⟩

/-- **The queries of a level only extend the history**, if the reading of the rows is
recorded. -/
theorem grows_queries (attempts queryWork : ℕ) (security : Security) (root : Digest)
    (foldPoint : List F128) (claim : F128) {rows : List ℕ → Beep.Step (List (List F128))}
    (hrows : ∀ indices, beepFrame.Recorded (rows indices)) :
    beepFrame.Grows (Beep.queries attempts queryWork security root foldPoint claim rows) := by
  rw [queries_eq]
  exact (recorded_work queryWork).grows.bind fun _ =>
    (grows_of_grown fun O s a last h => grown_positions h).bind fun indices =>
      (recorded_afterPositions security root foldPoint claim hrows indices).grows

/-- **The queries of a level are the same in two runs**, whatever bound each has on the
samples of the positions: from states that agree, two accepted runs whose histories are
comparable return the same opening and leave states that agree. The reading of the rows has to
be recorded. -/
theorem same_queries (attempts attempts' queryWork : ℕ) (security : Security) (root : Digest)
    (foldPoint : List F128) (claim : F128) {rows : List ℕ → Beep.Step (List (List F128))}
    (hrows : ∀ indices, beepFrame.Recorded (rows indices)) :
    beepFrame.Same Eq (Beep.queries attempts queryWork security root foldPoint claim rows)
      (Beep.queries attempts' queryWork security root foldPoint claim rows) := by
  have hafter := recorded_afterPositions security root foldPoint claim hrows
  have hpositions : ∀ attempts : ℕ,
      beepFrame.Grows (positions security.positions security.queries [] attempts) :=
    fun attempts => grows_of_grown fun O s a last h => grown_positions h
  rw [queries_eq, queries_eq]
  refine Frame.Same.bind (recorded_work queryWork).same
    (fun _ => (hpositions attempts).bind fun indices => (hafter indices).grows)
    (fun _ => (hpositions attempts').bind fun indices => (hafter indices).grows) fun _ _ _ => ?_
  refine Frame.Same.bind (same_positions _ _ attempts attempts' [])
    (fun indices => (hafter indices).grows) (fun indices => (hafter indices).grows)
    fun indices indices' h => ?_
  subst h
  exact (hafter indices).same

/-- **The reading of the first level's rows is recorded**: field elements, cut into rows. -/
theorem recorded_rows (count width rows : ℕ) :
    beepFrame.Recorded (fields count >>= fun values =>
      (Pure.pure (Beep.cut width rows values) : Beep.Step (List (List F128)))) :=
  (recorded_fields count).bind fun _ => Frame.Recorded.pure _

end PQZcash.Hinoki.Composition.Opening
