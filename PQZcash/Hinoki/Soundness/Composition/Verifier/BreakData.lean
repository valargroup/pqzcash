import PQZcash.Hinoki.Soundness.Composition.Verifier.Pairs
import PQZcash.Oracle.Scan

/-!
# A break of a log, as data

`Breaks classes pairs log` says that a log has the property of one of the classes or one of the
events of two answers. This file gives it as data, and the means for a reduction to return it.

* `Break classes pairs log`: which class or which event, by its place in its list, with the
  proof of its property. `breaks_iff_nonempty_break`: the log breaks exactly when there is one.
  A class's property is a proposition about the log (`Way.Bad`), so this is all that a break of
  an arbitrary class can carry.
* `Finder Bad`: what a class or an event needs beside its property to be returned with what it
  is made of: a type of witnesses in a log, a scan that is computed and returns one, and the two
  lemmas that a witness gives the property and that the scan finds one when the property holds.
  `Finder.ofHits` makes one from a `Bool` test of the bad answers of a class of `Log.Hits`, with
  the entry of the log as witness (`Log.HitAt`), and `Finder.ofProjCollision` and
  `Finder.ofCollision` from an oracle and a projection, with the two entries as witness
  (`Log.CollisionAt`).
* `findBreak cf pf log`: given a finder for each class and each event, the first class, then the
  first event, that the log breaks, with its witness. It finds one exactly when the log breaks
  (`isSome_findBreak_iff`).
* The three events of `pairEvents` that are two answers that agree, with their finders:
  `transcriptHalfFinder` (the first halves of two answers of the transcript oracle),
  `saltedLeafFinder` and `nodeFinder` (two answers of the oracle of salted leaves, of nodes).
  The other five are a guess of a work's nonce (`WorkGuess`), of a digest (`DigestGuess`, three)
  or of a seed (`SeedGuess`).

Only the classes are left without a finder: each would take a `Bool` test of the set that the
class fixes for a query from the log before it.
-/

namespace PQZcash.Hinoki.Composition

open PQZcash.Oracle PQZcash.Oracle.OracleSpec

/-! ## A break, as data -/

/-- **A break of a log, as data**: a class of the list whose property the log has, or an event of
two answers that the log has, by its place in its list, with the proof. -/
inductive Break (classes : List Way) (pairs : List (blake3.Log → Prop)) (log : blake3.Log) :
    Type
  /-- The log has the property of the class at place `k`. -/
  | ofClass (k : Fin classes.length) (bad : (classes.get k).Bad log)
  /-- The log has the event at place `k`. -/
  | ofPair (k : Fin pairs.length) (holds : pairs.get k log)

/-- A break as data is a break. -/
theorem Break.breaks {classes : List Way} {pairs : List (blake3.Log → Prop)} {log : blake3.Log} :
    Break classes pairs log → Breaks classes pairs log
  | .ofClass k bad => .inl ⟨classes.get k, List.get_mem classes k, bad⟩
  | .ofPair k holds => .inr ⟨pairs.get k, List.get_mem pairs k, holds⟩

/-- **A log breaks exactly when there is a break as data.** -/
theorem breaks_iff_nonempty_break {classes : List Way} {pairs : List (blake3.Log → Prop)}
    {log : blake3.Log} : Breaks classes pairs log ↔ Nonempty (Break classes pairs log) := by
  refine ⟨?_, fun ⟨b⟩ => b.breaks⟩
  rintro (⟨w, hw, hbad⟩ | ⟨B, hB, hholds⟩)
  · obtain ⟨k, rfl⟩ := List.get_of_mem hw
    exact ⟨.ofClass k hbad⟩
  · obtain ⟨k, rfl⟩ := List.get_of_mem hB
    exact ⟨.ofPair k hholds⟩

/-! ## Finders -/

/-- **A finder for a property of a log**: a type of witnesses of the property in a log, a scan
that returns one, a witness gives the property, and the scan finds one when the property
holds. -/
structure Finder (Bad : blake3.Log → Prop) where
  /-- The witnesses in a log. -/
  Witness : blake3.Log → Type
  /-- The scan. -/
  find : (log : blake3.Log) → Option (Witness log)
  /-- A witness gives the property. -/
  sound : ∀ {log}, Witness log → Bad log
  /-- The scan finds a witness when the property holds. -/
  complete : ∀ {log}, Bad log → (find log).isSome

/-- The scan of a finder finds a witness exactly when the property holds. -/
theorem Finder.isSome_find_iff {Bad : blake3.Log → Prop} (F : Finder Bad) (log : blake3.Log) :
    (F.find log).isSome ↔ Bad log := by
  refine ⟨fun h => ?_, F.complete⟩
  obtain ⟨w, -⟩ := Option.isSome_iff_exists.mp h
  exact F.sound w

/-- **A finder for a class of bad answers**: the entry of the log whose answer was bad, found by a
`Bool` test that takes exactly the bad answers. -/
def Finder.ofHits {Bad : blake3.Log → Prop}
    (bad : (log : blake3.Log) → (x : blake3.Query) → Set (blake3.range x.1))
    (test : blake3.Log → (x : blake3.Query) → blake3.range x.1 → Bool)
    (test_iff : ∀ log x r, test log x r = true ↔ r ∈ bad log x)
    (hBad : ∀ log, Bad log ↔ Log.Hits bad log) : Finder Bad where
  Witness := Log.HitAt bad
  find := Log.findHit bad test fun l x r => (test_iff l x r).mp
  sound w := (hBad _).mpr w.hits
  complete h := (Log.isSome_findHit_iff test_iff _).mpr ((hBad _).mp h)

/-- **A finder for two answers that agree under a projection**: the two entries. -/
def Finder.ofProjCollision {Bad : blake3.Log → Prop} (i : Blake3Oracle) {β : Type}
    [DecidableEq β] (f : blake3.range i → β) (hBad : ∀ log, Bad log ↔ Log.HasProjCollision log i f) :
    Finder Bad where
  Witness log := Log.CollisionAt log i f
  find log := Log.findProjCollision log i f
  sound c := (hBad _).mpr c.hasProjCollision
  complete h := (Log.isSome_findProjCollision_iff _ i f).mpr ((hBad _).mp h)

/-- **A finder for two answers that are the same**: the two entries. -/
def Finder.ofCollision {Bad : blake3.Log → Prop} (i : Blake3Oracle)
    (hBad : ∀ log, Bad log ↔ Log.HasCollision log i) : Finder Bad where
  Witness log := Log.CollisionAt log i id
  find log := Log.findCollision log i
  sound c := (hBad _).mpr ((Log.hasCollision_iff_hasProjCollision _ i).mpr c.hasProjCollision)
  complete h := (Log.isSome_findCollision_iff _ i).mpr ((hBad _).mp h)

/-! ## The first break, with its witness -/

/-- **A break with its witness**: a class or an event, by its place, with a witness of its
finder. -/
inductive BreakWith {classes : List Way} {pairs : List (blake3.Log → Prop)}
    (cf : (k : Fin classes.length) → Finder (classes.get k).Bad)
    (pf : (k : Fin pairs.length) → Finder (pairs.get k)) (log : blake3.Log) : Type
  /-- A witness of the class at place `k`. -/
  | ofClass (k : Fin classes.length) (w : (cf k).Witness log)
  /-- A witness of the event at place `k`. -/
  | ofPair (k : Fin pairs.length) (w : (pf k).Witness log)

/-- A break with its witness is a break as data. -/
def BreakWith.toBreak {classes : List Way} {pairs : List (blake3.Log → Prop)}
    {cf : (k : Fin classes.length) → Finder (classes.get k).Bad}
    {pf : (k : Fin pairs.length) → Finder (pairs.get k)} {log : blake3.Log} :
    BreakWith cf pf log → Break classes pairs log
  | .ofClass k w => .ofClass k ((cf k).sound w)
  | .ofPair k w => .ofPair k ((pf k).sound w)

/-- **The scan for a break**: the first class of the list that the log breaks, and if there is
none the first event, with the witness of its finder. -/
def findBreak {classes : List Way} {pairs : List (blake3.Log → Prop)}
    (cf : (k : Fin classes.length) → Finder (classes.get k).Bad)
    (pf : (k : Fin pairs.length) → Finder (pairs.get k)) (log : blake3.Log) :
    Option (BreakWith cf pf log) :=
  ((List.finRange classes.length).findSome? fun k => ((cf k).find log).map (.ofClass k)).or
    ((List.finRange pairs.length).findSome? fun k => ((pf k).find log).map (.ofPair k))

/-- **The scan finds a break exactly when the log breaks.** -/
theorem isSome_findBreak_iff {classes : List Way} {pairs : List (blake3.Log → Prop)}
    (cf : (k : Fin classes.length) → Finder (classes.get k).Bad)
    (pf : (k : Fin pairs.length) → Finder (pairs.get k)) (log : blake3.Log) :
    (findBreak cf pf log).isSome ↔ Breaks classes pairs log := by
  rw [findBreak, Option.isSome_or, Bool.or_eq_true, List.isSome_findSome?, List.any_eq_true,
    List.isSome_findSome?, List.any_eq_true]
  simp only [Option.isSome_map, Finder.isSome_find_iff, List.mem_finRange, true_and]
  constructor
  · rintro (⟨k, hk⟩ | ⟨k, hk⟩)
    · exact .inl ⟨classes.get k, List.get_mem classes k, hk⟩
    · exact .inr ⟨pairs.get k, List.get_mem pairs k, hk⟩
  · rintro (⟨w, hw, hbad⟩ | ⟨B, hB, hholds⟩)
    · obtain ⟨k, rfl⟩ := List.get_of_mem hw
      exact .inl ⟨k, hbad⟩
    · obtain ⟨k, rfl⟩ := List.get_of_mem hB
      exact .inr ⟨k, hholds⟩

/-! ## The events of `pairEvents` that are two answers that agree -/

/-- The first event of `pairEvents`: the first halves of two answers of the transcript oracle
agree. -/
theorem pairEvents_get_zero :
    pairEvents.get ⟨0, by decide⟩ = fun log => log.HasProjCollision .transcript Transcript.half :=
  rfl

/-- The third event of `pairEvents`: two answers of the oracle of salted leaves are the same. -/
theorem pairEvents_get_two :
    pairEvents.get ⟨2, by decide⟩ = fun log => log.HasCollision .merkleSaltedLeaf :=
  rfl

/-- The fourth event of `pairEvents`: two answers of the oracle of nodes are the same. -/
theorem pairEvents_get_three :
    pairEvents.get ⟨3, by decide⟩ = fun log => log.HasCollision .merkleNode :=
  rfl

/-- The finder of the first event of `pairEvents`: the two entries of the transcript oracle. -/
def transcriptHalfFinder : Finder (pairEvents.get ⟨0, by decide⟩) :=
  Finder.ofProjCollision .transcript Transcript.half fun _ => Iff.rfl

/-- The finder of the third event of `pairEvents`: the two entries of salted leaves. -/
def saltedLeafFinder : Finder (pairEvents.get ⟨2, by decide⟩) :=
  Finder.ofCollision .merkleSaltedLeaf fun _ => Iff.rfl

/-- The finder of the fourth event of `pairEvents`: the two entries of nodes. -/
def nodeFinder : Finder (pairEvents.get ⟨3, by decide⟩) :=
  Finder.ofCollision .merkleNode fun _ => Iff.rfl

end PQZcash.Hinoki.Composition
