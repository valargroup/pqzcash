import PQZcash.Hinoki.Soundness.Composition.Find.Opening
import PQZcash.Hinoki.Soundness.Composition.Find.Pairs
import PQZcash.Hinoki.Soundness.Composition.Find.Limits
import PQZcash.Hinoki.Soundness.Composition.Find.Bitz
import PQZcash.Hinoki.Soundness.Composition.Verifier.Reduction

/-!
# The break of a log, found

The classes of the soundness theorems are those of the ties of the five stages, one stage after
another (`classesOf`), and the events are the eight of `pairEvents` and those of the ties
(`pairsOf`). This file joins the finders of the parts into one, `breakFinder`, whose scan
(`breakOf`) returns the break of a log, if it holds one: the witness of the finder of its class
or event, which holds the entry of the log or the two entries, and its place, counted in the
order of the classes and then of the events (`Placed.place`).

The finders of the third, the fourth and the sixth stage are parameters (`StageFinders`), each a
finder of the stage's classes and one of its events, and so is the finder of the fifth stage's
classes, which is not computed until the stage's reading is (`BitzTie.bitzStageWaysFinder`); the
fifth stage's event is `BitzTie.bitzStageExtraFinder`, the opening's are `Opening.waysFinder` and
`Opening.extraFinder`, and the events' `pairsFinder`.
-/

namespace PQZcash.Hinoki.Composition

variable {scales : ℕ} {key : Key} {A : Adversary}

/-- **The finders of a stage's ties**: one of its classes and one of its events, each with the
place of what it finds. -/
structure StageFinders {classes : List Class} {Wrong : blake3.Tables → Stages → Prop}
    (ties : StageTies scales key A classes Wrong) where
  /-- The finder of the stage's classes. -/
  ways : Placed fun log => ∃ w ∈ ties.ways, w.Bad log
  /-- The finder of the stage's events. -/
  extra : Placed fun log => ∃ B ∈ ties.extra, B log

/-- **The finder of a break of the soundness theorems**: the classes of the five stages one after
another, then the eight events of two answers and those of the five stages. -/
def breakFinder (P : KeyParts key) (hdomain : key.header.domain.length < 2 ^ 64)
    (pallas : StageFinders (pallasStageTies (scales := scales) (A := A) P hdomain))
    (bitSumcheck : StageFinders (bitSumcheckTies (scales := scales) (A := A) P hdomain))
    (bitzWays : Placed fun log =>
      ∃ w ∈ (BitzTie.bitzStageTies (scales := scales) (A := A) P hdomain).ways, w.Bad log)
    (ringSwitch : StageFinders (RingSwitchTie.sixthTies (scales := scales) (A := A) P hdomain)) :
    Placed fun log => Breaks (classesOf scales A P hdomain) (pairsOf scales A P hdomain) log :=
  (((((pallas.ways.or bitSumcheck.ways).or bitzWays).or ringSwitch.ways).or
      (Opening.waysFinder (scales := scales) (A := A) P)).or
    (pairsFinder.or ((((pallas.extra.or bitSumcheck.extra).or
      (BitzTie.bitzStageExtraFinder scales A P hdomain)).or
      ringSwitch.extra).or (Opening.extraFinder (scales := scales) (A := A) P)))).ofIff
    fun log => by
      simp only [Breaks, classesOf, pairsOf, tiedOf, Tied.ofStages, exists_mem_append_bad,
        exists_mem_append_event]

/-- **The break of a log**, if it holds one: the witness of the finder of its class or event,
whose place (`Placed.place`) says which, in the order of the classes and then of the events. -/
def breakOf (P : KeyParts key) (hdomain : key.header.domain.length < 2 ^ 64)
    (pallas : StageFinders (pallasStageTies (scales := scales) (A := A) P hdomain))
    (bitSumcheck : StageFinders (bitSumcheckTies (scales := scales) (A := A) P hdomain))
    (bitzWays : Placed fun log =>
      ∃ w ∈ (BitzTie.bitzStageTies (scales := scales) (A := A) P hdomain).ways, w.Bad log)
    (ringSwitch : StageFinders (RingSwitchTie.sixthTies (scales := scales) (A := A) P hdomain))
    (log : blake3.Log) :
    Option ((breakFinder P hdomain pallas bitSumcheck bitzWays ringSwitch).finder.Witness log) :=
  (breakFinder P hdomain pallas bitSumcheck bitzWays ringSwitch).finder.find log

/-- **The scan returns a break exactly when the log breaks.** -/
theorem isSome_breakOf_iff (P : KeyParts key) (hdomain : key.header.domain.length < 2 ^ 64)
    (pallas : StageFinders (pallasStageTies (scales := scales) (A := A) P hdomain))
    (bitSumcheck : StageFinders (bitSumcheckTies (scales := scales) (A := A) P hdomain))
    (bitzWays : Placed fun log =>
      ∃ w ∈ (BitzTie.bitzStageTies (scales := scales) (A := A) P hdomain).ways, w.Bad log)
    (ringSwitch : StageFinders (RingSwitchTie.sixthTies (scales := scales) (A := A) P hdomain))
    (log : blake3.Log) :
    (breakOf P hdomain pallas bitSumcheck bitzWays ringSwitch log).isSome
      ↔ Breaks (classesOf scales A P hdomain) (pairsOf scales A P hdomain) log :=
  Placed.isSome_find_iff _ log

end PQZcash.Hinoki.Composition
