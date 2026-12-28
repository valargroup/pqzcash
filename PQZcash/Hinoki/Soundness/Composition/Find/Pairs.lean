import PQZcash.Hinoki.Soundness.Composition.Find.Join
import PQZcash.Hinoki.Soundness.Composition.Find.Events

/-!
# The finder of the eight events of two answers

`pairEvents` (`Composition/Verifier/Pairs.lean`) has eight events: three collisions and five
guesses. Each has its finder, by name (`Composition/Verifier/BreakData.lean`,
`Composition/Find/Events.lean`); this file matches them to the places of the list
(`pairEvents_get_*`) and joins them, in the order of the list (`pairsFinder`).
-/

namespace PQZcash.Hinoki.Composition

open PQZcash.Oracle PQZcash.Oracle.OracleSpec

/-- The second event of `pairEvents`: a guess of a work. -/
theorem pairEvents_get_one : pairEvents.get ⟨1, by decide⟩ = WorkGuess := rfl

/-- The fifth event of `pairEvents`: a guess of a root. -/
theorem pairEvents_get_four : pairEvents.get ⟨4, by decide⟩ = DigestGuess rootOf := rfl

/-- The sixth event of `pairEvents`: a guess of a left half. -/
theorem pairEvents_get_five : pairEvents.get ⟨5, by decide⟩ = DigestGuess leftOf := rfl

/-- The seventh event of `pairEvents`: a guess of a right half. -/
theorem pairEvents_get_six : pairEvents.get ⟨6, by decide⟩ = DigestGuess rightOf := rfl

/-- The eighth event of `pairEvents`: a guess of a seed. -/
theorem pairEvents_get_seven : pairEvents.get ⟨7, by decide⟩ = SeedGuess := rfl

/-- **The finder of the eight events of two answers**, in the order of `pairEvents`: the place
of a witness is that of its event in the list. -/
def pairsFinder : Placed fun log => ∃ B ∈ pairEvents, B log :=
  ((Placed.one transcriptHalfFinder).or ((Placed.one workGuessFinder).or
    ((Placed.one saltedLeafFinder).or ((Placed.one nodeFinder).or
      ((Placed.one rootGuessFinder).or ((Placed.one leftGuessFinder).or
        ((Placed.one rightGuessFinder).or ((Placed.one seedGuessFinder).or
          (Placed.empty not_exists_mem_nil_event))))))))).ofIff fun log => by
    simp only [pairEvents, exists_mem_cons_event]
    rfl

end PQZcash.Hinoki.Composition
