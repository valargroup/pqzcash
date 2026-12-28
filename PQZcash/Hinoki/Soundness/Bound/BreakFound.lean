import PQZcash.Hinoki.Soundness.Bound.Reduction
import PQZcash.Hinoki.Soundness.Composition.Find.Break

/-!
# The reduction, with the break returned

`verifyWithin_soundness_read_reduction_capstone` (`Soundness/Bound/Reduction.lean`) says that if
the verifier accepts, the statement holds of the extractor's message, or the log of the model's
game that asks for the binding points first breaks, or has a limit met. This file says the same
with the break returned by a function that is computed (`breakOf`), which names the class or the
event by its place and holds the entry of the log or the two entries, and with the limit decided
(`limitMetTest`).

The finders of the third, the fourth and the sixth stage, and that of the fifth stage's classes,
are parameters for now; the fifth stage's event, the opening's and the events' are in.
-/

namespace PQZcash.Hinoki.Composition.Recovery

open PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open Limits (LimitMet)

/-- **The verifier within larger limits is a reduction that returns its break, for a key that is
read.** Under the hypotheses of `verifyWithin_soundness_read_reduction_capstone`, against any
functions: if the verifier within the limits accepts what the adversary output, *either* the key
takes the public inputs and the relation holds of them with the extractor's message, *or* the
scan of the log of the model's game that asks for the binding points first returns a break
(`breakOf`: the witness of the finder of a class or an event, with its place), *or* the test of
the limits says that one is met there. -/
theorem verifyWithin_soundness_read_break_capstone {key : Key} {A : Adversary}
    {file : Capture.KeyFile} (hread : file.key = .ok key) (P : KeyParts key)
    {limits : SamplingLimits} (hle : SamplingLimits.verifier.Within limits)
    (hslots : key.slotsCounted = true) (htest : Bitz.TakesOnlyPrimes)
    (pallas : StageFinders (pallasStageTies (scales := limits.opening.scales) (A := A) P
      (Capture.KeyFile.length_domain_of_key hread)))
    (bitSumcheck : StageFinders (bitSumcheckTies (scales := limits.opening.scales) (A := A) P
      (Capture.KeyFile.length_domain_of_key hread)))
    (bitzWays : Placed fun log => ∃ w ∈ (BitzTie.bitzStageTies (scales := limits.opening.scales)
      (A := A) P (Capture.KeyFile.length_domain_of_key hread)).ways, w.Bad log)
    (ringSwitch : StageFinders (RingSwitchTie.sixthTies (scales := limits.opening.scales)
      (A := A) P (Capture.KeyFile.length_domain_of_key hread)))
    (O : blake3.Tables)
    (haccepted : ((soundnessGame A (key.verifyWithin limits)).runTables O).accepted = true) :
    (key.relation.acceptsInstance ((soundnessGame A (key.verifyWithin limits)).runTables O).statement
          = true
        ∧ relationOf key P ((soundnessGame A (key.verifyWithin limits)).runTables O).statement
          (Beep.Join.messageOfBytes limits.opening.scales key
            ((soundnessGame A (key.verifyWithin limits)).logFrom O [])
            ((soundnessGame A (key.verifyWithin limits)).runTables O).proof))
      ∨ (breakOf P (Capture.KeyFile.length_domain_of_key hread) pallas bitSumcheck bitzWays
          ringSwitch (logOf limits.opening.scales key A O)).isSome
      ∨ limitMetTest key (logOf limits.opening.scales key A O) = true := by
  rcases verifyWithin_soundness_read_reduction_capstone hread P hle hslots htest O haccepted with
    h | h | h
  · exact .inl h
  · exact .inr (.inl ((isSome_breakOf_iff _ _ _ _ _ _ _).mpr h))
  · exact .inr (.inr (limitMetTest_iff.mpr h))

end PQZcash.Hinoki.Composition.Recovery
