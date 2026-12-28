import PQZcash.Hinoki.Soundness.Bound.OwnQueries
import PQZcash.Hinoki.Soundness.Composition.Verifier.Reduction

/-!
# The top theorem as a reduction, and the chance of a break

`verifyWithin_soundness_read_extract_prob_le_of_adversary` (`PQZcash/Hinoki/Soundness/Bound/
OwnQueries.lean`) bounds the chance that the verifier within larger limits accepts a statement
that does not hold of the extractor's message. This file states the two parts it is made of, for
a key that is read from its bytes.

* `verifyWithin_soundness_read_reduction_capstone`, the reduction: against any functions, with
  no bound on the queries and no chance, if the verifier accepts what the adversary output,
  *either* the key takes the public inputs and the relation holds of them with the extractor's
  message, read from the log of the verifier's game and the proof's bytes, *or* the log of the
  model's game that asks for the binding points first has a break: an answer in the set that one
  of the classes fixes for its query from the log before it (`Log.Hits`), one of the events of
  two answers, or a limit on a sample met.
* `verifyWithin_soundness_read_breaks_prob_le_of_adversary`, the chance: with at most `2 ^ bits`
  queries in all, the adversary's and the verifier's 37,238, that log has a break with
  probability at most `1 / 2 ^ (121 - bits)`.
* `verifyWithin_soundness_read_extract_prob_le_of_reduction`: the statement of the top theorem,
  from the two, by comparing the two games against the same functions and nothing else.

The break is in the log of the game that asks for the binding points first: the classes of the
opening fix their sets from a log that holds those two queries. That game asks the queries of
the verifier's game, and the two more of each query to the transcript, with the same answers;
the extractor reads the same message from either log (`messageOfBytes_pointsFirst`).
-/

namespace PQZcash.Hinoki.Composition.Recovery

open PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open Limits (LimitMet limitError)
open scoped ENNReal NNRat

/-- **The verifier within larger limits is a reduction, for a key that is read.** Take a key
that `Capture.KeyFile.key` read, whose bit sumcheck counts every bit of every slot (`hslots`),
limits that are at least the model's on the three samples from an oracle, and any adversary and
functions. If the verifier within those limits accepts what the adversary output, *either* the
key takes the public inputs and the relation holds of them with the extractor's message
(`Beep.Join.messageOfBytes`), read from the log of the verifier's game and the proof's bytes,
*or* the log of the model's game that asks for the binding points first holds a break: an answer
in the set that one of the classes fixes for its query from the log before it (`Log.Hits`), one
of the events of two answers, or the samples of a limit that is met (`Limits.LimitMet`).

The classes and the events are those of the soundness theorems (`classesOf`, `pairsOf`). No
chance is in the statement and no bound on the queries. `htest`, that the test of primality
takes only primes, is used by the fifth stage's step against fixed functions. -/
theorem verifyWithin_soundness_read_reduction_capstone {key : Key} {A : Adversary}
    {file : Capture.KeyFile} (hread : file.key = .ok key) (P : KeyParts key)
    {limits : SamplingLimits} (hle : SamplingLimits.verifier.Within limits)
    (hslots : key.slotsCounted = true) (htest : Bitz.TakesOnlyPrimes) (O : blake3.Tables)
    (haccepted : ((soundnessGame A (key.verifyWithin limits)).runTables O).accepted = true) :
    (key.relation.acceptsInstance ((soundnessGame A (key.verifyWithin limits)).runTables O).statement
          = true
        ∧ relationOf key P ((soundnessGame A (key.verifyWithin limits)).runTables O).statement
          (Beep.Join.messageOfBytes limits.opening.scales key
            ((soundnessGame A (key.verifyWithin limits)).logFrom O [])
            ((soundnessGame A (key.verifyWithin limits)).runTables O).proof))
      ∨ Breaks (classesOf limits.opening.scales A P (Capture.KeyFile.length_domain_of_key hread))
          (pairsOf limits.opening.scales A P (Capture.KeyFile.length_domain_of_key hread))
          (logOf limits.opening.scales key A O)
      ∨ LimitMet key (logOf limits.opening.scales key A O) := by
  have hdomain := Capture.KeyFile.length_domain_of_key hread
  rw [runTables_soundnessGame] at haccepted ⊢
  by_cases hmet : LimitMet key ((game limits.opening.scales key A).logFrom O [])
  · exact .inr (.inr (limitMet_logOf hmet))
  have haccepts : Accepts limits.opening.scales key A O :=
    (Limits.verifyWithin_iff_accepts_of_not_limitMet hdomain hle hmet).mp haccepted
  rw [Limits.logFrom_verifyWithin_of_not_limitMet hdomain hle hmet]
  rcases (tiedOf limits.opening.scales A P hdomain).relation_or_breaks P
      ((Capture.KeyFile.soundnessConditions_eq_of_key hread).trans hslots)
      (Capture.KeyFile.inRange_of_key hread) htest haccepts with hrel | hbreaks
  · refine .inl ⟨acceptsInstance_of_verify haccepts, ?_⟩
    change relationOf key P (A.runTables O).1
      (Beep.Join.messageOfBytes limits.opening.scales key
        ((game limits.opening.scales key A).logFrom O []) (A.runTables O).2)
    rw [messageOfBytes_pointsFirst haccepts]
    exact hrel
  · exact .inr (.inl hbreaks)

/-- **The chance of a break, for a key that is read and has the Recovery key's numbers.** For
an adversary that makes at most `qA i` queries to the oracle `i`, with
`(∑ i, qA i) + 37238 ≤ 2 ^ bits` for `bits` up to 121, the log of the model's game that asks for
the binding points first holds a break, of the classes and the events of
`verifyWithin_soundness_read_reduction_capstone` or a limit met, with probability at most
`1 / 2 ^ (121 - bits)`. It takes nothing of what the verifier decides. -/
theorem verifyWithin_soundness_read_breaks_prob_le_of_adversary {key : Key} {A : Adversary}
    {file : Capture.KeyFile} (hread : file.key = .ok key) (hcheck : hasCounts key = true)
    (hbound : hasBoundBits key = true) (P : KeyParts key) {scales : ℕ}
    {qA : Blake3Oracle → ℕ} (hA : A.QueryBound qA)
    {bits : ℕ} (hbits : bits ≤ 121) (hqueries : (∑ i, qA i) + ownQueries ≤ 2 ^ bits) :
    ((pointsFirst scales key A).runRandom []).toOuterMeasure
        {y | Breaks (classesOf scales A P (Capture.KeyFile.length_domain_of_key hread))
            (pairsOf scales A P (Capture.KeyFile.length_domain_of_key hread)) y.2
          ∨ LimitMet key y.2}
      ≤ 1 / 2 ^ (121 - bits) := by
  have hdomain := Capture.KeyFile.length_domain_of_key hread
  have hq := queryBound_game (scales := scales) (key := key) hA
  have hsum : ∑ i, (qA i + key.ownQueries i) ≤ 2 ^ bits := by
    rw [Finset.sum_add_distrib, sum_ownQueries_eq hcheck hbound]
    exact hqueries
  have hone : (qA + key.ownQueries) .transcript ≤ ∑ i, (qA + key.ownQueries) i :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  have hextra : (tiedOf scales A P hdomain).extra.length = 3 := by
    rw [tiedOf, Tied.length_extra_ofStages, length_extra_pallasStageTies,
      length_extra_bitzStageTies, length_extra_sixthTies, Opening.length_extra_openingStageTies]
    rfl
  have h := (tiedOf scales A P hdomain).breaks_or_limit_prob_le hq
  rw [hextra] at h
  rw [← bound_one_div_two_pow]
  exact h.trans (bound_mono (queries_error_bound_with_limits hcheck hbits hsum (by
    simp only [Pi.add_apply] at hone ⊢
    omega)))

/-- **The top theorem, from the reduction and the chance of a break.** The statement of
`verifyWithin_soundness_read_extract_prob_le_of_adversary`, proved from
`verifyWithin_soundness_read_reduction_capstone`, against each choice of the functions, and
`verifyWithin_soundness_read_breaks_prob_le_of_adversary`, by comparing the verifier's game with
the model's game that asks for the binding points first against the same functions
(`event_prob_le_of_tables_log`). -/
theorem verifyWithin_soundness_read_extract_prob_le_of_reduction {key : Key} {A : Adversary}
    {file : Capture.KeyFile}
    (hread : file.key = .ok key) (hcheck : hasCounts key = true)
    (hbound : hasBoundBits key = true) (P : KeyParts key)
    {limits : SamplingLimits} (hle : SamplingLimits.verifier.Within limits)
    (hslots : key.slotsCounted = true) (htest : Bitz.TakesOnlyPrimes)
    {qA : Blake3Oracle → ℕ} (hA : A.QueryBound qA)
    {bits : ℕ} (hbits : bits ≤ 121) (hqueries : (∑ i, qA i) + ownQueries ≤ 2 ^ bits) :
    ((soundnessGame A (key.verifyWithin limits)).runRandom []).toOuterMeasure
        {y | y.1.accepted = true
          ∧ ¬(key.relation.acceptsInstance y.1.statement = true
            ∧ relationOf key P y.1.statement (Beep.Join.messageOfBytes limits.opening.scales key
                y.2 y.1.proof))}
      ≤ 1 / 2 ^ (121 - bits) :=
  (event_prob_le_of_tables_log (pointsFirst limits.opening.scales key A)
    (soundnessGame A (key.verifyWithin limits)) fun O hO =>
      ((verifyWithin_soundness_read_reduction_capstone hread P hle hslots htest O hO.1).resolve_left
        hO.2)).trans
    (verifyWithin_soundness_read_breaks_prob_le_of_adversary hread hcheck hbound P hA hbits
      hqueries)

end PQZcash.Hinoki.Composition.Recovery
