import PQZcash.Hinoki.Soundness.Bound
import PQZcash.Hinoki.Soundness.Composition.Verifier.Tied

/-!
# The verifier's soundness error at the Recovery key's numbers

`PQZcash/Hinoki/Soundness/Bound.lean` evaluates the composition's formula at the numbers of the
Recovery key. `PQZcash/Hinoki/Soundness/Composition/Verifier/Tied.lean` bounds the chance that
Hinoki's verifier accepts a false statement by that formula, from hypotheses that it names.
This file puts the two together: one inequality about the verifier, with a number on the
right.

## The statement

Take a key that passes the comparison with the Recovery key's numbers (`hasCounts`), and an
adversary with a budget of at most `2 ^ bits`, for `bits` up to 119. The budget is the number
of queries that the adversary and the verifier make, with each query to the transcript oracle
counted three times. Under the hypotheses of `verify_soundness_tied_prob_le`, the verifier
accepts public inputs for which the statement holds of no message with probability at most
`1 / 2 ^ (119 - bits)` (`verify_soundness_prob_le_of_check`).

So 119 is the level for a unit of the budget, not for a query. With at most `2 ^ bits` queries
in all the budget is at most three times that.

## What it rests on

The hypotheses are those of `verify_soundness_tied_prob_le`, whose module docstring names
them, and two more. `hcheck` is a run of a program on the key, and not a theorem for the
Recovery key, which is too large to commit. `hevents` bounds the events of two queries that
the hypotheses about the sixth stage name: with a thousand at most, the formula has no more
than `2 ^ 10` such events, and they cost less than one term.
-/

namespace PQZcash.Hinoki.Composition.Recovery

open PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

/-- **Soundness of Hinoki's verifier for a key with the Recovery key's numbers.** With a budget
of at most `2 ^ bits`, for `bits` up to 119, the adversary gets the verifier to accept public
inputs for which the statement holds of no message with probability at most
`1 / 2 ^ (119 - bits)`. The budget is the number of queries, with each query to the transcript
counted three times.

The hypotheses are what is not proved: those of `verify_soundness_tied_prob_le`, that the key
passes the comparison with the numbers (`hcheck`), and that the hypotheses about the sixth
stage name a thousand events of two queries at most (`hevents`). -/
theorem verify_soundness_prob_le_of_check {key : Key} {A : Adversary}
    (hcheck : hasCounts key = true) (P : KeyParts key)
    (hdomain : key.header.domain.length < 2 ^ 64)
    (weightsAt : blake3.Log → Transcript → Array F128) (extra : List (blake3.Log → Prop))
    (hextra : ∀ B ∈ extra, ∀ {q : Blake3Oracle → ℕ}, (pointsFirst key A).QueryBound q →
      ((pointsFirst key A).runRandom []).toOuterMeasure {y | B y.2}
        ≤ bound (pairError (∑ i, q i)))
    (hfirst : RingSwitchTie.ReductionFirst key A P extra)
    (hweights : RingSwitchTie.WeightsRead key A P weightsAt extra)
    (weights : StageTies key A (RingSwitchTie.weightsClasses P)
      (RingSwitchTie.weightsWrongOf key A P))
    (untied : Opening.UntiedTies key A P.policy
      (Beep.Analysis.roundByRound_of_policy? P.policy_eq) (Opening.secondRootOffset P.policy))
    (hkey : key.soundnessConditions = true) (hrange : key.relation.inRange = true)
    (htest : Bitz.TakesOnlyPrimes) {q : Blake3Oracle → ℕ} (hq : (game key A).QueryBound q)
    (hevents : weights.extra.length + extra.length ≤ 1000)
    {bits : ℕ} (hbits : bits ≤ 119) (hbudget : (∑ i, q i) + 2 * q .transcript ≤ 2 ^ bits) :
    ((game key A).runRandom []).toOuterMeasure
        {y | y.1.accepted = true ∧ ¬∃ message, relationOf key P y.1.statement message}
      ≤ 1 / 2 ^ (119 - bits) := by
  rw [← bound_one_div_two_pow]
  refine (verify_soundness_tied_prob_le P hdomain weightsAt extra hextra hfirst hweights weights
    untied hkey hrange htest hq).trans (bound_mono ?_)
  rw [terms_eq (ofKey?_eq_of_hasCounts hcheck)]
  refine level_error_bound_of_pairs hbits hbudget ?_
  have hpairs : pairs = 8 := rfl
  omega

end PQZcash.Hinoki.Composition.Recovery
