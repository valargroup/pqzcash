import PQZcash.Hinoki.Soundness.Composition.Verifier.Bitz.Reads
import PQZcash.Hinoki.Soundness.Composition.Verifier.Opening.Final
import PQZcash.Hinoki.Soundness.Composition.Verifier.PallasTies
import PQZcash.Hinoki.Soundness.Composition.Verifier.RingSwitch

/-!
# Soundness of Hinoki's verifier, with the ties of the five stages

`verify_soundness_prob_le` (`PQZcash/Hinoki/Soundness/Composition/Verifier.lean`) bounds the
chance that the verifier accepts public inputs whose statement holds of no message. It takes,
for each of the five stages, the ties of the stage's challenges to the queries of a run. This
file puts in the ties that are built, so that the hypotheses of `verify_soundness_tied_prob_le`
are what is not proved, by name.

## What is put in

* The third and the fourth stage: `pallasStageTies` and `bitSumcheckTies`. No hypothesis about a
  class is left, and no event of two queries is added.
* The fifth stage: `BitzTie.bitzStageTies`, which adds one event of two queries.
* The sixth stage: `RingSwitchTie.sixthTies`, from the three hypotheses about it below.
* The opening: `Opening.openingTiesOf`, from the one hypothesis about it below. It adds one
  event of two queries.

## What is still assumed

Of the challenges:

* `hfirst : RingSwitchTie.ReductionFirst`: every query of the run's BitZ reduction is in the
  log before those of the sixth stage's transcript. The game does not give that order.
* `hweights : RingSwitchTie.WeightsRead` and `weights`: the reading and the tie of the weights
  of the bound bits, which are answers of the keyed oracle.
* `untied : Opening.UntiedTies`: a class and a tie for the positions of the queries of the
  opening's two levels.

Of the key and the game:

* `hdomain`, `hkey`, `hrange`: the key's domain is shorter than `2 ^ 64` bytes, the key passes
  the check of its conditions, and every index of its relation is in range. Each is a
  computation on a key.
* `htest : Bitz.TakesOnlyPrimes`: the test of primality takes only primes.
* `hq`: a bound on the queries of the game.

`extra` is a list of events of two queries that `hfirst` and `hweights` may name beyond those
of the stages, each with the chance of two answers that agree (`hextra`). The empty list is one
choice.
-/

namespace PQZcash.Hinoki.Composition

open PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

variable {key : Key} {A : Adversary}

/-- The fifth stage's ties add one event of two queries. -/
theorem length_extra_bitzStageTies (P : KeyParts key)
    (hdomain : key.header.domain.length < 2 ^ 64) :
    (BitzTie.bitzStageTies (A := A) P hdomain).extra.length = 1 :=
  rfl

/-- The sixth stage's ties add the events of the tie of the weights and those that are given. -/
theorem length_extra_sixthTies (P : KeyParts key) (hdomain : key.header.domain.length < 2 ^ 64)
    (weightsAt : blake3.Log → Transcript → Array F128) (extra : List (blake3.Log → Prop))
    (hextra : ∀ B ∈ extra, ∀ {q : Blake3Oracle → ℕ}, (pointsFirst key A).QueryBound q →
      ((pointsFirst key A).runRandom []).toOuterMeasure {y | B y.2}
        ≤ bound (pairError (∑ i, q i)))
    (hfirst : RingSwitchTie.ReductionFirst key A P extra)
    (hweights : RingSwitchTie.WeightsRead key A P weightsAt extra)
    (weights : StageTies key A (RingSwitchTie.weightsClasses P)
      (RingSwitchTie.weightsWrongOf key A P)) :
    (RingSwitchTie.sixthTies P hdomain weightsAt extra hextra hfirst hweights weights).extra.length
      = weights.extra.length + extra.length := by
  change (weights.extra ++ extra).length = _
  exact List.length_append

/-- The opening's ties add one event of two queries. -/
theorem length_extra_openingTiesOf (P : KeyParts key)
    (untied : Opening.UntiedTies key A P.policy
      (Beep.Analysis.roundByRound_of_policy? P.policy_eq) (Opening.secondRootOffset P.policy)) :
    (Opening.openingTiesOf P untied).extra.length = 1 :=
  rfl

/-- **Soundness of Hinoki's verifier, with the ties of the five stages.** As
`verify_soundness_prob_le`, with the ties that are built in the place of its five hypotheses
about them. The adversary gets the verifier to accept public inputs for which the statement
holds of no message with probability at most the formula at the key's terms, with ten events of
two queries and those of `weights` and `extra`.

The hypotheses are what is not proved. The module docstring names them. -/
theorem verify_soundness_tied_prob_le (P : KeyParts key)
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
    (htest : Bitz.TakesOnlyPrimes) {q : Blake3Oracle → ℕ} (hq : (game key A).QueryBound q) :
    ((game key A).runRandom []).toOuterMeasure
        {y | y.1.accepted = true ∧ ¬∃ message, relationOf key P y.1.statement message}
      ≤ bound (epsilon ((∑ i, q i) + 2 * q .transcript) (terms key)
        (pairs + 2 + weights.extra.length + extra.length)) := by
  have h := verify_soundness_tied_pallas_prob_le P hdomain (BitzTie.bitzStageTies P hdomain)
    (RingSwitchTie.sixthTies P hdomain weightsAt extra hextra hfirst hweights weights)
    (Opening.openingTiesOf P untied) hkey hrange htest hq
  rw [length_extra_bitzStageTies, length_extra_sixthTies, length_extra_openingTiesOf] at h
  have hcount : pairs + (1 + (weights.extra.length + extra.length) + 1)
      = pairs + 2 + weights.extra.length + extra.length := by omega
  rwa [hcount] at h

end PQZcash.Hinoki.Composition
