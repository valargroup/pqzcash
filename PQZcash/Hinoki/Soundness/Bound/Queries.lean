import PQZcash.Hinoki.Soundness.Bound.Limits
import PQZcash.Hinoki.Soundness.Bound.ReadKey
import PQZcash.Hinoki.Soundness.Composition.Verifier.Instance

/-!
# The verifier's soundness error in queries, for a key that is read, within any limits

Three statements about the verifier at the Recovery key's numbers each remove one thing from
`verify_soundness_prob_le_of_check` (`PQZcash/Hinoki/Soundness/Bound/Verifier.lean`):

* `verify_soundness_prob_le_of_queries` (the same file) counts queries, where the budget of that
  theorem counts a query to the transcript three times;
* `verify_soundness_read_prob_le_of_check` (`PQZcash/Hinoki/Soundness/Bound/ReadKey.lean`) is
  for a key that is read from its bytes, and takes neither the length of its domain nor the
  range of its indices as a hypothesis;
* `verifyWithin_soundness_prob_le_of_check` (`PQZcash/Hinoki/Soundness/Bound/Limits.lean`) is
  for the verifier within any limits on its samples that are at least the model's.

This file states the three together, for the whole statement that a proof is for: that the key
takes the public inputs, and that the relation holds of them and some message
(`PQZcash/Hinoki/Soundness/Composition/Verifier/Instance.lean`).

## The statement

Take a key that `Capture.KeyFile.key` read, that passes the comparison with the Recovery key's
numbers, and limits that are at least the model's. With at most `2 ^ bits` queries in all to the
five oracles, the adversary's and the verifier's, for `bits` up to 118, the adversary gets the
verifier within those limits to accept public inputs that the key does not take, or for which
the relation holds of no message, on a proof whose seed finds every scale of the key's mask
(`Key.FindsScalesOf`), with probability at most `1 / 2 ^ (118 - bits)`
(`verifyWithin_soundness_read_prob_le_of_queries`). The queries are those of the game with the
model's verifier.

## The numbers

For each unit of the budget the formula charges at most `264 / 2 ^ 128`, for a budget up to
`2 ^ 120` (`epsilon_le_of_pairs_of_le`), and the limits at most `1 / 2 ^ 130`
(`limitError_le_of_check`). The budget is at most three times the queries, and three times the
sum is less than `793 / 2 ^ 128`, of the `1024 / 2 ^ 128` that the level 118 allows
(`queries_error_bound_with_limits`).

## What it rests on

Of the key: that it is read (`hread`), that it derives its layouts (`P`), that the bit sumcheck
counts every bit of every slot (`hslots`), and that it passes the comparison with the numbers
(`hcheck`). The last two are runs of a program on the key, which
`PQZcash/Hinoki/Fixtures/KeyCheck.lean` reports for the Recovery key. One hypothesis is not
proved: that the test of primality takes only primes (`htest`). The rest is the bound on the
queries (`hq`, `hqueries`).

## What it leaves out

The event of the theorem for larger limits has `Key.FindsScalesOf` of the proof's bytes: the
seed of the proof has no scale of the key's mask that the model's 4 reads of the mixer's stream
do not find. The theorem says nothing of a run on another proof. The prover chose the seed and
the stream is not one of the oracles, so no chance is stated for such a proof, and that BLAKE3
has no such seed is not proved.
-/

namespace PQZcash.Hinoki.Composition.Recovery

open PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open Limits (LimitMet limitError)
open scoped ENNReal NNRat

/-! ## The formula -/

/-- **The formula for a unit of the budget, for a budget up to `2 ^ 120`**: with any pair events
up to `2 ^ 10`, it is at most `264 / 2 ^ 128` for each unit. The terms are less than 262 of those
parts (`sum_error_between`), and the pair events at most two (`pairError_le`).
`epsilon_le_of_pairs` has one part less, for a budget up to `2 ^ 119`. -/
theorem epsilon_le_of_pairs_of_le {budget n : ℕ} (hbudget : budget ≤ 2 ^ 120) (hn : n ≤ 2 ^ 10) :
    epsilon budget counts.terms n ≤ budget * (264 / 2 ^ 128) := by
  have hterms : (budget : ℚ≥0) * (counts.terms.map Term.error).sum ≤ budget * (262 / 2 ^ 128) :=
    mul_le_mul_of_nonneg_left sum_error_between.2.le zero_le
  have hpairs : (n : ℚ≥0) * pairError budget ≤ budget * (2 / 2 ^ 128) := by
    calc (n : ℚ≥0) * pairError budget
        ≤ 2 ^ 10 * ((budget : ℚ≥0) * (2 ^ 120 : ℕ) / (2 * 2 ^ 256)) :=
          mul_le_mul (by exact_mod_cast hn) (pairError_le hbudget) zero_le zero_le
      _ = budget * (2 ^ 10 * 2 ^ 120 / (2 * 2 ^ 256)) := by push_cast; ring
      _ ≤ budget * (2 / 2 ^ 128) := by
          refine mul_le_mul_of_nonneg_left ?_ zero_le
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          norm_num
  calc epsilon budget counts.terms n
      ≤ budget * (262 / 2 ^ 128) + budget * (2 / 2 ^ 128) := add_le_add hterms hpairs
    _ = budget * (264 / 2 ^ 128) := by rw [← mul_add, ← add_div]; norm_num

/-- **The level in queries, with the limits**: for a key that passes the check and a budget of
at most three times `2 ^ bits`, for `bits` up to 118, the formula with eleven pair events and
the budget times the term of the limits are together at most `1 / 2 ^ (118 - bits)`. The
verifier's budget counts a query to the transcript three times, so it is at most three times
the number of the queries, and this is the level for that number. -/
theorem queries_error_bound_with_limits {key : Key} (hcheck : hasCounts key = true)
    {budget bits : ℕ} (hbits : bits ≤ 118) (hbudget : budget ≤ 3 * 2 ^ bits) :
    epsilon budget (terms key) (pairs + 3) + (budget : ℚ≥0) * limitError key
      ≤ 1 / 2 ^ (118 - bits) := by
  have hmax : budget ≤ 2 ^ 120 :=
    hbudget.trans ((Nat.mul_le_mul (by decide : 3 ≤ 4)
      (Nat.pow_le_pow_right (by decide) hbits)).trans (by norm_num))
  have hcast : (budget : ℚ≥0) ≤ 3 * 2 ^ bits := by exact_mod_cast hbudget
  have hsplit : (2 : ℚ≥0) ^ 118 = 2 ^ bits * 2 ^ (118 - bits) := by
    rw [← pow_add, Nat.add_sub_cancel' hbits]
  -- Three units for a query: less than 793 of the 1024 parts of `1 / 2 ^ 118`.
  have hparts : (3 : ℚ≥0) * (264 / 2 ^ 128 + 1 / 2 ^ 130) ≤ 1 / 2 ^ 118 := by
    rw [div_add_div _ _ (by positivity) (by positivity), ← mul_div_assoc,
      div_le_div_iff₀ (by positivity) (by positivity)]
    norm_num
  rw [terms_eq (ofKey?_eq_of_hasCounts hcheck)]
  calc epsilon budget counts.terms (pairs + 3) + (budget : ℚ≥0) * limitError key
      ≤ budget * (264 / 2 ^ 128) + budget * (1 / 2 ^ 130) :=
        add_le_add (epsilon_le_of_pairs_of_le hmax (by decide))
          (mul_le_mul_of_nonneg_left (limitError_le_of_check hcheck) zero_le)
    _ = budget * (264 / 2 ^ 128 + 1 / 2 ^ 130) := by rw [mul_add]
    _ ≤ 3 * 2 ^ bits * (264 / 2 ^ 128 + 1 / 2 ^ 130) :=
        mul_le_mul_of_nonneg_right hcast zero_le
    _ = 2 ^ bits * (3 * (264 / 2 ^ 128 + 1 / 2 ^ 130)) := by ring
    _ ≤ 2 ^ bits * (1 / 2 ^ 118) := mul_le_mul_of_nonneg_left hparts zero_le
    _ = 1 / 2 ^ (118 - bits) := by
        rw [mul_one_div, hsplit, ← div_div, div_self (by positivity)]

/-! ## The verifier -/

variable {key : Key} {A : Adversary}

/-- **Soundness of Hinoki's verifier for a key that is read and has the Recovery key's numbers,
in queries, with the chance that a run meets a limit.** With at most `2 ^ bits` queries in all
to the five oracles, the adversary's and the verifier's, for `bits` up to 118, the adversary
gets the verifier to accept public inputs that the key does not take or for which the relation
holds of no message, *or* the log of the game has a limit met, with probability at most
`1 / 2 ^ (118 - bits)`.

Of the key it takes that it is read, the check of the slots (`hslots`) and the comparison with
the numbers (`hcheck`). That the test of primality takes only primes (`htest`) is not
proved. -/
theorem verify_soundness_or_limit_read_prob_le_of_queries {file : Capture.KeyFile}
    (hread : file.key = .ok key) (hcheck : hasCounts key = true) (P : KeyParts key)
    (hslots : key.slotsCounted = true)
    (htest : Bitz.TakesOnlyPrimes)
    {q : Blake3Oracle → ℕ} (hq : (game key A).QueryBound q)
    {bits : ℕ} (hbits : bits ≤ 118) (hqueries : ∑ i, q i ≤ 2 ^ bits) :
    ((game key A).runRandom []).toOuterMeasure
        {y | (y.1.accepted = true ∧ ¬(key.relation.acceptsInstance y.1.statement = true
          ∧ ∃ message, relationOf key P y.1.statement message)) ∨ LimitMet key y.2}
      ≤ 1 / 2 ^ (118 - bits) := by
  have hone : q .transcript ≤ ∑ i, q i :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  rw [← bound_one_div_two_pow]
  refine (event_prob_le_of_runs (game key A) fun O hO => ?_).trans
    ((Limits.verify_soundness_or_limit_prob_le P (Capture.KeyFile.length_domain_of_key hread)
      ((Capture.KeyFile.soundnessConditions_eq_of_key hread).trans hslots)
      (Capture.KeyFile.inRange_of_key hread) htest hq).trans
      (bound_mono (queries_error_bound_with_limits hcheck hbits (by omega))))
  -- An accepted outcome is on public inputs that the key takes.
  rcases hO with ⟨haccepted, hnot⟩ | hmet
  · exact .inl ⟨haccepted, fun hmessage =>
      hnot ⟨acceptsInstance_of_game haccepted, hmessage⟩⟩
  · exact .inr hmet

/-- **Soundness of the verifier within any larger limits, for a key that is read and has the
Recovery key's numbers, in queries.** Take limits that are at least the model's, and the game in
which the verifier within those limits decides. With at most `2 ^ bits` queries in all to the
five oracles, for `bits` up to 118, the adversary gets that verifier to accept public inputs
that the key does not take or for which the relation holds of no message, on a proof whose seed
finds every scale of the key's mask (`Key.FindsScalesOf`), with probability at most
`1 / 2 ^ (118 - bits)`. The queries are those of the game with the model's verifier: a
verifier within larger limits asks more only in a run that meets a limit, and the bound has the
chance of such a run.

The hypotheses are those of `verify_soundness_or_limit_read_prob_le_of_queries`. The event
leaves out the runs on a proof whose seed has a scale that the model's 4 reads of the mixer's
stream do not find: that BLAKE3 has no such seed is not proved, and no chance is stated for
such a proof. -/
theorem verifyWithin_soundness_read_prob_le_of_queries {file : Capture.KeyFile}
    (hread : file.key = .ok key) (hcheck : hasCounts key = true) (P : KeyParts key)
    {limits : SamplingLimits} (hle : SamplingLimits.verifier.Within limits)
    (hslots : key.slotsCounted = true)
    (htest : Bitz.TakesOnlyPrimes)
    {q : Blake3Oracle → ℕ} (hq : (game key A).QueryBound q)
    {bits : ℕ} (hbits : bits ≤ 118) (hqueries : ∑ i, q i ≤ 2 ^ bits) :
    ((soundnessGame A (key.verifyWithin limits)).runRandom []).toOuterMeasure
        {y | y.1.accepted = true ∧ key.FindsScalesOf y.1.proof
          ∧ ¬(key.relation.acceptsInstance y.1.statement = true
            ∧ ∃ message, relationOf key P y.1.statement message)}
      ≤ 1 / 2 ^ (118 - bits) := by
  have hone : q .transcript ≤ ∑ i, q i :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  have hdomain := Capture.KeyFile.length_domain_of_key hread
  rw [← bound_one_div_two_pow]
  refine (event_prob_le_of_tables (game key A) (soundnessGame A (key.verifyWithin limits))
    (E := {r | r.accepted = true ∧ key.FindsScalesOf r.proof
      ∧ ¬(key.relation.acceptsInstance r.statement = true
        ∧ ∃ message, relationOf key P r.statement message)}) fun O hO => ?_).trans
    ((Limits.verify_soundness_or_limit_prob_le P hdomain
      ((Capture.KeyFile.soundnessConditions_eq_of_key hread).trans hslots)
      (Capture.KeyFile.inRange_of_key hread) htest hq).trans
      (bound_mono (queries_error_bound_with_limits hcheck hbits (by omega))))
  rw [runTables_soundnessGame] at hO
  by_cases hmet : LimitMet key ((game key A).logFrom O [])
  · exact .inr hmet
  · -- With no limit met the model's verifier decides the same, and it takes the public inputs.
    have haccepts : Accepts key A O :=
      (Limits.verifyWithin_iff_accepts_of_not_limitMet hdomain hle hO.2.1 hmet).mp hO.1
    refine .inl ?_
    rw [game, runTables_soundnessGame]
    exact ⟨haccepts, fun hmessage => hO.2.2 ⟨acceptsInstance_of_verify haccepts, hmessage⟩⟩

end PQZcash.Hinoki.Composition.Recovery
