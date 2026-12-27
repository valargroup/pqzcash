import PQZcash.Hinoki.Soundness.Bound.Verifier
import PQZcash.Hinoki.Soundness.Composition.Limits.Soundness

/-!
# The verifier's soundness error at the Recovery key's numbers, with the limits

`verify_soundness_prob_le_of_check` (`PQZcash/Hinoki/Soundness/Bound/Verifier.lean`) is one
inequality about the model's verifier, which refuses a proof that meets one of its limits on a
sample. `PQZcash/Hinoki/Soundness/Composition/Limits/Soundness.lean` adds the chance that a run
meets a limit. This file evaluates the sum at the numbers of the Recovery key. The level stays:
`1 / 2 ^ (119 - bits)` for a budget of `2 ^ bits`, which counts a query to the transcript three
times.

## The numbers

For each unit of the budget, the formula of the top theorem charges at most `263 / 2 ^ 128`
(`epsilon_le_of_pairs`), of the `512 / 2 ^ 128` that the level allows. The limits add:

* a challenge of the bit sumcheck, 3 samples: `1 / 2 ^ 171` (`challengeError_eq`);
* a prime, 2,048 candidates: at most `1 / 2 ^ 131` (`Limits.primeError_le`);
* the positions of the first level, 37 among `2 ^ 17`, in 2,048 samples: at most
  `1 / 2 ^ 20084`, and of the second, 28 among `2 ^ 16`: at most `1 / 2 ^ 20183`
  (`levelsError_le`).

Together they are at most `1 / 2 ^ 130` (`limitError_le_of_check`), a quarter of one of the 512
parts.

## What is proved, and what it rests on

* `verify_soundness_or_limit_prob_le_of_check`: the adversary gets the verifier to accept a
  false statement, *or* the log of the game has a limit met, with probability at most
  `1 / 2 ^ (119 - bits)`.
* `verifyWithin_soundness_prob_le_of_check`: the same level for the game in which the verifier
  within any limits that are at least the model's decides.

The hypotheses are those of `verify_soundness_prob_le_of_check`, and the two that
`Composition/Limits/Soundness.lean` names: the test of primality takes one candidate in 23
(`Bitz.TakesManyCandidates`), and, for the second theorem, the mixer finds every scale
(`Key.FindsScales`). Neither is proved.
-/

namespace PQZcash.Hinoki.Composition.Recovery

open PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open Limits (LimitMet limitError levelsError positionsError challengeError primeError)
open scoped ENNReal NNRat

/-! ## The formula, before it is rounded -/

/-- **The formula for a unit of the budget, with any pair events up to `2 ^ 10`, before it is
rounded**: for every budget up to `2 ^ 119`, it is at most `263 / 2 ^ 128` for each unit. The
terms are less than 262 of those parts (`sum_error_between`), and the pair events at most one
(`pairError_le`). `query_error_bound_of_pairs` rounds this to `1 / 2 ^ 119`. -/
theorem epsilon_le_of_pairs {budget n : ℕ} (hbudget : budget ≤ 2 ^ 119) (hn : n ≤ 2 ^ 10) :
    epsilon budget counts.terms n ≤ budget * (263 / 2 ^ 128) := by
  have hterms : (budget : ℚ≥0) * (counts.terms.map Term.error).sum ≤ budget * (262 / 2 ^ 128) :=
    mul_le_mul_of_nonneg_left sum_error_between.2.le zero_le
  have hpairs : (n : ℚ≥0) * pairError budget ≤ budget * (1 / 2 ^ 128) := by
    calc (n : ℚ≥0) * pairError budget
        ≤ 2 ^ 10 * ((budget : ℚ≥0) * (2 ^ 119 : ℕ) / (2 * 2 ^ 256)) :=
          mul_le_mul (by exact_mod_cast hn) (pairError_le hbudget) zero_le zero_le
      _ = budget * (2 ^ 10 * 2 ^ 119 / (2 * 2 ^ 256)) := by push_cast; ring
      _ ≤ budget * (1 / 2 ^ 128) := by
          refine mul_le_mul_of_nonneg_left ?_ zero_le
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          norm_num
  calc epsilon budget counts.terms n
      ≤ budget * (262 / 2 ^ 128) + budget * (1 / 2 ^ 128) := add_le_add hterms hpairs
    _ = budget * (263 / 2 ^ 128) := by rw [← mul_add, ← add_div]; norm_num

/-! ## The limits at the numbers -/

/-- A key that passes the check has the policy of the Recovery key. -/
theorem policy?_of_hasCounts {key : Key} (h : hasCounts key = true) :
    key.policy? = some policy := by
  unfold hasCounts at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.2

/-- **The numbers of the two levels of the Recovery key's opening**: 37 queries among `2 ^ 17`
positions, and 28 among `2 ^ 16`. -/
theorem levels_eq :
    policy.firstSecurity.positions = 2 ^ 17 ∧ policy.firstSecurity.queries = 37
      ∧ policy.secondSecurity.positions = 2 ^ 16 ∧ policy.secondSecurity.queries = 28 := by
  decide +kernel

/-- A smaller power of two has the larger inverse. -/
theorem one_div_two_pow_le {a b : ℕ} (h : b ≤ a) : (1 : ℚ≥0) / 2 ^ a ≤ 1 / 2 ^ b :=
  one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h)

/-- **The term of the limit on a challenge, at 3 samples**: `1 / 2 ^ 171`. -/
theorem challengeError_eq : challengeError BitSumcheck.sampleAttempts = 1 / 2 ^ 171 := by
  rw [challengeError, BitSumcheck.sampleAttempts, one_div_pow, ← pow_mul]

/-- **The term of the limit on the positions, at the two levels of the Recovery key**: at most
`1 / 2 ^ 20083`. The first level's is at most `1 / 2 ^ 20084`, since 36 positions are less than
`1 / 2 ^ 11` of `2 ^ 17` and 2,012 samples found nothing new. The second level's is at most
`1 / 2 ^ 20183`. -/
theorem levelsError_le : levelsError policy ≤ 1 / 2 ^ 20083 := by
  obtain ⟨hfirstPositions, hfirstQueries, hsecondPositions, hsecondQueries⟩ := levels_eq
  have hfirst : positionsError (2 ^ 17) 37 Beep.bounds.samples ≤ 1 / 2 ^ 20084 :=
    Limits.positionsError_le (k := 11) (by norm_num) (by norm_num) (by decide)
  have hsecond : positionsError (2 ^ 16) 28 Beep.bounds.samples ≤ 1 / 2 ^ 20084 :=
    (Limits.positionsError_le (k := 11) (j := 20183) (by norm_num) (by norm_num)
      (by decide)).trans (one_div_two_pow_le (by norm_num))
  have hdouble : (1 : ℚ≥0) / 2 ^ 20084 + 1 / 2 ^ 20084 = 1 / 2 ^ 20083 := by
    rw [← two_mul, pow_succ' 2 20083, one_div, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ two_ne_zero, one_mul, one_div]
  rw [levelsError, hfirstPositions, hfirstQueries, hsecondPositions, hsecondQueries]
  exact (add_le_add hfirst hsecond).trans_eq hdouble

/-- **The term of the limits, for a key that passes the check**: at most `1 / 2 ^ 130` for each
query. The limit on a prime gives nearly all of it. -/
theorem limitError_le_of_check {key : Key} (hcheck : hasCounts key = true) :
    limitError key ≤ 1 / 2 ^ 130 := by
  rw [limitError, policy?_of_hasCounts hcheck, Option.map_some, Option.getD_some,
    challengeError_eq]
  calc (1 : ℚ≥0) / 2 ^ 171 + primeError Bitz.primeAttempts + levelsError policy
      ≤ 1 / 2 ^ 132 + 1 / 2 ^ 131 + 1 / 2 ^ 132 :=
        add_le_add (add_le_add (one_div_two_pow_le (by norm_num)) Limits.primeError_le)
          (levelsError_le.trans (one_div_two_pow_le (by norm_num)))
    _ = 1 / 2 ^ 130 := by norm_num

/-- **The level, with the limits**: for a key that passes the check and a budget of at most
`2 ^ bits`, for `bits` up to 119, the formula with eleven pair events and the budget times the
term of the limits are together at most `1 / 2 ^ (119 - bits)`. -/
theorem level_error_bound_with_limits {key : Key} (hcheck : hasCounts key = true)
    {budget bits : ℕ} (hbits : bits ≤ 119) (hbudget : budget ≤ 2 ^ bits) :
    epsilon budget (terms key) (pairs + 3) + (budget : ℚ≥0) * limitError key
      ≤ 1 / 2 ^ (119 - bits) := by
  have hcast : (budget : ℚ≥0) ≤ 2 ^ bits := by exact_mod_cast hbudget
  have hsplit : (2 : ℚ≥0) ^ 119 = 2 ^ bits * 2 ^ (119 - bits) := by
    rw [← pow_add, Nat.add_sub_cancel' hbits]
  have hparts : (263 : ℚ≥0) / 2 ^ 128 + 1 / 2 ^ 130 ≤ 1 / 2 ^ 119 := by
    rw [div_add_div _ _ (by positivity) (by positivity),
      div_le_div_iff₀ (by positivity) (by positivity)]
    norm_num
  rw [terms_eq (ofKey?_eq_of_hasCounts hcheck)]
  calc epsilon budget counts.terms (pairs + 3) + (budget : ℚ≥0) * limitError key
      ≤ budget * (263 / 2 ^ 128) + budget * (1 / 2 ^ 130) :=
        add_le_add
          (epsilon_le_of_pairs (hbudget.trans (Nat.pow_le_pow_right (by decide) hbits))
            (by decide))
          (mul_le_mul_of_nonneg_left (limitError_le_of_check hcheck) zero_le)
    _ ≤ budget * (1 / 2 ^ 119) := by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left hparts zero_le
    _ ≤ 2 ^ bits * (1 / 2 ^ 119) := mul_le_mul_of_nonneg_right hcast zero_le
    _ = 1 / 2 ^ (119 - bits) := by rw [mul_one_div, hsplit, ← div_div, div_self (by positivity)]

/-! ## The verifier -/

/-- **Soundness of Hinoki's verifier for a key with the Recovery key's numbers, with the chance
that a run meets a limit.** With a budget of at most `2 ^ bits`, for `bits` up to 119, the
adversary gets the verifier to accept public inputs for which the statement holds of no message,
*or* the log of the game has a limit met, with probability at most `1 / 2 ^ (119 - bits)`. The
budget counts a query to the transcript three times.

The hypotheses are those of `verify_soundness_prob_le_of_check`, and that the test of primality
takes one candidate in 23 (`hcandidates`), which is not proved. -/
theorem verify_soundness_or_limit_prob_le_of_check {key : Key} {A : Adversary}
    (hcheck : hasCounts key = true) (P : KeyParts key)
    (hdomain : key.header.domain.length < 2 ^ 64)
    (hkey : key.soundnessConditions = true) (hrange : key.relation.inRange = true)
    (htest : Bitz.TakesOnlyPrimes) (hcandidates : Bitz.TakesManyCandidates)
    {q : Blake3Oracle → ℕ} (hq : (game key A).QueryBound q)
    {bits : ℕ} (hbits : bits ≤ 119) (hbudget : (∑ i, q i) + 2 * q .transcript ≤ 2 ^ bits) :
    ((game key A).runRandom []).toOuterMeasure
        {y | (y.1.accepted = true ∧ ¬∃ message, relationOf key P y.1.statement message)
          ∨ LimitMet key y.2}
      ≤ 1 / 2 ^ (119 - bits) := by
  rw [← bound_one_div_two_pow]
  exact (Limits.verify_soundness_or_limit_prob_le P hdomain hkey hrange htest hcandidates
    hq).trans (bound_mono (level_error_bound_with_limits hcheck hbits hbudget))

/-- **Soundness of the verifier within any larger limits, for a key with the Recovery key's
numbers.** Take limits that are at least the model's, and the game in which the verifier within
those limits decides. With a budget of at most `2 ^ bits`, for `bits` up to 119, the adversary
gets that verifier to accept public inputs for which the statement holds of no message with
probability at most `1 / 2 ^ (119 - bits)`. The budget is that of the game with the model's
verifier, and counts a query to the transcript three times.

The hypotheses are those of `verify_soundness_or_limit_prob_le_of_check`, and that the mixer
finds every scale of the key's mask (`hscales`), which is an assumption about BLAKE3 and is not
proved. -/
theorem verifyWithin_soundness_prob_le_of_check {key : Key} {A : Adversary}
    (hcheck : hasCounts key = true) (P : KeyParts key) {limits : SamplingLimits}
    (hle : SamplingLimits.verifier.Within limits)
    (hdomain : key.header.domain.length < 2 ^ 64)
    (hkey : key.soundnessConditions = true) (hrange : key.relation.inRange = true)
    (htest : Bitz.TakesOnlyPrimes) (hcandidates : Bitz.TakesManyCandidates)
    (hscales : key.FindsScales) {q : Blake3Oracle → ℕ} (hq : (game key A).QueryBound q)
    {bits : ℕ} (hbits : bits ≤ 119) (hbudget : (∑ i, q i) + 2 * q .transcript ≤ 2 ^ bits) :
    ((soundnessGame A (key.verifyWithin limits)).runRandom []).toOuterMeasure
        {y | y.1.accepted = true ∧ ¬∃ message, relationOf key P y.1.statement message}
      ≤ 1 / 2 ^ (119 - bits) := by
  rw [← bound_one_div_two_pow]
  exact (Limits.verifyWithin_soundness_prob_le P hle hdomain hkey hrange htest hcandidates
    hscales hq).trans (bound_mono (level_error_bound_with_limits hcheck hbits hbudget))

end PQZcash.Hinoki.Composition.Recovery
