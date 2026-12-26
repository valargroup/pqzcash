import Mathlib.Tactic.NormNum.Basic
import Mathlib.Tactic.Ring
import PQZcash.Hinoki.Soundness.Bound.Opening

/-!
# A concrete bound at the Recovery key's parameters

The composition bounds the verifier's soundness error by a formula
(`PQZcash/Hinoki/Soundness/Composition.lean`): for a budget of the adversary and the verifier
together,

    epsilon budget terms pairs = budget * (sum of the terms) + pairs * C(budget, 2) / 2 ^ 256.

`PQZcash/Hinoki/Soundness/Composition/Verifier/Terms.lean` gives the terms and the pair events
of Hinoki's verifier as a function of a key. This file evaluates the formula at the numbers of
the Recovery key, `Recovery.counts`.

## What the level is a bound on

The formula charges every unit of the budget with the sum of all the terms. At the Recovery
key's counts the 474 terms sum to at most `1 / 2 ^ 119`, and to more than `1 / 2 ^ 120`
(`Recovery.sum_error_le`, `Recovery.lt_sum_error`). So 119 is the level of the formula's error
for one unit of the budget, and not a choice. It is not the verifier's error: that depends on
the budget.

The budget is not the number of queries. The verifier's budget counts a query to the transcript
oracle three times: it is `(∑ i, q i) + 2 * q .transcript` for `q i` queries to the oracle `i`,
so at most three times the number of the queries. That costs one bit: the level for a query is
118.

* `Recovery.query_error_bound_of_pairs`: for every budget up to `2 ^ 119`, the formula is at
  most `budget / 2 ^ 119`, with any number of pair events up to `2 ^ 10` included.
* `Recovery.level_error_bound_of_pairs`: so with a budget of at most `2 ^ q`, for `q` up to 119,
  the formula is at most `1 / 2 ^ (119 - q)`. It is at most `1 / 2 ^ 55` with a budget of
  `2 ^ 64`, and `1 / 2 ^ 39` with a budget of `2 ^ 80`.
* `Recovery.queries_error_bound_of_pairs`: with a budget of at most three times `2 ^ q`, for `q`
  up to 118, the formula is at most `1 / 2 ^ (118 - q)`. That is the level for `2 ^ q` queries:
  at most `1 / 2 ^ 54` with `2 ^ 64` queries, and `1 / 2 ^ 38` with `2 ^ 80`.
* `Recovery.lt_epsilon`: at a budget of exactly `2 ^ q`, for `q` up to 120, the formula is more
  than `1 / 2 ^ (120 - q)`, whatever the number of pair events.
* `Recovery.terms_eq`: the terms are these for every key whose counts are these,
  `Counts.ofKey? key = some Recovery.counts`. A key has them if it passes `Recovery.hasCounts`
  (`PQZcash/Hinoki/Soundness/Bound/KeyNumbers.lean`): the comparison with the Recovery key's
  numbers that the key check runs on the key.
* `Recovery.verify_soundness_prob_le_of_check`
  (`PQZcash/Hinoki/Soundness/Bound/Verifier.lean`) is the bound as a probability for Hinoki's
  verifier, with a budget of at most `2 ^ bits`: at most `1 / 2 ^ (119 - bits)`.
  `Recovery.verify_soundness_prob_le_of_queries` is the bound for the number of queries: with at
  most `2 ^ bits` queries in all, for `bits` up to 118, the chance is at most
  `1 / 2 ^ (118 - bits)`.

## Where the level comes from

`PQZcash/Hinoki/Soundness/Bound/Recovery.lean` has the counts and the sum stage by stage, and
`PQZcash/Hinoki/Soundness/Bound/Opening.lean` the rounds of the opening and the list bounds of
the Johnson analysis in them. In units of `1 / 2 ^ 128`, the sum is about 261.4: 154 of the
fifth stage, 69 of the fourth, 13.1 of the binary circuit, 11.5 of the ring switch and 13.8 of
the opening. The third stage's challenges are of the Pallas base field and add `1 / 2 ^ 118` of
a unit at most.

The largest single term is `1 / 2 ^ 127`, of a round of the fp64 bit sumcheck. The sum is
between 130 and 131 times that (`Recovery.sum_error_between_largest`), so the sum over the 474
terms costs 7 bits. The sum is 2 percent above `1 / 2 ^ 120`, which is why the whole level is
119 and not 120. With a budget of `2 ^ 64` the largest term alone would give `1 / 2 ^ 63`, and
the formula gives between `1 / 2 ^ 56` and `1 / 2 ^ 55`.

## What the bound is, and what it assumes

The bound is the value of the formula. That the verifier's soundness error is at most the
formula is the composition's theorem for the verifier, `verify_soundness_tied_prob_le`
(`PQZcash/Hinoki/Soundness/Composition/Verifier/Tied.lean`), from the hypotheses that it
names, none of them about a challenge. `Recovery.verify_soundness_prob_le_of_check` puts it
together with the level.

The terms are what the lemmas of the stages bound. For the opening's rounds, the sets are no
larger than `Beep.Round.setSize`, which is proved for every policy of a key
(`Beep.Analysis.roundByRound_of_policy?`).

## What the terms leave out

* `pairs` counts 8 pair events. The ties of the fifth stage, of the sixth and of the opening
  add one each. Up to `2 ^ 10` of them cost less than one term
  (`Recovery.query_error_bound_of_pairs`).
* The terms of the third and of the fourth stage count no proof of work, though the verifier
  asks for 10 bits in front of each round of the fp64 bit sumcheck
  (`Transcript.checkCircuitWork`). `Recovery.sum_error_withWork_lt`: with those bits the sum
  would be less than `1 / 2 ^ 120`, and the level 120.

## What is proved, and what is not

The inequalities above, which are about rational numbers, and that a key which passes
`Recovery.hasCounts` has the counts. That the Recovery key passes is a run of a program and not
a theorem: the key is too large to commit, and the key check
(`PQZcash/Hinoki/Fixtures/KeyCheck.lean`) runs the comparison on it. `Key.testRecoveryKey` has
no counts, as the bytes of its binary circuit are empty. Nothing in this file is a probability.
-/

namespace PQZcash.Hinoki.Composition

open scoped ENNReal NNRat

/-- The rational bound `1 / 2 ^ n`, as a probability, is `1 / 2 ^ n`. -/
theorem bound_one_div_two_pow (n : ℕ) : bound (1 / 2 ^ n) = 1 / 2 ^ n := by
  have h := bound_div_natCast 1 (b := 2 ^ n) (by positivity)
  simpa using h

namespace Recovery

/-! ## The formula at the counts -/

/-- **The error for a unit of the budget, with any pair events up to `2 ^ 10`**: for every
budget up to `2 ^ 119`, the formula is at most `budget / 2 ^ 119`, the pair events included.
The ties of the stages add events to the 8 of `pairs`, which is why the number is free. -/
theorem query_error_bound_of_pairs {budget n : ℕ} (hbudget : budget ≤ 2 ^ 119)
    (hn : n ≤ 2 ^ 10) : epsilon budget counts.terms n ≤ budget / 2 ^ 119 := by
  -- The terms: less than `262 / 2 ^ 128` for each unit of the budget.
  have hterms : (budget : ℚ≥0) * (counts.terms.map Term.error).sum ≤ budget * (262 / 2 ^ 128) :=
    mul_le_mul_of_nonneg_left sum_error_between.2.le zero_le
  -- The pair events: `1 / 2 ^ 128` at most for each unit of the budget.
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
    _ ≤ budget * (1 / 2 ^ 119) :=
        mul_le_mul_of_nonneg_left (div_two_pow_add_le (j := 9) 119 (by norm_num)) zero_le
    _ = budget / 2 ^ 119 := (div_eq_mul_one_div _ _).symm

/-- **The level at the Recovery key's counts, with any pair events up to `2 ^ 10`**: with a
budget of at most `2 ^ q`, for `q` up to 119, the formula is at most `1 / 2 ^ (119 - q)`, the
pair events included. -/
theorem level_error_bound_of_pairs {budget q n : ℕ} (hq : q ≤ 119) (hbudget : budget ≤ 2 ^ q)
    (hn : n ≤ 2 ^ 10) : epsilon budget counts.terms n ≤ 1 / 2 ^ (119 - q) := by
  have hcast : (budget : ℚ≥0) ≤ 2 ^ q := by exact_mod_cast hbudget
  have hsplit : (2 : ℚ≥0) ^ 119 = 2 ^ q * 2 ^ (119 - q) := by
    rw [← pow_add, Nat.add_sub_cancel' hq]
  calc epsilon budget counts.terms n
      ≤ budget / 2 ^ 119 :=
        query_error_bound_of_pairs (hbudget.trans (Nat.pow_le_pow_right (by decide) hq)) hn
    _ ≤ 2 ^ q / 2 ^ 119 := div_le_div_of_nonneg_right hcast zero_le
    _ = 1 / 2 ^ (119 - q) := by rw [hsplit, ← div_div, div_self (by positivity)]

/-- **The level in queries, with any pair events up to `2 ^ 10`**: for a budget of at most three
times `2 ^ q`, for `q` up to 118, the formula is at most `1 / 2 ^ (118 - q)`. The verifier's
budget counts a query to the transcript three times, so it is at most three times the number of
the queries, and this is the level for that number. -/
theorem queries_error_bound_of_pairs {budget q n : ℕ} (hq : q ≤ 118)
    (hbudget : budget ≤ 3 * 2 ^ q) (hn : n ≤ 2 ^ 10) :
    epsilon budget counts.terms n ≤ 1 / 2 ^ (118 - q) := by
  have hmax : budget ≤ 2 ^ 120 :=
    hbudget.trans ((Nat.mul_le_mul (by decide : 3 ≤ 4)
      (Nat.pow_le_pow_right (by decide) hq)).trans (by norm_num))
  have hcast : (budget : ℚ≥0) ≤ 3 * 2 ^ q := by exact_mod_cast hbudget
  have hsplit : (2 : ℚ≥0) ^ 118 = 2 ^ q * 2 ^ (118 - q) := by
    rw [← pow_add, Nat.add_sub_cancel' hq]
  -- The terms: less than `262 / 2 ^ 128` for each unit of the budget.
  have hterms : (budget : ℚ≥0) * (counts.terms.map Term.error).sum ≤ budget * (262 / 2 ^ 128) :=
    mul_le_mul_of_nonneg_left sum_error_between.2.le zero_le
  -- The pair events: `2 / 2 ^ 128` at most for each unit of the budget.
  have hpairs : (n : ℚ≥0) * pairError budget ≤ budget * (2 / 2 ^ 128) := by
    calc (n : ℚ≥0) * pairError budget
        ≤ 2 ^ 10 * ((budget : ℚ≥0) * (2 ^ 120 : ℕ) / (2 * 2 ^ 256)) :=
          mul_le_mul (by exact_mod_cast hn) (pairError_le hmax) zero_le zero_le
      _ = budget * (2 ^ 10 * 2 ^ 120 / (2 * 2 ^ 256)) := by push_cast; ring
      _ ≤ budget * (2 / 2 ^ 128) := by
          refine mul_le_mul_of_nonneg_left ?_ zero_le
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          norm_num
  calc epsilon budget counts.terms n
      ≤ budget * (262 / 2 ^ 128) + budget * (2 / 2 ^ 128) := add_le_add hterms hpairs
    _ = budget * (264 / 2 ^ 128) := by rw [← mul_add, ← add_div]; norm_num
    _ ≤ 3 * 2 ^ q * (264 / 2 ^ 128) := mul_le_mul_of_nonneg_right hcast zero_le
    _ = 2 ^ q * (792 / 2 ^ 128) := by ring
    _ ≤ 2 ^ q * (1 / 2 ^ 118) :=
        mul_le_mul_of_nonneg_left (div_two_pow_add_le (j := 10) 118 (by norm_num)) zero_le
    _ = 1 / 2 ^ (118 - q) := by
        rw [mul_one_div, hsplit, ← div_div, div_self (by positivity)]

/-- **The level is the formula's**: at a budget of exactly `2 ^ q`, for `q` up to 120, the
formula is more than `1 / 2 ^ (120 - q)`, whatever the number of pair events. -/
theorem lt_epsilon {q : ℕ} (hq : q ≤ 120) (n : ℕ) :
    1 / 2 ^ (120 - q) < epsilon (2 ^ q) counts.terms n := by
  have hsplit : (2 : ℚ≥0) ^ 120 = 2 ^ q * 2 ^ (120 - q) := by
    rw [← pow_add, Nat.add_sub_cancel' hq]
  calc (1 : ℚ≥0) / 2 ^ (120 - q) = 2 ^ q * (1 / 2 ^ 120) := by
        rw [mul_one_div, hsplit, ← div_div, div_self (by positivity)]
    _ < 2 ^ q * (counts.terms.map Term.error).sum :=
        mul_lt_mul_of_pos_left lt_sum_error (by positivity)
    _ ≤ epsilon (2 ^ q) counts.terms n := by
        rw [epsilon, Nat.cast_pow, Nat.cast_ofNat]
        exact le_self_add

/-! ## The sum against the largest term -/

/-- **The sum is between 130 and 131 times the largest term**, which is `1 / 2 ^ 127`
(`error_le_of_mem`, `largest_mem`). -/
theorem sum_error_between_largest :
    130 * (1 / 2 ^ 127) < (counts.terms.map Term.error).sum
      ∧ (counts.terms.map Term.error).sum < 131 * (1 / 2 ^ 127) := by
  have hlow : (130 : ℚ≥0) * (1 / 2 ^ 127) ≤ 261 / 2 ^ 128 := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    norm_num
  have hhigh : (262 : ℚ≥0) / 2 ^ 128 = 131 * (1 / 2 ^ 127) := by
    rw [mul_one_div, div_eq_div_iff (by positivity) (by positivity)]
    norm_num
  exact ⟨hlow.trans_lt sum_error_between.1, hhigh ▸ sum_error_between.2⟩

/-! ## The proofs of work that the terms do not count -/

/-- The classes of the Recovery key's counts, with the 10 bits of work that the verifier asks for
in front of each round of the fp64 bit sumcheck (`Transcript.checkCircuitWork`). The terms of
`counts` have these rounds with no work. -/
def classesWithWork : List Class :=
  counts.pallas ++ [⟨25, Term.bytes16 1⟩, ⟨counts.grid.logBits, Term.bytes16 2 10⟩] ++ counts.bitz
    ++ counts.binaryClasses ++ counts.ringSwitch ++ counts.opening

/-- **With the work of the fourth stage's rounds, the level would be 120**: the errors of the
terms would sum to less than `218 / 2 ^ 128`, so to less than `1 / 2 ^ 120`. That a proof of
work of this kind multiplies with the challenge behind it is not proved. -/
theorem sum_error_withWork_lt : Class.sumError classesWithWork < 1 / 2 ^ 120 := by
  have h : Class.Proper classesWithWork
      ∧ (Class.quotient classesWithWork).1 * 2 ^ 128
        < 218 * (Class.quotient classesWithWork).2 := by
    decide +kernel
  exact (Class.sumError_lt (classes := classesWithWork) (a := 218) (k := 128) h.1 h.2).trans_le
    (div_two_pow_add_le (j := 8) 120 (by norm_num))

/-! ## For every key with these counts -/

/-- A key with the counts of the Recovery key has the terms of those counts. -/
theorem terms_eq {key : Key} (hcounts : Counts.ofKey? key = some counts) :
    terms key = counts.terms := by
  rw [terms, hcounts]
  rfl

end Recovery

end PQZcash.Hinoki.Composition
