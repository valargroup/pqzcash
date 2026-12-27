import PQZcash.Hinoki.Bitz.Primality

/-!
# The BitZ reduction: how many candidates its test of primality takes

A candidate for a prime of the reduction is 8 sampled bytes with the top and the bottom bit
set: an odd integer from `2 ^ 63` up to `2 ^ 64`, of which there are `2 ^ 62`. The reduction
samples candidates until the test of primality takes one (`Bitz.prime`), so how often it
samples depends on how many candidates the test takes.

`TakesManyCandidates` names that the test takes one candidate in 23 at least. It is not proved
here. It holds if that many of the candidates are prime (`takesManyCandidates_of_primes`),
because the test takes every prime below `2 ^ 64` (`isPrime_of_prime`), and that is a count of
primes: there are 216,289,611,853,439,384 primes below `2 ^ 63` and 425,656,284,035,217,743
below `2 ^ 64` (the entries 63 and 64 of the b-file of [OEIS A007053](https://oeis.org/A007053),
"Number of primes <= 2^n", as read on 2026-12-27), so 209,366,672,181,778,359 between them,
which is more than `2 ^ 62 / 23 = 200,507,851,336,610,549`. Nothing of that count is reproduced
here.
-/

namespace PQZcash.Hinoki.Bitz

/-- **That the test takes one candidate in 23 at least**, of the `2 ^ 62` odd integers from
`2 ^ 63` up to `2 ^ 64`. It is not proved here: it follows from the number of primes between
`2 ^ 63` and `2 ^ 64` (`takesManyCandidates_of_primes`), which is 209,366,672,181,778,359 by
the entries 63 and 64 of [OEIS A007053](https://oeis.org/A007053), and that count is not
reproduced. What rests on it takes it as a hypothesis. -/
def TakesManyCandidates : Prop :=
  2 ^ 62 / 23
    ≤ ((Finset.Ico (2 ^ 63) (2 ^ 64)).filter fun c => c % 2 = 1 ∧ isPrime c = true).card

/-- **The test takes many candidates if many of them are prime**: one integer in 23 of the
`2 ^ 62` odd ones from `2 ^ 63` up to `2 ^ 64`, counted as primes from `2 ^ 63` up to
`2 ^ 64`. The test takes every prime below `2 ^ 64`, and such a prime is odd. -/
theorem takesManyCandidates_of_primes
    (h : 2 ^ 62 / 23 ≤ ((Finset.Ico (2 ^ 63) (2 ^ 64)).filter Nat.Prime).card) :
    TakesManyCandidates := by
  refine h.trans (Finset.card_le_card fun n hn => ?_)
  rw [Finset.mem_filter, Finset.mem_Ico] at hn ⊢
  obtain ⟨⟨hlow, hhigh⟩, hprime⟩ := hn
  refine ⟨⟨hlow, hhigh⟩, ?_, isPrime_of_prime hprime hhigh⟩
  rcases hprime.eq_two_or_odd with htwo | hodd
  · rw [htwo] at hlow
    exact absurd hlow (by norm_num)
  · exact hodd

end PQZcash.Hinoki.Bitz
