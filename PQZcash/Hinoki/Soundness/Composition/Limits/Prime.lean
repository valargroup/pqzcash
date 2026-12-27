import PQZcash.Hinoki.Bitz.Candidates
import PQZcash.Hinoki.Soundness.Composition.Limits.Challenge
import PQZcash.Hinoki.Soundness.Composition.Verifier.Bitz.PrimesTie

/-!
# The limit on the candidates of a prime of the BitZ reduction

A prime of the BitZ reduction is the first sampled candidate that the test of primality takes
and that is none of the primes before it. The model refuses after `Bitz.primeAttempts`
candidates in a row that will not do (`Bitz.prime`). The Rust samples until one will
(`sample` in `prime_fingerprints.rs`).

* `lastAbsorbed t` is the integers that the last two absorbed messages of a transcript spell.
  A prime that is taken is absorbed, and the reduction samples three, so the primes before a
  candidate are among them.
* `notNewPrime` says of 8 sampled bytes that their candidate is one of `lastAbsorbed`, or is
  not taken by the test. `uniform_notNewPrime_le`: if the test takes one candidate in 23
  (`Bitz.TakesManyCandidates`), a uniform answer gives such bytes with probability at most
  `primeMiss`, which is `22 / 23` and two candidates of the `2 ^ 62` more.
* `PrimeLimit n log`: the log has `n` candidates in a row, from a valid state that starts a
  run, none of which will do (`UnusableRun`).
* `primeLimit_prob_le`: a computation ends with such a log with probability at most
  `primeError n = primeMiss ^ n` for each of its queries. For the verifier's 2,048 candidates
  that is less than `1 / 2 ^ 131` (`primeError_le`).

## What is proved, and what is not

Proved: the bound, for every computation with a budget, from `Bitz.TakesManyCandidates`, which
is a hypothesis: `PQZcash/Hinoki/Bitz/Candidates.lean` says what it rests on. That a run of the
verifier which larger limits decide otherwise leaves such a log is proved in
`PQZcash/Hinoki/Soundness/Composition/Limits/Soundness.lean`.
-/

namespace PQZcash.Hinoki.Composition.Limits

open CompPoly CompPoly.Bytes CompPoly.DelimitedCodec
open PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open BitzTie (candidateOfBlock candidateFin candidateOfBlock_lt uniform_candidate_le ncard_fin_le)
open scoped ENNReal NNRat

/-! ## The primes before a candidate -/

/-- The integer that an absorbed message spells, and nothing for a sample. -/
def absorbedValue : Transcript.Entry → Option ℕ
  | .absorbed message => some (ofListLE message)
  | .sampled _ => none

/-- **The integers that the last two absorbed messages of a transcript spell**, the last one
first. A prime that the reduction takes is absorbed, so these hold the primes before a
candidate of the second or the third prime. -/
def lastAbsorbed (t : Transcript) : List ℕ :=
  ((t.history.filterMap absorbedValue).reverse).take 2

/-- There are two of them at most. -/
theorem length_lastAbsorbed_le (t : Transcript) : (lastAbsorbed t).length ≤ 2 := by
  unfold lastAbsorbed
  rw [List.length_take]
  exact Nat.min_le_left _ _

/-- A sample leaves them as they are. -/
theorem lastAbsorbed_withSampled (t : Transcript) (output : List UInt8) :
    lastAbsorbed (withSampled t output) = lastAbsorbed t := by
  have h : (withSampled t output).history.filterMap absorbedValue
      = t.history.filterMap absorbedValue := by
    change (t.history ++ [Transcript.Entry.sampled output]).filterMap absorbedValue = _
    rw [List.filterMap_append]
    exact List.append_nil _
  unfold lastAbsorbed
  rw [h]

/-- An absorbed message puts its integer first, and keeps the one that was first. -/
theorem lastAbsorbed_absorb (t : Transcript) (message : List UInt8) :
    lastAbsorbed (t.absorb message) = ofListLE message :: (lastAbsorbed t).take 1 := by
  have h : (t.absorb message).history.filterMap absorbedValue
      = t.history.filterMap absorbedValue ++ [ofListLE message] := by
    change (t.history ++ [Transcript.Entry.absorbed message]).filterMap absorbedValue = _
    rw [List.filterMap_append]
    rfl
  unfold lastAbsorbed
  rw [h, List.reverse_append, List.reverse_singleton, List.singleton_append, List.take_succ_cons,
    List.take_take]
  rfl

/-! ## A candidate that will not do -/

/-- **Whether a candidate will not do**: the candidate of 8 sampled bytes is one of the last
two integers that the transcript absorbed, or the test of primality does not take it. -/
def notNewPrime (t : Transcript) (output : List UInt8) : Bool :=
  (lastAbsorbed t).contains (Bitz.candidateOf output) || !Bitz.isPrime (Bitz.candidateOf output)

/-- A candidate is at least `2 ^ 63`, and odd. -/
theorem candidateOf_form (bytes : List UInt8) :
    2 ^ 63 ≤ Bitz.candidateOf bytes ∧ Bitz.candidateOf bytes % 2 = 1 := by
  unfold Bitz.candidateOf
  refine ⟨(Nat.right_le_or).trans Nat.left_le_or, ?_⟩
  rw [Nat.or_mod_two_eq_one]
  exact Or.inr rfl

/-- There are `2 ^ 62` odd integers from `2 ^ 63` up to `2 ^ 64`. -/
theorem card_candidates :
    ((Finset.Ico (2 ^ 63) (2 ^ 64)).filter fun c => c % 2 = 1).card = 2 ^ 62 := by
  have himage : (Finset.Ico (2 ^ 63) (2 ^ 64)).filter (fun c => c % 2 = 1)
      = (Finset.range (2 ^ 62)).image fun k => 2 ^ 63 + 2 * k + 1 := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨hlow, hhigh⟩, hodd⟩
      exact ⟨(c - 2 ^ 63) / 2, by omega, by omega⟩
    · rintro ⟨k, hk, rfl⟩
      omega
  rw [himage, Finset.card_image_of_injective _ fun a b h => by simpa using h, Finset.card_range]

/-- **The candidates that will not do are few**, if the test takes one candidate in 23: all
`2 ^ 62` but one in 23, and two more for the integers that the transcript absorbed last. -/
theorem card_notNew_le (h : Bitz.TakesManyCandidates) (last : List ℕ) (hlast : last.length ≤ 2) :
    ((Finset.Ico (2 ^ 63) (2 ^ 64)).filter fun c =>
        c % 2 = 1 ∧ (last.contains c || !Bitz.isPrime c) = true).card
      ≤ 2 ^ 62 - (2 ^ 62 / 23 - 2) := by
  -- The candidates that the test takes and that are not among the last.
  have hgood : 2 ^ 62 / 23 - 2
      ≤ (((Finset.Ico (2 ^ 63) (2 ^ 64)).filter fun c => c % 2 = 1 ∧ Bitz.isPrime c = true)
        \ last.toFinset).card :=
    (tsub_le_tsub h ((List.toFinset_card_le last).trans hlast)).trans
      (Finset.le_card_sdiff _ _)
  have hdisjoint : Disjoint
      ((Finset.Ico (2 ^ 63) (2 ^ 64)).filter fun c =>
        c % 2 = 1 ∧ (last.contains c || !Bitz.isPrime c) = true)
      (((Finset.Ico (2 ^ 63) (2 ^ 64)).filter fun c => c % 2 = 1 ∧ Bitz.isPrime c = true)
        \ last.toFinset) := by
    rw [Finset.disjoint_left]
    intro c hc hc'
    simp only [Finset.mem_filter, Finset.mem_sdiff, List.mem_toFinset, Bool.or_eq_true,
      List.contains_iff_mem, Bool.not_eq_true'] at hc hc'
    rcases hc.2.2 with hmem | hnot
    · exact hc'.2 hmem
    · rw [hc'.1.2.2] at hnot
      exact absurd hnot (by decide)
  have hunion := Finset.card_union_of_disjoint hdisjoint
  have hsubset : ((Finset.Ico (2 ^ 63) (2 ^ 64)).filter fun c =>
        c % 2 = 1 ∧ (last.contains c || !Bitz.isPrime c) = true)
      ∪ (((Finset.Ico (2 ^ 63) (2 ^ 64)).filter fun c => c % 2 = 1 ∧ Bitz.isPrime c = true)
        \ last.toFinset)
      ⊆ (Finset.Ico (2 ^ 63) (2 ^ 64)).filter fun c => c % 2 = 1 := by
    intro c hc
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff] at hc ⊢
    rcases hc with hc | hc
    · exact ⟨hc.1, hc.2.1⟩
    · exact ⟨hc.1.1, hc.1.2.1⟩
  have hcard := Finset.card_le_card hsubset
  rw [hunion, card_candidates] at hcard
  omega

/-- The chance of one candidate that will not do, if the test takes one candidate in 23: all
but one in 23 of the `2 ^ 62` candidates, and two more. -/
def primeMiss : ℚ≥0 := ((2 ^ 62 - (2 ^ 62 / 23 - 2) : ℕ) : ℚ≥0) / ((2 ^ 62 : ℕ) : ℚ≥0)

/-- **The chance of a candidate that will not do.** If the test takes one candidate in 23, a
uniform answer gives 8 bytes whose candidate will not do with probability at most
`primeMiss`, at every state. -/
theorem uniform_notNewPrime_le (h : Bitz.TakesManyCandidates) (t : Transcript) :
    (uniform Block).toOuterMeasure
        {block | notNewPrime t (firstBytes 8 (by decide) block).toList = true}
      ≤ bound primeMiss := by
  -- The candidates that will not do, as a finite set of integers.
  have hfinite : (↑((Finset.Ico (2 ^ 63) (2 ^ 64)).filter fun c =>
      c % 2 = 1 ∧ ((lastAbsorbed t).contains c || !Bitz.isPrime c) = true) : Set ℕ).Finite :=
    Finset.finite_toSet _
  have hcard := (ncard_fin_le hfinite).trans_eq (Set.ncard_coe_finset _)
  have hle := uniform_candidate_le
    (hcard.trans (card_notNew_le h (lastAbsorbed t) (length_lastAbsorbed_le t)))
  rw [primeMiss, bound_div_natCast _ (by norm_num : (2 ^ 62 : ℕ) ≠ 0)]
  refine (MeasureTheory.measure_mono fun block hblock => ?_).trans hle
  have hform := candidateOf_form (firstBytes 8 (by decide) block).toList
  simp only [Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_Ico]
  exact ⟨⟨hform.1, candidateOfBlock_lt block⟩, hform.2, hblock⟩

/-! ## The limit -/

/-- **The term of the limit on the candidates of a prime**, for `n` candidates: the chance that
`n` uniform answers in a row give no candidate that will do, `primeMiss ^ n` at most. -/
def primeError (n : ℕ) : ℚ≥0 := primeMiss ^ n

/-- **The term at the verifier's limit**: 2,048 candidates in a row will not do with a chance
below `1 / 2 ^ 131`. -/
theorem primeError_le : primeError Bitz.primeAttempts ≤ 1 / 2 ^ 131 := by
  have hpow : (2 ^ 62 - (2 ^ 62 / 23 - 2)) ^ 2048 * 2 ^ 131 ≤ (2 ^ 62) ^ 2048 := by
    decide +kernel
  have hcast : (((2 ^ 62 - (2 ^ 62 / 23 - 2) : ℕ) : ℚ≥0)) ^ 2048 * 2 ^ 131
      ≤ ((2 ^ 62 : ℕ) : ℚ≥0) ^ 2048 := by exact_mod_cast hpow
  rw [primeError, primeMiss, Bitz.primeAttempts, div_pow, div_le_div_iff₀ (by positivity)
    (by positivity), one_mul]
  exact hcast

/-- **A prime met its limit, in a log**: the log has `n` candidates in a row, from a valid
state that starts a run, none of which will do. -/
def PrimeLimit (n : ℕ) : blake3.Log → Prop :=
  UnusableRun notNewPrime 8 (by decide) n

/-- **The chance that a prime meets its limit.** If the test takes one candidate in 23, a
computation with `q i` queries to each oracle `i` ends with `n` candidates in a row that will
not do in its log with probability at most the number of its queries times `primeError n`. -/
theorem primeLimit_prob_le {α : Type} (h : Bitz.TakesManyCandidates) (n : ℕ) {A : Blake3Comp α}
    {q : Blake3Oracle → ℕ} (hq : A.QueryBound q) :
    (A.runRandom []).toOuterMeasure {y | PrimeLimit n y.2}
      ≤ bound ((∑ i, q i : ℕ) * primeError n) := by
  refine (unusableRun_prob_le (by decide) (uniform_notNewPrime_le h) n hq).trans_eq ?_
  rw [bound_mul, bound_natCast, primeError, bound_pow]

end PQZcash.Hinoki.Composition.Limits
