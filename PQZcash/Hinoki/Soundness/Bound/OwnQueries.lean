import PQZcash.Hinoki.Soundness.Bound.Queries
import PQZcash.Hinoki.Soundness.Composition.Verifier.OwnQueries

/-!
# The verifier's own queries at the Recovery key, and the level in the adversary's queries

`Key.ownQueries` (`PQZcash/Hinoki/Soundness/Composition/Verifier/OwnQueries.lean`) counts the
verifier's queries from the key. This file evaluates its sum at the Recovery key's numbers, and
states the last top theorem in the adversary's queries alone.

* `Recovery.boundBits` and `Recovery.hasBoundBits`
  (`PQZcash/Hinoki/Soundness/Bound/KeyNumbers.lean`): the number of bound bits of the Recovery
  key's binary circuit, 16,732, and a function that compares it with a key. The count needs it,
  as the ring switch reads a binding weight for each bound bit, and `hasCounts` does not compare
  it.
* `Recovery.ownQueries` and `Recovery.sum_ownQueries_eq`: a key that passes both comparisons has
  the verifier's own count 37,238 in all: 19,364 queries to the transcript oracle, 16,732 to the
  oracle of the binding weights, 65 for salted leaves and 1,077 for Merkle nodes.
* `Recovery.verifyWithin_soundness_read_prob_le_of_adversary`: the last top theorem
  (`verifyWithin_soundness_read_prob_le_of_queries`), for an adversary within `qA` with
  `(∑ i, qA i) + 37238 ≤ 2 ^ bits`.

## What it rests on

The corollary takes what the theorem it applies takes, with the bound on the game's queries
replaced by the adversary's, and one more comparison of the key, `hasBoundBits`. Like
`hasCounts` it is a program to run on the key, and no theorem for a key that is read. The key
check reports it for the Recovery key (`PQZcash/Hinoki/Fixtures/KeyCheck.lean`).
-/

namespace PQZcash.Hinoki.Composition.Recovery

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Hinoki.OwnQueries

/-- **The verifier's own queries at the Recovery key's numbers**, in all. -/
def ownQueries : ℕ := 37238

/-- What the sixth stage takes from a key has the grid of the key's BitZ layout. -/
theorem bitz?_of_ringSwitchSetup? {key : Key} {setup : RingSwitch.Setup}
    (h : key.ringSwitchSetup? = some setup) :
    ∃ layout, key.bitz? = some layout ∧ setup.grid = layout.grid := by
  unfold Key.ringSwitchSetup? at h
  cases hb : key.bitz? with
  | none => simp [hb] at h
  | some layout =>
    refine ⟨layout, rfl, ?_⟩
    simp only [hb, Option.bind_some] at h
    split at h
    · cases h
      rfl
    · obtain ⟨c, -, hc⟩ := Option.map_eq_some_iff.mp h
      rw [← hc]

/-- The grid of a key's BitZ layout has as many bits as the key says. -/
theorem logBits_of_bitz? {key : Key} {layout : BitzLayout} (h : key.bitz? = some layout) :
    layout.grid.logBits = key.logBits := by
  unfold Key.bitz? at h
  dsimp only at h
  split at h
  · exact of_decide_eq_true (Option.filter_eq_some_iff.mp h).2
  · cases h

/-- **The verifier's own queries at the Recovery key's numbers**: a key that passes the
comparison with the Recovery key's numbers and has its bound bits has the verifier's own count
`ownQueries` in all. -/
theorem sum_ownQueries_eq {key : Key} (hcheck : hasCounts key = true)
    (hbound : hasBoundBits key = true) : ∑ i, key.ownQueries i = ownQueries := by
  unfold hasCounts at hcheck
  unfold hasBoundBits at hbound
  cases hsetup : key.ringSwitchSetup? with
  | none => simp [hsetup] at hcheck
  | some setup =>
    cases hcircuit : setup.circuit with
    | none => simp [hsetup, hcircuit] at hcheck
    | some c =>
      simp only [hsetup, hcircuit, Bool.and_eq_true, beq_iff_eq] at hcheck hbound
      obtain ⟨⟨⟨⟨⟨⟨hequations, hrounds⟩, -⟩, hleft⟩, hfactors⟩, hpolicy⟩, hgrid,
        ⟨hgates, hproducts⟩, -⟩ := hcheck
      obtain ⟨layout, hbitz, hlayout⟩ := bitz?_of_ringSwitchSetup? hsetup
      have hlog := logBits_of_bitz? hbitz
      rw [← hlayout, hgrid] at hlog
      simp only [Key.ownQueries, Key.ownQueriesWithin, pallasReductionQueries,
        Pallas.reduceQueries, bitSumcheckQueries, bitzQueries, hbitz, ringSwitchQueries, hsetup,
        RingSwitch.runQueries, RingSwitch.reduceQueries, hcircuit, openingQueries, hpolicy,
        hequations, hrounds, hleft, hfactors, hgates, hproducts, hbound, ← hlog, ← hlayout,
        hgrid]
      decide +kernel

/-- **Knowledge soundness: verifyWithin_soundness_read_extract_prob_le_of_adversary**, the form of
`verifyWithin_soundness_read_prob_le_of_adversary` with the message given: the extractor's, read
from the log of the game and the proof's bytes (`Beep.Join.messageOfBytes`). The bound and the
hypotheses are those of `verifyWithin_soundness_read_prob_le_of_adversary`. -/
theorem verifyWithin_soundness_read_extract_prob_le_of_adversary {key : Key} {A : Adversary}
    {file : Capture.KeyFile}
    (hread : file.key = .ok key) (hcheck : hasCounts key = true)
    (hbound : hasBoundBits key = true) (P : KeyParts key)
    {limits : SamplingLimits} (hle : SamplingLimits.verifier.Within limits)
    (hslots : key.slotsCounted = true) (htest : Bitz.TakesOnlyPrimes)
    {qA : Blake3Oracle → ℕ} (hA : A.QueryBound qA)
    {bits : ℕ} (hbits : bits ≤ 119) (hqueries : (∑ i, qA i) + ownQueries ≤ 2 ^ bits) :
    ((soundnessGame A (key.verifyWithin limits)).runRandom []).toOuterMeasure
        {y | y.1.accepted = true ∧ key.FindsScalesOf y.1.proof
          ∧ ¬(key.relation.acceptsInstance y.1.statement = true
            ∧ relationOf key P y.1.statement (Beep.Join.messageOfBytes key y.2 y.1.proof))}
      ≤ 1 / 2 ^ (119 - bits) := by
  refine verifyWithin_soundness_read_extract_prob_le_of_queries hread hcheck P hle hslots htest
    (queryBound_game hA) hbits ?_
  rw [Finset.sum_add_distrib, sum_ownQueries_eq hcheck hbound]
  exact hqueries

/-- **Soundness of the verifier within any larger limits, for a key that is read and has the
Recovery key's numbers, in the adversary's queries.** The statement of
`verifyWithin_soundness_read_prob_le_of_queries`, for an adversary that makes at most `qA i`
queries to the oracle `i`, with `(∑ i, qA i) + 37238 ≤ 2 ^ bits`: the game's queries are the
adversary's and at most the verifier's own count (`queryBound_game`), which is 37,238 at a key
with the Recovery key's numbers and bound bits (`sum_ownQueries_eq`). It follows from
`verifyWithin_soundness_read_extract_prob_le_of_adversary`, whose event contains this one. -/
theorem verifyWithin_soundness_read_prob_le_of_adversary {key : Key} {A : Adversary}
    {file : Capture.KeyFile}
    (hread : file.key = .ok key) (hcheck : hasCounts key = true)
    (hbound : hasBoundBits key = true) (P : KeyParts key)
    {limits : SamplingLimits} (hle : SamplingLimits.verifier.Within limits)
    (hslots : key.slotsCounted = true) (htest : Bitz.TakesOnlyPrimes)
    {qA : Blake3Oracle → ℕ} (hA : A.QueryBound qA)
    {bits : ℕ} (hbits : bits ≤ 119) (hqueries : (∑ i, qA i) + ownQueries ≤ 2 ^ bits) :
    ((soundnessGame A (key.verifyWithin limits)).runRandom []).toOuterMeasure
        {y | y.1.accepted = true ∧ key.FindsScalesOf y.1.proof
          ∧ ¬(key.relation.acceptsInstance y.1.statement = true
            ∧ ∃ message, relationOf key P y.1.statement message)}
      ≤ 1 / 2 ^ (119 - bits) :=
  le_trans (PMF.toOuterMeasure_mono _ (by
    rintro _ ⟨⟨h1, h2, h3⟩, -⟩
    refine And.intro h1 (And.intro h2 ?_)
    rintro ⟨hacc, hrel⟩
    exact h3 ⟨hacc, _, hrel⟩))
    (verifyWithin_soundness_read_extract_prob_le_of_adversary hread hcheck hbound P hle hslots
      htest hA hbits hqueries)

/-- **Knowledge soundness of the model's verifier, for a key that is read and has the Recovery
key's numbers, in the adversary's queries.** The statement of
`verify_soundness_or_limit_read_extract_prob_le_of_queries`, for an adversary that makes at most
`qA i` queries to the oracle `i`, with `(∑ i, qA i) + 37238 ≤ 2 ^ bits`: the adversary gets the
verifier to accept public inputs that the key does not take, or that the relation does not hold
of with the message that the extractor reads from the log of the game and the proof's bytes
(`Beep.Join.messageOfBytes`), *or* the log has a limit met, with probability at most
`1 / 2 ^ (119 - bits)`. -/
theorem verify_soundness_or_limit_read_extract_prob_le_of_adversary {key : Key} {A : Adversary}
    {file : Capture.KeyFile}
    (hread : file.key = .ok key) (hcheck : hasCounts key = true)
    (hbound : hasBoundBits key = true) (P : KeyParts key)
    (hslots : key.slotsCounted = true) (htest : Bitz.TakesOnlyPrimes)
    {qA : Blake3Oracle → ℕ} (hA : A.QueryBound qA)
    {bits : ℕ} (hbits : bits ≤ 119) (hqueries : (∑ i, qA i) + ownQueries ≤ 2 ^ bits) :
    ((game key A).runRandom []).toOuterMeasure
        {y | (y.1.accepted = true ∧ ¬(key.relation.acceptsInstance y.1.statement = true
          ∧ relationOf key P y.1.statement (Beep.Join.messageOfBytes key y.2 y.1.proof)))
          ∨ Limits.LimitMet key y.2}
      ≤ 1 / 2 ^ (119 - bits) := by
  refine verify_soundness_or_limit_read_extract_prob_le_of_queries hread hcheck P hslots htest
    (queryBound_game hA) hbits ?_
  rw [Finset.sum_add_distrib, sum_ownQueries_eq hcheck hbound]
  exact hqueries

end PQZcash.Hinoki.Composition.Recovery
