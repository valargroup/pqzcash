import PQZcash.Hinoki.Soundness.Composition.Verifier
import PQZcash.Hinoki.Soundness.Composition.Verifier.Opening
import PQZcash.Hinoki.Soundness.Composition.Verifier.Point

/-!
# The ties of the opening, as the verifier's theorem takes them

The composition's theorem for `Key.verify` takes the ties of each stage as a `StageTies`
(`PQZcash/Hinoki/Soundness/Composition/Verifier.lean`). This file builds the opening's,
`StageTies key A P.counts.opening (openingWrongOf key A)`, from the opening's lemma for the log
of a run (`opening_or_bad`), under the hypotheses that are named below.

## What is built

`openingTies` has one class for each round of `Beep.rounds`, in order, with the round's term
(`terms_opening`):

* for the binding points, `bindingWay`;
* for a round that has a tie (`HasTie`), `tiedWay`: the first batch, the challenge and the
  batch of each fold of each level, the points that bind the second level, and the batch
  between the levels;
* for the points of a fold and the positions of a level's queries, the class that `UntiedTies`
  gives.

It adds two events of two queries to the eight of `pairEvents`: a Merkle hash that is the
proof's root at the head of an earlier query of the opening's transcripts, and a Merkle hash
that is the opening's second root.

## What it takes

* `Beep.RoundByRound` of the key's policy.
* A proof of work of 64 bits at most for every round, and one point that binds the second
  level: two conditions on the policy's numbers, which the kernel checks at the policies of
  the Rust's tests.
* `Reads`, for every round: the transcript at a round's station fixes what the exchange read
  before.
* `SecondRootAt`: the number of bytes of the opening's messages before its second root.
* `PointsFirst`, for the log of the game that asks for the binding points first and every
  claim. That game asks for the points before a sample. A block behind a proof of work may be
  first touched by its work, when the log has the digest of the transcript, so the hypothesis
  also asks for the points before the query of a digest, which that game does not ask.
* `UntiedTies`: for the points of a fold and the positions of a level's queries, a class with
  the round's term, the bound on its chance, and the tie. No such class is built here.

## What is proved, and what is not

Proved: the structure, from these hypotheses. None of the hypotheses is proved here.
-/

namespace PQZcash.Hinoki.Composition.Opening

open CompPoly PQZcash.Fields BF128Ghash
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open RingSwitch (PackedClaim)
open Beep (Policy Round Messages RoundByRound rounds committedWord)
open Beep.Join (setsOf extendedOf)

/-- The terms of the opening's classes are the terms of its rounds, in order. -/
theorem terms_opening (c : Counts) :
    Class.terms c.opening = (rounds c.policy).map (roundTerm c.policy) := by
  unfold Counts.opening Class.terms
  induction rounds c.policy with
  | nil => rfl
  | cons round rest ih =>
    rw [List.map_cons, List.flatMap_cons, ih]
    rfl

/-- **The ties that the opening has not**, for a key, an adversary and a policy with the
hypothesis of the opening: for the points of a fold and for the positions of a level's
queries, a class with the round's term, the bound on its chance in the game that asks for the
binding points first, and the tie. The tie says that such a challenge in its set, for the words
that the log of that game gives the two roots, makes the log bad in the class of such a round,
or is an event of two queries. -/
structure UntiedTies (key : Key) (A : Adversary) (p : Policy) (hyp : RoundByRound p)
    (offset : ℕ) where
  /-- The class of a round. Only those of the rounds with no tie are used. -/
  way : Round → Way
  /-- The class has the round's term. -/
  term_eq : ∀ round, (way round).term = roundTerm p round
  /-- The chance of the class is at most the number of queries times its term. -/
  le : ∀ round, ∀ {q : Blake3Oracle → ℕ}, (pointsFirst key A).QueryBound q →
    ((pointsFirst key A).runRandom []).toOuterMeasure {y | (way round).Bad y.2}
      ≤ bound ((∑ i, q i : ℕ) * (way round).term.error)
  /-- A challenge with no tie in its set makes the run go wrong. -/
  bad : ∀ (O : blake3.Tables) (s : Stages), s.Run O key (A.runTables O).1 (A.runTables O).2 →
    Untied (setsOf hyp
        (committedWord (logOf key A O) s.switched.packed.root (Beep.Johnson.firstCode p))
        s.switched.packed.root s.switched.packed.bindingValues s.switched.packed.target
        (extendedOf p s.switched.packed) s.opened.binding.points)
      (committedWord (logOf key A O) s.opened.messages.folded.root (Beep.Johnson.secondCode p))
      s.opened.messages →
    (∃ round ∈ rounds p, round ≠ .binding ∧ ¬HasTie round ∧ (way round).Bad (logOf key A O))
      ∨ PairBad offset (logOf key A O)

open Classical in
/-- **The class of a round of the opening**: that of the binding points, that of a round with
a tie, or the one that is given for a round with none. -/
noncomputable def wayOf {p : Policy} (hyp : RoundByRound p)
    (parse : Round → List Transcript.Entry → Messages) (untied : Round → Way) (round : Round) :
    Way :=
  if round = .binding then bindingWay p (Reading.ofLog p)
  else if HasTie round then tiedWay hyp (Reading.ofLog p) parse round
  else untied round

/-- **The ties of the opening**, for a key's parts and an adversary, from the hypotheses of the
module's head: a class with its term for each round, the two events of the opening's roots,
and, for the stages of an accepted run, that the packed claim holds of the committed message
of the run or the log of the game that asks for the binding points first went wrong. -/
noncomputable def openingTies {key : Key} {A : Adversary} (P : KeyParts key)
    (hyp : RoundByRound P.policy)
    (hbits : ∀ round ∈ rounds P.policy, round.work P.policy ≤ 64)
    (hpin : 0 < Round.length P.policy .pin)
    {parse : Round → List Transcript.Entry → Messages}
    (hreads : ∀ round, Reads P.policy round (parse round)) {offset : ℕ}
    (hoffset : SecondRootAt P.policy offset)
    (hfirst : ∀ O claim, PointsFirst O P.policy claim (logOf key A O))
    (untied : UntiedTies key A P.policy hyp offset) :
    StageTies key A P.counts.opening (openingWrongOf key A) where
  ways := (rounds P.policy).map (wayOf hyp parse untied.way)
  terms_eq := by
    rw [List.map_map, terms_opening]
    refine List.map_congr_left fun round _ => ?_
    change (wayOf hyp parse untied.way round).term = roundTerm P.policy round
    unfold wayOf
    split
    · rename_i hround
      rw [hround]
      rfl
    · split
      · exact term_tiedWay hyp _ parse round
      · exact untied.term_eq round
  le := by
    intro w hw q hq
    obtain ⟨round, hround, rfl⟩ := List.mem_map.mp hw
    unfold wayOf
    split
    · exact bindingWay_le hyp P.policy_eq _ hq
    · split
      · rename_i htied
        rw [term_tiedWay]
        exact tiedWay_le hyp _ parse htied (hbits round hround) hq
      · exact untied.le round hq
  extra := [DigestGuess headRootOf, DigestGuess (secondRootOf offset)]
  extra_le := by
    intro B hB q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl
    · exact headRoot_prob_le hq (le_refl _)
    · exact secondRoot_prob_le offset hq (le_refl _)
  bad := by
    intro O s hrun hwrong
    have hpair : ∀ B ∈ pairEvents, B ∈ pairEvents
        ++ [DigestGuess headRootOf, DigestGuess (secondRootOf offset)] :=
      fun B hB => List.mem_append_left _ hB
    have hbad : PairBad offset (logOf key A O) → Breaks
        ((rounds P.policy).map (wayOf hyp parse untied.way))
        (pairEvents ++ [DigestGuess headRootOf, DigestGuess (secondRootOf offset)])
        (logOf key A O) := by
      rintro (⟨B, hB, h⟩ | h | h)
      · exact .inr ⟨B, hpair B hB, h⟩
      · exact .inr ⟨_, List.mem_append_right _ List.mem_cons_self, h⟩
      · exact .inr ⟨_, List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self), h⟩
    obtain ⟨hroot, hseed, hvalues⟩ := Key.packed_of_ringSwitchUsing hrun.switched
    rcases opening_or_bad hyp P.policy_eq hpin hreads hoffset (pointsFirst key A) O hrun.opened
        (fun x hx => mem_queries_pointsFirst key A O (mem_queries_game key A O (by
          rw [hrun.queries_verify]
          exact List.mem_append_right _ hx)))
        (hfirst O s.switched.packed) with hholds | hwent
    · refine absurd ?_ hwrong
      rw [messageOfRun, Beep.Join.messageOfBytes_eq P.policy_eq hrun.decodes, ← hroot, ← hseed,
        ← hvalues]
      exact hholds
    · rcases hwent with hbinding | ⟨round, hround, htied, hround'⟩ | hpairBad | huntied
      · refine .inl ⟨_, List.mem_map.mpr ⟨.binding, by simp [rounds], rfl⟩, ?_⟩
        unfold wayOf
        simp only [↓reduceIte]
        exact hbinding
      · have hne : round ≠ .binding := by
          rintro rfl
          rcases htied with h | h
          · exact h
          · exact absurd h (by decide)
        refine .inl ⟨_, List.mem_map.mpr ⟨round, hround, rfl⟩, ?_⟩
        unfold wayOf
        simp only [hne, htied, ↓reduceIte]
        exact hround'
      · exact hbad hpairBad
      · rcases untied.bad O s hrun huntied with ⟨round, hround, hne, htied, hround'⟩ | hpairBad
        · refine .inl ⟨_, List.mem_map.mpr ⟨round, hround, rfl⟩, ?_⟩
          unfold wayOf
          simp only [hne, htied, ↓reduceIte]
          exact hround'
        · exact hbad hpairBad

end PQZcash.Hinoki.Composition.Opening
