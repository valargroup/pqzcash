import PQZcash.Hinoki.Soundness.Beep.Analysis
import PQZcash.Hinoki.Soundness.Composition.Verifier.Opening.Later
import PQZcash.Hinoki.Soundness.Composition.Verifier.Opening.Points
import PQZcash.Hinoki.Soundness.Composition.Verifier.Opening.Policy
import PQZcash.Hinoki.Soundness.Composition.Verifier.Opening.SecondRoot

/-!
# The ties of the opening, with what is proved taken out of their hypotheses

`openingTies` (`PQZcash/Hinoki/Soundness/Composition/Verifier/Opening/Stage.lean`) builds the
opening's `StageTies` from named hypotheses. This file gives the same structure from the one
that is not proved.

`openingTiesOf` takes no hypothesis on the policy, on the game or on the transcript:

* the round-by-round soundness is `Beep.Analysis.roundByRound_of_policy?`;
* every round's proof of work has 64 bits at most (`work_le_of_policy?`);
* there is a point that binds the second level (`pin_pos_of_policy?`);
* the binding points come first in the log of the game that asks for them
  (`pointsFirst_logOf`);
* the transcript at a round's station fixes what the exchange read before, for every round
  (`reads_parseOf`);
* the opening's second root is at `secondRootOffset` (`secondRootAt`).

Every round but two has its class in `openingTies`: the binding points, the first batch, the
three challenges of each fold of each level, the points that bind the second level, and the
batch between the levels.

## What it still takes

`UntiedTies`, for the positions of the queries of the two levels: a class with the term of the
round `queries`, the bound on its chance, and the tie. The positions are sampled until enough
of them are distinct. That is a number of samples that the answers decide, and the classes of
the composition are of blocks of a fixed number of samples. What would give the structure is
a class of such runs of samples behind a proof of work, with the chance that the first
`Tier.queries` distinct positions all fall in a set of `Tier.agreement` positions at most, and
the tie from the run of `Beep.positions` to it. The term of the round has the proof of work
of the queries, and whether such a class keeps it is open.

## What is proved, and what is not

Proved: the structure, from `UntiedTies`. `UntiedTies` is not proved.
-/

namespace PQZcash.Hinoki.Composition.Opening

/-- **The ties of the opening, for a key's parts and an adversary**, from the tie of the
positions of a level's queries alone. The round-by-round soundness of the key's policy, the
two conditions on its numbers, that the binding points come first in the game's log, that the
transcript at a round fixes what was read before, and the place of the second root are
proved. -/
noncomputable def openingTiesOf {key : Key} {A : Adversary} (P : KeyParts key)
    (untied : UntiedTies key A P.policy (Beep.Analysis.roundByRound_of_policy? P.policy_eq)
      (secondRootOffset P.policy)) :
    StageTies key A P.counts.opening (openingWrongOf key A) :=
  openingTies P (Beep.Analysis.roundByRound_of_policy? P.policy_eq)
    (fun round _ => work_le_of_policy? P.policy_eq round) (pin_pos_of_policy? P.policy_eq)
    (reads_parseOf P.policy) (secondRootAt P.policy)
    (fun O claim => pointsFirst_logOf A P.policy_eq O claim) untied

end PQZcash.Hinoki.Composition.Opening
