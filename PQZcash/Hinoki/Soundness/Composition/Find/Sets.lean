import PQZcash.Hinoki.Soundness.Composition.Find.Work
import PQZcash.Hinoki.Soundness.Composition.Verifier.Opening.Blocks

/-!
# The finders of the classes of blocks by the size of their sets

`Opening.Way.ofBlockSets` and `Opening.Way.ofWorkSets` are the classes of blocks, with no proof
of work and behind one, whose terms count the blocks of a set. Their properties are `BlockHit`
and that of `Way.ofWorkBlocks`, so their finders are the searches of `Find/Blocks.lean` and
`Find/Work.lean`.
-/

namespace PQZcash.Hinoki.Composition

open PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.OracleSpec

/-- **The finder of a class of blocks with no proof of work**, from a function `accept'` that
computes `accept`: the search for the block. -/
def Finder.ofBlockSets (accept : blake3.Log → Transcript → List F128 → Bool) (count n : ℕ)
    (accept' : blake3.Log → Transcript → List F128 → Bool)
    (haccept : ∀ before s block, accept' before s block = accept before s block) :
    Finder (Opening.Way.ofBlockSets accept count n).Bad :=
  Finder.ofBlockHit accept count accept' haccept

/-- **The finder of a class of blocks behind a proof of work, by the size of its sets**, from a
function `accept'` that computes `accept`: the search for the block, in a log where no two
digests agree in their first 32 bytes. -/
def Finder.ofWorkSets (accept : blake3.Log → Transcript → List F128 → Bool) (bits count n : ℕ)
    (accept' : blake3.Log → Transcript → List F128 → Bool)
    (haccept : ∀ before s block, accept' before s block = accept before s block) :
    Finder (Opening.Way.ofWorkSets accept bits count n).Bad :=
  Finder.ofWorkBlocks accept bits count n accept' haccept

end PQZcash.Hinoki.Composition
