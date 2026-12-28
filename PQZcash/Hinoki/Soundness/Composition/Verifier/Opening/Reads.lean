import PQZcash.Hinoki.Soundness.Composition.Verifier.Opening.Recorded
import PQZcash.Hinoki.Soundness.Composition.Verifier.Opening.Ties

/-!
# Histories that grow

The history of a transcript that grew starts with the history before it (`Grown.prefix`).

What the exchange read before a round is read back from the history at the round in
`PQZcash/Hinoki/Soundness/Composition/Verifier/Opening/Parse.lean` (`parse`, `reads_parse`).
-/

namespace PQZcash.Hinoki.Composition.Opening

open CompPoly PQZcash.Fields BF128Ghash
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open RingSwitch (PackedClaim)
open Beep (Exchange Fold Folded Messages Policy Security Round Tier Part points work fields
  hashes fold folds foldSamples header noRows result_refuseFor)

/-- The history of a transcript that grew starts with the history before. -/
theorem Grown.prefix {s s' : Exchange} (h : Grown s s') :
    s.transcript.history <+: s'.transcript.history := by
  obtain ⟨entries, hs', -⟩ := h
  rw [hs']
  exact List.prefix_append _ _

end PQZcash.Hinoki.Composition.Opening
