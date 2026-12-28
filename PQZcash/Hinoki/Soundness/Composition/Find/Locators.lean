import PQZcash.Hinoki.Soundness.Composition.Verifier.Commitment
import PQZcash.Hinoki.Transcript.Decode

/-!
# The states of the queries, computed

`stateOf?` and `digestStateOf?` name the valid state of a query by existence. They are the
readers of `PQZcash/Hinoki/Transcript/Decode.lean`, which are computed: `stateOf?_eq` and
`digestStateOf?_eq`. So what is stated with them can be computed with the readers.
-/

namespace PQZcash.Hinoki.Composition

/-- **The state whose digest a query asks for is the one that the reader gives.** The state
that `digestStateOf?` names by existence is computed by `Transcript.digestState?`. -/
theorem digestStateOf?_eq (input : Context × List UInt8) :
    digestStateOf? input = Transcript.digestState? input := by
  cases h : Transcript.digestState? input with
  | some t =>
    obtain ⟨ht, hquery⟩ := Transcript.digestState?_eq_some_iff.mp h
    rw [← hquery]
    exact digestStateOf?_digestQuery ht
  | none =>
    unfold digestStateOf?
    split
    · next hexists =>
      obtain ⟨t, ht, hquery⟩ := hexists
      rw [Transcript.digestState?_eq_some_iff.mpr ⟨ht, hquery⟩] at h
      exact absurd h (Option.some_ne_none t)
    · rfl

/-- **The state that a query samples from is the one that the reader gives.** The state that
`stateOf?` names by existence is computed by `Transcript.sampledState?`, which gives the number
of bytes with it. -/
theorem stateOf?_eq (input : Context × List UInt8) :
    stateOf? input = (Transcript.sampledState? input).map fun p => p.fst := by
  cases h : Transcript.sampledState? input with
  | some p =>
    obtain ⟨s, len⟩ := p
    obtain ⟨hs, hlen, hquery⟩ := Transcript.sampledState?_eq_some_iff.mp h
    rw [← hquery]
    exact stateOf?_sampleQuery hs hlen
  | none =>
    unfold stateOf?
    split
    · next hexists =>
      obtain ⟨s, hs, len, hlen, hquery⟩ := hexists
      rw [Transcript.sampledState?_eq_some_iff.mpr ⟨hs, hlen, hquery⟩] at h
      exact absurd h (Option.some_ne_none (s, len))
    · rfl

end PQZcash.Hinoki.Composition
