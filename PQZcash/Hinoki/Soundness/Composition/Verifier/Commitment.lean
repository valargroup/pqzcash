import PQZcash.Hinoki.Beep.Opening

/-!
# The commitment that a transcript holds

The committed message of a proof is fixed by the root, the mixer seed and the binding
evaluations of the proof, with the two binding points. Each of the verifier's four transcripts
absorbs the root, the seed and the evaluations before its first challenge. This file reads the
three from a state of a transcript, so that a set of a challenge can be given for the state
that the challenge is sampled from.

* `commitment? s` is the root, the seed and the binding evaluations that the header of the
  state `s` holds, by the context of `s`: in the circuit transcript they come after the public
  inputs, in the transcripts of the BitZ reduction and of the ring switch after the context of
  the transcript before, and in the opening's transcript the root comes first.
* `commitment?_circuit`, `commitment?_bitz` and `commitment?_opening`: a state whose history
  starts with the header of the circuit transcript (`Verifier.header`), of the reduction's or
  the ring switch's (`Bitz.header`), or of the opening's (`Beep.header`) holds the root, the
  seed and the evaluations of the proof, or of the claim, that the header is of.
* `stateOf? input` is the valid state that the input of a query samples from, if there is one,
  and `stateOf?_sampleQuery` says that it is the state. `digestStateOf?` is the same for the
  query of a state's digest, which a proof of work hashes.
* `commitmentOfQuery? input` is the commitment that a query to the transcript oracle holds: of
  the state that it samples from, or of the state whose digest it asks for
  (`commitmentOfQuery?_sampleQuery`, `commitmentOfQuery?_digestQuery`). A query can be both
  only for an empty sample, and then the two states hold the same commitment
  (`commitment?_append`).

## What is proved, and what is not

The three lemmas are for the headers that the verifier absorbs, whatever follows them. The
transcript of the witness binding holds no commitment here (`commitment?_witnessBinding`): its
samples are the binding points themselves. Nothing here says that a prover's transcript starts
with such a header: a state with another history has whatever `commitment?` reads, or none.
-/

namespace PQZcash.Hinoki.Composition

open CompPoly CompPoly.Bytes CompPoly.DelimitedCodec CompElliptic.Fields.Pasta
open PQZcash.Fields

/-! ## Three messages of 32 bytes -/

/-- A message of 32 bytes, as a digest. -/
def digest? (message : List UInt8) : Option Digest :=
  if h : message.length = 32 then some ⟨message.toArray, by simpa using h⟩ else none

/-- The bytes of a digest are the digest. -/
theorem digest?_toList (d : Digest) : digest? d.toList = some d := by
  have h : d.toList.length = 32 := by simp
  simp only [digest?, h, ↓reduceDIte, Option.some.injEq]
  exact Vector.toArray_inj.mp (Array.toArray_toList (xs := d.toArray))

/-- The root, the seed and the binding evaluations that three steps of a transcript hold, if
each absorbed 32 bytes. -/
def commitmentOf (root seed values : Transcript.Entry) : Option (Digest × Digest × Digest) :=
  match root, seed, values with
  | .absorbed root, .absorbed seed, .absorbed values =>
    (digest? root).bind fun root =>
      (digest? seed).bind fun seed => (digest? values).map fun values => (root, seed, values)
  | _, _, _ => none

/-- Three absorbed digests are the commitment that they hold. -/
theorem commitmentOf_absorbed (root seed values : Digest) :
    commitmentOf (.absorbed root.toList) (.absorbed seed.toList) (.absorbed values.toList)
      = some (root, seed, values) := by
  simp [commitmentOf, digest?_toList]

/-! ## The commitment of a state -/

/-- A step that absorbed 8 or 32 bytes, as the lengths and the cells of the public inputs
are, and the root. -/
def isCell : Transcript.Entry → Bool
  | .absorbed message => message.length == 8 || message.length == 32
  | .sampled _ => false

/-- The commitment that a history of the circuit transcript holds: after the domain, the
circuit digest and the number of rows come the public inputs, in messages of 8 and of 32
bytes, then the root, of 32 bytes, and the frame, of 6. The seed and the evaluations are two
and three steps after the frame. -/
def circuitCommitment? (history : List Transcript.Entry) : Option (Digest × Digest × Digest) :=
  match ((history.drop 3).takeWhile isCell).getLast?, (history.drop 3).dropWhile isCell with
  | some root, _ :: _ :: seed :: values :: _ => commitmentOf root seed values
  | _, _ => none

/-- **The root, the seed and the binding evaluations that the header of a state holds**, by
the context of the state. The transcript of the witness binding and the proofs of work hold
none. -/
def commitment? (s : Transcript) : Option (Digest × Digest × Digest) :=
  match s.context, s.history with
  | .circuitProof, history => circuitCommitment? history
  | .fp64Reduction, _ :: root :: seed :: values :: _ => commitmentOf root seed values
  | .ringSwitch, _ :: root :: seed :: values :: _ => commitmentOf root seed values
  | .opening, root :: _ :: _ :: seed :: values :: _ => commitmentOf root seed values
  | _, _ => none

/-- A state of the transcript of the witness binding holds no commitment. -/
theorem commitment?_witnessBinding {s : Transcript} (h : s.context = .witnessBinding) :
    commitment? s = none := by
  obtain ⟨context, history⟩ := s
  cases h
  rfl

/-- **A state of the circuit transcript holds the commitment of its header**: the root, the
seed and the binding evaluations of the proof, whatever follows the header. -/
theorem commitment?_circuit (key : Verifier.KeyHeader) (publicInputs : List (List Fp))
    (proof : Proof) (rest : List Transcript.Entry) :
    commitment? ⟨.circuitProof,
        (Verifier.header key publicInputs proof).map .absorbed ++ rest⟩
      = some (proof.root, proof.mixerSeed, proof.bindingValues) := by
  -- After the first three messages: the public inputs and the root, then the frame.
  obtain ⟨columns, hcolumns⟩ : ∃ columns : List (List UInt8), columns
      = publicInputs.flatMap fun column =>
        encodeU64 column.length :: column.map Verifier.cellBytes := ⟨_, rfl⟩
  have hdrop : ((Verifier.header key publicInputs proof).map Transcript.Entry.absorbed
        ++ rest).drop 3
      = (columns.map Transcript.Entry.absorbed ++ [.absorbed proof.root.toList])
        ++ (.absorbed key.frame.toList :: .absorbed "masked binary reduction v1".toUTF8.toList
          :: .absorbed proof.mixerSeed.toList :: .absorbed proof.bindingValues.toList
          :: .absorbed "Halo2 BitZ masked Akita bridge v1".toUTF8.toList :: rest) := by
    rw [hcolumns]
    simp [Verifier.header]
  have hcells : ∀ e ∈ columns.map Transcript.Entry.absorbed ++ [.absorbed proof.root.toList],
      isCell e = true := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨message, hmessage, rfl⟩ := List.mem_map.mp he
      rw [hcolumns] at hmessage
      obtain ⟨column, -, hmessage⟩ := List.mem_flatMap.mp hmessage
      rcases List.mem_cons.mp hmessage with rfl | hcell
      · simp [isCell, length_encodeU64]
      · obtain ⟨x, -, rfl⟩ := List.mem_map.mp hcell
        simp [isCell, Verifier.length_cellBytes]
    · rw [List.mem_singleton.mp he]
      simp [isCell]
  have hframe : isCell (.absorbed key.frame.toList) = false := by simp [isCell]
  change circuitCommitment? _ = _
  rw [circuitCommitment?, hdrop, List.takeWhile_append_of_pos hcells,
    List.dropWhile_append_of_pos hcells, List.takeWhile_cons_of_neg (by simp [hframe]),
    List.dropWhile_cons_of_neg (by simp [hframe]), List.append_nil, List.getLast?_concat]
  exact commitmentOf_absorbed _ _ _

/-- **A state of the transcript of the BitZ reduction or of the ring switch holds the
commitment of its header**: the root, the seed and the binding evaluations of the proof,
whatever follows the header. -/
theorem commitment?_bitz {context : Context}
    (hcontext : context = .fp64Reduction ∨ context = .ringSwitch) (sampled : Vector UInt8 32)
    (proof : Proof) (grid : Grid) (frame : Vector UInt8 6) (compactWork : Bool)
    (rest : List Transcript.Entry) :
    commitment? ⟨context,
        (Bitz.header sampled proof grid frame compactWork).map .absorbed ++ rest⟩
      = some (proof.root, proof.mixerSeed, proof.bindingValues) := by
  rcases hcontext with rfl | rfl
  · exact commitmentOf_absorbed _ _ _
  · exact commitmentOf_absorbed _ _ _

/-- **A state of the opening's transcript holds the commitment of its header**: the root, the
seed and the binding evaluations of the packed claim, whatever follows the header. -/
theorem commitment?_opening (p : Beep.Policy) (claim : RingSwitch.PackedClaim)
    (extended : List F128) (rest : List Transcript.Entry) :
    commitment? ⟨.opening, (Beep.header p claim extended).map .absorbed ++ rest⟩
      = some (claim.root, claim.mixerSeed, claim.bindingValues) :=
  commitmentOf_absorbed _ _ _

/-! ## The state of a query -/

open Classical in
/-- The valid state that the input of a query to the transcript oracle samples from, if there
is one. There is one at most (`Transcript.sampleQuery_inj`). -/
noncomputable def stateOf? (input : Context × List UInt8) : Option Transcript :=
  if h : ∃ s : Transcript, s.Valid ∧ ∃ len, len < 2 ^ 64 ∧ s.sampleQuery len = input then
    some h.choose
  else none

/-- The state of the query of a sample from a valid state is that state. -/
theorem stateOf?_sampleQuery {s : Transcript} (hs : s.Valid) {len : ℕ} (hlen : len < 2 ^ 64) :
    stateOf? (s.sampleQuery len) = some s := by
  have h : ∃ s' : Transcript, s'.Valid ∧ ∃ len', len' < 2 ^ 64
      ∧ s'.sampleQuery len' = s.sampleQuery len := ⟨s, hs, len, hlen, rfl⟩
  simp only [stateOf?, h, ↓reduceDIte]
  obtain ⟨hvalid, len', hlen', hquery⟩ := h.choose_spec
  exact congrArg some (Transcript.sampleQuery_inj hvalid hs hlen' hlen hquery).1

/-- What `stateOf?` gives is a valid state that the input samples from. -/
theorem of_stateOf? {input : Context × List UInt8} {s : Transcript}
    (h : stateOf? input = some s) :
    s.Valid ∧ ∃ len, len < 2 ^ 64 ∧ s.sampleQuery len = input := by
  unfold stateOf? at h
  split at h
  · rename_i hexists
    rw [Option.some.injEq] at h
    rw [← h]
    exact hexists.choose_spec
  · exact absurd h (by simp)

open Classical in
/-- The valid state whose digest the input of a query to the transcript oracle asks for, if
there is one. There is one at most (`Transcript.digestQuery_inj`). -/
noncomputable def digestStateOf? (input : Context × List UInt8) : Option Transcript :=
  if h : ∃ t : Transcript, t.Valid ∧ t.digestQuery = input then some h.choose else none

/-- The state of the query for the digest of a valid state is that state. -/
theorem digestStateOf?_digestQuery {t : Transcript} (ht : t.Valid) :
    digestStateOf? t.digestQuery = some t := by
  have h : ∃ t' : Transcript, t'.Valid ∧ t'.digestQuery = t.digestQuery := ⟨t, ht, rfl⟩
  simp only [digestStateOf?, h, ↓reduceDIte]
  obtain ⟨hvalid, hquery⟩ := h.choose_spec
  exact congrArg some (Transcript.digestQuery_inj hvalid ht hquery)

/-! ## The commitment of a query -/

/-- The commitment of a history of the circuit transcript is kept by one more step. -/
theorem circuitCommitment?_append {history : List Transcript.Entry}
    {c : Digest × Digest × Digest} (h : circuitCommitment? history = some c)
    (e : Transcript.Entry) : circuitCommitment? (history ++ [e]) = some c := by
  unfold circuitCommitment? at h ⊢
  -- What follows the public inputs and the root is not empty, so the new step is after it.
  obtain ⟨first, rest, hrest⟩ : ∃ first rest,
      (history.drop 3).dropWhile isCell = first :: rest := by
    cases hdrop : (history.drop 3).dropWhile isCell with
    | nil =>
      rw [hdrop] at h
      split at h <;> simp_all
    | cons first rest => exact ⟨first, rest, rfl⟩
  have hfirst : isCell first = false := by
    have hhead := List.head_dropWhile_not isCell (l := history.drop 3)
      (by rw [hrest]; exact List.cons_ne_nil _ _)
    simpa [hrest] using hhead
  have hlength : 3 ≤ history.length := by
    by_contra hshort
    rw [List.drop_eq_nil_of_le (by omega)] at hrest
    exact absurd hrest (by simp)
  have hsplit : history.drop 3
      = (history.drop 3).takeWhile isCell ++ first :: rest := by
    rw [← hrest, List.takeWhile_append_dropWhile]
  have hcells : ∀ x ∈ (history.drop 3).takeWhile isCell, isCell x = true :=
    fun x hx => List.all_eq_true.mp List.all_takeWhile x hx
  have hdrop : (history ++ [e]).drop 3
      = (history.drop 3).takeWhile isCell ++ first :: (rest ++ [e]) := by
    rw [List.drop_append_of_le_length hlength, hsplit, List.takeWhile_append_of_pos hcells,
      List.takeWhile_cons_of_neg (by simp [hfirst]), List.append_nil, List.append_assoc,
      List.cons_append]
  rw [hdrop, List.takeWhile_append_of_pos hcells, List.dropWhile_append_of_pos hcells,
    List.takeWhile_cons_of_neg (by simp [hfirst]),
    List.dropWhile_cons_of_neg (by simp [hfirst]), List.append_nil]
  rw [hrest] at h
  cases hlast : ((history.drop 3).takeWhile isCell).getLast? with
  | none =>
    rw [hlast] at h
    exact absurd h (by simp)
  | some root =>
    rw [hlast] at h
    rcases rest with _ | ⟨second, _ | ⟨seed, _ | ⟨values, tail⟩⟩⟩
    · exact absurd h (by simp)
    · exact absurd h (by simp)
    · exact absurd h (by simp)
    · exact h

/-- **The commitment of a state is kept by one more step.** -/
theorem commitment?_append {s : Transcript} {c : Digest × Digest × Digest}
    (h : commitment? s = some c) (e : Transcript.Entry) :
    commitment? ⟨s.context, s.history ++ [e]⟩ = some c := by
  obtain ⟨context, history⟩ := s
  cases context
  case circuitProof => exact circuitCommitment?_append h e
  case fp64Reduction =>
    rcases history with _ | ⟨a, _ | ⟨root, _ | ⟨seed, _ | ⟨values, tail⟩⟩⟩⟩
    · exact absurd h (by simp [commitment?])
    · exact absurd h (by simp [commitment?])
    · exact absurd h (by simp [commitment?])
    · exact absurd h (by simp [commitment?])
    · exact h
  case ringSwitch =>
    rcases history with _ | ⟨a, _ | ⟨root, _ | ⟨seed, _ | ⟨values, tail⟩⟩⟩⟩
    · exact absurd h (by simp [commitment?])
    · exact absurd h (by simp [commitment?])
    · exact absurd h (by simp [commitment?])
    · exact absurd h (by simp [commitment?])
    · exact h
  case opening =>
    rcases history with _ | ⟨root, _ | ⟨a, _ | ⟨b, _ | ⟨seed, _ | ⟨values, tail⟩⟩⟩⟩⟩
    · exact absurd h (by simp [commitment?])
    · exact absurd h (by simp [commitment?])
    · exact absurd h (by simp [commitment?])
    · exact absurd h (by simp [commitment?])
    · exact absurd h (by simp [commitment?])
    · exact h
  all_goals exact absurd h (by simp [commitment?])

/-- **The commitment that a query to the transcript oracle holds**: that of the state that it
samples from, and if it samples from none with a commitment, that of the state whose digest
it asks for. A proof of work hashes the digest of a state, and its digest's query is the first
that holds the state. -/
noncomputable def commitmentOfQuery? (input : Context × List UInt8) :
    Option (Digest × Digest × Digest) :=
  match (stateOf? input).bind commitment? with
  | some c => some c
  | none => (digestStateOf? input).bind commitment?

/-- The commitment of the query of a sample from a valid state is the state's. -/
theorem commitmentOfQuery?_sampleQuery {s : Transcript} (hs : s.Valid) {len : ℕ}
    (hlen : len < 2 ^ 64) {c : Digest × Digest × Digest} (hc : commitment? s = some c) :
    commitmentOfQuery? (s.sampleQuery len) = some c := by
  rw [commitmentOfQuery?, stateOf?_sampleQuery hs hlen, Option.bind_some, hc]

/-- **The commitment of the query for the digest of a valid state is the state's.** If the
query also samples no bytes from a state, the two states differ by an empty sample, and hold
the same commitment. -/
theorem commitmentOfQuery?_digestQuery {t : Transcript} (ht : t.Valid)
    {c : Digest × Digest × Digest} (hc : commitment? t = some c) :
    commitmentOfQuery? t.digestQuery = some c := by
  unfold commitmentOfQuery?
  cases hsample : (stateOf? t.digestQuery).bind commitment? with
  | none =>
    dsimp only
    rw [digestStateOf?_digestQuery ht, Option.bind_some, hc]
  | some c' =>
    dsimp only
    obtain ⟨s, hstate, hcommit⟩ := Option.bind_eq_some_iff.mp hsample
    obtain ⟨hs, len, hlen, hquery⟩ := of_stateOf? hstate
    have hzero : len = 0 := by
      by_contra hne
      exact Transcript.digestQuery_ne_sampleQuery ht hs hlen hne hquery.symm
    subst hzero
    -- The state is the sampled one with an empty sample at its end.
    have hvalid : (⟨s.context, s.history ++ [.sampled []]⟩ : Transcript).Valid := by
      intro e he
      rcases List.mem_append.mp he with he | he
      · exact hs e he
      · rw [List.mem_singleton.mp he]
        simp [Transcript.Entry.payload]
    have hdigest : (⟨s.context, s.history ++ [.sampled []]⟩ : Transcript).digestQuery
        = t.digestQuery := by
      rw [← hquery]
      simp [Transcript.digestQuery, Transcript.sampleQuery, Transcript.encode,
        Transcript.Entry.bytes, Transcript.Entry.tag, Transcript.Entry.payload,
        Transcript.samplePrefix]
    have hstate' := Transcript.digestQuery_inj hvalid ht hdigest
    have hkept := commitment?_append hcommit (.sampled [])
    rw [hstate', hc] at hkept
    exact hkept.symm

end PQZcash.Hinoki.Composition
