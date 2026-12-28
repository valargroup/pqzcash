module

public import PQZcash.Hinoki.Soundness.Composition.Verifier
public import PQZcash.Hinoki.Soundness.Composition.Verifier.RingSwitch.Start
public import PQZcash.Hinoki.Soundness.Composition.Verifier.RingSwitch.Switch

@[expose] public section

/-!
# The committed message, where a block of the sixth stage is first touched

A tie of the sixth stage takes that the reading of the committed message is right at the log
before the first entry that touches a block (`Reads`). This file proves it, for the reading
`messageAt scales key`, which asks nothing of the oracles, and the game that asks for the binding
points first, up to the eight events of two queries.

A block behind a proof of work is first touched in one of two ways.

* **By one of its samples**, from the state after some of the samples before it, whatever
  answers those had. That state is valid and holds the proof's commitment, so the composition's
  lemma for a cut at a sample applies (`messageAt_eq_or_unstable_entry`), and the reading does
  not depend on the state but through the commitment.
* **By the query of its proof of work**, for a digest that the log already has. That query holds
  no commitment. But the digest's own query is in the log before, and the game asks for the
  binding points before it (`bindingPoints_before_entry`). So the binding points are before the
  cut, and the reading is right or the extraction is unstable
  (`messageAt_eq_or_unstable_of_points`). `events_of_unstable_of_held` is the composition's
  lemma that an unstable extraction is one of the events, for a cut at any query to the
  transcript oracle, when a query that holds the root is in the log before the cut.

## What is proved

`reads_message`: for a proof that the key's decoder returned, and a transcript that extends the
start of the sixth stage for that proof, the reading `messageAt scales key` gives the committed
message of the run wherever a block of a valid later transcript is first touched, *or* one of the
eight events of two queries happened. It has no hypothesis about the run. -/

namespace PQZcash.Hinoki.Composition.RingSwitchTie

open CompPoly CompPoly.Bytes CompPoly.DelimitedCodec CompElliptic.Fields.Pasta
open PQZcash.Fields
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Hinoki.RingSwitch PQZcash.Hinoki.RingSwitch.Join

variable {scales : ℕ}

variable {key : Key} {A : Adversary} {O : blake3.Tables}

/-! ## An unstable extraction, at a cut after a query that holds the root -/

/-- **An unstable extraction is one of the events**, for a cut at any query to the transcript
oracle, when the log before the cut has a query that holds the root. It is
`events_of_unstable_of_root` with the query that holds the root before the cut, and not at
it. -/
theorem events_of_unstable_of_held {root : Digest} {after before : blake3.Log}
    {input : Context × List UInt8} {block : Block}
    {held : Σ x : blake3.Query, blake3.range x.1} (hheld : held ∈ before)
    (hroot : rootOf held.1 = some root)
    (hlog : ∀ e ∈ after
        ++ (⟨⟨.transcript, input⟩, block⟩ : Σ x : blake3.Query, blake3.range x.1)
          :: before, O e.1.1 e.1.2 = e.2)
    (h : Beep.Join.Unstable O before
      (after ++ [(⟨⟨.transcript, input⟩, block⟩
        : Σ x : blake3.Query, blake3.range x.1)]) root) :
    ∃ B ∈ pairEvents, B (after
      ++ (⟨⟨.transcript, input⟩, block⟩ : Σ x : blake3.Query, blake3.range x.1)
        :: before) := by
  have hleaf : (fun log : blake3.Log => log.HasCollision .merkleSaltedLeaf) ∈ pairEvents :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hnode : (fun log : blake3.Log => log.HasCollision .merkleNode) ∈ pairEvents :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hrootEvent : DigestGuess rootOf ∈ pairEvents :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self)))
  have hleft : DigestGuess leftOf ∈ pairEvents :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  have hright : DigestGuess rightOf ∈ pairEvents :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        List.mem_cons_self)))))
  have hkeys : before.keys ++ (after ++ [(⟨⟨.transcript, input⟩, block⟩
        : Σ x : blake3.Query, blake3.range x.1)]).keys
      ⊆ (after ++ (⟨⟨.transcript, input⟩, block⟩
        : Σ x : blake3.Query, blake3.range x.1) :: before).keys := by
    intro x hx
    simp only [List.keys_append, List.keys_cons, List.keys_nil, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hx ⊢
    tauto
  obtain ⟨hbreak⟩ := h
  rcases hbreak with collision | collision | hit
  · exact ⟨_, hleaf, hasCollision_of_collision hlog hkeys collision⟩
  · exact ⟨_, hnode, hasCollision_of_collision hlog hkeys collision⟩
  · -- The query that hit is a Merkle query after the cut.
    obtain ⟨z, hmem, -, hhit⟩ := hit
    have hafter : z ∈ after.keys := by
      simp only [List.keys_append, List.keys_cons, List.keys_nil, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at hmem
      rcases hmem with hmem | rfl
      · exact hmem
      · exact absurd hhit (by simp [Beep.digestTargets])
    obtain ⟨r, hr⟩ := List.exists_of_mem_keys hafter
    obtain ⟨first, second, hsplit⟩ := List.append_of_mem hr
    have hanswer : O z.1 z.2 = r := hlog _ (List.mem_append_left _ hr)
    rw [hanswer] at hhit
    have hwhole : after ++ (⟨⟨.transcript, input⟩, block⟩
          : Σ x : blake3.Query, blake3.range x.1) :: before
        = first ++ (⟨z, r⟩ : Σ x : blake3.Query, blake3.range x.1)
          :: (second ++ (⟨⟨.transcript, input⟩, block⟩
            : Σ x : blake3.Query, blake3.range x.1) :: before) := by
      rw [hsplit, List.append_assoc, List.cons_append]
    -- The digest that it hit is the root, or a half of an earlier query to the node oracle.
    have hdigest : ∀ digest : Digest, digest ∈ Beep.fixedDigests before root →
        digest ∈ guessTargets rootOf
            (second ++ (⟨⟨.transcript, input⟩, block⟩
              : Σ x : blake3.Query, blake3.range x.1) :: before)
          ∨ digest ∈ guessTargets leftOf
            (second ++ (⟨⟨.transcript, input⟩, block⟩
              : Σ x : blake3.Query, blake3.range x.1) :: before)
          ∨ digest ∈ guessTargets rightOf
            (second ++ (⟨⟨.transcript, input⟩, block⟩
              : Σ x : blake3.Query, blake3.range x.1) :: before) := by
      intro digest hmem
      rcases List.mem_cons.mp hmem with rfl | hmem
      · exact .inl (List.mem_filterMap.mpr
          ⟨held, List.mem_append_right _ (List.mem_cons_of_mem _ hheld), hroot⟩)
      · obtain ⟨⟨bytes, parent⟩, hentry, hhalf⟩ := List.mem_flatMap.mp hmem
        have hbefore := OracleSpec.Log.mem_entriesOf.mp hentry
        have hin : (⟨⟨.merkleNode, bytes⟩, parent⟩ : Σ x : blake3.Query, blake3.range x.1)
            ∈ second ++ (⟨⟨.transcript, input⟩, block⟩
              : Σ x : blake3.Query, blake3.range x.1) :: before :=
          List.mem_append_right _ (List.mem_cons_of_mem _ hbefore)
        unfold Beep.halvesList at hhalf
        split at hhalf
        · rename_i children hchildren
          rcases List.mem_cons.mp hhalf with rfl | hhalf
          · exact .inr (.inl (List.mem_filterMap.mpr ⟨_, hin, by
              change (Beep.halves bytes).map (·.1) = _
              rw [hchildren, Option.map_some]⟩))
          · rw [List.mem_singleton] at hhalf
            subst hhalf
            exact .inr (.inr (List.mem_filterMap.mpr ⟨_, hin, by
              change (Beep.halves bytes).map (·.2) = _
              rw [hchildren, Option.map_some]⟩))
        · exact absurd hhalf (by simp)
    obtain ⟨i, query⟩ := z
    cases i
    case merkleSaltedLeaf =>
      rcases hdigest r hhit with h | h | h
      · exact ⟨_, hrootEvent, first, _, r, _, hwhole, h⟩
      · exact ⟨_, hleft, first, _, r, _, hwhole, h⟩
      · exact ⟨_, hright, first, _, r, _, hwhole, h⟩
    case merkleNode =>
      rcases hdigest r hhit with h | h | h
      · exact ⟨_, hrootEvent, first, _, r, _, hwhole, h⟩
      · exact ⟨_, hleft, first, _, r, _, hwhole, h⟩
      · exact ⟨_, hright, first, _, r, _, hwhole, h⟩
    all_goals exact absurd hhit (by simp [Beep.digestTargets])

/-! ## The states of the stage hold the proof's commitment -/

/-- **A transcript that extends the start of the sixth stage holds the proof's commitment.** -/
theorem holdsProof_of_start {context : Vector UInt8 32} {proof : Proof} {grid : Grid}
    {frame : Vector UInt8 6} {compactWork : Bool} {t : Transcript}
    (hcontext : t.context = .ringSwitch)
    (hprefix : (start context proof grid frame compactWork).transcript.history <+: t.history) :
    HoldsProof proof t := by
  obtain ⟨more, hmore⟩ := hprefix
  obtain ⟨tcontext, thistory⟩ := t
  dsimp only at hcontext hmore
  subst hcontext
  have hhistory : thistory
      = (Bitz.header context proof grid frame compactWork).map Transcript.Entry.absorbed
        ++ ([Transcript.Entry.absorbed proof.reduction] ++ more) := by
    rw [← hmore]
    change (([] : List Transcript.Entry)
      ++ (Bitz.header context proof grid frame compactWork).map Transcript.Entry.absorbed)
      ++ [Transcript.Entry.absorbed proof.reduction] ++ more = _
    rw [List.nil_append, List.append_assoc]
  rw [hhistory]
  exact holdsProof_bitz (Or.inr rfl) context proof grid frame compactWork _

/-! ## The reading at a first touch -/

/-- **The reading before the first query of a block**, from a valid state that holds the
proof's commitment: it is the committed message of the run, or one of the eight events of two
queries happened. The first query of the block is a sample from the state after some of the
samples before it. -/
theorem message_or_pair_of_inBlock {policy : Beep.Policy} (hpolicy : key.policy? = some policy)
    {proof : Proof} (hdecode : key.decodeProof? (A.runTables O).2 = some proof)
    {s : Transcript} (hs : s.Valid)
    (hholds : ∀ blocks : List Block, HoldsProof proof (afterSamples s blocks)) {count : ℕ}
    {after : blake3.Log} {x : Σ x : blake3.Query, blake3.range x.1} {before : blake3.Log}
    (hlog : logOf scales key A O = after ++ x :: before) (hx : InBlock count s x.1) :
    messageAt scales key before s = messageOfRun scales key A O ∨ ∃ B ∈ pairEvents, B (logOf
        scales key A O) := by
  obtain ⟨blocks, -, hquery⟩ := hx
  obtain ⟨z, r⟩ := x
  dsimp only at hquery
  subst hquery
  have hvalid := valid_afterSamples hs blocks
  have hself : HoldsProof proof s := hholds []
  have hsame : messageAt scales key before s = messageAt scales key before (afterSamples s blocks)
      := by
    rw [messageAt_eq hpolicy hself, messageAt_eq hpolicy (hholds blocks)]
  have hinput : (∃ len, len < 2 ^ 64
      ∧ (afterSamples s blocks).sampleQuery 16 = (afterSamples s blocks).sampleQuery len)
      ∨ (afterSamples s blocks).sampleQuery 16 = (afterSamples s blocks).digestQuery :=
    Or.inl ⟨16, by norm_num, rfl⟩
  rcases messageAt_eq_or_unstable_entry hpolicy hdecode hvalid (hholds blocks) hinput hlog with
    hmessage | hunstable
  · exact Or.inl (hsame.trans hmessage)
  · have hanswers : ∀ e ∈ logOf scales key A O, O e.1.1 e.1.2 = e.2 :=
      ((pointsFirst scales key A).logFrom_spec O (log := []) fun _ he => by cases he).2.2
    rw [hlog] at hanswers ⊢
    exact Or.inr (events_of_unstable_entry hvalid (hholds blocks) hinput hanswers hunstable)

/-- **The reading before a block behind a proof of work is first touched**, for a valid
transcript whose later states hold the proof's commitment: it is the committed message of the
run, or one of the eight events of two queries happened. -/
theorem message_or_pair_of_touchesWork {policy : Beep.Policy}
    (hpolicy : key.policy? = some policy) {proof : Proof}
    (hdecode : key.decodeProof? (A.runTables O).2 = some proof) {t : Transcript}
    (ht : t.Valid) (hholds : HoldsProof proof t)
    (hlater : ∀ (nonce : UInt64) (blocks : List Block),
      HoldsProof proof (afterSamples (afterWork t nonce) blocks))
    {bits count : ℕ} {nonce : UInt64} {after : blake3.Log}
    {x : Σ x : blake3.Query, blake3.range x.1} {before : blake3.Log}
    (hlog : logOf scales key A O = after ++ x :: before)
    (htouch : TouchesWork bits count before (t, nonce) x.1) :
    messageAt scales key before (afterWork t nonce) = messageOfRun scales key A O
      ∨ ∃ B ∈ pairEvents, B (logOf scales key A O) := by
  rcases htouch with hblock | ⟨digest, hdigest, hwork⟩
  · exact message_or_pair_of_inBlock hpolicy hdecode (valid_afterWork ht nonce) (hlater nonce)
      hlog hblock
  · -- The work for a digest that the log has: the binding points are before the digest.
    obtain ⟨z, r⟩ := x
    dsimp only at hwork
    subst hwork
    obtain ⟨newer, older, hsplit⟩ := List.append_of_mem hdigest
    have hwhole : (pointsFirst scales key A).logFrom O []
        = (after ++ (⟨⟨.transcript, Transcript.workQuery digest bits nonce⟩, r⟩
            : Σ x : blake3.Query, blake3.range x.1) :: newer)
          ++ (⟨⟨.transcript, t.digestQuery⟩, digest⟩ : Σ x : blake3.Query, blake3.range x.1)
            :: older := by
      have h := hlog
      rw [hsplit] at h
      rw [List.append_assoc, List.cons_append]
      exact h
    have hpoints : ∀ z ∈ (Beep.bindingPoints policy
        (Beep.Join.seededClaim proof.root proof.mixerSeed)).queries O, z ∈ before.keys := by
      intro z hz
      have hbefore := bindingPoints_before_entry hpolicy ht hholds (Or.inr rfl) hwhole z hz
      rw [hsplit, List.keys_append, List.keys_cons]
      exact List.mem_append_right _ (List.mem_cons_of_mem _ hbefore)
    rcases messageAt_eq_or_unstable_of_points hpolicy hdecode (hlater nonce []) hlog hpoints
      with hmessage | hunstable
    · exact Or.inl hmessage
    · have hanswers : ∀ e ∈ logOf scales key A O, O e.1.1 e.1.2 = e.2 :=
        ((pointsFirst scales key A).logFrom_spec O (log := []) fun _ he => by cases he).2.2
      rw [hlog] at hanswers ⊢
      exact Or.inr (events_of_unstable_of_held hdigest (rootOf_digestQuery ht hholds) hanswers
        hunstable)

/-- **The reading of the message is right where a block of the stage is first touched**, or one of
the eight events of two queries happened. Take a proof that the key's decoder returned for the bytes
of the run, and a transcript `from` of the ring switch that extends the start of the sixth stage for
that proof. Then the reading `messageAt scales key` gives the committed message of the run for the
log before the first touch of a block of any valid transcript that extends `from`. -/
theorem reads_message {policy : Beep.Policy} (hpolicy : key.policy? = some policy)
    {proof : Proof} (hdecode : key.decodeProof? (A.runTables O).2 = some proof)
    (context : Vector UInt8 32) (grid : Grid) (frame : Vector UInt8 6) (compactWork : Bool)
    {from' : Transcript} (hcontext : from'.context = .ringSwitch)
    (hprefix : (start context proof grid frame compactWork).transcript.history
      <+: from'.history) :
    Reads (pointsFirst scales key A) O
        (fun before t => (Pure.pure (messageAt scales key before t) : Blake3Comp (List F128))) from'
        (messageOfRun scales key A O)
      ∨ ∃ B ∈ pairEvents, B (logOf scales key A O) := by
  by_cases hevent : ∃ B ∈ pairEvents, B (logOf scales key A O)
  · exact Or.inr hevent
  refine Or.inl ⟨fun t nonce count ht htcontext htprefix after x before hlog htouch => ?_,
    fun s count hs hscontext hsprefix after x before hlog hx => ?_⟩
  · -- A later state of `t` extends `from'`, so it holds the commitment.
    have hholds : ∀ more : List Transcript.Entry,
        HoldsProof proof ⟨t.context, t.history ++ more⟩ := fun more =>
      holdsProof_of_start (htcontext.trans hcontext)
        ((hprefix.trans htprefix).trans (List.prefix_append _ _))
    have hlater : ∀ (nonce : UInt64) (blocks : List Block),
        HoldsProof proof (afterSamples (afterWork t nonce) blocks) := by
      intro nonce blocks
      have h := hholds ([Transcript.Entry.absorbed (encodeU64 nonce.toNat)]
        ++ blocks.map fun block =>
          Transcript.Entry.sampled (firstBytes 16 (by decide) block).toList)
      have hstate : afterSamples (afterWork t nonce) blocks
          = ⟨t.context, t.history ++ ([Transcript.Entry.absorbed (encodeU64 nonce.toNat)]
            ++ blocks.map fun block =>
              Transcript.Entry.sampled (firstBytes 16 (by decide) block).toList)⟩ :=
        BitzTie.transcript_eq (context_afterSamples _ _)
          (by rw [history_afterSamples]; exact List.append_assoc _ _ _)
      rw [hstate]
      exact h
    have hself : HoldsProof proof t := by
      have h := hholds []
      rwa [List.append_nil] at h
    exact Answers.pure _ _ ((message_or_pair_of_touchesWork hpolicy hdecode ht hself hlater hlog
      htouch).resolve_right hevent)
  · have hholds : ∀ blocks : List Block, HoldsProof proof (afterSamples s blocks) := by
      intro blocks
      refine holdsProof_of_start (context := context) (grid := grid) (frame := frame)
        (compactWork := compactWork)
        ((context_afterSamples s blocks).trans (hscontext.trans hcontext)) ?_
      rw [history_afterSamples]
      exact (hprefix.trans hsprefix).trans (List.prefix_append _ _)
    exact Answers.pure _ _
      ((message_or_pair_of_inBlock hpolicy hdecode hs hholds hlog hx).resolve_right hevent)

end PQZcash.Hinoki.Composition.RingSwitchTie
