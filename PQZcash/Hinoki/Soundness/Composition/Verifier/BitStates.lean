import PQZcash.Hinoki.Soundness.Composition.Verifier.BitRecorded
import PQZcash.Hinoki.Soundness.Join.Opening.Queries

/-!
# The states that the challenges of the bit sumcheck are sampled from

The fourth stage's exchange samples 25 mixes and then a challenge for each round. A tie needs,
for each of them, the state that it is sampled from, the run of the exchange before it as a
run of its own, that the state is valid, and that its query is a query of the stage. This file
cuts an accepted exchange at each challenge.

* `valid_exchange`: the exchange keeps the transcript valid.
* `of_exchange`: an accepted exchange absorbed the columns, sampled the mixes, and ran the
  rounds, which are as many as the bits of an address.
* `challenge_state`: an accepted challenge is read from the answer to the sample from a state
  that is the one before it with the samples that were no element, and that sample's query is
  one of the challenge's.
* `mix_state` and `round_state`: mix `j` and the challenge of round `i` of an accepted
  exchange, each with the run before it (`mixPrefix`, `roundPrefix`), the state of its sample,
  the challenge as the element that the answer gives, the query among the exchange's, and the
  history of the state as a start of the history that the exchange leaves.
* `same_mixPrefix` and `same_roundPrefix`: two runs of the part before a challenge, on two
  proofs, whose histories are comparable, sampled the same before it and read the same of the
  proof: the columns, and for a round the rounds up to its own.

## What is proved, and what is not

The statements hold for the verifier's own steps and any oracles. Nothing here is a set or a
chance.
-/

namespace PQZcash.Hinoki.Composition

open CompPoly CompPoly.Bytes CompPoly.DelimitedCodec
open PQZcash.Fields PQZcash.Fields.Fp64
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open BitSumcheck (sampleOr challenge challenges absorbAll checkWork rounds exchange Challenges)
open Beep.Join (asked asked_bind mem_asked_bind_left mem_asked_bind_right)

/-! ## The exchange keeps the transcript valid -/

/-- One sample of a challenge keeps the transcript valid, if what follows does. -/
theorem valid_sampleOr {otherwise : BitSumcheck.Step Fq2}
    (hother : bitFrame.KeepsValid otherwise) : bitFrame.KeepsValid (sampleOr otherwise) := by
  intro O t c last h hvalid
  have hsampled : ∀ bytes : Vector UInt8 16, (sampled16 t bytes).Valid := by
    intro bytes e he
    rcases List.mem_append.mp he with he | he
    · exact hvalid e he
    · rw [List.mem_singleton.mp he]
      change (Vector.toList bytes).length < 2 ^ 64
      rw [Vector.length_toList]
      norm_num
  obtain ⟨bytes, ⟨-, rfl⟩ | ⟨-, hrest⟩⟩ := of_sampleOr h
  · exact hsampled bytes
  · exact hother O _ c last hrest (hsampled bytes)

/-- A challenge keeps the transcript valid. -/
theorem valid_challenge (attempts : ℕ) : bitFrame.KeepsValid (challenge attempts) := by
  induction attempts with
  | zero => exact Frame.KeepsValid.refuse
  | succ attempts ih => exact valid_sampleOr ih

/-- A list of challenges keeps the transcript valid. -/
theorem valid_challenges (attempts count : ℕ) :
    bitFrame.KeepsValid (challenges attempts count) := by
  induction count with
  | zero => exact Frame.KeepsValid.pure _
  | succ count ih =>
    exact (valid_challenge attempts).bind fun _ => ih.bind fun _ => Frame.KeepsValid.pure _

/-- Absorbing short messages keeps the transcript valid. -/
theorem valid_absorbAll {messages : List (List UInt8)}
    (hshort : ∀ message ∈ messages, message.length < 2 ^ 64) :
    bitFrame.KeepsValid (absorbAll messages) := by
  refine Frame.KeepsValid.of_appended fun O t u last h => ?_
  have hresult : (absorbAll messages).result O t = .ok ((), t.absorbAll messages) := rfl
  rw [hresult, Except.ok.injEq, Prod.mk.injEq] at h
  refine ⟨messages.map .absorbed, by rw [← h.2]; rfl, fun e he => ?_⟩
  obtain ⟨message, hmessage, rfl⟩ := List.mem_map.mp he
  exact hshort message hmessage

/-- A proof of work keeps the transcript valid. -/
theorem valid_checkWork (nonce : UInt64) : bitFrame.KeepsValid (checkWork nonce) := by
  refine Frame.KeepsValid.of_appended fun O t u last h => ?_
  obtain ⟨seed, rfl⟩ := of_checkWork h
  refine ⟨_, rfl, fun e he => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · change (Vector.toList seed).length < 2 ^ 64
    rw [Vector.length_toList]
    norm_num
  · change (encodeU64 _).length < 2 ^ 64
    rw [length_encodeU64]
    norm_num

/-- The two coefficients of a round are short messages. -/
theorem short_coefficients (round : BitRound) :
    ∀ message ∈ [encode round.constant, encode round.quadratic], message.length < 2 ^ 64 := by
  intro message hmessage
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmessage
  rcases hmessage with rfl | rfl <;> rw [length_encode_fq2] <;> norm_num

/-- The rounds keep the transcript valid. -/
theorem valid_rounds (attempts : ℕ) (proof : List BitRound) :
    bitFrame.KeepsValid (rounds attempts proof) := by
  induction proof with
  | nil => exact Frame.KeepsValid.pure _
  | cons round rest ih =>
    exact (valid_absorbAll (short_coefficients round)).bind fun _ =>
      (valid_checkWork _).bind fun _ => (valid_challenge attempts).bind fun _ =>
        ih.bind fun _ => Frame.KeepsValid.pure _

/-- The columns are short messages. -/
theorem short_columns (columns : List UInt64) :
    ∀ message ∈ columns.map encode, message.length < 2 ^ 64 := by
  intro message hmessage
  obtain ⟨column, -, rfl⟩ := List.mem_map.mp hmessage
  rw [length_encode_u64]
  norm_num

/-- **The exchange keeps the transcript valid.** -/
theorem valid_exchange (attempts columnBits logBits : ℕ) (proof : BitSumcheckProof) :
    bitFrame.KeepsValid (exchange attempts columnBits logBits proof) := by
  unfold exchange
  split
  · exact Frame.KeepsValid.refuse
  · refine (valid_absorbAll (short_columns _)).bind fun _ =>
      (valid_challenges attempts 25).bind fun mixes => ?_
    split
    · exact Frame.KeepsValid.refuse
    · exact (valid_rounds attempts _).bind fun _ => Frame.KeepsValid.pure _

/-! ## The parts of an accepted exchange -/

/-- **What an accepted exchange ran**: the columns were absorbed, the 25 mixes were sampled
from the transcript after them, there is a round for each bit of an address, and the rounds
ran from the transcript after the mixes. -/
theorem of_exchange {O : blake3.Tables} {attempts columnBits logBits : ℕ}
    {proof : BitSumcheckProof} {t last : Transcript} {c : Challenges}
    (h : (exchange attempts columnBits logBits proof).result O t = .ok (c, last)) :
    proof.rounds.length = logBits
      ∧ ∃ mid : Transcript,
        (challenges attempts 25).result O (t.absorbAll (proof.columns.toList.map encode))
            = .ok (c.mixes, mid)
          ∧ (rounds attempts proof.rounds).result O mid = .ok (c.point, last) := by
  unfold exchange at h
  split at h
  · rw [Step.result_refuse] at h
    exact absurd h (by simp)
  · obtain ⟨u, state, habsorb, h⟩ := Step.of_result_bind h
    have hresult : (absorbAll (proof.columns.toList.map encode)).result O t
        = .ok ((), t.absorbAll (proof.columns.toList.map encode)) := rfl
    rw [hresult, Except.ok.injEq, Prod.mk.injEq] at habsorb
    obtain ⟨mixes, mid, hmixes, h⟩ := Step.of_result_bind h
    split at h
    · rw [Step.result_refuse] at h
      exact absurd h (by simp)
    · rename_i hlength
      obtain ⟨point, state', hrounds, h⟩ := Step.of_result_bind h
      rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
      refine ⟨not_not.mp hlength, mid, ?_, ?_⟩
      · rw [habsorb.2, ← h.1]
        exact hmixes
      · rw [← h.1, ← h.2]
        exact hrounds

/-- **The state that a challenge is sampled from, with its query.** If a challenge gives `c`
from the state `t`, there is a state `s`, which is `t` followed by the samples that were no
element, such that the answer to the sample at `s` gives `c`, the challenge leaves `s` with
that sample at its end, and the sample's query is one of the challenge's. -/
theorem challenge_state {O : blake3.Tables} {attempts : ℕ} {t last : Transcript} {c : Fq2}
    (h : (challenge attempts).result O t = .ok (c, last)) :
    ∃ (s : Transcript) (failed : List (List UInt8)),
      s = ⟨t.context, t.history ++ failed.map .sampled⟩
        ∧ fq2OfBlock? (O .transcript (s.sampleQuery 16)) = some c
        ∧ last = ((s.sample 16).runTables O).2
        ∧ (⟨.transcript, s.sampleQuery 16⟩ : blake3.Query) ∈ asked (challenge attempts) O t := by
  induction attempts generalizing t with
  | zero =>
    rw [challenge, Step.result_refuse] at h
    exact absurd h (by simp)
  | succ attempts ih =>
    have hfirst : (⟨.transcript, t.sampleQuery 16⟩ : blake3.Query)
        ∈ asked (challenge (attempts + 1)) O t := by
      rw [challenge, sampleOr]
      refine mem_asked_bind_left ?_
      change _ ∈ [(⟨.transcript, t.sampleQuery 16⟩ : blake3.Query)]
      exact List.mem_singleton_self _
    rw [challenge, sampleOr] at h
    obtain ⟨⟨bytes, sampled⟩, state, hsample, hnext⟩ := Step.of_result_bind h
    have hstep := hsample
    rw [result_sample, Except.ok.injEq, Prod.mk.injEq] at hsample
    obtain ⟨hsample, rfl⟩ := hsample
    obtain ⟨done, state, hset, hmatch⟩ := Step.of_result_bind hnext
    have hstate : state = sampled := by
      have hset' : (Except.ok ((), sampled) : Except Transcript (Unit × Transcript))
          = .ok (done, state) := hset
      rw [Except.ok.injEq, Prod.mk.injEq] at hset'
      exact hset'.2.symm
    subst hstate
    have hbytes : bytes = firstBytes 16 (by decide) (O .transcript (t.sampleQuery 16)) :=
      (congrArg Prod.fst hsample).symm
    have hstate : state = ((t.sample 16).runTables O).2 := (congrArg Prod.snd hsample).symm
    split at hmatch
    · rename_i element rest hdecode
      rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at hmatch
      refine ⟨t, [], by simp, ?_, by rw [← hmatch.2, hstate], hfirst⟩
      unfold fq2OfBlock?
      rw [← hbytes, hdecode, ← hmatch.1]
      rfl
    · rename_i hnone
      obtain ⟨s, failed, hs, hc, hlast, hasked⟩ := ih hmatch
      refine ⟨s, bytes.toList :: failed, ?_, hc, hlast, ?_⟩
      · have hcontext : state.context = t.context := by rw [hstate]; rfl
        rw [hs, hcontext, hstate, Transcript.history_sample, hbytes]
        simp [sample_fst]
      · rw [challenge, sampleOr]
        refine mem_asked_bind_right hstep ?_
        refine mem_asked_bind_right hset ?_
        simp only [hnone]
        exact hasked

/-! ## The exchange, cut at a challenge -/

/-- The exchange that an accepted run ran: neither refusal was taken. -/
theorem exchange_eq_of_accepted {O : blake3.Tables} {attempts columnBits logBits : ℕ}
    {proof : BitSumcheckProof} {t last : Transcript} {c : Challenges}
    (h : (exchange attempts columnBits logBits proof).result O t = .ok (c, last)) :
    exchange attempts columnBits logBits proof
      = (absorbAll (proof.columns.toList.map encode) >>= fun _ =>
        challenges attempts 25 >>= fun mixes =>
          rounds attempts proof.rounds >>= fun point =>
            (Pure.pure { mixes := mixes, point := point } : BitSumcheck.Step Challenges)) := by
  obtain ⟨hlength, -⟩ := of_exchange h
  unfold exchange at h ⊢
  by_cases hbound : (proof.columns.toList.any fun column =>
      decide (2 ^ columnBits ≤ column.toNat)) = true
  · simp only [hbound, ↓reduceIte] at h
    rw [Step.result_refuse] at h
    exact absurd h (by simp)
  · simp only [hbound, hlength, ne_eq, not_true_eq_false, ↓reduceIte, Bool.false_eq_true]

/-- **Challenge `j` of a list of challenges**: the run of the `j` before it, and its own run
from the state that they leave. Its queries are queries of the list, and the history that it
leaves is a start of the history that the list leaves. -/
theorem challenge_at {O : blake3.Tables} {attempts : ℕ} :
    ∀ (j : ℕ) {count : ℕ} {t last : Transcript} {cs : List Fq2}, j < count →
      (challenges attempts count).result O t = .ok (cs, last) →
      ∃ mid after : Transcript,
        (challenges attempts j).result O t = .ok (cs.take j, mid)
          ∧ (challenge attempts).result O mid = .ok (cs.getD j 0, after)
          ∧ after.history <+: last.history
          ∧ ∀ x ∈ asked (challenge attempts) O mid, x ∈ asked (challenges attempts count) O t
  | j, 0, _, _, _, hj, _ => absurd hj (Nat.not_lt_zero j)
  | 0, count + 1, t, last, cs, _, h => by
    change (challenge attempts >>= fun first =>
      challenges attempts count >>= fun rest =>
        (Pure.pure (first :: rest) : BitSumcheck.Step (List Fq2))).result O t = _ at h
    obtain ⟨first, t1, hfirst, h⟩ := Step.of_result_bind h
    obtain ⟨rest, t2, hrest, h⟩ := Step.of_result_bind h
    rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨t, t1, rfl, hfirst, ((recorded_challenges attempts count).grows O t1 rest t2
      hrest).2, fun x hx => ?_⟩
    change x ∈ asked (challenge attempts >>= fun first =>
      challenges attempts count >>= fun rest =>
        (Pure.pure (first :: rest) : BitSumcheck.Step (List Fq2))) O t
    exact mem_asked_bind_left hx
  | j + 1, count + 1, t, last, cs, hj, h => by
    change (challenge attempts >>= fun first =>
      challenges attempts count >>= fun rest =>
        (Pure.pure (first :: rest) : BitSumcheck.Step (List Fq2))).result O t = _ at h
    obtain ⟨first, t1, hfirst, h⟩ := Step.of_result_bind h
    obtain ⟨rest, t2, hrest, h⟩ := Step.of_result_bind h
    rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨mid, after, hbefore, hown, hgrows, hasked⟩ :=
      challenge_at j (Nat.lt_of_succ_lt_succ hj) hrest
    refine ⟨mid, after, ?_, hown, hgrows, fun x hx => ?_⟩
    · change (challenge attempts >>= fun first =>
        challenges attempts j >>= fun rest =>
          (Pure.pure (first :: rest) : BitSumcheck.Step (List Fq2))).result O t = _
      rw [Step.result_bind, hfirst]
      dsimp only
      rw [Step.result_bind, hbefore]
      rfl
    · change x ∈ asked (challenge attempts >>= fun first =>
        challenges attempts count >>= fun rest =>
          (Pure.pure (first :: rest) : BitSumcheck.Step (List Fq2))) O t
      exact mem_asked_bind_right hfirst (mem_asked_bind_left (hasked x hx))

/-- **The challenge of round `i`**: the run of the rounds before it, the round's own
coefficients and proof of work, and the challenge's run from the state that they leave. Its
queries are queries of the rounds, and the history that it leaves is a start of the history
that the rounds leave. -/
theorem round_at {O : blake3.Tables} {attempts : ℕ} :
    ∀ (i : ℕ) {proof : List BitRound} {t last : Transcript} {point : List Fq2},
      i < proof.length → (rounds attempts proof).result O t = .ok (point, last) →
      ∃ (round : BitRound) (mid work after : Transcript), proof[i]? = some round
        ∧ (rounds attempts (proof.take i)).result O t = .ok (point.take i, mid)
        ∧ (absorbAll [encode round.constant, encode round.quadratic] >>= fun _ =>
            checkWork round.nonce).result O mid = .ok ((), work)
        ∧ (challenge attempts).result O work = .ok (point.getD i 0, after)
        ∧ after.history <+: last.history
        ∧ ∀ x ∈ asked (challenge attempts) O work, x ∈ asked (rounds attempts proof) O t
  | i, [], _, _, _, hi, _ => absurd hi (Nat.not_lt_zero i)
  | 0, round :: rest, t, last, point, _, h => by
    change (absorbAll [encode round.constant, encode round.quadratic] >>= fun _ =>
      checkWork round.nonce >>= fun _ => challenge attempts >>= fun first =>
        rounds attempts rest >>= fun later =>
          (Pure.pure (first :: later) : BitSumcheck.Step (List Fq2))).result O t = _ at h
    obtain ⟨u, s1, habsorb, h⟩ := Step.of_result_bind h
    obtain ⟨v, s2, hwork, h⟩ := Step.of_result_bind h
    obtain ⟨first, s3, hfirst, h⟩ := Step.of_result_bind h
    obtain ⟨later, s4, hrest, h⟩ := Step.of_result_bind h
    rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨round, t, s2, s3, rfl, rfl, ?_, hfirst,
      (grows_rounds attempts rest O s3 later s4 hrest).2, fun x hx => ?_⟩
    · rw [Step.result_bind, habsorb]
      exact hwork
    · change x ∈ asked (absorbAll [encode round.constant, encode round.quadratic] >>= fun _ =>
        checkWork round.nonce >>= fun _ => challenge attempts >>= fun first =>
          rounds attempts rest >>= fun later =>
            (Pure.pure (first :: later) : BitSumcheck.Step (List Fq2))) O t
      exact mem_asked_bind_right habsorb (mem_asked_bind_right hwork (mem_asked_bind_left hx))
  | i + 1, round :: rest, t, last, point, hi, h => by
    change (absorbAll [encode round.constant, encode round.quadratic] >>= fun _ =>
      checkWork round.nonce >>= fun _ => challenge attempts >>= fun first =>
        rounds attempts rest >>= fun later =>
          (Pure.pure (first :: later) : BitSumcheck.Step (List Fq2))).result O t = _ at h
    obtain ⟨u, s1, habsorb, h⟩ := Step.of_result_bind h
    obtain ⟨v, s2, hwork, h⟩ := Step.of_result_bind h
    obtain ⟨first, s3, hfirst, h⟩ := Step.of_result_bind h
    obtain ⟨later, s4, hrest, h⟩ := Step.of_result_bind h
    rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨own, mid, work, after, hown, hbefore, hprepared, hchallenge, hgrows, hasked⟩ :=
      round_at i (Nat.lt_of_succ_lt_succ hi) hrest
    refine ⟨own, mid, work, after, hown, ?_, hprepared, hchallenge, hgrows, fun x hx => ?_⟩
    · change (absorbAll [encode round.constant, encode round.quadratic] >>= fun _ =>
        checkWork round.nonce >>= fun _ => challenge attempts >>= fun first =>
          rounds attempts (rest.take i) >>= fun later =>
            (Pure.pure (first :: later) : BitSumcheck.Step (List Fq2))).result O t = _
      rw [Step.result_bind, habsorb]
      dsimp only
      rw [Step.result_bind, hwork]
      dsimp only
      rw [Step.result_bind, hfirst]
      dsimp only
      rw [Step.result_bind, hbefore]
      rfl
    · change x ∈ asked (absorbAll [encode round.constant, encode round.quadratic] >>= fun _ =>
        checkWork round.nonce >>= fun _ => challenge attempts >>= fun first =>
          rounds attempts rest >>= fun later =>
            (Pure.pure (first :: later) : BitSumcheck.Step (List Fq2))) O t
      exact mem_asked_bind_right habsorb (mem_asked_bind_right hwork
        (mem_asked_bind_right hfirst (mem_asked_bind_left (hasked x hx))))

/-- The part of the exchange before mix `j`: the columns are absorbed, and `j` mixes are
sampled. -/
def mixPrefix (attempts : ℕ) (proof : BitSumcheckProof) (j : ℕ) : BitSumcheck.Step (List Fq2) :=
  absorbAll (proof.columns.toList.map encode) >>= fun _ => challenges attempts j

/-- The part of the exchange before the challenge of round `i`: the columns, the 25 mixes,
the rounds before, and the round's own coefficients and proof of work. It returns the mixes
and the challenges of the rounds before. -/
def roundPrefix (attempts : ℕ) (proof : BitSumcheckProof) (i : ℕ) :
    BitSumcheck.Step (List Fq2 × List Fq2) :=
  absorbAll (proof.columns.toList.map encode) >>= fun _ =>
    challenges attempts 25 >>= fun mixes =>
      rounds attempts (proof.rounds.take i) >>= fun point =>
        (match proof.rounds[i]? with
          | some round =>
            absorbAll [encode round.constant, encode round.quadratic] >>= fun _ =>
              checkWork round.nonce
          | none => Step.refuse) >>= fun _ => Pure.pure (mixes, point)

/-- **Mix `j` of an accepted exchange**: the run before it, the state of its sample, which
is the state after that run with the samples that were no element, the mix as the element
that the answer gives, the state's history as a start of the history that the exchange
leaves, and the sample's query among the exchange's. -/
theorem mix_state {O : blake3.Tables} {attempts columnBits logBits : ℕ}
    {proof : BitSumcheckProof} {t last : Transcript} {c : Challenges}
    (h : (exchange attempts columnBits logBits proof).result O t = .ok (c, last)) {j : ℕ}
    (hj : j < 25) :
    ∃ (mid s : Transcript) (failed : List (List UInt8)),
      (mixPrefix attempts proof j).result O t = .ok (c.mixes.take j, mid)
        ∧ s = ⟨mid.context, mid.history ++ failed.map .sampled⟩
        ∧ fq2OfBlock? (O .transcript (s.sampleQuery 16)) = some (c.mixes.getD j 0)
        ∧ s.history <+: last.history
        ∧ (⟨.transcript, s.sampleQuery 16⟩ : blake3.Query)
          ∈ asked (exchange attempts columnBits logBits proof) O t := by
  have heq := exchange_eq_of_accepted h
  rw [heq] at h ⊢
  obtain ⟨u, t0, habsorb, h⟩ := Step.of_result_bind h
  obtain ⟨mixes, m25, hmixes, h⟩ := Step.of_result_bind h
  obtain ⟨point, ended, hrounds, h⟩ := Step.of_result_bind h
  rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨mid, after, hbefore, hown, hgrows, hasked⟩ := challenge_at j hj hmixes
  obtain ⟨s, failed, hs, hc, hafter, hquery⟩ := challenge_state hown
  refine ⟨mid, s, failed, ?_, hs, hc, ?_, ?_⟩
  · rw [mixPrefix, Step.result_bind, habsorb]
    exact hbefore
  · have hsample : s.history <+: after.history := by
      rw [hafter, Transcript.history_sample]
      exact List.prefix_append _ _
    exact (hsample.trans hgrows).trans (grows_rounds attempts _ O m25 point ended hrounds).2
  · exact mem_asked_bind_right habsorb (mem_asked_bind_left (hasked _ hquery))

/-- **The challenge of round `i` of an accepted exchange**: the run before it, the state of
its sample, the challenge as the element that the answer gives, the state's history as a
start of the history that the exchange leaves, and the sample's query among the exchange's. -/
theorem round_state {O : blake3.Tables} {attempts columnBits logBits : ℕ}
    {proof : BitSumcheckProof} {t last : Transcript} {c : Challenges}
    (h : (exchange attempts columnBits logBits proof).result O t = .ok (c, last)) {i : ℕ}
    (hi : i < proof.rounds.length) :
    ∃ (work s : Transcript) (failed : List (List UInt8)),
      (roundPrefix attempts proof i).result O t = .ok ((c.mixes, c.point.take i), work)
        ∧ s = ⟨work.context, work.history ++ failed.map .sampled⟩
        ∧ fq2OfBlock? (O .transcript (s.sampleQuery 16)) = some (c.point.getD i 0)
        ∧ s.history <+: last.history
        ∧ (⟨.transcript, s.sampleQuery 16⟩ : blake3.Query)
          ∈ asked (exchange attempts columnBits logBits proof) O t := by
  have heq := exchange_eq_of_accepted h
  rw [heq] at h ⊢
  obtain ⟨u, t0, habsorb, h⟩ := Step.of_result_bind h
  obtain ⟨mixes, m25, hmixes, h⟩ := Step.of_result_bind h
  obtain ⟨point, ended, hrounds, h⟩ := Step.of_result_bind h
  rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨round, mid, work, after, hround, hbefore, hprepared, hown, hgrows, hasked⟩ :=
    round_at i hi hrounds
  obtain ⟨s, failed, hs, hc, hafter, hquery⟩ := challenge_state hown
  refine ⟨work, s, failed, ?_, hs, hc, ?_, ?_⟩
  · rw [roundPrefix, Step.result_bind, habsorb]
    dsimp only
    rw [Step.result_bind, hmixes]
    dsimp only
    rw [Step.result_bind, hbefore]
    dsimp only
    rw [hround, Step.result_bind, hprepared]
    rfl
  · have hsample : s.history <+: after.history := by
      rw [hafter, Transcript.history_sample]
      exact List.prefix_append _ _
    exact hsample.trans hgrows
  · exact mem_asked_bind_right habsorb (mem_asked_bind_right hmixes
      (mem_asked_bind_left (hasked _ hquery)))

/-! ## What the part before a challenge records -/

/-- Two proofs whose columns are absorbed as the same messages have the same columns. -/
theorem columns_eq_of_map {proof proof' : BitSumcheckProof}
    (h : proof.columns.toList.map encode = proof'.columns.toList.map encode) :
    proof.columns = proof'.columns :=
  Vector.toList_inj.mp
    (List.map_injective_iff.mpr (fun _ _ hab => encode_inj trivial trivial hab) h)

/-- The part before a mix only extends the history. -/
theorem grows_mixPrefix (attempts : ℕ) (proof : BitSumcheckProof) (j : ℕ) :
    bitFrame.Grows (mixPrefix attempts proof j) :=
  Frame.Grows.bind (grows_absorbAll _) fun _ => (recorded_challenges attempts j).grows

/-- **Two runs of the part before a mix sampled the same mixes and read the same columns**,
by their histories. -/
theorem same_mixPrefix (attempts : ℕ) (proof proof' : BitSumcheckProof) (j : ℕ) :
    bitFrame.Same (fun mixes mixes' => mixes = mixes' ∧ proof.columns = proof'.columns)
      (mixPrefix attempts proof j) (mixPrefix attempts proof' j) := by
  refine Frame.Same.bind
    (same_absorbAll (by rw [List.length_map, List.length_map, Vector.length_toList,
      Vector.length_toList]))
    (fun _ => (recorded_challenges attempts j).grows)
    (fun _ => (recorded_challenges attempts j).grows) fun _ _ hcolumns => ?_
  exact (recorded_challenges attempts j).same.mono fun mixes mixes' hmixes =>
    ⟨hmixes, columns_eq_of_map hcolumns⟩

/-- A round's coefficients and its proof of work only extend the history. -/
theorem grows_prepare (round : Option BitRound) :
    bitFrame.Grows (match round with
      | some round =>
        absorbAll [encode round.constant, encode round.quadratic] >>= fun _ =>
          checkWork round.nonce
      | none => (Step.refuse : BitSumcheck.Step Unit)) := by
  cases round with
  | none => exact Frame.Recorded.refuse.grows
  | some round => exact Frame.Grows.bind (grows_absorbAll _) fun _ => grows_checkWork _

/-- The part before the challenge of a round only extends the history. -/
theorem grows_roundPrefix (attempts : ℕ) (proof : BitSumcheckProof) (i : ℕ) :
    bitFrame.Grows (roundPrefix attempts proof i) :=
  Frame.Grows.bind (grows_absorbAll _) fun _ =>
    Frame.Grows.bind (recorded_challenges attempts 25).grows fun _ =>
      Frame.Grows.bind (grows_rounds attempts _) fun _ =>
        Frame.Grows.bind (grows_prepare _) fun _ => Frame.Grows.pure _

/-- **Two runs of the part before the challenge of a round sampled the same before it, and
read the same columns and the same rounds up to the round's own**, by their histories. -/
theorem same_roundPrefix (attempts : ℕ) (proof proof' : BitSumcheckProof) {i : ℕ}
    (hi : i < proof.rounds.length) (hi' : i < proof'.rounds.length) :
    bitFrame.Same
      (fun result result' => result = result' ∧ proof.columns = proof'.columns
        ∧ proof.rounds.take (i + 1) = proof'.rounds.take (i + 1))
      (roundPrefix attempts proof i) (roundPrefix attempts proof' i) := by
  have hgrow : ∀ (p : BitSumcheckProof) (mixes : List Fq2),
      bitFrame.Grows (rounds attempts (p.rounds.take i) >>= fun point =>
        (match p.rounds[i]? with
          | some round =>
            absorbAll [encode round.constant, encode round.quadratic] >>= fun _ =>
              checkWork round.nonce
          | none => Step.refuse) >>= fun _ =>
            (Pure.pure (mixes, point) : BitSumcheck.Step (List Fq2 × List Fq2))) :=
    fun p mixes => Frame.Grows.bind (grows_rounds attempts _) fun _ =>
      Frame.Grows.bind (grows_prepare _) fun _ => Frame.Grows.pure _
  refine Frame.Same.bind
    (same_absorbAll (by rw [List.length_map, List.length_map, Vector.length_toList,
      Vector.length_toList]))
    (fun _ => Frame.Grows.bind (recorded_challenges attempts 25).grows (hgrow proof))
    (fun _ => Frame.Grows.bind (recorded_challenges attempts 25).grows (hgrow proof'))
    fun _ _ hcolumns => ?_
  refine Frame.Same.bind (recorded_challenges attempts 25).same (hgrow proof) (hgrow proof')
    fun mixes mixes' hmixes => ?_
  refine Frame.Same.bind
    (same_rounds attempts (proof := proof.rounds.take i) (proof' := proof'.rounds.take i)
      (by rw [List.length_take, List.length_take, Nat.min_eq_left hi.le,
        Nat.min_eq_left hi'.le]))
    (fun _ => Frame.Grows.bind (grows_prepare _) fun _ => Frame.Grows.pure _)
    (fun _ => Frame.Grows.bind (grows_prepare _) fun _ => Frame.Grows.pure _)
    fun point point' hpoint => ?_
  obtain ⟨round, hround⟩ : ∃ round, proof.rounds[i]? = some round :=
    ⟨_, List.getElem?_eq_getElem hi⟩
  obtain ⟨round', hround'⟩ : ∃ round', proof'.rounds[i]? = some round' :=
    ⟨_, List.getElem?_eq_getElem hi'⟩
  rw [hround, hround']
  have hprepare : bitFrame.Same (fun _ _ => round = round')
      (absorbAll [encode round.constant, encode round.quadratic] >>= fun _ =>
        checkWork round.nonce)
      (absorbAll [encode round'.constant, encode round'.quadratic] >>= fun _ =>
        checkWork round'.nonce) := by
    refine Frame.Same.bind (same_absorbAll rfl) (fun _ => grows_checkWork _)
      (fun _ => grows_checkWork _) fun _ _ hmessages => ?_
    rw [List.cons.injEq, List.cons.injEq] at hmessages
    refine (same_checkWork round.nonce round'.nonce).mono fun _ _ hnonce => ?_
    have hconstant : round.constant = round'.constant := encode_inj trivial trivial hmessages.1
    have hquadratic : round.quadratic = round'.quadratic :=
      encode_inj trivial trivial hmessages.2.1
    cases round
    cases round'
    simp only at hconstant hquadratic hnonce
    rw [hconstant, hquadratic, hnonce]
  refine Frame.Same.bind hprepare (fun _ => Frame.Grows.pure _) (fun _ => Frame.Grows.pure _)
    fun _ _ hsame => ?_
  refine Frame.Same.pure ⟨by rw [hmixes, hpoint.1], columns_eq_of_map hcolumns, ?_⟩
  rw [List.take_add_one, List.take_add_one, hround, hround', hpoint.2, hsame]

end PQZcash.Hinoki.Composition
