import PQZcash.Hinoki.Soundness.Composition.Verifier.PallasRecorded
import PQZcash.Hinoki.Soundness.Join.Opening.Queries
import PQZcash.Hinoki.Soundness.Pallas.Stage

/-!
# The third stage's exchange, with its challenges as what it sampled

The lemmas of the masked Pallas exchange name the masked coefficients of the rounds of the gate
sumcheck as witnesses (`Pallas.of_gateRounds`). A class of challenges needs more: the set of a
challenge has to be fixed by the state that the challenge is sampled from. This file proves,
beside those lemmas, the gate sumcheck's part with each round as what the exchange read and
sampled.

* `result_forIn_cut` is the tool: what holds before a loop of steps and is kept by each turn
  holds after it, where a turn may use the run of the loop up to it, and that its queries are
  queries of the loop.
* `pallasChallenge_state` and `pallasGrind_state`: the state that a challenge is sampled
  from, without and with a proof of work, the challenge as the element that the answer to the
  sample gives, and the sample's query among the step's.
* `gateMessages`, `gateRound`, `gateRoundsBefore` and `gateProducts` are the parts of
  `Pallas.gateRounds`: the masked coefficients of a round, a round, the first rounds, and the
  terminal products (`gateRounds_eq`). `gateRoundPrefix` is the exchange of the gate sumcheck
  before the challenge of a round. The transcript records each (`recorded_…`).
* `GateRoundRan` says that the exchange ran a round: the part before its challenge returned
  the claim before the round, the challenges before it and its masked coefficients, and the
  challenge is the one that the state after that part gives.
* `gateRoundsBefore_sound`: the rounds are sound, with the round that went wrong as one that
  the exchange ran.
* `of_gateProducts` is what `Pallas.of_gateRounds` says of the terminal products, for the claim
  after the rounds.
* `gateRoundSetAt` is the set of a round, for the claim before it, the challenges before it
  and its masked coefficients. It has at most as many elements as the degree
  (`card_gateRoundSetAt_le`).

## What is proved, and what is not

Proved: the gate sumcheck's rounds, with the round's set as a function of what the exchange
read before the round's challenge. Not here: the lemma of `Pallas.reduce` with such a round,
which is in `PallasSacrificed.lean` with the products' own sacrifices.
-/

namespace PQZcash.Hinoki.Composition

open CompPoly CompPoly.Bytes CompPoly.DelimitedCodec CompElliptic.Fields.Pasta
open PQZcash.Fields PQZcash.Polynomial
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open Beep.Join (asked mem_asked_bind_left mem_asked_bind_right)
open Pallas (Exchange Affine)

/-! ## A loop of steps, turn by turn -/

/-- **A loop of steps, with the run up to each turn.** What holds before the loop and is kept
by each turn holds after the loop, when the loop does not refuse and no turn ends it early. A
turn may use that the loop over the elements before it left the state that the turn starts
from, and that the queries of the turn are queries of the loop. -/
theorem result_forIn_cut {σ α β : Type} {O : blake3.Tables} (P : ℕ → β → σ → Prop)
    (f : α → β → Hinoki.Step σ (ForInStep β)) (l : List α) {init : β} {s₀ : σ}
    (hstep : ∀ (k : ℕ) (hk : k < l.length) (b : β) (s : σ) (r : ForInStep β) (s' : σ),
      P k b s → (forIn (l.take k) init f).result O s₀ = .ok (b, s) →
      (f l[k] b).result O s = .ok (r, s') →
      (∀ x ∈ asked (f l[k] b) O s, x ∈ asked (forIn l init f) O s₀) →
        ∃ b', r = .yield b' ∧ P (k + 1) b' s')
    (h0 : P 0 init s₀) {b : β} {last : σ}
    (h : (forIn l init f).result O s₀ = .ok (b, last)) : P l.length b last := by
  suffices hgen : ∀ (rest passed : List α) (b' : β) (s : σ), l = passed ++ rest →
      P passed.length b' s →
      (∀ (rest' : List α) (b'' : β) (last' : σ),
        (forIn rest' b' f).result O s = .ok (b'', last') →
          (forIn (passed ++ rest') init f).result O s₀ = .ok (b'', last')) →
      (∀ (rest' : List α), ∀ x ∈ asked (forIn rest' b' f) O s,
        x ∈ asked (forIn (passed ++ rest') init f) O s₀) →
      (forIn rest b' f).result O s = .ok (b, last) → P l.length b last from
    hgen l [] init s₀ rfl h0 (fun _ _ _ h => h) (fun _ _ h => h) h
  intro rest
  induction rest with
  | nil =>
    intro passed b' s hl hP _ _ h
    rw [List.forIn_nil, Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
    rw [hl, List.append_nil, ← h.1, ← h.2]
    exact hP
  | cons a rest ih =>
    intro passed b' s hl hP hcont hasked h
    rw [List.forIn_cons] at h
    obtain ⟨r, s', hf, hrest⟩ := Step.of_result_bind h
    have hk : passed.length < l.length := by
      rw [hl, List.length_append, List.length_cons]
      omega
    have ha : l[passed.length] = a := by simp [hl]
    have htake : l.take passed.length = passed := by rw [hl, List.take_left']; rfl
    obtain ⟨b'', rfl, hP'⟩ := hstep passed.length hk b' s r s' hP
      (by
        rw [htake]
        have hrun := hcont [] b' s (by rw [List.forIn_nil, Step.result_pure])
        rwa [List.append_nil] at hrun)
      (by rw [ha]; exact hf)
      (by
        rw [ha]
        intro x hx
        have hmem := hasked (a :: rest) x (by rw [List.forIn_cons]; exact mem_asked_bind_left hx)
        rwa [← hl] at hmem)
    refine ih (passed ++ [a]) b'' s' (by rw [hl, List.append_assoc]; rfl)
      (by rw [List.length_append]; exact hP') ?_ ?_ hrest
    · intro rest' b3 last' hrun
      rw [List.append_assoc]
      refine hcont (a :: rest') b3 last' ?_
      rw [List.forIn_cons, Step.result_bind, hf]
      exact hrun
    · intro rest' x hx
      rw [List.append_assoc]
      refine hasked (a :: rest') x ?_
      rw [List.forIn_cons]
      exact mem_asked_bind_right hf hx

/-! ## The state of a challenge -/

/-- A step that reads the state asks what the step for that state asks. -/
theorem asked_get_bind {σ α : Type} (k : σ → Hinoki.Step σ α) (O : blake3.Tables) (s : σ) :
    asked (get >>= k) O s = asked (k s) O s := by
  rw [Beep.Join.asked_bind, Step.result_get]
  rfl

/-- **The state that a challenge is sampled from, with its query.** A challenge of the
exchange is the element that the answer to the sample at the exchange's transcript gives, the
transcript's history is a start of the history that the challenge leaves, and the sample's
query is the one that the challenge asks. -/
theorem pallasChallenge_state (O : blake3.Tables) {e last : Exchange} {x : Fp}
    (h : Pallas.challenge.result O e = .ok (x, last)) :
    x = pallasOfBlock (O .transcript (e.transcript.sampleQuery 64))
      ∧ e.transcript.history <+: last.transcript.history
      ∧ (⟨.transcript, e.transcript.sampleQuery 64⟩ : blake3.Query)
        ∈ asked Pallas.challenge O e := by
  rw [result_challenge, Except.ok.injEq, Prod.mk.injEq] at h
  refine ⟨h.1.symm, ?_, ?_⟩
  · rw [← h.2]
    exact List.prefix_append _ _
  · change _ ∈ [(⟨.transcript, e.transcript.sampleQuery 64⟩ : blake3.Query)]
    exact List.mem_singleton_self _

/-- **The state that a challenge behind a proof of work is sampled from, with its query.**
There is a state `t`, which is the exchange's transcript with the two entries of the work,
the sampled seed and the nonce, such that the challenge is the element that the answer to the
sample at `t` gives. The history of `t` is a start of the history that the step leaves, and
the sample's query is one of the step's. -/
theorem pallasGrind_state {O : blake3.Tables} {e last : Exchange} {x : Fp}
    (h : Pallas.grind.result O e = .ok (x, last)) :
    ∃ (entries : List Transcript.Entry) (t : Transcript), entries.length = 2
      ∧ t = ⟨e.transcript.context, e.transcript.history ++ entries⟩
      ∧ x = pallasOfBlock (O .transcript (t.sampleQuery 64))
      ∧ t.history <+: last.transcript.history
      ∧ (⟨.transcript, t.sampleQuery 64⟩ : blake3.Query) ∈ asked Pallas.grind O e := by
  have hasked : ∀ (nonce rest : List UInt8) (transcript : Transcript) (state : Exchange),
      readBytes 8 e.bytes = some (nonce, rest) →
      (liftM (e.transcript.checkCircuitWork (UInt64.ofNat (ofListLE nonce)))
        : Pallas.Step (Option Transcript)).result O e = .ok (some transcript, e) →
      (set { e with bytes := rest, transcript := transcript } : Pallas.Step PUnit).result O e
        = .ok (PUnit.unit, state) →
      ∀ x ∈ asked Pallas.challenge O state, x ∈ asked Pallas.grind O e := by
    intro nonce rest transcript state hread hlift hset x hx
    unfold Pallas.grind
    rw [asked_get_bind]
    simp only [hread]
    exact mem_asked_bind_right hlift (mem_asked_bind_right hset hx)
  unfold Pallas.grind at h
  rw [Step.result_bind, Step.result_get] at h
  dsimp only at h
  split at h
  · rename_i nonce rest hread
    obtain ⟨checked, state, hlift, h⟩ := Step.of_result_bind h
    have hlift' : (Except.ok ((e.transcript.checkCircuitWork
        (UInt64.ofNat (ofListLE nonce))).runTables O, e)
        : Except Exchange (Option Transcript × Exchange)) = .ok (checked, state) := by
      rw [← hlift]
      exact (Pallas.result_lift (O := O) _ e).symm
    rw [Except.ok.injEq, Prod.mk.injEq] at hlift'
    obtain ⟨hchecked, rfl⟩ := hlift'
    cases checked with
    | some transcript =>
      obtain ⟨_, state, hset, hchallenge⟩ := Step.of_result_bind h
      have hset' := hset
      rw [Pallas.result_set, Except.ok.injEq, Prod.mk.injEq] at hset'
      obtain ⟨hx, hgrows, hquery⟩ := pallasChallenge_state O hchallenge
      obtain ⟨ht, -, -⟩ := Transcript.of_checkCircuitWork hchecked
      refine ⟨[.sampled ((e.transcript.sample 32).runTables O).1.toList,
        .absorbed (encodeU64 (UInt64.ofNat (ofListLE nonce)).toNat)], transcript, rfl, ?_, ?_,
        ?_, ?_⟩
      · rw [ht]
        change (⟨_, _ ++ [_] ++ [_]⟩ : Transcript) = _
        rw [List.append_assoc]
        rfl
      · rw [hx, ← hset'.2]
      · rw [← hset'.2] at hgrows
        exact hgrows
      · have hmem := hasked nonce rest transcript state hread hlift hset _ hquery
        rw [← hset'.2] at hmem
        exact hmem
    | none =>
      obtain ⟨sampled, state', -, hthrow⟩ := Step.of_result_bind h
      rw [Pallas.result_throw] at hthrow
      exact absurd hthrow (by simp)
  · rw [Step.result_refuse] at h
    exact absurd h (by simp)

/-! ## The parts of the gate sumcheck -/

/-- **The masked coefficients of a round of the gate sumcheck**: as many messages as the
degree of the sumcheck. -/
def gateMessages (r : Relation) : Pallas.Step (Array Affine) :=
  forIn (List.range' 0 r.gateDegree) (#[] : Array Affine) fun _ found =>
    Pallas.message >>= fun sent => Pure.pure (ForInStep.yield (found.push sent))

/-- **A round of the gate sumcheck**, as a turn of the loop of `Pallas.gateRounds`, from the
claim before it and the challenges of the rounds before: it reads the round's masked
coefficients, samples the challenge behind its proof of work, and leaves the claim after the
round and the challenges with its own. -/
def gateRound (r : Relation) (state : Affine × Array Fp) :
    Pallas.Step (ForInStep (Affine × Array Fp)) :=
  gateMessages r >>= fun masked =>
    Pallas.grind >>= fun coordinate =>
      (forIn (List.drop 1 masked.toList)
          ((state.1.scale coordinate).addScaled (masked[0]?.getD (Affine.public 0))
            (1 - 2 * coordinate), coordinate * coordinate)
          fun coefficient s =>
            (Pure.pure (ForInStep.yield
              (s.1.addScaled coefficient (s.2 - coordinate), s.2 * coordinate))
              : Pallas.Step (ForInStep (Affine × Fp))))
        >>= fun folded => Pure.pure (ForInStep.yield (folded.1, state.2.push coordinate))

/-- **The first `i` rounds of the gate sumcheck**, from the claim `claim`. The result is the
claim after them and their challenges. -/
def gateRoundsBefore (r : Relation) (claim : Affine) (i : ℕ) :
    Pallas.Step (Affine × Array Fp) :=
  forIn (List.range' 0 i) (claim, (#[] : Array Fp)) fun _ state => gateRound r state

/-- **The terminal products of the gate sumcheck**, after its rounds: the prover sends the
values of the forms at the point, masked, the products of each group's forms are taken with
triples, and their sum has to be the claim after the rounds. -/
def gateProducts (r : Relation) (state : Affine × Array Fp) :
    Pallas.Step (List Fp × Array Affine) :=
  (forIn r.gateDegrees ((#[] : Array Affine), Affine.public 0) fun degree found =>
      Pallas.message >>= fun product =>
        (forIn (List.range' 1 (degree - 1)) (found.1.push product, product) fun _ inner =>
            Pallas.message >>= fun factor =>
              Pallas.mul inner.2 factor >>= fun multiplied =>
                Pure.pure (ForInStep.yield (inner.1.push factor, multiplied)))
          >>= fun inner => Pure.pure (ForInStep.yield (inner.1, found.2.addScaled inner.2 1)))
    >>= fun found =>
      Pallas.constrain (found.2.addScaled state.1 (-1)) >>= fun _ =>
        Pure.pure (state.2.toList, found.1)

/-- **The gate sumcheck is its rounds and then its terminal products.** -/
theorem gateRounds_eq (r : Relation) (claim : Affine) :
    Pallas.gateRounds r claim = gateRoundsBefore r claim r.gateRounds >>= gateProducts r := by
  unfold Pallas.gateRounds gateRoundsBefore gateProducts gateRound gateMessages
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one]

/-- The exchange of the gate sumcheck before the challenge of round `i`: the rounds before,
and the round's masked coefficients. It returns the claim before the round with the challenges
before it, and the coefficients. -/
def gateRoundPrefix (r : Relation) (claim : Affine) (i : ℕ) :
    Pallas.Step ((Affine × Array Fp) × Array Affine) :=
  gateRoundsBefore r claim i >>= fun state =>
    gateMessages r >>= fun masked => Pure.pure (state, masked)

/-- The masked coefficients of a round are recorded. -/
theorem recorded_gateMessages (r : Relation) : pallasFrame.Recorded (gateMessages r) := by
  unfold gateMessages
  pallas_recorded

/-- A round of the gate sumcheck is recorded. -/
theorem recorded_gateRound (r : Relation) (state : Affine × Array Fp) :
    pallasFrame.Recorded (gateRound r state) := by
  unfold gateRound
  refine (recorded_gateMessages r).bind fun _ => ?_
  pallas_recorded

/-- The first rounds of the gate sumcheck are recorded. -/
theorem recorded_gateRoundsBefore (r : Relation) (claim : Affine) (i : ℕ) :
    pallasFrame.Recorded (gateRoundsBefore r claim i) :=
  Frame.Recorded.forIn _ (fun _ state => recorded_gateRound r state) _

/-- The exchange of the gate sumcheck before the challenge of a round is recorded. -/
theorem recorded_gateRoundPrefix (r : Relation) (claim : Affine) (i : ℕ) :
    pallasFrame.Recorded (gateRoundPrefix r claim i) :=
  (recorded_gateRoundsBefore r claim i).bind fun _ =>
    (recorded_gateMessages r).bind fun _ => Frame.Recorded.pure _

/-- The terminal products of the gate sumcheck are recorded. -/
theorem recorded_gateProducts (r : Relation) (state : Affine × Array Fp) :
    pallasFrame.Recorded (gateProducts r state) := by
  unfold gateProducts
  pallas_recorded

/-! ## The rounds, as what the exchange ran -/

section Rounds

variable {O : blake3.Tables} {r : Relation}

/-- The masked coefficients of a round are as many as the degree, and reading them leaves the
products, the layout and the forms. -/
theorem of_gateMessages {e last : Exchange} {masked : Array Affine}
    (h : (gateMessages r).result O e = .ok (masked, last)) :
    Pallas.Reads e last ∧ masked.size = r.gateDegree := by
  unfold gateMessages at h
  have hcount := Pallas.result_forIn
    (P := fun passed (masked : Array Affine) (state : Exchange) => Pallas.Reads e state
      ∧ masked.size = passed.length) _ _ ?_ ?_ h
  · rw [List.length_range'] at hcount
    exact hcount
  · intro passed a found state res last ⟨hr, hfound⟩ hres
    obtain ⟨sent, state', hmessage, hres⟩ := Step.of_result_bind hres
    rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at hres
    exact ⟨_, hres.1.symm, by rw [← hres.2]; exact hr.trans (Pallas.reads_of_message hmessage),
      by rw [Array.size_push, hfound, List.length_append]; rfl⟩
  · exact ⟨.refl e, rfl⟩

/-- **What a round of the gate sumcheck does**: it reads its masked coefficients, samples its
challenge behind a proof of work, and leaves the claim after the round
(`Pallas.roundClaim`) and the challenges with its own. -/
theorem of_gateRound {e last : Exchange} {state : Affine × Array Fp}
    {res : ForInStep (Affine × Array Fp)}
    (h : (gateRound r state).result O e = .ok (res, last)) :
    ∃ (masked : Array Affine) (mid : Exchange) (x : Fp),
      (gateMessages r).result O e = .ok (masked, mid)
        ∧ Pallas.grind.result O mid = .ok (x, last)
        ∧ res = .yield (Pallas.roundClaim state.1 masked x, state.2.push x) := by
  unfold gateRound at h
  obtain ⟨masked, s1, hmessages, h⟩ := Step.of_result_bind h
  obtain ⟨x, s2, hgrind, h⟩ := Step.of_result_bind h
  obtain ⟨folded, s3, hfold, h⟩ := Step.of_result_bind h
  rw [Pallas.result_forIn_pure, Except.ok.injEq, Prod.mk.injEq] at hfold
  rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
  refine ⟨masked, s1, x, hmessages, ?_, ?_⟩
  · rw [← h.2, ← hfold.2]
    exact hgrind
  · rw [← h.1, ← hfold.1]
    rfl

/-- The first `n` rounds of the gate sumcheck sample `n` challenges, and leave the products,
the layout and the forms. -/
theorem of_gateRoundsBefore {claim : Affine} {n : ℕ} {e last : Exchange}
    {found : Affine × Array Fp}
    (h : (gateRoundsBefore r claim n).result O e = .ok (found, last)) :
    found.2.size = n ∧ Pallas.Reads e last := by
  unfold gateRoundsBefore at h
  have hloop := Pallas.result_forIn
    (P := fun passed (b : Affine × Array Fp) (s : Exchange) => b.2.size = passed.length
      ∧ Pallas.Reads e s) _ _ ?_ ?_ h
  · rw [List.length_range'] at hloop
    exact hloop
  · intro passed a b s res s' ⟨hsize, hreads⟩ hres
    obtain ⟨masked, mid, x, hmessages, hgrind, rfl⟩ := of_gateRound hres
    exact ⟨_, rfl, by rw [Array.size_push, hsize, List.length_append]; rfl,
      (hreads.trans (of_gateMessages hmessages).1).trans (Pallas.reads_of_grind hgrind)⟩
  · exact ⟨rfl, .refl e⟩

/-- **Round `i` of the gate sumcheck, as the exchange ran it** from `e`, for the claim `claim`.
The part of the gate sumcheck before the round's challenge accepted: `state` is the claim
before the round with the challenges before it, and `masked` are the round's coefficients. The
challenge `x` is the one that the state after them gives, behind its proof of work. Its
queries are among `queries`, and the history after it is a start of the history of `last`. -/
def GateRoundRan (r : Relation) (claim : Affine) (O : blake3.Tables) (e last : Exchange)
    (queries : List blake3.Query) (i : ℕ) (state : Affine × Array Fp) (masked : Array Affine)
    (x : Fp) : Prop :=
  ∃ mid after : Exchange,
    (gateRoundPrefix r claim i).result O e = .ok ((state, masked), mid)
      ∧ Pallas.grind.result O mid = .ok (x, after)
      ∧ after.transcript.history <+: last.transcript.history
      ∧ (∀ q ∈ asked Pallas.grind O mid, q ∈ queries)
      ∧ state.2.size = i ∧ masked.size = r.gateDegree

/-- A round that the exchange ran, for a later state and more queries. -/
theorem GateRoundRan.mono {claim : Affine} {e last last' : Exchange}
    {queries queries' : List blake3.Query} {i : ℕ} {state : Affine × Array Fp}
    {masked : Array Affine} {x : Fp}
    (h : GateRoundRan r claim O e last queries i state masked x)
    (hlast : last.transcript.history <+: last'.transcript.history)
    (hqueries : ∀ q ∈ queries, q ∈ queries') :
    GateRoundRan r claim O e last' queries' i state masked x := by
  obtain ⟨mid, after, hran, hgrind, hafter, hasked, hsize, hmasked⟩ := h
  exact ⟨mid, after, hran, hgrind, hafter.trans hlast, fun q hq => hqueries q (hasked q hq),
    hsize, hmasked⟩

/-- **The rounds of the gate sumcheck are sound, with the round that went wrong as what the
exchange ran.** Fix the pads and the honest side of a sumcheck of a sum, with at least `n`
rounds. If the claim after the first `n` rounds of the gate sumcheck has, at the pads, the true
value after their challenges, then *either* the claim that the rounds took has the true value,
*or* for some round: the challenge that the exchange sampled is a point where the polynomial
that the round sent agrees with the honest one without being it. The polynomial is the one of
the claim before the round and of the round's masked coefficients, as the exchange had and read
them. -/
theorem gateRoundsBefore_sound {d : ℕ} (S : Sumcheck Fp d) (hS : S.IsSum) (pads : ℕ → Fp)
    {claim : Affine} {n : ℕ} (hn : n ≤ S.rounds) {e last : Exchange}
    {found : Affine × Array Fp}
    (h : (gateRoundsBefore r claim n).result O e = .ok (found, last))
    (hfound : found.1.eval pads = S.claim found.2.toList) :
    claim.eval pads = S.claim []
      ∨ ∃ i < n, ∃ (state : Affine × Array Fp) (masked : Array Affine) (x : Fp),
        GateRoundRan r claim O e last (asked (gateRoundsBefore r claim n) O e) i state masked x
          ∧ x ∈ agreeSet
            (Pallas.sentPolynomial (state.1.eval pads) (masked.toList.map (·.eval pads)))
            (S.poly state.2.toList) := by
  have hloop := result_forIn_cut (O := O)
    (P := fun k (b : Affine × Array Fp) (s : Exchange) => b.2.size = k
      ∧ (b.1.eval pads = S.claim b.2.toList → claim.eval pads = S.claim []
        ∨ ∃ i < k, ∃ (state : Affine × Array Fp) (masked : Array Affine) (x : Fp),
          GateRoundRan r claim O e s (asked (gateRoundsBefore r claim n) O e) i state masked x
            ∧ x ∈ agreeSet
              (Pallas.sentPolynomial (state.1.eval pads) (masked.toList.map (·.eval pads)))
              (S.poly state.2.toList)))
    (fun _ state => gateRound r state) (List.range' 0 n) ?_ ?_ h
  · rw [List.length_range'] at hloop
    exact hloop.2 hfound
  · intro k hk b s res s' ⟨hsize, hsound⟩ hbefore hturn hasks
    rw [List.length_range'] at hk
    have hbefore' : (gateRoundsBefore r claim k).result O e = .ok (b, s) := by
      rw [List.take_range'_of_length_ge hk.le] at hbefore
      exact hbefore
    obtain ⟨masked, mid, x, hmessages, hgrind, rfl⟩ := of_gateRound hturn
    have hgrows : s.transcript.history <+: s'.transcript.history :=
      ((recorded_gateRound r b).grows O s _ s' hturn).2
    refine ⟨_, rfl, by rw [Array.size_push, hsize], fun hnext => ?_⟩
    dsimp only at hnext
    rw [Pallas.eval_roundClaim, Array.toList_push] at hnext
    have hrs : b.2.toList.length < S.rounds := by
      rw [Array.length_toList, hsize]
      omega
    rcases S.round_of_sum hS hrs (Pallas.sentPolynomial_zero_add_one _ _) hnext with
      hclaim | hmem
    · rcases hsound hclaim with hfirst | ⟨i, hi, state, masked', x', hran, hx'⟩
      · exact .inl hfirst
      · exact .inr ⟨i, by omega, state, masked', x', hran.mono hgrows fun _ hq => hq, hx'⟩
    · refine .inr ⟨k, by omega, b, masked, x, ⟨mid, s', ?_, hgrind, List.prefix_refl _,
        fun q hq => hasks q ?_, hsize, (of_gateMessages hmessages).2⟩, hmem⟩
      · unfold gateRoundPrefix
        rw [Step.result_bind, hbefore']
        dsimp only
        rw [Step.result_bind, hmessages]
        rfl
      · unfold gateRound
        exact mem_asked_bind_right hmessages (mem_asked_bind_left hq)
  · exact ⟨rfl, fun hfirst => .inl hfirst⟩

end Rounds

/-! ## The terminal products -/

/-- **What the terminal products of the gate sumcheck do**, for the claim after the rounds:
what `Pallas.of_gateRounds` says of them. The point is the challenges of the rounds. The
factors come in groups, one for each terminal product. The last form that is added to those
that have to be zero is the sum of the terminal products less the claim after the rounds. If
the forms before that one hold of the pads and the triples of the products are right, the sum
of the terminal products is the sum of the products of the groups' values. -/
theorem of_gateProducts {O : blake3.Tables} {r : Relation} {state : Affine × Array Fp}
    {e last : Exchange} {point : List Fp} {factors : Array Affine}
    (h : (gateProducts r state).result O e = .ok ((point, factors), last)) :
    ∃ (terminal : Affine) (groups : List (List Affine)) (before : Exchange),
      point = state.2.toList
        ∧ factors.toList = groups.flatten
        ∧ groups.map List.length = r.gateDegrees.map (fun degree => 1 + (degree - 1))
        ∧ Pallas.Multiplied e before
        ∧ last.checks = before.checks.push (terminal.addScaled state.1 (-1))
        ∧ last.products = before.products ∧ last.layout = before.layout
        ∧ ∀ pads, before.Holds pads →
          Pallas.TriplesAt e.layout pads e.products before.products →
            terminal.eval pads
              = (groups.map fun group => (group.map (·.eval pads)).prod).sum := by
  unfold gateProducts at h
  obtain ⟨⟨found, terminal⟩, before, hterminal, h⟩ := Step.of_result_bind h
  obtain ⟨u, state', hconstrain, h⟩ := Step.of_result_bind h
  rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
  obtain ⟨⟨hpoint, hfactors⟩, hlast⟩ := h
  have hc := Pallas.of_constrain hconstrain
  rw [hlast] at hc
  dsimp only at hc hpoint hfactors
  have hproducts := Pallas.result_forIn
    (P := fun passed (b : Array Affine × Affine) (s : Exchange) => Pallas.Multiplied e s
      ∧ ∃ groups : List (List Affine), b.1.toList = groups.flatten
        ∧ groups.map List.length = passed.map (fun degree => 1 + (degree - 1))
        ∧ ∀ pads, s.Holds pads → Pallas.TriplesAt e.layout pads e.products s.products →
          b.2.eval pads = (groups.map fun group => (group.map (·.eval pads)).prod).sum)
    _ _ ?_ ?_ hterminal
  · obtain ⟨hmult, groups, hflat, hlengths, hvalue⟩ := hproducts
    dsimp only at hflat hvalue
    exact ⟨terminal, groups, before, hpoint.symm, by rw [← hfactors, hflat], hlengths, hmult,
      hc.1, hc.2.2.1, hc.2.2.2, hvalue⟩
  · intro passed degree b s res s' ⟨hmult, groups, hflat, hlengths, hvalue⟩ hres
    obtain ⟨first, g0, hfirst, hres⟩ := Step.of_result_bind hres
    obtain ⟨inner, s3, hinner, hres⟩ := Step.of_result_bind hres
    rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at hres
    have hreads' := Pallas.reads_of_message hfirst
    have hgroup := Pallas.result_forIn
      (P := fun passed (c : Array Affine × Affine) (state : Exchange) =>
        Pallas.Multiplied g0 state
        ∧ ∃ rest : List Affine, rest.length = passed.length
          ∧ c.1.toList = b.1.toList ++ first :: rest
          ∧ ∀ pads, state.Holds pads →
            Pallas.TriplesAt g0.layout pads g0.products state.products →
              c.2.eval pads = ((first :: rest).map (·.eval pads)).prod) _ _ ?_ ?_ hinner
    · obtain ⟨hmult', rest, hrest, hlist, hproduct⟩ := hgroup
      rw [List.length_range'] at hrest
      have hstep : Pallas.Multiplied s s3 := (Pallas.Multiplied.of_reads hreads').trans hmult'
      refine ⟨_, hres.1.symm, ?_, groups ++ [first :: rest], ?_, ?_, ?_⟩
      · rw [← hres.2]
        exact hmult.trans hstep
      · dsimp only
        rw [hlist, hflat]
        simp
      · rw [List.map_append, List.map_append, hlengths, List.map_singleton,
          List.map_singleton, List.length_cons, hrest, Nat.add_comm]
      · intro pads hholds htriples
        dsimp only
        rw [← hres.2] at hholds htriples
        rw [Pallas.Affine.eval_addScaled,
          hvalue pads (hstep.holds hholds) (htriples.mono le_rfl hstep.products),
          hproduct pads hholds (by
            rw [hreads'.layout, hmult.layout, hreads'.products]
            exact htriples.mono hmult.products le_rfl)]
        simp
    · intro passed' a c state res state' ⟨hm, rest, hrest, hlist, hproduct⟩ hres
      obtain ⟨factor, t1, hfactor, hres⟩ := Step.of_result_bind hres
      obtain ⟨multiplied, t2, hmul, hres⟩ := Step.of_result_bind hres
      rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at hres
      have hr := Pallas.reads_of_message hfactor
      obtain ⟨hcount, -, -, hvalue', -⟩ := Pallas.of_mul hmul
      have hm1 : Pallas.Multiplied state t1 := .of_reads hr
      have hm2 : Pallas.Multiplied t1 t2 := .of_mul hmul
      refine ⟨_, hres.1.symm, ?_, rest ++ [factor], ?_, ?_, ?_⟩
      · rw [← hres.2]
        exact (hm.trans hm1).trans hm2
      · rw [List.length_append, List.length_append, hrest]
        rfl
      · dsimp only
        rw [Array.toList_push, hlist]
        simp
      · intro pads hholds htriples
        dsimp only
        rw [← hres.2] at hholds htriples
        have hbefore := hproduct pads ((hm1.trans hm2).holds hholds)
          (htriples.mono le_rfl (hm1.trans hm2).products)
        have htriple : Pallas.TripleAt pads (t1.layout.productStart t1.products) := by
          rw [hr.layout, hm.layout]
          exact htriples _ (by rw [hr.products]; exact hm.products) (by omega)
        rw [hvalue' pads hholds htriple, hbefore]
        simp [mul_assoc]
    · exact ⟨.refl g0, [], rfl, by simp, fun pads _ _ => by simp⟩
  · exact ⟨.refl e, [], rfl, rfl, fun pads _ _ => by simp [Pallas.Affine.eval_public]⟩

/-! ## The set of a round -/

open Pallas in
/-- **The set of a round of the gate sumcheck**, for the values of the slots, the pads, the
batch, the claim before the round, the challenges of the rounds before and the round's masked
coefficients: the points where the polynomial that the round sent agrees with the round's
polynomial of the gate's tables without being it. -/
noncomputable def gateRoundSetAt (r : Relation) (batch : Batch)
    (tables : Relation.Selection → SelectionTables) (slots pads : ℕ → Fp) (claim : Affine)
    (earlier : List Fp) (masked : Array Affine) : Finset Fp :=
  agreeSet (sentPolynomial (claim.eval pads) (masked.toList.map (·.eval pads)))
    ((tablesSumcheck r.gateRounds r.gateDegree (gateTables r batch.equations tables slots)
      (length_le_gateDegree r batch.equations tables slots)).poly earlier)

open Pallas in
/-- **A round's set has at most as many elements as the degree of the gate sumcheck**, for a
round of the sumcheck with at most that many masked coefficients. -/
theorem card_gateRoundSetAt_le (r : Relation) (batch : Batch)
    (tables : Relation.Selection → SelectionTables) (slots pads : ℕ → Fp) (claim : Affine)
    {earlier : List Fp} (hearlier : earlier.length < r.gateRounds) {masked : Array Affine}
    (hmasked : masked.size ≤ r.gateDegree) :
    (gateRoundSetAt r batch tables slots pads claim earlier masked).card ≤ r.gateDegree :=
  Sumcheck.card_agreeSet_poly_le _ hearlier
    (natDegree_sentPolynomial_le _ _ (le_trans (by norm_num) (two_le_gateDegree r))
      (by rw [List.length_map, Array.length_toList]; exact hmasked))

end PQZcash.Hinoki.Composition
