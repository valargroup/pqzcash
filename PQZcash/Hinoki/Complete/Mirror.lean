import PQZcash.Hinoki.Step

/-!
# An honest prover that writes where the verifier reads

A stage of the verifier reads a stream of bytes against a transcript, and its challenges come
from the transcript, which absorbs what it reads. An honest prover therefore has to know the
transcript before it writes its next message. Here the honest prover of a stage is a step over
the verifier's own state that *writes*: where the verifier reads a message, the prover appends
the message's bytes to the state's stream and absorbs them, and where the verifier samples a
challenge, the prover does the same.

`Mirrored σ` says how a state `σ` of a stage holds its stream, and at which states an honest
prover of the stage can be stopped (a proof of work with no passing nonce, a challenge that the
verifier refuses, a limit on samples met). It is what the masked Pallas reduction's exchange and
the BitZ reduction's exchange share.

* `MirrorAt` and `Mirror` say that a prover's step is followed by the verifier's: whenever the
  prover's step accepts, it has appended some bytes to its stream, and the verifier's step, on a
  stream that starts with those bytes, accepts with the same result and leaves the same state,
  with the rest of the stream. `Mirror.bind`, `Mirror.ite`, `Mirror.forIn` and `Mirror.get_bind`
  carry it through the verifier's sequences, choices, loops and reads of the state.
* `Outcome` says that a prover's step either accepts, with a property of what it leaves, or
  stops at a state where an honest prover can be stopped (`Mirrored.stuck`). `Outcome.bind` and
  `Outcome.forIn` carry it. `Outcome.mirror` joins the two.
-/

namespace PQZcash.Hinoki.Complete

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Hinoki.Step (refuse)

/-- **A state of a stage that holds a stream**: the stream, the state with another stream, and
the states where an honest prover of the stage can be stopped. -/
class Mirrored (σ : Type) where
  /-- The stream that the state holds. -/
  bytes : σ → List UInt8
  /-- The state with another stream. -/
  withBytes : σ → List UInt8 → σ
  /-- The states where an honest prover can be stopped, for the oracles. -/
  stuck : blake3.Tables → σ → Prop

variable {σ α β : Type} [Mirrored σ] {O : blake3.Tables}

/-! ## The verifier follows the prover -/

/-- **The verifier follows the prover from a state.** Whenever the prover's step accepts from
`e`, it has appended bytes `sent` to the stream that it writes, and the verifier's step, from the
same state with a stream that starts with `sent`, accepts with the same result and leaves the
same state, with the rest of the stream. -/
def MirrorAt (O : blake3.Tables) (prover verifier : Hinoki.Step σ α) (e : σ) : Prop :=
  ∀ a e', prover.result O e = .ok (a, e') → ∃ sent : List UInt8,
    Mirrored.bytes e' = Mirrored.bytes e ++ sent ∧
      ∀ rest, verifier.result O (Mirrored.withBytes e (sent ++ rest))
        = .ok (a, Mirrored.withBytes e' rest)

/-- **The verifier follows the prover** from every state (`MirrorAt`). -/
def Mirror (O : blake3.Tables) (prover verifier : Hinoki.Step σ α) : Prop :=
  ∀ e, MirrorAt O prover verifier e

/-- A value that is returned is followed by the same value. -/
theorem Mirror.pure (O : blake3.Tables) (a : α) :
    Mirror O (Pure.pure a : Hinoki.Step σ α) (Pure.pure a) := by
  intro e b e' h
  rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨[], by simp, fun rest => rfl⟩

/-- A refusal accepts nothing, so anything follows it. -/
theorem Mirror.refuse (O : blake3.Tables) (verifier : Hinoki.Step σ α) :
    Mirror O (refuse : Hinoki.Step σ α) verifier := by
  intro e a e' h
  rw [Step.result_refuse] at h
  exact absurd h (by simp)

/-- **Two steps in sequence are followed** by two steps in sequence that follow them. -/
theorem Mirror.bind {p v : Hinoki.Step σ α} {q w : α → Hinoki.Step σ β}
    (hp : Mirror O p v) (hq : ∀ a, Mirror O (q a) (w a)) : Mirror O (p >>= q) (v >>= w) := by
  intro e b e2 h
  obtain ⟨a, e1, h1, h2⟩ := Step.of_result_bind h
  obtain ⟨sent1, hbytes1, hv⟩ := hp e a e1 h1
  obtain ⟨sent2, hbytes2, hw⟩ := hq a e1 b e2 h2
  refine ⟨sent1 ++ sent2, by rw [hbytes2, hbytes1, List.append_assoc], fun rest => ?_⟩
  rw [Step.result_bind, List.append_assoc, hv]
  exact hw rest

/-- A choice between two steps is followed by the same choice between two that follow them. -/
theorem Mirror.ite {c : Prop} [Decidable c] {p p' v v' : Hinoki.Step σ α} (hp : Mirror O p v)
    (hp' : Mirror O p' v') : Mirror O (if c then p else p') (if c then v else v') := by
  split
  · exact hp
  · exact hp'

/-- **A loop is followed** by the same loop of steps that follow its turns. -/
theorem Mirror.forIn {γ : Type} (l : List γ) {f g : γ → β → Hinoki.Step σ (ForInStep β)}
    (h : ∀ x b, Mirror O (f x b) (g x b)) (init : β) :
    Mirror O (ForIn.forIn l init f) (ForIn.forIn l init g) := by
  induction l generalizing init with
  | nil => exact Mirror.pure O init
  | cons x l ih =>
    rw [List.forIn_cons, List.forIn_cons]
    refine Mirror.bind (h x init) fun r => ?_
    cases r with
    | done b => exact Mirror.pure O b
    | yield b => exact ih b

/-- A loop over a range of numbers is followed by the same loop of steps that follow its turns. -/
theorem Mirror.forIn_range (range : Std.Legacy.Range)
    {f g : ℕ → β → Hinoki.Step σ (ForInStep β)} (h : ∀ x b, Mirror O (f x b) (g x b))
    (init : β) : Mirror O (ForIn.forIn range init f) (ForIn.forIn range init g) := by
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  exact Mirror.forIn _ h init

/-- **A step that reads the state is followed** by one that reads it, if what comes after
follows for every state, and the verifier's continuation does not look at the stream. -/
theorem Mirror.get_bind {q w : σ → Hinoki.Step σ α} (h : ∀ s, Mirror O (q s) (w s))
    (hw : ∀ (s : σ) (b : List UInt8), w (Mirrored.withBytes s b) = w s) :
    Mirror O (get >>= q) (get >>= w) := by
  intro e a e' hp
  rw [Step.result_bind, Step.result_get] at hp
  obtain ⟨sent, hbytes, hv⟩ := h e e a e' hp
  refine ⟨sent, hbytes, fun rest => ?_⟩
  rw [Step.result_bind, Step.result_get]
  dsimp only
  rw [hw]
  exact hv rest

/-! ## What a prover's step does -/

/-- **What a prover's step does from a state**: it accepts and what it leaves has the property
`post`, or it stops at a state where an honest prover can be stopped (`Mirrored.stuck`). -/
def Outcome (O : blake3.Tables) (prover : Hinoki.Step σ α) (e : σ) (post : α → σ → Prop) :
    Prop :=
  (∃ a e', prover.result O e = .ok (a, e') ∧ post a e')
    ∨ ∃ s, prover.result O e = .error s ∧ Mirrored.stuck O s

/-- A step that accepts with a property has that outcome. -/
theorem Outcome.of_ok {p : Hinoki.Step σ α} {e : σ} {post : α → σ → Prop} {a : α} {e' : σ}
    (h : p.result O e = .ok (a, e')) (hpost : post a e') : Outcome O p e post :=
  .inl ⟨a, e', h, hpost⟩

/-- A weaker property is an outcome too. -/
theorem Outcome.mono {p : Hinoki.Step σ α} {e : σ} {post post' : α → σ → Prop}
    (h : Outcome O p e post) (himp : ∀ a e', post a e' → post' a e') : Outcome O p e post' := by
  rcases h with ⟨a, e', hp, hpost⟩ | hstuck
  · exact .inl ⟨a, e', hp, himp a e' hpost⟩
  · exact .inr hstuck

/-- **Two steps in sequence**: if the first has an outcome with a property, and the second has one
from every state with that property, so has the sequence. -/
theorem Outcome.bind {p : Hinoki.Step σ α} {q : α → Hinoki.Step σ β} {e : σ}
    {mid : α → σ → Prop} {post : β → σ → Prop} (hp : Outcome O p e mid)
    (hq : ∀ a e', mid a e' → Outcome O (q a) e' post) : Outcome O (p >>= q) e post := by
  rcases hp with ⟨a, e1, h1, hmid⟩ | ⟨s, hs, hstuck⟩
  · rcases hq a e1 hmid with ⟨b, e2, h2, hpost⟩ | ⟨s, hs, hstuck⟩
    · exact .inl ⟨b, e2, by rw [Step.result_bind, h1]; exact h2, hpost⟩
    · exact .inr ⟨s, by rw [Step.result_bind, h1]; exact hs, hstuck⟩
  · exact .inr ⟨s, by rw [Step.result_bind, hs], hstuck⟩

/-- A step that reads the state has the outcome of what comes after, from the state. -/
theorem Outcome.get_bind {q : σ → Hinoki.Step σ α} {e : σ} {post : α → σ → Prop}
    (h : Outcome O (q e) e post) : Outcome O (get >>= q) e post := by
  rcases h with ⟨a, e', hq, hpost⟩ | ⟨s, hq, hstuck⟩
  · exact .inl ⟨a, e', by rw [Step.result_bind, Step.result_get]; exact hq, hpost⟩
  · exact .inr ⟨s, by rw [Step.result_bind, Step.result_get]; exact hq, hstuck⟩

/-- **A loop**: if each turn, from a state with the property `P` of the elements passed so far,
goes on with the property of one more, the loop has the property of all of them. -/
theorem Outcome.forIn {γ : Type} (P : List γ → β → σ → Prop)
    (f : γ → β → Hinoki.Step σ (ForInStep β)) (l : List γ)
    (hstep : ∀ (passed : List γ) (x : γ) (b : β) (s : σ),
      (∃ rest, l = passed ++ x :: rest) → P passed b s →
      Outcome O (f x b) s fun r s' => ∃ b', r = .yield b' ∧ P (passed ++ [x]) b' s')
    {init : β} {s : σ} (h0 : P [] init s) :
    Outcome O (ForIn.forIn l init f) s (P l) := by
  suffices hgen : ∀ (passed rest : List γ), l = passed ++ rest → ∀ (b : β) (s : σ),
      P passed b s → Outcome O (ForIn.forIn rest b f) s (P l) from hgen [] l rfl init s h0
  intro passed rest
  induction rest generalizing passed with
  | nil =>
    intro hl b s hP
    rw [List.append_nil] at hl
    subst hl
    exact .inl ⟨b, s, by rw [List.forIn_nil, Step.result_pure], hP⟩
  | cons x rest ih =>
    intro hl b s hP
    rw [List.forIn_cons]
    refine Outcome.bind (hstep passed x b s ⟨rest, hl⟩ hP) fun r s' ⟨b', hr, hP'⟩ => ?_
    subst hr
    exact ih (passed ++ [x]) (by rw [hl, List.append_assoc, List.singleton_append]) b' s' hP'

/-- A loop over a range of numbers, with the property of the numbers passed so far. -/
theorem Outcome.forIn_range (n : ℕ) (P : List ℕ → β → σ → Prop)
    (f : ℕ → β → Hinoki.Step σ (ForInStep β))
    (hstep : ∀ (passed : List ℕ) (x : ℕ) (b : β) (s : σ),
      (∃ rest, List.range' 0 n = passed ++ x :: rest) → P passed b s →
      Outcome O (f x b) s fun r s' => ∃ b', r = .yield b' ∧ P (passed ++ [x]) b' s')
    {init : β} {s : σ} (h0 : P [] init s) :
    Outcome O (ForIn.forIn [0:n] init f) s (P (List.range' 0 n)) := by
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one]
  exact Outcome.forIn P f _ hstep h0

/-- A loop over a range of numbers from `m` up to `n`, with the property of the numbers passed so
far. -/
theorem Outcome.forIn_rangeFrom (m n : ℕ) (P : List ℕ → β → σ → Prop)
    (f : ℕ → β → Hinoki.Step σ (ForInStep β))
    (hstep : ∀ (passed : List ℕ) (x : ℕ) (b : β) (s : σ),
      (∃ rest, List.range' m (n - m) = passed ++ x :: rest) → P passed b s →
      Outcome O (f x b) s fun r s' => ∃ b', r = .yield b' ∧ P (passed ++ [x]) b' s')
    {init : β} {s : σ} (h0 : P [] init s) :
    Outcome O (ForIn.forIn [m:n] init f) s (P (List.range' m (n - m))) := by
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.add_sub_cancel, Nat.div_one]
  exact Outcome.forIn P f _ hstep h0

/-- **An outcome that the verifier follows.** If a prover's step has an outcome from `e` and the
verifier follows it, then either the prover accepts, and the verifier, on a stream that starts
with what the prover sent, accepts with the prover's result and leaves its state, and the
property holds; or the prover stopped where an honest prover can be stopped. -/
theorem Outcome.mirror {p v : Hinoki.Step σ α} {e : σ} {post : α → σ → Prop}
    (h : Outcome O p e post) (hv : Mirror O p v) :
    (∃ a e' sent, p.result O e = .ok (a, e') ∧ Mirrored.bytes e' = Mirrored.bytes e ++ sent
      ∧ (∀ rest, v.result O (Mirrored.withBytes e (sent ++ rest))
        = .ok (a, Mirrored.withBytes e' rest))
      ∧ post a e')
      ∨ ∃ s, p.result O e = .error s ∧ Mirrored.stuck O s := by
  rcases h with ⟨a, e', hp, hpost⟩ | hstuck
  · obtain ⟨sent, hbytes, hrun⟩ := hv e a e' hp
    exact .inl ⟨a, e', sent, hp, hbytes, hrun, hpost⟩
  · exact .inr hstuck

end PQZcash.Hinoki.Complete
