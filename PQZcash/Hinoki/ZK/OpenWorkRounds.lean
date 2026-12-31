module

public import PQZcash.Hinoki.ZK.Blake2sOpenBridge
public import PQZcash.Hinoki.ZK.SearchTape

@[expose] public section

/-!
# The interactive statement with the answers of the searches

The retry theorem for a transcript with proofs of work has the hypothesis `hint`, the interactive
statement for a prover whose stages have searches as rounds: a simulator must give the lead blocks
of every step, and the seed, the rejected answers and the accepted answer of every search. This file
proves `hint` for a prover with searches from `hint` for the prover without them.

## The prover with searches

Take a prover of a layout by rules, given by its columns, messages and positions, with stop rules
`S`. For three schedules `st₁`, `st₂`, `st₃` (`List (WStep Block)`):

* `weaveProver₃` has the same columns and positions, read at the blocks of the `coin` rounds
  (`coinsOf`). Its message at the first round of a `coin` step is the message of the prover
  without searches at these blocks, and its message at the later rounds of the step and in a
  search is empty (`workMsg`). A search reads no witness: its queries are fixed by the layout
  from the transcript so far.
* `weaveRules` are its stop rules: `stopWith` over the stop rules of `S`, on tapes of
  `S.N + K` blocks. The attempt goes on after a stage that ended in order (`stageOk`) if `S`
  goes on. The third stage does not run after a second stage with a search at its cap or open.
* `workGood` is the public test: the three stages ended in order, for tapes of `K₁`, `K₂` and
  `K₃` blocks, and the test `g` passes.

## The simulator

`weaveView` takes a view of the prover without searches and three tapes for the searches. It
weaves the blocks of each stage (`weave`): the blocks of the view at the `coin` rounds, and
blocks of the tape for the lead blocks of each step and for the seed and the answers of each
search, cut where the schedule accepts or reaches the cap. It returns no view if a stage did
not end in order. It reads no witness. `weaveSim` is `weaveView` after a simulator of the
prover without searches.

## Results

* `openView_weave_forget_eq`: what `forgetView` keeps of the view of an attempt of
  `weaveProver₃` has the law of `weaveView`, on three independent uniform tapes, of what it
  keeps of the view of an attempt of the prover without searches. The tapes are split by
  `openTapes_merge_map` and the consumed blocks computed by `cutTape_merge_eq_weave`.
* `hint_weave`: the interactive statement with searches from the one without, with the same
  error.

## The four conditions

Four conditions make uniform blocks cut at the stop rule all that the simulator needs. Here:

1. The public test fails on a view with a search at its cap: `stageOk` in `workGood`.
2. The tape has a block for every cap: not needed for this statement. A stage that runs out of
   blocks for its searches does not end in order. The condition is needed for completeness
   only.
3. The prover reads the blocks of the `coin` rounds only, and its message in a search is
   empty: the definition of `weaveProver₃`.
4. The stop rules are those of the schedule and of the prover without searches on the blocks
   of the `coin` rounds, and the third stage does not run after a second stage that ended at a
   cap or in a search: the definition of `weaveRules`.

One condition is new: `hg`, the test `g` of a woven view is the test of the view without
searches. It holds for a test that reads the positions and columns of a view.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp PQZcash.Fields CompPoly
open MeasureTheory
open scoped ENNReal

/-! ## The messages of a stage with searches -/

section Messages

/-- The messages of two provers that agree before every block are equal. -/
theorem msgsFrom_congr {f g : List Block → List UInt8} : ∀ (bs pre : List Block),
    (∀ i < bs.length, f (pre ++ bs.take i) = g (pre ++ bs.take i)) →
      msgsFrom f pre bs = msgsFrom g pre bs
  | [], _, _ => rfl
  | b :: bs, pre, h => by
    have h0 := h 0 (by simp)
    simp only [List.take_zero, List.append_nil] at h0
    have ih := msgsFrom_congr bs (pre ++ [b]) fun i hi => by
      have := h (i + 1) (by simpa using hi)
      simpa [List.append_assoc] using this
    rw [msgsFrom, msgsFrom, h0, ih]

/-- The message of a round of a stage with searches: the message `msg` of the prover without
searches at the blocks of the `coin` rounds at the gate of a `coin` step, and the empty message
at the later rounds of the step and in a search. -/
def workMsg (steps : List (WStep Block)) (msg : List Block → List UInt8) (bs : List Block) :
    List UInt8 :=
  if gateDue (wrun steps bs) then msg (coinsOf steps bs) else []

/-- A message of a stage with searches is shorter than `2 ^ 64` bytes when every message `msg`
of the prover without searches is: it is one of those messages or empty. `WorkChainsShape`
passes this bound on the messages of `weaveProver₃` to `openShape`. -/
theorem length_workMsg_lt {steps : List (WStep Block)} {msg : List Block → List UInt8}
    (h : ∀ c, (msg c).length < 2 ^ 64) (bs : List Block) :
    (workMsg steps msg bs).length < 2 ^ 64 := by
  unfold workMsg
  split_ifs
  · exact h _
  · simp

/-- The messages of a stage with searches on the blocks `bs`, from the messages `ms` of its
`coin` rounds in order. -/
def weaveMsgs (steps : List (WStep Block)) (ms : List (List UInt8)) (bs : List Block) :
    List (List UInt8) :=
  msgsFrom (workMsg steps fun c => ms.getD c.length []) [] bs

/-- The messages of a prover with searches are woven from the messages of the prover without
searches on the blocks of the `coin` rounds, if the blocks do not end inside a `coin` step. A
step that was begun and has not given its block has a message that the prover without searches
has not sent. -/
theorem msgsFrom_workMsg (steps : List (WStep Block)) (msg : List Block → List UInt8)
    (bs : List Block) (hin : inCoin (wrun steps bs) = false) :
    msgsFrom (workMsg steps msg) [] bs =
      weaveMsgs steps (msgsFrom msg [] (coinsOf steps bs)) bs := by
  refine msgsFrom_congr bs [] fun i hi => ?_
  simp only [List.nil_append, workMsg]
  by_cases hc : gateDue (wrun steps (bs.take i)) = true
  · simp only [hc, ↓reduceIte]
    have hpre := coinsOf_take_prefix steps bs i
    -- The step that begins here gives its block among `bs`.
    have hlen : (coinsOf steps (bs.take i)).length < (coinsOf steps bs).length := by
      by_contra hlt
      have heq : coinsOf steps (bs.take i) = coinsOf steps bs :=
        hpre.eq_of_length_le (by omega)
      have := inCoin_of_gateDue hc (bs.drop i) (by rw [List.take_append_drop]; exact heq.symm)
        (fun h => by rw [List.drop_eq_nil_iff] at h; omega)
      rw [List.take_append_drop, hin] at this
      cases this
    rw [getD_msgsFrom msg _ [] hlen, List.nil_append]
    congr 1
    obtain ⟨t, ht⟩ := hpre
    rw [← ht, List.take_left' rfl]
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]

end Messages

/-! ## The prover, the rules and the simulator -/

section Weave

variable {h₁ h₂ : ℕ} {Ω : Type} (st₁ st₂ st₃ : List (WStep Block)) (R R₀ : Rules₃)
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ h₁ + 2 ^ h₂)) → List Digest)
  (rows₁ : Ω → Fin (2 ^ h₁) → List F128) (rows₂ : Ω → List Block → Fin (2 ^ h₂) → List F128)
  (msg₁ : Ω → List Block → List UInt8) (msg₂ : Ω → List Block → List Block → List UInt8)
  (msg₃ : Ω → List Block → List Block → List Block → List UInt8)
  (opened₁ : Ω → List Block → List Block → Finset (Fin (2 ^ h₁ + 2 ^ h₂)))
  (opened : Ω → List Block → List Block → List Block → Finset (Fin (2 ^ h₁ + 2 ^ h₂)))

/-- The prover with searches, in the format of the rules `R`: `rulesProver₃` whose columns,
messages and positions are those of the prover without searches at the blocks of the `coin`
rounds. Its message is sent at the first round of a `coin` step, and is empty at the other
rounds. -/
def weaveProver₃ : FSProver₃ (blake2sLayoutFormat₃ (R.layout h₁ h₂) paths₁ paths₂) Ω :=
  rulesProver₃ R h₁ h₂ paths₁ paths₂ rows₁ (fun ω b₁ => rows₂ ω (coinsOf st₁ b₁))
    (fun ω => workMsg st₁ (msg₁ ω))
    (fun ω b₁ => workMsg st₂ (msg₂ ω (coinsOf st₁ b₁)))
    (fun ω b₁ b₂ => workMsg st₃ (msg₃ ω (coinsOf st₁ b₁) (coinsOf st₂ b₂)))
    (fun ω b₁ b₂ => opened₁ ω (coinsOf st₁ b₁) (coinsOf st₂ b₂))
    (fun ω b₁ b₂ b₃ => opened ω (coinsOf st₁ b₁) (coinsOf st₂ b₂) (coinsOf st₃ b₃))

/-- The stop rules of the prover with searches, over the stop rules `S` of the prover without
them, with `K₁`, `K₂` and `K₃` blocks for the searches of the stages. A stage stops by
`stopWith`. The attempt goes on after a stage that ended in order if `S` goes on. The third
stage does not run after a second stage with a search at its cap or open. -/
def weaveRules (S : OpenRules Ω Block) (K₁ K₂ K₃ : ℕ) : OpenRules Ω Block where
  N₁ := S.N₁ + K₁
  N₂ := S.N₂ + K₂
  N₃ := S.N₃ + K₃
  stop₁ ω bs := stopWith st₁ S.N₁ K₁ (S.stop₁ ω) bs
  go₁ ω b₁ := stageOk st₁ S.N₁ K₁ b₁ && S.go₁ ω (coinsOf st₁ b₁)
  stop₂ ω b₁ bs := stopWith st₂ S.N₂ K₂ (S.stop₂ ω (coinsOf st₁ b₁)) bs
  go₂ ω b₁ b₂ := stageOk st₂ S.N₂ K₂ b₂ && S.go₂ ω (coinsOf st₁ b₁) (coinsOf st₂ b₂)
  stop₃ ω b₁ b₂ bs :=
    (wrun st₂ b₂).dead || (wrun st₂ b₂).search.isSome ||
      stopWith st₃ S.N₃ K₃ (S.stop₃ ω (coinsOf st₁ b₁) (coinsOf st₂ b₂)) bs

/-- A view without searches woven with the blocks `b₁`, `b₂`, `b₃` of three stages with
searches: the blocks are those given, the messages are woven from the messages of the view,
and the positions and columns are those of the view. -/
def weaveOf (v : Blake2sView₃ h₁ h₂) (b₁ b₂ b₃ : List Block) : Blake2sView₃ h₁ h₂ :=
  { msgs₁ := weaveMsgs st₁ v.msgs₁ b₁
    coins₁ := b₁
    msgs₂ := weaveMsgs st₂ v.msgs₂ b₂
    coins₂ := b₂
    opened := v.opened
    rows := v.rows
    opened₁ := v.opened₁
    rows₁ := v.rows₁
    msgs₃ := weaveMsgs st₃ v.msgs₃ b₃
    coins₃ := b₃ }

/-- **The simulator of the searches.** From a view `v` without searches and the tapes `u` for
the searches of the three stages: the blocks of each stage are `weave` of the blocks of `v`
and the tape, and the view is `weaveOf`. No view if a stage did not end in order. It reads the
schedules, the view and the tapes only. -/
def weaveView (n₁ n₂ n₃ : ℕ) (u : List Block × List Block × List Block)
    (v : Blake2sView₃ h₁ h₂) : Option (Blake2sView₃ h₁ h₂) :=
  if stageOk st₁ n₁ u.1.length (weave st₁ v.coins₁ u.1) &&
      stageOk st₂ n₂ u.2.1.length (weave st₂ v.coins₂ u.2.1) &&
      stageOk st₃ n₃ u.2.2.length (weave st₃ v.coins₃ u.2.2) then
    some (weaveOf st₁ st₂ st₃ v (weave st₁ v.coins₁ u.1) (weave st₂ v.coins₂ u.2.1)
      (weave st₃ v.coins₃ u.2.2))
  else none

/-- The simulator of one attempt with searches, as a function of its randomness: the
simulator `sim` of the attempt without searches, and `weaveView` on three tapes. -/
def weaveSim {R' : Type} (n₁ n₂ n₃ : ℕ) {K₁ K₂ K₃ : ℕ} (sim : R' → Option (Blake2sView₃ h₁ h₂))
    (x : R' × Tapes₃ Block K₁ K₂ K₃) : Option (Blake2sView₃ h₁ h₂) :=
  (sim x.1).bind
    (weaveView st₁ st₂ st₃ n₁ n₂ n₃ (List.ofFn x.2.1, List.ofFn x.2.2.1, List.ofFn x.2.2.2))

/-- The public test of a view with searches: the three stages ended in order (`stageOk`: no
search at its cap and no step open, and the stage at the gate of a `coin` step or its schedule
complete), and `g` passes. `K₁`, `K₂` and `K₃` are the numbers of blocks of the stages that
are not blocks of the game. -/
def workGood (n₁ n₂ n₃ K₁ K₂ K₃ : ℕ) (g : Blake2sView₃ h₁ h₂ → Bool)
    (v : Blake2sView₃ h₁ h₂) : Bool :=
  stageOk st₁ n₁ K₁ v.coins₁ && stageOk st₂ n₂ K₂ v.coins₂ && stageOk st₃ n₃ K₃ v.coins₃ && g v

/-- **The view of the prover with searches is woven from the view of the prover without
them** on the blocks of the `coin` rounds, for blocks that do not end inside a `coin` step. -/
theorem weaveProver₃_view (ω : Ω) (b₁ b₂ b₃ : List Block) (i₁ : inCoin (wrun st₁ b₁) = false)
    (i₂ : inCoin (wrun st₂ b₂) = false) (i₃ : inCoin (wrun st₃ b₃) = false) :
    (weaveProver₃ st₁ st₂ st₃ R paths₁ paths₂ rows₁ rows₂ msg₁ msg₂ msg₃ opened₁ opened).view ω
        b₁ b₂ b₃ =
      weaveOf st₁ st₂ st₃
        ((rulesProver₃ R₀ h₁ h₂ paths₁ paths₂ rows₁ rows₂ msg₁ msg₂ msg₃ opened₁ opened).view ω
          (coinsOf st₁ b₁) (coinsOf st₂ b₂) (coinsOf st₃ b₃)) b₁ b₂ b₃ :=
  Blake2sView₃.mk_congr (msgsFrom_workMsg st₁ _ b₁ i₁) rfl (msgsFrom_workMsg st₂ _ b₂ i₂) rfl
    (msgsFrom_workMsg st₃ _ b₃ i₃) rfl rfl rfl

variable {st₁ st₂ st₃}

/-- What is kept of a view with searches on woven blocks. `V₀` is the view without searches
as a function of the blocks of its stages, and `V` the view with searches: its blocks are
those given (`hcoinsV`), and it is woven from `V₀` at the blocks of the `coin` rounds if no
stage ends inside a `coin` step (`hV`). Let `W₁` be woven from `c₁`, `W₂` from `c₂` if the
first stage read all of `c₁`, and `W₃` from `c₃` if also the second ended in order. Then
`forgetView` keeps of `V W₁ W₂ W₃` what `weaveView` gives on what is kept of `V₀ c₁ c₂ c₃`. -/
theorem forget_weave_core {good₀ g : Blake2sView₃ h₁ h₂ → Bool}
    (hg : ∀ v b₁ b₂ b₃, g (weaveOf st₁ st₂ st₃ v b₁ b₂ b₃) = good₀ v)
    (V₀ V : List Block → List Block → List Block → Blake2sView₃ h₁ h₂)
    (hV : ∀ b₁ b₂ b₃, inCoin (wrun st₁ b₁) = false → inCoin (wrun st₂ b₂) = false →
      inCoin (wrun st₃ b₃) = false → V b₁ b₂ b₃ =
        weaveOf st₁ st₂ st₃ (V₀ (coinsOf st₁ b₁) (coinsOf st₂ b₂) (coinsOf st₃ b₃)) b₁ b₂ b₃)
    (hcoinsV : ∀ b₁ b₂ b₃, (V b₁ b₂ b₃).coins₁ = b₁ ∧ (V b₁ b₂ b₃).coins₂ = b₂ ∧
      (V b₁ b₂ b₃).coins₃ = b₃)
    (hcoins : ∀ c₁ c₂ c₃, (V₀ c₁ c₂ c₃).coins₁ = c₁ ∧ (V₀ c₁ c₂ c₃).coins₂ = c₂ ∧
      (V₀ c₁ c₂ c₃).coins₃ = c₃) {n₁ n₂ n₃ K₁ K₂ K₃ : ℕ}
    {c₁ c₂ c₃ W₁ W₂ W₃ u₁ u₂ u₃ : List Block} (hc₁ : c₁.length ≤ n₁) (hc₂ : c₂.length ≤ n₂)
    (hc₃ : c₃.length ≤ n₃) (hu₁ : u₁.length = K₁) (hu₂ : u₂.length = K₂)
    (hu₃ : u₃.length = K₃) (e₁ : W₁ = weave st₁ c₁ u₁)
    (e₂ : coinsOf st₁ W₁ = c₁ → W₂ = weave st₂ c₂ u₂)
    (e₃ : coinsOf st₁ W₁ = c₁ → stageOk st₂ n₂ K₂ W₂ = true → W₃ = weave st₃ c₃ u₃) :
    forgetView (workGood st₁ st₂ st₃ n₁ n₂ n₃ K₁ K₂ K₃ g) (V W₁ W₂ W₃) =
      (forgetView good₀ (V₀ c₁ c₂ c₃)).bind (weaveView st₁ st₂ st₃ n₁ n₂ n₃ (u₁, u₂, u₃)) := by
  subst e₁ hu₁ hu₂ hu₃
  -- The test of a view with searches, by the view without them.
  have hW : ∀ b₁ b₂ b₃ : List Block,
      workGood st₁ st₂ st₃ n₁ n₂ n₃ u₁.length u₂.length u₃.length g (V b₁ b₂ b₃) =
      (stageOk st₁ n₁ u₁.length b₁ && stageOk st₂ n₂ u₂.length b₂ &&
        stageOk st₃ n₃ u₃.length b₃ &&
        good₀ (V₀ (coinsOf st₁ b₁) (coinsOf st₂ b₂) (coinsOf st₃ b₃))) := by
    intro b₁ b₂ b₃
    obtain ⟨a₁, a₂, a₃⟩ := hcoinsV b₁ b₂ b₃
    simp only [workGood, a₁, a₂, a₃]
    by_cases o₁ : stageOk st₁ n₁ u₁.length b₁ = true
    swap
    · simp [o₁]
    by_cases o₂ : stageOk st₂ n₂ u₂.length b₂ = true
    swap
    · simp [o₂]
    by_cases o₃ : stageOk st₃ n₃ u₃.length b₃ = true
    swap
    · simp [o₃]
    rw [hV b₁ b₂ b₃ (inCoin_of_stageOk o₁) (inCoin_of_stageOk o₂) (inCoin_of_stageOk o₃),
      hg _ b₁ b₂ b₃]
  -- The simulator on a view of the prover without searches.
  have hSim : weaveView st₁ st₂ st₃ n₁ n₂ n₃ (u₁, u₂, u₃) (V₀ c₁ c₂ c₃) =
      if (stageOk st₁ n₁ u₁.length (weave st₁ c₁ u₁) &&
          stageOk st₂ n₂ u₂.length (weave st₂ c₂ u₂) &&
          stageOk st₃ n₃ u₃.length (weave st₃ c₃ u₃)) = true then
        some (weaveOf st₁ st₂ st₃ (V₀ c₁ c₂ c₃) (weave st₁ c₁ u₁) (weave st₂ c₂ u₂)
          (weave st₃ c₃ u₃))
      else none := by
    obtain ⟨a₁, a₂, a₃⟩ := hcoins c₁ c₂ c₃
    simp only [weaveView, a₁, a₂, a₃]
  have hR : ∀ (v : Blake2sView₃ h₁ h₂) (f : Blake2sView₃ h₁ h₂ → Option (Blake2sView₃ h₁ h₂)),
      (forgetView good₀ v).bind f = if good₀ v = true then f v else none := by
    intro v f
    unfold forgetView
    split_ifs <;> rfl
  rw [hR, hSim]
  unfold forgetView
  rw [hW]
  by_cases o₁ : stageOk st₁ n₁ u₁.length (weave st₁ c₁ u₁) = true
  swap
  · simp [o₁]
  have k₁ := coinsOf_weave_of_stageOk hc₁ le_rfl o₁
  obtain rfl := e₂ k₁
  by_cases o₂ : stageOk st₂ n₂ u₂.length (weave st₂ c₂ u₂) = true
  swap
  · simp [o₂]
  have k₂ := coinsOf_weave_of_stageOk hc₂ le_rfl o₂
  obtain rfl := e₃ k₁ o₂
  by_cases o₃ : stageOk st₃ n₃ u₃.length (weave st₃ c₃ u₃) = true
  swap
  · simp [o₃]
  have k₃ := coinsOf_weave_of_stageOk hc₃ le_rfl o₃
  rw [hV _ _ _ (inCoin_of_stageOk o₁) (inCoin_of_stageOk o₂) (inCoin_of_stageOk o₃), k₁, k₂, k₃]
  by_cases hgd : good₀ (V₀ c₁ c₂ c₃) = true
  · simp only [o₁, o₂, o₃, hgd, Bool.and_self, ↓reduceIte]
  · simp [hgd]

/-- **On the same randomness, the prover with searches keeps what the simulator of the
searches gives.** For the tapes `t` of the prover without searches and the tapes `u` of the
searches: `forgetView` of the view of the prover with searches, on the blocks that its stop
rules consume from the merged tapes, is `weaveView` on `u` of `forgetView` of the view of an
attempt of the prover without searches on `t`. -/
theorem forget_openViewOf_weave {good₀ g : Blake2sView₃ h₁ h₂ → Bool}
    (hg : ∀ v b₁ b₂ b₃, g (weaveOf st₁ st₂ st₃ v b₁ b₂ b₃) = good₀ v) (S : OpenRules Ω Block)
    {K₁ K₂ K₃ : ℕ} (ω : Ω) (t : Tapes₃ Block S.N₁ S.N₂ S.N₃) (u : Tapes₃ Block K₁ K₂ K₃) :
    forgetView (workGood st₁ st₂ st₃ S.N₁ S.N₂ S.N₃ K₁ K₂ K₃ g)
        ((weaveProver₃ st₁ st₂ st₃ R paths₁ paths₂ rows₁ rows₂ msg₁ msg₂ msg₃ opened₁
          opened).view ω
          (cutTape ((weaveRules st₁ st₂ st₃ S K₁ K₂ K₃).stop₁ ω)
            (mergeTapes (coinPick st₁) [] (List.ofFn t.1) (List.ofFn u.1)) : List Block)
          (cutTape ((weaveRules st₁ st₂ st₃ S K₁ K₂ K₃).stop₂ ω
              (cutTape ((weaveRules st₁ st₂ st₃ S K₁ K₂ K₃).stop₁ ω)
                (mergeTapes (coinPick st₁) [] (List.ofFn t.1) (List.ofFn u.1))))
            (mergeTapes (coinPick st₂) [] (List.ofFn t.2.1) (List.ofFn u.2.1)) : List Block)
          (cutTape ((weaveRules st₁ st₂ st₃ S K₁ K₂ K₃).stop₃ ω
              (cutTape ((weaveRules st₁ st₂ st₃ S K₁ K₂ K₃).stop₁ ω)
                (mergeTapes (coinPick st₁) [] (List.ofFn t.1) (List.ofFn u.1)))
              (cutTape ((weaveRules st₁ st₂ st₃ S K₁ K₂ K₃).stop₂ ω
                  (cutTape ((weaveRules st₁ st₂ st₃ S K₁ K₂ K₃).stop₁ ω)
                    (mergeTapes (coinPick st₁) [] (List.ofFn t.1) (List.ofFn u.1))))
                (mergeTapes (coinPick st₂) [] (List.ofFn t.2.1) (List.ofFn u.2.1))))
            (mergeTapes (coinPick st₃) [] (List.ofFn t.2.2) (List.ofFn u.2.2)) : List Block)) =
      (forgetView good₀ (openViewOf
        (rulesProver₃ R₀ h₁ h₂ paths₁ paths₂ rows₁ rows₂ msg₁ msg₂ msg₃ opened₁ opened) S ω
          t)).bind
        (weaveView st₁ st₂ st₃ S.N₁ S.N₂ S.N₃
          (List.ofFn u.1, List.ofFn u.2.1, List.ofFn u.2.2)) := by
  have hlen : ∀ {n : ℕ} (d : List Block → Bool) (b : Fin n → Block),
      (cutTape d (List.ofFn b)).length ≤ n := fun d b =>
    (cutTape_length_le d _).trans (by simp)
  have E₁ : cutTape ((weaveRules st₁ st₂ st₃ S K₁ K₂ K₃).stop₁ ω)
      (mergeTapes (coinPick st₁) [] (List.ofFn t.1) (List.ofFn u.1)) =
      weave st₁ (S.cut₁ ω t) (List.ofFn u.1) :=
    cutTape_merge_eq_weave st₁ (S.stop₁ ω) t.1 u.1
  have E₂ : coinsOf st₁ (cutTape ((weaveRules st₁ st₂ st₃ S K₁ K₂ K₃).stop₁ ω)
        (mergeTapes (coinPick st₁) [] (List.ofFn t.1) (List.ofFn u.1))) = S.cut₁ ω t →
      cutTape ((weaveRules st₁ st₂ st₃ S K₁ K₂ K₃).stop₂ ω
          (cutTape ((weaveRules st₁ st₂ st₃ S K₁ K₂ K₃).stop₁ ω)
            (mergeTapes (coinPick st₁) [] (List.ofFn t.1) (List.ofFn u.1))))
        (mergeTapes (coinPick st₂) [] (List.ofFn t.2.1) (List.ofFn u.2.1)) =
      weave st₂ (S.cut₂ ω t) (List.ofFn u.2.1) := by
    intro k₁
    change cutTape (stopWith st₂ S.N₂ K₂ (S.stop₂ ω (coinsOf st₁ _))) _ = _
    rw [k₁]
    exact cutTape_merge_eq_weave st₂ (S.stop₂ ω (S.cut₁ ω t)) t.2.1 u.2.1
  refine forget_weave_core hg
    (fun a b c : List Block =>
      (rulesProver₃ R₀ h₁ h₂ paths₁ paths₂ rows₁ rows₂ msg₁ msg₂ msg₃ opened₁ opened).view ω a b
        c)
    (fun a b c : List Block =>
      (weaveProver₃ st₁ st₂ st₃ R paths₁ paths₂ rows₁ rows₂ msg₁ msg₂ msg₃ opened₁ opened).view
        ω a b c)
    (weaveProver₃_view st₁ st₂ st₃ R R₀ paths₁ paths₂ rows₁ rows₂ msg₁ msg₂ msg₃ opened₁ opened
      ω) (fun _ _ _ => ⟨rfl, rfl, rfl⟩) (fun _ _ _ => ⟨rfl, rfl, rfl⟩)
    (c₁ := S.cut₁ ω t) (c₂ := S.cut₂ ω t) (c₃ := S.cut₃ ω t) (hlen _ _) (hlen _ _) (hlen _ _)
    (List.length_ofFn (f := u.1)) (List.length_ofFn (f := u.2.1)) (List.length_ofFn (f := u.2.2))
    E₁ E₂ fun k₁ o₂ => ?_
  have k₂ : coinsOf st₂ (cutTape ((weaveRules st₁ st₂ st₃ S K₁ K₂ K₃).stop₂ ω
        (cutTape ((weaveRules st₁ st₂ st₃ S K₁ K₂ K₃).stop₁ ω)
          (mergeTapes (coinPick st₁) [] (List.ofFn t.1) (List.ofFn u.1))))
      (mergeTapes (coinPick st₂) [] (List.ofFn t.2.1) (List.ofFn u.2.1))) = S.cut₂ ω t := by
    rw [E₂ k₁] at o₂ ⊢
    exact coinsOf_weave_of_stageOk (hlen _ _) (List.length_ofFn (f := u.2.1)).ge o₂
  have hfun : (weaveRules st₁ st₂ st₃ S K₁ K₂ K₃).stop₃ ω
      (cutTape ((weaveRules st₁ st₂ st₃ S K₁ K₂ K₃).stop₁ ω)
        (mergeTapes (coinPick st₁) [] (List.ofFn t.1) (List.ofFn u.1)))
      (cutTape ((weaveRules st₁ st₂ st₃ S K₁ K₂ K₃).stop₂ ω
          (cutTape ((weaveRules st₁ st₂ st₃ S K₁ K₂ K₃).stop₁ ω)
            (mergeTapes (coinPick st₁) [] (List.ofFn t.1) (List.ofFn u.1))))
        (mergeTapes (coinPick st₂) [] (List.ofFn t.2.1) (List.ofFn u.2.1))) =
      stopWith st₃ S.N₃ K₃ (S.stop₃ ω (S.cut₁ ω t) (S.cut₂ ω t)) := by
    funext bs
    change ((wrun st₂ _).dead || (wrun st₂ _).search.isSome ||
      stopWith st₃ S.N₃ K₃ (S.stop₃ ω (coinsOf st₁ _) (coinsOf st₂ _)) bs) = _
    rw [dead_of_stageOk o₂, search_of_stageOk o₂, k₁, k₂]
    rfl
  rw [hfun]
  exact cutTape_merge_eq_weave st₃ (S.stop₃ ω (S.cut₁ ω t) (S.cut₂ ω t)) t.2.2 u.2.2

variable (st₁ st₂ st₃)

/-- **The prover with searches keeps what the simulator of the searches gives of the view
without them.** What `forgetView` keeps of the view of an attempt of `weaveProver₃` with the
rules `weaveRules` has the law of `weaveView`, on three independent uniform tapes of `K₁`,
`K₂` and `K₃` blocks, of what `forgetView` keeps of the view of an attempt of the prover
without searches. Conditional on `hg`: the test `g` of a woven view is `good₀` of the view. -/
theorem openView_weave_forget_eq {good₀ g : Blake2sView₃ h₁ h₂ → Bool}
    (hg : ∀ v b₁ b₂ b₃, g (weaveOf st₁ st₂ st₃ v b₁ b₂ b₃) = good₀ v) (S : OpenRules Ω Block)
    (K₁ K₂ K₃ : ℕ) (μ : PMF Ω) :
    (openView
        (weaveProver₃ st₁ st₂ st₃ R paths₁ paths₂ rows₁ rows₂ msg₁ msg₂ msg₃ opened₁ opened)
        (weaveRules st₁ st₂ st₃ S K₁ K₂ K₃) μ).map
        (forgetView (workGood st₁ st₂ st₃ S.N₁ S.N₂ S.N₃ K₁ K₂ K₃ g)) =
      ((openView
        (rulesProver₃ R₀ h₁ h₂ paths₁ paths₂ rows₁ rows₂ msg₁ msg₂ msg₃ opened₁ opened) S
          μ).map (forgetView good₀)).bind fun o =>
        (openTapes Block K₁ K₂ K₃).map fun u => o.bind
          (weaveView st₁ st₂ st₃ S.N₁ S.N₂ S.N₃
            (List.ofFn u.1, List.ofFn u.2.1, List.ofFn u.2.2)) := by
  unfold openView openDraw
  simp only [PMF.map_bind, PMF.map_comp, PMF.bind_bind, PMF.bind_map, Function.comp_def]
  refine congrArg _ (funext fun ω => ?_)
  have hM := openTapes_merge_map (coinPick st₁) (coinPick st₂) (coinPick st₃) S.N₁ S.N₂ S.N₃
    K₁ K₂ K₃ fun l₁ l₂ l₃ : List Block =>
      forgetView (workGood st₁ st₂ st₃ S.N₁ S.N₂ S.N₃ K₁ K₂ K₃ g)
        ((weaveProver₃ st₁ st₂ st₃ R paths₁ paths₂ rows₁ rows₂ msg₁ msg₂ msg₃ opened₁
          opened).view ω
          (cutTape ((weaveRules st₁ st₂ st₃ S K₁ K₂ K₃).stop₁ ω) l₁)
          (cutTape ((weaveRules st₁ st₂ st₃ S K₁ K₂ K₃).stop₂ ω
            (cutTape ((weaveRules st₁ st₂ st₃ S K₁ K₂ K₃).stop₁ ω) l₁)) l₂)
          (cutTape ((weaveRules st₁ st₂ st₃ S K₁ K₂ K₃).stop₃ ω
            (cutTape ((weaveRules st₁ st₂ st₃ S K₁ K₂ K₃).stop₁ ω) l₁)
            (cutTape ((weaveRules st₁ st₂ st₃ S K₁ K₂ K₃).stop₂ ω
              (cutTape ((weaveRules st₁ st₂ st₃ S K₁ K₂ K₃).stop₁ ω) l₁)) l₂)) l₃))
  refine hM.trans (congrArg _ (funext fun t => congrArg _ (funext fun u => ?_)))
  exact congrArg PMF.pure (forget_openViewOf_weave R R₀ paths₁ paths₂ rows₁ rows₂ msg₁ msg₂ msg₃
    opened₁ opened hg S ω t u)

/-- **The interactive statement with the answers of the searches, from the one without
searches.** If what is kept of the view of an attempt of the prover without searches is
within `ε` of a simulator `sim` on uniform randomness, then what is kept of the view of an
attempt of `weaveProver₃` is within `ε` of `weaveSim`: `sim`, and `weaveView` on three
independent uniform tapes. The error does not change. -/
theorem hint_weave {good₀ g : Blake2sView₃ h₁ h₂ → Bool}
    (hg : ∀ v b₁ b₂ b₃, g (weaveOf st₁ st₂ st₃ v b₁ b₂ b₃) = good₀ v) (S : OpenRules Ω Block)
    (K₁ K₂ K₃ : ℕ) (μ : PMF Ω) {R' : Type} [Fintype R'] [Nonempty R']
    (sim : R' → Option (Blake2sView₃ h₁ h₂)) {ε : ℝ≥0∞}
    (hint : EventClose
      ((openView
        (rulesProver₃ R₀ h₁ h₂ paths₁ paths₂ rows₁ rows₂ msg₁ msg₂ msg₃ opened₁ opened) S
          μ).map (forgetView good₀)) ((uniform R').map sim) ε) :
    EventClose
      ((openView
        (weaveProver₃ st₁ st₂ st₃ R paths₁ paths₂ rows₁ rows₂ msg₁ msg₂ msg₃ opened₁ opened)
        (weaveRules st₁ st₂ st₃ S K₁ K₂ K₃) μ).map
        (forgetView (workGood st₁ st₂ st₃ S.N₁ S.N₂ S.N₃ K₁ K₂ K₃ g)))
      ((uniform (R' × Tapes₃ Block K₁ K₂ K₃)).map
        (weaveSim st₁ st₂ st₃ S.N₁ S.N₂ S.N₃ sim)) ε := by
  rw [openView_weave_forget_eq st₁ st₂ st₃ R R₀ paths₁ paths₂ rows₁ rows₂ msg₁ msg₂ msg₃ opened₁
    opened hg S K₁ K₂ K₃ μ]
  have h := Retry.eventClose_bind_kernel hint fun o =>
    (openTapes Block K₁ K₂ K₃).map fun u => o.bind
      (weaveView st₁ st₂ st₃ S.N₁ S.N₂ S.N₃ (List.ofFn u.1, List.ofFn u.2.1, List.ofFn u.2.2))
  have e : (((uniform R').map sim).bind fun o =>
      (openTapes Block K₁ K₂ K₃).map fun u => o.bind
        (weaveView st₁ st₂ st₃ S.N₁ S.N₂ S.N₃
          (List.ofFn u.1, List.ofFn u.2.1, List.ofFn u.2.2))) =
      (uniform (R' × Tapes₃ Block K₁ K₂ K₃)).map
        (weaveSim st₁ st₂ st₃ S.N₁ S.N₂ S.N₃ sim) := by
    rw [uniform_prod, PMF.map_bind, PMF.bind_map, openTapes_eq_uniform]
    refine congrArg _ (funext fun ρ => ?_)
    rw [PMF.map_comp]
    rfl
  rwa [e] at h

end Weave

end PQZcash.Hinoki.ZK
