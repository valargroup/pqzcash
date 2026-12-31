module

public import PQZcash.Hinoki.ZK.OpenWorkRounds
public import PQZcash.Hinoki.ZK.SearchTapeOverflow

@[expose] public section

/-!
# Completeness with proofs of work: an attempt fails for a search only at a cap

`OpenWorkRounds.lean` adds searches to an attempt of a prover in rounds, and an attempt with
searches fails if a stage does not end in order (`stageOk`). This file shows that, with
enough blocks for the searches, a stage ends in order unless a search reached its cap, and
bounds the probability that an attempt with searches fails.

## Results

* `stageOk_weave_of_alive`: a stage whose schedule has `n` `coin` rounds, with a block for
  every lead block of its steps and for the seed and every answer of each of its searches
  (`searchBlocks`), ends in order unless a search is at its cap.
* `weave_dead_prob_le`: for any blocks of the `coin` rounds, a stage on a uniform tape for its
  searches ends with a search at its cap with probability at most `overflowBound`.
* `weaveSim_fail_prob_le`: the same for the simulator `weaveSim` and any simulator of the
  attempt without searches.

## Scope

This is completeness of one attempt, not zero knowledge: nothing here is used by the retry
theorems. The probability that the attempt without searches fails is not bounded here.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Fields CompPoly
open MeasureTheory
open scoped ENNReal

/-! ## A stage ends in order unless a search is at its cap -/

section Stage

variable {B : Type}

/-- The blocks of a schedule that are not blocks of `coin` rounds, at most: the lead blocks
of each step and, for each search, the seed and `cap` answers. -/
def searchBlocks : List (WStep B) → ℕ
  | [] => 0
  | .coin lead :: rest => lead + searchBlocks rest
  | .work lead _ cap :: rest => lead + 1 + cap + searchBlocks rest

/-- The number of `coin` rounds of a schedule. -/
def coinCount : List (WStep B) → ℕ
  | [] => 0
  | .coin _ :: rest => coinCount rest + 1
  | .work _ _ _ :: rest => coinCount rest

/-- A state that is not dead is inside a step only at that step of the schedule: inside a
`coin` step it has read fewer blocks than the step has lead blocks, and in a search fewer
than its lead blocks, its seed and `cap` answers. -/
def WState.Sound (s : WState B) : Prop :=
  s.dead = false → ∀ p k, s.search = some (p, k) →
    (∃ lead rest, s.todo = .coin lead :: rest ∧ k < lead) ∨
      ∃ lead ok cap rest, s.todo = .work lead ok cap :: rest ∧ k < lead + cap ∧ 0 < cap

/-- The blocks that are not blocks of `coin` rounds and that the steps still to run consume
at most, from a state. -/
def WState.need (s : WState B) : ℕ :=
  searchBlocks s.todo - s.search.elim 0 fun pk => pk.2 + 1

/-- One block keeps a state sound. -/
theorem WState.sound_step {s : WState B} (hs : s.Sound) (b : B) : (s.step b).Sound := by
  rcases s with ⟨todo, search, dead, len⟩
  intro hd p k hpk
  rcases dead with _ | _
  · rcases todo with _ | ⟨st, rest⟩
    · simp only [WState.step, WState.stopped, List.isEmpty_nil, Bool.or_true, ↓reduceIte]
        at hpk
      rcases hs rfl p k hpk with ⟨_, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ <;> cases h
    · rcases st with lead | ⟨lead, ok, cap⟩
      · rcases search with _ | ⟨p', k'⟩
        · by_cases hl : lead = 0
          · subst hl
            simp [WState.step, WState.stopped] at hpk
          · simp only [WState.step, WState.stopped, Bool.false_or, List.isEmpty_cons,
              Bool.false_eq_true, ↓reduceIte, hl, Option.some.injEq, Prod.mk.injEq] at hpk ⊢
            exact Or.inl ⟨lead, rest, rfl, by omega⟩
        · simp only [WState.step, WState.stopped, Bool.false_or, List.isEmpty_cons,
            Bool.false_eq_true, ↓reduceIte] at hpk ⊢
          split_ifs at hpk ⊢ with h₁
          simp only [Option.some.injEq, Prod.mk.injEq] at hpk
          exact Or.inl ⟨lead, rest, rfl, by omega⟩
      · rcases search with _ | ⟨p', k'⟩
        · by_cases hc : cap = 0
          · subst hc
            simp [WState.step, WState.stopped] at hpk
          · simp only [WState.step, WState.stopped, Bool.false_or, List.isEmpty_cons,
              Bool.false_eq_true, ↓reduceIte, hc, Option.some.injEq, Prod.mk.injEq] at hpk ⊢
            exact Or.inr ⟨lead, ok, cap, rest, rfl, by omega, by omega⟩
        · rcases hs rfl p' k' rfl with ⟨_, _, h', _⟩ | ⟨lead', ok', cap', rest', h', hk', hc'⟩
          · cases h'
          cases h'
          simp only [WState.step, WState.stopped, Bool.false_or, List.isEmpty_cons,
            Bool.false_eq_true, ↓reduceIte] at hpk hd ⊢
          split_ifs at hpk hd ⊢ with h₁ h₂ h₃
          all_goals
            simp only [Option.some.injEq, Prod.mk.injEq] at hpk
            exact Or.inr ⟨lead, ok, cap, rest, rfl, by omega, hc'⟩
  · simp [WState.step, WState.stopped] at hd

/-- Every state of a run is sound. -/
theorem wrun_sound (steps : List (WStep B)) (bs : List B) : (wrun steps bs).Sound := by
  induction bs using List.reverseRecOn with
  | nil =>
    intro _ p k h
    simp [wrun] at h
  | append_singleton bs b ih =>
    rw [wrun_snoc]
    exact WState.sound_step ih b

/-- A block of a `coin` round consumes no other block. -/
theorem WState.need_step_coin {s : WState B} (hs : s.Sound) (h : coinDue s = true) (b : B) :
    (s.step b).need = s.need := by
  rcases s with ⟨todo, search, dead, len⟩
  rcases dead with _ | _
  · rcases todo with _ | ⟨st, rest⟩
    · simp [coinDue, WState.stopped] at h
    · rcases st with lead | ⟨lead, ok, cap⟩
      · rcases search with _ | ⟨p, k⟩
        · obtain rfl : lead = 0 := by simpa [coinDue, WState.stopped] using h
          simp [WState.step, WState.stopped, WState.need, searchBlocks]
        · have hk : lead ≤ k + 1 := by simpa [coinDue, WState.stopped] using h
          rcases hs rfl p k rfl with ⟨_, _, h', hk'⟩ | ⟨_, _, _, _, h', _⟩
          · cases h'
            simp only [WState.step, WState.stopped, Bool.false_or, List.isEmpty_cons,
              Bool.false_eq_true, ↓reduceIte, show ¬k + 1 < lead by omega, WState.need,
              searchBlocks, Option.elim]
            omega
          · cases h'
      · rcases search with _ | ⟨p, k⟩ <;> simp [coinDue, WState.stopped] at h
  · simp [coinDue, WState.stopped] at h

/-- A block that is not of a `coin` round, and after which no search is at its cap, lowers
the blocks still needed. -/
theorem WState.need_step_search {s : WState B} (hs : s.Sound) (h : coinDue s = false)
    (hst : s.stopped = false) (b : B) (hd : (s.step b).dead = false) :
    (s.step b).need + 1 ≤ s.need := by
  rcases s with ⟨todo, search, dead, len⟩
  rcases dead with _ | _
  · rcases todo with _ | ⟨st, rest⟩
    · simp [WState.stopped] at hst
    · rcases st with lead | ⟨lead, ok, cap⟩
      · rcases search with _ | ⟨p, k⟩
        · have hl : lead ≠ 0 := by simpa [coinDue, WState.stopped] using h
          simp only [WState.step, WState.stopped, Bool.false_or, List.isEmpty_cons,
            Bool.false_eq_true, ↓reduceIte, hl, WState.need, searchBlocks, Option.elim]
          omega
        · have hk : k + 1 < lead := by simpa [coinDue, WState.stopped] using h
          simp only [WState.step, WState.stopped, Bool.false_or, List.isEmpty_cons,
            Bool.false_eq_true, ↓reduceIte, hk, WState.need, searchBlocks, Option.elim]
          omega
      · rcases search with _ | ⟨p, k⟩
        · by_cases hc : cap = 0
          · subst hc
            simp [WState.step, WState.stopped] at hd
          · simp only [WState.step, WState.stopped, Bool.false_or, List.isEmpty_cons,
              Bool.false_eq_true, ↓reduceIte, hc, WState.need, searchBlocks, Option.elim]
            omega
        · rcases hs rfl p k rfl with ⟨_, _, h', _⟩ | ⟨lead', ok', cap', rest', h', hk, hc⟩
          · cases h'
          cases h'
          simp only [WState.step, WState.stopped, Bool.false_or, List.isEmpty_cons,
            Bool.false_eq_true, ↓reduceIte] at hd ⊢
          split_ifs at hd ⊢ with h₁ h₂ h₃ <;>
            (simp only [WState.need, searchBlocks, Option.elim]; omega)
  · simp [WState.stopped] at hst

/-- Before a block that is not of a `coin` round, a block is still needed. -/
theorem WState.one_le_need {s : WState B} (hs : s.Sound) (h : coinDue s = false)
    (hst : s.stopped = false) : 1 ≤ s.need := by
  rcases s with ⟨todo, search, dead, len⟩
  rcases dead with _ | _
  · rcases todo with _ | ⟨st, rest⟩
    · simp [WState.stopped] at hst
    · rcases st with lead | ⟨lead, ok, cap⟩
      · rcases search with _ | ⟨p, k⟩
        · have hl : lead ≠ 0 := by simpa [coinDue, WState.stopped] using h
          simp only [WState.need, searchBlocks, Option.elim]
          omega
        · have hk : k + 1 < lead := by simpa [coinDue, WState.stopped] using h
          simp only [WState.need, searchBlocks, Option.elim]
          omega
      · rcases search with _ | ⟨p, k⟩
        · simp only [WState.need, searchBlocks, Option.elim]
          omega
        · rcases hs rfl p k rfl with ⟨_, _, h', _⟩ | ⟨lead', ok', cap', rest', h', hk, hc⟩
          · cases h'
          cases h'
          simp only [WState.need, searchBlocks, Option.elim]
          omega
  · simp [WState.stopped] at hst

/-- One block takes a `coin` round off the schedule if one is due, and none otherwise. -/
theorem WState.coinCount_step (s : WState B) (b : B) :
    coinCount (s.step b).todo + (if coinDue s then 1 else 0) = coinCount s.todo := by
  rcases s with ⟨todo, search, dead, len⟩
  rcases dead with _ | _
  · rcases todo with _ | ⟨st, rest⟩
    · simp [WState.step, WState.stopped, coinDue]
    · rcases st with lead | ⟨lead, ok, cap⟩
      · rcases search with _ | ⟨p, k⟩
        · by_cases hl : lead = 0
          · subst hl
            simp [WState.step, WState.stopped, coinDue, coinCount]
          · simp [WState.step, WState.stopped, coinDue, coinCount, hl]
        · by_cases hk : k + 1 < lead
          · simp [WState.step, WState.stopped, coinDue, coinCount, hk]
          · simp [WState.step, WState.stopped, coinDue, coinCount, hk, Nat.le_of_not_lt hk]
      · rcases search with _ | ⟨p, k⟩
        · by_cases hc : cap = 0
          · subst hc
            simp [WState.step, WState.stopped, coinDue, coinCount]
          · simp [WState.step, WState.stopped, coinDue, coinCount, hc]
        · simp only [WState.step, WState.stopped, Bool.false_or, List.isEmpty_cons,
            Bool.false_eq_true, ↓reduceIte, coinDue, Bool.not_false, Bool.and_false, add_zero]
          split_ifs <;> simp [coinCount]
  · simp [WState.step, WState.stopped, coinDue]

/-- The blocks of the `coin` rounds so far and the `coin` rounds still on the schedule are the
`coin` rounds of the schedule. -/
theorem coinsOf_length_add (steps : List (WStep B)) (bs : List B) :
    (coinsOf steps bs).length + coinCount (wrun steps bs).todo = coinCount steps := by
  induction bs using List.reverseRecOn with
  | nil => simp [coinsOf_nil, wrun]
  | append_singleton bs b ih =>
    have h := (wrun steps bs).coinCount_step b
    rw [coinsOf_snoc, wrun_snoc, List.length_append]
    by_cases hc : coinDue (wrun steps bs) = true
    · simp only [hc, ↓reduceIte, List.length_cons, List.length_nil] at h ⊢
      omega
    · rw [Bool.not_eq_true] at hc
      simp only [hc, Bool.false_eq_true, ↓reduceIte, List.length_nil] at h ⊢
      omega

variable {steps : List (WStep B)}

/-- With a block for every lead block, seed and answer still needed, a stage that does not
end at a cap ends at the gate of a `coin` step or with its schedule complete, and at the gate
of a step with lead blocks a block of the tape is left. `K` is the number of blocks of the
tape and of the blocks so far that are not of `coin` rounds. Inside a `coin` step a block of
`c` is left: the stage entered the step with one. -/
theorem weaveFrom_end {K : ℕ} : ∀ (m : ℕ) (pre c u : List B), c.length + u.length = m →
    (wrun steps pre).need ≤ u.length →
    pre.length + u.length = K + (coinsOf steps pre).length →
    (inCoin (wrun steps pre) = true → c ≠ []) →
    (wrun steps (pre ++ weaveFrom steps pre c u)).dead = false →
    (gateDue (wrun steps (pre ++ weaveFrom steps pre c u)) = true ∧
        (coinDue (wrun steps (pre ++ weaveFrom steps pre c u)) = true ∨
          (pre ++ weaveFrom steps pre c u).length <
            K + (coinsOf steps (pre ++ weaveFrom steps pre c u)).length)) ∨
      (wrun steps (pre ++ weaveFrom steps pre c u)).todo.isEmpty = true := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro pre c u h hn hK hin hd
    by_cases hc : coinDue (wrun steps pre) = true
    · cases c with
      | nil =>
        rw [weaveFrom_coin_nil hc, List.append_nil] at hd ⊢
        rcases gateDue_or_inCoin_of_coinDue hc with hg | hi
        · exact Or.inl ⟨hg, Or.inl hc⟩
        · exact absurd rfl (hin hi)
      | cons x c =>
        rw [weaveFrom_coin hc, List.append_cons] at hd ⊢
        refine ih _ (by simp only [List.length_cons] at h; omega) (pre ++ [x]) c u rfl ?_ ?_
          (fun hi => ?_) hd
        · rw [wrun_snoc, WState.need_step_coin (wrun_sound steps pre) hc]
          exact hn
        · rw [coinsOf_snoc]
          simp only [hc, ↓reduceIte, List.length_append, List.length_singleton]
          omega
        · rw [wrun_snoc, inCoin_step_of_coinDue hc] at hi
          cases hi
    · rw [Bool.not_eq_true] at hc
      by_cases hs : (wrun steps pre).stopped = true
      · rw [weaveFrom_stopped hs, List.append_nil] at hd ⊢
        rw [WState.stopped, hd, Bool.false_or] at hs
        exact Or.inr hs
      · rw [Bool.not_eq_true] at hs
        have h1 := WState.one_le_need (wrun_sound steps pre) hc hs
        cases u with
        | nil =>
          simp only [List.length_nil] at hn
          omega
        | cons y u =>
          -- A block of the tape that the stage takes.
          have hgo : ∀ c' : List B, c' = c →
              weaveFrom steps pre c' (y :: u) = y :: weaveFrom steps (pre ++ [y]) c' u →
              (inCoin (wrun steps (pre ++ [y])) = true → c' ≠ []) →
              (gateDue (wrun steps (pre ++ weaveFrom steps pre c (y :: u))) = true ∧
                  (coinDue (wrun steps (pre ++ weaveFrom steps pre c (y :: u))) = true ∨
                    (pre ++ weaveFrom steps pre c (y :: u)).length <
                      K + (coinsOf steps (pre ++ weaveFrom steps pre c (y :: u))).length)) ∨
                (wrun steps (pre ++ weaveFrom steps pre c (y :: u))).todo.isEmpty = true := by
            rintro c' rfl hw hin'
            rw [hw, List.append_cons] at hd ⊢
            have hdy : ((wrun steps pre).step y).dead = false := by
              rw [← wrun_snoc]
              exact wrun_dead_append _ hd
            have := WState.need_step_search (wrun_sound steps pre) hc hs y hdy
            refine ih _ (by simp only [List.length_cons] at h; omega) (pre ++ [y]) c' u rfl ?_
              ?_ hin' hd
            · rw [wrun_snoc]
              simp only [List.length_cons] at hn
              omega
            · rw [coinsOf_snoc]
              simp only [hc, Bool.false_eq_true, ↓reduceIte, List.append_nil,
                List.length_append, List.length_singleton]
              simp only [List.length_cons] at hK
              omega
          by_cases hg : gateDue (wrun steps pre) = true
          · cases c with
            | nil =>
              rw [weaveFrom_gate_nil hg, List.append_nil] at hd ⊢
              refine Or.inl ⟨hg, Or.inr ?_⟩
              simp only [List.length_cons] at hK
              omega
            | cons x c =>
              exact hgo _ rfl (weaveFrom_lead hc hs x c y u) fun _ => List.cons_ne_nil _ _
          · rw [Bool.not_eq_true] at hg
            refine hgo _ rfl (weaveFrom_search hc hg hs c y u) fun hi => ?_
            rw [wrun_snoc] at hi
            rcases (inCoin_step hi).2 with h' | h'
            · rw [hg] at h'
              cases h'
            · exact hin h'

/-- **A stage ends in order unless a search is at its cap.** For a schedule with `n` `coin`
rounds and a tape `u` with a block for every lead block of each step and for the seed and
every answer of each search, the blocks woven from any blocks `c` of the `coin` rounds and
`u` pass `stageOk`, unless a search reached its cap. -/
theorem stageOk_weave_of_alive {n : ℕ} (c u : List B) (hn : coinCount steps = n)
    (hu : searchBlocks steps ≤ u.length)
    (hd : (wrun steps (weave steps c u)).dead = false) :
    stageOk steps n u.length (weave steps c u) = true := by
  have hend : (gateDue (wrun steps (weave steps c u)) = true ∧
        (coinDue (wrun steps (weave steps c u)) = true ∨
          (weave steps c u).length < u.length + (coinsOf steps (weave steps c u)).length)) ∨
      (wrun steps (weave steps c u)).todo.isEmpty = true :=
    weaveFrom_end (steps := steps) (K := u.length) _ [] c u rfl
      (by simpa [wrun, WState.need] using hu) (by simp [coinsOf_nil])
      (fun h => by simp [inCoin, wrun] at h) hd
  have hsearch : (wrun steps (weave steps c u)).search = none := by
    rcases hend with h | h
    · exact search_of_gateDue h.1
    · rcases hs : (wrun steps (weave steps c u)).search with _ | ⟨p, k⟩
      · rfl
      · rcases wrun_sound steps (weave steps c u) hd p k hs with
          ⟨_, _, ht, _⟩ | ⟨_, _, _, _, ht, _⟩ <;> simp [ht] at h
  have hcount := coinsOf_length_add steps (weave steps c u)
  rw [stageOk, hd, hsearch]
  rcases hend with h | h
  · rcases h.2 with h' | h'
    · simp [h.1, h']
    · simp [h.1, h']
  · rw [List.isEmpty_iff] at h
    rw [h] at hcount
    simp only [coinCount, add_zero] at hcount
    simp [h, hcount, hn]

end Stage

/-! ## The probability that a stage ends at a cap, for any blocks of its `coin` rounds -/

section Prob

variable {B : Type} [Fintype B] [Nonempty B] {steps : List (WStep B)}

/-- The bound of a state is at least the indicator that it is dead. -/
theorem WState.dead_prob_le_pot {α : Type} (p : PMF α) (s : WState B) :
    p.toOuterMeasure {_u | s.dead = true} ≤ s.pot := by
  by_cases hd : s.dead = true
  · refine (toOuterMeasure_apply_le_one _ _).trans (le_of_eq ?_)
    simp [WState.pot, hd]
  · refine le_of_eq_of_le ?_ zero_le
    rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
    exact fun _ _ h => hd h

/-- A `coin` round does not raise the bound. -/
theorem WState.pot_step_coin {s : WState B} (h : coinDue s = true) (b : B) :
    (s.step b).pot ≤ s.pot := by
  rcases s with ⟨todo, search, dead, len⟩
  rcases dead with _ | _
  · rcases todo with _ | ⟨st, rest⟩
    · simp [coinDue, WState.stopped] at h
    · rcases st with lead | ⟨lead, ok, cap⟩
      · refine le_of_eq ?_
        rcases search with _ | ⟨p, k⟩
        · obtain rfl : lead = 0 := by simpa [coinDue, WState.stopped] using h
          simp [WState.step, WState.stopped, WState.pot, overflowBound]
        · have hk : ¬k + 1 < lead := by
            have : lead ≤ k + 1 := by simpa [coinDue, WState.stopped] using h
            omega
          simp [WState.step, WState.stopped, WState.pot, overflowBound, hk]
      · rcases search with _ | ⟨p, k⟩ <;> simp [coinDue, WState.stopped] at h
  · simp [coinDue, WState.stopped] at h

/-- A stage woven from fixed blocks of its `coin` rounds and a uniform tape for its searches
ends dead with probability at most the bound of its state. -/
theorem weaveFrom_dead_prob_le : ∀ (m K : ℕ) (pre c : List B), c.length + K = m →
    (uniform (Fin K → B)).toOuterMeasure
      {u | (wrun steps (pre ++ weaveFrom steps pre c (List.ofFn u))).dead = true} ≤
      (wrun steps pre).pot := by
  intro m
  induction m with
  | zero =>
    intro K pre c h
    obtain rfl : c = [] := List.length_eq_zero_iff.mp (by omega)
    obtain rfl : K = 0 := by omega
    refine le_of_eq_of_le (congrArg _ (Set.ext fun u => ?_)) (WState.dead_prob_le_pot _ _)
    simp only [Set.mem_ofPred_eq, List.ofFn_zero]
    rw [show weaveFrom steps pre [] [] = [] by rw [weaveFrom], List.append_nil]
  | succ m ih =>
    intro K pre c h
    by_cases hc : coinDue (wrun steps pre) = true
    · cases c with
      | nil =>
        refine le_of_eq_of_le (congrArg _ (Set.ext fun u => ?_)) (WState.dead_prob_le_pot _ _)
        simp only [Set.mem_ofPred_eq]
        rw [weaveFrom_coin_nil hc, List.append_nil]
      | cons x c =>
        refine le_trans (le_of_eq (congrArg _ (Set.ext fun u => ?_)))
          ((ih K (pre ++ [x]) c (by simp only [List.length_cons] at h; omega)).trans ?_)
        · simp only [Set.mem_ofPred_eq]
          rw [weaveFrom_coin hc, List.append_cons]
        · rw [wrun_snoc]
          exact WState.pot_step_coin hc x
    · rw [Bool.not_eq_true] at hc
      by_cases hs : (wrun steps pre).stopped = true
      · refine le_of_eq_of_le (congrArg _ (Set.ext fun u => ?_)) (WState.dead_prob_le_pot _ _)
        simp only [Set.mem_ofPred_eq]
        rw [weaveFrom_stopped hs, List.append_nil]
      · rw [Bool.not_eq_true] at hs
        cases K with
        | zero =>
          refine le_of_eq_of_le (congrArg _ (Set.ext fun u => ?_))
            (WState.dead_prob_le_pot _ _)
          simp only [Set.mem_ofPred_eq, List.ofFn_zero]
          rw [weaveFrom_search_nil hc, List.append_nil]
        | succ K =>
          by_cases hgc : gateDue (wrun steps pre) = true ∧ c = []
          · obtain ⟨hg, rfl⟩ := hgc
            refine le_of_eq_of_le (congrArg _ (Set.ext fun u => ?_))
              (WState.dead_prob_le_pot _ _)
            simp only [Set.mem_ofPred_eq]
            rw [weaveFrom_gate_nil hg, List.append_nil]
          have hw : ∀ (y : B) (u : List B),
              weaveFrom steps pre c (y :: u) = y :: weaveFrom steps (pre ++ [y]) c u := by
            intro y u
            by_cases hg : gateDue (wrun steps pre) = true
            · cases c with
              | nil => exact absurd ⟨hg, rfl⟩ hgc
              | cons x c => exact weaveFrom_lead hc hs x c y u
            · exact weaveFrom_search hc (by simpa using hg) hs c y u
          rw [uniform_fin_succ, ← expect_indicator, expect_bind]
          simp only [expect_map]
          refine le_trans (expect_mono fun a _ => ?_) (wrun steps pre).expect_pot_step_le
          refine le_trans (le_of_eq ?_)
            ((ih K (pre ++ [a]) c (by omega)).trans_eq (by rw [wrun_snoc]))
          rw [← expect_indicator]
          refine congrArg _ (funext fun f => ?_)
          have hcons : List.ofFn (Fin.cons a f : Fin (K + 1) → B) = a :: List.ofFn f := by
            rw [List.ofFn_succ]
            simp only [Fin.cons_zero, Fin.cons_succ]
          simp only [Set.indicator_apply, Set.mem_ofPred_eq, hcons]
          rw [hw, List.append_cons]

/-- **A stage ends at a cap with a probability that does not depend on its `coin` rounds.**
For any blocks `c` of the `coin` rounds, the stage woven from `c` and a uniform tape for its
searches ends with a search at its cap with probability at most `overflowBound steps`. -/
theorem weave_dead_prob_le (steps : List (WStep B)) (c : List B) (K : ℕ) :
    (uniform (Fin K → B)).toOuterMeasure
      {u | (wrun steps (weave steps c (List.ofFn u))).dead = true} ≤ overflowBound steps := by
  refine (weaveFrom_dead_prob_le (steps := steps) _ K [] c rfl).trans (le_of_eq ?_)
  change WState.pot ⟨steps, none, false, 0⟩ = _
  rw [WState.pot]
  simp only [Bool.false_eq_true, ↓reduceIte]

/-- Three events, one for each tape of an attempt: the probability that one holds is at most
the sum of the three. -/
theorem openTapes_union_prob_le (K₁ K₂ K₃ : ℕ) (A₁ : Set (Fin K₁ → B))
    (A₂ : Set (Fin K₂ → B)) (A₃ : Set (Fin K₃ → B)) {a₁ a₂ a₃ : ℝ≥0∞}
    (h₁ : (uniform (Fin K₁ → B)).toOuterMeasure A₁ ≤ a₁)
    (h₂ : (uniform (Fin K₂ → B)).toOuterMeasure A₂ ≤ a₂)
    (h₃ : (uniform (Fin K₃ → B)).toOuterMeasure A₃ ≤ a₃) :
    (openTapes B K₁ K₂ K₃).toOuterMeasure {u | u.1 ∈ A₁ ∨ u.2.1 ∈ A₂ ∨ u.2.2 ∈ A₃} ≤
      a₁ + (a₂ + a₃) := by
  have e₁ : openTapes B K₁ K₂ K₃ =
      (uniform (Fin K₂ → B)).bind fun b₂ => (uniform (Fin K₃ → B)).bind fun b₃ =>
        (uniform (Fin K₁ → B)).map fun b₁ => (b₁, b₂, b₃) := by
    rw [openTapes, PMF.bind_comm]
    exact congrArg _ (funext fun b₂ => PMF.bind_comm _ _ _)
  have e₂ : openTapes B K₁ K₂ K₃ =
      (uniform (Fin K₁ → B)).bind fun b₁ => (uniform (Fin K₃ → B)).bind fun b₃ =>
        (uniform (Fin K₂ → B)).map fun b₂ => (b₁, b₂, b₃) := by
    rw [openTapes]
    exact congrArg _ (funext fun b₁ => PMF.bind_comm _ _ _)
  have p₁ : (openTapes B K₁ K₂ K₃).toOuterMeasure {u | u.1 ∈ A₁} ≤ a₁ := by
    rw [e₁]
    refine toOuterMeasure_bind_le fun b₂ _ => toOuterMeasure_bind_le fun b₃ _ => ?_
    rw [PMF.toOuterMeasure_map_apply]
    exact h₁
  have p₂ : (openTapes B K₁ K₂ K₃).toOuterMeasure {u | u.2.1 ∈ A₂} ≤ a₂ := by
    rw [e₂]
    refine toOuterMeasure_bind_le fun b₁ _ => toOuterMeasure_bind_le fun b₃ _ => ?_
    rw [PMF.toOuterMeasure_map_apply]
    exact h₂
  have p₃ : (openTapes B K₁ K₂ K₃).toOuterMeasure {u | u.2.2 ∈ A₃} ≤ a₃ := by
    rw [openTapes]
    refine toOuterMeasure_bind_le fun b₁ _ => toOuterMeasure_bind_le fun b₂ _ => ?_
    rw [PMF.toOuterMeasure_map_apply]
    exact h₃
  exact (measure_union_le _ _).trans (add_le_add p₁
    ((measure_union_le _ _).trans (add_le_add p₂ p₃)))

/-- A step that fails on a view with probability at most `c` adds at most `c` to the
probability of no view. -/
theorem bind_none_prob_le {α β : Type} (p : PMF (Option α)) (k : Option α → PMF (Option β))
    {c : ℝ≥0∞} (h : ∀ a, (k (some a)).toOuterMeasure {none} ≤ c) :
    (p.bind k).toOuterMeasure {none} ≤ p.toOuterMeasure {none} + c := by
  rw [← expect_indicator, expect_bind, ← expect_indicator p, ← expect_const p c, ← expect_add]
  refine expect_mono fun o _ => ?_
  rw [expect_indicator]
  rcases o with _ | a
  · exact (toOuterMeasure_apply_le_one _ _).trans (by simp)
  · exact (h a).trans (by simp)

end Prob

/-! ## An attempt with searches -/

section Attempt

variable {h₁ h₂ : ℕ} {Ω : Type} (st₁ st₂ st₃ : List (WStep Block)) (R R₀ : Rules₃)
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ h₁ + 2 ^ h₂)) → List Digest)
  (rows₁ : Ω → Fin (2 ^ h₁) → List F128) (rows₂ : Ω → List Block → Fin (2 ^ h₂) → List F128)
  (msg₁ : Ω → List Block → List UInt8) (msg₂ : Ω → List Block → List Block → List UInt8)
  (msg₃ : Ω → List Block → List Block → List Block → List UInt8)
  (opened₁ : Ω → List Block → List Block → Finset (Fin (2 ^ h₁ + 2 ^ h₂)))
  (opened : Ω → List Block → List Block → List Block → Finset (Fin (2 ^ h₁ + 2 ^ h₂)))

/-- **A view is woven unless a search reaches its cap.** For schedules with `n₁`, `n₂`, `n₃`
`coin` rounds and tapes with a block for the digest and every answer of each search,
`weaveView` returns a view unless a stage ends with a search at its cap. -/
theorem weaveView_ne_none_of_alive {n₁ n₂ n₃ : ℕ} (hn₁ : coinCount st₁ = n₁)
    (hn₂ : coinCount st₂ = n₂) (hn₃ : coinCount st₃ = n₃)
    (u : List Block × List Block × List Block) (hu₁ : searchBlocks st₁ ≤ u.1.length)
    (hu₂ : searchBlocks st₂ ≤ u.2.1.length) (hu₃ : searchBlocks st₃ ≤ u.2.2.length)
    (v : Blake2sView₃ h₁ h₂) (hd₁ : (wrun st₁ (weave st₁ v.coins₁ u.1)).dead = false)
    (hd₂ : (wrun st₂ (weave st₂ v.coins₂ u.2.1)).dead = false)
    (hd₃ : (wrun st₃ (weave st₃ v.coins₃ u.2.2)).dead = false) :
    weaveView st₁ st₂ st₃ n₁ n₂ n₃ u v ≠ none := by
  have o₁ : stageOk st₁ n₁ u.1.length (weave st₁ v.coins₁ u.1) = true :=
    stageOk_weave_of_alive _ _ hn₁ hu₁ hd₁
  have o₂ : stageOk st₂ n₂ u.2.1.length (weave st₂ v.coins₂ u.2.1) = true :=
    stageOk_weave_of_alive _ _ hn₂ hu₂ hd₂
  have o₃ : stageOk st₃ n₃ u.2.2.length (weave st₃ v.coins₃ u.2.2) = true :=
    stageOk_weave_of_alive _ _ hn₃ hu₃ hd₃
  rw [weaveView, o₁, o₂, o₃]
  simp

/-- For any view, the tapes of the searches leave no woven view with probability at most
`overflowBound st₁ + overflowBound st₂ + overflowBound st₃`. -/
theorem weaveView_none_prob_le {n₁ n₂ n₃ : ℕ} (hn₁ : coinCount st₁ = n₁)
    (hn₂ : coinCount st₂ = n₂) (hn₃ : coinCount st₃ = n₃) (K₁ K₂ K₃ : ℕ)
    (hK₁ : searchBlocks st₁ ≤ K₁) (hK₂ : searchBlocks st₂ ≤ K₂) (hK₃ : searchBlocks st₃ ≤ K₃)
    (v : Blake2sView₃ h₁ h₂) :
    ((openTapes Block K₁ K₂ K₃).map fun u => weaveView st₁ st₂ st₃ n₁ n₂ n₃
      (List.ofFn u.1, List.ofFn u.2.1, List.ofFn u.2.2) v).toOuterMeasure {none} ≤
      overflowBound st₁ + (overflowBound st₂ + overflowBound st₃) := by
  rw [PMF.toOuterMeasure_map_apply]
  refine (measure_mono fun u hu => ?_).trans
    (openTapes_union_prob_le K₁ K₂ K₃
      {u | (wrun st₁ (weave st₁ v.coins₁ (List.ofFn u))).dead = true}
      {u | (wrun st₂ (weave st₂ v.coins₂ (List.ofFn u))).dead = true}
      {u | (wrun st₃ (weave st₃ v.coins₃ (List.ofFn u))).dead = true}
      (weave_dead_prob_le st₁ _ K₁) (weave_dead_prob_le st₂ _ K₂) (weave_dead_prob_le st₃ _ K₃))
  by_contra hcon
  have hd : (wrun st₁ (weave st₁ v.coins₁ (List.ofFn u.1))).dead = false ∧
      (wrun st₂ (weave st₂ v.coins₂ (List.ofFn u.2.1))).dead = false ∧
      (wrun st₃ (weave st₃ v.coins₃ (List.ofFn u.2.2))).dead = false := by
    refine ⟨?_, ?_, ?_⟩ <;>
    · rw [← Bool.not_eq_true]
      exact fun h => hcon (by simp [h])
  exact weaveView_ne_none_of_alive st₁ st₂ st₃ hn₁ hn₂ hn₃
    (List.ofFn u.1, List.ofFn u.2.1, List.ofFn u.2.2) (by simpa using hK₁) (by simpa using hK₂)
    (by simpa using hK₃) v hd.1 hd.2.1 hd.2.2 hu

/-- **The simulator with searches returns no view with the probability of the simulator without
them, plus that of a search at its cap.** For any simulator `sim` of an attempt without searches,
`weaveSim` on uniform randomness returns `none` with probability at most that of `sim` plus
`overflowBound st₁ + overflowBound st₂ + overflowBound st₃`. So the simulator with searches returns
a view with positive probability if `sim` does and the searches rarely reach their caps. Conditional
on `hn₁`, `hn₂`, `hn₃`, `hK₁`, `hK₂`, `hK₃`. -/
theorem weaveSim_fail_prob_le {n₁ n₂ n₃ : ℕ} (hn₁ : coinCount st₁ = n₁)
    (hn₂ : coinCount st₂ = n₂) (hn₃ : coinCount st₃ = n₃) (K₁ K₂ K₃ : ℕ)
    (hK₁ : searchBlocks st₁ ≤ K₁) (hK₂ : searchBlocks st₂ ≤ K₂) (hK₃ : searchBlocks st₃ ≤ K₃)
    {R' : Type} [Fintype R'] [Nonempty R'] (sim : R' → Option (Blake2sView₃ h₁ h₂)) :
    ((uniform (R' × Tapes₃ Block K₁ K₂ K₃)).map
        (weaveSim st₁ st₂ st₃ n₁ n₂ n₃ sim)).toOuterMeasure {none} ≤
      ((uniform R').map sim).toOuterMeasure {none} +
        (overflowBound st₁ + (overflowBound st₂ + overflowBound st₃)) := by
  have e : (uniform (R' × Tapes₃ Block K₁ K₂ K₃)).map (weaveSim st₁ st₂ st₃ n₁ n₂ n₃ sim) =
      ((uniform R').map sim).bind fun o => (openTapes Block K₁ K₂ K₃).map fun u =>
        o.bind (weaveView st₁ st₂ st₃ n₁ n₂ n₃
          (List.ofFn u.1, List.ofFn u.2.1, List.ofFn u.2.2)) := by
    rw [uniform_prod, PMF.map_bind, PMF.bind_map, openTapes_eq_uniform]
    refine congrArg _ (funext fun r => ?_)
    rw [PMF.map_comp]
    rfl
  rw [e]
  exact bind_none_prob_le _ _ fun v =>
    weaveView_none_prob_le st₁ st₂ st₃ hn₁ hn₂ hn₃ K₁ K₂ K₃ hK₁ hK₂ hK₃ v

end Attempt

end PQZcash.Hinoki.ZK
