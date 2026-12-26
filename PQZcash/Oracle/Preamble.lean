import PQZcash.Oracle.Potential

/-!
# A test that asks first

A test of `PQZcash/Oracle/Potential.lean` is any computation with the oracles that returns a
truth value. The smallest tests ask the queries of one event and decide by a set that is fixed
before. Some sets are not fixed before: they depend on answers that nobody has asked for yet.
The test of such an event asks for those answers itself, and then goes on as the test for the
set that they give.

* `chance_bind_le`: the chance of a test `C >>= k` is at most `δ`, if the chance of every
  `k a` is at most `δ` when the log has, on top of what it had, any answers to queries that `C`
  can make. So the first part of a test costs nothing, as long as what follows has its chance
  whatever the first part was answered.
* `C.only P` is the computation `C` cut at its first query without the property `P`: it returns
  `none` there. It makes only queries with `P` (`of_reaches_only`), and against functions for
  which every query of `C` has `P`, it is `C` (`runTables_only`, `queries_only`). A test that
  asks first is cut in this way, so that its first part can make no query of what follows.
* `reaches_bind`: a query of `C >>= k` is one of `C`, or one of some `k a`.

## What is proved

The three, for every computation. Which tests a verifier has is not proved here.
-/

namespace PQZcash.Oracle.MultiOracleComp

open Finset
open scoped ENNReal

variable {ι : Type*} {spec : OracleSpec ι}

/-! ## The queries of two computations in sequence -/

/-- A query that two computations in sequence make on some path is one of the first, or one of
the second after some result of the first. -/
theorem reaches_bind {α β : Type} {C : MultiOracleComp spec α} {k : α → MultiOracleComp spec β}
    {x : spec.Query} (h : (C >>= k).Reaches x) : C.Reaches x ∨ ∃ a, (k a).Reaches x := by
  induction C with
  | pure a => exact Or.inr ⟨a, h⟩
  | query i t f ih =>
    rcases reaches_query_iff.mp (show (MultiOracleComp.query i t fun r => f r >>= k).Reaches x
      from h) with rfl | ⟨r, hr⟩
    · exact Or.inl (.here i t f)
    · exact (ih r hr).imp_left fun h => .later r h

/-! ## A computation cut at a query -/

/-- **A computation cut at its first query without a property**: it goes on as the computation
does while the queries have the property `P`, and returns `none` at the first that has not. -/
def only {α : Type*} (P : spec.Query → Bool) :
    MultiOracleComp spec α → MultiOracleComp spec (Option α)
  | .pure a => .pure (some a)
  | .query i t k => if P ⟨i, t⟩ then .query i t fun r => only P (k r) else .pure none

/-- A cut computation makes only queries with the property. -/
theorem of_reaches_only {α : Type*} {P : spec.Query → Bool} {C : MultiOracleComp spec α}
    {x : spec.Query} (h : (C.only P).Reaches x) : P x = true := by
  induction C with
  | pure a => exact absurd h (not_reaches_pure _ _)
  | query i t k ih =>
    rw [only] at h
    split at h
    · next hP =>
      rcases reaches_query_iff.mp h with rfl | ⟨r, hr⟩
      · exact hP
      · exact ih r hr
    · exact absurd h (not_reaches_pure _ _)

/-- Against functions for which every query of a computation has the property, the cut
computation returns what the computation returns. -/
theorem runTables_only {α : Type*} {P : spec.Query → Bool} {C : MultiOracleComp spec α}
    (O : spec.Tables) (h : ∀ x ∈ C.queries O, P x = true) :
    (C.only P).runTables O = some (C.runTables O) := by
  induction C with
  | pure a => rfl
  | query i t k ih =>
    rw [only, ite_eq_left (h _ List.mem_cons_self)]
    exact ih (O i t) fun x hx => h x (List.mem_cons_of_mem _ hx)

/-- Against functions for which every query of a computation has the property, the cut
computation asks the queries of the computation. -/
theorem queries_only {α : Type*} {P : spec.Query → Bool} {C : MultiOracleComp spec α}
    (O : spec.Tables) (h : ∀ x ∈ C.queries O, P x = true) :
    (C.only P).queries O = C.queries O := by
  induction C with
  | pure a => rfl
  | query i t k ih =>
    rw [only, ite_eq_left (h _ List.mem_cons_self)]
    exact congrArg (List.cons _) (ih (O i t) fun x hx => h x (List.mem_cons_of_mem _ hx))

/-! ## The chance of a test that asks first -/

variable [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)]
  [∀ i, Fintype (spec.range i)] [∀ i, Nonempty (spec.range i)]

/-- **The chance of a test that asks first.** Take a computation `C` and a test `k a` for each
of its results. If the chance of every `k a` is at most `δ` given the log with any answers to
queries of `C` on top, then the chance of the test that runs `C` and goes on with the test of
its result is at most `δ` given the log. -/
theorem chance_bind_le {α : Type} (C : MultiOracleComp spec α)
    (k : α → MultiOracleComp spec Bool) {δ : ℝ≥0∞} (log : spec.Log)
    (h : ∀ (a : α) (rest : spec.Log), (∀ e ∈ rest, C.Reaches e.1) →
      chance (k a) (rest ++ log) ≤ δ) :
    chance (C >>= k) log ≤ δ := by
  induction C generalizing log with
  | pure a => exact h a [] fun _ he => by cases he
  | query i t f ih =>
    change chance (.query i t fun r => f r >>= k) log ≤ δ
    rw [chance_query]
    cases log.dlookup ⟨i, t⟩ with
    | some r => exact ih r log fun a rest hrest => h a rest fun e he => .later r (hrest e he)
    | none =>
      have hsum : ∑ r, uniform (spec.range i) r = 1 :=
        (tsum_fintype fun r => uniform (spec.range i) r).symm.trans (PMF.tsum_coe _)
      refine (sum_le_sum fun r _ => mul_le_mul_right
        (ih r (⟨⟨i, t⟩, r⟩ :: log) fun a rest hrest => ?_) _).trans_eq ?_
      · have hall : ∀ e ∈ rest ++ [(⟨⟨i, t⟩, r⟩ : Σ x : spec.Query, spec.range x.1)],
            (MultiOracleComp.query i t f).Reaches e.1 := by
          intro e he
          rcases List.mem_append.mp he with he | he
          · exact .later r (hrest e he)
          · rw [List.mem_singleton.mp he]
            exact .here i t f
        have hle := h a _ hall
        rwa [List.append_assoc, List.singleton_append] at hle
      · rw [← sum_mul, hsum, one_mul]

end PQZcash.Oracle.MultiOracleComp
