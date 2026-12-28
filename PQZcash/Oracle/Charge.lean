import PQZcash.Oracle.Intercept
import PQZcash.Oracle.Potential

/-!
# Queries that an event does not count

The bounds of `PQZcash/Oracle/Potential.lean` count every query of a computation. Some queries
cannot start an instance of an event: a query of one part of a protocol starts no test of a
challenge of another part. `ChargeBound P A n` says that the computation `A` asks at most `n`
queries with the property `P` on every path, and any number of queries without it.

* `potential_charge_prob_le`: the potential method, when a fresh answer to a query without `P`
  does not raise the potential on average. The bound has `n` times the rise of a query.
* `tests_charge_prob_le`: the bound for a family of tests, when the tests that a query without
  `P` starts have chance 0 at that moment.
* `QueryBound.chargeBound`: a computation with `q i` queries to each oracle `i` asks at most
  `∑ i, q i` queries with any property.
* `ChargeBound.intercept`: if `pre` asks no query with `P`, the computation that asks `pre`
  before each query of `A` asks at most as many queries with `P` as `A` asks queries.

## What is not here

Which queries an event of a verifier counts, and that the queries which are asked first are not
among them.
-/

namespace PQZcash.Oracle

open Finset MeasureTheory
open scoped ENNReal

namespace MultiOracleComp

universe u

variable {ι : Type*} {spec : OracleSpec ι} {α β : Type u}

/-! ## The count -/

/-- The computation asks at most `n` queries with the property `P`, on every path. A query
without the property is not counted. -/
inductive ChargeBound (P : spec.Query → Prop) : MultiOracleComp spec α → ℕ → Prop
  /-- A computation without queries is within any count. -/
  | pure (a : α) (n : ℕ) : ChargeBound P (.pure a) n
  /-- A query, with or without the property, takes one from the count. -/
  | charged {i : ι} {t : spec.domain i} {k : spec.range i → MultiOracleComp spec α} {n : ℕ}
      (h : ∀ r, ChargeBound P (k r) n) : ChargeBound P (.query i t k) (n + 1)
  /-- A query without the property takes nothing from the count. -/
  | free {i : ι} {t : spec.domain i} {k : spec.range i → MultiOracleComp spec α} {n : ℕ}
      (hx : ¬P ⟨i, t⟩) (h : ∀ r, ChargeBound P (k r) n) : ChargeBound P (.query i t k) n

/-- A computation within a count is within any larger one. -/
theorem ChargeBound.mono {P : spec.Query → Prop} {A : MultiOracleComp spec α} {n m : ℕ}
    (h : A.ChargeBound P n) (hle : n ≤ m) : A.ChargeBound P m := by
  induction h generalizing m with
  | pure a n => exact .pure a m
  | @charged i t k n _ ih =>
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    exact .charged fun r => ih r (by omega)
  | @free i t k n hx _ ih => exact .free hx fun r => ih r hle

/-- Counts add in sequence. If `A` is within `n` and whatever follows it is within `m`, then
`A >>= f` is within their sum. -/
theorem ChargeBound.bind {P : spec.Query → Prop} {A : MultiOracleComp spec α}
    {f : α → MultiOracleComp spec β} {n m : ℕ} (hA : A.ChargeBound P n)
    (hf : ∀ a, (f a).ChargeBound P m) : (A >>= f).ChargeBound P (n + m) := by
  induction hA with
  | pure a n => exact (hf a).mono (Nat.le_add_left _ _)
  | @charged i t k n _ ih =>
    rw [Nat.add_right_comm]
    exact ChargeBound.charged (t := t) ih
  | @free i t k n hx _ ih => exact ChargeBound.free (t := t) hx ih

/-- One more query to an oracle is one more query in all. -/
theorem sum_update_add_one [DecidableEq ι] [Fintype ι] (q : ι → ℕ) (i : ι) :
    ∑ j, Function.update q i (q i + 1) j = (∑ j, q j) + 1 := by
  have hterm : ∀ j, Function.update q i (q i + 1) j = q j + if j = i then 1 else 0 := by
    intro j
    rcases eq_or_ne j i with rfl | hj
    · simp
    · simp [hj]
  rw [sum_congr rfl fun j _ => hterm j, sum_add_distrib, sum_ite_eq' univ i]
  simp

/-- **A budget is a count for any property.** A computation with at most `q i` queries to each
oracle `i` asks at most `∑ i, q i` queries with the property. -/
theorem QueryBound.chargeBound [DecidableEq ι] [Fintype ι] (P : spec.Query → Prop)
    {A : MultiOracleComp spec α} {q : ι → ℕ} (hq : A.QueryBound q) :
    A.ChargeBound P (∑ i, q i) := by
  induction hq with
  | pure a q => exact .pure a _
  | @query i t k q _ ih =>
    rw [sum_update_add_one]
    exact .charged ih

/-- **The count with the queries of `pre`.** If `A` makes at most `q i` queries to each oracle
`i`, and `pre` of a query asks no query with the property `P`, then the computation with the
queries of `pre` asks at most `∑ i, q i` queries with `P`: those of `A`. -/
theorem ChargeBound.intercept [DecidableEq ι] [Fintype ι] {P : spec.Query → Prop}
    {pre : spec.Query → MultiOracleComp spec β} (hpre : ∀ x, (pre x).ChargeBound P 0)
    {A : MultiOracleComp spec α} {q : ι → ℕ} (hA : A.QueryBound q) :
    (MultiOracleComp.intercept pre A).ChargeBound P (∑ i, q i) := by
  induction hA with
  | pure a q => exact .pure a _
  | @query i t k q _ ih =>
    rw [sum_update_add_one]
    have h := ChargeBound.bind (hpre ⟨i, t⟩) fun _ => ChargeBound.charged (t := t) ih
    rwa [Nat.zero_add] at h

/-! ## The potential method -/

section Random

variable [DecidableEq ι] [∀ i, DecidableEq (spec.domain i)] [∀ i, Fintype (spec.range i)]
  [∀ i, Nonempty (spec.range i)]

/-- **The potential method, for the queries that count.** Suppose that a log with the property
`Bad` has potential at least 1, that a uniform answer to a fresh query with the property `P`
raises the potential by at most `c` on average, and that one to a fresh query without `P` does
not raise it. Then a run that asks at most `n` queries with `P` ends with a log that has `Bad`
with probability at most the potential of the log that it starts from, and `n * c`. -/
theorem potential_charge_prob_le {P : spec.Query → Prop} {Φ : spec.Log → ℝ≥0∞} {c : ℝ≥0∞}
    (hstep : ∀ (log : spec.Log) (x : spec.Query), log.NodupKeys → log.dlookup x = none → P x →
      ∑ r, uniform (spec.range x.1) r * Φ (⟨x, r⟩ :: log) ≤ Φ log + c)
    (hfree : ∀ (log : spec.Log) (x : spec.Query), log.NodupKeys → log.dlookup x = none → ¬P x →
      ∑ r, uniform (spec.range x.1) r * Φ (⟨x, r⟩ :: log) ≤ Φ log)
    {Bad : spec.Log → Prop} (hBad : ∀ log, Bad log → 1 ≤ Φ log)
    {A : MultiOracleComp spec α} {n : ℕ} (hn : A.ChargeBound P n) {log : spec.Log}
    (hlog : log.NodupKeys) :
    (A.runRandom log).toOuterMeasure {y | Bad y.2} ≤ Φ log + n * c := by
  classical
  -- After a fresh query, the chance is the average over the answer of the chance of the rest.
  have hquery : ∀ {i : ι} {t : spec.domain i} {k : spec.range i → MultiOracleComp spec α}
      {log : spec.Log} {b : ℝ≥0∞},
      (∀ r, ((k r).runRandom (⟨⟨i, t⟩, r⟩ :: log)).toOuterMeasure {y | Bad y.2}
        ≤ Φ (⟨⟨i, t⟩, r⟩ :: log) + b) →
      ((uniform (spec.range i)).bind fun r =>
          (k r).runRandom (⟨⟨i, t⟩, r⟩ :: log)).toOuterMeasure {y | Bad y.2}
        ≤ ∑ r, uniform (spec.range i) r * Φ (⟨⟨i, t⟩, r⟩ :: log) + b := by
    intro i t k log b h
    set U := uniform (spec.range i)
    calc (U.bind _).toOuterMeasure _
        = ∑' r, U r * ((k r).runRandom (⟨⟨i, t⟩, r⟩ :: log)).toOuterMeasure {y | Bad y.2} :=
          PMF.toOuterMeasure_bind_apply ..
      _ ≤ ∑' r, (U r * Φ (⟨⟨i, t⟩, r⟩ :: log) + U r * b) :=
          ENNReal.tsum_le_tsum fun r => by
            rw [← mul_add]
            exact mul_le_mul_right (h r) _
      _ = ∑ r, U r * Φ (⟨⟨i, t⟩, r⟩ :: log) + b := by
          rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, U.tsum_coe, one_mul, tsum_fintype]
  induction hn generalizing log with
  | pure a n =>
    rw [runRandom, PMF.toOuterMeasure_pure_apply]
    split
    · rename_i h
      exact (hBad log h).trans le_self_add
    · exact zero_le
  | @charged i t k n _ ih =>
    have hcount : ((n + 1 : ℕ) : ℝ≥0∞) * c = c + n * c := by
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
    rw [runRandom]
    split
    · exact (ih _ hlog).trans (by rw [hcount]; exact add_le_add_right le_add_self _)
    · rename_i hnone
      have hnodup (r : spec.range i) : (⟨⟨i, t⟩, r⟩ :: log : spec.Log).NodupKeys :=
        List.nodupKeys_cons.mpr ⟨List.dlookup_eq_none.mp hnone, hlog⟩
      refine (hquery fun r => ih r (hnodup r)).trans ?_
      rw [hcount, ← add_assoc]
      refine add_le_add_left ?_ _
      by_cases hx : P ⟨i, t⟩
      · exact hstep log ⟨i, t⟩ hlog hnone hx
      · exact (hfree log ⟨i, t⟩ hlog hnone hx).trans le_self_add
  | @free i t k n hx _ ih =>
    rw [runRandom]
    split
    · exact ih _ hlog
    · rename_i hnone
      have hnodup (r : spec.range i) : (⟨⟨i, t⟩, r⟩ :: log : spec.Log).NodupKeys :=
        List.nodupKeys_cons.mpr ⟨List.dlookup_eq_none.mp hnone, hlog⟩
      exact (hquery fun r => ih r (hnodup r)).trans
        (add_le_add_left (hfree log ⟨i, t⟩ hlog hnone hx) _)

/-- **Tests that take several queries, for the queries that count.** Each query starts the
tests of `newStarts`. The chances of the tests that one query with the property `P` starts, at
the moment when it is asked, add up to at most `δ`, and the tests that a query without `P`
starts have chance 0 at that moment. Then a run that asks at most `n` queries with `P` ends
with a started test of chance 1 with probability at most `n * δ`. A property `Excl` of the log
that stays once it holds is left out, as in `tests_prob_le`. -/
theorem tests_charge_prob_le {Start : Type*} (C : Start → MultiOracleComp spec Bool)
    (newStarts : spec.Log → spec.Query → List Start) {P : spec.Query → Prop} {δ : ℝ≥0∞}
    {Excl : spec.Log → Prop}
    (hExcl : ∀ (log : spec.Log) (e : Σ x : spec.Query, spec.range x.1),
      Excl log → Excl (e :: log))
    (hcharge : ∀ (log : spec.Log) (x : spec.Query), log.NodupKeys → log.dlookup x = none →
      ¬Excl log → P x → ((newStarts log x).map fun s => chance (C s) log).sum ≤ δ)
    (hfree : ∀ (log : spec.Log) (x : spec.Query), log.NodupKeys → log.dlookup x = none →
      ¬Excl log → ¬P x → ((newStarts log x).map fun s => chance (C s) log).sum = 0)
    {A : MultiOracleComp spec α} {n : ℕ} (hn : A.ChargeBound P n) :
    (A.runRandom []).toOuterMeasure
        {y | ¬Excl y.2 ∧ ∃ s ∈ startedBy newStarts y.2, chance (C s) y.2 = 1}
      ≤ n * δ := by
  classical
  -- The potential of a log: the chances of the tests that it has started, and 0 with `Excl`.
  let Φ : spec.Log → ℝ≥0∞ := fun log =>
    if Excl log then 0 else ((startedBy newStarts log).map fun s => chance (C s) log).sum
  have hΦ (log : spec.Log) (h : ¬Excl log) :
      Φ log = ((startedBy newStarts log).map fun s => chance (C s) log).sum := ite_eq_right h
  -- A fresh answer raises the potential by the chances of the tests that its query starts.
  have hrise : ∀ (log : spec.Log) (x : spec.Query), log.dlookup x = none →
      ∑ r, uniform (spec.range x.1) r * Φ (⟨x, r⟩ :: log)
        ≤ Φ log + if Excl log then 0
          else ((newStarts log x).map fun s => chance (C s) log).sum := by
    intro log x hx
    by_cases hexcl : Excl log
    · have hzero (r : spec.range x.1) : Φ (⟨x, r⟩ :: log) = 0 :=
        ite_eq_left (hExcl log _ hexcl)
      simp [hzero]
    · have hle (r : spec.range x.1) : Φ (⟨x, r⟩ :: log)
          ≤ ((newStarts log x).map fun s => chance (C s) (⟨x, r⟩ :: log)).sum
            + ((startedBy newStarts log).map fun s => chance (C s) (⟨x, r⟩ :: log)).sum := by
        by_cases hexcl' : Excl (⟨x, r⟩ :: log)
        · rw [show Φ (⟨x, r⟩ :: log) = 0 from ite_eq_left hexcl']
          exact zero_le
        · rw [hΦ _ hexcl', startedBy, List.map_append, List.sum_append]
      calc ∑ r, uniform (spec.range x.1) r * Φ (⟨x, r⟩ :: log)
          ≤ ∑ r, uniform (spec.range x.1) r
              * (((newStarts log x).map fun s => chance (C s) (⟨x, r⟩ :: log)).sum
                + ((startedBy newStarts log).map fun s => chance (C s) (⟨x, r⟩ :: log)).sum) :=
            sum_le_sum fun r _ => mul_le_mul_right (hle r) _
        _ = ((newStarts log x).map fun s => chance (C s) log).sum
              + ((startedBy newStarts log).map fun s => chance (C s) log).sum := by
            simp_rw [mul_add, sum_add_distrib, sum_mul_list_sum, chance_cons _ hx]
        _ = _ := by rw [ite_eq_right hexcl, hΦ log hexcl, add_comm]
  have hstep : ∀ (log : spec.Log) (x : spec.Query), log.NodupKeys → log.dlookup x = none →
      P x → ∑ r, uniform (spec.range x.1) r * Φ (⟨x, r⟩ :: log) ≤ Φ log + δ := by
    intro log x hnodup hx hP
    refine (hrise log x hx).trans (add_le_add_right ?_ _)
    split
    · exact zero_le
    · next hexcl => exact hcharge log x hnodup hx hexcl hP
  have hstay : ∀ (log : spec.Log) (x : spec.Query), log.NodupKeys → log.dlookup x = none →
      ¬P x → ∑ r, uniform (spec.range x.1) r * Φ (⟨x, r⟩ :: log) ≤ Φ log := by
    intro log x hnodup hx hP
    refine (hrise log x hx).trans_eq ?_
    split
    · exact add_zero _
    · next hexcl => rw [hfree log x hnodup hx hexcl hP, add_zero]
  have hBad : ∀ log : spec.Log,
      (¬Excl log ∧ ∃ s ∈ startedBy newStarts log, chance (C s) log = 1) → 1 ≤ Φ log := by
    rintro log ⟨hexcl, s, hs, hchance⟩
    rw [hΦ log hexcl, ← hchance]
    exact List.single_le_sum (fun _ _ => zero_le) _ (List.mem_map.mpr ⟨s, hs, rfl⟩)
  refine (potential_charge_prob_le hstep hstay hBad hn List.nodupKeys_nil).trans_eq ?_
  have hzero : Φ [] = 0 := by
    by_cases h : Excl []
    · exact ite_eq_left h
    · rw [hΦ [] h]
      rfl
  rw [hzero, zero_add]

end Random

end MultiOracleComp

end PQZcash.Oracle
