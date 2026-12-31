module

public import PQZcash.Hinoki.Common.Bitz
public import PQZcash.Hinoki.Common.StageGame
public import PQZcash.Hinoki.Soundness.Composition.Verifier.Tied

@[expose] public section

/-!
# S1 soundness and extraction in the random oracle model

Combine the arithmetic stage proofs using the S1 reader, decoder and
game. The adversary can choose the statement and proof adaptively.
The budget includes the queries made by the verifier. Only the analysis
uses an enlarged log in which binding queries come first.
-/

namespace PQZcash.Hinoki.Common

open PQZcash.Fields PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open PQZcash.Hinoki.Composition
open scoped ENNReal NNRat

variable {key : Key} {A : Adversary} {params : Parameters}

noncomputable def stages (params : Parameters) (A : Adversary) (P : StageParts key)
    (hd : key.header.domain.length < 2 ^ 64) :
    StageWays (stageModel params) key A (stageClasses P.counts)
      (fun O s => challengeEvent key (A.runTables O).1 O P.layout P.setup s
        ((stageModel params).message key A O)) :=
  (RingSwitchTie.sixthWays P hd).append ((bitzWays P hd).append
    ((bitSumcheckWays P hd).append (pallasStageWays P hd)))

theorem stages_extra (params : Parameters) (A : Adversary) (P : StageParts key)
    (hd : key.header.domain.length < 2 ^ 64) :
    (stages params A P hd).extra.length = 2 := rfl

theorem stage_cases (P : StageParts key) (hd : key.header.domain.length < 2 ^ 64)
    {y : Result × blake3.Log} (h : StageEvent key (orderedGame key A params) params y) :
    let T := stages params A P hd
    Breaks T.ways (pairEvents ++ T.extra) y.2 ∨ TreeEvent rootOf y.2 := by
  intro T
  obtain ⟨O, layout, setup, s, msg, result, log, hl, hs, accept, extracted, event⟩ := h
  cases Option.some.inj (P.layout_eq.symm.trans hl)
  cases Option.some.inj (P.setup_eq.symm.trans hs)
  have eq : (game key A).runTables O = y.1 := (runTables_intercept _ _ _).symm.trans result
  rw [← eq, game, runTables_soundnessGame] at accept extracted event
  rw [← log] at extracted ⊢
  refine or_iff_not_imp_right.mpr fun safe => ?_
  refine T.bad O s (accept.checked safe) ?_
  have same : (stageModel params).message key A O = msg := by
    change (extract key ((orderedGame key A params).logFrom O []) (A.runTables O).2).getD [] = _
    rw [extracted]
    rfl
  rw [same]
  exact event

/-- The original eight pair events, a context guess for each of BitZ and
ring switch, and six bounds for reading the first tree. -/
def stageError (c : Counts) (budget : ℕ) : ℚ≥0 :=
  epsilon budget (Class.terms (stageClasses c)) 16

theorem stage_prob_le (P : StageParts key) (hd : key.header.domain.length < 2 ^ 64)
    {q : Blake3Oracle → ℕ} (hq : (game key A).QueryBound q) :
    let G := orderedGame key A params
    (G.runRandom []).toOuterMeasure {y | StageEvent key G params y} ≤
      bound (stageError P.counts ((∑ i, q i) + 2 * q .transcript)) := by
  intro G
  let T := stages params A P hd
  let q' := fun j => if j = Blake3Oracle.transcript then 3 * q .transcript else q j
  have ho : G.QueryBound q' := ordered_bound _ hq
  let n := ∑ i, q' i
  have ways : (G.runRandom []).toOuterMeasure {y | ∃ w ∈ T.ways, w.Bad y.2} ≤
      bound (n * ((Class.terms (stageClasses P.counts)).map Term.error).sum) := by
    refine (toOuterMeasure_exists_mem_le (G.runRandom []) T.ways
      (fun w => {y | w.Bad y.2}) (fun w => bound (n * w.term.error))
      (fun w hw => T.le w hw ho)).trans_eq ?_
    rw [sum_bound_ways, T.terms_eq]
  have events : (G.runRandom []).toOuterMeasure {y | ∃ B ∈ pairEvents ++ T.extra, B y.2} ≤
      10 * bound (pairError n) := by
    refine (toOuterMeasure_exists_mem_le (G.runRandom []) (pairEvents ++ T.extra)
      (fun B => {y | B y.2}) (fun _ => bound (pairError n)) ?_).trans_eq ?_
    · intro B hB
      rcases List.mem_append.mp hB with hb | hb
      · exact pairEvents_le ho le_rfl B hb
      · exact T.extra_le B hb ho
    · rw [List.map_const', List.sum_replicate, nsmul_eq_mul, List.length_append,
        length_pairEvents, show T.extra.length = 2 from stages_extra _ _ _ _]
      norm_num
  have tree : (G.runRandom []).toOuterMeasure {y | TreeEvent rootOf y.2} ≤
      6 * bound (pairError n) := by
    refine (treeEvent_le rootOf ho).trans_eq ?_
    rw [pairError, bound_div_natCast _ (by positivity), Nat.cast_pow, Nat.cast_ofNat]
  refine (MeasureTheory.measure_mono (fun y hy => stage_cases P hd hy)).trans
    ((or_le (or_le ways events) tree).trans_eq ?_)
  have budget : n = (∑ i, q i) + 2 * q .transcript := sum_pointsFirst_budget q
  rw [stageError, epsilon, ← budget, bound_add, bound_mul (16 : ℕ), add_assoc, ← add_mul]
  norm_num [bound]

/-- S1 uses the actual compact schedule in the opening term. The earlier
stage terms depend only on the layout, circuit and grid of the key. -/
noncomputable def verifierError (c : Counts) (params : Parameters)
    (q : Blake3Oracle → ℕ) : ℝ≥0∞ :=
  bound (stageError c ((∑ i, q i) + 2 * q .transcript)) +
    openingError params.schedule q

/-- The extractor reads the proof and the original log. The bound covers
all challenges of all five stages and all Merkle and digest events. -/
theorem extract_prob_le (P : StageParts key) (hp : parameters? key = some params)
    (hd : key.header.domain.length < 2 ^ 64)
    (hkey : key.soundnessConditions = true) (hrange : key.relation.inRange = true)
    (hc : params.schedule.workFits = true)
    {q : Blake3Oracle → ℕ} (hq : (game key A).QueryBound q) :
    ((game key A).runRandom []).toOuterMeasure {y | ExtractionFailure key y} ≤
      verifierError P.counts params q :=
  (extract_reduction_prob_le hp hkey hrange hc hq).trans
    (add_le_add (stage_prob_le P hd hq) le_rfl)

/-- A false statement has no satisfying extracted message. -/
theorem soundness_prob_le (P : StageParts key) (hp : parameters? key = some params)
    (hd : key.header.domain.length < 2 ^ 64)
    (hkey : key.soundnessConditions = true) (hrange : key.relation.inRange = true)
    (hc : params.schedule.workFits = true)
    {q : Blake3Oracle → ℕ} (hq : (game key A).QueryBound q) :
    ((game key A).runRandom []).toOuterMeasure
        {y | y.1.accepted = true ∧ ¬ ∃ msg, Satisfies key y.1.statement msg} ≤
      verifierError P.counts params q := by
  refine le_trans (MeasureTheory.measure_mono ?_) (extract_prob_le P hp hd hkey hrange hc hq)
  rintro y ⟨yes, no⟩
  exact ⟨yes, fun ⟨msg, _, sat⟩ => no ⟨msg, sat⟩⟩

end PQZcash.Hinoki.Common
