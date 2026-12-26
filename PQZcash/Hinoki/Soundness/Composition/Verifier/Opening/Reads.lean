import PQZcash.Hinoki.Soundness.Composition.Verifier.Opening.Recorded
import PQZcash.Hinoki.Soundness.Composition.Verifier.Opening.Ties

/-!
# The transcript at a round fixes what the exchange read before

The ties of the opening take `Reads p round parse`: for an exchange from the opening's header,
what it read and sampled before a round is a function `parse` of the history of the transcript
at the round's station. This file proves it, for the rounds up to the queries of the first
level, from the recorded property of the steps
(`PQZcash/Hinoki/Soundness/Composition/Verifier/Opening/Recorded.lean`).

## From two runs to a function

`RunAt p round history before` says that some accepted exchange from the opening's header comes
to the round's station with the history `history`, having read `before`. `Fixes p round` says
that two such runs with one history read the same. `parseOf p round` is then the function that
gives a history what a run with that history read, and `reads_of_fixes` is `Reads` for it.

## Two runs with one history

Two runs that come to one history started from the same header (`agree_of_headers`): the
header's messages are the first of the history, and they are as many in both, since the
weights are for the whole committed message. From there the steps are compared one by one
(`Composition.Frame.Same.of_prefixes`): the history after each step of both runs is a prefix of
the common history, so the two steps returned the same and left states that agree.
`same_batched`, `same_folded`, `same_rooted`, `same_pinned` and `same_claimed` go from station
to station. `same_foldsAt` and `before_eq_of_foldStation` go to a fold of a level and into it.

## What is proved, and what is not

Proved: `Fixes`, and so `Reads` for `parseOf`, for the first batch, each challenge of each fold
of the first level, the points that bind the second level, and the positions of the first
level's queries (`fixes_batch`, `fixes_firstFold`, `fixes_pin`, `fixes_firstQueries`). The
rounds after the first level's queries are not here: they need the queries of a level
recorded, and are in `PQZcash/Hinoki/Soundness/Composition/Verifier/Opening/Later.lean`.
-/

namespace PQZcash.Hinoki.Composition.Opening

open CompPoly PQZcash.Fields BF128Ghash
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open RingSwitch (PackedClaim)
open Beep (Exchange Fold Folded Messages Policy Security Round Tier Part points work fields
  hashes fold folds foldSamples header noRows result_refuseFor)

/-! ## From two runs to a function -/

/-- **A run comes to a round with a history, having read `before`**: some accepted exchange
with two binding points, from the opening's header for a claim with weights for the whole
committed message and nothing recorded, comes to the round's station with that history. -/
def RunAt (p : Policy) (round : Round) (history : List Transcript.Entry) (before : Messages) :
    Prop :=
  ∃ (O : blake3.Tables) (known : List blake3.Query) (attempts : ℕ) (claim : PackedClaim)
    (extended bindingPoints : List F128) (e : Exchange) (m : Messages) (st : Stations)
    (s : Exchange),
    bindingPoints.length = 2 ∧ extended.length = 2 ^ p.packedLog
      ∧ e.transcript = (Transcript.new .opening).absorbAll (header p claim extended)
      ∧ e.levels = [] ∧ e.checks = [] ∧ e.reason = none
      ∧ Ran O known attempts p p.firstSecurity p.secondSecurity claim bindingPoints e m st
      ∧ Station O p e m st round s ∧ s.transcript.history = history ∧ m.before round = before

/-- **The history at a round fixes what was read before it**: two runs that come to the round
with one history read the same. -/
def Fixes (p : Policy) (round : Round) : Prop :=
  ∀ history before before', RunAt p round history before → RunAt p round history before' →
    before = before'

open Classical in
/-- **What a run with a history read before a round**, if there is such a run. -/
noncomputable def parseOf (p : Policy) (round : Round) (history : List Transcript.Entry) :
    Messages :=
  if h : ∃ before, RunAt p round history before then h.choose
  else { folded := Folded.blank, opening := noRows }

/-- **A history that fixes what was read gives `Reads`.** -/
theorem reads_of_fixes {p : Policy} {round : Round} (h : Fixes p round) :
    Reads p round (parseOf p round) := by
  intro O known attempts claim extended bindingPoints e m st s hpoints hextended he hlevels
    hchecks hreason hran hstation
  have hrun : RunAt p round s.transcript.history (m.before round) :=
    ⟨O, known, attempts, claim, extended, bindingPoints, e, m, st, s, hpoints, hextended, he,
      hlevels, hchecks, hreason, hran, hstation, rfl, rfl⟩
  have hex : ∃ before, RunAt p round s.transcript.history before := ⟨_, hrun⟩
  unfold parseOf
  simp only [hex, ↓reduceDIte]
  exact h _ _ _ hrun hex.choose_spec

/-! ## Histories that grow -/

/-- The history of a transcript that grew starts with the history before. -/
theorem Grown.prefix {s s' : Exchange} (h : Grown s s') :
    s.transcript.history <+: s'.transcript.history := by
  obtain ⟨entries, hs', -⟩ := h
  rw [hs']
  exact List.prefix_append _ _

/-- The state before a fold grew from the state before the folds. -/
theorem FoldsAt.grown {O : blake3.Tables} {foldWork batchWork : ℕ} :
    ∀ {samples : List ℕ} {first : Bool} {e : Exchange} {fs : List Fold} {index : ℕ}
      {t : Exchange}, FoldsAt O foldWork batchWork samples first e fs index t → Grown e t
  | [], _, _, _, _, _, h => absurd h (by simp [FoldsAt])
  | samples :: rest, _, _, _, 0, _, h => by
    have ht : _ = _ := h
    exact Grown.of_eq (by rw [ht])
  | samples :: rest, _, _, [], index + 1, _, h => absurd h (by simp [FoldsAt])
  | samples :: rest, _, _, f :: fs, index + 1, _, h => by
    obtain ⟨e', hfold, hat⟩ := h
    exact (grown_fold hfold).trans (FoldsAt.grown hat)

/-- The state inside a fold before one of its challenges grew from the state before the
fold. -/
theorem FoldStation.grown {O : blake3.Tables} {foldWork samples : ℕ} {s t : Exchange}
    {part : Part} (h : FoldStation O foldWork samples s part t) : Grown s t := by
  cases part with
  | points =>
    have ht : _ = _ := h
    exact Grown.of_eq (by rw [ht])
  | challenge =>
    obtain ⟨deep, s₁, evaluations, s₂, polynomial, h₁, h₂, h₃⟩ := h
    exact (grown_points h₁).trans ((grown_fields h₂).trans (grown_fields h₃))
  | batch =>
    obtain ⟨deep, s₁, evaluations, s₂, polynomial, s₃, worked, s₄, challenge, h₁, h₂, h₃, h₄,
      h₅⟩ := h
    exact (grown_points h₁).trans ((grown_fields h₂).trans ((grown_fields h₃).trans
      ((grown_work h₄).trans (grown_points h₅))))

/-! ## Two runs from one header -/

/-- **Two runs with one history started from the same header.** Two states whose transcripts
are the opening's headers, with weights for the whole committed message, and whose histories
start one list, have the same transcript, and the two claims have the same root, binding
evaluations and target. With nothing recorded in either, the states agree. -/
theorem agree_of_headers {p : Policy} {claim claim' : PackedClaim}
    {extended extended' : List F128} {e e' : Exchange}
    (he : e.transcript = (Transcript.new .opening).absorbAll (header p claim extended))
    (he' : e'.transcript = (Transcript.new .opening).absorbAll (header p claim' extended'))
    (hextended : extended.length = 2 ^ p.packedLog)
    (hextended' : extended'.length = 2 ^ p.packedLog)
    (hlevels : e.levels = []) (hchecks : e.checks = []) (hreason : e.reason = none)
    (hlevels' : e'.levels = []) (hchecks' : e'.checks = []) (hreason' : e'.reason = none)
    {whole : List Transcript.Entry} (h : e.transcript.history <+: whole)
    (h' : e'.transcript.history <+: whole) :
    beepFrame.Agree e e' ∧ claim.root = claim'.root
      ∧ claim.bindingValues = claim'.bindingValues ∧ claim.target = claim'.target := by
  have hlength : e.transcript.history.length = e'.transcript.history.length := by
    rw [he, he', history_header, history_header]
    simp [header, Beep.policyHeader, hextended, hextended']
  have hhistory : e.transcript.history = e'.transcript.history :=
    (List.prefix_of_prefix_length_le h h' hlength.le).eq_of_length hlength
  have htranscript : e.transcript = e'.transcript := by
    have hcontext : e.transcript.context = e'.transcript.context := by rw [he, he']; rfl
    cases hmk : e.transcript with
    | mk context history =>
      cases hmk' : e'.transcript with
      | mk context' history' =>
        rw [hmk, hmk'] at hcontext hhistory
        cases hcontext
        cases hhistory
        rfl
  have hstate : ∀ (claim : PackedClaim) (extended : List F128) (e : Exchange),
      e.transcript = (Transcript.new .opening).absorbAll (header p claim extended) →
      extended.length = 2 ^ p.packedLog →
      Gives p (fun _ => { folded := Folded.blank, opening := noRows })
        (fixedOf claim extended { folded := Folded.blank, opening := noRows }) e.transcript :=
    fun claim extended e he hextended => ⟨hextended, ⟨claim.context, [], by
      rw [he]
      change (⟨.opening, [] ++ _⟩ : Transcript) = ⟨.opening, _ ++ []⟩
      rw [List.nil_append, List.append_nil]
      rfl⟩, rfl⟩
  have hfixed := (hstate claim extended e he hextended).eq
    (htranscript ▸ hstate claim' extended' e' he' hextended')
  exact ⟨⟨htranscript, by rw [hlevels, hlevels'], by rw [hchecks, hchecks'],
    by rw [hreason, hreason']⟩, congrArg Fixed.root hfixed, congrArg Fixed.values hfixed,
    congrArg Fixed.target hfixed⟩

section Two

variable {p : Policy} {O O' : blake3.Tables} {known known' : List blake3.Query}
  {attempts attempts' : ℕ} {claim claim' : PackedClaim} {bindingPoints bindingPoints' : List F128}
  {e e' : Exchange} {m m' : Messages} {st st' : Stations}

/-- **Two runs up to the first batch**: if the histories after the batch start one list, the
two batches are the same, and the states agree. -/
theorem same_batched
    (hran : Ran O known attempts p p.firstSecurity p.secondSecurity claim bindingPoints e m st)
    (hran' : Ran O' known' attempts' p p.firstSecurity p.secondSecurity claim' bindingPoints' e'
      m' st')
    (hpoints : bindingPoints.length = 2) (hpoints' : bindingPoints'.length = 2)
    (hagree : beepFrame.Agree e e') {whole : List Transcript.Entry}
    (h : st.batched.transcript.history <+: whole)
    (h' : st'.batched.transcript.history <+: whole) :
    m.folded.batch = m'.folded.batch ∧ beepFrame.Agree st.batched st'.batched := by
  have hbatch := hran.batch.result
  have hbatch' := hran'.batch.result
  rw [hpoints] at hbatch
  rw [hpoints'] at hbatch'
  obtain ⟨-, hworked⟩ := (recorded_work _).same.of_prefixes hagree hran.firstWork.result
    hran'.firstWork.result ((grown_points hbatch).prefix.trans h)
    ((grown_points hbatch').prefix.trans h')
  exact (recorded_points _).same.of_prefixes hworked hbatch hbatch' h h'

/-- **Two runs up to the folds of the first level**: the batches and the folds are the same. -/
theorem same_folded
    (hran : Ran O known attempts p p.firstSecurity p.secondSecurity claim bindingPoints e m st)
    (hran' : Ran O' known' attempts' p p.firstSecurity p.secondSecurity claim' bindingPoints' e'
      m' st')
    (hpoints : bindingPoints.length = 2) (hpoints' : bindingPoints'.length = 2)
    (hagree : beepFrame.Agree e e') {whole : List Transcript.Entry}
    (h : st.folded.transcript.history <+: whole)
    (h' : st'.folded.transcript.history <+: whole) :
    m.folded.batch = m'.folded.batch ∧ m.folded.first = m'.folded.first
      ∧ beepFrame.Agree st.folded st'.folded := by
  obtain ⟨hbatch, hbatched⟩ := same_batched hran hran' hpoints hpoints' hagree
    ((grown_folds hran.firstFolds.result).prefix.trans h)
    ((grown_folds hran'.firstFolds.result).prefix.trans h')
  obtain ⟨hfirst, hfolded⟩ := (recorded_folds _ _ _ _).same.of_prefixes hbatched
    hran.firstFolds.result hran'.firstFolds.result h h'
  exact ⟨hbatch, hfirst, hfolded⟩

/-- **Two runs up to the root of the second level**: the root is the same too. -/
theorem same_rooted
    (hran : Ran O known attempts p p.firstSecurity p.secondSecurity claim bindingPoints e m st)
    (hran' : Ran O' known' attempts' p p.firstSecurity p.secondSecurity claim' bindingPoints' e'
      m' st')
    (hpoints : bindingPoints.length = 2) (hpoints' : bindingPoints'.length = 2)
    (hagree : beepFrame.Agree e e') {whole : List Transcript.Entry}
    (h : st.rooted.transcript.history <+: whole)
    (h' : st'.rooted.transcript.history <+: whole) :
    m.folded.batch = m'.folded.batch ∧ m.folded.first = m'.folded.first
      ∧ m.folded.root = m'.folded.root ∧ beepFrame.Agree st.rooted st'.rooted := by
  obtain ⟨roots, hroot, hm⟩ := hran.root
  obtain ⟨roots', hroot', hm'⟩ := hran'.root
  obtain ⟨hbatch, hfirst, hfolded⟩ := same_folded hran hran' hpoints hpoints' hagree
    ((grown_hashes hroot.result).prefix.trans h) ((grown_hashes hroot'.result).prefix.trans h')
  obtain ⟨hroots, hrooted⟩ := (recorded_hashes 1).same.of_prefixes hfolded hroot.result
    hroot'.result h h'
  exact ⟨hbatch, hfirst, by rw [hm, hm', hroots], hrooted⟩

/-- **Two runs up to the points that bind the second level**: the points are the same too. -/
theorem same_pinned
    (hran : Ran O known attempts p p.firstSecurity p.secondSecurity claim bindingPoints e m st)
    (hran' : Ran O' known' attempts' p p.firstSecurity p.secondSecurity claim' bindingPoints' e'
      m' st')
    (hpoints : bindingPoints.length = 2) (hpoints' : bindingPoints'.length = 2)
    (hagree : beepFrame.Agree e e') {whole : List Transcript.Entry}
    (h : st.pinned.transcript.history <+: whole)
    (h' : st'.pinned.transcript.history <+: whole) :
    m.folded.batch = m'.folded.batch ∧ m.folded.first = m'.folded.first
      ∧ m.folded.root = m'.folded.root ∧ m.folded.pinPoints = m'.folded.pinPoints
      ∧ beepFrame.Agree st.pinned st'.pinned := by
  obtain ⟨hbatch, hfirst, hroot, hrooted⟩ := same_rooted hran hran' hpoints hpoints' hagree
    ((grown_points hran.pin.result).prefix.trans h)
    ((grown_points hran'.pin.result).prefix.trans h')
  obtain ⟨hpin, hpinned⟩ := (recorded_points _).same.of_prefixes hrooted hran.pin.result
    hran'.pin.result h h'
  exact ⟨hbatch, hfirst, hroot, hpin, hpinned⟩

/-- **Two runs up to the evaluations at those points**: the evaluations are the same too. -/
theorem same_claimed
    (hran : Ran O known attempts p p.firstSecurity p.secondSecurity claim bindingPoints e m st)
    (hran' : Ran O' known' attempts' p p.firstSecurity p.secondSecurity claim' bindingPoints' e'
      m' st')
    (hpoints : bindingPoints.length = 2) (hpoints' : bindingPoints'.length = 2)
    (hagree : beepFrame.Agree e e') {whole : List Transcript.Entry}
    (h : st.claimed.transcript.history <+: whole)
    (h' : st'.claimed.transcript.history <+: whole) :
    m.folded.batch = m'.folded.batch ∧ m.folded.first = m'.folded.first
      ∧ m.folded.root = m'.folded.root ∧ m.folded.pinPoints = m'.folded.pinPoints
      ∧ m.folded.pinClaims = m'.folded.pinClaims ∧ beepFrame.Agree st.claimed st'.claimed := by
  obtain ⟨hbatch, hfirst, hroot, hpin, hpinned⟩ := same_pinned hran hran' hpoints hpoints' hagree
    ((grown_fields hran.pinClaims.result).prefix.trans h)
    ((grown_fields hran'.pinClaims.result).prefix.trans h')
  have hclaims' := hran'.pinClaims.result
  rw [← hpin] at hclaims'
  obtain ⟨hclaims, hclaimed⟩ := (recorded_fields _).same.of_prefixes hpinned
    hran.pinClaims.result hclaims' h h'
  exact ⟨hbatch, hfirst, hroot, hpin, hclaims, hclaimed⟩

end Two

/-! ## Two runs up to a fold, and into it -/

/-- **Two runs of the folds of a level up to a fold**: if the histories before the fold start
one list, the folds before it are the same, and the states agree. -/
theorem same_foldsAt {O O' : blake3.Tables} {foldWork batchWork : ℕ} :
    ∀ {samples : List ℕ} {first : Bool} {e e' : Exchange} {fs fs' : List Fold} {index : ℕ}
      {t t' : Exchange}, FoldsAt O foldWork batchWork samples first e fs index t →
      FoldsAt O' foldWork batchWork samples first e' fs' index t' → beepFrame.Agree e e' →
      ∀ {whole : List Transcript.Entry}, t.transcript.history <+: whole →
        t'.transcript.history <+: whole →
        fs.take index = fs'.take index ∧ beepFrame.Agree t t'
  | [], _, _, _, _, _, _, _, _, h, _, _, _, _, _ => absurd h (by simp [FoldsAt])
  | samples :: rest, _, _, _, _, _, 0, _, _, h, h', hagree, _, _, _ => by
    have ht : _ = _ := h
    have ht' : _ = _ := h'
    rw [ht, ht']
    exact ⟨rfl, hagree⟩
  | samples :: rest, _, _, _, [], _, index + 1, _, _, h, _, _, _, _, _ =>
    absurd h (by simp [FoldsAt])
  | samples :: rest, _, _, _, _ :: _, [], index + 1, _, _, _, h', _, _, _, _ =>
    absurd h' (by simp [FoldsAt])
  | samples :: rest, first, e, e', f :: fs, f' :: fs', index + 1, t, t', h, h', hagree, whole,
      hprefix, hprefix' => by
    obtain ⟨e₁, hfold, hat⟩ := h
    obtain ⟨e₁', hfold', hat'⟩ := h'
    obtain ⟨hf, hagree₁⟩ := (recorded_fold foldWork batchWork samples first).same.of_prefixes
      hagree hfold hfold' ((FoldsAt.grown hat).prefix.trans hprefix)
      ((FoldsAt.grown hat').prefix.trans hprefix')
    obtain ⟨htake, hagree₂⟩ := same_foldsAt hat hat' hagree₁ hprefix hprefix'
    exact ⟨by rw [List.take_succ_cons, List.take_succ_cons, hf, htake], hagree₂⟩

/-- **The fold of an index**, in the folds of a level that ran: it ran from the state before
it, and its result is the fold of that index. -/
theorem fold_of_foldsAt {O : blake3.Tables} {foldWork batchWork : ℕ} :
    ∀ {samples : List ℕ} {first : Bool} {e last : Exchange} {fs : List Fold} {index : ℕ}
      {t : Exchange}, (folds foldWork batchWork samples first).result O e = .ok (fs, last) →
      FoldsAt O foldWork batchWork samples first e fs index t →
      ∃ f flag t', fs[index]? = some f
        ∧ (fold foldWork batchWork (samples.getD index 0) flag).result O t = .ok (f, t')
  | [], _, _, _, _, _, _, _, h => absurd h (by simp [FoldsAt])
  | samples :: rest, first, e, last, fs, index, t, hrun, h => by
    rw [folds] at hrun
    obtain ⟨head, e₁, hhead, hrun⟩ := Step.of_result_bind hrun
    obtain ⟨tail, e₂, htail, hrun⟩ := Step.of_result_bind hrun
    rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, -⟩ := hrun
    cases index with
    | zero =>
      have ht : _ = _ := h
      rw [ht]
      exact ⟨head, first, e₁, rfl, hhead⟩
    | succ index =>
      obtain ⟨e₁', hfold, hat⟩ := h
      rw [hhead, Except.ok.injEq, Prod.mk.injEq] at hfold
      rw [← hfold.2] at hat
      exact fold_of_foldsAt (samples := rest) htail hat

/-- **Two runs into a fold**: take a fold that ran in each of two runs, from states that agree,
and the state inside each before one of the fold's challenges. If the histories of those two
states start one list, the two folds read and sampled the same before the challenge, and the
two states agree. -/
theorem before_eq_of_foldStation {O O' : blake3.Tables} {foldWork batchWork samples : ℕ}
    {flag flag' : Bool} {t t' last last' s s' : Exchange} {f f' : Fold} {part : Part}
    (hfold : (fold foldWork batchWork samples flag).result O t = .ok (f, last))
    (hfold' : (fold foldWork batchWork samples flag').result O' t' = .ok (f', last'))
    (hstation : FoldStation O foldWork samples t part s)
    (hstation' : FoldStation O' foldWork samples t' part s') (hagree : beepFrame.Agree t t')
    {whole : List Transcript.Entry} (h : s.transcript.history <+: whole)
    (h' : s'.transcript.history <+: whole) :
    f.before part = f'.before part ∧ beepFrame.Agree s s' := by
  -- What a fold that ran is made of.
  have hparts : ∀ {O : blake3.Tables} {flag : Bool} {t last : Exchange} {f : Fold},
      (fold foldWork batchWork samples flag).result O t = .ok (f, last) →
      ∃ deep s₁ evaluations s₂ polynomial s₃ worked s₄ challenge s₅ batch,
        (points samples).result O t = .ok (deep, s₁)
          ∧ (fields (2 * samples)).result O s₁ = .ok (evaluations, s₂)
          ∧ (fields 2).result O s₂ = .ok (polynomial, s₃)
          ∧ (work foldWork).result O s₃ = .ok (worked, s₄)
          ∧ (points 1).result O s₄ = .ok (challenge, s₅)
          ∧ f = { points := deep, evaluations := evaluations
                  constant := polynomial.headD 0, leading := polynomial.getD 1 0
                  challenge := challenge.headD 0, batch := batch } := by
    intro O flag t last f hfold
    unfold fold at hfold
    obtain ⟨deep, s₁, h₁, hfold⟩ := Step.of_result_bind hfold
    obtain ⟨evaluations, s₂, h₂, hfold⟩ := Step.of_result_bind hfold
    obtain ⟨polynomial, s₃, h₃, hfold⟩ := Step.of_result_bind hfold
    obtain ⟨worked, s₄, h₄, hfold⟩ := Step.of_result_bind hfold
    obtain ⟨challenge, s₅, h₅, hfold⟩ := Step.of_result_bind hfold
    split at hfold
    · rw [result_refuseFor] at hfold
      exact absurd hfold (by simp)
    · obtain ⟨worked', s₆, -, hfold⟩ := Step.of_result_bind hfold
      obtain ⟨batch, s₇, -, hfold⟩ := Step.of_result_bind hfold
      rw [Step.result_pure, Except.ok.injEq, Prod.mk.injEq] at hfold
      exact ⟨deep, s₁, evaluations, s₂, polynomial, s₃, worked, s₄, challenge, s₅, batch, h₁, h₂,
        h₃, h₄, h₅, hfold.1.symm⟩
  obtain ⟨deep, s₁, evaluations, s₂, polynomial, s₃, worked, s₄, challenge, s₅, batch, h₁, h₂,
    h₃, h₄, h₅, rfl⟩ := hparts hfold
  obtain ⟨deep', s₁', evaluations', s₂', polynomial', s₃', worked', s₄', challenge', s₅', batch',
    h₁', h₂', h₃', h₄', h₅', rfl⟩ := hparts hfold'
  cases part with
  | points =>
    have hs : _ = _ := hstation
    have hs' : _ = _ := hstation'
    rw [hs, hs']
    exact ⟨rfl, hagree⟩
  | challenge =>
    obtain ⟨d, x₁, ev, x₂, po, k₁, k₂, k₃⟩ := hstation
    obtain ⟨d', x₁', ev', x₂', po', k₁', k₂', k₃'⟩ := hstation'
    rw [h₁, Except.ok.injEq, Prod.mk.injEq] at k₁
    obtain ⟨rfl, rfl⟩ := k₁
    rw [h₂, Except.ok.injEq, Prod.mk.injEq] at k₂
    obtain ⟨rfl, rfl⟩ := k₂
    rw [h₃, Except.ok.injEq, Prod.mk.injEq] at k₃
    obtain ⟨rfl, rfl⟩ := k₃
    rw [h₁', Except.ok.injEq, Prod.mk.injEq] at k₁'
    obtain ⟨rfl, rfl⟩ := k₁'
    rw [h₂', Except.ok.injEq, Prod.mk.injEq] at k₂'
    obtain ⟨rfl, rfl⟩ := k₂'
    rw [h₃', Except.ok.injEq, Prod.mk.injEq] at k₃'
    obtain ⟨rfl, rfl⟩ := k₃'
    obtain ⟨rfl, hagree₁⟩ := (recorded_points samples).same.of_prefixes hagree h₁ h₁'
      (((grown_fields h₂).trans (grown_fields h₃)).prefix.trans h)
      (((grown_fields h₂').trans (grown_fields h₃')).prefix.trans h')
    obtain ⟨rfl, hagree₂⟩ := (recorded_fields _).same.of_prefixes hagree₁ h₂ h₂'
      ((grown_fields h₃).prefix.trans h) ((grown_fields h₃').prefix.trans h')
    obtain ⟨rfl, hagree₃⟩ := (recorded_fields 2).same.of_prefixes hagree₂ h₃ h₃' h h'
    exact ⟨rfl, hagree₃⟩
  | batch =>
    obtain ⟨d, x₁, ev, x₂, po, x₃, w, x₄, ch, k₁, k₂, k₃, k₄, k₅⟩ := hstation
    obtain ⟨d', x₁', ev', x₂', po', x₃', w', x₄', ch', k₁', k₂', k₃', k₄', k₅'⟩ := hstation'
    rw [h₁, Except.ok.injEq, Prod.mk.injEq] at k₁
    obtain ⟨rfl, rfl⟩ := k₁
    rw [h₂, Except.ok.injEq, Prod.mk.injEq] at k₂
    obtain ⟨rfl, rfl⟩ := k₂
    rw [h₃, Except.ok.injEq, Prod.mk.injEq] at k₃
    obtain ⟨rfl, rfl⟩ := k₃
    rw [h₄, Except.ok.injEq, Prod.mk.injEq] at k₄
    obtain ⟨rfl, rfl⟩ := k₄
    rw [h₅, Except.ok.injEq, Prod.mk.injEq] at k₅
    obtain ⟨rfl, rfl⟩ := k₅
    rw [h₁', Except.ok.injEq, Prod.mk.injEq] at k₁'
    obtain ⟨rfl, rfl⟩ := k₁'
    rw [h₂', Except.ok.injEq, Prod.mk.injEq] at k₂'
    obtain ⟨rfl, rfl⟩ := k₂'
    rw [h₃', Except.ok.injEq, Prod.mk.injEq] at k₃'
    obtain ⟨rfl, rfl⟩ := k₃'
    rw [h₄', Except.ok.injEq, Prod.mk.injEq] at k₄'
    obtain ⟨rfl, rfl⟩ := k₄'
    rw [h₅', Except.ok.injEq, Prod.mk.injEq] at k₅'
    obtain ⟨rfl, rfl⟩ := k₅'
    have hrest : Grown s₃ s₅ := (grown_work h₄).trans (grown_points h₅)
    have hrest' : Grown s₃' s₅' := (grown_work h₄').trans (grown_points h₅')
    obtain ⟨rfl, hagree₁⟩ := (recorded_points samples).same.of_prefixes hagree h₁ h₁'
      (((grown_fields h₂).trans ((grown_fields h₃).trans hrest)).prefix.trans h)
      (((grown_fields h₂').trans ((grown_fields h₃').trans hrest')).prefix.trans h')
    obtain ⟨rfl, hagree₂⟩ := (recorded_fields _).same.of_prefixes hagree₁ h₂ h₂'
      (((grown_fields h₃).trans hrest).prefix.trans h)
      (((grown_fields h₃').trans hrest').prefix.trans h')
    obtain ⟨rfl, hagree₃⟩ := (recorded_fields 2).same.of_prefixes hagree₂ h₃ h₃'
      (hrest.prefix.trans h) (hrest'.prefix.trans h')
    obtain ⟨-, hagree₄⟩ := (recorded_work foldWork).same.of_prefixes hagree₃ h₄ h₄'
      ((grown_points h₅).prefix.trans h) ((grown_points h₅').prefix.trans h')
    obtain ⟨rfl, hagree₅⟩ := (recorded_points 1).same.of_prefixes hagree₄ h₅ h₅' h h'
    exact ⟨rfl, hagree₅⟩

/-! ## The rounds up to the queries of the first level -/

/-- Nothing comes before the first batch, so every history fixes it. -/
theorem fixes_batch (p : Policy) : Fixes p .batch := by
  rintro history before before' ⟨_, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, rfl⟩
    ⟨_, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, rfl⟩
  rfl

/-- **The history before a challenge of a fold of the first level fixes what was read
before it.** -/
theorem fixes_firstFold (p : Policy) (index : ℕ) (part : Part) :
    Fixes p (.fold .first index part) := by
  rintro history before before'
    ⟨O, known, attempts, claim, extended, bindingPoints, e, m, st, s, hpoints, hextended, he,
      hlevels, hchecks, hreason, hran, ⟨t, hat, hstation⟩, hhistory, rfl⟩
    ⟨O', known', attempts', claim', extended', bindingPoints', e', m', st', s', hpoints',
      hextended', he', hlevels', hchecks', hreason', hran', ⟨t', hat', hstation'⟩, hhistory',
      rfl⟩
  have hs : s.transcript.history <+: history := hhistory ▸ List.prefix_refl _
  have hs' : s'.transcript.history <+: history := hhistory' ▸ List.prefix_refl _
  have ht := hstation.grown.prefix.trans hs
  have ht' := hstation'.grown.prefix.trans hs'
  have hbatched := (FoldsAt.grown hat).prefix.trans ht
  have hbatched' := (FoldsAt.grown hat').prefix.trans ht'
  obtain ⟨hagree, -⟩ := agree_of_headers he he' hextended hextended' hlevels hchecks hreason
    hlevels' hchecks' hreason'
    ((hran.grown.2.1.prefix).trans hbatched) ((hran'.grown.2.1.prefix).trans hbatched')
  obtain ⟨hbatch, hagree₂⟩ := same_batched hran hran' hpoints hpoints' hagree hbatched hbatched'
  obtain ⟨htake, hagree₃⟩ := same_foldsAt hat hat' hagree₂ ht ht'
  obtain ⟨f, flag, last, hf, hfold⟩ := fold_of_foldsAt hran.firstFolds.result hat
  obtain ⟨f', flag', last', hf', hfold'⟩ := fold_of_foldsAt hran'.firstFolds.result hat'
  obtain ⟨hbefore, -⟩ := before_eq_of_foldStation hfold hfold' hstation hstation' hagree₃ hs hs'
  simp only [Messages.before, Beep.foldsBefore, hbatch, htake, hf, hf', Option.map_some, hbefore]

/-- **The history before the points that bind the second level fixes what was read before
them.** -/
theorem fixes_pin (p : Policy) : Fixes p .pin := by
  rintro history before before'
    ⟨O, known, attempts, claim, extended, bindingPoints, e, m, st, s, hpoints, hextended, he,
      hlevels, hchecks, hreason, hran, hstation, hhistory, rfl⟩
    ⟨O', known', attempts', claim', extended', bindingPoints', e', m', st', s', hpoints',
      hextended', he', hlevels', hchecks', hreason', hran', hstation', hhistory', rfl⟩
  have hstate : s = st.rooted := hstation
  have hstate' : s' = st'.rooted := hstation'
  subst hstate hstate'
  have hs : st.rooted.transcript.history <+: history := hhistory ▸ List.prefix_refl _
  have hs' : st'.rooted.transcript.history <+: history := hhistory' ▸ List.prefix_refl _
  obtain ⟨hagree, -⟩ := agree_of_headers he he' hextended hextended' hlevels hchecks hreason
    hlevels' hchecks' hreason'
    ((hran.grown.2.2.2.1.prefix).trans hs) ((hran'.grown.2.2.2.1.prefix).trans hs')
  obtain ⟨hbatch, hfirst, hroot, -⟩ := same_rooted hran hran' hpoints hpoints' hagree hs hs'
  simp only [Messages.before, hbatch, hfirst, hroot]

/-- **The history before the positions of the first level's queries fixes what was read
before them.** -/
theorem fixes_firstQueries (p : Policy) : Fixes p (.queries .first) := by
  rintro history before before'
    ⟨O, known, attempts, claim, extended, bindingPoints, e, m, st, s, hpoints, hextended, he,
      hlevels, hchecks, hreason, hran, hstation, hhistory, rfl⟩
    ⟨O', known', attempts', claim', extended', bindingPoints', e', m', st', s', hpoints',
      hextended', he', hlevels', hchecks', hreason', hran', hstation', hhistory', rfl⟩
  have hstate : s = st.claimed := hstation
  have hstate' : s' = st'.claimed := hstation'
  subst hstate hstate'
  have hs : st.claimed.transcript.history <+: history := hhistory ▸ List.prefix_refl _
  have hs' : st'.claimed.transcript.history <+: history := hhistory' ▸ List.prefix_refl _
  obtain ⟨hagree, -⟩ := agree_of_headers he he' hextended hextended' hlevels hchecks hreason
    hlevels' hchecks' hreason'
    ((hran.grown.2.2.2.2.2.1.prefix).trans hs) ((hran'.grown.2.2.2.2.2.1.prefix).trans hs')
  obtain ⟨hbatch, hfirst, hroot, hpin, hclaims, -⟩ :=
    same_claimed hran hran' hpoints hpoints' hagree hs hs'
  simp only [Messages.before, hbatch, hfirst, hroot, hpin, hclaims]

end PQZcash.Hinoki.Composition.Opening
