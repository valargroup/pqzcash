import PQZcash.Hinoki.Soundness.Composition.Verifier.Opening.Level

/-!
# The transcript at a round fixes what was read before, for every round

`Fixes p round` says that two accepted exchanges from the opening's header that come to a
round's station with one history read the same before the round
(`PQZcash/Hinoki/Soundness/Composition/Verifier/Opening/Reads.lean`, where it is proved for the
rounds up to the positions of the first level's queries). This file proves it for the rounds
after them, and so for every round: the batch between the levels, each challenge of each fold
of the second level, and the positions of the second level's queries.

The two runs are compared through the queries of the first level by `same_queries`
(`PQZcash/Hinoki/Soundness/Composition/Verifier/Opening/Level.lean`): the two runs open the
same root, with the same fold point and the same claim, since they read the same before, and
their claims have the same root, binding evaluations and target, since they started from the
same header. `same_queried`, `same_joined` and `same_final` go from station to station.

## What is proved, and what is not

Proved: `fixes`, for every round, and so `reads_parseOf`: `Reads p round (parseOf p round)` for
every policy and every round. The binding points have no station, so there is nothing to
prove for them.
-/

namespace PQZcash.Hinoki.Composition.Opening

open CompPoly PQZcash.Fields BF128Ghash
open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp
open RingSwitch (PackedClaim)
open Beep (Exchange Fold Folded Messages Policy Security Round Tier Part points work fields
  hashes fold folds foldSamples header noRows result_refuseFor)

/-- Two records of what an opening read that have the same parts are the same. -/
theorem folded_eq {a b : Folded} (hbatch : a.batch = b.batch) (hfirst : a.first = b.first)
    (hroot : a.root = b.root) (hpin : a.pinPoints = b.pinPoints)
    (hclaims : a.pinClaims = b.pinClaims) (hopening : a.opening = b.opening)
    (hjoin : a.join = b.join) (hsecond : a.second = b.second) (hfinal : a.final = b.final) :
    a = b := by
  cases a
  cases b
  simp_all

section Two

variable {p : Policy} {O O' : blake3.Tables} {known known' : List blake3.Query}
  {attempts attempts' : ℕ} {claim claim' : PackedClaim} {bindingPoints bindingPoints' : List F128}
  {e e' : Exchange} {m m' : Messages} {st st' : Stations}

/-- **Two runs up to the queries of the first level**: the opened rows, with their salts and
siblings, are the same too. The two claims have to have the same root, binding evaluations
and target. -/
theorem same_queried
    (hran : Ran O known attempts p p.firstSecurity p.secondSecurity claim bindingPoints e m st)
    (hran' : Ran O' known' attempts' p p.firstSecurity p.secondSecurity claim' bindingPoints' e'
      m' st')
    (hpoints : bindingPoints.length = 2) (hpoints' : bindingPoints'.length = 2)
    (hagree : beepFrame.Agree e e') (hroot : claim.root = claim'.root)
    (hvalues : claim.bindingValues = claim'.bindingValues) (htarget : claim.target = claim'.target)
    {whole : List Transcript.Entry} (h : st.queried.transcript.history <+: whole)
    (h' : st'.queried.transcript.history <+: whole) :
    m.folded.batch = m'.folded.batch ∧ m.folded.first = m'.folded.first
      ∧ m.folded.root = m'.folded.root ∧ m.folded.pinPoints = m'.folded.pinPoints
      ∧ m.folded.pinClaims = m'.folded.pinClaims ∧ m.folded.opening = m'.folded.opening
      ∧ beepFrame.Agree st.queried st'.queried := by
  have hrows : ∀ _ : List ℕ, beepFrame.Recorded
      (fields (p.firstSecurity.queries * 2 ^ p.first.lanesLog) >>= fun values =>
        (Pure.pure (Beep.cut (2 ^ p.first.lanesLog) p.firstSecurity.queries values) :
          Beep.Step (List (List F128)))) :=
    fun _ => recorded_rows _ _ _
  have hq := hran.firstQueries.result
  have hq' := hran'.firstQueries.result
  obtain ⟨hbatch, hfirst, hroot₂, hpin, hclaims, hclaimed⟩ :=
    same_claimed hran hran' hpoints hpoints' hagree
      ((grows_queries _ _ _ _ _ _ hrows O _ _ _ hq).2.trans h)
      ((grows_queries _ _ _ _ _ _ hrows O' _ _ _ hq').2.trans h')
  rw [← hroot, ← hvalues, ← htarget, ← hbatch, ← hfirst] at hq'
  obtain ⟨hopening, hqueried⟩ :=
    (same_queries attempts attempts' _ _ _ _ _ hrows).of_prefixes hclaimed hq hq' h h'
  exact ⟨hbatch, hfirst, hroot₂, hpin, hclaims, hopening, hqueried⟩

/-- **Two runs up to the batch between the levels**: the batch is the same too. -/
theorem same_joined
    (hran : Ran O known attempts p p.firstSecurity p.secondSecurity claim bindingPoints e m st)
    (hran' : Ran O' known' attempts' p p.firstSecurity p.secondSecurity claim' bindingPoints' e'
      m' st')
    (hpoints : bindingPoints.length = 2) (hpoints' : bindingPoints'.length = 2)
    (hagree : beepFrame.Agree e e') (hroot : claim.root = claim'.root)
    (hvalues : claim.bindingValues = claim'.bindingValues) (htarget : claim.target = claim'.target)
    {whole : List Transcript.Entry} (h : st.joined.transcript.history <+: whole)
    (h' : st'.joined.transcript.history <+: whole) :
    m.folded.batch = m'.folded.batch ∧ m.folded.first = m'.folded.first
      ∧ m.folded.root = m'.folded.root ∧ m.folded.pinPoints = m'.folded.pinPoints
      ∧ m.folded.pinClaims = m'.folded.pinClaims ∧ m.folded.opening = m'.folded.opening
      ∧ m.folded.join = m'.folded.join ∧ beepFrame.Agree st.joined st'.joined := by
  have hjoin := hran.join.result
  have hjoin' := hran'.join.result
  obtain ⟨hbatch, hfirst, hroot₂, hpin, hclaims, hopening, hqueried⟩ :=
    same_queried hran hran' hpoints hpoints' hagree hroot hvalues htarget
      (((grown_work hran.joinWork.result).trans (grown_points hjoin)).prefix.trans h)
      (((grown_work hran'.joinWork.result).trans (grown_points hjoin')).prefix.trans h')
  obtain ⟨-, hjoining⟩ := (recorded_work _).same.of_prefixes hqueried hran.joinWork.result
    hran'.joinWork.result ((grown_points hjoin).prefix.trans h)
    ((grown_points hjoin').prefix.trans h')
  rw [← hclaims, ← hopening] at hjoin'
  obtain ⟨hj, hjoined⟩ := (recorded_points _).same.of_prefixes hjoining hjoin hjoin' h h'
  exact ⟨hbatch, hfirst, hroot₂, hpin, hclaims, hopening, hj, hjoined⟩

/-- **Two runs up to the final message**: the folds of the second level and the final message
are the same too, so the two runs read the same up to the positions of the second level's
queries. -/
theorem same_final
    (hran : Ran O known attempts p p.firstSecurity p.secondSecurity claim bindingPoints e m st)
    (hran' : Ran O' known' attempts' p p.firstSecurity p.secondSecurity claim' bindingPoints' e'
      m' st')
    (hpoints : bindingPoints.length = 2) (hpoints' : bindingPoints'.length = 2)
    (hagree : beepFrame.Agree e e') (hroot : claim.root = claim'.root)
    (hvalues : claim.bindingValues = claim'.bindingValues) (htarget : claim.target = claim'.target)
    {whole : List Transcript.Entry} (h : st.final.transcript.history <+: whole)
    (h' : st'.final.transcript.history <+: whole) :
    m.folded = m'.folded ∧ beepFrame.Agree st.final st'.final := by
  have hfinal := hran.final.result
  have hfinal' := hran'.final.result
  have hrefolded := (grown_fields hfinal).prefix.trans h
  have hrefolded' := (grown_fields hfinal').prefix.trans h'
  obtain ⟨hbatch, hfirst, hroot₂, hpin, hclaims, hopening, hjoin, hjoined⟩ :=
    same_joined hran hran' hpoints hpoints' hagree hroot hvalues htarget
      ((grown_folds hran.secondFolds.result).prefix.trans hrefolded)
      ((grown_folds hran'.secondFolds.result).prefix.trans hrefolded')
  obtain ⟨hsecond, hagree₂⟩ := (recorded_folds _ _ _ _).same.of_prefixes hjoined
    hran.secondFolds.result hran'.secondFolds.result hrefolded hrefolded'
  obtain ⟨hlast, hagree₃⟩ := (recorded_fields _).same.of_prefixes hagree₂ hfinal hfinal' h h'
  exact ⟨folded_eq hbatch hfirst hroot₂ hpin hclaims hopening hjoin hsecond hlast, hagree₃⟩

end Two

/-! ## The rounds after the queries of the first level -/

/-- **The history before the batch between the levels fixes what was read before it.** -/
theorem fixes_join (p : Policy) : Fixes p .join := by
  rintro history before before'
    ⟨O, known, attempts, claim, extended, bindingPoints, e, m, st, s, hpoints, hextended, he,
      hlevels, hchecks, hreason, hran, hstation, hhistory, rfl⟩
    ⟨O', known', attempts', claim', extended', bindingPoints', e', m', st', s', hpoints',
      hextended', he', hlevels', hchecks', hreason', hran', hstation', hhistory', rfl⟩
  have hstate : s = st.queried := hstation
  have hstate' : s' = st'.queried := hstation'
  subst hstate hstate'
  have hs : st.queried.transcript.history <+: history := hhistory ▸ List.prefix_refl _
  have hs' : st'.queried.transcript.history <+: history := hhistory' ▸ List.prefix_refl _
  obtain ⟨hagree, hroot, hvalues, htarget⟩ := agree_of_headers he he' hextended hextended'
    hlevels hchecks hreason hlevels' hchecks' hreason'
    ((hran.grown.2.2.2.2.2.2.1.prefix).trans hs) ((hran'.grown.2.2.2.2.2.2.1.prefix).trans hs')
  obtain ⟨hbatch, hfirst, hroot₂, hpin, hclaims, hopening, -⟩ :=
    same_queried hran hran' hpoints hpoints' hagree hroot hvalues htarget hs hs'
  simp only [Messages.before, hbatch, hfirst, hroot₂, hpin, hclaims, hopening]

/-- **The history before a challenge of a fold of the second level fixes what was read
before it.** -/
theorem fixes_secondFold (p : Policy) (index : ℕ) (part : Part) :
    Fixes p (.fold .second index part) := by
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
  have hjoined := (FoldsAt.grown hat).prefix.trans ht
  have hjoined' := (FoldsAt.grown hat').prefix.trans ht'
  obtain ⟨hagree, hroot, hvalues, htarget⟩ := agree_of_headers he he' hextended hextended'
    hlevels hchecks hreason hlevels' hchecks' hreason'
    ((hran.grown.2.2.2.2.2.2.2.2.prefix).trans hjoined)
    ((hran'.grown.2.2.2.2.2.2.2.2.prefix).trans hjoined')
  obtain ⟨hbatch, hfirst, hroot₂, hpin, hclaims, hopening, hjoin, hagree₂⟩ :=
    same_joined hran hran' hpoints hpoints' hagree hroot hvalues htarget hjoined hjoined'
  obtain ⟨htake, hagree₃⟩ := same_foldsAt hat hat' hagree₂ ht ht'
  obtain ⟨f, flag, last, hf, hfold⟩ := fold_of_foldsAt hran.secondFolds.result hat
  obtain ⟨f', flag', last', hf', hfold'⟩ := fold_of_foldsAt hran'.secondFolds.result hat'
  obtain ⟨hbefore, -⟩ := before_eq_of_foldStation hfold hfold' hstation hstation' hagree₃ hs hs'
  simp only [Messages.before, Beep.foldsBefore, hbatch, hfirst, hroot₂, hpin, hclaims, hopening,
    hjoin, htake, hf, hf', Option.map_some, hbefore]

/-- **The history before the positions of the second level's queries fixes what was read
before them.** -/
theorem fixes_secondQueries (p : Policy) : Fixes p (.queries .second) := by
  rintro history before before'
    ⟨O, known, attempts, claim, extended, bindingPoints, e, m, st, s, hpoints, hextended, he,
      hlevels, hchecks, hreason, hran, hstation, hhistory, rfl⟩
    ⟨O', known', attempts', claim', extended', bindingPoints', e', m', st', s', hpoints',
      hextended', he', hlevels', hchecks', hreason', hran', hstation', hhistory', rfl⟩
  have hstate : s = st.final := hstation
  have hstate' : s' = st'.final := hstation'
  subst hstate hstate'
  have hs : st.final.transcript.history <+: history := hhistory ▸ List.prefix_refl _
  have hs' : st'.final.transcript.history <+: history := hhistory' ▸ List.prefix_refl _
  have hgrown : Grown e st.final := hran.grown.2.2.2.2.2.2.2.2.trans
    ((grown_folds hran.secondFolds.result).trans (grown_fields hran.final.result))
  have hgrown' : Grown e' st'.final := hran'.grown.2.2.2.2.2.2.2.2.trans
    ((grown_folds hran'.secondFolds.result).trans (grown_fields hran'.final.result))
  obtain ⟨hagree, hroot, hvalues, htarget⟩ := agree_of_headers he he' hextended hextended'
    hlevels hchecks hreason hlevels' hchecks' hreason' (hgrown.prefix.trans hs)
    (hgrown'.prefix.trans hs')
  obtain ⟨hfolded, -⟩ :=
    same_final hran hran' hpoints hpoints' hagree hroot hvalues htarget hs hs'
  simp only [Messages.before, hfolded]

/-! ## Every round -/

/-- **The history at a round fixes what was read before it**, for every round. -/
theorem fixes (p : Policy) : ∀ round : Round, Fixes p round
  | .binding => by
    rintro history before before' ⟨_, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, hstation,
      -, -⟩
    exact False.elim hstation
  | .batch => fixes_batch p
  | .fold .first index part => fixes_firstFold p index part
  | .pin => fixes_pin p
  | .queries .first => fixes_firstQueries p
  | .join => fixes_join p
  | .fold .second index part => fixes_secondFold p index part
  | .queries .second => fixes_secondQueries p

/-- **The transcript at a round's station fixes what the exchange read before**, for every
policy and every round: `Reads` for the function that gives a history what a run with it
read. -/
theorem reads_parseOf (p : Policy) (round : Round) : Reads p round (parseOf p round) :=
  reads_of_fixes (fixes p round)

end PQZcash.Hinoki.Composition.Opening
