module

public import PQZcash.Hinoki.ZK.RecoveryCompact
public import PQZcash.Hinoki.ZK.PlacementSRounds
public import PQZcash.Hinoki.ZK.FiatShamirTreesBridge
public import PQZcash.Hinoki.ZK.RecoverySource
public import PQZcash.Hinoki.ZK.GoodCheckCompact
public import PQZcash.Hinoki.ZK.PrefixRoundsS
public import PQZcash.Hinoki.ZK.PlacementSColumns
public import PQZcash.Hinoki.ZK.Blake2sTreesBridge

@[expose] public section

/-!
# The Recovery protocol as a game in rounds, for the random-oracle endpoints

This file gives the pieces with which the random-oracle endpoints read the interactive game of the
Recovery protocol as designed.

## The model

* The prover is `tableModel` of a witness side, for the step list `schedule p` and the replay of the
  compiled constants `P` (`RecoverySource.lean`).
* A `Decoder` says how the verifier's coins are read from challenges: the header coins from `nh`
  challenges, a coin of code `c` from `cnt c` challenges, and the coins of group `i` of the opening
  from challenge `i` after the prefix (`rd`). The laws of the verifier's coins are defined as those
  of the decoded challenges (`Decoder.laws`), so the decoding has no cost.
* The game in rounds (`romLayout`) is `Schedule.prefixRounds` followed by the opening of the
  placement S (`CompactS.roundsProver`). It stops, in public, when the pin solve fails, when a
  challenge of the opening is rejected by `zeroBad`, or when a rule of the step list stops the run
  (`Chunk.halted`). The check at the end is `Decoder.good`: the pruned public check
  `Prune.goodCheckPruned` and the reject `zeroBad` of a zero fold challenge or batching scalar
  of the opening. It implies the public predicate `Prune.GoodSPruned`
  (`Decoder.goodSPruned_of_good`).

## The prover is the designed one

The model is the designed prover. It uses the placement S, the public check `goodCheckPruned`
with a reject of zero coins (`zeroBad`), a pin solve on the pivots `piv`, and a retry loop with a
cap `c`. The Rust at `aebabca8` is the earlier prover, which mixes the pads from a seed
(`pcs/beep/compact_mask.rs:26-93`). It has no public check and no pin solve, rejects only a zero
first fold challenge (`pcs/beep/mod.rs:839-841`), and makes one attempt. The theorems are not
statements about that Rust.

`zeroBad` rejects a zero among every fold challenge and every batching scalar of the opening:
the coins of `LayoutS.H0`, `94` at Recovery (`GoodProb.recovery_h0Count`). A local branch of
the Rust, not published, rejects the same coins, in its prover and in its verifier
(`Transcript::coins`, `pcs/beep/mod.rs`). No theorem compares the two. The development has no
statement about the decision of a verifier.

## Why the interactive error is zero

In the endpoints that use this game the interactive error is zero by the choice of the model. The
coin laws are those of decoded uniform challenges, and the private tape and the pads are exactly
uniform. Error terms for sampling and for the pins are absent from the model. They are not proved to
be zero.

## What is not covered

* The Rust returns an error when a rule of the step list stops the run (`proof/prover.rs:68-76`).
  The prover here stops the attempt in public and retries. A stop of trace packing at its first rule
  is reported after the second coin of the step.
* A prover that is stuck (`Stop.stuck`) does not stop in public. For a pair of the relation this has
  probability zero.
* The flag `Chunk.halted` is computed by the prover from the public log. It is not shown to be a
  function of the transcript in rounds.
-/

namespace PQZcash.Hinoki.ZK

open PQZcash.Oracle PQZcash.Oracle.MultiOracleComp

namespace Recovery

open PQZcash.Fields Schedule LayoutS Disclosures Interactive CompactS
open scoped ENNReal

deriving instance DecidableEq for Label

section Rom

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt Wit HC Hd : Type} {p : Profile} {G : Geometry} {S : Placement G}
  {C : Type} [Fintype C] [Inhabited C]

/-- How the verifier's coins are read from challenges of type `C`. All of it is public. -/
structure Decoder (p : Profile) (Fp Fq2 : Type) [Field Fp] [DecidableEq Fp] [Field Fq2]
    [DecidableEq Fq2] (Stmt HC Hd : Type) (header : Stmt → HC → Hd) (G : Geometry)
    (C : Type) where
  /-- The number of challenges of the header coins. -/
  nh : ℕ
  /-- The header coins, from their challenges. -/
  decH : (Fin nh → C) → HC
  /-- The header coins, from the header. -/
  recH : Stmt → Hd → HC
  recH_header : ∀ x hc, recH x (header x hc) = hc
  /-- The number of challenges of a coin of each code. -/
  cnt : CoinCode → ℕ
  /-- A coin of each code, from its challenges. -/
  dec : (c : CoinCode) → (Fin (cnt c) → C) → (sorts Fp Fq2).Coin c
  /-- A default for the coins of each step. It is not read on a completed run. -/
  dflt : (l : Label) → (kind p l).VCoin (sorts Fp Fq2)
  /-- The directions of the binding points, from the header. -/
  pinDir : Hd → Fin G.pins → Fin G.lanes₀ → F128
  /-- The binding points on the message of level 1, from the header. -/
  pinMid : Hd → Fin G.pins → Level.Point F128 (Final F128 G) G.lanes₁
  /-- The coins of a group of the opening, from its challenge. -/
  rd : Hd → C → Coins F128 G

variable {header : Stmt → HC → Hd} (E : Decoder p Fp Fq2 Stmt HC Hd header G C)

/-- The laws of the verifier's coins: those of the decoded challenges. -/
noncomputable def Decoder.laws : Laws (sorts Fp Fq2) HC := blockLaws E.cnt E.dec E.decH

/-- The number of challenges of the step list. -/
def Decoder.np : ℕ := nRounds (kind p) E.cnt (schedule p)

/-- The frame of the opening: one challenge for each group. -/
def Decoder.frame : Frame F128 G Hd (Fin G.groups → C) := groupFrame E.pinDir E.pinMid E.rd

variable {Why : Type} {P : Compiled p Fp Fq2 Stmt Hd (Fin G.pins → F128)}
  (D : LayoutS.DataLayout S (DataIdx p P.witnessWords))

/-- The public check at the end of an attempt: the pruned check `Prune.goodCheckPruned` of the
placement S at the coins of the opening (`CompactS.checkOf`), and no challenge of the opening
rejected by `zeroBad`, so that no fold challenge and no batching scalar of the opening is zero
(`Decoder.good_eq_checkOf`, `GoodProbRom.lean`). -/
def Decoder.good :
    Hd → (Fin G.pins → F128) → FinalPub p Fp Fq2 Stmt Hd G (Fin G.groups → C) → Bool :=
  goodWith (zeroBad E.rd) (checkOf D E.frame (replay (Why := Why) P header).query)

variable (M : ProverModel (sorts Fp Fq2) (kind p) Stmt Wit Hd (Fin G.pins → F128)
  (Data p P.witnessWords))

/-- The step list in rounds, for the laws of the decoded challenges. Its errors are zero. -/
noncomputable def Decoder.rounds :
    PrefixRounds (game M (replay (Why := Why) P header) (schedule p))
      (tapes E.laws (schedule p)) E.nh E.np C (Chunk (sorts Fp Fq2)) 0
      (tapeErr (kind p) (fun _ => 0) (schedule p)) :=
  prefixRounds M (replay (Why := Why) P header) E.laws (schedule p) E.cnt E.dec E.dflt E.decH
    (blockLaws_header_close E.cnt E.dec E.decH) E.recH E.recH_header (fun _ => 0)
    (blockLaws_coin_close E.cnt E.dec E.decH)

variable (piv : Fin G.pins → S.PadIdx) (Satisfies : Stmt → Wit → Prop)

/-- The layout of the Recovery proof in rounds: `placementSLayout` for `Decoder.rounds`, with
the stop on a rejected challenge of the opening and the stop on a flagged message of the step
list. -/
noncomputable def romLayout :
    DecodedLayout
      ((game M (replay (Why := Why) P header) (schedule p)).withCoins (Fin G.groups → C))
      (layout D E.frame piv (blindSq p P.witnessWords) (replay (Why := Why) P header).query)
      ((tapes E.laws (schedule p)).withCoins (uniform (Fin G.groups → C))) Satisfies
      (E.good (Why := Why) D) (E.nh + E.np + G.groups) C
      (RoundMsg (Fin G.pins → F128) (Chunk (sorts Fp Fq2)) F128)
      (Option (StagedView F128 G Hd
        (Schedule.Halt (sorts Fp Fq2) (kind p) Stmt Hd (Fin G.pins → F128) Why)
        (Pub (sorts Fp Fq2) (kind p) Stmt Hd (Fin G.pins → F128)) C))
      (0 + tapeErr (kind p) (fun _ => 0) (schedule p)) :=
  (placementSLayout (game M (replay (Why := Why) P header) (schedule p)) (E.rounds M) D piv
    (blindSq p P.witnessWords) E.frame (E.good (Why := Why) D) (stopOn G (zeroBad E.rd))
    (groupFrame_inRounds E.pinDir E.pinMid E.rd) Satisfies
    (fun hd h pub oc l hl hs => goodWith_eq_false_of_stopOn _ _ hd h pub oc l hl hs)).withHalt
    (fun _ => flagHalt Chunk.halted)
    (fun x w ω cs hg i _ => placementS_flagHalt (E.rounds M) Chunk.halted rfl
      (fun x hd h pub i => prefixRounds_shown_halted M (replay (Why := Why) P header) E.laws
        (schedule p) E.cnt E.dec E.dflt E.decH (blockLaws_header_close E.cnt E.dec E.decH)
        E.recH E.recH_header (fun _ => 0) (blockLaws_coin_close E.cnt E.dec E.decH) x hd h pub i)
      (groupFrame_inRounds E.pinDir E.pinMid E.rd) x w ω cs hg i)

variable {D piv} in
omit [Fintype Fp] [Fintype Fq2] [Fintype C] in
/-- The check of a `Decoder` implies the public predicate with pruned singles,
`Prune.GoodSPruned`, at the coins of the opening. Only the pruned check is used: of the zero
coins that `zeroBad` rejects, the coverage argument needs those of `H0'`, which the pruned
check tests itself. -/
theorem Decoder.goodSPruned_of_good {hd : Hd} {h : Fin G.pins → F128}
    {pub : Pub (sorts Fp Fq2) (kind p) Stmt Hd (Fin G.pins → F128)} {oc : Fin G.groups → C}
    (hg : E.good (Why := Why) D hd h (hd, pub, oc) = true) :
    Prune.GoodSPruned S (E.frame.coins hd oc)
      (D.extend ((replay (Why := Why) P header).query pub)) := by
  have h' := (Bool.and_eq_true _ _).mp hg
  exact Prune.goodSPruned_of_goodCheckPruned S _ _ h'.1

variable {D piv M Satisfies} in
/-- A view of the layout that passes belongs to a run that no public stop ended, the stop
after the last round included. -/
theorem romLayout_halt_eq_false (x : Stmt) (w : Wit)
    (ω : ProverTape (sorts Fp Fq2) (kind p) (schedule p) × (S.PadIdx → F128)) (cs : List C)
    (hg : (romLayout (Why := Why) E D M piv Satisfies).goodR x
      (((romLayout (Why := Why) E D M piv Satisfies).prover x w).view ω cs) = true)
    (i : ℕ) (hi : i ≤ cs.length) :
    (romLayout (Why := Why) E D M piv Satisfies).halt x
      (((romLayout (Why := Why) E D M piv Satisfies).prover x w).rounds ω [] (cs.take i)) =
        false := by
  have h₁ := placementS_hgood (E.rounds (Why := Why) M) (stopOn G (zeroBad E.rd))
    (fun hd h pub oc l hl hs => goodWith_eq_false_of_stopOn _ _ hd h pub oc l hl hs) x w ω cs hg
    i hi
  have h₂ := placementS_flagHalt (E.rounds (Why := Why) M) Chunk.halted rfl
    (fun x hd h pub i => prefixRounds_shown_halted M (replay (Why := Why) P header) E.laws
      (schedule p) E.cnt E.dec E.dflt E.decH (blockLaws_header_close E.cnt E.dec E.decH)
      E.recH E.recH_header (fun _ => 0) (blockLaws_coin_close E.cnt E.dec E.decH) x hd h pub i)
    (groupFrame_inRounds E.pinDir E.pinMid E.rd) x w ω cs hg i
  change (roundsHalt _ _ _ _ _ _ _ _ _ || flagHalt _ _) = false
  rw [Bool.or_eq_false_iff]
  exact ⟨h₁, h₂⟩

end Rom

/-! ## The hashed protocol over BLAKE2s -/

section Blake2s

variable {Fp Fq2 : Type} [Field Fp] [Fintype Fp] [DecidableEq Fp] [Field Fq2] [Fintype Fq2]
  [DecidableEq Fq2] {Stmt Wit HC Hd : Type} {p : Profile} {G : Geometry} {S : Placement G}
  {header : Stmt → HC → Hd} (E : Decoder p Fp Fq2 Stmt HC Hd header G Block) (Why : Type)
  {P : Compiled p Fp Fq2 Stmt Hd (Fin G.pins → F128)}
  (D : LayoutS.DataLayout S (DataIdx p P.witnessWords)) (piv : Fin G.pins → S.PadIdx)
  (Src : Source p Fp Fq2 Stmt Hd (Fin G.pins → F128))
  (B : Base p P.witnessWords Fp Fq2 Stmt Wit Hd (Fin G.pins → F128))
  {h₁ h₂ : ℕ} (ctx : Context)
  (paths₁ paths₂ : List (List Digest) → Finset (Fin (2 ^ h₁ + 2 ^ h₂)) → List Digest)
  (ser : RoundMsg (Fin G.pins → F128) (Chunk (sorts Fp Fq2)) F128 → List UInt8)
  {Kc : ColumnCode F128 G Hd (Fin G.groups → Block) (2 ^ h₁) (2 ^ h₂)}
  (Rd : ColumnReader Kc E.frame fun pub => D.extend ((replay (Why := Why) P header).query pub))

/-- The first position of the two trees. A response that is not a view opens it
(`CompactS.openedOf`). -/
def firstLeaf (h₁ h₂ : ℕ) : Fin (2 ^ h₁ + 2 ^ h₂) := ⟨0, by positivity⟩

end Blake2s

end Recovery

end PQZcash.Hinoki.ZK
